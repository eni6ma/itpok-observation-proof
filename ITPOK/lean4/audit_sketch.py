#!/usr/bin/env python3
"""Inventory Lean source; this does NOT parse, compile, or verify Lean proofs."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil


def without_comments(text: str) -> str:
    """Remove nested Lean block comments and line comments, retaining newlines."""
    output = []
    i = 0
    depth = 0
    in_string = False
    while i < len(text):
        pair = text[i:i + 2]
        if depth:
            if pair == "/-":
                depth += 1
                output.extend("  ")
                i += 2
            elif pair == "-/":
                depth -= 1
                output.extend("  ")
                i += 2
            else:
                output.append("\n" if text[i] == "\n" else " ")
                i += 1
        elif not in_string and pair == "/-":
            depth = 1
            output.extend("  ")
            i += 2
        elif not in_string and pair == "--":
            end = text.find("\n", i)
            if end < 0:
                end = len(text)
            output.extend(" " * (end - i))
            i = end
        else:
            char = text[i]
            if char == '"' and (i == 0 or text[i - 1] != "\\"):
                in_string = not in_string
            output.append(char)
            i += 1
    if depth:
        raise ValueError("Unclosed Lean block comment")
    return "".join(output)


def main() -> None:
    root = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-dir", type=Path, default=root / "validation")
    args = parser.parse_args()
    modules = []
    sources = [root / "RosarioWang.lean", *(root / "RosarioWang").rglob("*.lean")]
    for path in sorted(sources):
        raw = path.read_text(encoding="utf-8")
        code = without_comments(raw)
        holes = [code.count("\n", 0, m.start()) + 1
                 for m in re.finditer(r"\b(?:sorry|admit)\b", code)]
        axioms = re.findall(r"^\s*axiom\s+([^\s:(]+)", code, re.M)
        theorems = re.findall(r"\btheorem\s+([^\s:(]+)", code)
        imports = re.findall(r"^import\s+([^\s]+)", code, re.M)
        missing = [name for name in imports if name.startswith("RosarioWang")
                   and not (root / (name.replace(".", "/") + ".lean")).exists()]
        modules.append({
            "path": path.relative_to(root).as_posix(),
            "sha256": hashlib.sha256(raw.encode("utf-8")).hexdigest(),
            "lines": len(raw.splitlines()),
            "theorem_declarations": theorems,
            "proof_hole_lines": holes,
            "custom_axiom_declarations": axioms,
            "missing_local_imports": missing,
        })
    report = {
        "status": "SOURCE_INVENTORY",
        "scope": "Text inventory only; no Lean parsing or kernel checking performed",
        "compiler_tools_found": {x: shutil.which(x) for x in ("lean", "lake", "elan")},
        "total_lean_lines": sum(x["lines"] for x in modules),
        "theorem_declaration_count": sum(len(x["theorem_declarations"]) for x in modules),
        "explicit_proof_hole_count": sum(len(x["proof_hole_lines"]) for x in modules),
        "custom_axiom_count": sum(len(x["custom_axiom_declarations"]) for x in modules),
        "missing_local_import_count": sum(len(x["missing_local_imports"]) for x in modules),
        "modules": modules,
    }
    out = args.output_dir / "sketch_audit.json"
    out.parent.mkdir(parents=True, exist_ok=True)
    out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({k: v for k, v in report.items() if k != "modules"}, indent=2))


if __name__ == "__main__":
    main()
