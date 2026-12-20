#!/usr/bin/env python3
"""Build the Lean package and inspect the source inventory and axiom output."""
import argparse
import json
from pathlib import Path
import shutil
import subprocess
import sys


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument('--fetch-cache', action='store_true',
                        help='Resolve the pinned Mathlib dependency and fetch its cache.')
    parser.add_argument('--strict', action='store_true',
                        help='Reject admissions, custom axioms, and missing local imports.')
    parser.add_argument('--output-dir', type=Path, help='Directory for generated validation files.')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    output_dir = args.output_dir.resolve() if args.output_dir else root/'validation'
    subprocess.run([sys.executable, str(root/'audit_sketch.py'),
                    '--output-dir', str(output_dir)], cwd=root, check=True)
    report = {'status':'NOT_RUN', 'security_certification':False,
              'mode':'strict' if args.strict else 'sketch_build', 'commands':[]}
    out = output_dir/'lean_check_report.json'
    lake = shutil.which('lake')
    if lake is None:
        report['reason'] = 'Lake is unavailable. Install the selected Lean toolchain first.'
        out.write_text(json.dumps(report, indent=2)+'\n')
        print(report['reason'])
        return 2
    commands = []
    if args.fetch_cache:
        commands += [[lake,'update'], [lake,'exe','cache','get']]
    commands += [[lake,'build'], [lake,'env','lean','RosarioWang.lean']]
    for index, command in enumerate(commands):
        run = subprocess.run(command, cwd=root, capture_output=True, text=True)
        log = output_dir/f'lean_command_{index:02d}.log.txt'
        log.write_text(run.stdout+'\n'+run.stderr)
        report['commands'].append({'argv':command,'exit_code':run.returncode,
                                   'log':log.name})
        if run.returncode:
            report['status'] = 'BUILD_FAILED'
            out.write_text(json.dumps(report,indent=2)+'\n')
            print(f'Build command failed; see {log}')
            return run.returncode
    inventory = json.loads((output_dir/'sketch_audit.json').read_text())
    logs = '\n'.join((output_dir/x['log']).read_text() for x in report['commands'])
    report['visible_proof_holes'] = inventory['explicit_proof_hole_count']
    report['custom_axioms'] = inventory['custom_axiom_count']
    report['missing_local_imports'] = inventory['missing_local_import_count']
    report['sorryAx_in_output'] = 'sorryAx' in logs
    incomplete = any(report[key] for key in ('visible_proof_holes', 'custom_axioms',
                                              'missing_local_imports', 'sorryAx_in_output'))
    report['status'] = 'ELABORATED_WITH_OPEN_PROOFS' if incomplete else 'BUILD_AND_ADMISSION_SCAN_PASSED'
    report['semantic_review'] = 'Required independently of these build checks.'
    out.write_text(json.dumps(report,indent=2)+'\n')
    print(report['status'])
    return 3 if args.strict and incomplete else 0


if __name__ == '__main__':
    raise SystemExit(main())
