"""Algebraic core for RW-S6, Mode DV-1, Mode DV-2, BGW S7 deal, and small-field checks.

Vendored from NIST-ENI6MA/06-reference-implementations/python/protocol_core.py
so that ITPOK/python-shor-immunity runs self-contained with Python stdlib only.
"""

from __future__ import annotations
from dataclasses import dataclass
import hashlib
import itertools
import json
import os
from pathlib import Path

Q130 = (1 << 130) - 5
Q194 = (1 << 194) - 33

FIELDS = {str(Q130): (Q130, 17, "Q130"), str(Q194): (Q194, 25, "Q194")}


class FormatError(ValueError):
    pass


class RSDecodeError(ValueError):
    pass


class KATStream:
    def __init__(self, seed: bytes):
        self.seed, self.ctr, self.buf = seed, 0, bytearray()

    def __call__(self, n: int) -> bytes:
        while len(self.buf) < n:
            self.buf += hashlib.sha256(
                b"E6KAT|" + self.seed + self.ctr.to_bytes(8, "big")
            ).digest()
            self.ctr += 1
        out = bytes(self.buf[:n])
        del self.buf[:n]
        return out


def sample_uniform(rng, q: int, width: int) -> int:
    top_bits = ((q - 1).bit_length() % 8) or 8
    top_mask = (1 << top_bits) - 1
    while True:
        raw = bytearray(rng(width))
        raw[0] &= top_mask
        if (cand := int.from_bytes(raw, "big")) < q:
            return cand


def sample_nonzero(rng, q: int, width: int) -> int:
    while True:
        if (v := sample_uniform(rng, q, width)) != 0:
            return v


def write_bin(path: str | Path, elems: list[int], width: int) -> None:
    Path(path).write_bytes(b"".join(int(v).to_bytes(width, "big") for v in elems))


def read_bin(path: str | Path, q: int, width: int, count: int) -> list[int]:
    try:
        raw = Path(path).read_bytes()
    except OSError as exc:
        raise FormatError("REJECT_FORMAT") from exc
    if len(raw) != count * width:
        raise FormatError("REJECT_FORMAT")
    out = [int.from_bytes(raw[i * width : (i + 1) * width], "big") for i in range(count)]
    if any(v >= q for v in out):
        raise FormatError("REJECT_FORMAT")
    return out


def hex_to_bits(hex_str: str, expected_bits: int) -> list[int]:
    try:
        raw = bytes.fromhex(hex_str)
    except ValueError as exc:
        raise FormatError("REJECT_FORMAT") from exc
    if len(raw) * 8 != expected_bits:
        raise FormatError("REJECT_FORMAT")
    return [(b >> (7 - bit)) & 1 for b in raw for bit in range(8)]


@dataclass
class Circuit:
    q: int
    width: int
    field_name: str
    profile: str
    sha256_hex: str
    num_inputs: int
    ops: list[tuple]
    mul_gates: list[tuple[int, int, int]]
    bools: list[int]
    digest: list[int]
    outputs: list[int]
    d: int


def load_circuit(path: str | Path) -> Circuit:
    try:
        raw = Path(path).read_bytes()
        parsed = json.loads(raw.decode("utf-8"))
    except Exception as exc:
        raise FormatError("REJECT_FORMAT") from exc
    if (
        not isinstance(parsed, dict)
        or not {"bools", "code", "digest", "field", "profile"} <= parsed.keys()
        or str(parsed["field"]) not in FIELDS
    ):
        raise FormatError("REJECT_FORMAT")
    q, width, f_name = FIELDS[str(parsed["field"])]
    ops, mul_gates, num_in = [], [], 0
    for i, row in enumerate(parsed["code"]):
        tag = row[0]
        if tag == "I" and len(row) == 2 and int(row[1]) == num_in:
            ops.append(("I", num_in))
            num_in += 1
        elif tag == "C" and len(row) == 2:
            ops.append(("C", int(row[1]) % q))
        elif tag == "M" and len(row) == 3 and 0 <= int(row[1]) < i and 0 <= int(row[2]) < i:
            a, b = int(row[1]), int(row[2])
            ops.append(("M", a, b))
            mul_gates.append((a, b, i))
        elif tag == "L" and (len(row) - 2) % 2 == 0:
            terms = [
                (int(row[2 + 2 * t]), int(row[3 + 2 * t]) % q)
                for t in range((len(row) - 2) // 2)
            ]
            if any(not (0 <= w < i) for w, _ in terms):
                raise FormatError("REJECT_FORMAT")
            ops.append(("L", int(row[1]) % q, terms))
        else:
            raise FormatError("REJECT_FORMAT")
    bools, digest = [int(z) for z in parsed["bools"]], [int(z) for z in parsed["digest"]]
    if any(not (0 <= z < len(ops)) for z in bools + digest):
        raise FormatError("REJECT_FORMAT")
    return Circuit(
        q,
        width,
        f_name,
        str(parsed["profile"]),
        hashlib.sha256(raw).hexdigest(),
        num_in,
        ops,
        mul_gates,
        bools,
        digest,
        bools + digest,
        num_in + len(mul_gates) + 1,
    )


def eval_witness(circ: Circuit, w_elems: list[int]) -> tuple[list[int], list[int]]:
    if len(w_elems) != circ.num_inputs:
        raise FormatError("REJECT_FORMAT")
    q, vals, direct = circ.q, [0] * len(circ.ops), []
    for i, op in enumerate(circ.ops):
        if op[0] == "I":
            v = w_elems[op[1]] % q
            vals[i] = v
            direct.append(v)
        elif op[0] == "C":
            vals[i] = op[1]
        elif op[0] == "M":
            v = (vals[op[1]] * vals[op[2]]) % q
            vals[i] = v
            direct.append(v)
        else:
            vals[i] = (op[1] + sum(vals[w] * c for w, c in op[2])) % q
    return direct, vals


def traverse(circ: Circuit, direct: list[int], unit: int) -> list[int]:
    if len(direct) != circ.d - 1:
        raise FormatError("REJECT_FORMAT")
    q, wires, cur = circ.q, [0] * len(circ.ops), 0
    for i, op in enumerate(circ.ops):
        if op[0] in ("I", "M"):
            wires[i] = direct[cur]
            cur += 1
        elif op[0] == "C":
            wires[i] = (op[1] * unit) % q
        else:
            wires[i] = (op[1] * unit + sum(wires[w] * c for w, c in op[2])) % q
    return wires


def poly_eval(coeffs: list[int], x: int, q: int) -> int:
    acc = 0
    for c in reversed(coeffs):
        acc = (acc * x + c) % q
    return acc


def shamir_share(rng, q: int, width: int, secret: int, deg: int, alphas: list[int]) -> list[int]:
    coeffs = [secret % q] + [sample_uniform(rng, q, width) for _ in range(deg)]
    return [poly_eval(coeffs, a, q) for a in alphas]


def _trim(p: list[int]) -> list[int]:
    end = len(p)
    while end > 1 and p[end - 1] == 0:
        end -= 1
    return p[:end]


def lagrange_interpolate(pts: list[tuple[int, int]], q: int) -> list[int]:
    res = [0] * len(pts)
    for i, (xi, yi) in enumerate(pts):
        basis, den = [1], 1
        for j, (xj, _) in enumerate(pts):
            if i == j:
                continue
            den, nxt = (den * (xi - xj)) % q, [0] * (len(basis) + 1)
            for d, c in enumerate(basis):
                nxt[d] = (nxt[d] - c * xj) % q
                nxt[d + 1] = (nxt[d + 1] + c) % q
            basis = nxt
        scale = (yi * pow(den, q - 2, q)) % q
        for d, c in enumerate(basis):
            res[d] = (res[d] + c * scale) % q
    return _trim(res)


def _poly_div_mod(num_in: list[int], den_in: list[int], q: int) -> tuple[list[int], list[int]]:
    num, den = _trim(list(num_in)), _trim(list(den_in))
    if den == [0]:
        raise RSDecodeError("zero divisor")
    if len(num) < len(den):
        return [0], num
    inv_lead, quot = pow(den[-1], q - 2, q), [0] * (len(num) - len(den) + 1)
    for i in range(len(num) - len(den), -1, -1):
        c = (num[i + len(den) - 1] * inv_lead) % q
        quot[i] = c
        if c:
            for j, dj in enumerate(den):
                num[i + j] = (num[i + j] - c * dj) % q
    return _trim(quot), _trim(num)


def rs_decode(pts: list[tuple[int, int]], max_deg: int, max_err: int, q: int) -> tuple[int, list[int]]:
    n, alphas = len(pts), [a for a, _ in pts]
    if (
        max_deg < 0
        or max_err < 0
        or n < max_deg + 2 * max_err + 1
        or any(a == 0 for a in alphas)
        or len(set(alphas)) != n
    ):
        raise FormatError("REJECT_FORMAT")
    p0 = lagrange_interpolate(pts[: max_deg + 1], q)
    if len(bad0 := [a for a, y in pts if poly_eval(p0, a, q) != y]) <= max_err:
        return p0[0], bad0
    for e in range(1, max_err + 1):
        nc = max_deg + 2 * e + 1
        mat = [
            [pow(a, j, q) for j in range(max_deg + e + 1)]
            + [(-y * pow(a, j, q)) % q for j in range(e)]
            + [(y * pow(a, e, q)) % q]
            for a, y in pts
        ]
        pivs, cur = [], 0
        for col in range(nc):
            if (piv := next((r for r in range(cur, n) if mat[r][col] != 0), -1)) < 0:
                continue
            mat[cur], mat[piv] = mat[piv], mat[cur]
            inv_p = pow(mat[cur][col], q - 2, q)
            mat[cur] = [(v * inv_p) % q for v in mat[cur]]
            for r in range(n):
                if r != cur and (f := mat[r][col]):
                    mat[r] = [(mat[r][k] - f * mat[cur][k]) % q for k in range(nc + 1)]
            pivs.append((cur, col))
            cur += 1
        if any(mat[r][nc] != 0 for r in range(cur, n)):
            continue
        sol = [0] * nc
        for r, c in pivs:
            sol[c] = mat[r][nc]
        p_poly, rem = _poly_div_mod(sol[: max_deg + e + 1], sol[max_deg + e + 1 :] + [1], q)
        if (
            rem == [0]
            and len(p_poly) - 1 <= max_deg
            and len(bad := [a for a, y in pts if poly_eval(p_poly, a, q) != y]) <= max_err
        ):
            return p_poly[0], bad
    raise RSDecodeError("RS_DECODE_FAILED")


def conv_deal(circ: Circuit, rng=os.urandom):
    q, w, d = circ.q, circ.width, circ.d
    delta = sample_uniform(rng, q, w)
    u = [sample_uniform(rng, q, w) for _ in range(d)]
    mu = [sample_uniform(rng, q, w) for _ in range(d)]
    return (u, mu), (delta, [(mu[j] + u[j] * delta) % q for j in range(d)])


def prover_commit(circ: Circuit, direct_val: list[int], u: list[int]) -> list[int]:
    return [(direct_val[j] - u[j]) % circ.q for j in range(circ.d - 1)]


def prover_respond(circ: Circuit, values: list[int], u: list[int], mu: list[int], chi: list[int]):
    q, mask = circ.q, traverse(circ, mu[: circ.d - 1], 0)
    r0, r1 = mu[circ.d - 1], u[circ.d - 1]
    for ci, (a, b, c_idx) in zip(chi, circ.mul_gates):
        r0 = (r0 + ci * (mask[a] * mask[b] % q)) % q
        r1 = (r1 + ci * ((values[a] * mask[b] + values[b] * mask[a] - mask[c_idx]) % q)) % q
    return r0, r1, [mask[z] for z in circ.outputs]


def verifier_finish(
    circ: Circuit,
    delta: int,
    k: list[int],
    offset: list[int],
    chi: list[int],
    r0: int,
    r1: int,
    tags: list[int],
    targets: list[int],
) -> bool:
    q = circ.q
    wkey = traverse(circ, [(k[j] + offset[j] * delta) % q for j in range(circ.d - 1)], delta)
    batch = (
        k[circ.d - 1]
        + sum(ci * (wkey[a] * wkey[b] - wkey[c] * delta) for ci, (a, b, c) in zip(chi, circ.mul_gates))
    ) % q
    return ((r0 + r1 * delta) % q == batch) and all(
        (wkey[z] - targets[l] * delta) % q == tags[l] for l, z in enumerate(circ.outputs)
    )


def dv1_eval_local(
    circ: Circuit,
    delta_r: int,
    rho_r: int,
    z3t_r: int,
    k_r: list[int],
    offset: list[int],
    chi: list[int],
    omega: list[int],
    r0: int,
    r1: int,
    tags: list[int],
    targets: list[int],
) -> int:
    q = circ.q
    wkey = traverse(circ, [(k_r[j] + offset[j] * delta_r) % q for j in range(circ.d - 1)], delta_r)
    fg = (
        k_r[circ.d - 1]
        + sum(ci * (wkey[a] * wkey[b] - wkey[c] * delta_r) for ci, (a, b, c) in zip(chi, circ.mul_gates))
        - r0
        - r1 * delta_r
    ) % q
    fo = (
        sum(om * (wkey[z] - targets[l] * delta_r - tags[l]) for l, (om, z) in enumerate(zip(omega, circ.outputs)))
        % q
    )
    return (rho_r * (fg + fo) + z3t_r) % q


def dv2_eval_local(
    circ: Circuit,
    delta_r: int,
    rho_r: int,
    z5t_r: int,
    bt_r: int,
    k_r: list[int],
    target_sh: list[int],
    offset_sh: list[int],
    r0_sh: int,
    r1_sh: int,
    tags_sh: list[int],
    chi: list[int],
    omega: list[int],
    beta: list[int],
) -> tuple[int, int]:
    q = circ.q
    s_chk = (bt_r + sum(b * v for b, v in zip(beta, offset_sh + [r0_sh, r1_sh] + tags_sh))) % q
    wkey = traverse(circ, [(k_r[j] + offset_sh[j] * delta_r) % q for j in range(circ.d - 1)], delta_r)
    fg = (
        k_r[circ.d - 1]
        + sum(ci * (wkey[a] * wkey[b] - wkey[c] * delta_r) for ci, (a, b, c) in zip(chi, circ.mul_gates))
        - r0_sh
        - r1_sh * delta_r
    ) % q
    fo = (
        sum(
            om * (wkey[z] - target_sh[l] * delta_r - tags_sh[l])
            for l, (om, z) in enumerate(zip(omega, circ.outputs))
        )
        % q
    )
    return s_chk, (rho_r * (fg + fo) + z5t_r) % q


def bgw_s7_provision(
    circ: Circuit,
    rng=os.urandom,
    m: int = 4,
    t_d: int = 1,
    n: int = 6,
    t_v: int = 1,
    corrupt_dealer: int | None = None,
):
    q, w, d, betas, alphas = circ.q, circ.width, circ.d, list(range(1, m + 1)), list(range(1, n + 1))
    lam = [lagrange_interpolate([(b, int(i == l)) for i, b in enumerate(betas)], q)[0] for l in range(m)]
    joint = lambda deg, nz=False: [
        sum(rows) % q
        for rows in zip(
            *(
                shamir_share(
                    rng,
                    q,
                    w,
                    sample_nonzero(rng, q, w) if nz else sample_uniform(rng, q, w),
                    deg,
                    betas,
                )
                for _ in range(m)
            )
        )
    ]
    delta_d, rho_d = joint(t_d), joint(t_d, True)
    u_d, mu_d = [joint(t_d) for _ in range(d)], [joint(t_d) for _ in range(d)]
    r_pair = [
        [shamir_share(rng, q, w, s, deg, betas) for deg in (t_d, 2 * t_d)]
        for s in (sample_uniform(rng, q, w) for _ in range(d))
    ]
    p0 = [
        lagrange_interpolate([(betas[l], (u_d[j][l] * delta_d[l] + r_pair[j][1][l]) % q) for l in range(m)], q)[0]
        for j in range(d)
    ]
    k_d = [[(mu_d[j][l] + p0[j] - r_pair[j][0][l]) % q for l in range(m)] for j in range(d)]
    reshare = lambda vec: [
        sum(col) % q
        for col in zip(*(shamir_share(rng, q, w, (lam[l] * vec[l]) % q, t_v, alphas) for l in range(m)))
    ]
    delta_v, rho_v, k_v = reshare(delta_d), reshare(rho_d), [reshare(k_d[j]) for j in range(d)]
    z_v = [sum(col) % q for col in zip(*(shamir_share(rng, q, w, 0, 3 * t_v, alphas) for _ in range(m)))]
    u_rec = [
        rs_decode([(betas[l], (u_d[j][l] + int(l == corrupt_dealer)) % q) for l in range(m)], t_d, t_d, q)[0]
        for j in range(d)
    ]
    mu_rec = [
        rs_decode([(betas[l], (mu_d[j][l] + 2 * int(l == corrupt_dealer)) % q) for l in range(m)], t_d, t_d, q)[0]
        for j in range(d)
    ]
    return (u_rec, mu_rec), [
        (alphas[r], delta_v[r], rho_v[r], z_v[r], [k_v[j][r] for j in range(d)]) for r in range(n)
    ]


def simulate_verifier_view(circ: Circuit, targets: list[int], delta: int, chi: list[int], rng=os.urandom):
    q, w, d = circ.q, circ.width, circ.d
    wk_dir = [sample_uniform(rng, q, w) for _ in range(d - 1)]
    offset = [sample_uniform(rng, q, w) for _ in range(d - 1)]
    k_star, r1 = sample_uniform(rng, q, w), sample_uniform(rng, q, w)
    wkey = traverse(circ, wk_dir, delta)
    batch = (
        k_star
        + sum(ci * (wkey[a] * wkey[b] - wkey[c] * delta) for ci, (a, b, c) in zip(chi, circ.mul_gates))
    ) % q
    return (
        [(wk_dir[j] - offset[j] * delta) % q for j in range(d - 1)] + [k_star],
        offset,
        (batch - r1 * delta) % q,
        r1,
        [(wkey[z] - targets[l] * delta) % q for l, z in enumerate(circ.outputs)],
    )


def verify_small_field_bounds() -> dict[str, bool]:
    max_hits = max(
        sum(
            max(
                sum(
                    1
                    for d in range(5)
                    for om in range(5)
                    if (chi * eg * d * d - dv * d - du + om * (eo * d - dt)) % 5 == 0
                )
                for du, dv, dt in itertools.product(range(5), repeat=3)
            )
            for chi in range(5)
        )
        for eg, eo in itertools.product(range(5), repeat=2)
        if (eg, eo) != (0, 0)
    )
    cnt7: dict[tuple[int, int, int], int] = {}
    for r0, r1, z1, z2, z3 in itertools.product(range(1, 7), range(7), range(7), range(7), range(7)):
        key = ((3 * r0) % 7, (r0 + r1) % 7, (z1 + z2 + z3) % 7)
        cnt7[key] = cnt7.get(key, 0) + 1
    return {
        "gf5_bound_13_25": max_hits == 65,
        "gf7_294_mult_49": len(cnt7) == 294 and set(cnt7.values()) == {49},
    }
