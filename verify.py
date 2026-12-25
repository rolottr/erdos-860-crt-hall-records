#!/usr/bin/env python3
"""Deterministic stdlib-only verifier for Erdos Problem #860 CRT Hall-obstruction records.

Definition (Formal Conjectures `Erdos860.h`):
  h(n) is the least L >= 1 such that for every m >= 1, the open interval (m, m + L)
  — i.e. the W = L - 1 consecutive integers {m + 1, ..., m + L - 1} — contains
  distinct integers a_1, ..., a_{pi(n)} with p_i | a_i for every prime p_i <= n.

Lower-bound certificate:
  A window length W and a set S of distinct primes p <= n with residues r_p in [1, p]
  such that the union of hit offsets
      T = union_{(p, r_p) in S} { r_p + k*p : k >= 0, r_p + k*p <= W }
  satisfies |T| < |S|.
  By the Chinese Remainder Theorem, since the primes in S are pairwise coprime,
  there exists m >= 1 with m == -r_p (mod p) for every p in S. Then every multiple
  of any p in S within {m + 1, ..., m + W} lies in {m + j : j in T}, so at most
  |T| < |S| distinct integers in (m, m + W + 1) are divisible by primes in S.
  By Hall's Marriage Theorem, no matching exists for L = W + 1, proving h(n) >= W + 2.
"""

import argparse
import hashlib
import json
import math
import os
import sys
import time

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
DEFAULT_DATA = os.path.join(SCRIPT_DIR, "data", "witnesses_860.json")
CONSTANTS_PATH = os.path.join(SCRIPT_DIR, "constants.json")

BASELINE_EXACT = {
    101: 214,
    103: 220,
    107: 250,
    109: 250,
    113: 292,
    127: 292,
}


def is_prime_exact(n: int) -> bool:
    """Deterministic Miller-Rabin primality test (exact for all n < 3.4e14)."""
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def crt_reconstruct(pairs):
    """Exact Chinese Remainder Theorem reconstruction of m >= 1 with m == -r (mod p)."""
    m = 0
    M = 1
    for p, r in pairs:
        target = (-r) % p
        inv = pow(M, -1, p)
        k = ((target - m) * inv) % p
        m += M * k
        M *= p
    if m == 0:
        m = M
    return m, M


def verify_witness(entry: dict, check_crt_limit: int = 200) -> tuple[bool, str]:
    """Verify a single CRT Hall-obstruction witness. Returns (ok, message)."""
    n = entry["n"]
    W = entry["W"]
    h_lb = entry["h_lb"]
    claimed_S = entry["S_size"]
    claimed_T = entry["T_size"]
    pairs = entry["pairs"]

    if h_lb != W + 2:
        return False, f"n={n}: h_lb={h_lb} != W+2={W+2}"
    if len(pairs) != claimed_S:
        return False, f"n={n}: |pairs|={len(pairs)} != claimed S_size={claimed_S}"
    if claimed_S <= 0:
        return False, f"n={n}: empty prime set S"

    seen_p = set()
    T = set()
    for p, r in pairs:
        if not isinstance(p, int) or not isinstance(r, int):
            return False, f"n={n}: non-integer pair ({p}, {r})"
        if p < 2 or p > n:
            return False, f"n={n}: prime {p} out of [2, {n}]"
        if p in seen_p:
            return False, f"n={n}: duplicate prime {p}"
        if not is_prime_exact(p):
            return False, f"n={n}: {p} is NOT prime"
        if r < 1 or r > p:
            return False, f"n={n}: residue r={r} out of [1, {p}] for p={p}"
        seen_p.add(p)
        x = r
        while x <= W:
            T.add(x)
            x += p

    if len(T) != claimed_T:
        return False, f"n={n}: computed |T|={len(T)} != claimed T_size={claimed_T}"
    if len(T) >= len(seen_p):
        return False, f"n={n}: Hall obstruction FAILS (|T|={len(T)} >= |S|={len(seen_p)})"

    # Explicit big-integer CRT reconstruction and direct divisibility check on {m+1..m+W}
    if len(pairs) <= check_crt_limit:
        m, M = crt_reconstruct(pairs)
        if m < 1:
            return False, f"n={n}: CRT m={m} < 1"
        for p, r in pairs:
            if (m + r) % p != 0:
                return False, f"n={n}: CRT divisibility failed for p={p}, r={r}"
        # Directly count distinct offsets j in 1..W divisible by any p in S
        hit_direct = set()
        for p, _ in pairs:
            rem = m % p
            first_j = (p - rem) % p
            if first_j == 0:
                first_j = p
            j = first_j
            while j <= W:
                if (m + j) % p != 0:
                    return False, f"n={n}: direct divisibility check failed at j={j}, p={p}"
                hit_direct.add(j)
                j += p
        if hit_direct != T:
            return False, f"n={n}: direct CRT hit set mismatch ({len(hit_direct)} vs {len(T)})"

    return True, "OK"


def verify_all(data: list[dict], check_crt_limit: int = 200) -> tuple[bool, str, dict]:
    by_n = {}
    by_tag = {}
    crt_checked = 0
    for entry in data:
        ok, msg = verify_witness(entry, check_crt_limit=check_crt_limit)
        if not ok:
            return False, msg, {}
        if len(entry["pairs"]) <= check_crt_limit:
            crt_checked += 1
        by_n[entry["n"]] = entry
        by_tag.setdefault(entry["tag"], []).append(entry)

    # Verify exact reproduction of published baselines n=101..127
    for bn, bh in BASELINE_EXACT.items():
        if bn not in by_n:
            return False, f"missing baseline n={bn}", {}
        if by_n[bn]["h_lb"] != bh:
            return False, f"baseline mismatch at n={bn}: got {by_n[bn]['h_lb']} != {bh}", {}

    # Check key milestones
    m3 = by_tag.get("first_gt_3n", [None])[0]
    m35 = by_tag.get("first_gt_3.5n", [None])[0]
    m38 = by_tag.get("gt_3.8n", [None])[0]
    m4 = by_tag.get("first_gt_4n", [None])[0]
    mpk = by_tag.get("peak_1e6", [None])[0]
    if not all([m3, m35, m38, m4, mpk]):
        return False, "missing required milestone witness", {}
    if not (m3["h_lb"] > 3 * m3["n"]):
        return False, f"3n milestone failed: h({m3['n']})>={m3['h_lb']}", {}
    if not (2 * m35["h_lb"] > 7 * m35["n"]):
        return False, f"3.5n milestone failed: h({m35['n']})>={m35['h_lb']}", {}
    if not (5 * m38["h_lb"] > 19 * m38["n"]):
        return False, f"3.8n milestone failed: h({m38['n']})>={m38['h_lb']}", {}
    if not (m4["h_lb"] > 4 * m4["n"]):
        return False, f"4n milestone failed: h({m4['n']})>={m4['h_lb']}", {}
    if not (100 * mpk["h_lb"] > 435 * mpk["n"]):
        return False, f"4.35n milestone failed: h({mpk['n']})>={mpk['h_lb']}", {}

    small_open = [e for e in data if e["tag"] == "small_prime"]
    max_small_ratio_entry = max(small_open, key=lambda e: e["h_lb"] / e["n"])

    summary = {
        "total_witnesses": len(data),
        "baseline_count": len(BASELINE_EXACT),
        "small_open_primes_count": len(small_open),
        "small_open_min_n": min(e["n"] for e in small_open),
        "small_open_max_n": max(e["n"] for e in small_open),
        "small_open_max_h_lb": max(e["h_lb"] for e in small_open),
        "small_peak_ratio_n": max_small_ratio_entry["n"],
        "small_peak_ratio_h_lb": max_small_ratio_entry["h_lb"],
        "small_peak_ratio": round(max_small_ratio_entry["h_lb"] / max_small_ratio_entry["n"], 6),
        "crt_explicit_reconstructed": crt_checked,
        "m3_n": m3["n"],
        "m3_h_lb": m3["h_lb"],
        "m3_S": m3["S_size"],
        "m3_T": m3["T_size"],
        "m3_ratio": round(m3["h_lb"] / m3["n"], 6),
        "m35_n": m35["n"],
        "m35_h_lb": m35["h_lb"],
        "m35_S": m35["S_size"],
        "m35_T": m35["T_size"],
        "m35_ratio": round(m35["h_lb"] / m35["n"], 6),
        "m38_n": m38["n"],
        "m38_h_lb": m38["h_lb"],
        "m38_S": m38["S_size"],
        "m38_T": m38["T_size"],
        "m38_ratio": round(m38["h_lb"] / m38["n"], 6),
        "m4_n": m4["n"],
        "m4_h_lb": m4["h_lb"],
        "m4_S": m4["S_size"],
        "m4_T": m4["T_size"],
        "m4_ratio": round(m4["h_lb"] / m4["n"], 6),
        "peak_n": mpk["n"],
        "peak_h_lb": mpk["h_lb"],
        "peak_S": mpk["S_size"],
        "peak_T": mpk["T_size"],
        "peak_ratio": round(mpk["h_lb"] / mpk["n"], 6),
    }
    return True, "ALL_VERIFIED", summary


def run_self_test(data: list[dict], exit_on_fault: bool = False) -> int:
    # 1) Planted fault A: tighten window W -> W + 500 on n=3967 milestone (adds 4th multiples, breaking Hall |T| < |S|)
    m3 = [e for e in data if e["tag"] == "first_gt_3n"][0]
    bad_w = dict(m3)
    bad_w["W"] = m3["W"] + 500
    bad_w["h_lb"] = bad_w["W"] + 2
    ok_a, msg_a = verify_witness(bad_w)
    if ok_a:
        print("SELF-TEST ERROR: planted widened-window fault unexpectedly passed!")
        return 1

    # 2) Planted fault B: inject composite number 3969 = 63^2 in place of a prime
    bad_c = dict(m3)
    bad_c["pairs"] = list(m3["pairs"])
    bad_c["pairs"][0] = [3969, 1]
    ok_b, msg_b = verify_witness(bad_c)
    if ok_b:
        print("SELF-TEST ERROR: planted composite-modulus fault unexpectedly passed!")
        return 1

    # 3) Planted fault C: perturb half of residues r_p -> r_p + 1 (not a global shift) breaking collisions
    bad_r = dict(m3)
    bad_r["pairs"] = [
        [p, (r % p) + 1] if (i % 2 == 0) else [p, r]
        for i, (p, r) in enumerate(m3["pairs"])
    ]
    ok_c, msg_c = verify_witness(bad_r)
    if ok_c:
        print("SELF-TEST ERROR: planted residue-perturbation fault unexpectedly passed!")
        return 1

    if exit_on_fault:
        print(f"VIOLATION: planted_widened_window ({msg_a})")
        print(f"VIOLATION: planted_composite_modulus ({msg_b})")
        print(f"VIOLATION: planted_residue_perturbation ({msg_c})")
        return 10

    # Positive control: restore original n=3967 witness
    ok_ctrl, msg_ctrl = verify_witness(m3)
    if not ok_ctrl:
        print(f"SELF-TEST ERROR: positive control failed: {msg_ctrl}")
        return 1

    print(f"VIOLATION: planted_widened_window ({msg_a})")
    print(f"VIOLATION: planted_composite_modulus ({msg_b})")
    print(f"VIOLATION: planted_residue_perturbation ({msg_c})")
    print("CONTROL_OK")
    return 0


def main() -> int:
    parser = argparse.ArgumentParser(description="Verify Erdos #860 CRT Hall-obstruction records.")
    parser.add_argument("--data", default=DEFAULT_DATA, help="Path to witnesses JSON file.")
    parser.add_argument("--self-test", action="store_true", help="Run planted-fault negative controls + positive control.")
    parser.add_argument("--planted-fault", action="store_true", help="Run planted fault and exit with code 10.")
    parser.add_argument("--write-constants", action="store_true", help="Write verified constants.json.")
    args = parser.parse_args()

    t0 = time.time()
    with open(args.data, "r", encoding="utf-8") as f:
        data = json.load(f)

    if args.planted_fault:
        return run_self_test(data, exit_on_fault=True)
    if args.self_test:
        return run_self_test(data, exit_on_fault=False)

    ok, msg, summary = verify_all(data)
    dt = time.time() - t0
    if not ok:
        print(f"VIOLATION: {msg}")
        return 10

    if args.write_constants:
        with open(os.path.abspath(__file__), "rb") as sf:
            script_sha = hashlib.sha256(sf.read()).hexdigest()
        with open(args.data, "rb") as df:
            data_sha = hashlib.sha256(df.read()).hexdigest()
        out = dict(summary)
        out["script_sha256"] = script_sha
        out["data_sha256"] = data_sha
        with open(CONSTANTS_PATH, "w", encoding="utf-8") as cf:
            json.dump(out, cf, indent=2, sort_keys=True)
            cf.write("\n")

    print(
        f"VERIFIED {summary['total_witnesses']} Erdos #860 CRT Hall witnesses "
        f"({summary['baseline_count']} baselines n=101..127, "
        f"{summary['small_open_primes_count']} consecutive open primes "
        f"n={summary['small_open_min_n']}..{summary['small_open_max_n']}, "
        f"5 asymptotic-threshold milestones: "
        f"h({summary['m3_n']})>={summary['m3_h_lb']} ({summary['m3_ratio']:.4f}n), "
        f"h({summary['m35_n']})>={summary['m35_h_lb']} ({summary['m35_ratio']:.4f}n), "
        f"h({summary['m38_n']})>={summary['m38_h_lb']} ({summary['m38_ratio']:.4f}n), "
        f"h({summary['m4_n']})>={summary['m4_h_lb']} ({summary['m4_ratio']:.4f}n), "
        f"h({summary['peak_n']})>={summary['peak_h_lb']} ({summary['peak_ratio']:.4f}n); "
        f"{summary['crt_explicit_reconstructed']} explicit big-int CRT reconstructions) "
        f"in {dt:.2f}s"
    )
    print("CONTROL_OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
