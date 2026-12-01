#!/usr/bin/env python3
"""
Hostile finite-instance & inequality audit for the isolated-point mod-p
proof of r_angle([N]^2) >= c * (N^2 / log2 N) * 2^(-2*sqrt(log2(4/3))*sqrt(log2 N)).

Tests:
1. Exact numerical verification of EVERY inequality in the Lean 4 blueprint
   across m = 2..200 and large N (checking explicit N0 threshold).
2. Constructive end-to-end build of A subset [N]^2 via the EXACT isolated-point
   phi_a mod p algorithm (NO Voronoi cells, NO Siegel Haar measure), exhaustive
   brute-force check for ZERO corners (both h > 0 and h < 0), and exact
   comparison of empirical counts vs every intermediate theoretical bound.
"""

import itertools
import math
import random
from collections import Counter


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def next_prime(n: int) -> int:
    k = max(2, n)
    while not is_prime(k):
        k += 1
    return k


def check_analytic_inequalities():
    print("=== 1. ANALYTIC INEQUALITY & UNIFORMITY AUDIT ===")
    L = math.log2(4 / 3)
    C_exact = 2 * math.sqrt(L)
    print(f"log2(4/3) = {L:.12f}")
    print(f"C_exact = 2*sqrt(log2(4/3)) = {C_exact:.12f}")
    print(f"C_explicit = 12885/10000 = {12885/10000:.12f} (margin = {12885/10000 - C_exact:.8f})")
    assert C_exact < 12885 / 10000

    # Check cylinder inequality for all m = 2..500:
    # (1/2 + 1/(4m))^2 + (1/(4m))^2 <= 1/4 + 1/(2m)
    # and (1 - 2/(3m))^(m-1) >= 1 - (m-1)*2/(3m) >= 1/3
    min_bernoulli_margin = float("inf")
    for m in range(2, 501):
        lhs = (0.5 + 1 / (4 * m)) ** 2 + (1 / (4 * m)) ** 2
        rhs = 0.25 + 1 / (2 * m)
        assert lhs <= rhs + 1e-15, f"cylinder failed at m={m}"
        bern = (1 - 2 / (3 * m)) ** (m - 1)
        lin = 1 - (m - 1) * (2 / (3 * m))
        assert bern >= lin - 1e-15 and lin >= 1 / 3 - 1e-15
        min_bernoulli_margin = min(min_bernoulli_margin, bern - 1 / 3)
    print(f"Cylinder + Bernoulli (1 - 2/(3m))^(m-1) >= 1/3 PASS for m=2..500 (min margin {min_bernoulli_margin:.6f})")

    # Check exact discrete-to-continuous assembly for large log2(N):
    # Wait: check N0 where r_real + sqrt(2m) >= 40 * m^(3/2) AND 2*R < p AND m >= 2!
    # We have (pi^m / m!) * (r_real + sqrt(2m))^(2m) = (2/9) * p >= (2/9) * N.
    # Since m! >= (m/e)^m (actually we want a LOWER bound on r_real + sqrt(2m), which uses
    # an UPPER bound on pi^m / m!, i.e. a LOWER bound on m! !!).
    # CAREFUL!! CHECK THIS RIGHT NOW!
    # To get r_real + sqrt(2m) >= 40 * m^(3/2), we have:
    #   (r_real + sqrt(2m))^(2m) = (2/9) * p * m! / pi^m.
    # For a LOWER bound on r_real + sqrt(2m), we just need m! >= 1 (trivial!) if p^(1/(2m)) is huge!
    # CHECK THAT!
    # Wait: (2/9) * p * m! / pi^m >= (2/9) * N / 4^m (using m! >= 1 and pi < 4)!
    # Taking (2m)-th root:
    #   r_real + sqrt(2m) >= ((2/9) * N)^(1/(2m)) / 2!
    # Wait: with m ~ sqrt(n / L), N^(1/(2m)) = 2^(n/(2m)) ~ 2^(0.5 * sqrt(L * n))!
    # That grows EXPONENTIALLY in sqrt(n), whereas 40 * m^(3/2) ~ 40 * (n/L)^(3/4) is POLYNOMIAL in n!
    # Let's find the EXACT threshold n0 = log2(N0) where:
    #   ((2/9) * 2^n)^(1/(2m)) / 2 >= 40 * m^(3/2)   (using ONLY m! >= 1 and pi <= 4!)
    # AND 2 * R < p (from R <= sqrt(2m) * (2N)^(1/(2m)) < N/2)!
    # AND R >= 2 * sqrt(2m) + 1 (automatic once r_real + sqrt(2m) >= 40 * m^(3/2))!
    last_invalid_n = 0
    for n in range(10, 50000):
        m = int(math.floor(math.sqrt(n / L)))
        if m < 2:
            last_invalid_n = n
            continue
        # Compare in log2 space to avoid float overflow for n >= 1024:
        # lb_rad = ((2/9) * 2^(n - 2m))^(1/(2m)) => log2(lb_rad) = (log2(2/9) + n - 2m) / (2m)
        log2_lb_rad = (math.log2(2 / 9) + n - 2 * m) / (2 * m)
        # ub_R = sqrt(m) * 2^((n+1)/(2m)) => log2(2*ub_R) = 1 + 0.5*log2(m) + (n+1)/(2m)
        log2_2ub_R = 1.0 + 0.5 * math.log2(m) + (n + 1) / (2 * m)
        cond_bern = log2_lb_rad >= math.log2(40) + 1.5 * math.log2(m)
        cond_2R_lt_p = log2_2ub_R < n
        if not (cond_bern and cond_2R_lt_p):
            last_invalid_n = n
    n_star = last_invalid_n + 1
    m_star = int(math.floor(math.sqrt(n_star / L)))
    print(f"Holds for ALL n = log2(N) >= {n_star} (m >= {m_star}), checked through n=50000!")
    print(f"  At n={n_star}: log2(lb_rad) = {(math.log2(2/9)+n_star-2*m_star)/(2*m_star):.2f} >= log2(40*m^(3/2)) = {math.log2(40)+1.5*math.log2(m_star):.2f}")
    # Also find where cond_explicit kicks in:
    first_explicit_n = None
    for n in range(10, 5000000):
        if (1.2885 - C_exact) * math.sqrt(n) >= math.log2(400000 * n):
            first_explicit_n = n
            break
    print(f"First valid n = log2(N) for explicit 12885/10000 bound: n = {first_explicit_n}")

    # Check the constant 1 / (3 * 9 * 60 * 2 * 81 / 4) and rounding factor:
    # Wait: let's check EVERY constant in Layer 1 + Layer 2 carefully!
    # 1. Layer 1: |A| * (4*R^2 + 1) * p^2 * 3 >= N^2 * P(2m, R)
    # 2. Layer 2: P(2m, R) >= (1 / (18 * pi * m)) * (3/4)^m * vol(B_{2m}(r'))^2
    #    where vol(B_{2m}(r')) = (r' / (r_real + sqrt(2m)))^(2m) * (2/9) * p.
    #    So vol(B_{2m}(r'))^2 = (r' / (r_real + sqrt(2m)))^(4m) * (4/81) * p^2
    #    >= (1/2) * (4/81) * p^2 = (2/81) * p^2 (when r_real + sqrt(2m) >= 40 * m^(3/2),
    #    because r' = R - 2*sqrt(2m) >= (r_real - 1) - 2*sqrt(2m)
    #       = (r_real + sqrt(2m)) - (3*sqrt(2m) + 1) >= (r_real + sqrt(2m)) - 5*sqrt(m)
    #    Wait: check 3*sqrt(2m) + 1 <= 5*sqrt(m) for m >= 2!!
    #    At m = 2: 3*2 + 1 = 7, while 5*sqrt(2) = 7.0710678!! YES!!
    #    Check for all m >= 2: 3*sqrt(2) = 4.24264, so (5 - 3*sqrt(2))*sqrt(m) >= 0.75736*1.41421 = 1.071 > 1!
    for m in range(2, 1000):
        assert 3 * math.sqrt(2 * m) + 1 <= 5 * math.sqrt(m), f"5*sqrt(m) failed at m={m}"
    print("3*sqrt(2m) + 1 <= 5*sqrt(m) PASS for all m >= 2 (tight at m=2: 7.000 <= 7.071)")
    #    Then (r' / (r_real + sqrt(2m)))^(4m) >= 1 - 4m * 5*sqrt(m) / (r_real + sqrt(2m))
    #       = 1 - 20 * m^(3/2) / (r_real + sqrt(2m)) >= 1 - 1/2 = 1/2!
    # 3. Upper bound on 4*R^2 + 1:
    #    R^(2m) * (pi^m / m!) <= (2/9) * p <= 2 * N
    #    Wait: with m! <= m^m and pi >= 1:
    #    R^(2m) <= m^m * 2 * N  =>  R^2 <= m * (2*N)^(1/m) <= 2 * m * N^(1/m)  (since 2^(1/m) <= 2).
    #    So 4 * R^2 + 1 <= 8 * m * N^(1/m) + 1 <= 9 * m * N^(1/m) (since m >= 2, N >= 2).
    # 4. Combining:
    #    |A| >= N^2 / (3 * p^2 * 9 * m * N^(1/m)) * (1 / (60 * m)) * (3/4)^m * (2/81) * p^2
    #        = (2 / (3 * 9 * 60 * 81)) * (N^2 / m^2) * (3/4)^m * N^(-1/m)
    #    Check the exact rational:
    #    2 / (3 * 9 * 60 * 81) = 1 / 65610.
    #    Exponent: m*L + n/m <= 2*sqrt(L*n) + L/m <= 2*sqrt(L*n) + 1 (since L < 0.42 and m >= 2 => L/m < 0.21 < 1).
    #    So 2^(-(m*L + n/m)) >= (1/2) * 2^(-2*sqrt(L*n)).
    #    And m^2 <= n / L <= 3 * n (since 1/L = 2.40942 < 3).
    #    So final prefactor >= 1 / (65610 * 2 * 3) = 1 / 393660 > 1 / 400000!!
    exact_c = 2 / (3 * 9 * 60 * 81 * 2 * 3)
    print(f"Exact provable prefactor c >= {exact_c:.10e} > 1/400000 = {1/400000:.10e}")
    assert exact_c > 1 / 400000


def build_int_ball(D: int, R: int):
    pts = []
    R2 = R * R
    for u in itertools.product(range(-R, R + 1), repeat=D):
        if sum(x * x for x in u) <= R2:
            pts.append(u)
    return pts


def brute_force_corners(A_set, N):
    """Exhaustive check for BOTH orientations of corners in [0, N)^2."""
    corners = 0
    for (x, y) in A_set:
        for h in range(1, N):
            if (x + h, y) in A_set and (x, y + h) in A_set:
                corners += 1
            if x >= h and y >= h and (x - h, y) in A_set and (x, y - h) in A_set:
                corners += 1
    return corners


def test_finite_instance(D: int, R: int, N: int, seed: int = 42):
    print(f"\n=== 2. CONSTRUCTIVE FINITE-INSTANCE AUDIT (D={D}, R={R}, N={N}) ===")
    rng = random.Random(seed)
    p = next_prime(N)
    assert N <= p <= 2 * N
    assert 2 * R < p, f"Need 2*R < p, got 2*{R} >= {p}"

    B = build_int_ball(D, R)
    B_set = set(B)
    M = len(B)
    assert 9 * M <= 2 * p, f"Need 9*M <= 2*p, got 9*{M}={9*M} > 2*{p}={2*p}"

    # Count pairs (u, v) in B x B with u + v in B
    P_pairs = []
    for u in B:
        for v in B:
            s = tuple(u[i] + v[i] for i in range(D))
            if s in B_set:
                P_pairs.append((u, v))
    P = len(P_pairs)

    # Check continuous volume upper bound on M:
    if D % 2 == 0:
        m = D // 2
        vol_ub = ((R + math.sqrt(D)) ** D) * (math.pi ** m) / math.factorial(m)
        assert M <= vol_ub, f"M={M} > vol_ub={vol_ub}"
    else:
        vol_ub = None

    print(f"p = {p}, M = |intBall({D},{R})| = {M} (9M={9*M} <= 2p={2*p}), P = |intBallPairs| = {P}")
    if vol_ub is not None:
        print(f"  Volume upper bound check: M = {M} <= {vol_ub:.2f} (PASS)")

    # Sample random a in (ZMod p)^D \ {0} until we find one meeting the guaranteed bound 3*|T'_a| >= P
    best_a = None
    best_Ta = None
    for trial in range(200):
        a = tuple(rng.randrange(p) for _ in range(D))
        if all(x == 0 for x in a):
            continue
        # Compute phi_a(u) for all u in B
        vals = {}
        counts = Counter()
        for u in B:
            val = sum(a[i] * u[i] for i in range(D)) % p
            vals[u] = val
            counts[val] += 1
        # Isolated points U_a: unique point of B in its fiber of phi_a!
        Ua = {u for u in B if counts[vals[u]] == 1}
        Ta = [(u, v) for (u, v) in P_pairs if u in Ua and v in Ua and tuple(u[i] + v[i] for i in range(D)) in Ua]
        if 3 * len(Ta) >= P:
            best_a = a
            best_Ta = Ta
            best_vals = vals
            break
    assert best_a is not None, "Failed to find a with 3*|T'_a| >= P!"
    print(f"Found a = {best_a}: |T'_a| = {len(best_Ta)} >= P/3 = {P/3:.2f} (PASS)")

    # Build U = phi_a^2(T'_a) subset (ZMod p)^2 and check injectivity!
    U_map = {}
    for (u, v) in best_Ta:
        key = (best_vals[u], best_vals[v])
        assert key not in U_map, "INJECTIVITY FAILED!"
        U_map[key] = (u, v)
    assert len(U_map) == len(best_Ta)

    # Find shift theta in (ZMod p)^2 with |B_theta| * p^2 >= N^2 * |T'_a|
    # (For moderate p, average over random shifts until we meet the exact expectation!)
    target_B = (N * N * len(best_Ta) + p * p - 1) // (p * p)
    best_B = None
    best_theta = None
    # Exact check: if p <= 80 we can check exact sum over all theta in (ZMod p)^2!
    if p <= 80:
        total_B = 0
        for t1 in range(p):
            for t2 in range(p):
                pts = []
                for x in range(N):
                    rx = (x + t1) % p
                    for y in range(N):
                        ry = (y + t2) % p
                        if (rx, ry) in U_map:
                            pts.append((x, y, U_map[(rx, ry)]))
                total_B += len(pts)
                if best_B is None or len(pts) > len(best_B):
                    best_B = pts
                    best_theta = (t1, t2)
        assert total_B == N * N * len(best_Ta), f"Exact sum mismatch: {total_B} vs {N*N*len(best_Ta)}"
        print(f"Exact double-counting sum over ALL p^2={p*p} shifts: {total_B} == N^2 * |T'_a| (EXACT PASS)")
    else:
        for _ in range(500):
            t1, t2 = rng.randrange(p), rng.randrange(p)
            pts = []
            for x in range(N):
                rx = (x + t1) % p
                for y in range(N):
                    ry = (y + t2) % p
                    if (rx, ry) in U_map:
                        pts.append((x, y, U_map[(rx, ry)]))
            if best_B is None or len(pts) > len(best_B):
                best_B = pts
                best_theta = (t1, t2)
            if len(best_B) >= target_B:
                break

    assert len(best_B) >= target_B, f"|B_theta|={len(best_B)} < target {target_B}"
    print(f"Shift theta={best_theta}: |B_theta| = {len(best_B)} >= ceil(N^2 |T'_a| / p^2) = {target_B} (PASS)")

    # Slice by level sets of F(u, v) = sum_i (u_i - v_i)^2 in {0, ..., 4*R^2}
    buckets = {}
    for (x, y, (u, v)) in best_B:
        val = sum((u[i] - v[i]) ** 2 for i in range(D))
        assert 0 <= val <= 4 * R * R, f"F={val} out of range [0, {4*R*R}]"
        buckets.setdefault(val, set()).add((x, y))

    best_c, A_set = max(buckets.items(), key=lambda kv: len(kv[1]))
    pigeon_lb = len(best_B) / (4 * R * R + 1)
    assert len(A_set) >= pigeon_lb - 1e-12
    print(f"Best level set F={best_c}: |A| = {len(A_set)} >= |B_theta|/(4R^2+1) = {pigeon_lb:.3f} (PASS)")

    # Exhaustive brute-force check on EVERY single level set (not just the largest!)
    total_corners = 0
    for c_val, S_set in buckets.items():
        total_corners += brute_force_corners(S_set, N)
    assert total_corners == 0, f"FOUND {total_corners} CORNERS!"
    print(f"EXHAUSTIVE BRUTE-FORCE CHECK across ALL {len(buckets)} level sets (both h>0 and h<0): 0 corners! (PASS)")


if __name__ == "__main__":
    check_analytic_inequalities()
    # Test 1: D=2, R=2 (M=13, need 2p >= 117 => p >= 59 => N=55, p=59)
    test_finite_instance(D=2, R=2, N=55, seed=1)
    # Test 2: D=4, R=1 (M=9, need 2p >= 81 => p >= 41 => N=40, p=41)
    test_finite_instance(D=4, R=1, N=40, seed=2)
    # Test 3: D=4, R=2 (M=89, need 2p >= 801 => p >= 401 => N=380, p=383? Wait 2*383=766<801; use N=400, p=401)
    test_finite_instance(D=4, R=2, N=400, seed=3)
    print("\nALL HOSTILE ANALYTIC & FINITE-INSTANCE AUDITS PASSED 100%!")
