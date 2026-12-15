#!/usr/bin/env python3
r"""
Exact-Q (zero-float) interval certification for:
  "Hausdorff Continuity and Discontinuity of Crouzeix's Constant on Convex Domains"
  Author: Lluis Eriksson

AST purity: ZERO float literals, ZERO float() calls, ZERO math/numpy/mpmath imports.
Every transcendental bound uses explicit |y| < 1 range reduction and certified
alternating or geometric Taylor remainders over fractions.Fraction.
"""

from fractions import Fraction
import ast
from pathlib import Path


def assert_positive_iv(iv):
    lo, hi = iv
    assert isinstance(lo, Fraction) and isinstance(hi, Fraction)
    assert lo <= hi and lo > 0
    return iv


def outward_round(iv, scale=10**24):
    """Sound outward rounding of [lo, hi] to denominators dividing scale."""
    lo, hi = iv
    assert lo <= hi
    lo_num = (lo.numerator * scale) // lo.denominator
    hi_num = (hi.numerator * scale + hi.denominator - 1) // hi.denominator
    res = (Fraction(lo_num, scale), Fraction(hi_num, scale))
    assert res[0] <= lo <= hi <= res[1]
    return res


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_mul(a, b):
    prods = (a[0] * b[0], a[0] * b[1], a[1] * b[0], a[1] * b[1])
    return (min(prods), max(prods))


def iv_div(a, b):
    assert b[0] > 0 or b[1] < 0, "Division by interval containing zero"
    inv_b = (Fraction(1, 1) / b[1], Fraction(1, 1) / b[0])
    return iv_mul(a, inv_b)


def sqrt_rat_iv(q, steps=40):
    """Certified rational interval [lo, hi] with lo^2 <= q <= hi^2."""
    assert isinstance(q, Fraction) and q > 0
    x = Fraction(1, 1) if q <= 1 else q
    for _ in range(steps):
        x_next = (x + q / x) / 2
        if x_next >= x:
            break
        x = x_next
        if x * x - q <= Fraction(1, 10**35) * q:
            break
    hi = x
    lo = q / hi
    if lo > hi:
        lo, hi = hi, lo
    assert lo > 0 and lo * lo <= q and q <= hi * hi
    return outward_round((lo, hi), scale=10**24)


def atan_recip_iv(m, terms=30):
    r"""
    Certified interval for arctan(1/m) for integer m >= 2 using alternating
    Gregory series: sum_{k=0}^{N-1} (-1)^k / ((2k+1) m^{2k+1}).
    Explicitly asserts |y| = 1/m < 1.
    """
    y = Fraction(1, m)
    assert abs(y) < 1
    s = Fraction(0, 1)
    y_pow = y
    y2 = y * y
    for k in range(terms):
        term = y_pow / (2 * k + 1)
        if k % 2 == 0:
            s += term
        else:
            s -= term
        y_pow *= y2
    rem = y_pow / (2 * terms + 1)
    if terms % 2 == 0:
        return (s, s + rem)
    return (s - rem, s)


def pi_iv(terms=26):
    """Certified interval for pi via Machin's identity: pi = 16*atan(1/5) - 4*atan(1/239)."""
    a5 = atan_recip_iv(5, terms=terms)
    a239 = atan_recip_iv(239, terms=max(10, terms // 2))
    p1 = (a5[0] * 16, a5[1] * 16)
    p2 = (a239[0] * 4, a239[1] * 4)
    return outward_round(iv_sub(p1, p2), scale=10**24)


def exp_small_rat_iv(y, terms=24):
    """
    Certified interval for exp(y) with |y| <= 1/4 < 1.
    Remainder bound: |R_N(y)| <= |y|^{N+1} / ((N+1)! * (1 - |y|/(N+2))).
    """
    assert isinstance(y, Fraction) and abs(y) <= Fraction(1, 4)
    assert abs(y) < 1
    s = Fraction(1, 1)
    term = Fraction(1, 1)
    for k in range(1, terms + 1):
        term = term * y / k
        s += term
    next_abs = abs(term * y / (terms + 1))
    ratio = abs(y) / (terms + 2)
    assert ratio < 1
    rem = next_abs / (Fraction(1, 1) - ratio)
    return outward_round((s - rem, s + rem), scale=10**24)


def exp_rat_iv(x, terms=24):
    """Certified interval for exp(x) for any rational x via dyadic halving."""
    assert isinstance(x, Fraction)
    k = 0
    y = x
    while abs(y) > Fraction(1, 4):
        y = y / 2
        k += 1
    iv = exp_small_rat_iv(y, terms=terms)
    for _ in range(k):
        iv = outward_round(iv_mul(iv, iv), scale=10**24)
    return assert_positive_iv(iv)


def exp_iv(a, terms=24):
    lo, _ = exp_rat_iv(a[0], terms=terms)
    _, hi = exp_rat_iv(a[1], terms=terms)
    return assert_positive_iv((lo, hi))


def tanh_iv(a, terms=24):
    assert a[0] > 0
    e2_lo = exp_rat_iv(a[0] * 2, terms=terms)[0]
    e2_hi = exp_rat_iv(a[1] * 2, terms=terms)[1]
    lo = (e2_lo - 1) / (e2_lo + 1)
    hi = (e2_hi - 1) / (e2_hi + 1)
    assert 0 < lo <= hi < 1
    return outward_round((lo, hi), scale=10**24)


def cosh_sinh_iv(a, terms=24):
    assert a[0] > 0
    ep = exp_iv(a, terms=terms)
    em = iv_div((Fraction(1, 1), Fraction(1, 1)), ep)
    ch = outward_round(iv_mul((Fraction(1, 2), Fraction(1, 2)), iv_add(ep, em)), scale=10**24)
    sh = outward_round(iv_mul((Fraction(1, 2), Fraction(1, 2)), iv_sub(ep, em)), scale=10**24)
    return ch, sh


def sin_small_rat_iv(y, terms=18):
    """Certified interval for sin(y) for 0 < y < 1 via alternating Taylor series."""
    assert isinstance(y, Fraction) and 0 < y < 1
    s = Fraction(0, 1)
    term = y
    y2 = y * y
    for k in range(terms):
        if k % 2 == 0:
            s += term
        else:
            s -= term
        term = term * y2 / ((2 * k + 2) * (2 * k + 3))
    rem = term
    if terms % 2 == 0:
        return outward_round((s, s + rem), scale=10**24)
    return outward_round((s - rem, s), scale=10**24)


def sin_iv(a, terms=18):
    assert 0 < a[0] <= a[1] < 1
    lo = sin_small_rat_iv(a[0], terms=terms)[0]
    hi = sin_small_rat_iv(a[1], terms=terms)[1]
    assert 0 < lo <= hi < 1
    return (lo, hi)


def neg_log_one_minus_rat_iv(y, terms=42):
    r"""
    Certified interval for -log(1 - y) = sum_{k=1}^\infty y^k / k for 0 < y <= 1/2 < 1.
    Remainder bound: sum_{k=N+1}^\infty y^k / k <= y^{N+1} / ((N+1) * (1 - y)).
    """
    assert isinstance(y, Fraction) and 0 < y <= Fraction(1, 2)
    assert abs(y) < 1
    s = Fraction(0, 1)
    yp = y
    for k in range(1, terms + 1):
        s += yp / k
        yp *= y
    rem = yp / ((terms + 1) * (Fraction(1, 1) - y))
    return outward_round((s, s + rem), scale=10**24)


def neg_log_one_minus_iv(a, terms=42):
    assert 0 < a[0] <= a[1] <= Fraction(1, 2)
    lo = neg_log_one_minus_rat_iv(a[0], terms=terms)[0]
    hi = neg_log_one_minus_rat_iv(a[1], terms=terms)[1]
    assert 0 < lo <= hi
    return (lo, hi)


def psi_strip_iv(t, pi_b, terms=24):
    """
    Certified interval for psi(t) = (pi/2)*t*sqrt(1+t^2) - sinh(pi*t/2).
    Because (sinh(u)^2 - u^2)/u^4 = sum_{k>=2} 2^{2k-1}/(2k)! u^{2k-4} is strictly
    increasing from 1/3 to infinity while 4/pi^2 > 1/3, psi(t) has a unique positive
    root t* where g(t) attains its unique global maximum on (0, infinity).
    """
    assert isinstance(t, Fraction) and t > 0
    u_iv = (pi_b[0] * t / 2, pi_b[1] * t / 2)
    _, sh_iv = cosh_sinh_iv(u_iv, terms=terms)
    sq_iv = sqrt_rat_iv(Fraction(1, 1) + t * t, steps=35)
    term1 = iv_mul(u_iv, sq_iv)
    return iv_sub(term1, sh_iv)


def g_point_iv(t, pi_b, terms=24):
    assert isinstance(t, Fraction) and t > 0
    th = tanh_iv((pi_b[0] * t / 4, pi_b[1] * t / 4), terms=terms)
    sq = sqrt_rat_iv(Fraction(1, 1) + t * t, steps=35)
    fac = ((Fraction(1, 1) + sq[0]) / t, (Fraction(1, 1) + sq[1]) / t)
    return iv_mul(th, fac)


def g_upper_on_interval(a, b, pi_b, terms=24):
    """
    Exact upper bound on g(t) for t in [a, b]:
      sup_{t in [a, b]} g(t) <= tanh(pi*b/4) * (1 + sqrt(1 + a^2)) / a.
    """
    assert 0 < a <= b
    th_hi = tanh_iv((pi_b[0] * b / 4, pi_b[1] * b / 4), terms=terms)[1]
    sq_hi = sqrt_rat_iv(Fraction(1, 1) + a * a, steps=35)[1]
    return th_hi * (Fraction(1, 1) + sq_hi) / a


def phi_alpha_iv(alpha_iv, pi_b, terms=24):
    s_iv = sin_iv(alpha_iv, terms=terms)
    assert s_iv[1] <= Fraction(1, 2)
    nl_iv = neg_log_one_minus_iv(s_iv, terms=42)
    two_alpha = (alpha_iv[0] * 2, alpha_iv[1] * 2)
    arg_iv = iv_mul(iv_div(pi_b, two_alpha), nl_iv)
    th_iv = tanh_iv(arg_iv, terms=terms)
    num = iv_mul(pi_b, s_iv)
    den = iv_mul(two_alpha, th_iv)
    return iv_div(num, den)


def verify_algebraic_identities():
    """Exact-Q verification of core algebraic identities from the paper."""
    for s, K in [
        (Fraction(1, 2), Fraction(3, 2)),
        (Fraction(3, 5), Fraction(7, 4)),
        (Fraction(7, 10), Fraction(11, 5)),
    ]:
        assert 0 < s < 1 and K > 1
        c = (K * K - s * s) / K
        nsq = K * K + s * s
        t00 = s * K - c * s
        t01 = s * s + c * K
        t10 = s * s
        t11 = -s * K
        m00 = (K * t00 - s * t10) / nsq
        m01 = (K * t01 - s * t11) / nsq
        m10 = (s * t00 + K * t10) / nsq
        m11 = (s * t01 + K * t11) / nsq
        assert m00 == 0 and m01 / K == 1 and K * m10 == s * s and m11 == 0

    for A, B in [
        (Fraction(1, 2), Fraction(3, 2)),
        (Fraction(4, 5), Fraction(1, 1)),
        (Fraction(1, 7), Fraction(11, 5)),
        (Fraction(9, 10), Fraction(2, 1)),
    ]:
        lhs = ((2 + A * A + B * B) ** 2 + 4 * (B * B - 1) * (1 - A * A)) - 2 * A * (A + B) * (4 + A * A - B * B)
        rhs = (B - A) * ((A + B) ** 3 + 8 * B)
        assert lhs == rhs and rhs > 0

    for x, b, v in [
        (Fraction(1, 2), Fraction(3, 2), Fraction(1, 4)),
        (Fraction(0, 1), Fraction(2, 1), Fraction(0, 1)),
        (Fraction(5, 3), Fraction(7, 4), Fraction(1, 3)),
    ]:
        u2 = x * x + b * b - 1 + v * v
        assert 2 * (x * x + b * b + 1) - 2 * (u2 + v * v) == 4 * (1 - v * v)


def check_ast_purity(filepath):
    """Self-audit AST: (0, 0, 0) = (float_literals, float_calls, banned_imports)."""
    tree = ast.parse(Path(filepath).read_text(encoding="utf-8"))
    float_lits = 0
    float_calls = 0
    banned_imports = 0
    banned_mods = {"math", "cmath", "numpy", "scipy", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "float":
            float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned_mods:
                    banned_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned_mods:
                banned_imports += 1
    assert (float_lits, float_calls, banned_imports) == (0, 0, 0), (
        f"AST purity violation: {(float_lits, float_calls, banned_imports)}"
    )
    return (float_lits, float_calls, banned_imports)


def fmt_dec(q, digits=12):
    assert q >= 0
    scale = 10 ** digits
    n = (q.numerator * scale) // q.denominator
    whole, frac = divmod(n, scale)
    return f"{whole}.{frac:0{digits}d}"


def fmt_dec_ceil(q, digits=12):
    assert q >= 0
    scale = 10 ** digits
    n = (q.numerator * scale + q.denominator - 1) // q.denominator
    whole, frac = divmod(n, scale)
    return f"{whole}.{frac:0{digits}d}"


def main():
    purity = check_ast_purity(__file__)
    print(f"AST_PURITY={purity}")

    # 1) Pi enclosure and pi^2 < 12 (needed for 4/pi^2 > 1/3 in unimodality of g)
    pi_b = pi_iv(terms=26)
    assert Fraction(31415926535, 10**10) < pi_b[0] <= pi_b[1] < Fraction(31415926536, 10**10)
    assert pi_b[1] * pi_b[1] < Fraction(12, 1)
    print(f"PI_IV=[{fmt_dec(pi_b[0], 12)}, {fmt_dec_ceil(pi_b[1], 12)}]")

    # 2) Exact 2-point unimodality bracket for unique maximizer t* of g(t)
    t_lo = Fraction(76844153447, 10**11)
    t_hi = Fraction(76844153448, 10**11)
    psi_lo = psi_strip_iv(t_lo, pi_b, terms=24)
    psi_hi = psi_strip_iv(t_hi, pi_b, terms=24)
    assert psi_lo[0] > 0, f"Expected psi(t_lo) > 0, got {psi_lo}"
    assert psi_hi[1] < 0, f"Expected psi(t_hi) < 0, got {psi_hi}"
    print(f"T_STAR_BRACKET=[{fmt_dec(t_lo, 11)}, {fmt_dec(t_hi, 11)}]")

    # Because g is strictly increasing on (0, t*] and strictly decreasing on [t*, inf),
    # t* in [t_lo, t_hi] gives exact global enclosure of C(S_0, 2) = g(t*):
    g_lo_pt = g_point_iv(t_lo, pi_b, terms=24)[0]
    g_global_ub = g_upper_on_interval(t_lo, t_hi, pi_b, terms=24)
    assert Fraction(15876592981, 10**10) < g_lo_pt <= g_global_ub < Fraction(15876592982, 10**10)
    print(f"C_S0_2_EXACT_IV=[{fmt_dec(g_lo_pt, 12)}, {fmt_dec_ceil(g_global_ub, 12)}]")

    # 3) Half-strip constant H* = pi / (2 * tanh(pi/2))
    half_pi = (pi_b[0] / 2, pi_b[1] / 2)
    th_half_pi = tanh_iv(half_pi, terms=24)
    h_star = iv_div(half_pi, th_half_pi)
    assert Fraction(17126885749, 10**10) < h_star[0] <= h_star[1] < Fraction(17126885750, 10**10)
    print(f"H_STAR_IV=[{fmt_dec(h_star[0], 12)}, {fmt_dec_ceil(h_star[1], 12)}]")

    # 4) Discontinuity jump gap: H* - C(S_0, 2) > 1/8
    gap_lo = h_star[0] - g_global_ub
    gap_hi = h_star[1] - g_lo_pt
    assert Fraction(1250292768, 10**10) < gap_lo <= gap_hi < Fraction(1250292769, 10**10)
    assert gap_lo > Fraction(1, 8)
    print(f"JUMP_GAP_IV=[{fmt_dec(gap_lo, 12)}, {fmt_dec_ceil(gap_hi, 12)}] > 1/8 = 0.125")

    # 5) Case 1 analytic cutoff for dF/dv < 0 (u >= 2): pi^2 * cosh(pi) / sinh(pi)^2 < 86/100 < 1
    ch_pi, sh_pi = cosh_sinh_iv(pi_b, terms=24)
    pi2 = iv_mul(pi_b, pi_b)
    sh2 = iv_mul(sh_pi, sh_pi)
    cutoff_iv = iv_div(iv_mul(pi2, ch_pi), sh2)
    assert Fraction(85780, 10**5) < cutoff_iv[0] <= cutoff_iv[1] < Fraction(85781, 10**5)
    assert cutoff_iv[1] < Fraction(86, 100) < Fraction(1, 1)
    print(f"DFDV_CUTOFF_IV=[{fmt_dec(cutoff_iv[0], 10)}, {fmt_dec_ceil(cutoff_iv[1], 10)}] < 0.86 < 1")

    # 6) Finite-alpha lower bounds Phi(alpha) for alpha in {pi/180, pi/90, pi/36, pi/18}
    targets = [
        (180, "1deg", Fraction(1708573, 10**6), Fraction(1708574, 10**6)),
        (90, "2deg", Fraction(1704358, 10**6), Fraction(1704359, 10**6)),
        (36, "5deg", Fraction(1691120, 10**6), Fraction(1691121, 10**6)),
        (18, "10deg", Fraction(1667104, 10**6), Fraction(1667105, 10**6)),
    ]
    for denom, label, req_lo, req_hi in targets:
        a_iv = (pi_b[0] / denom, pi_b[1] / denom)
        p_iv = phi_alpha_iv(a_iv, pi_b, terms=22)
        assert req_lo < p_iv[0] <= p_iv[1] < req_hi, f"Phi({label})={p_iv} outside ({req_lo}, {req_hi})"
        assert p_iv[0] > g_global_ub
        print(f"PHI_{label}=[{fmt_dec(p_iv[0], 10)}, {fmt_dec_ceil(p_iv[1], 10)}]")

    # 7) Algebraic identities over exact Q
    verify_algebraic_identities()
    print("ALGEBRAIC_IDENTITIES_PASS")
    print("ZERO_FLOAT_ALL_PASS")


if __name__ == "__main__":
    main()