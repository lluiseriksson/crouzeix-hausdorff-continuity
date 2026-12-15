#!/usr/bin/env python3
"""
50-digit high-precision mpmath verification (HP_ALL_PASS) for:
  "Hausdorff Continuity and Discontinuity of Crouzeix's Constant on Convex Domains"
  Author: Lluis Eriksson
"""

import mpmath as mp

mp.mp.dps = 60


def g_strip(t):
    return mp.tanh(mp.pi * t / 4) * (1 + mp.sqrt(1 + t * t)) / t


def g_strip_deriv(t):
    x = mp.pi * t / 4
    th = mp.tanh(x)
    sech2 = 1 / (mp.cosh(x) ** 2)
    s = mp.sqrt(1 + t * t)
    f1 = (1 + s) / t
    f1p = -(1 + s) / (t * t * s)
    return (mp.pi / 4) * sech2 * f1 + th * f1p


def F_uv(u, v):
    w = mp.mpc(u, v)
    return abs(mp.tanh(mp.pi * w / 4)) * (mp.sqrt(1 - v * v) + mp.sqrt(1 + u * u)) / mp.sqrt(u * u + v * v)


def phi_alpha(alpha):
    sa = mp.sin(alpha)
    return (mp.pi * sa) / (2 * alpha * mp.tanh((mp.pi / (2 * alpha)) * (-mp.log(1 - sa))))


def main():
    t_star = mp.findroot(g_strip_deriv, mp.mpf("0.76844153447"))
    c_strip = g_strip(t_star)
    assert abs(g_strip_deriv(t_star)) < mp.mpf("1e-50")
    print("t_star   =", mp.nstr(t_star, 50))
    print("C(S_0,2) =", mp.nstr(c_strip, 50))

    assert mp.mpf("0.76844153447") < t_star < mp.mpf("0.76844153448")
    assert mp.mpf("1.587659298101") < c_strip < mp.mpf("1.587659298102")
    for dt in [mp.mpf("1e-10"), mp.mpf("-1e-10"), mp.mpf("1e-2"), mp.mpf("-1e-2")]:
        assert g_strip(t_star + dt) < c_strip

    h_star = mp.pi / (2 * mp.tanh(mp.pi / 2))
    print("H_star   =", mp.nstr(h_star, 50))
    assert mp.mpf("1.712688574959") < h_star < mp.mpf("1.712688574960")

    gap = h_star - c_strip
    print("gap      =", mp.nstr(gap, 50))
    assert mp.mpf("0.125029276858") < gap < mp.mpf("0.125029276859")
    assert gap > mp.mpf("0.125")

    s = mp.tanh(mp.pi * t_star / 4)
    c_off = 2 * s / t_star
    norm_phi_A = (c_off + mp.sqrt(4 * s * s + c_off * c_off)) / 2
    assert abs(norm_phi_A - c_strip) < mp.mpf("1e-50")

    max_dfdv = mp.mpf("-1e9")
    for ui in range(0, 41):
        u = mp.mpf(ui) / 5
        for vi in range(1, 20):
            v = mp.mpf(vi) / 20
            x = mp.pi * u / 2
            y = mp.pi * v / 2
            lhs = mp.pi * mp.cosh(x) * mp.sin(y) / (mp.sinh(x) ** 2 + mp.sin(y) ** 2)
            t1 = 2 * v / (u * u + v * v)
            t2 = 2 * v / (mp.sqrt(1 - v * v) * (mp.sqrt(1 - v * v) + mp.sqrt(1 + u * u)))
            deriv = lhs - t1 - t2
            if deriv > max_dfdv:
                max_dfdv = deriv
            assert deriv < 0, f"Monotonicity failed at u={u}, v={v}: {deriv}"
            if u > 0:
                assert F_uv(u, v) < g_strip(u)
            else:
                assert F_uv(u, v) < mp.pi / 2
    print("max_dfdv_on_grid =", mp.nstr(max_dfdv, 15))

    cutoff = (mp.pi ** 2) * mp.cosh(mp.pi) / (mp.sinh(mp.pi) ** 2)
    print("dfdv_u2_cutoff   =", mp.nstr(cutoff, 30))
    assert mp.mpf("0.85780") < cutoff < mp.mpf("0.85781")

    for deg in [1, 2, 5, 10]:
        a = mp.pi * deg / 180
        val = phi_alpha(a)
        print(f"Phi({deg:2d}deg) =", mp.nstr(val, 30))
        assert val > c_strip
    val_tiny = phi_alpha(mp.mpf("1e-12"))
    assert abs(val_tiny - h_star) < mp.mpf("1e-11")

    h_deriv_1 = (mp.pi / 2) * mp.cosh(mp.pi / 2) / (2 * mp.sinh(mp.pi / 2))
    assert abs(2 * h_deriv_1 - h_star) < mp.mpf("1e-50")
    for a_re in [mp.mpf("0.01"), mp.mpf("0.5"), mp.mpf("1.0"), mp.mpf("5.0")]:
        for b_im in [mp.mpf("-0.99"), mp.mpf("-0.5"), mp.mpf("0.0"), mp.mpf("0.5"), mp.mpf("0.99")]:
            w = mp.mpc(a_re, b_im)
            hw = (mp.sinh(mp.pi * w / 2) - mp.sinh(mp.pi / 2)) / (mp.sinh(mp.pi * w / 2) + mp.sinh(mp.pi / 2))
            assert abs(hw) < 1

    print("HP_ALL_PASS")


if __name__ == "__main__":
    main()