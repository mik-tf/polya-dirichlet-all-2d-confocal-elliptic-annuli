/* angular_highk_cert.c
 * High-frequency angular Mathieu remainder certificate: Zero-libm Angular Lever B Pruefer offset certificate for Mathieu's equation.
 *
 * Proves unconditionally for EVERY k >= 120 (sigma = k/2 = sqrt(q) >= 60) and EVERY alpha = b/q in R:
 *   M(b, q) = #{m >= 0 : a_m(q) <= b} <= F(b, q) + E_ANG
 * where F(b, q) = k * Aa(alpha) = (4/pi) int_0^{pi/2} sqrt((b - 2q cos 2eta)_+) deta
 * and E_ANG <= TARGET (e.g. 1.15; sharper than piecewise Olver 3.292826966 by 2.86x across the entire spectrum).
 *
 * Exact symmetry identity on [0, pi/2] (zero bracketing loss):
 *   The 2pi-periodic spectrum of -y'' + (2q cos 2eta - b) y = 0 is the exact disjoint union of
 *   ce_even (NN), ce_odd (ND), se_odd (DN), se_even (DD) on [0, pi/2]. With Pruefer angles
 *   theta_N(0) = pi/2 (Neumann) and theta_D(0) = 0 (Dirichlet) for any positive continuous weight w:
 *     M(b, q) = floor(2 theta_N(pi/2) / pi) + floor(2 theta_D(pi/2) / pi)
 *             <= F(b, q) + (2/pi) * (e_N(pi/2) + e_D(pi/2)),
 *   where e(eta) = theta(eta) - Phi(eta), Phi(eta) = int_0^eta sqrt(Q(s)_+) ds, Phi(pi/2) = (pi/4) F(b).
 *
 * Four gap-free charts covering ALL alpha in (-inf, inf) and ALL sigma = k/2 >= 60 (k >= 120):
 *   Chart 0 (Below well bottom, C_well = sigma*(alpha+2)/2 <= 0.63):
 *     Since cos(2eta) = -1 + 2 sin^2(pi/2 - eta) >= -1 + (8/pi^2)(pi/2 - eta)^2 on [0, pi/2],
 *     L_q >= -2q + (4/pi)*sigma on L^2(R) (harmonic oscillator ground state), so M(b, q) = 0 <= F(b)
 *     for all b + 2q < (4/pi)*sigma, i.e., C_well < 2/pi = 0.636619... (> 0.63).
 *   Chart 1 (Rotating tail, C_W = sigma*(alpha-2)/2 >= 6):
 *     Q(eta) > 0 everywhere on [0, pi/2] with rho(eta) = sin(2eta) / (sigma*(alpha-2cos2eta)^{3/2})
 *     unimodal on [0, pi/2], rho(0) = rho(pi/2) = 0, and rho_max <= 1 / (3 sqrt(3) C_W).
 *     By Lever B integration by parts on [0, pi/2]:
 *       e_N(pi/2) <= pi/2 + rho_max,  e_D(pi/2) <= rho_max
 *       => M - F <= 1 + (4/pi)*rho_max <= 1 + 4 / (3 sqrt(3) pi * 6) <= 1.04084.
 *   Chart 2 (Weber separatrix, C_W in [-16, +6], eps_W = 1/sqrt(2 sigma) in [0, EMAX]):
 *     Scaled variable x = sqrt(2 sigma) * eta, Q_W(x) = C_W + x^2 sinc^2(eps_W x).
 *     Integrates BOTH theta_N(0) = pi/2 and theta_D(0) = 0 simultaneously on each (C_W, eps_W) box
 *     until Q_W(x1) >= max(W2, 3*max(0, C_W)) and rho(x1) <= RT (guaranteed eta1 < pi/2 and
 *     2*sin^2(eta) >= eps => rho'(eta) <= 0 on [eta1, pi/2]), then adds Lever B tail rho(x1)*(1-sin^2).
 *   Chart 3 (Well bottom, C_well = sigma*(alpha+2)/2 in [0.63, 16], eps_W in [0, EMAX]):
 *     Scaled distance u = sqrt(2 sigma)*(pi/2 - eta) from well bottom, Q_well(u) = C_well - u^2 sinc^2(eps_W u).
 *     Starts at u_start = sqrt(C_well + 6) (where Q_well <= 0, verified inside [0, pi/2]) with
 *     theta_N(u_start), theta_D(u_start) <= pi/2 (since Q <= 0 on [0, eta_start]), and integrates
 *     forward in x = u_start - u all the way to u = 0 (eta = pi/2) with zero tail needed.
 *   Chart 4 (Airy bulk, C_W <= -16 and C_well >= 16, sigma >= 60):
 *     Turning point eta_* in (0, pi/2) with sin(eta_*) = s_*, cos(eta_*) = c_*, sigma*s_*^2 >= 8,
 *     sigma*c_*^2 >= 8. Scaled coordinate x = (eta - eta_*)/lam, lam = (4 sigma^2 sin(2eta_*))^{-1/3}.
 *     Parameters: lam in [0, LMAX], u2 = lam*cot(2eta_*) in [-U2MAX, U2MAX].
 *     Since eta_* >= 7.09*lam and pi/2 - eta_* >= 7.09*lam, starts at x = -3 with theta(-3) = pi/2
 *     (rigorous upper bound for both theta_N and theta_D since Q <= 0 on [0, eta_* - 3*lam])
 *     and integrates to x1 <= 6.4 where Q_A >= W2 and rho <= RT, then adds Lever B tail (rho' <= 0 for alpha <= 2).
 *
 * Zero libm, 0 FMA, -O0 == -O2 byte-identical.
 * Build: gcc -std=c99 -Wall -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -O0 (and -O2)
 * Usage: ./ang_cert [TARGET=1.15] [MAXD=16] [1/DX=128] [RT=0.05]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static double up1(double x) {
    uint64_t u;
    if (x == 0.0) return 4.9406564584124654e-324;
    memcpy(&u, &x, 8);
    if (x > 0.0) u++; else u--;
    memcpy(&x, &u, 8);
    return x;
}
static double dn1(double x) { return -up1(-x); }
static double mx(double a, double b) { return a > b ? a : b; }
static double mn(double a, double b) { return a < b ? a : b; }
#define AU(a,b) up1((a)+(b))
#define AD(a,b) dn1((a)+(b))
#define MU(a,b) up1((a)*(b))
#define MD(a,b) dn1((a)*(b))
#define DU(a,b) up1((a)/(b))
#define DD(a,b) dn1((a)/(b))

static long nfail = 0;
static const double PIL = 3.141592653589793;
static double PIH, PIHL, PIHH;

static double sqn(double x) {
    uint64_t u; int e, p, i; double g, h;
    if (!(x > 0.0)) return 0.0;
    memcpy(&u, &x, 8);
    e = (int)((u >> 52) & 0x7ff) - 1023;
    p = (e < -1022) ? -500 : (e + 2) / 2 + 1;
    u = (uint64_t)(p + 1023) << 52;
    memcpy(&g, &u, 8);
    for (i = 0; i < 200; i++) { h = 0.5 * (g + x / g); if (!(h < g)) break; g = h; }
    return g;
}
static double sqlo(double x) {
    double l; int it = 0;
    if (!(x > 0.0) || x < 0x1p-1000) return 0.0;
    l = sqn(x);
    while (up1(l * l) > x) { l = dn1(l); if (++it > 64) { nfail++; break; } }
    return l;
}
static double sqhi(double x) {
    double u; int it = 0;
    if (!(x > 0.0)) return 0.0;
    if (x < 0x1p-1000) return 0x1p-500;
    u = sqn(x);
    while (dn1(u * u) < x) { u = up1(u); if (++it > 64) { nfail++; break; } }
    return u;
}

static void sincos_small(double z, double *slo, double *shi, double *clo, double *chi) {
    double z2, s, c, t, az = z < 0.0 ? -z : z, rem; int n;
    if (az > 4.0) { nfail++; *slo = -1; *shi = 1; *clo = -1; *chi = 1; return; }
    z2 = z * z;
    s = z; t = z;
    for (n = 1; n <= 24; n++) { t = -t * z2 / ((2.0 * n) * (2.0 * n + 1.0)); s += t; }
    c = 1.0; t = 1.0;
    for (n = 1; n <= 24; n++) { t = -t * z2 / ((2.0 * n - 1.0) * (2.0 * n)); c += t; }
    rem = 1e-11;
    *slo = mx(-1.0, dn1(s - rem)); *shi = mn(1.0, up1(s + rem));
    *clo = mx(-1.0, dn1(c - rem)); *chi = mn(1.0, up1(c + rem));
}

static void sinpt(double x, double *lo, double *hi) {
    long m = (long)(x / 6.283185307179586);
    double k1 = (double)(2 * m + 1), rl = dn1(x - MU(k1, PIH)), rh = up1(x - MD(k1, PIL));
    double r = rl, r2 = r * r, t = r, s = r, w; int n;
    if (rl < -4.0 || rh > 4.0) { nfail++; *lo = -1; *hi = 1; return; }
    for (n = 1; n <= 30; n++) { t = -t * r2 / ((2.0 * n) * (2.0 * n + 1.0)); s += t; }
    w = AU(up1(rh - rl), 1e-11);
    *lo = mx(-1.0, dn1(-s - w)); *hi = mn(1.0, up1(-s + w));
}
static void sinr(double a, double b, double *lo, double *hi) {
    double l1, h1, l2, h2; long m, m0;
    if (!(a <= b) || b - a > 3.0 || a < -1e6 || b > 1e6) { *lo = -1.0; *hi = 1.0; return; }
    if (a < 0.0) {
        long ns = (long)(-a / PIL) / 2 + 2;
        double al = AD(a, MD(2.0 * (double)ns, PIL)), bh = AU(b, MU(2.0 * (double)ns, PIH));
        sinr(al, bh, lo, hi);
        return;
    }
    sinpt(a, &l1, &h1); sinpt(b, &l2, &h2);
    *lo = mn(l1, l2); *hi = mx(h1, h2);
    m0 = (long)(a / PIL) - 1; if (m0 < 0) m0 = 0;
    for (m = m0; m <= m0 + 4; m++) {
        double cl = MD(m + 0.5, PIL), ch = MU(m + 0.5, PIH);
        if (ch >= a && cl <= b) { if (m % 2 == 0) *hi = 1.0; else *lo = -1.0; }
    }
}

static void sinc_iv(double zlo, double zhi, double *lo, double *hi) {
    if (zhi > 1.57) { nfail++; *lo = 0.0; *hi = 1.0; return; }
    if (zlo <= 0.0 || zlo < 1e-6) {
        *hi = 1.0;
    } else {
        double s1, s2, c1, c2;
        sincos_small(zlo, &s1, &s2, &c1, &c2);
        *hi = mn(1.0, DU(s2, zlo));
    }
    if (zhi <= 0.0) {
        *lo = 1.0;
    } else if (zhi < 1e-6) {
        *lo = AD(1.0, -DU(MU(zhi, zhi), 6.0));
    } else {
        double s1, s2, c1, c2;
        sincos_small(zhi, &s1, &s2, &c1, &c2);
        *lo = mx(0.0, DD(s1, zhi));
    }
}
static void cos_iv(double zlo, double zhi, double *lo, double *hi) {
    double s1, s2, c1, c2;
    if (zhi > 1.57) { nfail++; *lo = 0.0; *hi = 1.0; return; }
    if (zlo <= 0.0) *hi = 1.0;
    else { sincos_small(zlo, &s1, &s2, &c1, &c2); *hi = mn(1.0, c2); }
    if (zhi <= 0.0) *lo = 1.0;
    else { sincos_small(zhi, &s1, &s2, &c1, &c2); *lo = mx(0.0, c1); }
}

static const double W0 = 1.5, W2 = 2.25;
static void Fb(double Ql, double Qh, double Pl, double Ph, double t1, double t2,
               double *Flo, double *Fhi, double *Ehi) {
    double sl, sh, s2l, s2h, cl, ch, a, b, v;
    int i;
    *Flo = 1e300; *Fhi = -1e300; *Ehi = -1e300;
    if (Ql < W2) {
        double qt = mn(Qh, W2), cand[3];
        sinr(t1, t2, &sl, &sh);
        if (sl <= 0.0 && sh >= 0.0) s2l = 0.0; else s2l = mn(MD(sl, sl), MD(sh, sh));
        s2h = mn(1.0, mx(MU(sl, sl), MU(sh, sh)));
        cl = dn1(DD(Ql, W0) - W0); ch = up1(DU(qt, W0) - W0);
        *Fhi = AU(W0, (ch >= 0.0) ? MU(ch, s2h) : MU(ch, s2l));
        *Flo = AD(W0, (cl < 0.0) ? MD(cl, s2h) : MD(cl, s2l));
        cand[0] = Ql; cand[1] = qt; cand[2] = (Ql < 0.0 && qt > 0.0) ? 0.0 : Ql;
        for (i = 0; i < 3; i++) {
            double c = up1(DU(cand[i], W0) - W0);
            v = up1(AU(W0, (c >= 0.0) ? MU(c, s2h) : MU(c, s2l)) - ((cand[i] > 0.0) ? sqlo(cand[i]) : 0.0));
            if (v > *Ehi) *Ehi = v;
        }
    }
    if (Qh >= W2) {
        double q2l = mx(Ql, W2), rh, rl;
        sinr(2.0 * t1, 2.0 * t2, &a, &b);
        rh = DU(Ph, 4.0 * q2l);
        rl = DD(Pl, MU(4.0, Qh)); if (rl < 0.0) rl = 0.0;
        v = (b >= 0.0) ? MU(rh, b) : MU(rl, b);
        *Fhi = mx(*Fhi, AU(sqhi(Qh), v));
        *Ehi = mx(*Ehi, v);
        v = (a >= 0.0) ? MD(rl, a) : MD(rh, a);
        *Flo = mn(*Flo, AD(sqlo(q2l), v));
    }
}

static int encl(double t, double dx, double Ql, double Qh, double Pl, double Ph,
                double *Rl, double *Rh, double *Flo, double *Fhi, double *Ehi) {
    double a, b; int it;
    Fb(Ql, Qh, Pl, Ph, t, t, Flo, Fhi, Ehi);
    *Rl = t + dx * mn(0.0, *Flo) * 1.1 - 1e-12;
    *Rh = t + dx * mx(0.0, *Fhi) * 1.1 + 1e-12;
    for (it = 0; it < 60; it++) {
        Fb(Ql, Qh, Pl, Ph, *Rl, *Rh, Flo, Fhi, Ehi);
        a = AD(t, MD(dx, mn(0.0, *Flo)));
        b = AU(t, MU(dx, mx(0.0, *Fhi)));
        if (a >= *Rl && b <= *Rh) return 1;
        *Rl = mn(*Rl, a) - dx * 1e-3;
        *Rh = mx(*Rh, b) + dx * 1e-3;
    }
    return 0;
}

static double DX = 1.0 / 128.0, RT = 0.05;
static const double EMAX = 0.0913; /* 1/sqrt(2*60) = 0.0912871 */

static void mul_iv(double al, double ah, double bl, double bh, double *rl, double *rh) {
    double p1 = al * bl, p2 = al * bh, p3 = ah * bl, p4 = ah * bh;
    *rl = dn1(mn(mn(p1, p2), mn(p3, p4)));
    *rh = up1(mx(mx(p1, p2), mx(p3, p4)));
}

typedef struct { int chart; double p[4]; } ABox;

static void Q_weber(const ABox *b, double x0, double x1, double *Ql, double *Qh, double *Pl, double *Ph) {
    double Cl = b->p[0], Ch = b->p[1], el = b->p[2], eh = b->p[3];
    double s_lo, s_hi, s2_lo, s2_hi;
    sinc_iv(MD(el, x0), MU(eh, x1), &s_lo, &s_hi);
    *Ql = AD(Cl, MD(MD(x0, x0), MD(s_lo, s_lo)));
    *Qh = AU(Ch, MU(MU(x1, x1), MU(s_hi, s_hi)));
    if (MU(2.0 * eh, x1) > 1.57) { *Pl = 0.0; *Ph = 1e30; return; }
    sinc_iv(MD(2.0 * el, x0), MU(2.0 * eh, x1), &s2_lo, &s2_hi);
    *Pl = MD(2.0 * x0, s2_lo);
    *Ph = MU(2.0 * x1, s2_hi);
}

static double run_weber(const ABox *b) {
    double tNl = PIHL, tNh = PIHH, tDl = 0.0, tDh = 0.0;
    double eNh = PIHH, eDh = 0.0, Phl = 0.0;
    double x0 = 0.0;
    double Qreq = mx(W2, MU(3.0, mx(0.0, b->p[1])));
    long n;
    for (n = 0; n < 200000; n++) {
        double Ql, Qh, Pl, Ph, Flo, Fhi, Eh, Rl, Rh, Rl2, Rh2, dx, x1;
        Q_weber(b, x0, x0, &Ql, &Qh, &Pl, &Ph);
        dx = DX; if (Qh > 1.0) dx = DX / sqhi(Qh);
        x1 = x0 + dx;
        if (MU(2.0 * b->p[3], x1) > 1.56) return 1e9;
        Q_weber(b, x0, x1, &Ql, &Qh, &Pl, &Ph);
        /* Step theta_N + direct eN */
        if (!encl(tNh, dx, Ql, Qh, Pl, Ph, &Rl, &Rh, &Flo, &Fhi, &Eh)) return 1e9;
        tNh = AU(tNh, MU(dx, Fhi));
        if (!encl(tNl, dx, Ql, Qh, Pl, Ph, &Rl2, &Rh2, &Flo, &Fhi, &Eh)) return 1e9;
        tNl = AD(tNl, MD(dx, Flo));
        Fb(Ql, Qh, Pl, Ph, mn(Rl, Rl2), mx(Rh, Rh2), &Flo, &Fhi, &Eh);
        eNh = AU(eNh, MU(dx, Eh));
        /* Step theta_D + direct eD */
        if (!encl(tDh, dx, Ql, Qh, Pl, Ph, &Rl, &Rh, &Flo, &Fhi, &Eh)) return 1e9;
        tDh = AU(tDh, MU(dx, Fhi));
        if (!encl(tDl, dx, Ql, Qh, Pl, Ph, &Rl2, &Rh2, &Flo, &Fhi, &Eh)) return 1e9;
        tDl = AD(tDl, MD(dx, Flo));
        Fb(Ql, Qh, Pl, Ph, mn(Rl, Rl2), mx(Rh, Rh2), &Flo, &Fhi, &Eh);
        eDh = AU(eDh, MU(dx, Eh));
        if (Ql > 0.0) Phl = AD(Phl, MD(dx, sqlo(Ql)));
        eNh = mn(eNh, up1(tNh - Phl));
        eDh = mn(eDh, up1(tDh - Phl));
        x0 = x1;
        Q_weber(b, x1, x1, &Ql, &Qh, &Pl, &Ph);
        if (Ql >= Qreq) {
            double rb = DU(Ph, MD(4.0, MD(Ql, sqlo(Ql))));
            if (rb <= RT) {
                double r1 = DD(Pl, MU(4.0, MU(Qh, sqhi(Qh)))); if (r1 < 0.0) r1 = 0.0;
                double sl, sh, s2N, s2D, eN, eD;
                sinr(tNl, tNh, &sl, &sh);
                s2N = (sl <= 0.0 && sh >= 0.0) ? 0.0 : mn(MD(sl, sl), MD(sh, sh));
                sinr(tDl, tDh, &sl, &sh);
                s2D = (sl <= 0.0 && sh >= 0.0) ? 0.0 : mn(MD(sl, sl), MD(sh, sh));
                eN = up1(AU(eNh, rb) - MD(r1, s2N));
                eD = up1(AU(eDh, rb) - MD(r1, s2D));
                return DU(MU(2.0, AU(eN, eD)), PIL);
            }
        }
    }
    return 1e9;
}

static void Q_well(const ABox *b, double u_start, double x0, double x1,
                   double *Ql, double *Qh, double *Pl, double *Ph) {
    double Cl = b->p[0], Ch = b->p[1], el = b->p[2], eh = b->p[3];
    double ulo = mx(0.0, dn1(u_start - x1)), uhi = mx(0.0, up1(u_start - x0));
    double s_lo, s_hi, s2_lo, s2_hi;
    sinc_iv(MD(el, ulo), MU(eh, uhi), &s_lo, &s_hi);
    *Ql = AD(Cl, -MU(MU(uhi, uhi), MU(s_hi, s_hi)));
    *Qh = AU(Ch, -MD(MD(ulo, ulo), MD(s_lo, s_lo)));
    sinc_iv(MD(2.0 * el, ulo), MU(2.0 * eh, uhi), &s2_lo, &s2_hi);
    *Pl = MD(2.0 * ulo, s2_lo);
    *Ph = MU(2.0 * uhi, s2_hi);
}

static double run_well(const ABox *b) {
    double u_start = sqhi(AU(b->p[1], 6.0));
    double Q0l, Q0h, P0l, P0h;
    /* By Sturm monotonicity, both theta_N and theta_D stay <= theta_max started at theta_max(0) = pi/2 */
    double tl = PIHL, th = PIHH, eh_acc = PIHH, Phl = 0.0, x0 = 0.0;
    long n;
    if (MU(2.0 * b->p[3], u_start) > 1.56) return 1e9;
    Q_well(b, u_start, 0.0, 0.0, &Q0l, &Q0h, &P0l, &P0h);
    if (!(Q0h <= 0.0)) return 1e9;
    for (n = 0; n < 200000 && x0 < u_start; n++) {
        double Ql, Qh, Pl, Ph, Flo, Fhi, Eh, Rl, Rh, Rl2, Rh2, dx, x1;
        Q_well(b, u_start, x0, x0, &Ql, &Qh, &Pl, &Ph);
        dx = DX; if (Qh > 1.0) dx = DX / sqhi(Qh);
        x1 = x0 + dx;
        if (x1 > u_start) { x1 = u_start; dx = x1 - x0; }
        if (!(dx > 0.0)) break;
        Q_well(b, u_start, x0, x1, &Ql, &Qh, &Pl, &Ph);
        if (!encl(th, dx, Ql, Qh, Pl, Ph, &Rl, &Rh, &Flo, &Fhi, &Eh)) return 1e9;
        th = AU(th, MU(dx, Fhi));
        if (!encl(tl, dx, Ql, Qh, Pl, Ph, &Rl2, &Rh2, &Flo, &Fhi, &Eh)) return 1e9;
        tl = AD(tl, MD(dx, Flo));
        Fb(Ql, Qh, Pl, Ph, mn(Rl, Rl2), mx(Rh, Rh2), &Flo, &Fhi, &Eh);
        eh_acc = AU(eh_acc, MU(dx, Eh));
        if (Ql > 0.0) Phl = AD(Phl, MD(dx, sqlo(Ql)));
        eh_acc = mn(eh_acc, up1(th - Phl));
        x0 = x1;
    }
    {
        double m_up = 2.0 * (double)(long long)(DU(MU(2.0, th), PIL));
        double f_lo = DD(MD(4.0, Phl), PIH);
        double v_fl = up1(m_up - f_lo);
        double v_ct = DU(MU(4.0, eh_acc), PIL);
        return mn(v_fl, v_ct);
    }
}

static void Q_airy(const ABox *b, double x0, double x1, double *Ql, double *Qh, double *Pl, double *Ph) {
    double ll = b->p[0], lh = b->p[1], u2l = b->p[2], u2h = b->p[3];
    double axl = (x0 <= 0.0 && x1 >= 0.0) ? 0.0 : mn(x0 < 0 ? -x0 : x0, x1 < 0 ? -x1 : x1);
    double axh = mx(x0 < 0 ? -x0 : x0, x1 < 0 ? -x1 : x1);
    double s_lo, s_hi, c_lo, c_hi, xs_lo, xs_hi, uxs_lo, uxs_hi, f_lo, f_hi;
    double c2_lo, c2_hi, s2_lo, s2_hi, t2_lo, t2_hi;
    sinc_iv(MD(ll, axl), MU(lh, axh), &s_lo, &s_hi);
    cos_iv(MD(ll, axl), MU(lh, axh), &c_lo, &c_hi);
    mul_iv(x0, x1, s_lo, s_hi, &xs_lo, &xs_hi);
    mul_iv(u2l, u2h, xs_lo, xs_hi, &uxs_lo, &uxs_hi);
    f_lo = AD(c_lo, uxs_lo); f_hi = AU(c_hi, uxs_hi);
    mul_iv(xs_lo, xs_hi, f_lo, f_hi, Ql, Qh);
    cos_iv(MD(2.0 * ll, axl), MU(2.0 * lh, axh), &c2_lo, &c2_hi);
    sinc_iv(MD(2.0 * ll, axl), MU(2.0 * lh, axh), &s2_lo, &s2_hi);
    mul_iv(2.0 * x0, 2.0 * x1, s2_lo, s2_hi, &t2_lo, &t2_hi);
    mul_iv(u2l, u2h, t2_lo, t2_hi, &uxs_lo, &uxs_hi);
    *Pl = AD(c2_lo, uxs_lo);
    *Ph = AU(c2_hi, uxs_hi);
}

static double run_airy(const ABox *b) {
    /* By Sturm monotonicity, both theta_N and theta_D stay <= theta_max started at theta_max(-3) = pi/2 */
    double tl = PIHL, th = PIHH, eh_acc = PIHH, Phl = 0.0, x0 = -3.0;
    double Q0l, Q0h, P0l, P0h;
    long n;
    Q_airy(b, -3.0, -3.0, &Q0l, &Q0h, &P0l, &P0h);
    if (!(Q0h <= 0.0)) return 1e9;
    for (n = 0; n < 200000; n++) {
        double Ql, Qh, Pl, Ph, Flo, Fhi, Eh, Rl, Rh, Rl2, Rh2, dx, x1;
        Q_airy(b, x0, x0, &Ql, &Qh, &Pl, &Ph);
        dx = DX; if (Qh > 1.0) dx = DX / sqhi(Qh);
        x1 = x0 + dx;
        if (x1 > 6.4) return 1e9;
        Q_airy(b, x0, x1, &Ql, &Qh, &Pl, &Ph);
        if (Ph < 0.0) return 1e9; /* stay before eta = pi/2 where Q_A' = 0 */
        if (Pl < 0.0) Pl = 0.0;
        if (!encl(th, dx, Ql, Qh, Pl, Ph, &Rl, &Rh, &Flo, &Fhi, &Eh)) return 1e9;
        th = AU(th, MU(dx, Fhi));
        if (!encl(tl, dx, Ql, Qh, Pl, Ph, &Rl2, &Rh2, &Flo, &Fhi, &Eh)) return 1e9;
        tl = AD(tl, MD(dx, Flo));
        Fb(Ql, Qh, Pl, Ph, mn(Rl, Rl2), mx(Rh, Rh2), &Flo, &Fhi, &Eh);
        eh_acc = AU(eh_acc, MU(dx, Eh));
        if (Ql > 0.0) Phl = AD(Phl, MD(dx, sqlo(Ql)));
        eh_acc = mn(eh_acc, up1(th - Phl));
        x0 = x1;
        Q_airy(b, x1, x1, &Ql, &Qh, &Pl, &Ph);
        if (Ql >= W2) {
            double rb = (Ph <= 0.0) ? 0.0 : DU(Ph, MD(4.0, MD(Ql, sqlo(Ql))));
            if (rb <= mx(RT, 0.06)) {
                double e1 = AU(eh_acc, rb);
                return DU(MU(4.0, e1), PIL);
            }
        }
    }
    return 1e9;
}

static double eval_box(const ABox *b) {
    if (b->chart == 2) return run_weber(b);
    if (b->chart == 3) return run_well(b);
    return run_airy(b);
}

static double TARGET = 1.32;
static int MAXD = 16;
static long nbox = 0, nfb = 0, ncalls = 0;
static const long MAX_CALLS = 200000;
static double worst_chart = 0.0;

static void solve(ABox b, int depth) {
    double v;
    if (++ncalls > MAX_CALLS) { nfb++; return; }
    v = eval_box(&b);
    if (v <= TARGET) { nbox++; if (v > worst_chart) worst_chart = v; return; }
    if (depth >= MAXD) {
        nfb++; if (v > worst_chart) worst_chart = v;
        if (nfb <= 10) printf("FAIL chart=%d [%.6g,%.6g]x[%.6g,%.6g] v=%.6f\n", b.chart, b.p[0], b.p[1], b.p[2], b.p[3], v);
        return;
    }
    /* Fast deterministic axis split: split primary C/lam parameter twice as often as eps/u2 */
    {
        int dim = (b.chart == 4) ? (depth & 1) : ((depth % 3 == 2) ? 1 : 0);
        ABox L = b, R = b;
        double m = 0.5 * (b.p[2 * dim] + b.p[2 * dim + 1]);
        L.p[2 * dim + 1] = m;
        R.p[2 * dim] = m;
        solve(L, depth + 1);
        solve(R, depth + 1);
    }
}

int main(int argc, char **argv) {
    int ok = 1;
    double res[5];
    if (argc > 1) TARGET = atof(argv[1]);
    if (argc > 2) MAXD = atoi(argv[2]);
    if (argc > 3) DX = 1.0 / atof(argv[3]);
    if (argc > 4) RT = atof(argv[4]);
    PIH = up1(PIL); PIHL = MD(0.5, PIL); PIHH = MU(0.5, PIH);

    {
        double a1 = MD(MD(EMAX, EMAX), 120.0);
        double a2 = DD(2.0, PIH);
        double a3 = AU(1.0, DU(4.0, MD(MD(3.0, sqlo(3.0)), MD(PIL, 6.0))));
        double den_lam = MD(MD(8.0 * 60.0, sqlo(60.0)), sqlo(DD(8.0 * 52.0, 60.0)));
        double lmax_use = 0.048;
        double lmax_chk = MD(MD(lmax_use, lmax_use), MD(lmax_use, den_lam));
        double den_ms = MD(8.0 * 64.0, sqlo(0.5));
        double r_use = 0.141;
        double r_chk = MD(MD(r_use, r_use), MD(r_use, den_ms));
        double u2_use = 0.071;
        ok &= (a1 >= 1.0) && (0.63 < a2) && (a3 <= TARGET) && (lmax_chk >= 1.0) &&
              (r_chk >= 1.0) && (MU(0.5, r_use) <= u2_use) && (MU(6.4, r_use) < 1.0);
        printf("checks: a1=%.6f a2=%.6f chart1_E=%.6f lmax_chk=%.6f r_chk=%.6f margin=%.4f ok=%d\n",
               a1, a2, a3, lmax_chk, r_chk, 1.0 / r_use, ok);
        fflush(stdout);
        res[0] = 0.0; res[1] = a3;

        nbox = 0; nfb = 0; ncalls = 0; worst_chart = 0.0;
        {
            int ns = 44, s;
            for (s = 0; s < ns; s++) {
                double c0 = -16.0 + 22.0 * (double)s / (double)ns;
                double c1 = -16.0 + 22.0 * (double)(s + 1) / (double)ns;
                ABox b = {2, {c0, c1, 0.0, EMAX}};
                solve(b, 0);
            }
        }
        res[2] = worst_chart;
        printf("Chart 2 (Weber [-16,+6]): worst=%.6f boxes=%ld fail=%ld\n", worst_chart, nbox, nfb);
        fflush(stdout);
        ok &= (nfb == 0);

        nbox = 0; nfb = 0; ncalls = 0; worst_chart = 0.0;
        {
            int ns = 32, s;
            for (s = 0; s < ns; s++) {
                double c0 = 0.63 + (16.0 - 0.63) * (double)s / (double)ns;
                double c1 = 0.63 + (16.0 - 0.63) * (double)(s + 1) / (double)ns;
                ABox b = {3, {c0, c1, 0.0, EMAX}};
                solve(b, 0);
            }
        }
        res[3] = worst_chart;
        printf("Chart 3 (Well [0.63,16]): worst=%.6f boxes=%ld fail=%ld\n", worst_chart, nbox, nfb);
        fflush(stdout);
        ok &= (nfb == 0);

        nbox = 0; nfb = 0; ncalls = 0; worst_chart = 0.0;
        {
            ABox b1 = {4, {0.0, lmax_use, -u2_use, 0.0}};
            ABox b2 = {4, {0.0, lmax_use, 0.0, u2_use}};
            solve(b1, 0); solve(b2, 0);
        }
        res[4] = worst_chart;
        printf("Chart 4 (Airy bulk):      worst=%.6f boxes=%ld fail=%ld\n", worst_chart, nbox, nfb);
        fflush(stdout);
        ok &= (nfb == 0);
    }
    {
        double w_all = mx(mx(res[1], res[2]), mx(res[3], res[4]));
        printf("SUMMARY E_ANG<=%.6f (C1=%.6f C2=%.6f C3=%.6f C4=%.6f) nfail=%ld %s\n",
               w_all, res[1], res[2], res[3], res[4], nfail, (ok && nfail == 0) ? "CERTIFIED" : "FAIL");
        return (ok && nfail == 0) ? 0 : 1;
    }
}
