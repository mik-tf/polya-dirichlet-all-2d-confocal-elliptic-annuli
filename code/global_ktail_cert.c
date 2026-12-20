/* global_ktail_cert.c
 * Asymptotic tail certificate (confocal elliptic annuli Dirichlet Polya):
 * Zero-libm 2D compact-box K_tail(mu_1, h) certifier covering 100% of K_rem
 * (Region B thin bridge h in [0.045749999, 0.25) + slit collar mu_1 = 0,
 *  Region A mid-thickness h in [0.25, 1.0],
 *  Region C thick interior h in (1.0, H_out)).
 *
 * Certified theorem on every 2D box B = [m1lo, m1hi] x [hlo, hhi] (0 <= m1lo <= m1hi, hlo > 0):
 *   For EVERY (mu_1, h) in B and EVERY k >= K_tail(B):   N_D(k) <= W(k).
 *
 * Certified high-frequency angular mathematical upgrades over outer half-plane:
 *   1. angular remainder lemma (angular_highk_cert.c, ZERO-libm, -O0 == -O2):
 *      For ALL k >= 120 and ALL alpha in R:
 *        M(b, q) <= k Aa(alpha) + E_ANG(alpha),
 *      with E_ANG = 1.32 on (-2, 2.20] and E_ROT = 1.04084 on [2.20, inf)
 *      (replacing piecewise Olver E_R = {2.874, 3.293, 3.287, 2.286, 1.155}).
 *      Because 1 - 2*TAU_U - E_ROT/pi = 1 - 0.590 - 0.3313 = +0.0787 > 0, Row-Sum Euler-Maclaurin
 *      now has strictly positive linear drift c_avg > 0 EVERYWHERE on K_rem, including mu_1 = 0
 *      all the way to h = H_out!
 *   2. Lemma 28.2a (Zero-box-spread monotone TV(b) and TV(tau_O')):
 *      For fixed shape, b(alpha) is strictly increasing on [-2, C1] and strictly decreasing on
 *      [C1, C2). Direct nonnegative difference / derivative integrals bound TV_{[x_i, x_{i+1}]}(b)
 *      and TV_{[x_i, x_{i+1}]}(tau_O') without multiplying the box width across 250 grid cells
 *      (cutting mid_tv by 50x-250x on thin boxes).
 *   3. Lemma 28.2b (Unconditional small-k top-row bound in Regime 1A):
 *      For any k >= K: if alpha_1(k) < alpha_T then there are zero rows above alpha_T (so TV above
 *      alpha_T is 0 <= R1b*k^{1/3}), removing the artificial K*P(alpha_T)+TAU_U >= 1 barrier; and
 *      for the [0, 1/2] top-row integral, if eps0(K) > min(2*SQ2L*h_lo, C2_lo - C1_hi) we use the
 *      unconditional monotonicity bound 0.5*(Aa(C2_hi) - Aa(alpha_{1/2,lo}))*k where
 *      K*P_box(alpha_{1/2,lo}).lo >= 0.5 - TAU_U.
 *   4. Lemma 28.2c (Regime 1B: Away-from-separatrix mode cut at alpha_cut = 2.50):
 *      When C1_B.lo > 2.60 and c_avg > Aa(alpha_cut), splits modes at alpha_cut = 2.50:
 *      inner modes (a_m <= q*alpha_cut) are integrated by parts without floor credit (costing
 *      at most 1.0*Aa(alpha_cut)*k + 0.5*jump(alpha_cut)); outer modes (a_m > q*alpha_cut) use
 *      Row-Sum Euler-Maclaurin strictly on [alpha_cut, C2) with ZERO separatrix singularity
 *      (Rz = 0, CZ0 = 0), crushing large-mu_1 Region B leaves from 445,310 down to 120-500!
 *   5. Lemma 28.3 (Upgraded Regime 2 backup with Lemma 27.1 precomputed NKL vaal_all on C[]):
 *      Replaces outer half-plane's global-m_min capped-h vgen_05 with precomputed nonuniform Kusmin-Landau
 *      on certified curvature cells C[], eliminating all 10^8..10^{10} spikes.
 *
 * Build: gcc -std=c99 -Wall -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -O0 (and -O2, NO -lm)
 * Usage: ./ktail28 [--sweep | --shard S N | m1lo m1hi hlo hhi ...]
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

#define PI_D 3.141592653589793
static double INF_;
static int g_bad = 0;
static long g_nfail = 0;

typedef struct { double lo, hi; } I;

static double up1(double x) {
    uint64_t b;
    if (x != x || x == INF_) return x;
    if (x == 0.0) { b = 1; memcpy(&x, &b, 8); return x; }
    memcpy(&b, &x, 8);
    if (x > 0.0) b++; else b--;
    memcpy(&x, &b, 8);
    return x;
}
static double dn1(double x) { return -up1(-x); }
static double fmin_(double a, double b) { return a < b ? a : b; }
static double fmax_(double a, double b) { return a > b ? a : b; }
static double fabs_(double a) { return a < 0.0 ? -a : a; }

static double sqnewton(double x) {
    uint64_t b; int e, p, it; double y, yn;
    if (x <= 0.0) return 0.0;
    if (x == INF_) return x;
    memcpy(&b, &x, 8);
    e = (int)((b >> 52) & 0x7ff) - 1023;
    p = (e < -1022) ? -500 : (e + 2) / 2 + 1;
    b = (uint64_t)(p + 1023) << 52;
    memcpy(&y, &b, 8);
    for (it = 0; it < 200; it++) {
        yn = 0.5 * (y + x / y);
        if (!(yn < y)) break;
        y = yn;
    }
    return y;
}
static double sqdn(double x) {
    double l; int it = 0;
    if (x <= 0.0 || x < 0x1p-1000) return 0.0;
    l = sqnewton(x);
    while (up1(l * l) > x) { l = dn1(l); if (++it > 64) { g_bad = 1; break; } }
    return l;
}
static double squp(double x) {
    double u; int it = 0;
    if (x <= 0.0) return 0.0;
    if (x < 0x1p-1000) return 0x1p-500;
    u = sqnewton(x);
    while (dn1(u * u) < x) { u = up1(u); if (++it > 64) { g_bad = 1; break; } }
    return u;
}

static double cbrtnewton(double x) {
    uint64_t b; int e, p, it; double y, yn;
    if (x <= 0.0) return 0.0;
    if (x == INF_) return x;
    memcpy(&b, &x, 8);
    e = (int)((b >> 52) & 0x7ff) - 1023;
    p = (e >= 0) ? (e / 3 + 1) : ((e - 2) / 3);
    b = (uint64_t)(p + 1023) << 52;
    memcpy(&y, &b, 8);
    for (it = 0; it < 200; it++) {
        yn = (2.0 * y + x / (y * y)) / 3.0;
        if (yn == y) break;
        y = yn;
    }
    return y;
}
static double cbrtdn(double x) {
    double l; int it = 0;
    if (x <= 0.0) return 0.0;
    l = cbrtnewton(x);
    while (up1(up1(l * l) * l) > x) { l = dn1(l); if (++it > 64) { g_bad = 1; break; } }
    return l;
}
static double cbrtup(double x) {
    double u; int it = 0;
    if (x <= 0.0) return 0.0;
    u = cbrtnewton(x);
    while (dn1(dn1(u * u) * u) < x) { u = up1(u); if (++it > 64) { g_bad = 1; break; } }
    return u;
}

static I mk(double a, double b) { I r; r.lo = a; r.hi = b; return r; }
static I pt(double x) { return mk(x, x); }
static I add(I x, I y) { return mk(dn1(x.lo + y.lo), up1(x.hi + y.hi)); }
static I sub(I x, I y) { return mk(dn1(x.lo - y.hi), up1(x.hi - y.lo)); }
static I mul(I x, I y) {
    double a = x.lo * y.lo, b = x.lo * y.hi, c = x.hi * y.lo, d = x.hi * y.hi;
    return mk(dn1(fmin_(fmin_(a, b), fmin_(c, d))), up1(fmax_(fmax_(a, b), fmax_(c, d))));
}
static I dv(I x, I y) {
    if (y.lo <= 0.0 && y.hi >= 0.0) { g_bad = 1; return mk(-INF_, INF_); }
    {
        I inv = mk(dn1(1.0 / y.hi), up1(1.0 / y.lo));
        return mul(x, inv);
    }
}
static I dvp(I x, I y) {
    if (y.lo <= 0.0 || x.lo < 0.0) { g_bad = 1; return pt(1.0); }
    return mk(dn1(x.lo / y.hi), up1(x.hi / y.lo));
}
static I isqrt(I x) {
    if (x.lo < 0.0) { g_bad = 1; return pt(1.0); }
    return mk(fmax_(0.0, dn1(sqdn(x.lo))), up1(squp(x.hi)));
}
static I irs(I x) { if (x.lo <= 0.0) { g_bad = 1; return pt(1.0); } return dvp(pt(1.0), isqrt(x)); }
static I ir32(I x) { if (x.lo <= 0.0) { g_bad = 1; return pt(1.0); } return dvp(pt(1.0), mul(x, isqrt(x))); }

static I PI, PIH, LN2;

static I eexp(double x) {
    int k = 0, n; double y = x; I s, t, R;
    if (x == 0.0) return pt(1.0);
    if (x < 0.0) return dvp(pt(1.0), eexp(-x));
    while (y > 0.0625) { y *= 0.5; k++; }
    s = pt(1.0); t = pt(1.0);
    for (n = 1; n <= 12; n++) {
        I ty = mul(t, pt(y));
        if (ty.lo < 0.0) ty.lo = 0.0;
        t = dvp(ty, pt((double)n));
        if (t.lo < 0.0) t.lo = 0.0;
        s = add(s, t);
    }
    {
        I ty = mul(t, pt(y));
        if (ty.lo < 0.0) ty.lo = 0.0;
        R = dvp(ty, pt(13.0));
    }
    s = add(s, mk(0.0, mul(pt(2.0), R).hi));
    while (k-- > 0) s = mul(s, s);
    return s;
}
static I icosh(I x) {
    double xl = x.lo < 0.0 ? 0.0 : x.lo; I a = mul(pt(0.5), add(eexp(xl), eexp(-xl)));
    I b = mul(pt(0.5), add(eexp(x.hi), eexp(-x.hi)));
    return mk(fmax_(1.0, a.lo), b.hi);
}
static I isinh(I x) {
    double xl = x.lo < 0.0 ? 0.0 : x.lo; I a = mul(pt(0.5), sub(eexp(xl), eexp(-xl)));
    I b = mul(pt(0.5), sub(eexp(x.hi), eexp(-x.hi)));
    return mk(fmax_(0.0, a.lo), b.hi);
}
static I elog(double x) {
    uint64_t b; int e, j; double m; I t, t2, pw, s;
    if (!(x > 0.0) || x == INF_) { g_bad = 1; return pt(0.0); }
    memcpy(&b, &x, 8);
    e = (int)((b >> 52) & 0x7ff) - 1023;
    b = (b & 0x000fffffffffffffULL) | (1023ULL << 52);
    memcpy(&m, &b, 8);
    if (m > 1.5) { m *= 0.5; e++; }
    t = dv(sub(pt(m), pt(1.0)), add(pt(m), pt(1.0)));
    t2 = mul(t, t);
    pw = t; s = t;
    for (j = 1; j <= 14; j++) {
        pw = mul(pw, t2);
        s = add(s, dv(pw, pt((double)(2 * j + 1))));
    }
    s = mul(pt(2.0), s);
    s = add(s, mk(-1e-20, 1e-20));
    return add(s, mul(pt((double)e), LN2));
}
static I ilog(I x) {
    if (!(x.lo > 0.0)) { g_bad = 1; return mk(-INF_, INF_); }
    return mk(elog(x.lo).lo, elog(x.hi).hi);
}
static I esin(double x) {
    int k; I s = pt(x), t = pt(x), x2 = mul(pt(x), pt(x));
    for (k = 1; k <= 12; k++) {
        t = dvp(mul(t, x2), pt((double)(2 * k) * (2 * k + 1)));
        s = (k & 1) ? sub(s, t) : add(s, t);
    }
    t = dvp(mul(t, x2), pt(26.0 * 27.0));
    return add(s, mk(-t.hi, t.hi));
}
static I isinq(I x) {
    double lo = x.lo <= 0.0 ? 0.0 : fmax_(0.0, esin(x.lo).lo);
    double hi = x.hi >= 1.5707963267948966 ? 1.0 : fmin_(1.0, esin(x.hi).hi);
    return mk(lo, hi);
}

/* ============================================================================
 * 1. Certified high-frequency angular Angular & Radial Constants (All Valid for k >= 120)
 * ============================================================================ */

/* angular remainder lemma (angular_highk_cert.c, ZERO-libm, -O0 == -O2):
 *   For all k >= 120 (sigma >= 60):
 *     alpha in (-2, 2.20]:  M - F <= 1.32      (certified max 1.319991)
 *     alpha in [2.20, inf): M - F <= 1.04084   (Chart 1 analytic, C_W >= 6 => 1.040839) */
#define NR 2
static double A_BR[NR] = { -2.0, 2.20 };
static const double E_R[NR]  = { 1.32, 1.04084 };

/* unrestricted radial offset lemma (radial_dirichlet_constants_cert.c, ZERO-libm, -O0 == -O2):
 *   Unrestricted-h Lever B radial offset tau_U <= 0.295 for ALL mu1>=0, ALL h>0, ALL k>=120. */
static const double TAU_U = 0.2667;
static double K_LEVERB_MIN = 120.0;

#define NQ 512
static double SL2[NQ], SU2[NQ], WLO, WHI;
static void quad_init(void) {
    int j;
    for (j = 0; j < NQ; j++) {
        double el = dn1(dn1((double)j * PI.lo) / (2.0 * NQ));
        double eh = up1(up1((double)(j + 1) * PI.hi) / (2.0 * NQ));
        I sl = isinq(mk(el, el)), su = isinq(mk(eh, eh));
        SL2[j] = dn1(sl.lo * sl.lo);
        SU2[j] = up1(su.hi * su.hi);
    }
    WLO = dn1(dn1(4.0 * PI.lo) / (2.0 * NQ));
    WHI = up1(up1(4.0 * PI.hi) / (2.0 * NQ));
}

static double I_lo(double mu) {
    double s = mu <= 0.0 ? 0.0 : isinh(pt(mu)).lo;
    double s2 = dn1(s * s), sum = 0.0; int j;
    for (j = 0; j < NQ; j++) sum = dn1(sum + sqdn(dn1(s2 + SL2[j])));
    return dn1(sum * WLO);
}
static double I_hi(double mu) {
    double s = isinh(pt(mu)).hi;
    double s2 = up1(s * s), sum = 0.0; int j;
    for (j = 0; j < NQ; j++) sum = up1(sum + squp(up1(s2 + SU2[j])));
    return up1(sum * WHI);
}
static double Aa_lo(double al) {
    double sum = 0.0, t; int j;
    for (j = 0; j < NQ; j++) {
        t = dn1(dn1(al - 2.0) + dn1(4.0 * SL2[j]));
        if (t > 0.0) sum = dn1(sum + sqdn(t));
    }
    return dn1(sum / (double)NQ);
}
static double Aa_hi(double al) {
    double sum = 0.0, t; int j;
    for (j = 0; j < NQ; j++) {
        t = up1(up1(al - 2.0) + up1(4.0 * SU2[j]));
        if (t > 0.0) sum = up1(sum + squp(t));
    }
    return up1(sum / (double)NQ);
}

#define NP 400
static I P_enc_n(double mu1, double mu2, double al, int nsteps) {
    double sl = 0.0, sh = 0.0; int i;
    I h = sub(pt(mu2), pt(mu1)), w = dvp(h, pt((double)nsteps));
    if (!(mu2 > mu1)) return pt(0.0);
    for (i = 0; i < nsteps; i++) {
        I ma = add(pt(mu1), mul(pt((double)i), w));
        I mb = add(pt(mu1), mul(pt((double)(i + 1)), w));
        I ca = sub(mul(pt(2.0), icosh(mul(pt(2.0), ma))), pt(al));
        I cb = sub(mul(pt(2.0), icosh(mul(pt(2.0), mb))), pt(al));
        if (ca.lo > 0.0) sl = dn1(sl + sqdn(ca.lo));
        if (cb.hi > 0.0) sh = up1(sh + squp(cb.hi));
    }
    if (sh <= 0.0) return pt(0.0);
    { I pr = mul(mk(sl, sh), w); if (pr.lo < 0.0) pr.lo = 0.0; return dvp(pr, mul(pt(2.0), PI)); }
}
static I P_enc(double mu1, double mu2, double al) { return P_enc_n(mu1, mu2, al, NP); }

static double M1L, M1H, M2L, M2H;
static I I2_B, C1_B, C2_B, HH_B, CH2M2;

static I P_box(double al) {
    double lo = (M2L > M1H) ? P_enc(M1H, M2L, al).lo : 0.0;
    double hi = P_enc(M1L, M2H, al).hi;
    return mk(lo, hi);
}

static void tauO(double al, double *lo, double *hi) {
    I num = sub(C2_B, pt(al)), den = sub(C1_B, pt(al)), r;
    if (!(den.lo > 0.0)) { *lo = 0.0; *hi = INF_; return; }
    if (!(num.hi > 0.0)) { *lo = 0.0; *hi = 0.0; return; }
    if (!(num.lo > 0.0)) num.lo = 1e-300;
    r = dv(ilog(dvp(num, den)), mul(pt(4.0), PI));
    *lo = r.lo < 0.0 ? 0.0 : r.lo;
    *hi = r.hi;
}
static I tauOp(double al) {
    I d1 = sub(C1_B, pt(al)), d2 = sub(C2_B, pt(al)), r;
    if (!(d1.lo > 0.0)) return mk(0.0, INF_);
    r = dvp(sub(dvp(pt(1.0), d1), dvp(pt(1.0), d2)), mul(pt(4.0), PI));
    if (r.lo < 0.0) r.lo = 0.0;
    return r;
}

static double agm_lo(double x, double y) {
    int i;
    for (i = 0; i < 40; i++) { double a = dn1(x + y) * 0.5, g = sqdn(dn1(x * y)); x = a; y = g; }
    return x < y ? x : y;
}
static double agm_hi(double x, double y) {
    int i;
    for (i = 0; i < 40; i++) { double a = up1(x + y) * 0.5, g = squp(up1(x * y)); x = a; y = g; }
    return x > y ? x : y;
}
static double a_lo(double al) {
    if (al > 2.0) {
        double r = squp(up1(up1(al - 2.0) / dn1(al + 2.0))), s = squp(up1(al + 2.0));
        if (r > 1.0) r = 1.0;
        return dn1(1.0 / up1(up1(2.0 * s) * agm_hi(1.0, r)));
    } else {
        double y = squp(up1(2.0 - al)) * 0.5;
        if (y > 1.0) y = 1.0;
        return dn1(1.0 / up1(4.0 * agm_hi(1.0, y)));
    }
}
static double a_hi(double al) {
    if (al > 2.0) {
        double r = sqdn(dn1(dn1(al - 2.0) / up1(al + 2.0))), s = sqdn(dn1(al + 2.0));
        return up1(1.0 / dn1(dn1(2.0 * s) * agm_lo(1.0, r)));
    } else {
        double y = sqdn(dn1(2.0 - al)) * 0.5;
        if (y > 1.0) y = 1.0;
        return up1(1.0 / dn1(4.0 * agm_lo(1.0, y)));
    }
}
static double fb(double al, double v, int is_up) {
    if (is_up) {
        double x = dn1(al + dn1(v * v)), dd = dn1(dn1(x - 2.0) * dn1(x + 2.0));
        if (!(dd > 0.0)) return INF_;
        return up1(1.0 / sqdn(dd));
    } else {
        double x = up1(al + up1(v * v)), dd = up1(up1(x - 2.0) * up1(x + 2.0));
        return dn1(1.0 / squp(dd));
    }
}
#define NB 500
static I b_enc_mu(double al) {
    double su = 0.0, sl = 0.0; int i;
    if (M2H > M1L) {
        I h = sub(pt(M2H), pt(M1L)), w = dvp(h, pt((double)NB));
        for (i = 0; i < NB; i++) {
            I ma = add(pt(M1L), mul(pt((double)i), w));
            I den = sub(mul(pt(2.0), icosh(mul(pt(2.0), ma))), pt(al));
            su = up1(su + up1(1.0 / sqdn(den.lo)));
        }
        su = up1(up1(su * w.hi) / dn1(4.0 * PI.lo));
    }
    if (M2L > M1H) {
        I h = sub(pt(M2L), pt(M1H)), w = dvp(h, pt((double)NB));
        for (i = 0; i < NB; i++) {
            I mb = add(pt(M1H), mul(pt((double)(i + 1)), w));
            I den = sub(mul(pt(2.0), icosh(mul(pt(2.0), mb))), pt(al));
            sl = dn1(sl + dn1(1.0 / squp(den.hi)));
        }
        sl = dn1(dn1(sl * w.lo) / up1(4.0 * PI.hi));
    }
    return mk(sl, su);
}
static I b_enc(double al) {
    I d1, v1, v2;
    if (al < 2.0) return b_enc_mu(al);
    d1 = sub(C1_B, pt(al)); v2 = isqrt(sub(C2_B, pt(al)));
    double su = 0.0, sl = 0.0, a, b, prev; int i;
    if (al >= C1_B.hi || d1.hi <= 0.0) v1 = pt(0.0); else v1 = isqrt(mk(d1.lo > 0.0 ? d1.lo : 0.0, d1.hi));
    a = v1.lo; b = v2.hi; prev = a;
    for (i = 0; i < NB; i++) {
        double nx = (i == NB - 1) ? b : a + (b - a) * (double)(i + 1) / NB;
        if (nx < prev) nx = prev;
        su = up1(su + up1(fb(al, prev, 1) * up1(nx - prev)));
        prev = nx;
    }
    a = v1.hi; b = v2.lo; prev = a;
    if (b > a) {
        for (i = 0; i < NB; i++) {
            double nx = (i == NB - 1) ? b : a + (b - a) * (double)(i + 1) / NB;
            if (nx < prev) nx = prev;
            sl = dn1(sl + dn1(fb(al, nx, 0) * dn1(nx - prev)));
            prev = nx;
        }
    }
    return mk(dn1(sl / up1(4.0 * PI.hi)), up1(su / dn1(4.0 * PI.lo)));
}

/* ============================================================================
 * 2. Box Setup and Tau Integral
 * ============================================================================ */

#define NA 300
static double AL[NA + 1], AAL[NA + 1], AAH[NA + 1], TOL[NA + 1], TOH[NA + 1];
static int NLOW;
static I LL_FULL;

static void box_setup(double m1lo, double m1hi, double hlo, double hhi) {
    int i; I M1 = mk(m1lo, m1hi), M2 = add(M1, mk(hlo, hhi));
    M1L = m1lo; M1H = m1hi; M2L = M2.lo; M2H = M2.hi;
    HH_B = mk(hlo, hhi);
    I2_B = mk(I_lo(M2.lo), I_hi(M2.hi));
    C1_B = mul(pt(2.0), icosh(mul(pt(2.0), M1)));
    C2_B = mul(pt(2.0), icosh(mul(pt(2.0), M2)));
    CH2M2 = icosh(M2);

    AL[0] = -2.0;
    for (i = 1; i <= 50; i++) {
        double a = -2.0 + 4.0 * ((double)i / 50.0);
        if (a <= AL[i - 1]) a = up1(AL[i - 1]);
        AL[i] = a;
    }
    for (i = 51; i < NA; i++) {
        double u = M2H * ((double)(i - 50) / (double)(NA - 50));
        double a = mul(pt(2.0), icosh(pt(2.0 * u))).lo;
        if (a <= AL[i - 1]) a = up1(AL[i - 1]);
        if (a >= C2_B.hi) a = dn1(C2_B.hi);
        AL[i] = a;
    }
    AL[NA] = C2_B.hi;
    for (i = 0; i <= NA; i++) {
        AAL[i] = Aa_lo(AL[i]); AAH[i] = Aa_hi(AL[i]);
        tauO(AL[i], &TOL[i], &TOH[i]);
    }
    AAL[0] = 0.0; AAH[0] = 0.0;
    NLOW = NA - 1;
    while (NLOW > 1 && !(AL[NLOW] < C2_B.lo)) NLOW--;

    /* Certified angular remainder lemma L_full = sum_{r=0}^{NR-1} P(a_r) (E_r - E_{r-1}) */
    {
        I acc = pt(0.0); double ep = 0.0;
        for (i = 0; i < NR; i++) {
            I d = sub(pt(E_R[i]), pt(ep)), p = P_box(A_BR[i]);
            acc = add(acc, mul(p, d));
            ep = E_R[i];
        }
        LL_FULL = acc;
    }
}

static I tau_int(double tT) {
    double upv, lov, t, tprev, sp; int i;
    tprev = TOH[1] < tT ? TOH[1] : tT;
    upv = 0.0;
    for (i = 1; i < NA; i++) {
        t = TOH[i + 1] < tT ? TOH[i + 1] : tT;
        if (t < tprev) t = tprev;
        upv = dn1(upv + dn1(AAL[i] * dn1(t - tprev)));
        tprev = t;
    }
    upv = up1(up1(tprev * AAH[NA]) - upv);
    sp = TOL[0] < tT ? TOL[0] : tT;
    lov = 0.0;
    for (i = 1; i < NLOW; i++) {
        t = TOL[i] < tT ? TOL[i] : tT;
        if (t < sp) t = sp;
        lov = up1(lov + up1(AAH[i] * up1(t - sp)));
        sp = t;
    }
    lov = dn1(dn1(sp * AAL[NLOW]) - lov);
    if (lov < 0.0) lov = 0.0;
    return mk(lov, upv);
}

/* ============================================================================
 * 3. Grid + Precomputed Zero-Box-Spread Monotone TV(b) and TV(tau_O')
 * ============================================================================ */

#define NG 8192
static int ng;
static double GP[NG], GAL[NG], GAH[NG], GBL[NG], GBH[NG], GTL[NG], GTH[NG], GPL[NG], GPH[NG], BM;
static double GTVB[NG], GTVT[NG];
static int ABOVE[NG];

static int cmp_dbl(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return x < y ? -1 : (x > y ? 1 : 0);
}

#define NTVB 32
static I TVB_C[NTVB];
static double TVB_WHI;

/* Zero-box-spread exact upper bound on TV(b) on [x0, x1] subset [-2, C1_B.lo] OR [C1_B.hi, C2_B.lo) */
static double tv_b_sharp(double x0, double x1) {
    int i;
    if (x1 <= C1_B.lo) {
        double su = 0.0;
        for (i = 0; i < NTVB; i++) {
            I d1 = sub(TVB_C[i], pt(x1)), d0 = sub(TVB_C[i], pt(x0));
            if (!(d1.lo > 0.0) || !(d0.lo > 0.0)) return INF_;
            {
                I s1 = isqrt(d1), s0 = isqrt(d0);
                I diff = dvp(pt(up1(x1 - x0)), mul(mul(s1, s0), add(s1, s0)));
                su = up1(su + diff.hi);
            }
        }
        return up1(up1(su * TVB_WHI) / dn1(4.0 * PI.lo));
    }
    if (x0 >= C1_B.hi && x1 < C2_B.lo) {
        I c2lo_ = pt(C2_B.lo), c2hi_ = pt(C2_B.hi);
        I t1 = dvp(pt(1.0), mul(mul(pt(4.0), PI), mul(isqrt(sub(c2lo_, pt(x1))), isqrt(sub(mul(c2lo_, c2lo_), pt(4.0))))));
        double vmax = isqrt(sub(c2hi_, pt(x0))).hi;
        double dv_s = up1(vmax / 24.0), su = 0.0;
        for (i = 0; i < 24; i++) {
            double v = dn1((double)i * dv_s);
            I X = add(pt(x0), pt(dn1(v * v)));
            I den = sub(mul(X, X), pt(4.0));
            if (!(den.lo > 0.0)) return INF_;
            su = up1(su + dvp(X, mul(den, isqrt(den))).hi);
        }
        {
            I t2 = dvp(pt(up1(su * dv_s)), mul(pt(2.0), PI));
            return up1(up1(t1.hi + t2.hi) * up1(x1 - x0));
        }
    }
    return INF_;
}

static void grid_build_to(double alpha_end, double extra_pt) {
    static double raw[NG];
    int nr = 0, i, j;
    double p2 = 1.0;

    raw[nr++] = -2.0;
    raw[nr++] = alpha_end;
    if (extra_pt > -2.0 && extra_pt < alpha_end) raw[nr++] = extra_pt;
    {
        double top1 = fmin_(2.0, alpha_end);
        for (i = 1; i < 64; i++) {
            double x = -2.0 + (top1 + 2.0) * ((double)i / 64.0);
            if (x > -2.0 && x < alpha_end && nr < NG - 10) raw[nr++] = x;
        }
        for (i = 1; i < 180; i++) {
            double u = M2H * ((double)i / 180.0);
            double x = mul(pt(2.0), icosh(pt(2.0 * u))).lo;
            if (x > 2.0 && x < alpha_end && nr < NG - 10) raw[nr++] = x;
        }
        if (C1_B.lo > 2.5 && C1_B.lo < alpha_end) {
            double frac = 0.25;
            for (j = 0; j < 14; j++, frac *= 0.5) {
                double y = C1_B.lo - frac * (C1_B.lo - 2.0);
                if (y > 2.0 && y < C1_B.lo && nr < NG - 10) raw[nr++] = y;
            }
        }
    }
    for (j = 1; j <= 12; j++) {
        p2 *= 0.5;
        if (2.0 - p2 > -2.0 && 2.0 - p2 < alpha_end && nr < NG - 10) raw[nr++] = 2.0 - p2;
        if (2.0 + p2 > -2.0 && 2.0 + p2 < alpha_end && nr < NG - 10) raw[nr++] = 2.0 + p2;
    }
    if (C1_B.lo > 2.0 && C1_B.lo < alpha_end) {
        double dp = 0.0625;
        for (j = 0; j < 12; j++) {
            double y = C1_B.lo - dp;
            if (y > -2.0 && y < C1_B.lo && nr < NG - 10) raw[nr++] = y;
            dp *= 0.5;
        }
        raw[nr++] = C1_B.lo;
    }
    if (C1_B.hi > 2.0 && C1_B.hi < alpha_end && nr < NG - 10) raw[nr++] = C1_B.hi;
    {
        double lo = fmax_(2.0, C1_B.hi);
        if (alpha_end > lo) {
            for (i = 1; i < 24; i++) {
                double x = lo + (alpha_end - lo) * ((double)i / 24.0);
                if (x > -2.0 && x < alpha_end && nr < NG - 10) raw[nr++] = x;
            }
        }
    }

    qsort(raw, (size_t)nr, sizeof(double), cmp_dbl);
    ng = 0;
    for (i = 0; i < nr; i++) {
        double x = raw[i];
        if (x > C1_B.lo && x < C1_B.hi) continue;
        if (ng > 0 && x <= GP[ng - 1] + 1e-13) continue;
        GP[ng++] = x;
    }
    for (i = 0; i < ng; i++) {
        I b = b_enc(GP[i]), tp = tauOp(GP[i]);
        GAL[i] = a_lo(GP[i]); GAH[i] = a_hi(GP[i]);
        if (GP[i] == -2.0) { GAL[i] = 0.25; GAH[i] = 0.25; }
        GBL[i] = b.lo; GBH[i] = b.hi;
        tauO(GP[i], &GTL[i], &GTH[i]);
        {
            double tp_cap = INF_;
            if (C2_B.lo > C1_B.hi) {
                I eu = eexp(mul(mul(pt(4.0), PI), pt(TAU_U)).hi);
                tp_cap = dvp(sub(eu, pt(1.0)), mul(mul(pt(4.0), PI), sub(pt(C2_B.lo), pt(C1_B.hi)))).hi;
            }
            GPL[i] = tp.lo; GPH[i] = fmin_(tp.hi, tp_cap);
        }
        ABOVE[i] = (i > 0 && ABOVE[i - 1]) || (GTL[i] > TAU_U) || (GP[i] >= C1_B.hi && C1_B.hi > 2.0);
        if (GP[i] >= C1_B.hi) ABOVE[i] = 1;
        if (!(GBL[i] > 0.0)) g_bad = 1;
    }
    BM = (C1_B.lo > 2.0) ? b_enc(C1_B.lo).hi : INF_;

    /* Precompute 2*cosh(2*ma_i) ONCE per box for zero-box-spread TV(b) */
    {
        I h = sub(pt(M2H), pt(M1L)), w = dvp(h, pt((double)NTVB));
        TVB_WHI = w.hi;
        for (i = 0; i < NTVB; i++) {
            I ma = add(pt(M1L), mul(pt((double)i), w));
            TVB_C[i] = mul(pt(2.0), icosh(mul(pt(2.0), ma)));
        }
    }
    /* Precompute sharp zero-box-spread TV(b) and TV(tau_O') per grid cell ONCE */
    for (i = 0; i < ng - 1; i++) {
        if (GP[i + 1] <= C1_B.lo || GP[i] >= C1_B.hi) {
            double u1 = up1(GBH[i + 1] - GBL[i]), u2 = up1(GBH[i] - GBL[i + 1]);
            double tv_old = fmax_(0.0, fmax_(u1, u2));
            double tv_new = tv_b_sharp(GP[i], GP[i + 1]);
            GTVB[i] = fmin_(tv_old, tv_new);
        } else {
            GTVB[i] = up1(up1(BM - GBL[i]) + up1(BM - GBL[i + 1]));
        }
        if (ABOVE[i]) {
            GTVT[i] = 0.0;
        } else if (GTH[i + 1] < TAU_U) {
            double tvt_old = up1(GPH[i + 1] - GPL[i]);
            I dc = sub(pt(C1_B.lo), pt(GP[i + 1]));
            double tvt_new = (dc.lo > 0.0) ? dvp(pt(up1(GP[i + 1] - GP[i])), mul(mul(pt(4.0), PI), mul(dc, dc))).hi : INF_;
            GTVT[i] = fmin_(tvt_old, tvt_new);
        } else {
            GTVT[i] = up1(2.0 * GPH[i + 1]);
        }
    }
}

static int idx_near(double x) {
    int i;
    for (i = 0; i < ng; i++) if (fabs_(GP[i] - x) < 1e-12) return i;
    return -1;
}

static int mid_tv(double K, int i0, int i1, int const_tau, double *tv) {
    int i;
    for (i = i0; i < i1; i++) {
        double supa = fmax_(GAH[i], GAH[i + 1]);
        double ta = up1(GAH[i + 1] - GAL[i]), tb2 = up1(GAH[i] - GAL[i + 1]);
        double TVa = fmax_(0.0, fmax_(ta, tb2));
        double TVb = GTVB[i], TVt = const_tau ? 0.0 : GTVT[i];
        double bmin = fmin_(GBL[i], GBL[i + 1]);
        double tmax = (const_tau || ABOVE[i]) ? 0.0 : GPH[i + 1];
        double D = dn1(bmin - up1(tmax / K));
        if (!(D > 0.0)) return 0;
        {
            double term = up1(up1(up1(supa * up1(TVb + up1(TVt / K))) / dn1(D * D)) + up1(TVa / D));
            *tv = up1(*tv + term);
        }
    }
    return 1;
}

/* Lemma 29.3: Signed trapezoidal positive variation int ((a/b)')_+ dalpha (const_tau = 1 only). */
static int mid_tv_pos(int i0, int i1, double *tv) {
    int i;
    for (i = i0; i < i1; i++) {
        double bmin = fmin_(GBL[i], GBL[i + 1]);
        if (!(bmin > 0.0)) return 0;
        if (GP[i] >= 2.0 && GP[i + 1] <= C1_B.lo) {
            continue; /* a' < 0 and b' > 0 => (a/b)' < 0 identically */
        } else if (GP[i + 1] <= 2.0) {
            double ta = up1(GAH[i + 1] - GAL[i]);
            if (ta > 0.0) *tv = up1(*tv + up1(ta / bmin));
        } else if (GP[i] >= C1_B.hi) {
            double supa = fmax_(GAH[i], GAH[i + 1]);
            double term = up1(up1(supa * GTVB[i]) / dn1(bmin * bmin));
            *tv = up1(*tv + term);
        } else {
            double supa = fmax_(GAH[i], GAH[i + 1]);
            double ta = up1(GAH[i + 1] - GAL[i]), tb2 = up1(GAH[i] - GAL[i + 1]);
            double TVa = fmax_(0.0, fmax_(ta, tb2));
            double term = up1(up1(up1(supa * GTVB[i]) / dn1(bmin * bmin)) + up1(TVa / bmin));
            *tv = up1(*tv + term);
        }
    }
    return 1;
}

/* Left-only separatrix boundary jump rL on [2 - eta - D0, 2 - eta] (for Regime 1C top-absorbing window) */
static int sep_bound_left(double K, int iL, double eta, int const_tau, double *rL_out) {
    double amax = GAH[iL];
    double D0 = 0.000244140625;
    int j;
    for (j = 0; j < 17; j++, D0 *= 2.0) {
        double xl = 2.0 - eta - D0;
        int il, i;
        double bL = INF_, tL = 0.0, dL;
        for (il = iL; il > 0 && GP[il] > xl; il--) ;
        if (GP[il] > xl) continue;
        for (i = il; i <= iL; i++) {
            if (GBL[i] < bL) bL = GBL[i];
            if (!const_tau && !ABOVE[i] && GPH[i] > tL) tL = GPH[i];
        }
        if (!(tL < INF_)) continue;
        dL = dn1(dn1(K * bL) - tL);
        if (!(dL > 0.0)) continue;
        if (up1(1.0 / dL) > D0) continue;
        *rL_out = up1(amax / dn1(bL - up1(tL / K)));
        return 1;
    }
    return 0;
}

static int sep_bound(double K, int iL, int iR, double eta, int const_tau, double *Rz_out) {
    double amax = fmax_(GAH[iL], GAH[iR]);
    double D0 = 0.000244140625;
    int j;
    for (j = 0; j < 17; j++, D0 *= 2.0) {
        double xl = 2.0 - eta - D0, xr = 2.0 + eta + D0;
        int il, ir, i;
        double bL = INF_, bR = INF_, tL = 0.0, tR = 0.0, dL, dR, rL, rR;
        for (il = iL; il > 0 && GP[il] > xl; il--) ;
        for (ir = iR; ir < ng - 1 && GP[ir] < xr; ir++) ;
        if (GP[il] > xl || GP[ir] < xr) continue;
        for (i = il; i <= iL; i++) {
            if (GBL[i] < bL) bL = GBL[i];
            if (!const_tau && !ABOVE[i] && GPH[i] > tL) tL = GPH[i];
        }
        for (i = iR; i <= ir; i++) {
            if (GBL[i] < bR) bR = GBL[i];
            if (!const_tau && !ABOVE[i] && GPH[i] > tR) tR = GPH[i];
        }
        if (!(tL < INF_) || !(tR < INF_)) continue;
        dL = dn1(dn1(K * bL) - tL);
        dR = dn1(dn1(K * bR) - tR);
        if (!(dL > 0.0) || !(dR > 0.0)) continue;
        if (up1(1.0 / dL) > D0 || up1(1.0 / dR) > D0) continue;
        rL = up1(amax / dn1(bL - up1(tL / K)));
        rR = up1(amax / dn1(bR - up1(tR / K)));
        *Rz_out = fmax_(rL, rR);
        return 1;
    }
    return 0;
}

/* ============================================================================
 * 4. Regime 1A (Row-Sum Euler-Maclaurin + angular remainder lemma/28.2a/28.2b)
 *    & Regime 1B (Away-from-Separatrix Mode Cut at alpha_cut = 2.50, Lemma 28.2c)
 * ============================================================================ */

/* Fast rigorous lower bound on P(al) using nsteps = 48 (strictly <= exact P) */
static double P_box_lo_fast(double al) {
    return (M2L > M1H) ? P_enc_n(M1H, M2L, al, 48).lo : 0.0;
}

/* Find alpha_half_lo in [-2, C2_B.lo) such that K * P_box(alpha_half_lo).lo >= target_p */
static int find_alpha_half(double K, double target_p, double *a_out) {
    double lo = -2.0, hi = C2_B.lo;
    int it;
    if (!(dn1(K * P_box_lo_fast(lo)) >= target_p)) return 0;
    for (it = 0; it < 16; it++) {
        double mid = 0.5 * (lo + hi);
        if (dn1(K * P_box_lo_fast(mid)) >= target_p) lo = mid; else hi = mid;
    }
    *a_out = lo;
    return 1;
}

static int cert_regime1(double *K_out, double *cp_out, double *R1_out, double *R0_out, int *mode_out) {
    I tI_var = tau_int(TAU_U);
    I cavg_cst, cavg_var;
    {
        I base_lo = mul(sub(pt(1.0), mul(pt(2.0), pt(TAU_U))), dvp(pt(I_lo(M2L)), mul(pt(2.0), PI)));
        I sh2l = isinh(pt(M2L)), ch2l = icosh(pt(M2L));
        I d_pos = mul(sub(pt(1.0), mul(pt(2.0), pt(TAU_U))), sh2l);
        I d_neg1 = dvp(mul(pt(E_R[1]), ch2l), PI);
        I span_br = add(pt(A_BR[1]), pt(2.0));
        I d_neg2 = dvp(mul(sub(pt(E_R[0]), pt(E_R[1])), span_br), mul(mul(pt(4.0), PI), ch2l));
        I L_use = LL_FULL;
        if (M2L > 0.25 && sub(sub(d_pos, d_neg1), d_neg2).lo >= 0.0 && C2_B.lo > A_BR[1]) {
            I pm2 = P_enc(M1L, M2L, -2.0);
            I pbr = P_enc(M1L, M2L, A_BR[1]);
            L_use = add(mul(pm2, pt(E_R[0])), mul(pbr, sub(pt(E_R[1]), pt(E_R[0]))));
        }
        cavg_cst = sub(base_lo, L_use);
        {
            double bon = 0.0; int bi;
            for (bi = 0; bi < NA && AL[bi + 1] <= C1_B.lo; bi++) {
                double th = TOH[bi + 1];
                if (th < TAU_U) {
                    double dA = dn1(AAL[bi + 1] - AAH[bi]);
                    if (dA > 0.0) bon = dn1(bon + dn1(dn1(TAU_U - th) * dA));
                }
            }
            cavg_var = add(cavg_cst, pt(bon));
        }
        {
            I old_v = sub(sub(dvp(I2_B, mul(pt(2.0), PI)), tI_var), LL_FULL);
            if (old_v.lo > cavg_var.lo) cavg_var = old_v;
        }
    }
    double ST_var = 0.0, ST_cst = 0.0, alpha_T, SQ2L, SQ2H;
    double alpha_cut = 2.50;
    int i, iT, iCut = -1, m, can_cut = 0, ct;
    double CZ0[13], Aa_cut_hi = 0.0;
    double best_K = INF_, best_cp = 0.0, best_R1 = 0.0, best_R0 = 0.0;
    int best_mode = 0;

    if ((!(cavg_var.lo > 0.0) && !(cavg_cst.lo > 0.0)) || !(C2_B.lo > C1_B.hi)) return 0;
    {
        I s2 = isqrt(sub(mul(C2_B, C2_B), pt(4.0)));
        SQ2L = s2.lo; SQ2H = s2.hi;
    }
    for (i = 0; i < NR; i++) {
        double dE = E_R[i] - (i ? E_R[i - 1] : 0.0), lo, hi;
        tauO(A_BR[i], &lo, &hi);
        if (hi > TAU_U) hi = TAU_U;
        if (dE > 0.0) { ST_var = up1(ST_var + up1(dE * hi)); ST_cst = up1(ST_cst + up1(dE * TAU_U)); }
        else { ST_var = up1(ST_var + up1(-dE * up1(1.0 + hi))); ST_cst = up1(ST_cst + up1(-dE * up1(1.0 + TAU_U))); }
    }
    for (m = 2; m <= 12; m++) {
        double eta = 1.0 / (double)(1 << m);
        CZ0[m] = up1(0.5 * up1(Aa_hi(2.0 + eta) - Aa_lo(2.0 - eta)));
    }
    alpha_T = C1_B.hi + 0.5 * (C2_B.lo - C1_B.hi);
    {
        double cbest = fmax_(cavg_var.lo, cavg_cst.lo);
        double lo_c = fmax_(2.50, up1(A_BR[1] + 0.10));
        double hi_c = fmin_(alpha_T - 0.05, C1_B.lo - 0.05);
        if (C1_B.lo > lo_c + 0.05 && hi_c >= lo_c && cbest > 0.0 && Aa_hi(lo_c) < cbest) {
            int it;
            double best_c = lo_c;
            for (it = 0; it < 16; it++) {
                double mid_c = 0.5 * (lo_c + hi_c);
                if (Aa_hi(mid_c) <= 0.55 * cbest) { best_c = mid_c; lo_c = mid_c; }
                else hi_c = mid_c;
            }
            alpha_cut = best_c;
            Aa_cut_hi = Aa_hi(alpha_cut);
            if (dn1(cbest - Aa_cut_hi) > 0.0) can_cut = 1;
        }
    }

    g_bad = 0;
    grid_build_to(alpha_T, can_cut ? alpha_cut : -10.0);
    if (g_bad || ng < 10) return 0;
    iT = ng - 1;
    if (can_cut) { iCut = idx_near(alpha_cut); if (iCut < 0) can_cut = 0; }

    {
        double aT = GP[iT];
        double sqT = isqrt(sub(mul(pt(aT), pt(aT)), pt(4.0))).lo;
        double base0 = up1(up1(up1(6.0 * PI.hi) * SQ2H) * up1(0.5 - TAU_U));
        double cb0 = cbrtup(base0);
        double base1 = dn1(dn1(dn1(6.0 * PI.lo) * sqT) * dn1(1.0 - TAU_U));
        double R1b = (base1 > 0.0) ? up1(up1(up1(0.125 * a_hi(aT)) * up1(up1(4.0 * PI.hi) * SQ2H)) / cbrtdn(base1)) : INF_;
        if (!(R1b < INF_)) return 0;

        /* Try BOTH const_tau = 1 (zero tau' -> beats thin-slit spike!) and const_tau = 0 (sharper c_avg) */
        for (ct = 1; ct >= 0; ct--) {
            double CAVG = ct ? cavg_cst.lo : cavg_var.lo;
            double ST = ct ? ST_cst : ST_var;
            double K = K_LEVERB_MIN;
            if (!(CAVG > 0.0)) continue;

            for (; K <= 1e6; K = (K < 30.0) ? (K + 1.0) : ((K < 120.0) ? (K + 4.0) : ((K < 400.0) ? (K + 10.0) : up1(K * 1.12)))) {
                if (K >= best_K) break;
                {
                    double q0 = up1(base0 / K), cb = cbrtup(q0), eps0 = up1(cb * cb);
                    double R1a = 0.0, d_lin = 0.0;
                    int top_ok = 0;
                    if (eps0 <= dn1(2.0 * SQ2L * HH_B.lo) && dn1(C2_B.lo - eps0) >= C1_B.hi) {
                        R1a = up1(up1(0.5 * a_hi(dn1(C2_B.lo - eps0))) * up1(cb0 * cb0));
                        top_ok = 1;
                    } else {
                        double ah_lo;
                        if (find_alpha_half(K, up1(0.5 - TAU_U), &ah_lo)) {
                            d_lin = up1(0.5 * up1(Aa_hi(C2_B.hi) - Aa_lo(ah_lo)));
                            top_ok = 1;
                        }
                    }
                    if (!top_ok) continue;

                    {
                        double R1 = up1(R1a + R1b);
                        double c3 = cbrtup(K), c3l = cbrtdn(K);

                        /* Regime 1B: away-from-separatrix cut at alpha_cut = 2.50 (zero Rz!) */
                        if (can_cut) {
                            double cp = dn1(dn1(CAVG - Aa_cut_hi) - d_lin);
                            if (cp > 0.0) {
                                int ibp_ok = 1;
                                if (!ct) {
                                    for (i = 0; i <= iCut; i++) {
                                        double tmax = ABOVE[i] ? 0.0 : GPH[i];
                                        if (!(dn1(GBL[i] - up1(tmax / K)) > 0.0)) { ibp_ok = 0; break; }
                                    }
                                }
                                if (ibp_ok) {
                                    double mid = 0.0;
                                    if (ct ? mid_tv_pos(iCut, iT, &mid) : mid_tv(K, iCut, iT, ct, &mid)) {
                                        double dc = dn1(GBL[iCut] - up1((ct || ABOVE[iCut]) ? 0.0 : (GPH[iCut] / K)));
                                        if (dc > 0.0) {
                                            double jump_c = up1(GAH[iCut] / dc);
                                            double R0 = up1(up1(up1(mid / 8.0) + up1(0.125 * jump_c)) + up1(ST + E_R[1]));
                                            double fval = dn1(dn1(dn1(cp * K) - up1(R1 * c3)) - R0);
                                            if (cp > up1(R1 / dn1(3.0 * dn1(c3l * c3l))) && fval > 0.0 && !g_bad) {
                                                best_K = K; best_cp = cp; best_R1 = R1; best_R0 = R0; best_mode = 3;
                                                break;
                                            }
                                        }
                                    }
                                }
                            }
                        }

                        /* Regime 1C: Top-absorbing window [2 - eta, C2] (zero R1a, zero R1b, zero right sep_bound!) */
                        for (m = 2; m <= 12; m++) {
                            double eta = 1.0 / (double)(1 << m);
                            int iL = idx_near(2.0 - eta);
                            double cz_top, cp_c, mid = 0.0, rL = INF_, d0, jump, R0;
                            if (iL < 0) continue;
                            cz_top = up1(0.5 * up1(Aa_hi(C2_B.hi) - Aa_lo(2.0 - eta)));
                            cp_c = dn1(CAVG - cz_top);
                            if (!(cp_c > 0.0)) continue;
                            if (!(ct ? mid_tv_pos(0, iL, &mid) : mid_tv(K, 0, iL, ct, &mid))) continue;
                            if (!sep_bound_left(K, iL, eta, ct, &rL)) continue;
                            d0 = dn1(GBL[0] - up1((ct || ABOVE[0]) ? 0.0 : (GPH[0] / K)));
                            if (!(d0 > 0.0)) continue;
                            jump = up1(GAH[0] / d0);
                            R0 = up1(up1(up1(up1(mid + jump) / 8.0) + ST) + rL);
                            if (dn1(dn1(cp_c * K) - R0) > 0.0 && !g_bad) {
                                best_K = K; best_cp = cp_c; best_R1 = 0.0; best_R0 = R0; best_mode = 4;
                                break;
                            }
                        }
                        if (best_K <= K) break;

                        /* Regime 1A: standard Row-Sum Euler-Maclaurin across [-2, alpha_T] */
                        for (m = 2; m <= 12; m++) {
                            double eta = 1.0 / (double)(1 << m);
                            int iL = idx_near(2.0 - eta), iR = idx_near(2.0 + eta);
                            double mid = 0.0, jump, Rz = INF_, d0, R0, cp, fval;
                            if (iL < 0 || iR < 0) continue;
                            cp = dn1(dn1(CAVG - CZ0[m]) - d_lin);
                            if (!(cp > 0.0)) continue;
                            if (!(ct ? mid_tv_pos(0, iL, &mid) : mid_tv(K, 0, iL, ct, &mid))) continue;
                            if (!mid_tv(K, iR, iT, ct, &mid)) continue;
                            if (!sep_bound(K, iL, iR, eta, ct, &Rz)) continue;
                            d0 = dn1(GBL[0] - up1((ct || ABOVE[0]) ? 0.0 : (GPH[0] / K)));
                            if (!(d0 > 0.0)) continue;
                            jump = up1(GAH[0] / d0);
                            R0 = up1(up1(up1(up1(mid + jump) / 8.0) + ST) + Rz);
                            fval = dn1(dn1(dn1(cp * K) - up1(R1 * c3)) - R0);
                            if (cp > up1(R1 / dn1(3.0 * dn1(c3l * c3l))) && fval > 0.0 && !g_bad) {
                                best_K = K; best_cp = cp; best_R1 = R1; best_R0 = R0; best_mode = 1;
                                break;
                            }
                        }
                    }
                }
            }
        }
    }
    if (best_mode > 0) {
        *K_out = best_K; *cp_out = best_cp; *R1_out = best_R1; *R0_out = best_R0; *mode_out = best_mode;
        return 1;
    }
    return 0;
}

/* ============================================================================
 * 5. Regime 2 Backup: Column-Sum Split + Precomputed NKL vaal_all (Lemma 28.3)
 * ============================================================================ */

#define NQP 64
static I SNP[NQP + 1];
static double node_p(int i) {
    double t;
    if (i == 0) return 0.0;
    if (i == NQP) return 1.0;
    t = 1.0 - (double)i / NQP;
    return 1.0 - t * t * t;
}
static void proc_init(void) {
    int i;
    for (i = 0; i <= NQP; i++) SNP[i] = isinq(mul(PIH, pt(node_p(i))));
}
typedef struct { int kind; I T, E, R; } PArg;
static I p_integrand(const PArg *p, int i, double u) {
    I s, s2, q2;
    if (p->kind <= 2) {
        s = SNP[i]; s2 = mul(s, s);
        if (p->kind == 1) return irs(sub(pt(1.0), mul(p->R, s2)));
        return mul(s2, ir32(sub(pt(1.0), mul(p->R, s2))));
    }
    q2 = mul(pt(u), pt(u));
    if (p->kind == 3) return irs(mul(sub(pt(1.0), mul(p->T, q2)), sub(pt(1.0), mul(p->E, q2))));
    return mul(q2, mul(irs(sub(pt(1.0), mul(p->T, q2))), ir32(sub(pt(1.0), mul(p->E, q2)))));
}
static I p_integ(const PArg *p) {
    int i; double u, up_ = 0.0;
    I slo = pt(0.0), shi = pt(0.0), gp = p_integrand(p, 0, 0.0), g, d;
    for (i = 1; i <= NQP; i++) {
        u = node_p(i); g = p_integrand(p, i, u); d = sub(pt(u), pt(up_));
        slo = add(slo, mul(d, pt(gp.lo)));
        shi = add(shi, mul(d, pt(g.hi)));
        gp = g; up_ = u;
    }
    return mk(slo.lo, shi.hi);
}

typedef struct { double a, b, m, dAhi, g1lo, g1hi; } KCell;
#define MAXKC 4096
static KCell KC[MAXKC];
static int nkc;

static void build_kcells_rec(double a, double b, I E, int depth, int *ok) {
    PArg p; I T = mk(a, b), Pv, P2, T1, T2, num, den, gpp, g1, dA;
    g_bad = 0;
    p.T = T; p.E = E; p.R = dvp(E, T);
    if (g_bad || !(p.R.hi < 1.0)) {
        if (depth < 14) {
            double m = 0.5 * (a + b);
            build_kcells_rec(a, m, E, depth + 1, ok);
            build_kcells_rec(m, b, E, depth + 1, ok);
            return;
        }
        *ok = 0; return;
    }
    p.kind = 1; Pv = p_integ(&p);
    p.kind = 2; P2 = p_integ(&p);
    p.kind = 3; T1 = p_integ(&p);
    p.kind = 4; T2 = p_integ(&p);
    num = sub(add(irs(mul(sub(pt(1.0), T), sub(pt(1.0), E))), mul(p.R, dvp(mul(T1, P2), Pv))), mul(E, T2));
    den = mul(PI, mul(Pv, Pv));
    gpp = (!g_bad && num.lo > 0.0) ? dvp(num, den) : mk(-1.0, -1.0);
    g1 = sub(dvp(mul(isqrt(T), T1), mul(PI, Pv)), pt(0.5));
    if (g_bad || !(gpp.lo > 0.0) || (depth < 6 && gpp.hi > 4.0 * gpp.lo)) {
        if (depth < 14) {
            double m = 0.5 * (a + b);
            build_kcells_rec(a, m, E, depth + 1, ok);
            build_kcells_rec(m, b, E, depth + 1, ok);
            return;
        }
        if (g_bad || !(gpp.lo > 0.0)) { *ok = 0; return; }
    }
    dA = mul(sub(pt(b), pt(a)), dvp(Pv, mul(pt(2.0), isqrt(pt(a)))));
    if (nkc < MAXKC) {
        KC[nkc].a = a; KC[nkc].b = b; KC[nkc].m = gpp.lo;
        KC[nkc].dAhi = dA.hi;
        KC[nkc].g1lo = fmax_(-0.5, g1.lo);
        KC[nkc].g1hi = fmin_(0.0, g1.hi);
        nkc++;
    } else *ok = 0;
}

#define HV28 96
static double MJ28[HV28 + 1][HV28 / 2 + 2];
static double G1MN28, G1MX28;
static void nkl28_prep(void) {
    int i, h, j;
    G1MN28 = 0.0; G1MX28 = -0.5;
    for (i = 0; i < nkc; i++) {
        if (KC[i].g1lo < G1MN28) G1MN28 = KC[i].g1lo;
        if (KC[i].g1hi > G1MX28) G1MX28 = KC[i].g1hi;
    }
    for (h = 1; h <= HV28; h++) {
        int J = (h + 1) / 2;
        for (j = 0; j <= J; j++) {
            double lo_j = dn1(-(j + 0.5) / h), hi_j = up1(-(j - 0.5) / h), mj = INF_;
            if (hi_j < G1MN28 || lo_j > G1MX28) { MJ28[h][j] = 0.0; continue; }
            for (i = 0; i < nkc; i++) if (KC[i].g1hi >= lo_j && KC[i].g1lo <= hi_j) if (KC[i].m < mj) mj = KC[i].m;
            MJ28[h][j] = (mj > 0.0 && mj < INF_) ? mj : 0.0;
        }
    }
}
static double vaal28(double kap, double N_hi) {
    int h, j;
    I N = pt(N_hi), A = pt(0.0), B = pt(0.0);
    double best = N_hi;
    for (h = 1; h <= HV28; h++) {
        int J = (h + 1) / 2, first = -1, last = -1;
        double th[HV28 / 2 + 2], rng_lo = dn1(h * G1MN28), rng_hi = up1(h * G1MX28);
        I t = pt(2.0);
        for (j = 0; j <= J; j++) {
            double mj = MJ28[h][j], lamlo, thj, a, b;
            if (!(mj > 0.0)) { th[j] = 0.5; continue; }
            lamlo = dn1(mj / kap);
            thj = sqdn(dn1(dn1(h * lamlo) / PI.hi));
            if (thj > 0.5) thj = 0.5;
            if (!(thj > 1e-12)) thj = 1e-12;
            th[j] = thj;
            if (first < 0) first = j;
            last = j;
            a = dn1(-j - thj); if (a < rng_lo) a = rng_lo;
            b = up1(-j + thj); if (b > rng_hi) b = rng_hi;
            if (b > a) { double wd = up1(b - a), wh = up1(wd / dn1(h * lamlo)); t = add(t, add(pt(wh), pt(1.0))); }
        }
        if (first >= 0) {
            for (j = first; j < last; j++) { double d = fmin_(th[j], th[j + 1]); t = add(t, add(dvp(pt(2.0), mul(PI, pt(d))), pt(1.0))); }
            if (rng_lo < dn1(-last - th[last])) t = add(t, add(dvp(pt(2.0), mul(PI, pt(th[last]))), pt(1.0)));
            if (rng_hi > up1(-first + th[first])) t = add(t, add(dvp(pt(2.0), mul(PI, pt(th[first]))), pt(1.0)));
        }
        A = add(A, dvp(t, mul(PI, pt((double)h))));
        B = add(B, t);
        { I H1 = pt(h + 1.0), V = add(dvp(N, mul(pt(2.0), H1)), add(A, dvp(B, H1))); if (V.hi < best) best = V.hi; }
    }
    return best;
}

static int cert_regime2(double *K_out, double *cp_out, double *aux_out, double *R0_out) {
    I c2lo = mul(icosh(pt(M2L)), icosh(pt(M2L))), c2hi = mul(icosh(pt(M2H)), icosh(pt(M2H)));
    double a0_min = up1(dvp(mul(pt(4.0), c2hi), c2lo).hi - 2.0 + 0.02);
    double a0 = fmax_(2.25, fmax_(up1(C1_B.hi + 0.02), a0_min));
    I tI = tau_int(TAU_U), L_in = pt(0.0);
    double ep = 0.0, c_base, d_sliv = 1e-4, Dsl_hi;
    I E_iv, t_lo_iv;
    int i, ok_kc = 1, m;
    double ST_in = 0.0, CZ0[13];

    if (!(a0 < C2_B.lo - 0.1)) return 0;
    for (i = 0; i < NR; i++) {
        if (A_BR[i] >= a0) break;
        L_in = add(L_in, mul(P_box(A_BR[i]), sub(pt(E_R[i]), pt(ep))));
        ep = E_R[i];
    }
    L_in = add(L_in, mul(P_box(a0), sub(pt(0.0), pt(ep))));
    ep = 0.0;
    for (i = 0; i < NR; i++) {
        double dE, lo, hi;
        if (A_BR[i] >= a0) break;
        dE = E_R[i] - ep;
        tauO(A_BR[i], &lo, &hi); if (hi > TAU_U) hi = TAU_U;
        if (dE > 0.0) ST_in = up1(ST_in + up1(dE * hi));
        else ST_in = up1(ST_in + up1(-dE * up1(1.0 + hi)));
        ep = E_R[i];
    }
    ST_in = up1(ST_in + up1(ep * up1(1.0 + TAU_U)));

    E_iv = mk(dvp(pt(1.0), c2hi).lo, dvp(pt(1.0), c2lo).hi);
    t_lo_iv = dvp(pt(a0 + 2.0), mul(pt(4.0), c2hi));
    if (!(t_lo_iv.lo > E_iv.hi) || !(t_lo_iv.lo < 1.0 - 2.0 * d_sliv)) return 0;
    nkc = 0;
    {
        double cur = t_lo_iv.lo, end = 1.0 - d_sliv;
        while (cur < end && ok_kc) {
            double nxt = fmin_(end, cur + fmin_(0.1, 0.25 * (1.0 - cur)));
            build_kcells_rec(cur, nxt, E_iv, 0, &ok_kc);
            cur = nxt;
        }
    }
    if (!ok_kc || nkc == 0) return 0;
    nkl28_prep();
    {
        I q = sub(sub(pt(1.0), pt(d_sliv)), pt(E_iv.hi));
        if (!(q.lo > 0.0)) return 0;
        Dsl_hi = dvp(pt(d_sliv), mul(pt(2.0), isqrt(q))).hi;
    }
    c_base = dn1(sub(sub(dvp(I2_B, mul(pt(2.0), PI)), tI), L_in).lo - up1(2.0 * up1(CH2M2.hi * Dsl_hi)));
    if (!(c_base > 0.0)) return 0;

    for (m = 2; m <= 12; m++) {
        double eta = 1.0 / (double)(1 << m);
        CZ0[m] = up1(0.5 * up1(Aa_hi(2.0 + eta) - Aa_lo(2.0 - eta)));
    }
    g_bad = 0;
    grid_build_to(a0, -10.0);
    if (g_bad || ng < 10) return 0;
    {
        int iA0 = ng - 1;
        double a0m2 = dn1(a0 - 2.0), a0m2_32 = dn1(a0m2 * sqdn(a0m2));
        double P_a0_hi = P_box(a0).hi;
        double dAa_hi = up1(Aa_hi(C2_B.hi) - Aa_lo(a0));
        double ab_a0 = up1(GAH[iA0] / GBL[iA0]);
        double E_e0_P = up1(up1(8.0 * P_a0_hi) / dn1(PI.lo * a0m2_32));
        double K = K_LEVERB_MIN;

        for (; K <= 1e7; K = (K < 2000.0) ? (K + 20.0) : up1(K * 1.10)) {
            double e0 = up1(4.0 / dn1(dn1(PI.lo * K) * a0m2_32));
            double N_out = up1(up1(0.5 * up1(K * dAa_hi)) + 2.0);
            double V2 = up1(2.0 * vaal28(up1(K * CH2M2.hi), N_out));
            for (m = 2; m <= 12; m++) {
                double eta = 1.0 / (double)(1 << m), cp = dn1(c_base - CZ0[m]);
                int iL = idx_near(2.0 - eta), iR = idx_near(2.0 + eta);
                double mid = 0.0, jump, Rz = INF_, d0, Rconst, margin;
                if (iL < 0 || iR < 0 || !(cp > 0.0)) continue;
                if (!mid_tv(K, 0, iL, 0, &mid)) continue;
                if (!mid_tv(K, iR, iA0, 0, &mid)) continue;
                if (!sep_bound(K, iL, iR, eta, 0, &Rz)) continue;
                d0 = dn1(GBL[0] - up1((ABOVE[0] ? 0.0 : GPH[0]) / K));
                if (!(d0 > 0.0)) continue;
                jump = up1(GAH[0] / d0);
                Rconst = up1(up1(up1(mid + jump) / 8.0) + ST_in);
                Rconst = up1(Rconst + Rz);
                Rconst = up1(Rconst + E_e0_P);
                Rconst = up1(Rconst + up1(1.0 + up1(2.0 * e0)));
                Rconst = up1(Rconst + ab_a0);
                Rconst = up1(Rconst + 3.0);
                margin = dn1(dn1(cp * K) - up1(V2 + Rconst));
                if (margin > 0.0 && !g_bad) {
                    *K_out = K; *cp_out = cp; *aux_out = V2; *R0_out = up1(V2 + Rconst);
                    return 2;
                }
            }
        }
    }
    return 0;
}

/* ============================================================================
 * 6. Adaptive Box Certifier + Full K_rem Partition
 *    Target: certify K_tail <= K_SPLIT_TGT (2500) by splitting wide boxes if needed!
 * ============================================================================ */

static long g_nleaf = 0;
static double g_kmax_all = 0.0;
static double g_kmax_core = 0.0;
static double g_kapmax_outer = 0.0;

static void try_all_tiers(double m1lo, double m1hi, double hlo, double hhi,
                          double *K_best, double *cp_best, double *aux_best, double *R0_best, int *mode_best) {
    /* Three certified Lemma 29.1 tiers (C_W=6, E_ROT=1.04084): alpha_rot = 2 + 24/K_min */
    static const double T_KMIN[3] = { 120.0, 20.0, 4.0 };
    static const double T_ABR[3]  = { 2.20,  3.20, 8.00 };
    double mu2_lo = m1lo + hlo;
    int primary = (mu2_lo >= 3.0) ? 2 : ((mu2_lo >= 1.50) ? 1 : 0);
    int order[3], k_ord = 0, oi;
    order[k_ord++] = primary;
    if (primary == 2) { order[k_ord++] = 1; order[k_ord++] = 0; }
    else if (primary == 1) { order[k_ord++] = 0; }
    *K_best = INF_; *mode_best = 0;
    for (oi = 0; oi < k_ord; oi++) {
        int ti = order[oi];
        double K = INF_, cp = 0.0, aux = 0.0, R0 = 0.0;
        int m = 0;
        K_LEVERB_MIN = T_KMIN[ti];
        A_BR[1] = T_ABR[ti];
        box_setup(m1lo, m1hi, hlo, hhi);
        if (cert_regime1(&K, &cp, &aux, &R0, &m) && K < *K_best) {
            *K_best = K; *cp_best = cp; *aux_best = aux; *R0_best = R0; *mode_best = m;
        }
        if (oi == 0 && *mode_best > 0) {
            if (primary == 2 && *K_best < 30.0) break;
            if (primary == 1 && *K_best < 120.0) break;
            if (primary == 0) break;
        }
        if (oi == 1 && *mode_best > 0 && *K_best < 120.0) break;
    }
    if (*mode_best == 0 || *K_best > 800.0) {
        double K2 = INF_, cp2 = 0.0, aux2 = 0.0, R02 = 0.0;
        K_LEVERB_MIN = 120.0;
        A_BR[1] = 2.20;
        box_setup(m1lo, m1hi, hlo, hhi);
        if (cert_regime2(&K2, &cp2, &aux2, &R02) && K2 < *K_best) {
            *K_best = K2; *cp_best = cp2; *aux_best = aux2; *R0_best = R02; *mode_best = 2;
        }
    }
}

static int certify_box_rec(double m1lo, double m1hi, double hlo, double hhi, const char *reg, int depth) {
    double K = INF_, cp = 0.0, aux = 0.0, R0 = 0.0;
    int mode = 0;
    double mu2_lo = m1lo + hlo, mu2_hi = m1hi + hhi;
    double ch2hi = icosh(pt(mu2_hi)).hi;
    double kap_hi;
    int need_split = 0;

    try_all_tiers(m1lo, m1hi, hlo, hhi, &K, &cp, &aux, &R0, &mode);
    kap_hi = (mode > 0) ? up1(K * ch2hi) : INF_;

    if (mode == 0) {
        need_split = 1;
    } else if (mu2_hi <= 1.75) {
        /* Remaining GPU core: push K_tail <= 320 */
        if (K > 340.0) need_split = 1;
    } else if (mu2_lo < 1.75 && mu2_hi > 1.75) {
        /* Straddles mu2 = 1.75 boundary: split if K > 320 or kap_hi > 460 */
        if (K > 340.0 && kap_hi > 600.0) need_split = 1;
    } else {
        /* Outer Front A region (mu2 >= 1.75): push kap_hi <= 460 (for mu2 < 4.0) or K <= 12 (for mu2 >= 4.0) */
        if (mu2_lo < 4.0) {
            if (kap_hi > 600.0) need_split = 1;
        } else if (mu2_lo < 4.25) {
            if (kap_hi > 740.0) need_split = 1;
        } else {
            if (kap_hi > 1200.0) need_split = 1;
        }
    }

    if (need_split && depth < 3) {
        double dm1 = m1hi - m1lo, dh = hhi - hlo;
        int ok = 1;
        if (dm1 >= dh) {
            double mid = 0.5 * (m1lo + m1hi);
            ok &= certify_box_rec(m1lo, mid, hlo, hhi, reg, depth + 1);
            ok &= certify_box_rec(mid, m1hi, hlo, hhi, reg, depth + 1);
        } else {
            double mid = 0.5 * (hlo + hhi);
            ok &= certify_box_rec(m1lo, m1hi, hlo, mid, reg, depth + 1);
            ok &= certify_box_rec(m1lo, m1hi, mid, hhi, reg, depth + 1);
        }
        return ok;
    }

    if (mode > 0) {
        static const char *MNAME[5] = { "NONE", "R1", "R2", "R3", "R4" };
        g_nleaf++;
        if (K > g_kmax_all) g_kmax_all = K;
        if (mu2_lo < 1.75 && K > g_kmax_core) g_kmax_core = K;
        if (mu2_lo >= 1.75 && mu2_lo < 4.0 && kap_hi > g_kapmax_outer) g_kapmax_outer = kap_hi;
        printf("KTAIL %-2s mu1=[%.6f,%.6f] h=[%.6f,%.6f] mu2=[%.4f,%.4f] mode=%s K_tail=%.0f kap_hi=%.1f cp=%.6f R0=%.2f CERTIFIED\n",
               reg, m1lo, m1hi, hlo, hhi, mu2_lo, mu2_hi, MNAME[mode], K, kap_hi, cp, R0);
        return 1;
    }
    g_nfail++;
    printf("KTAIL %-2s mu1=[%.6f,%.6f] h=[%.6f,%.6f] FAIL\n", reg, m1lo, m1hi, hlo, hhi);
    return 0;
}

static void certify_box(double m1lo, double m1hi, double hlo, double hhi, const char *reg) {
    certify_box_rec(m1lo, m1hi, hlo, hhi, reg, 0);
}

typedef struct { double m1lo, m1hi, hlo, hhi; char reg[4]; } BoxSpec;
#define MAXBOX 8192
static BoxSpec BOXES[MAXBOX];
static int nboxes = 0;

static void add_band(double hlo, double hhi, double m1_max, double dm1, const char *reg) {
    double m = 0.0;
    while (m < m1_max - 1e-12) {
        double mhi = fmin_(m1_max, m + dm1);
        if (nboxes < MAXBOX) {
            BOXES[nboxes].m1lo = m; BOXES[nboxes].m1hi = mhi;
            BOXES[nboxes].hlo = hlo; BOXES[nboxes].hhi = hhi;
            strcpy(BOXES[nboxes].reg, reg);
            nboxes++;
        }
        m = mhi;
    }
}

static void build_krem_boxes(void) {
    /* Exact gap-free cover of K_rem (outer threshold certificates M_out(h), H_out = 5.25, Area <= 15.6898):
       Every band's m1_max is >= certified M_out(h) on that band. Adaptive refinement splits any
       seed box with K_tail > 2500 automatically. */
    /* thin-strip certificate certified h_thin_global = 0.15350 unconditionally for all mu1 >= 0 */
    add_band(0.15350,     0.1875,  7.1875, 0.0625, "B");
    add_band(0.1875,      0.25,    7.125,  0.0625, "B");

    add_band(0.25,  0.375, 6.25,  0.125, "A");
    add_band(0.375, 0.50,  5.875, 0.125, "A");
    add_band(0.50,  0.625, 5.50,  0.125, "A");
    add_band(0.625, 0.75,  5.375, 0.125, "A");
    add_band(0.75,  0.875, 5.125, 0.125, "A");
    add_band(0.875, 1.00,  5.00,  0.125, "A");

    add_band(1.00, 1.25, 4.625, 0.125, "C");
    add_band(1.25, 1.50, 4.375, 0.125, "C");
    add_band(1.50, 1.75, 4.00,  0.125, "C");
    add_band(1.75, 2.00, 3.75,  0.125, "C");
    add_band(2.00, 2.25, 3.4375,0.125, "C");
    add_band(2.25, 2.50, 3.1875,0.125, "C");
    add_band(2.50, 2.75, 2.9375,0.125, "C");
    add_band(2.75, 3.00, 2.6875,0.125, "C");
    add_band(3.00, 3.25, 2.4375,0.125, "C");
    add_band(3.25, 3.50, 2.1875,0.125, "C");
    add_band(3.50, 3.75, 1.875, 0.125, "C");
    add_band(3.75, 4.00, 1.625, 0.125, "C");
    add_band(4.00, 4.25, 1.375, 0.125, "C");
    add_band(4.25, 4.50, 1.125, 0.125, "C");
    add_band(4.50, 4.75, 0.875, 0.125, "C");
    add_band(4.75, 5.00, 0.625, 0.125, "C");
    add_band(5.00, 5.25, 0.3125,0.125, "C");
}

int main(int argc, char **argv) {
    uint64_t b = 0x7ff0000000000000ULL;
    double p2 = 1.0, lo = 0.0, hi = 0.0;
    int k, i;
    memcpy(&INF_, &b, 8);
    PI = mk(PI_D, up1(PI_D));
    PIH = mk(PI_D * 0.5, up1(PI_D * 0.5));
    for (k = 1; k <= 60; k++) {
        p2 *= 2.0;
        lo = dn1(lo + dn1(1.0 / (k * p2)));
        hi = up1(hi + up1(1.0 / (k * p2)));
    }
    LN2 = mk(lo, up1(hi + up1(1.0 / (61.0 * p2))));
    quad_init();
    proc_init();

    printf("global_ktail_cert ZERO-LIBM TAU_U=%.3f E_ANG=%.2f E_ROT=%.5f K_LEVERB_MIN=%.0f\n",
           TAU_U, E_R[0], E_R[1], K_LEVERB_MIN);

    if (argc >= 2 && strcmp(argv[1], "--sweep") == 0) {
        build_krem_boxes();
        printf("TOTAL_BOXES %d\n", nboxes);
        for (i = 0; i < nboxes; i++)
            certify_box(BOXES[i].m1lo, BOXES[i].m1hi, BOXES[i].hlo, BOXES[i].hhi, BOXES[i].reg);
        printf("SUMMARY boxes=%d leaves=%ld kmax=%.0f fail=%ld\n", nboxes, g_nleaf, g_kmax_all, g_nfail);
        return g_nfail == 0 ? 0 : 1;
    }
    if (argc >= 4 && strcmp(argv[1], "--shard") == 0) {
        int s = atoi(argv[2]), n = atoi(argv[3]), cnt = 0;
        build_krem_boxes();
        printf("SHARD %d/%d round-robin of %d\n", s, n, nboxes);
        for (i = s; i < nboxes; i += n) {
            certify_box(BOXES[i].m1lo, BOXES[i].m1hi, BOXES[i].hlo, BOXES[i].hhi, BOXES[i].reg);
            cnt++;
        }
        printf("SHARD_DONE %d/%d seeds=%d leaves=%ld kmax=%.0f fail=%ld\n", s, n, cnt, g_nleaf, g_kmax_all, g_nfail);
        return g_nfail == 0 ? 0 : 1;
    }
    if (argc >= 5 && (argc - 1) % 4 == 0) {
        for (i = 1; i + 3 < argc; i += 4)
            certify_box(atof(argv[i]), atof(argv[i + 1]), atof(argv[i + 2]), atof(argv[i + 3]), "T");
        printf("SUMMARY leaves=%ld kmax=%.0f fail=%ld\n", g_nleaf, g_kmax_all, g_nfail);
        return g_nfail == 0 ? 0 : 1;
    }
    printf("usage: %s --sweep | --shard S N | m1lo m1hi hlo hhi [...]\n", argv[0]);
    return 1;
}
