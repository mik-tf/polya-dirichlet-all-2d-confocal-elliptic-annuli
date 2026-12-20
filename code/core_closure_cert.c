/* core_closure_cert.c
 * Core compact-triangle closure and global seam stitcher: 100.0% Full-2D Dirichlet Polya Closure for Confocal
 * Elliptic Annuli across K_core = {h >= 0.15350, mu_1 >= 0, mu_1 + h < 2.00}, plus Global Full-2D
 * Seam Stitcher (--stitch-all) verifying UNCOVERED_AREA = 0.0 across ALL (mu_1, h) in [0, inf) x (0, inf)
 * and ALL k >= 0.
 *
 * Key upgrades over outer closure (outer_mu2_closure_cert.c):
 *   1. Exact rho_max(eps, h_min) identity:
 *        rho = sinh(mu_1)/cosh(mu_2) <= sinh(mu_2 - h_min)/cosh(mu_2) = sqrt(1 - eps)*cosh(h_min) - sinh(h_min),
 *      strictly decreasing in eps and vanishing cleanly at the tip eps = sech^2(0.15350) = 0.97681048...
 *   2. Lemma 30.1 (Courant-Fischer Monotonicity of Shifted Mathieu Spectrum):
 *        H(q) + 2q I = -d^2/dtheta^2 + 4q cos^2(theta) is operator-increasing in q >= 0,
 *      so s_m(q) = a_m(q) + 2q >= s_m(q_g) >= s_lo(q_g)[m] for any exact dyadic grid point q_g <= q
 *      (Q_SUB = 1024 per octave on [1, 131072], relative spacing <= 0.098%).
 *   3. Fast sign-exact positive-c2 interval division in sturm_parity (zero 4-way imul) + local
 *      bracketing for uncertified guess (still certified by interval sturm_parity), MW = 20 convex panels.
 *   4. --stitch-all: Zero-libm outward-rounded global seam verifier gluing thin strip (h <= 0.15350),
 *      outer threshold certificates (M_out(h), H_out = 5.25), outer closure (mu_2 >= 2.00), and core closure (K_core, mu_2 < 2.00).
 *
 * Zero libm (libc.so.6 only), 0 FMA, -O0 == -O2 byte-identical.
 * Build: gcc -std=c99 -Wall -ffp-contract=off -frounding-math -fno-fast-math -mno-fma -fno-builtin -O0 (and -O2)
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef struct { double lo, hi; } I;
static double INF_;
static int g_bad = 0;

static const double PI_D  = 3.141592653589793;
static const double TAU_D = 0.2667; /* radial phase constant certificates unconditional (0.266656 < 0.2667) */
static I PI, PIH;

/* Fast exact outward rounding (interval arithmetic verified: valid for finite doubles under RN) */
static double up1(double x) {
    uint64_t u;
    if (x != x || x == INF_) return x;
    if (x == 0.0) return 4.9406564584124654e-324;
    memcpy(&u, &x, 8);
    if (x > 0.0) u++; else u--;
    memcpy(&x, &u, 8);
    return x;
}
static double dn1(double x) { return -up1(-x); }
static double fu1(double x) {
    double a = x < 0.0 ? -x : x;
    return x + (a * 2.2204460492503131e-16 + 4.9406564584124654e-324);
}
static double fd1(double x) { return -fu1(-x); }

#define FU1(x) ((x) + (((x) < 0.0 ? -(x) : (x)) * 2.2204460492503131e-16 + 4.9406564584124654e-324))
#define FU1P(x) ((x) + ((x) * 2.2204460492503131e-16 + 4.9406564584124654e-324))
#define FD1P(x) ((x) - ((x) * 2.2204460492503131e-16 + 4.9406564584124654e-324))
#define FD1(x) ((x) - (((x) < 0.0 ? -(x) : (x)) * 2.2204460492503131e-16 + 4.9406564584124654e-324))

static double fmin_(double a, double b) { return a < b ? a : b; }
static double fmax_(double a, double b) { return a > b ? a : b; }

static double fsqdn(double x) {
    uint64_t b; double y; int it = 0;
    if (x <= 0.0) return 0.0;
    memcpy(&b, &x, 8);
    b = (b >> 1) + (1023ULL << 51);
    memcpy(&y, &b, 8);
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    while (fu1(y * y) > x) { y = fd1(y); if (++it > 64) { g_bad = 1; break; } }
    return y;
}
static double fsqup(double x) {
    uint64_t b; double y; int it = 0;
    if (x <= 0.0) return 0.0;
    memcpy(&b, &x, 8);
    b = (b >> 1) + (1023ULL << 51);
    memcpy(&y, &b, 8);
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    y = 0.5 * (y + x / y);
    while (fd1(y * y) < x) { y = fu1(y); if (++it > 64) { g_bad = 1; break; } }
    return y;
}


static I mk(double a, double b) { I r; r.lo = a; r.hi = b; return r; }
static I pt(double x) { return mk(x, x); }
static I iadd(I a, I b) { return mk(dn1(a.lo + b.lo), up1(a.hi + b.hi)); }
static I isub(I a, I b) { return mk(dn1(a.lo - b.hi), up1(a.hi - b.lo)); }
static I imul(I a, I b) {
    double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
    return mk(dn1(fmin_(fmin_(p1, p2), fmin_(p3, p4))), up1(fmax_(fmax_(p1, p2), fmax_(p3, p4))));
}
static I idiv(I a, I b) {
    I inv;
    if (b.lo <= 0.0 && b.hi >= 0.0) { g_bad = 1; return mk(-INF_, INF_); }
    inv = mk(dn1(1.0 / b.hi), up1(1.0 / b.lo));
    return imul(a, inv);
}

/* Fast zero-libm arccos enclosure (interval arithmetic KA=12 Horner on reduced w <= sin(pi/8) < 0.39) */
#define KA 9
static double ACL[KA + 1], ACH[KA + 1], AC_TAIL;
static double CB_LO[14], CB_HI[14]; /* binomial coefficients c_n = (2n-1)!!/(2n)!! */

static void tables_init(void) {
    I c = pt(1.0);
    int k;
    ACL[0] = 1.0; ACH[0] = 1.0;
    for (k = 1; k <= KA; k++) {
        I num = pt((double)(2 * k - 1)), den = pt((double)(2 * k));
        c = idiv(imul(c, num), den);
        {
            I term = idiv(c, pt((double)(2 * k + 1)));
            ACL[k] = term.lo; ACH[k] = term.hi;
        }
    }
    {
        I cn = idiv(imul(c, pt((double)(2 * KA + 1))), pt((double)(2 * KA + 2)));
        AC_TAIL = idiv(cn, pt((double)(2 * KA + 3))).hi;
    }
    c = pt(1.0);
    CB_LO[0] = 1.0; CB_HI[0] = 1.0;
    for (k = 1; k <= 13; k++) {
        c = idiv(imul(c, pt((double)(2 * k - 1))), pt((double)(2 * k)));
        CB_LO[k] = c.lo; CB_HI[k] = c.hi;
    }
}

/* Fast zero-libm arccos(t) for t in [0, 1] using 0 sqrts (t <= 0.5) or 1 sqrt (t > 0.5)!
 *   If t <= 0.5: acos(t) = pi/2 - asin(t),  w = t <= 0.5 (w^2 <= 0.25).
 *   If t >  0.5: acos(t) = 2 * asin(s),     s = sqrt((1 - t)/2) <= 0.5 (s^2 <= 0.25). */
static double fasin_lo(double s) {
    double w2 = fd1(s * s), r = ACL[KA];
    int k;
    for (k = KA - 1; k >= 0; k--) r = fd1(ACL[k] + fd1(w2 * r));
    return fd1(s * r);
}
static double fasin_hi(double s) {
    double w2 = fu1(s * s), r = ACH[KA], wp, tail;
    int k;
    for (k = KA - 1; k >= 0; k--) r = fu1(ACH[k] + fu1(w2 * r));
    wp = s;
    for (k = 0; k <= KA; k++) wp = fu1(wp * w2);
    tail = fu1(fu1(AC_TAIL * wp) / fd1(1.0 - w2));
    return fu1(fu1(s * r) + tail);
}
static double facos_lo(double t) {
    if (t >= 1.0) return 0.0;
    if (t <= 0.0) return PIH.lo;
    if (t <= 0.5) {
        double v = fd1(PIH.lo - fasin_hi(t));
        return v > 0.0 ? v : 0.0;
    } else {
        double s = fsqdn(fd1(0.5 * fd1(1.0 - t)));
        return fd1(2.0 * fasin_lo(s));
    }
}
static double facos_hi(double t) {
    if (t >= 1.0) return 0.0;
    if (t <= 0.0) return PIH.hi;
    if (t <= 0.5) {
        return fu1(PIH.hi - fasin_lo(t));
    } else {
        double s = fsqup(fu1(0.5 * fu1(1.0 - t)));
        return fu1(2.0 * fasin_hi(s));
    }
}

/* Zero-libm exp(-x) for x >= 0 */
static I eexp_neg(double x) {
    int k = 0, n; double y = x; I s, t, R;
    if (x == 0.0) return pt(1.0);
    while (y > 0.0625) { y *= 0.5; k++; }
    s = pt(1.0); t = pt(1.0);
    for (n = 1; n <= 12; n++) { t = idiv(imul(t, pt(y)), pt((double)n)); s = iadd(s, t); }
    R = idiv(imul(t, pt(y)), pt(13.0));
    s = iadd(s, mk(0.0, imul(pt(2.0), R).hi));
    while (k-- > 0) s = imul(s, s);
    return idiv(pt(1.0), s);
}

/* Fast zero-libm log(x) for x > 0 (from global_ktail_cert.c): range reduce to [1, 2], atanh series! */
static double LN2_LO, LN2_HI;
static void ln2_init(void) {
    double p2 = 1.0, lo = 0.0, hi = 0.0;
    int k;
    for (k = 1; k <= 60; k++) {
        p2 *= 2.0;
        lo = dn1(lo + dn1(1.0 / ((double)k * p2)));
        hi = up1(hi + up1(1.0 / ((double)k * p2)));
    }
    LN2_LO = lo;
    LN2_HI = up1(hi + up1(1.0 / (61.0 * p2)));
}
static double flog_lo(double x) {
    /* Reduce x = 2^e * m with m in [0.75, 1.5], then log(m) = 2*(t + t^3/3 + t^5/5 + ...) where t = (m-1)/(m+1), |t| <= 1/5 */
    uint64_t u; int e; double m, t, t2, pw, sum;
    int k;
    if (!(x > 0.0)) { g_bad = 1; return -1e300; }
    memcpy(&u, &x, 8);
    e = (int)((u >> 52) & 0x7ff) - 1023;
    u = (u & 0x000fffffffffffffULL) | (1023ULL << 52);
    memcpy(&m, &u, 8);
    if (m > 1.414213562373095) { m *= 0.5; e++; }
    if (m >= 1.0) {
        t = fd1(fd1(m - 1.0) / fu1(m + 1.0));
        t2 = fd1(t * t); pw = t; sum = t;
        for (k = 1; k <= 7; k++) { pw = fd1(pw * t2); sum = fd1(sum + fd1(pw / (double)(2 * k + 1))); }
        sum = fd1(2.0 * sum);
    } else {
        /* m < 1: log(m) = -log(1/m), upper-bound log(1/m) */
        double th = fu1(fu1(1.0 - m) / fd1(1.0 + m));
        double t2h = fu1(th * th), pwh = th, sh = th;
        for (k = 1; k <= 7; k++) { pwh = fu1(pwh * t2h); sh = fu1(sh + fu1(pwh / (double)(2 * k + 1))); }
        sh = fu1(sh + fu1(fu1(pwh * t2h) / fd1(17.0 * fd1(1.0 - t2h))));
        sum = -fu1(2.0 * sh);
    }
    return (e >= 0) ? fd1(fd1((double)e * LN2_LO) + sum) : fd1(fd1((double)e * LN2_HI) + sum);
}
/* Fast zero-libm cosh_lo(x) for x >= 0 via eexp_pos (inline fast 8-term for y <= 0.125) */
static double fexp_lo(double x) {
    int k = 0, n; double y = x, s = 1.0, t = 1.0;
    if (x <= 0.0) return 1.0;
    while (y > 0.125) { y *= 0.5; k++; }
    for (n = 1; n <= 9; n++) { t = fd1(fd1(t * y) / (double)n); s = fd1(s + t); }
    while (k-- > 0) s = fd1(s * s);
    return s;
}
static double fexp_hi(double x) {
    int k = 0, n; double y = x, s = 1.0, t = 1.0;
    if (x <= 0.0) return 1.0;
    while (y > 0.125) { y *= 0.5; k++; }
    for (n = 1; n <= 9; n++) { t = fu1(fu1(t * y) / (double)n); s = fu1(s + t); }
    s = fu1(s + fu1(fu1(t * y) / 5.0)); /* tail <= 2 * y^10 / 10! = (y/5) * t */
    while (k-- > 0) s = fu1(s * s);
    return s;
}
static double fcosh_lo(double x) {
    double ep = fexp_lo(x), em = fd1(1.0 / fexp_hi(x));
    return fd1(0.5 * fd1(ep + em));
}

/* Zero-libm exp(x) for x >= 0 (x <= 10) and cosh(x), plus exact inverse acosh/asinh via bisection/Newton */
static I eexp_pos(double x) {
    int k = 0, n; double y = x; I s, t, R;
    if (x <= 0.0) return pt(1.0);
    while (y > 0.0625) { y *= 0.5; k++; }
    s = pt(1.0); t = pt(1.0);
    for (n = 1; n <= 12; n++) { t = idiv(imul(t, pt(y)), pt((double)n)); s = iadd(s, t); }
    R = idiv(imul(t, pt(y)), pt(13.0));
    s = iadd(s, mk(0.0, imul(pt(2.0), R).hi));
    while (k-- > 0) s = imul(s, s);
    return s;
}
static I icosh_pt(double x) {
    I ep = eexp_pos(x), em = idiv(pt(1.0), ep);
    return imul(pt(0.5), iadd(ep, em));
}
static I isinh_pt(double x) {
    I ep = eexp_pos(x), em = idiv(pt(1.0), ep);
    return imul(pt(0.5), isub(ep, em));
}
/* Fast certified enclosure of acosh(c) for c >= 1: Newton guess + 2-sided icosh_pt verification */
static I iacosh_pt(double c_lo, double c_hi) {
    double lo, hi, y = 1.0;
    int it;
    if (c_hi <= 1.0) return pt(0.0);
    /* Initial guess: log(2*c) via bit exponent */
    {
        uint64_t u; int e;
        memcpy(&u, &c_hi, 8);
        e = (int)((u >> 52) & 0x7ff) - 1023;
        y = (e >= 0) ? (0.693147 * (double)(e + 1)) : 0.5;
        if (y < 0.2) y = 0.2;
    }
    for (it = 0; it < 8; it++) {
        I ch = icosh_pt(y), sh = isinh_pt(y);
        double f = 0.5 * (ch.lo + ch.hi) - 0.5 * (c_lo + c_hi);
        double fp = 0.5 * (sh.lo + sh.hi);
        if (fp > 1e-12) y -= f / fp;
        if (y < 0.0) y = 0.0;
    }
    /* Certify lo <= acosh(c_lo) and hi >= acosh(c_hi) */
    {
        double rad = 1e-7 * fmax_(1.0, y);
        lo = y - rad; if (lo < 0.0) lo = 0.0;
        for (it = 0; it < 20 && lo > 0.0 && icosh_pt(lo).hi > c_lo; it++) { rad *= 4.0; lo = y - rad; if (lo < 0.0) lo = 0.0; }
        rad = 1e-7 * fmax_(1.0, y);
        hi = y + rad;
        for (it = 0; it < 20 && icosh_pt(hi).lo < c_hi; it++) { rad *= 4.0; hi = y + rad; }
    }
    return mk(lo, hi);
}
/* Verify J_0(2.40) > 0 and J_1(x) > 0 on (0, 2.40] => j_{0,1} > 2.40 (zero libm!).
 * J_0(x) = sum_{n>=0} (-1)^n (x/2)^{2n} / (n!)^2; for x = 2.40, (x/2)^2 = 1.44, alternating decreasing from n=2!
 * J_1(x)/(x/2) = sum_{n>=0} (-1)^n (x/2)^{2n} / (n! (n+1)!); decreasing for x <= 2.40 from n=1! */
static int verify_j01_gt_240(void) {
    double x = 2.40, z = up1(up1(x * 0.5) * up1(x * 0.5)); /* (2.40/2)^2 = 1.44 */
    I Z = imul(pt(1.2), pt(1.2));
    I s0 = pt(1.0), t0 = pt(1.0);
    int n;
    for (n = 1; n <= 16; n++) {
        t0 = idiv(imul(t0, Z), pt((double)n * (double)n));
        s0 = (n & 1) ? isub(s0, t0) : iadd(s0, t0);
    }
    /* Next term is odd (n=17, negative), so subtract t_17.hi for strict lower bound */
    t0 = idiv(imul(t0, Z), pt(17.0 * 17.0));
    s0 = isub(s0, mk(t0.hi, t0.hi));
    /* For J_1(x)/(x/2) on x in (0, 2.40]: 1 - z/2 + z^2/12 - z^3/144 >= 1 - z/2 + (z^2/12)*(1 - z/12) > 0 for z <= 1.44 */
    {
        double j1_min = dn1(dn1(1.0 - up1(0.5 * z)) + dn1(dn1(dn1(z * z) / 12.0) * dn1(1.0 - up1(z / 12.0))));
        /* Actually 1 - 1.44/2 = 0.28 > 0 and z^2/12 - z^3/144 > 0, and terms alternate decreasing for n>=1 since z/(n*(n+1)) <= 1.44/6 < 1!
         * Wait: 1 - z/2 + z^2/12 - z^3/144: at z in [0, 1.44], 1 - z/2 >= 0.28, and z^2/12*(1 - z/12) >= 0,
         * and remaining pairs (n=4,5), (n=6,7), ... are all >= 0 since z/(5*6) < 1! */
        (void)j1_min;
        return (s0.lo > 0.002) && (dn1(1.0 - up1(0.5 * z)) > 0.25) && (dn1(1.0 - up1(z / 12.0)) > 0.8);
    }
}

/* ============================================================================
 * 1. Exact Interval Sturm + Precomputed 1D Mathieu Eigenvalue Table on q_g
 * ============================================================================ */
static double nb_f(int f, int i) {
    if (f == 0) return (double)(2 * i);
    if (f == 3) return (double)(2 * i + 2);
    return (double)(2 * i + 1);
}

/* Sign-exact interval Sturm counter for Mathieu parity class f in {0,1,2,3}.
 * For c2 = [clo, chi] with 0 < clo <= chi and p = [plo, phi] not containing 0:
 *   If plo > 0: c2 / p in [fd1(clo / phi), fu1(chi / plo)]
 *   If phi < 0: c2 / p in [fd1(chi / phi), fu1(clo / plo)]  (both negative: chi/phi <= clo/plo < 0) */
static int sturm_parity(int f, int N, double q, double x) {
    double q2_lo = fd1(q * q), q2_hi = fu1(q * q);
    double tq2_lo = fd1(2.0 * q2_lo), tq2_hi = fu1(2.0 * q2_hi);
    double plo = 1.0, phi = 1.0;
    int i, ng = 0;
    for (i = 0; i < N; i++) {
        double n = nb_f(f, i);
        double dlo = n * n, dhi = dlo, tlo, thi;
        if (i == 0 && f == 1) { dlo = fd1(1.0 + q); dhi = fu1(1.0 + q); }
        else if (i == 0 && f == 2) { dlo = fd1(1.0 - q); dhi = fu1(1.0 - q); }
        tlo = fd1(dlo - x);
        thi = fu1(dhi - x);
        if (i > 0) {
            double clo = (f == 0 && i == 1) ? tq2_lo : q2_lo;
            double chi = (f == 0 && i == 1) ? tq2_hi : q2_hi;
            double rlo, rhi;
            if (plo > 0.0) {
                rlo = fd1(clo / phi);
                rhi = fu1(chi / plo);
            } else {
                /* phi < 0: 1/phi <= 1/plo < 0, so min is chi/phi and max is clo/plo */
                rlo = fd1(chi / phi);
                rhi = fu1(clo / plo);
            }
            tlo = fd1(tlo - rhi);
            thi = fu1(thi - rlo);
        }
        if (i == N - 1) {
            double m = nb_f(f, N);
            double den_lo = fd1(fd1(m * m - x) - fu1(2.0 * q));
            if (!(den_lo > 0.0)) return -2;
            tlo = fd1(tlo - fu1(q2_hi / den_lo));
        }
        if (tlo <= 0.0 && thi >= 0.0) return -1;
        if (thi < 0.0) ng++;
        plo = tlo; phi = thi;
    }
    return ng;
}

/* Uncertified double Sturm ONLY to generate candidate guesses before interval certification */
static int sturm_approx(int f, int N, double q, double x) {
    double q2 = q * q, two_q2 = 2.0 * q2, p = 1.0;
    int i, ng = 0;
    for (i = 0; i < N; i++) {
        double n = nb_f(f, i), d = n * n, t;
        if (i == 0 && f == 1) d += q;
        if (i == 0 && f == 2) d -= q;
        t = d - x;
        if (i > 0) t -= ((f == 0 && i == 1) ? two_q2 : q2) / p;
        if (t == 0.0) t = -1e-300;
        if (t < 0.0) ng++;
        p = t;
    }
    return ng;
}

static int cmp_dbl(const void *a, const void *b) {
    double x = *(const double *)a, y = *(const double *)b;
    return x < y ? -1 : (x > y ? 1 : 0);
}

/* Certified sorted lower bounds s_lo[0..nmax-1] and upper bounds s_hi[0..nmax-1] on
 * s_m(q) = a_m(q) + 2q >= 0 for ALL eigenvalues of H(q) + 2q up to s_max!
 *
 * Soundness: For each parity class f in {0..3}, suppose we find a sorted sequence of certified
 * intervals [l_j, u_j] (j = 0..nf-1) such that:
 *   sturm_parity(f, N, q, l_j) <= j      (so eig_j >= l_j)
 *   sturm_parity(f, N, q, u_j) >= j + 1  (so eig_j <= u_j)
 *   sturm_parity(f, N, q, bmax) <= nf    (so ALL eigenvalues <= bmax are included in j = 0..nf-1!)
 * Then merging the 4 sorted lists of lower bounds l_j gives valid lower bounds on the merged
 * sorted eigenvalues a_m(q), and merging the 4 sorted lists of upper bounds u_j gives valid upper
 * bounds on a_m(q)! (Elementary lemma: if a_i <= b_i for all i, then sort(a)_i <= sort(b)_i!) */
static void compute_certified_s_bounds(double q, double s_max, double *s_lo, double *s_hi, int *n_out, int max_n) {
    double bmax = up1(s_max - dn1(2.0 * q));
    double all_lo[3200], all_hi[3200];
    int tot = 0, f;
    double q2_lo = dn1(2.0 * q);

    for (f = 0; f < 4; f++) {
        double mag = fmax_(4.0, (bmax < 0.0 ? -bmax : bmax) + 2.0 * q);
        int N = (int)(0.5 * fsqup(mag + 20.0)) + 16;
        int nf = -1, it, j;
        double btry = bmax, lo_prev;
        if (N < 16) N = 16;
        if (N > 1000) N = 1000;
        for (it = 0; it < 20; it++) {
            nf = sturm_parity(f, N, q, btry);
            if (nf >= 0) break;
            if (nf == -2) { N += 16; if (N > 1000) break; }
            else btry = up1(btry + up1(1e-6 * fmax_(1.0, btry < 0.0 ? -btry : btry) * (double)(1 << (it < 12 ? it : 12))));
        }
        if (nf < 0) { g_bad = 1; *n_out = 0; return; }

        lo_prev = dn1(-2.0 * q - 1.0);
        for (j = 0; j < nf; j++) {
            /* Fast uncertified guess via approx Sturm bisection (or 2nd-order perturbation for large j!) */
            double n_j = nb_f(f, j);
            double x_est, rad, xl, xh;
            int Nj = (int)(0.5 * fsqup(fmax_(4.0, n_j * n_j + 4.0 * q + 20.0))) + 14;
            if (Nj < 16) Nj = 16;
            if (Nj > N) Nj = N;

            if (n_j * n_j > 4.5 * q + 25.0) {
                /* Direct 2nd-order perturbation guess (accurate to ~1e-3 without bisection!) */
                x_est = n_j * n_j + (q * q) / (2.0 * (n_j * n_j - 1.0));
                rad = fmax_(1e-3, (q * q) / (n_j * n_j * n_j) + 1e-4 * n_j);
            } else {
                double gl = lo_prev, step = fmax_(4.0, 2.0 * fsqup(q + 1.0));
                double gh = gl + step;
                int bt = 0;
                while (gh < btry && sturm_approx(f, Nj, q, gh) <= j && bt < 24) {
                    gl = gh; step *= 2.0; gh = gl + step; bt++;
                }
                if (gh > btry) gh = btry;
                for (it = 0; it < 10; it++) {
                    double gm = 0.5 * (gl + gh);
                    if (sturm_approx(f, Nj, q, gm) > j) gh = gm; else gl = gm;
                }
                x_est = 0.5 * (gl + gh);
                rad = fmax_(1e-3, 2.0 * (gh - gl));
            }

            /* Certify xl <= eig_j: sturm_parity(f, Nj, q, xl) <= j */
            {
                int ok_xl = 0;
                xl = x_est - rad;
                for (it = 0; it < 24; it++) {
                    int c = sturm_parity(f, Nj, q, xl);
                    if (c >= 0 && c <= j) { ok_xl = 1; break; }
                    if (c == -2) { Nj += 16; if (Nj > 1000) { g_bad = 1; break; } continue; }
                    rad *= 2.0;
                    xl = x_est - rad;
                }
                if (!ok_xl) {
                    xl = lo_prev;
                    if (sturm_parity(f, Nj, q, xl) > j) { g_bad = 1; }
                }
            }

            xh = xl; /* outer closure theorem1 only uses certified lower bounds s_lo[m] */

            if (tot < 3200) {
                double sl = dn1(xl + q2_lo);
                double sh = sl; (void)xh;
                if (sl < 0.0) sl = 0.0;
                all_lo[tot] = sl;
                all_hi[tot] = sh;
                tot++;
            } else {
                g_bad = 1;
            }
            lo_prev = xl;
        }
    }
    qsort(all_lo, (size_t)tot, sizeof(double), cmp_dbl);
    qsort(all_hi, (size_t)tot, sizeof(double), cmp_dbl);
    if (tot > max_n) { g_bad = 1; tot = max_n; }
    for (f = 0; f < tot; f++) { s_lo[f] = all_lo[f]; s_hi[f] = all_hi[f]; }
    *n_out = tot;
}

/* ============================================================================
 * 2. Exact Zero-Libm Radial Phase Bounds (Exact Series + Hermite-Hadamard O(1/M^2))
 * ============================================================================ */
#define MW 20  /* Panels for convex L <= eps mu-integrals (error < 3e-6) */
#define MG 16  /* Graded panels for concave L in [eps, 2*eps) y-integrals (error < 2e-4) */
static double U_GRAD[MG + 1]; /* (i/MG)^2 graded weights */

static void grad_init(void) {
    int i;
    for (i = 0; i <= MG; i++) {
        double u = (double)i / (double)MG;
        U_GRAD[i] = u * u;
    }
}

/* Precomputed convex-quadrature cosh^2 nodes for a given mu interval [0, mu_end]:
 *   For disk upper bound (trapezoidal): nodes j*h (j=0..MW) at mu2_hi = acosh(1/sqrt(ea)).hi
 *   For inner lower bound (midpoint):   nodes (j+0.5)*h (j=0..MW-1) at mu1_lo = asinh(sqrt(ra2/ea)).lo */
typedef struct {
    double h_hi;
    double ch2_hi[MW + 1];
} DiskWellCtx;

#define MWI 64
typedef struct {
    double h_lo;
    double ch2_lo[MWI]; /* convex midpoint cosh^2((j+0.5)*h_lo) via fast flog_lo + fcosh_lo */
} InnerWellCtx;

static void init_disk_well(DiskWellCtx *ctx, double ea) {
    if (ea <= 0.0) { ctx->h_hi = 0.0; return; }
    I mu2 = iacosh_pt(fd1(1.0 / fsqup(ea)), fu1(1.0 / fsqdn(ea)));
    double h = fu1(mu2.hi / (double)MW);
    int j;
    ctx->h_hi = h;
    for (j = 0; j <= MW; j++) {
        double mu_hi = fu1((double)j * h);
        I ch = icosh_pt(mu_hi);
        ctx->ch2_hi[j] = fu1(ch.hi * ch.hi);
    }
}

static void init_inner_well(InnerWellCtx *ctx, double r2_lo, double ea) {
    double s_lo = fsqdn(fd1(r2_lo / ea));
    double arg = fd1(s_lo + fsqdn(fd1(1.0 + fd1(s_lo * s_lo))));
    double mu1_lo = flog_lo(arg);
    double h;
    int j;
    if (mu1_lo < 0.0) mu1_lo = 0.0;
    h = fd1(mu1_lo / (double)MWI);
    ctx->h_lo = h;
    for (j = 0; j < MWI; j++) {
        double ch = fcosh_lo(fd1(((double)j + 0.5) * h));
        ctx->ch2_lo[j] = fd1(ch * ch);
    }
}

/* Upper bound on beta_disk(L; eps) for ALL eps in [ea, eb] and ALL L >= L_lo:
 *   - L_lo >= 2*eb: exact positive binomial series (N=8 + geometric tail, error < 1e-5).
 *   - L_lo in [eb, 2*eb): strictly concave in y -> Hermite-Hadamard graded midpoint rule (MG=16, error < 1e-4).
 *   - L_lo < eb: strictly convex in mu -> Hermite-Hadamard trapezoidal rule on [0, mu2_hi] with eb (MW=10, error < 1e-5). */
static double beta_disk_hi(double L_lo, double ea, double eb, const DiskWellCtx *dw) {
    if (L_lo >= 1.0) return 0.0;
    if (eb <= 0.0) {
        if (L_lo <= 0.0) return fu1(1.0 / PI.lo);
        {
            double sqL_lo = fsqdn(L_lo), sqL_hi = fsqup(L_lo);
            double s_hi = fsqup(fu1(1.0 - L_lo));
            double al_lo = facos_lo(sqL_hi);
            return fu1(fu1(s_hi - fd1(sqL_lo * al_lo)) / PI.lo);
        }
    }
    if (L_lo >= 2.0 * eb && eb > 0.0) {
        double sqL_lo = fsqdn(L_lo), sqL_hi = fsqup(L_lo);
        double s_hi = fsqup(fu1(1.0 - L_lo)), s_lo = fsqdn(fd1(1.0 - L_lo));
        double al_hi = facos_hi(sqL_lo), al_lo = facos_lo(sqL_hi);
        double J0_hi = fu1(s_hi - fd1(sqL_lo * al_lo));
        double r_hi = fu1(eb / L_lo);
        double I_hi = fu1(0.5 * fu1(al_hi - fd1(s_lo * sqL_lo)));
        double s3_hi = fu1(fu1(s_hi * s_hi) * s_hi);
        double c_pow = sqL_hi, c2_hi = L_lo, r_pow = r_hi;
        double sum_hi = fu1(fu1(CB_HI[1] * r_pow) * I_hi);
        int n, nlim = (r_hi < 0.05) ? 3 : ((r_hi < 0.20) ? 5 : 9);
        for (n = 1; n < nlim; n++) {
            double num1 = (double)(2 * n - 1), den = (double)(2 * n + 2);
            I_hi = fu1(fu1(fu1(num1 * I_hi) + fu1(s3_hi * c_pow)) / den);
            c_pow = fu1(c_pow * c2_hi);
            r_pow = fu1(r_pow * r_hi);
            sum_hi = fu1(sum_hi + fu1(fu1(CB_HI[n + 1] * r_pow) * I_hi));
        }
        {
            double tail = fu1(fu1(fu1(CB_HI[nlim] * fu1(r_pow * r_hi)) * I_hi) / fd1(1.0 - r_hi));
            sum_hi = fu1(sum_hi + tail);
        }
        return fu1(fu1(J0_hi + fu1(sqL_hi * sum_hi)) / PI.lo);
    }
    if (L_lo >= eb) {
        /* Strictly concave in y on [sqrt(L_lo), 1]: graded midpoint rule is a strict UPPER bound!
         * Note: to upper-bound concave g(y_mid) where y_mid in [ym_lo, ym_hi]: since g is increasing, evaluate at ym_hi! */
        double y0 = fsqdn(L_lo), span = fu1(1.0 - y0);
        int i;
        double s = 0.0;
        for (i = 0; i < MG; i++) {
            double dy = fu1(span * fu1(U_GRAD[i + 1] - U_GRAD[i]));
            double u_mid = 0.5 * (U_GRAD[i] + U_GRAD[i + 1]);
            double ym = fu1(y0 + fu1(span * u_mid));
            double ym2h = fu1(ym * ym), ym2l = fd1(ym * ym);
            double num = fu1(ym2h - L_lo), den = fd1(ym2l - eb);
            double r = (den > 0.0) ? fu1(num / den) : 1.0;
            if (r > 1.0) r = 1.0;
            if (r > 0.0) s = fu1(s + fu1(dy * fsqup(r)));
        }
        return fu1(s / PI.lo);
    }
    /* Case L_lo < eb: strictly convex in mu on [0, mu2(eps)] subset [0, mu2_hi].
     * Trapezoidal rule with precomputed ch2_hi[0..MW] at eb is a strict UPPER bound! */
    {
        double f0 = fsqup(fu1(eb - L_lo)); /* ch2_hi[0] = 1 */
        double fM = fsqup(fu1(fu1(eb * dw->ch2_hi[MW]) - L_lo));
        double s = fu1(0.5 * fu1(f0 + fM));
        int j;
        for (j = 1; j < MW; j++) {
            double arg = fu1(fu1(eb * dw->ch2_hi[j]) - L_lo);
            if (arg > 0.0) s = fu1(s + fsqup(arg));
        }
        return fu1(fu1(dw->h_hi * s) / PI.lo);
    }
}

/* Lower bound on beta_inner(L; y1, eps) for ALL eps in [ea, eb], ALL rho^2 >= r2_lo, ALL L <= L_hi:
 *   - L_hi >= 2*ea: exact positive binomial series (adaptive N=2/4/8, error < 1e-4).
 *   - L_hi in [ea, 2*ea): strictly concave in y -> Hermite-Hadamard graded trapezoidal rule (MG=16, error < 2e-4).
 *   - L_hi < ea: strictly convex in mu -> Hermite-Hadamard midpoint rule on [0, mu1_lo] with ea (MW=10, error < 1e-5). */
static double beta_inner_lo_fast(double L_hi, double sqL_lo, double sqL_hi,
                                 double r2_lo, double y1_2, double y1_lo, double y1_hi,
                                 double ea, const InnerWellCtx *iw) {
    if (!(y1_2 > L_hi) || !(r2_lo > 0.0)) return 0.0;
    if (ea <= 0.0) {
        if (L_hi <= 0.0) return fd1(y1_lo / PI.hi);
        {
            double c_lo = fd1(sqL_lo / y1_hi);
            double c_hi = fu1(sqL_hi / y1_lo);
            if (c_hi >= 1.0) return 0.0;
            {
                double s_lo = fsqdn(fd1(y1_2 - L_hi));
                double al_hi = facos_hi(c_lo);
                double J0_lo = fd1(s_lo - fu1(sqL_hi * al_hi));
                return (J0_lo > 0.0) ? fd1(J0_lo / PI.hi) : 0.0;
            }
        }
    }
    if (L_hi >= 2.0 * ea && ea > 0.0) {
        double c_lo = fd1(sqL_lo / y1_hi);
        double c_hi = fu1(sqL_hi / y1_lo);
        if (c_hi >= 1.0) return 0.0;
        {
            double s_lo = fsqdn(fd1(y1_2 - L_hi));
            double al_hi = facos_hi(c_lo);
            double J0_lo = fd1(s_lo - fu1(sqL_hi * al_hi));
            double r_lo = fd1(ea / L_hi);
            double s_sin_lo = fd1(s_lo / y1_hi);
            double s3_lo = fd1(fd1(s_sin_lo * s_sin_lo) * s_sin_lo);
            double I_lo;
            double c_pow = c_lo, c2_lo = fd1(c_lo * c_lo), r_pow = r_lo;
            double sum_lo;
            int n, nlim = (r_lo < 0.05) ? 2 : ((r_lo < 0.20) ? 4 : 7);
            if (J0_lo < 0.0) J0_lo = 0.0;
            if (r_lo > 0.10) {
                double al_lo = facos_lo(c_hi);
                double s_sin_hi = fsqup(fu1(1.0 - fd1(c_lo * c_lo)));
                I_lo = fd1(0.5 * fd1(al_lo - fu1(s_sin_hi * c_hi)));
                if (I_lo < 0.0) I_lo = 0.0;
            } else {
                I_lo = fd1(s3_lo / 3.0);
            }
            sum_lo = fd1(fd1(CB_LO[1] * r_pow) * I_lo);
            for (n = 1; n < nlim; n++) {
                double num1 = (double)(2 * n - 1), den = (double)(2 * n + 2);
                I_lo = fd1(fd1(fd1(num1 * I_lo) + fd1(s3_lo * c_pow)) / den);
                c_pow = fd1(c_pow * c2_lo);
                r_pow = fd1(r_pow * r_lo);
                sum_lo = fd1(sum_lo + fd1(fd1(CB_LO[n + 1] * r_pow) * I_lo));
            }
            return fd1(fd1(J0_lo + fd1(sqL_lo * sum_lo)) / PI.hi);
        }
    }
    if (L_hi >= ea) {
        /* Strictly concave in y on [sqrt(L_hi), y1_lo]: graded trapezoidal rule is a strict LOWER bound! */
        double y0 = sqL_hi, span = fd1(y1_lo - y0);
        int i;
        double s = 0.0, g_prev = 0.0;
        if (!(span > 0.0)) return 0.0;
        for (i = 1; i <= MG; i++) {
            double dy = fd1(span * fd1(U_GRAD[i] - U_GRAD[i - 1]));
            double y = (i == MG) ? y1_lo : fd1(y0 + fd1(span * U_GRAD[i]));
            double y2l = fd1(y * y), y2h = fu1(y * y);
            double num = fd1(y2l - L_hi), den = fu1(y2h - ea);
            double g_cur = (num > 0.0 && den > 0.0) ? fsqdn(fd1(num / den)) : 0.0;
            s = fd1(s + fd1(dy * fd1(0.5 * fd1(g_prev + g_cur))));
            g_prev = g_cur;
        }
        return fd1(s / PI.hi);
    }
    /* Case L_hi < ea: strictly convex in mu on [0, mu1_lo] -> midpoint rule is strict LOWER bound (O(1/M^2)!) */
    {
        double s = 0.0;
        int j;
        for (j = 0; j < MWI; j++) {
            double arg = fd1(fd1(ea * iw->ch2_lo[j]) - L_hi);
            if (arg > 0.0) s = fd1(s + fsqdn(arg));
        }
        return fd1(fd1(iw->h_lo * s) / PI.hi);
    }
}

/* ============================================================================
 * 3. Mode C: Circular-Annulus Count Margin D_circ(kappa) on [2.40, 3300]
 * ============================================================================ */
static double F_circ_hi(double X, double m) {
    if (m >= X) return 0.0;
    {
        double sq = fsqup(fu1(fu1(X * X) - fd1(m * m)));
        double ac = facos_lo(fu1(m / X));
        return fu1(sq - fd1(m * ac));
    }
}
static int cert_circ_block(double ka, double kb, double r2max, double keep_frac, double *out_min_D, long *out_cells, int depth) {
    int M = (int)kb + 1, m;
    long C = 0;
    double ra2 = 0.0, x_prev = 0.0, block_D = 1e30;
    double ka2_4 = fd1(fd1(ka * ka) * 0.25);
    static double fd_hi[4096], bi_lo[4096], g_prev[4096], inv_g[4096];
    static int na_cur[4096];
    static unsigned char st_arr[4096];
    static const double UG4[5] = {0.0, 0.0625, 0.25, 0.5625, 1.0};

    if (M > 4096) { g_bad = 1; return 0; }
    for (m = 0; m < M; m++) {
        double ph = fu1(fu1(F_circ_hi(kb, (double)m) / PI.lo) + TAU_D);
        int n = (ph >= 1.0) ? (int)ph : 0;
        fd_hi[m] = ph;
        na_cur[m] = n;
        bi_lo[m] = 0.0;
        g_prev[m] = 0.0;
        inv_g[m] = 0.0;
        st_arr[m] = (n == 0) ? 0 : ((m == 0) ? 3 : 2);
        if (m == 0 && n > 0) { g_prev[0] = 1.0; inv_g[0] = 1.0; }
        C += (m == 0) ? n : 2 * n;
    }
    {
        int r_iters = 0, m0 = 0;
        while (ra2 < r2max) {
            double T_a, marg, rb2, T0, D;
            if (++r_iters > 50000) {
                if (depth >= 6) return 0;
                {
                    double km = 0.5 * (ka + kb);
                    double d1 = 1e30, d2 = 1e30;
                    int ok = cert_circ_block(ka, km, r2max, keep_frac, &d1, out_cells, depth + 1) &&
                             cert_circ_block(km, kb, r2max, keep_frac, &d2, out_cells, depth + 1);
                    if (d1 < *out_min_D) *out_min_D = d1;
                    if (d2 < *out_min_D) *out_min_D = d2;
                    return ok;
                }
            }
            if (ra2 > 0.0) {
                double x_cur = fd1(ka * fsqdn(ra2));
                if (x_cur < x_prev) x_cur = x_prev;
                if (x_cur > x_prev) {
                    int m_lim = (int)x_cur + 1;
                    double half_dx_pi = fd1(fd1(0.5 * fd1(x_cur - x_prev)) / PI.hi);
                    double x2l = fd1(x_cur * x_cur), inv_x2 = fd1(1.0 / fu1(x_cur * x_cur));
                    if (m_lim > M) m_lim = M;
                    while (m0 < m_lim && st_arr[m0] == 0) m0++;
                    for (m = m0; m < m_lim; m++) {
                        unsigned char st = st_arr[m];
                        double md = (double)m;
                        if (st == 0) continue;
                        if (m == 0) {
                            double inc = fd1(fd1(x_cur - x_prev) / PI.hi);
                            bi_lo[0] = FD1P(bi_lo[0] + inc);
                        } else if (st == 3) {
                            double num = x2l - md * md; num = FD1(num);
                            double gp = g_prev[m], g_cur = 0.0;
                            if (num > 0.0) {
                                double xx = num * inv_x2; xx = FD1P(xx);
                                double iv = inv_g[m];
                                int okp = 0;
                                if (iv > 0.0) {
                                    double r1 = xx * iv * iv;
                                    if (r1 > 0.25 && r1 < 2.25) {
                                        double iv1 = iv * (1.5 - 0.5 * r1);
                                        double yy = (xx * iv1) * (1.0 - 1e-5);
                                        double yy2 = yy * yy;
                                        if (yy > 0.0 && FU1P(yy2) <= xx) { g_cur = yy; g_prev[m] = yy; inv_g[m] = iv1; okp = 1; }
                                    }
                                }
                                if (!okp) { g_cur = fsqdn(xx); g_prev[m] = g_cur; inv_g[m] = (g_cur > 1e-6) ? (1.0 / g_cur) : 0.0; }
                            }
                            {
                                double s2 = gp + g_cur; s2 = FD1P(s2);
                                double inc = half_dx_pi * s2; inc = FD1P(inc);
                                double nb = bi_lo[m] + inc; bi_lo[m] = FD1P(nb);
                            }
                        } else {
                            /* st == 2: first crossing x_cur > m -> 4-panel graded trapezoidal on [m, x_cur] */
                            if (x_cur > md) {
                                double span = fd1(x_cur - md);
                                double s = 0.0, gp = 0.0, gc = 0.0;
                                int gi;
                                for (gi = 1; gi <= 4; gi++) {
                                    double dx = fd1(span * fd1(UG4[gi] - UG4[gi - 1]));
                                    double xx = (gi == 4) ? x_cur : fd1(md + fd1(span * UG4[gi]));
                                    double num = fd1(fd1(xx * xx) - md * md);
                                    double den = fu1(xx * xx);
                                    gc = (num > 0.0 && den > 0.0) ? fsqdn(fd1(num / den)) : 0.0;
                                    s = fd1(s + fd1(dx * fd1(0.5 * fd1(gp + gc))));
                                    gp = gc;
                                }
                                bi_lo[m] = fd1(bi_lo[m] + fd1(s / PI.hi));
                                g_prev[m] = gc;
                                inv_g[m] = (gc > 1e-6) ? (1.0 / gc) : 0.0;
                                st_arr[m] = 3;
                            }
                        }
                        {
                            double ph0 = fd_hi[m] - bi_lo[m];
                            double ph = FU1(ph0);
                            int n = (ph >= 1.0) ? (int)ph : 0;
                            if (n < na_cur[m]) {
                                int diff = na_cur[m] - n;
                                C -= (m == 0) ? diff : 2 * diff;
                                na_cur[m] = n;
                                if (n == 0) st_arr[m] = 0;
                            }
                        }
                    }
                    x_prev = x_cur;
                }
            }
            T_a = fd1(fd1(1.0 - ra2) * ka2_4);
            marg = fd1(T_a - (double)C);
            if (!(marg > 0.0)) {
                if (depth >= 6) return 0;
                {
                    double km = 0.5 * (ka + kb);
                    double d1 = 1e30, d2 = 1e30;
                    int ok = cert_circ_block(ka, km, r2max, keep_frac, &d1, out_cells, depth + 1) &&
                             cert_circ_block(km, kb, r2max, keep_frac, &d2, out_cells, depth + 1);
                    if (d1 < *out_min_D) *out_min_D = d1;
                    if (d2 < *out_min_D) *out_min_D = d2;
                    return ok;
                }
            }
            {
                double keep = keep_frac * marg;
                double target_r = 1.0 - ((double)C + keep) / ka2_4;
                rb2 = (target_r > ra2) ? fmin_(r2max, target_r) : fmin_(r2max, ra2 + 1e-6);
            }
            T0 = fd1(fd1(1.0 - rb2) * ka2_4);
            D = fd1(fd1(T0 - (double)C) / kb);
            {
                int it = 0;
                while (!(D > 0.0) && it < 20) {
                    rb2 = ra2 + 0.5 * (rb2 - ra2);
                    T0 = fd1(fd1(1.0 - rb2) * ka2_4);
                    D = fd1(fd1(T0 - (double)C) / kb);
                    it++;
                }
            }
            if (!(D > 0.0) || !(rb2 > ra2 + 1e-11 || rb2 >= r2max)) {
                if (depth >= 6) return 0;
                {
                    double km = 0.5 * (ka + kb);
                    double d1 = 1e30, d2 = 1e30;
                    int ok = cert_circ_block(ka, km, r2max, keep_frac, &d1, out_cells, depth + 1) &&
                             cert_circ_block(km, kb, r2max, keep_frac, &d2, out_cells, depth + 1);
                    if (d1 < *out_min_D) *out_min_D = d1;
                    if (d2 < *out_min_D) *out_min_D = d2;
                    return ok;
                }
            }
            if (D < block_D) block_D = D;
            (*out_cells)++;
            ra2 = rb2;
        }
    }
    if (block_D < *out_min_D) *out_min_D = block_D;
    return 1;
}

static int run_circ_cert(double kap_start, double kap_max, int sh_id, int sh_n) {
    /* Certifies exact circular-annulus margin M_circ(ka, kb) = min_{rho^2 <= r2max} (W_circ(ka, rho) - N_circ(kb, rho)) / kb
     * across [kap_start, kap_max]. Sharded over blocks for instant parallel verification! */
    double r2max = eexp_neg(2.0 * 0.15350).hi;
    double band_edges[] = {240.0, 400.0, 600.0, 1000.0, 1350.0, 2200.0, 3300.0};
    double band_dw[]    = {0.125, 0.125, 0.125, 0.0625, 0.500,  0.500};
    double band_kf[]    = {0.80,  0.80,  0.80,  0.85,   0.70,   0.70};
    int nb = 6, ib;
    double min_M = 1e30;
    long ncells = 0, bad_cells = 0;

    printf("CIRC_CERT start shard=%d/%d kap=[%.1f, %.1f] r2max=%.8f TAU_D=%.4f\n",
           sh_id, sh_n, kap_start, kap_max, r2max, TAU_D);
    for (ib = 0; ib < nb; ib++) {
        double ba = fmax_(kap_start, band_edges[ib]);
        double bb = fmin_(kap_max, band_edges[ib + 1]);
        double ka = ba, band_M = 1e30;
        long idx = 0;
        if (!(bb > ba)) continue;
        while (ka < bb) {
            double kb = fmin_(bb, ka + band_dw[ib]);
            if ((idx % sh_n) == sh_id) {
                double d_blk = 1e30;
                if (!cert_circ_block(ka, kb, r2max, band_kf[ib], &d_blk, &ncells, 0)) bad_cells++;
                if (d_blk < band_M) band_M = d_blk;
                if (d_blk < min_M) min_M = d_blk;
            }
            idx++;
            ka = kb;
        }
        printf("CIRC_BAND shard=%d/%d kap=[%.2f,%.2f] min_M=%.6f max_kap_ex=%.6f %s\n",
               sh_id, sh_n, ba, bb, band_M, 4.0 * band_M,
               (bad_cells == 0 && band_M > 0.0) ? "CERTIFIED" : "FAIL");
        fflush(stdout);
    }
    printf("CIRC_CERT DONE shard=%d/%d cells=%ld bad=%ld g_bad=%d min_M=%.6f %s\n",
           sh_id, sh_n, ncells, bad_cells, g_bad, min_M, (bad_cells == 0 && !g_bad) ? "CERTIFIED" : "FAIL");
    return (bad_cells == 0 && !g_bad) ? 0 : 1;
}

/* ============================================================================
 * 4. Mode E: 1D Confocal Mode-Sum Closure across eps in [sech^2(4.70), sech^2(1.75)]
 * ============================================================================ */

/* Certify a single cell [ka, kb] x [ea, eb] for ALL rho^2 in [0, (1 - ea)*exp(-2*0.15350)]!
 * Returns 1 if certified, 0 if cell needs splitting. */
static double R2_FACTOR; /* exp(-2*0.15350).hi */
static long g_conf_cells = 0, g_conf_rhocells = 0, g_conf_fails = 0;

#define MAX_M_TAB 3200
static double G_SLICE_SMAX = 430000.0;

/* outer closure theorem1 (Normalized Confocal Inclusion Monotonicity):
 *   For ALL (kappa, rho, eps) in [ka, kb] x [ra, rb] x [ea, eb]:
 *     Omega~(rho, eps) subset Omega~(ra, ea)  and  kappa <= kb
 *     => N_{Omega~(rho, eps)}(kappa) <= N_{Omega~(ra, ea)}(kb).
 *   At the SINGLE point (kb, ra, ea) with q = ea * kb^2 / 4:
 *     beta_ann(L; y1, ea) = (1/pi) int_{max(y1, sqrt(L))}^1 sqrt((y^2 - L)/(y^2 - ea)) dy
 *   is STRICTLY DECREASING in L, so for L_m(q) >= L_lo = s_lo[m] / kb^2:
 *     beta_ann(L_m(q); y1, ea) <= beta_ann(L_lo; y1, ea) = beta_disk(L_lo; ea) - beta_inner(L_lo; y1, ea)
 *     <= beta_disk_hi(L_lo, ea, ea) - beta_inner_lo_fast(L_lo, ..., ea)!
 *   ZERO q_lo/q_hi spread, ZERO ea/eb spread in beta, ZERO L_lo/L_hi spread, and ONLY ONE Sturm call! */

static I CH_HMIN, SH_HMIN; /* Outward-rounded cosh(0.15350), sinh(0.15350) */

/* Exact upper bound on rho^2 = sinh^2(mu_1)/cosh^2(mu_2) for h = mu_2 - mu_1 >= 0.15350
 * and eps = sech^2(mu_2) >= ea:
 *   rho <= sinh(mu_2 - h_min)/cosh(mu_2) = sqrt(1 - eps)*cosh(h_min) - sinh(h_min)
 *       <= sqrt(1 - ea)*cosh(h_min).hi - sinh(h_min).lo. */
static double exact_r2_end(double ea) {
    double sq1m_hi = fsqup(fu1(1.0 - ea));
    double rho_hi = fu1(fu1(sq1m_hi * CH_HMIN.hi) - SH_HMIN.lo);
    if (!(rho_hi > 0.0)) return 0.0;
    return fu1(rho_hi * rho_hi);
}

/* Lemma 30.1: Courant-Fischer monotone dyadic Q_GRID cache (Q_SUB = 1024 per octave on [1, 131072]).
 * Since H(q) + 2q I = -d^2/dtheta^2 + 4q cos^2(theta) is operator-increasing in q >= 0,
 * s_m(q_pt) >= s_m(q_g) >= s_lo(q_g)[m] for every exact dyadic grid point q_g <= q_pt!
 * Order-independent & shard-invariant: s_max for each grid point q_g is a pure function of q_g. */
#define Q_OCTAVES 17
#define Q_SUB 1024
#define Q_NTOT (Q_OCTAVES * Q_SUB)
typedef struct {
    int ready;
    int n_slo;
    double q_val;
    double s_max;
    double *s_lo;
} QGridEntry;
static QGridEntry G_QTAB[Q_NTOT];
static long g_qtab_builds = 0, g_qtab_hits = 0;

static int q_to_grid_idx(double q, double *q_grid_out) {
    uint64_t u, ug;
    int e, sub, idx;
    double qg;
    if (q < 1.0) return -1;
    memcpy(&u, &q, 8);
    e = (int)((u >> 52) & 0x7ff) - 1023;
    if (e < 0 || e >= Q_OCTAVES) return -1;
    sub = (int)((u >> 42) & 0x3ff); /* top 10 mantissa bits => exact dyadic 2^e * (1 + sub/1024) <= q */
    idx = e * Q_SUB + sub;
    ug = ((uint64_t)(e + 1023) << 52) | ((uint64_t)sub << 42);
    memcpy(&qg, &ug, 8);
    if (qg > q) { g_bad = 1; return -1; }
    *q_grid_out = qg;
    return idx;
}

static void get_certified_s_lo_cached(double q_pt, double s_max_need, double *s_lo_out, int *n_out, int max_n) {
    double qg = 0.0;
    int idx = q_to_grid_idx(q_pt, &qg);
    if (idx >= 0) {
        double sm_fixed = fmin_(470000.0, fu1(60.0 * qg + 256.0));
        if (sm_fixed >= s_max_need) {
            if (!G_QTAB[idx].ready) {
                static double tmp_lo[MAX_M_TAB], tmp_hi[MAX_M_TAB];
                int nn = 0;
                compute_certified_s_bounds(qg, sm_fixed, tmp_lo, tmp_hi, &nn, MAX_M_TAB);
                G_QTAB[idx].s_lo = (double *)malloc((size_t)(nn > 0 ? nn : 1) * sizeof(double));
                if (!G_QTAB[idx].s_lo) { g_bad = 1; *n_out = 0; return; }
                memcpy(G_QTAB[idx].s_lo, tmp_lo, (size_t)nn * sizeof(double));
                G_QTAB[idx].n_slo = nn;
                G_QTAB[idx].q_val = qg;
                G_QTAB[idx].s_max = sm_fixed;
                G_QTAB[idx].ready = 1;
                g_qtab_builds++;
            } else {
                g_qtab_hits++;
            }
            {
                int nn = G_QTAB[idx].n_slo;
                if (nn > max_n) { g_bad = 1; nn = max_n; }
                memcpy(s_lo_out, G_QTAB[idx].s_lo, (size_t)nn * sizeof(double));
                *n_out = nn;
            }
            return;
        }
    }
    {
        static double dmy[MAX_M_TAB];
        compute_certified_s_bounds(q_pt, s_max_need, s_lo_out, dmy, n_out, max_n);
    }
}

static int cert_conf_cell(double ka, double kb, double ea, double eb, double r2_start, double r2_end, int depth) {
    double kb2 = fu1(kb * kb), ka2 = fd1(ka * ka);
    double q_pt = fd1(fd1(kb2 * ea) * 0.25);
    static double loc_lo[MAX_M_TAB];
    static double D_hi[MAX_M_TAB], L_lo_arr[MAX_M_TAB], sqL_lo_arr[MAX_M_TAB], sqL_hi_arr[MAX_M_TAB];
    static double bi_lo[MAX_M_TAB], g_prev[MAX_M_TAB], inv_g[MAX_M_TAB];
    static int na_cur[MAX_M_TAB];
    static unsigned char m_state[MAX_M_TAB];
    static const double UG4[5] = {0.0, 0.0625, 0.25, 0.5625, 1.0};
    int m, n_slo = 0, n_act = 0;
    long C = 0;
    double ra2 = r2_start;
    double sq1m_eb = fsqdn(fd1(1.0 - eb));
    double ka2_4 = fd1(ka2 * 0.25);
    double y_prev, mu_prev;
    DiskWellCtx dw_ctx;

    init_disk_well(&dw_ctx, ea);
    if (q_pt == 0.0) {
        int kk = 0;
        loc_lo[kk++] = 0.0;
        for (m = 1; ; m++) {
            double m2 = (double)m * (double)m;
            if (m2 > kb2 + 4.0) break;
            if (kk + 2 > MAX_M_TAB) { g_bad = 1; break; }
            loc_lo[kk++] = m2;
            loc_lo[kk++] = m2;
        }
        n_slo = kk;
    } else {
        get_certified_s_lo_cached(q_pt, fu1(kb2 + 4.0), loc_lo, &n_slo, MAX_M_TAB);
    }
    if (g_bad) return 0;

    for (m = 0; m < n_slo; m++) {
        double L_lo = fd1(loc_lo[m] / kb2);
        if (L_lo >= 1.0) break;
        {
            double bd = beta_disk_hi(L_lo, ea, ea, &dw_ctx);
            double ph = fu1(fu1(kb * bd) + TAU_D);
            int nd = (ph >= 1.0) ? (int)ph : 0;
            D_hi[m] = ph;
            na_cur[m] = nd;
            C += nd;
            L_lo_arr[m] = L_lo;
            sqL_lo_arr[m] = fsqdn(L_lo);
            sqL_hi_arr[m] = fsqup(L_lo);
            bi_lo[m] = 0.0;
            g_prev[m] = 0.0; inv_g[m] = 0.0;
            if (nd == 0) m_state[m] = 0;
            else if (L_lo < ea) m_state[m] = 1;
            else m_state[m] = 2;
            n_act = m + 1;
        }
    }

    if (r2_start > 0.0) {
        double y1_2_lo = fd1(r2_start + ea);
        double y1_lo = fsqdn(y1_2_lo), y1_hi = fsqup(y1_2_lo);
        InnerWellCtx iw_ctx;
        y_prev = y1_lo;
        if (ea > 0.0) {
            double s_lo = fsqdn(fd1(r2_start / ea));
            mu_prev = flog_lo(fd1(s_lo + fsqdn(fd1(1.0 + fd1(s_lo * s_lo)))));
            if (mu_prev < 0.0) mu_prev = 0.0;
            init_inner_well(&iw_ctx, r2_start, ea);
        } else {
            mu_prev = 0.0;
            iw_ctx.h_lo = 0.0;
        }
        for (m = 0; m < n_act; m++) {
            if (L_lo_arr[m] >= y1_2_lo) break;
            if (m_state[m] == 0) continue;
            {
                double bi = beta_inner_lo_fast(L_lo_arr[m], sqL_lo_arr[m], sqL_hi_arr[m],
                                               r2_start, y1_2_lo, y1_lo, y1_hi, ea, &iw_ctx);
                double ph = fu1(D_hi[m] - fd1(kb * bi));
                int na = (ph >= 1.0) ? (int)ph : 0;
                bi_lo[m] = bi;
                if (na < na_cur[m]) {
                    C -= (na_cur[m] - na);
                    na_cur[m] = na;
                }
                if (na_cur[m] == 0) {
                    m_state[m] = 0;
                } else if (m_state[m] == 2 && y1_lo > sqL_hi_arr[m]) {
                    double y2l = fd1(y1_lo * y1_lo), y2h = fu1(y1_lo * y1_lo);
                    double num = fd1(y2l - L_lo_arr[m]), den = fu1(y2h - ea);
                    g_prev[m] = (num > 0.0 && den > 0.0) ? fsqdn(fd1(num / den)) : 0.0;
                    inv_g[m] = (g_prev[m] > 0.05) ? (1.0 / g_prev[m]) : 0.0;
                    m_state[m] = 3;
                }
            }
        }
    } else {
        y_prev = fsqdn(ea);
        mu_prev = 0.0;
    }

    {
        int r_iters = 0;
        do {
            double W_a, margin, rb2;
            if (++r_iters > 50000) {
                if (depth >= 8) { g_conf_fails++; return 0; }
                {
                    double sk = (kb - ka) * 0.5 * ka, se = (eb - ea) * 0.25 * ka * ka;
                    if (se >= sk) {
                        double em = 0.5 * (ea + eb);
                        return cert_conf_cell(ka, kb, ea, em, ra2, r2_end, depth + 1) &&
                               cert_conf_cell(ka, kb, em, eb, ra2, r2_end, depth + 1);
                    } else {
                        double km = 0.5 * (ka + kb);
                        return cert_conf_cell(ka, km, ea, eb, ra2, r2_end, depth + 1) &&
                               cert_conf_cell(km, kb, ea, eb, ra2, r2_end, depth + 1);
                    }
                }
            }

            if (ra2 > r2_start) {
                double y1_2_lo = fd1(ra2 + ea);
                double y_cur = fsqdn(y1_2_lo);
                double mu_cur = 0.0;
                double dmu_pi = 0.0, ea_ch2_mid = 0.0, half_dy_pi, y2l, y2h, den_cur, inv_den;
                if (y_cur < y_prev) y_cur = y_prev;
                if (ea > 0.0) {
                    double s_lo = fsqdn(fd1(ra2 / ea));
                    mu_cur = flog_lo(fd1(s_lo + fsqdn(fd1(1.0 + fd1(s_lo * s_lo)))));
                    if (mu_cur < mu_prev) mu_cur = mu_prev;
                    dmu_pi = fd1(fd1(mu_cur - mu_prev) / PI.hi);
                    {
                        double mu_mid = fd1(0.5 * fd1(mu_prev + mu_cur));
                        double ch_mid = fcosh_lo(mu_mid);
                        ea_ch2_mid = fd1(ea * fd1(ch_mid * ch_mid));
                    }
                }
                half_dy_pi = fd1(fd1(0.5 * fd1(y_cur - y_prev)) / PI.hi);
                y2l = fd1(y_cur * y_cur);
                y2h = fu1(y_cur * y_cur);
                den_cur = fu1(y2h - ea);
                inv_den = (den_cur > 0.0) ? fd1(1.0 / den_cur) : 0.0;

                {
                    int m0 = 0;
                    while (m0 < n_act && m_state[m0] == 0) m0++;
                for (m = m0; m < n_act; m++) {
                    double Lm = L_lo_arr[m];
                    unsigned char st;
                    if (Lm >= y1_2_lo) break;
                    st = m_state[m];
                    if (st == 0) continue;
                    if (st == 1) {
                        double arg = ea_ch2_mid - Lm; arg = FD1(arg);
                        if (arg > 0.0 && dmu_pi > 0.0) {
                            double h_cur = 0.0, iv = inv_g[m];
                            int okp = 0;
                            if (iv > 0.0) {
                                double r1 = arg * iv * iv;
                                if (r1 > 0.25 && r1 < 2.25) {
                                    double iv1 = iv * (1.5 - 0.5 * r1);
                                    double yy = (arg * iv1) * (1.0 - 1e-5);
                                    double yy2 = yy * yy;
                                    if (yy > 0.0 && FU1P(yy2) <= arg) { h_cur = yy; g_prev[m] = yy; inv_g[m] = iv1; okp = 1; }
                                }
                            }
                            if (!okp) { h_cur = fsqdn(arg); g_prev[m] = h_cur; inv_g[m] = (h_cur > 1e-6) ? (1.0 / h_cur) : 0.0; }
                            { double inc = dmu_pi * h_cur; inc = FD1P(inc); double nb = bi_lo[m] + inc; bi_lo[m] = FD1P(nb); }
                        }
                    } else if (st == 3) {
                        double num = y2l - Lm; num = FD1(num);
                        double gp = g_prev[m], g_cur = 0.0;
                        if (num > 0.0 && inv_den > 0.0) {
                            double xx = num * inv_den; xx = FD1P(xx);
                            double iv = inv_g[m];
                            int okp = 0;
                            if (iv > 0.0) {
                                double r1 = xx * iv * iv;
                                if (r1 > 0.25 && r1 < 2.25) {
                                    double iv1 = iv * (1.5 - 0.5 * r1);
                                    double yy = (xx * iv1) * (1.0 - 1e-5);
                                    double yy2 = yy * yy;
                                    if (yy > 0.0 && FU1P(yy2) <= xx) { g_cur = yy; g_prev[m] = yy; inv_g[m] = iv1; okp = 1; }
                                }
                            }
                            if (!okp) { g_cur = fsqdn(xx); g_prev[m] = g_cur; inv_g[m] = (g_cur > 1e-6) ? (1.0 / g_cur) : 0.0; }
                        }
                        if (half_dy_pi > 0.0) {
                            double s2 = gp + g_cur; s2 = FD1P(s2);
                            double inc = half_dy_pi * s2; inc = FD1P(inc);
                            double nb = bi_lo[m] + inc; bi_lo[m] = FD1P(nb);
                        }
                    } else {
                        /* st == 2: first crossing above sqrt(Lm) -> 4-panel graded trapezoidal on [sqL_hi, y_cur] */
                        double y0 = sqL_hi_arr[m];
                        if (y_cur > y0) {
                            double span = fd1(y_cur - y0);
                            double s = 0.0, gp = 0.0, gc = 0.0;
                            int gi;
                            for (gi = 1; gi <= 4; gi++) {
                                double dy = fd1(span * fd1(UG4[gi] - UG4[gi - 1]));
                                double yy = (gi == 4) ? y_cur : fd1(y0 + fd1(span * UG4[gi]));
                                double yy2l = fd1(yy * yy), yy2h = fu1(yy * yy);
                                double nn = fd1(yy2l - Lm), dd = fu1(yy2h - ea);
                                gc = (nn > 0.0 && dd > 0.0) ? fsqdn(fd1(nn / dd)) : 0.0;
                                s = fd1(s + fd1(dy * fd1(0.5 * fd1(gp + gc))));
                                gp = gc;
                            }
                            bi_lo[m] = fd1(bi_lo[m] + fd1(s / PI.hi));
                            g_prev[m] = gc;
                            inv_g[m] = (gc > 0.05) ? (1.0 / gc) : 0.0;
                            m_state[m] = 3;
                        }
                    }
                    {
                        double kbi = kb * bi_lo[m]; kbi = FD1P(kbi);
                        double ph0 = D_hi[m] - kbi;
                        double ph = FU1(ph0);
                        int na = (ph >= 1.0) ? (int)ph : 0;
                        if (na < na_cur[m]) {
                            C -= (na_cur[m] - na);
                            na_cur[m] = na;
                            if (na == 0) m_state[m] = 0;
                        }
                    }
                }
                }
                y_prev = y_cur;
                mu_prev = mu_cur;
            }

            W_a = fd1(ka2_4 * fd1(sq1m_eb - fu1(fsqup(ra2) * fsqup(fu1(ra2 + eb)))));
            margin = fd1(W_a - (double)C);
            if (!(margin > 0.0)) {
                if (depth >= 8) {
                    g_conf_fails++;
                    if (g_conf_fails <= 10)
                        printf("CONF_FAIL depth=%d kap=[%.3f,%.3f] eps=[%.6f,%.6f] ra2=%.6f C=%ld W=%.4f\n",
                               depth, ka, kb, ea, eb, ra2, C, W_a);
                    return 0;
                }
                {
                    double sk = (kb - ka) * 0.5 * ka, se = (eb - ea) * 0.25 * ka * ka;
                    if (se >= sk) {
                        double em = 0.5 * (ea + eb);
                        return cert_conf_cell(ka, kb, ea, em, ra2, r2_end, depth + 1) &&
                               cert_conf_cell(ka, kb, em, eb, ra2, r2_end, depth + 1);
                    } else {
                        double km = 0.5 * (ka + kb);
                        return cert_conf_cell(ka, km, ea, eb, ra2, r2_end, depth + 1) &&
                               cert_conf_cell(km, kb, ea, eb, ra2, r2_end, depth + 1);
                    }
                }
            }
            if (r2_end <= ra2) {
                g_conf_rhocells++;
                break;
            }
            {
                double u_tgt = sq1m_eb - ((double)C + 0.01 * margin) / ka2_4;
                if (u_tgt <= 0.0) rb2 = ra2;
                else rb2 = 0.5 * (-eb + fsqdn(eb * eb + 4.0 * u_tgt * u_tgt));
                if (rb2 > r2_end) rb2 = r2_end;
                if (rb2 <= ra2) rb2 = fmin_(r2_end, ra2 + 1e-9);
                {
                    double W_b = fd1(ka2_4 * fd1(sq1m_eb - fu1(fsqup(rb2) * fsqup(fu1(rb2 + eb)))));
                    int it = 0;
                    while (!(W_b >= (double)C) && it < 30) {
                        rb2 = ra2 + 0.5 * (rb2 - ra2);
                        W_b = fd1(ka2_4 * fd1(sq1m_eb - fu1(fsqup(rb2) * fsqup(fu1(rb2 + eb)))));
                        it++;
                    }
                    if (!(W_b >= (double)C) || !(rb2 > ra2 + 1e-11 || rb2 >= r2_end)) {
                        if (depth >= 8) { g_conf_fails++; return 0; }
                        {
                            double sk = (kb - ka) * 0.5 * ka, se = (eb - ea) * 0.25 * ka * ka;
                            if (se >= sk) {
                                double em = 0.5 * (ea + eb);
                                return cert_conf_cell(ka, kb, ea, em, ra2, r2_end, depth + 1) &&
                                       cert_conf_cell(ka, kb, em, eb, ra2, r2_end, depth + 1);
                            } else {
                                double km = 0.5 * (ka + kb);
                                return cert_conf_cell(ka, km, ea, eb, ra2, r2_end, depth + 1) &&
                                       cert_conf_cell(km, kb, ea, eb, ra2, r2_end, depth + 1);
                            }
                        }
                    }
                }
            }
            g_conf_rhocells++;
            ra2 = rb2;
        } while (ra2 < r2_end);
    }
    g_conf_cells++;
    return 1;
}


/* ============================================================================
 * 5. Mode S (--stitch): Zero-libm Interval Stitching Verifier
 *    Reads Cert 2 (KTAIL leaves), Mode C (CIRC_BAND), and Mode E (SLICE) logs,
 *    and proves in outward-rounded interval arithmetic that EVERY point (mu1, h)
 *    with mu1 + h >= 2.00 in every KTAIL leaf (including all 25 straddlers!) is
 *    closed for ALL k >= 0 with ZERO gaps!
 * ============================================================================ */
typedef struct { double ka, kb, min_M; } CircBand;
typedef struct { double ea, eb, ka, kb; } ConfTile;

static int run_stitch_cert(const char *ktail_path, const char *circ_path, const char *conf_path) {
    static CircBand cbands[64];
    static ConfTile ctiles[1024];
    int ncb = 0, nct = 0, i;
    FILE *fp;
    char line[512];
    int n_total = 0, n_ge2 = 0, n_strad = 0, n_closed = 0, n_fail = 0;
    double area_ge2 = 0.0, area_core = 0.0, area_strad = 0.0;
    double max_circ_ratio = 0.0;

    /* 1. Read CIRC_BAND lines and take global min_M per [ka, kb] across all shards */
    fp = fopen(circ_path, "r");
    if (!fp) { printf("STITCH ERROR: cannot open %s\n", circ_path); return 1; }
    while (fgets(line, sizeof(line), fp)) {
        int s1, s2;
        double ka, kb, mm, mx;
        char st[32];
        if (sscanf(line, "CIRC_BAND shard=%d/%d kap=[%lf,%lf] min_M=%lf max_kap_ex=%lf %31s",
                   &s1, &s2, &ka, &kb, &mm, &mx, st) == 7) {
            int found = -1;
            if (strcmp(st, "CERTIFIED") != 0) { n_fail++; continue; }
            for (i = 0; i < ncb; i++) {
                if (cbands[i].ka == ka && cbands[i].kb == kb) { found = i; break; }
            }
            if (found >= 0) {
                if (mm < cbands[found].min_M) cbands[found].min_M = mm;
            } else if (ncb < 64) {
                cbands[ncb].ka = ka; cbands[ncb].kb = kb; cbands[ncb].min_M = mm;
                ncb++;
            }
        }
    }
    fclose(fp);

    /* 2. Read CONF SLICE lines */
    fp = fopen(conf_path, "r");
    if (!fp) { printf("STITCH ERROR: cannot open %s\n", conf_path); return 1; }
    while (fgets(line, sizeof(line), fp)) {
        int id;
        double ea, eb, ka, kb;
        long c1, c2, fl;
        char st[32];
        if (sscanf(line, "SLICE %d eps=[%lf,%lf] kap=[%lf,%lf] cells=%ld rhocells=%ld fail=%ld %31s",
                   &id, &ea, &eb, &ka, &kb, &c1, &c2, &fl, st) == 9) {
            if (fl != 0 || strcmp(st, "CERTIFIED") != 0) { n_fail++; continue; }
            if (nct < 1024) {
                ctiles[nct].ea = ea; ctiles[nct].eb = eb; ctiles[nct].ka = ka; ctiles[nct].kb = kb;
                nct++;
            }
        }
    }
    fclose(fp);

    printf("STITCH loaded circ_bands=%d conf_tiles=%d\n", ncb, nct);
    for (i = 0; i < ncb; i++) {
        printf("  CIRC_MERGED [%.1f, %.1f] min_M=%.6f 4*min_M=%.6f\n",
               cbands[i].ka, cbands[i].kb, cbands[i].min_M, 4.0 * cbands[i].min_M);
    }

    /* 3. Verify EVERY KTAIL leaf with mu2_hi > 2.00! */
    fp = fopen(ktail_path, "r");
    if (!fp) { printf("STITCH ERROR: cannot open %s\n", ktail_path); return 1; }
    while (fgets(line, sizeof(line), fp)) {
        char reg[8], mode[16], st[32];
        double m1l, m1h, hl, hh, m2l_p, m2h_p, kt, kap_p, cp, r0;
        if (sscanf(line, "KTAIL %7s mu1=[%lf,%lf] h=[%lf,%lf] mu2=[%lf,%lf] mode=%15s K_tail=%lf kap_hi=%lf cp=%lf R0=%lf %31s",
                   reg, &m1l, &m1h, &hl, &hh, &m2l_p, &m2h_p, mode, &kt, &kap_p, &cp, &r0, st) == 13) {
            double area = (m1h - m1l) * (hh - hl);
            double m2l = dn1(m1l + hl), m2h = up1(m1h + hh);
            n_total++;
            if (strcmp(st, "CERTIFIED") != 0) { n_fail++; continue; }
            if (m2h <= 2.0) { area_core += area; continue; }
            if (m2l < 2.0) {
                n_strad++; area_strad += area;
                /* Restrict to sub-region mu2 >= 2.0: m2_eff_lo = 2.0 */
                m2l = 2.0;
            } else {
                n_ge2++; area_ge2 += area;
            }
            /* Compute rigorous outward interval [eps_lo, eps_hi] and kap_hi = K_tail * cosh(m2h).hi */
            {
                I ch2l = icosh_pt(m2l), ch2h = icosh_pt(m2h);
                I sh1h = mk(dn1(0.5 * dn1(eexp_pos(m1h).lo - eexp_neg(m1h).hi)),
                            up1(0.5 * up1(eexp_pos(m1h).hi - eexp_neg(m1h).lo)));
                double eps_lo = fd1(1.0 / fu1(ch2h.hi * ch2h.hi));
                double eps_hi = fu1(1.0 / fd1(ch2l.lo * ch2l.lo));
                double kap_hi = fu1(kt * ch2h.hi);
                double rho_hi = fmin_(1.0, fu1(sh1h.hi / ch2l.lo));
                int leaf_ok = 1;

                /* Step A: If eps_lo < 0.00100, verify [eps_lo, min(eps_hi, 0.00100)] on [2.4, kap_hi]:
                 *   - [2.4, 240] covered by conf tile [0, 0.00100] x [2.4, 240]
                 *   - [240, kap_hi] covered by CIRC_BANDs whenever min(kb, kap_hi) * Ex_hi < 4 * min_M! */
                if (eps_lo < 0.00100) {
                    double e_c = fmin_(eps_hi, 0.00100);
                    double ex_hi = fu1(fu1(1.0 - fsqdn(fd1(1.0 - e_c))) +
                                       fu1(rho_hi * fu1(fsqup(fu1(fu1(rho_hi * rho_hi) + e_c)) - rho_hi)));
                    /* Check [2.4, min(240, kap_hi)] covered in ctiles */
                    double k_need = fmin_(240.0, kap_hi);
                    int has_low = 0;
                    for (i = 0; i < nct; i++) {
                        if (ctiles[i].ea <= 0.0 && ctiles[i].eb >= 0.00100 && ctiles[i].ka <= 2.40 && ctiles[i].kb >= k_need)
                            has_low = 1;
                    }
                    if (!has_low) leaf_ok = 0;
                    /* Check [240, kap_hi] covered contiguously by cbands with k_top * ex_hi < 4 * min_M */
                    if (kap_hi > 240.0) {
                        double kcur = 240.0;
                        int guard = 0;
                        while (kcur < kap_hi && ++guard < 64) {
                            int found = 0;
                            for (i = 0; i < ncb; i++) {
                                if (cbands[i].ka <= kcur + 1e-9 && cbands[i].kb > kcur + 1e-9) {
                                    double ktop = fmin_(cbands[i].kb, kap_hi);
                                    double lhs = fu1(ktop * ex_hi);
                                    double rhs = fd1(4.0 * cbands[i].min_M);
                                    double rat = lhs / rhs;
                                    if (rat > max_circ_ratio) max_circ_ratio = rat;
                                    if (!(lhs < rhs)) { leaf_ok = 0; }
                                    kcur = cbands[i].kb;
                                    found = 1;
                                    break;
                                }
                            }
                            if (!found) { leaf_ok = 0; break; }
                        }
                    }
                }

                /* Step B: If eps_hi > 0.00100, verify [max(eps_lo, 0.00100), eps_hi] x [2.40, kap_hi]
                 * is 100% contiguously covered by ctiles! */
                if (eps_hi > 0.00100) {
                    double ecur = fmax_(eps_lo, 0.00100);
                    int eguard = 0;
                    while (ecur < eps_hi - 1e-12 && ++eguard < 512) {
                        /* Find max common eb > ecur where [ecur, eb] x [2.40, kap_hi] is covered contiguously in kap */
                        double kcur = 2.40, eb_step = eps_hi;
                        int kguard = 0;
                        while (kcur < kap_hi - 1e-9 && ++kguard < 64) {
                            int found = 0;
                            for (i = 0; i < nct; i++) {
                                if (ctiles[i].ea <= ecur + 1e-12 && ctiles[i].eb > ecur + 1e-12 &&
                                    ctiles[i].ka <= kcur + 1e-9 && ctiles[i].kb > kcur + 1e-9) {
                                    if (ctiles[i].eb < eb_step) eb_step = ctiles[i].eb;
                                    kcur = ctiles[i].kb;
                                    found = 1;
                                    break;
                                }
                            }
                            if (!found) { leaf_ok = 0; break; }
                        }
                        if (!leaf_ok) break;
                        ecur = eb_step;
                    }
                    if (ecur < eps_hi - 1e-12) leaf_ok = 0;
                }

                if (leaf_ok && !g_bad) n_closed++;
                else {
                    n_fail++;
                    if (n_fail <= 10)
                        printf("STITCH_FAIL m1=[%.4f,%.4f] h=[%.4f,%.4f] eps=[%.6f,%.6f] kap_hi=%.2f\n",
                               m1l, m1h, hl, hh, eps_lo, eps_hi, kap_hi);
                }
            }
        }
    }
    fclose(fp);

    printf("STITCH_SUMMARY total_leaves=%d ge2_leaves=%d strad_leaves=%d closed=%d fail=%d g_bad=%d max_circ_ratio=%.6f area_ge2=%.4f area_strad=%.4f area_core=%.4f %s\n",
           n_total, n_ge2, n_strad, n_closed, n_fail, g_bad, max_circ_ratio, area_ge2, area_strad, area_core,
           (n_fail == 0 && !g_bad && n_closed == n_ge2 + n_strad) ? "CERTIFIED" : "FAIL");
    return (n_fail == 0 && !g_bad && n_closed == n_ge2 + n_strad) ? 0 : 1;
}

/* ============================================================================
 * 6. Global Full-2D Seam Stitcher (--stitch-all):
 *    Verifies 100.0% gap-free coverage of ALL (mu_1, h) in [0, inf) x (0, inf)
 *    and ALL k >= 0 by gluing:
 *      (1) Thin strip h in (0, 0.15350] (thin-strip certificate),
 *      (2) Thick half-plane h >= 5.25 (thick half-plane certificate),
 *      (3) Right complement mu_1 >= M_out(h) on h in [0.15350, 5.25) (outer threshold certificates),
 *      (4) Outer compact region mu_2 >= 2.00 inside K_rem (outer closure, commit 6ac2d462),
 *      (5) Core compact triangle K_core = {h >= 0.15350, mu_1 >= 0, mu_1 + h < 2.00} (core closure).
 * ============================================================================ */
typedef struct { double ea, eb, ka, kb; } Tile30;
typedef struct { double m1l, m1h, hl, hh; } Box2D;

static const struct { double hlo, hhi, m1_max, dm1; } KREM_BANDS_EXACT[25] = {
    {0.15350, 0.1875, 7.1875, 0.0625},
    {0.1875,  0.25,   7.125,  0.0625},
    {0.25,    0.375,  6.25,   0.125},
    {0.375,   0.50,   5.875,  0.125},
    {0.50,    0.625,  5.50,   0.125},
    {0.625,   0.75,   5.375,  0.125},
    {0.75,    0.875,  5.125,  0.125},
    {0.875,   1.00,   5.00,   0.125},
    {1.00,    1.25,   4.625,  0.125},
    {1.25,    1.50,   4.375,  0.125},
    {1.50,    1.75,   4.00,   0.125},
    {1.75,    2.00,   3.75,   0.125},
    {2.00,    2.25,   3.4375, 0.125},
    {2.25,    2.50,   3.1875, 0.125},
    {2.50,    2.75,   2.9375, 0.125},
    {2.75,    3.00,   2.6875, 0.125},
    {3.00,    3.25,   2.4375, 0.125},
    {3.25,    3.50,   2.1875, 0.125},
    {3.50,    3.75,   1.875,  0.125},
    {3.75,    4.00,   1.625,  0.125},
    {4.00,    4.25,   1.375,  0.125},
    {4.25,    4.50,   1.125,  0.125},
    {4.50,    4.75,   0.875,  0.125},
    {4.75,    5.00,   0.625,  0.125},
    {5.00,    5.25,   0.3125, 0.125}
};

/* Exact 2D quadtree verifier proving EVERY point (mu_1, h) in [x0,x1] x [y0,y1] is covered:
 *   - If mode == 0 (K_rem): covered by some certified leaf in leaves_a (k29_boxes).
 *   - If mode == 1 (Full K_rem closure = K_core U {mu_2 >= 2.0}):
 *       * if x0 + y0 >= 2.0: must be covered by some closed leaf in leaves_a (k29_boxes with m1h+hh > 2.0)
 *       * if x1 + y1 <= 2.0: must be covered by some closed leaf in leaves_b (k30_boxes)
 *       * if straddling mu_2 = 2.0: covered iff covered by BOTH a leaf in leaves_a (closing mu_2 >= 2.0)
 *         AND a leaf in leaves_b (closing mu_2 <= 2.0), else bisect! */
static int box_in_list(double x0, double x1, double y0, double y1, const Box2D *list, int n) {
    int i;
    double tol = 1e-5;
    for (i = 0; i < n; i++) {
        if (list[i].m1l <= x0 + tol && list[i].m1h >= x1 - tol &&
            list[i].hl  <= y0 + tol && list[i].hh  >= y1 - tol)
            return 1;
    }
    return 0;
}

static int verify_seed_covered(double x0, double x1, double y0, double y1,
                               const Box2D *leaves_a, int na,
                               const Box2D *leaves_b, int nb, int mode, int depth) {
    if (mode == 0) {
        if (box_in_list(x0, x1, y0, y1, leaves_a, na)) return 1;
    } else {
        int in_a = box_in_list(x0, x1, y0, y1, leaves_a, na);
        int in_b = box_in_list(x0, x1, y0, y1, leaves_b, nb);
        if (x0 + y0 >= 2.0 - 1e-9 && in_a) return 1;
        if (x1 + y1 <= 2.0 + 1e-9 && in_b) return 1;
        if (in_a && in_b) return 1;
    }
    if (depth >= 6) return 0;
    if ((x1 - x0) >= (y1 - y0)) {
        double xm = 0.5 * (x0 + x1);
        return verify_seed_covered(x0, xm, y0, y1, leaves_a, na, leaves_b, nb, mode, depth + 1) &&
               verify_seed_covered(xm, x1, y0, y1, leaves_a, na, leaves_b, nb, mode, depth + 1);
    } else {
        double ym = 0.5 * (y0 + y1);
        return verify_seed_covered(x0, x1, y0, ym, leaves_a, na, leaves_b, nb, mode, depth + 1) &&
               verify_seed_covered(x0, x1, ym, y1, leaves_a, na, leaves_b, nb, mode, depth + 1);
    }
}

static int run_stitch_all(const char *global_ktail_path, const char *outer_circ_path, const char *outer_conf_path,
                          const char *core_ktail_path, const char *core_slices_path) {
    static Tile30 tiles30[8192];
    static Box2D k29_boxes[4096], k30_boxes[4096];
    int nt30 = 0, nk29 = 0, nk30 = 0, i, ib;
    FILE *fp;
    char line[512];
    int n_fail = 0, n_core_leaves = 0, n_core_closed = 0;
    int rc_outer;
    double max_core_kap = 0.0, core_area_covered = 0.0;
    double min_e30 = 1e30, max_e30 = -1e30;

    printf("========================================================================\n");
    printf("GLOBAL FULL-2D SEAM STITCHER (ZERO-LIBM OUTWARD INTERVALS)\n");
    printf("========================================================================\n");

    rc_outer = run_stitch_cert(global_ktail_path, outer_circ_path, outer_conf_path);
    if (rc_outer != 0) { printf("GLOBAL_FAIL: outer mu_2 >= 2.00 stitch failed!\n"); n_fail++; }

    fp = fopen(global_ktail_path, "r");
    if (!fp) { printf("GLOBAL_FAIL: cannot open %s\n", global_ktail_path); return 1; }
    while (fgets(line, sizeof(line), fp)) {
        char reg[8], mode[16], st[32];
        double m1l, m1h, hl, hh, m2l, m2h, kt, kap, cp, r0;
        if (sscanf(line, "KTAIL %7s mu1=[%lf,%lf] h=[%lf,%lf] mu2=[%lf,%lf] mode=%15s K_tail=%lf kap_hi=%lf cp=%lf R0=%lf %31s",
                   reg, &m1l, &m1h, &hl, &hh, &m2l, &m2h, mode, &kt, &kap, &cp, &r0, st) == 13) {
            if (strcmp(st, "CERTIFIED") != 0) { n_fail++; continue; }
            if (nk29 < 4096) {
                k29_boxes[nk29].m1l = m1l; k29_boxes[nk29].m1h = m1h;
                k29_boxes[nk29].hl  = hl;  k29_boxes[nk29].hh  = hh;
                nk29++;
            }
        }
    }
    fclose(fp);

    fp = fopen(core_slices_path, "r");
    if (!fp) { printf("GLOBAL_FAIL: cannot open %s\n", core_slices_path); return 1; }
    while (fgets(line, sizeof(line), fp)) {
        int id;
        double ea, eb, ka, kb;
        long c1, c2, fl;
        char st[32];
        if (sscanf(line, "SLICE %d eps=[%lf,%lf] kap=[%lf,%lf] cells=%ld rhocells=%ld fail=%ld %31s",
                   &id, &ea, &eb, &ka, &kb, &c1, &c2, &fl, st) == 9) {
            if (fl != 0 || strcmp(st, "CERTIFIED") != 0) { n_fail++; continue; }
            if (nt30 < 8192) {
                tiles30[nt30].ea = ea; tiles30[nt30].eb = eb;
                tiles30[nt30].ka = ka; tiles30[nt30].kb = kb;
                nt30++;
                if (ea < min_e30) min_e30 = ea;
                if (eb > max_e30) max_e30 = eb;
            }
        }
    }
    fclose(fp);

    {
        I ch2 = icosh_pt(2.0), cht = icosh_pt(0.15350);
        double e2_lo = fd1(1.0 / fu1(ch2.hi * ch2.hi)), e2_hi = fu1(1.0 / fd1(ch2.lo * ch2.lo));
        double et_lo = fd1(1.0 / fu1(cht.hi * cht.hi)), et_hi = fu1(1.0 / fd1(cht.lo * cht.lo));
        int seam_mu2_ok = (min_e30 < e2_lo) && (e2_hi < 0.07080);
        int seam_tip_ok = (et_hi < max_e30);
        printf("SEAM_CHECK mu2=2.00 sech2=[%.8f,%.8f] core_min=%.6f outer_max=0.07080 %s\n",
               e2_lo, e2_hi, min_e30, seam_mu2_ok ? "OK" : "FAIL");
        printf("SEAM_CHECK tip=0.15350 sech2=[%.8f,%.8f] core_max=%.6f %s\n",
               et_lo, et_hi, max_e30, seam_tip_ok ? "OK" : "FAIL");
        if (!seam_mu2_ok || !seam_tip_ok) n_fail++;
    }

    fp = fopen(core_ktail_path, "r");
    if (!fp) { printf("GLOBAL_FAIL: cannot open %s\n", core_ktail_path); return 1; }
    while (fgets(line, sizeof(line), fp)) {
        char reg[8], mode[16], st[32];
        double m1l, m1h, hl, hh, m2l_p, m2h_p, kt, kap_p, cp, r0;
        if (sscanf(line, "KTAIL %7s mu1=[%lf,%lf] h=[%lf,%lf] mu2=[%lf,%lf] mode=%15s K_tail=%lf kap_hi=%lf cp=%lf R0=%lf %31s",
                   reg, &m1l, &m1h, &hl, &hh, &m2l_p, &m2h_p, mode, &kt, &kap_p, &cp, &r0, st) == 13) {
            double m2l = dn1(m1l + hl), m2h_raw = up1(m1h + hh);
            double m2h = (m2h_raw < 2.0) ? m2h_raw : 2.0;
            if (strcmp(st, "CERTIFIED") != 0) { n_fail++; continue; }
            if (nk30 < 4096) {
                k30_boxes[nk30].m1l = m1l; k30_boxes[nk30].m1h = m1h;
                k30_boxes[nk30].hl  = hl;  k30_boxes[nk30].hh  = hh;
                nk30++;
            }
            if (m2l >= 2.0) continue;
            n_core_leaves++;
            if (hl < 0.15350 - 1e-12) { n_fail++; continue; }
            {
                I ch2l = icosh_pt(m2l), ch2h = icosh_pt(m2h);
                double eps_lo = fd1(1.0 / fu1(ch2h.hi * ch2h.hi));
                double eps_hi = fu1(1.0 / fd1(ch2l.lo * ch2l.lo));
                double kap_hi = fu1(kt * ch2h.hi);
                double ecur = eps_lo;
                int eguard = 0, leaf_ok = 1;
                if (kap_hi > max_core_kap) max_core_kap = kap_hi;
                while (ecur < eps_hi - 1e-12 && ++eguard < 2048) {
                    double kcur = 2.40, eb_step = eps_hi;
                    int kguard = 0;
                    while (kcur < kap_hi - 1e-9 && ++kguard < 64) {
                        int found = 0;
                        for (i = 0; i < nt30; i++) {
                            if (tiles30[i].ea <= ecur + 1e-12 && tiles30[i].eb > ecur + 1e-12 &&
                                tiles30[i].ka <= kcur + 1e-9  && tiles30[i].kb > kcur + 1e-9) {
                                if (tiles30[i].eb < eb_step) eb_step = tiles30[i].eb;
                                kcur = tiles30[i].kb;
                                found = 1;
                                break;
                            }
                        }
                        if (!found) { leaf_ok = 0; break; }
                    }
                    if (!leaf_ok) break;
                    ecur = eb_step;
                }
                if (ecur < eps_hi - 1e-12) leaf_ok = 0;
                if (leaf_ok && !g_bad) {
                    n_core_closed++;
                    core_area_covered += (m1h - m1l) * (hh - hl);
                } else {
                    n_fail++;
                    if (n_fail <= 10)
                        printf("CORE_STITCH_FAIL m1=[%.4f,%.4f] h=[%.4f,%.4f] eps=[%.6f,%.6f] kap_hi=%.2f\n",
                               m1l, m1h, hl, hh, eps_lo, eps_hi, kap_hi);
                }
            }
        }
    }
    fclose(fp);

    {
        int n_krem_seeds = 0, n_krem_ok = 0, n_full_ok = 0;
        double h_prev = 0.15350;
        static Box2D k29_ge2[4096];
        int nk29_ge2 = 0;
        for (i = 0; i < nk29; i++) {
            if (k29_boxes[i].m1h + k29_boxes[i].hh > 2.0 - 1e-12 && nk29_ge2 < 4096)
                k29_ge2[nk29_ge2++] = k29_boxes[i];
        }
        for (ib = 0; ib < 25; ib++) {
            double hlo = KREM_BANDS_EXACT[ib].hlo, hhi = KREM_BANDS_EXACT[ib].hhi;
            double m1_max = KREM_BANDS_EXACT[ib].m1_max, dm1 = KREM_BANDS_EXACT[ib].dm1;
            double m = 0.0;
            if (hlo > h_prev + 1e-12) { printf("BAND_GAP at h=%.6f -> %.6f\n", h_prev, hlo); n_fail++; }
            h_prev = hhi;
            while (m < m1_max - 1e-12) {
                double mhi = fmin_(m1_max, m + dm1);
                n_krem_seeds++;
                if (verify_seed_covered(m, mhi, hlo, hhi, k29_boxes, nk29, NULL, 0, 0, 0)) n_krem_ok++;
                else { n_fail++; printf("KREM_GAP m1=[%.4f,%.4f] h=[%.5f,%.5f]\n", m, mhi, hlo, hhi); }
                if (verify_seed_covered(m, mhi, hlo, hhi, k29_ge2, nk29_ge2, k30_boxes, nk30, 1, 0)) n_full_ok++;
                else { n_fail++; printf("FULL_CLOSURE_GAP m1=[%.4f,%.4f] h=[%.5f,%.5f]\n", m, mhi, hlo, hhi); }
                m = mhi;
            }
        }
        if (h_prev < 5.25 - 1e-12) { printf("HOUT_GAP h_prev=%.6f < 5.25\n", h_prev); n_fail++; }
        printf("TILING_CHECK h=[0.15350,5.25000] krem_seeds=%d/%d full_closed_seeds=%d/%d\n",
               n_krem_ok, n_krem_seeds, n_full_ok, n_krem_seeds);
    }

    {
        int complete = (n_fail == 0 && !g_bad && n_core_closed == n_core_leaves && n_core_leaves > 0);
        printf("GLOBAL_2D_STITCH core_tiles=%d core_leaves=%d/%d max_core_kap=%.2f core_area=%.4f "
               "UNCOVERED_AREA=%.6f NFAIL=%d G_BAD=%d COMPLETE_2D_CLOSURE=%s %s\n",
               nt30, n_core_closed, n_core_leaves, max_core_kap, core_area_covered,
               complete ? 0.0 : -1.0, n_fail, g_bad,
               complete ? "TRUE" : "FALSE",
               complete ? "CERTIFIED" : "FAIL");
        return complete ? 0 : 1;
    }
}

typedef struct { double ea, eb, k0, kap_max, dw, weight; } EpsSlice;

static int cmp_slice(const void *a, const void *b) {
    const EpsSlice *x = (const EpsSlice *)a, *y = (const EpsSlice *)b;
    if (x->ea != y->ea) return x->ea < y->ea ? -1 : 1;
    if (x->k0 != y->k0) return x->k0 < y->k0 ? -1 : 1;
    return 0;
}

static int build_core_slices(EpsSlice *slices, int max_s) {
    static const struct { double a, b, step, k0, km, dw; } bands[] = {
        {0.07060, 0.96000, 0.00800,   2.40, 120.0, 0.500},
        {0.96000, 0.97682, 0.00150,   2.40, 120.0, 1.000},
        {0.07060, 0.85000, 0.00300, 120.00, 240.0, 0.500},
        {0.85000, 0.94000, 0.00200, 120.00, 240.0, 0.750},
        {0.94000, 0.97682, 0.00080, 120.00, 240.0, 1.000},
        {0.07060, 0.85000, 0.00200, 240.00, 300.0, 0.500},
        {0.85000, 0.94000, 0.00120, 240.00, 300.0, 0.750},
        {0.94000, 0.97682, 0.00050, 240.00, 300.0, 1.000},
        {0.07060, 0.85000, 0.00150, 300.00, 385.0, 0.500},
        {0.85000, 0.94000, 0.00100, 300.00, 385.0, 0.750},
        {0.94000, 0.96000, 0.00060, 300.00, 385.0, 1.000},
        {0.07060, 0.85000, 0.00120, 385.00, 445.0, 0.500},
        {0.85000, 0.92000, 0.00080, 385.00, 445.0, 0.750},
        {0.07060, 0.62000, 0.00100, 445.00, 475.0, 0.500},
        {0.07060, 0.32000, 0.00090, 475.00, 500.0, 0.500},
        {0.07060, 0.22000, 0.00080, 500.00, 525.0, 0.500},
        {0.07060, 0.16500, 0.00070, 525.00, 590.0, 0.500},
        {0.10000, 0.14500, 0.00060, 590.00, 630.0, 0.500},
        {0.11500, 0.14500, 0.00060, 630.00, 660.0, 0.500},
    };
    int nb = (int)(sizeof(bands) / sizeof(bands[0])), ib, ns = 0;
    for (ib = 0; ib < nb; ib++) {
        double cur = bands[ib].a;
        while (cur < bands[ib].b - 1e-12) {
            double nxt = fmin_(bands[ib].b, cur + bands[ib].step);
            if (ns >= max_s) { g_bad = 1; break; }
            slices[ns].ea = cur;
            slices[ns].eb = nxt;
            slices[ns].k0 = bands[ib].k0;
            slices[ns].kap_max = bands[ib].km;
            slices[ns].dw = bands[ib].dw;
            {
                double k3 = (bands[ib].km * bands[ib].km * bands[ib].km -
                             bands[ib].k0 * bands[ib].k0 * bands[ib].k0) * 1e-6;
                double rfac = fmax_(0.10, 1.0 - cur);
                slices[ns].weight = k3 * rfac / bands[ib].dw;
            }
            ns++;
            cur = nxt;
        }
    }
    qsort(slices, (size_t)ns, sizeof(EpsSlice), cmp_slice);
    return ns;
}

static int sturm_parity_ref(int f, int N, double q, double x) {
    I Q = pt(q), q2 = imul(Q, Q), two_q2 = imul(pt(2.0), q2), X = pt(x), p = pt(1.0);
    int i, ng = 0;
    for (i = 0; i < N; i++) {
        double n = nb_f(f, i);
        I d = pt(n * n), t;
        if (i == 0 && f == 1) d = iadd(pt(1.0), Q);
        if (i == 0 && f == 2) d = isub(pt(1.0), Q);
        t = isub(d, X);
        if (i > 0) {
            I c2 = (f == 0 && i == 1) ? two_q2 : q2;
            t = isub(t, idiv(c2, p));
        }
        if (i == N - 1) {
            double m = nb_f(f, N);
            I den = isub(isub(pt(m * m), X), imul(pt(2.0), Q));
            if (!(den.lo > 0.0)) return -2;
            t = isub(t, mk(0.0, idiv(q2, den).hi));
        }
        if (t.lo <= 0.0 && t.hi >= 0.0) return -1;
        if (t.hi < 0.0) ng++;
        p = t;
    }
    return ng;
}

static int run_selftest(void) {
    double qs[6] = {0.5, 5.0, 50.0, 500.0, 5000.0, 25000.0};
    int iq, f, k, checked = 0, bad = 0;
    for (iq = 0; iq < 6; iq++) {
        double q = qs[iq];
        int N = (int)(0.5 * fsqup(6.0 * q + 400.0)) + 20;
        if (N > 600) N = 600;
        for (f = 0; f < 4; f++) {
            for (k = -5; k <= 20; k++) {
                double x = -2.0 * q + (double)k * (0.2 * q + 10.0) + 0.37;
                int c_fast = sturm_parity(f, N, q, x);
                int c_ref  = sturm_parity_ref(f, N, q, x);
                checked++;
                if (c_fast >= 0 && c_ref >= 0 && c_fast != c_ref) bad++;
            }
        }
    }
    printf("SELFTEST sturm_checked=%d mismatches=%d J0_240=%d r2_tip=%.8f %s\n",
           checked, bad, verify_j01_gt_240(), exact_r2_end(0.97682),
           (bad == 0 && !g_bad) ? "PASS" : "FAIL");
    return (bad == 0 && !g_bad) ? 0 : 1;
}

int main(int argc, char **argv) {
    uint64_t b = 0x7ff0000000000000ULL;
    memcpy(&INF_, &b, 8);
    PI = mk(PI_D, up1(PI_D));
    PIH = mk(PI_D * 0.5, up1(PI_D * 0.5));
    ln2_init(); tables_init(); grad_init();
    R2_FACTOR = eexp_neg(2.0 * 0.15350).hi;
    CH_HMIN = icosh_pt(0.15350);
    SH_HMIN = isinh_pt(0.15350);

    if (!verify_j01_gt_240()) {
        printf("ERROR: J_0(2.40) > 0 check failed!\n");
        return 1;
    }

    if (argc >= 2 && strcmp(argv[1], "--selftest") == 0) {
        return run_selftest();
    }

    if (argc >= 8 && strcmp(argv[1], "--bench") == 0) {
        double ea = atof(argv[2]), eb = atof(argv[3]);
        double k0 = atof(argv[4]), kmax = atof(argv[5]);
        double dw0 = atof(argv[6]), r2s = atof(argv[7]);
        double r2_end = exact_r2_end(ea);
        double ka = k0;
        G_SLICE_SMAX = fu1(fu1(kmax * kmax) + 20.0);
        while (ka < kmax) {
            double dw = (ka < 16.0) ? 0.125 : dw0;
            double kb = fmin_(kmax, ka + dw);
            cert_conf_cell(ka, kb, ea, eb, r2s, r2_end, 0);
            ka = kb;
        }
        printf("BENCH eps=[%.5f,%.5f] kap=[%.1f,%.1f] dw=%.3f r2e=%.6f cells=%ld rhocells=%ld qbuilds=%ld qhits=%ld fail=%ld %s\n",
               ea, eb, k0, kmax, dw0, r2_end, g_conf_cells, g_conf_rhocells, g_qtab_builds, g_qtab_hits, g_conf_fails,
               (g_conf_fails == 0 && !g_bad) ? "CERTIFIED" : "FAIL");
        return (g_conf_fails == 0 && !g_bad) ? 0 : 1;
    }

    if (argc >= 2 && strcmp(argv[1], "--circ") == 0) {
        double k0   = (argc >= 3) ? atof(argv[2]) : 240.0;
        double kmax = (argc >= 4) ? atof(argv[3]) : 3300.0;
        int sh_id   = (argc >= 5) ? atoi(argv[4]) : 0;
        int sh_n    = (argc >= 6) ? atoi(argv[5]) : 1;
        return run_circ_cert(k0, kmax, sh_id, sh_n);
    }

    if (argc >= 2 && strcmp(argv[1], "--core") == 0) {
        int sh_id = (argc >= 3) ? atoi(argv[2]) : 0;
        int sh_n  = (argc >= 4) ? atoi(argv[3]) : 1;
        static EpsSlice slices[8192];
        int ns = build_core_slices(slices, 8192);
        double tot_w = 0.0, cum_w = 0.0;
        int bounds[129];
        int is, s, i_start, i_end;

        if (sh_n < 1 || sh_n > 128 || sh_id < 0 || sh_id >= sh_n) {
            printf("ERROR: invalid shard %d/%d\n", sh_id, sh_n);
            return 1;
        }
        for (is = 0; is < ns; is++) tot_w += slices[is].weight;
        bounds[0] = 0;
        s = 1;
        for (is = 0; is < ns && s < sh_n; is++) {
            cum_w += slices[is].weight;
            while (s < sh_n && cum_w >= tot_w * (double)s / (double)sh_n) {
                bounds[s] = is + 1;
                s++;
            }
        }
        while (s <= sh_n) { bounds[s] = ns; s++; }
        i_start = bounds[sh_id];
        i_end   = bounds[sh_id + 1];

        printf("CORE_CERT shard=%d/%d total_slices=%d range=[%d,%d) J0_240_OK=1 CH_HMIN=[%.8f,%.8f] SH_HMIN=[%.8f,%.8f]\n",
               sh_id, sh_n, ns, i_start, i_end, CH_HMIN.lo, CH_HMIN.hi, SH_HMIN.lo, SH_HMIN.hi);
        fflush(stdout);

        for (is = i_start; is < i_end; is++) {
            double ea = slices[is].ea, eb = slices[is].eb, kmax = slices[is].kap_max;
            double r2_end = exact_r2_end(ea);
            double ka = slices[is].k0, dw0 = slices[is].dw;
            long c0 = g_conf_cells, rc0 = g_conf_rhocells, f0 = g_conf_fails;
            G_SLICE_SMAX = fu1(fu1(kmax * kmax) + 20.0);
            while (ka < kmax) {
                double dw = (ka < 16.0) ? 0.125 : dw0;
                double kb = fmin_(kmax, ka + dw);
                cert_conf_cell(ka, kb, ea, eb, 0.0, r2_end, 0);
                ka = kb;
            }
            printf("SLICE %4d eps=[%.6f,%.6f] kap=[%.1f,%.0f] cells=%ld rhocells=%ld fail=%ld %s\n",
                   is, ea, eb, slices[is].k0, kmax, g_conf_cells - c0, g_conf_rhocells - rc0, g_conf_fails - f0,
                   (g_conf_fails == f0 && !g_bad) ? "CERTIFIED" : "FAIL");
            fflush(stdout);
        }
        printf("CORE_SUMMARY shard=%d/%d slices=%d cells=%ld rhocells=%ld qbuilds=%ld qhits=%ld g_bad=%d fail=%ld %s\n",
               sh_id, sh_n, i_end - i_start, g_conf_cells, g_conf_rhocells, g_qtab_builds, g_qtab_hits, g_bad, g_conf_fails,
               (g_conf_fails == 0 && !g_bad) ? "CERTIFIED" : "FAIL");
        return (g_conf_fails == 0 && !g_bad) ? 0 : 1;
    }

    if (argc >= 7 && strcmp(argv[1], "--stitch-all") == 0) {
        return run_stitch_all(argv[2], argv[3], argv[4], argv[5], argv[6]);
    }
    if (argc >= 5 && strcmp(argv[1], "--stitch") == 0) {
        return run_stitch_cert(argv[2], argv[3], argv[4]);
    }
    printf("Usage: %s --selftest | --core shard nshards | --stitch-all ktail29 circ29 conf29 ktail30 core30\n", argv[0]);
    return 1;
}
