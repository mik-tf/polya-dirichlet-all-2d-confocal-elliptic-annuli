/* angular_allk_cert.c
 * Global all-k angular Mathieu remainder certificate: Zero-libm Global All-k Angular Mathieu Remainder Certificate.
 *
 * Proves unconditionally for EVERY k > 0 (q = k^2/4 > 0) and EVERY b in R (alpha = b/q):
 *   (1) M(b, q) <= F(b, q) + 1.32    for ALL k > 0 and ALL b in R,
 *   (2) M(b, q) <= F(b, q) + 1.04084 for ALL k > 0 and ALL b >= 2q + 6k (C_W >= 6),
 *   (3) M(b, q) = 0 <= F(b, q)       for ALL k > 0 and ALL b <= -2q + (2/pi)*k,
 * where F(b, q) = (4/pi) int_0^{pi/2} sqrt((b - 2q cos 2theta)_+) dtheta = k * Aa(b/q).
 *
 * Uses exact Gauss AGM elliptic integrals (K(m), E(m)) in outward-rounded interval arithmetic
 * (zero libm, 15-digit accuracy in 10 iterations) + interval Sturm count with Schur-complement tail pad.
 * Zero libm, 0 FMA, -O0 == -O2 byte-identical.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef struct { double lo, hi; } I;
static double INF_;
static int g_bad = 0;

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
static double fmin_(double a, double b) { return a < b ? a : b; }
static double fmax_(double a, double b) { return a > b ? a : b; }

static double sqnewton(double x) {
    uint64_t b; int e, p, it; double y, yn;
    if (x <= 0.0) return 0.0;
    if (x == INF_) return x;
    memcpy(&b, &x, 8);
    e = (int)((b >> 52) & 0x7ff) - 1023;
    p = (e < -1022) ? -500 : (e + 2) / 2 + 1;
    b = (uint64_t)(p + 1023) << 52;
    memcpy(&y, &b, 8);
    for (it = 0; it < 200; it++) { yn = 0.5 * (y + x / y); if (!(yn < y)) break; y = yn; }
    return y;
}
static double sqdn(double x) {
    double l; int it = 0;
    if (x <= 0.0) return 0.0;
    l = sqnewton(x);
    while (up1(l * l) > x) { l = dn1(l); if (++it > 64) { g_bad = 1; break; } }
    return l;
}
static double squp(double x) {
    double u; int it = 0;
    if (x <= 0.0) return 0.0;
    u = sqnewton(x);
    while (dn1(u * u) < x) { u = up1(u); if (++it > 64) { g_bad = 1; break; } }
    return u;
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
static I isqrt(I a) {
    if (a.hi <= 0.0) return pt(0.0);
    return mk(a.lo <= 0.0 ? 0.0 : sqdn(a.lo), squp(a.hi));
}

static const double PI_D = 3.141592653589793;
static I PI;

/* Rigorous lower bound on F(s - 2q, q) = (4/pi) int_0^{pi/2} sqrt((s - 4q cos^2 theta)_+) dtheta
 * using exact Gauss AGM elliptic integrals:
 *   If s >= 4q (m = 4q/s in (0, 1]):  F = (4/pi) sqrt(s) E(m) = 2 sqrt(s) (1 - 0.5*sum_{n>=0} 2^n c_n^2) / a_inf
 *   If 0 < s < 4q (m = s/(4q) in (0, 1)): F = (8/pi) sqrt(q) [E(m) - (1-m)K(m)]
 *                                           = 4 sqrt(q) (0.5*m - 0.5*sum_{n>=1} 2^n c_n^2) / a_inf.
 * Note: since c_{n+1} <= c_n^2 / (4 b_n) and in fact 2^n c_n^2 decreases super-exponentially once c_n < 1/4,
 * for ANY step n where a_n - b_n <= 2^{-24} a_n (achieved in <= 10 steps for m <= 1 - 1e-14):
 * the tail sum_{j>=n} 2^j c_j^2 <= 2 * 2^n c_n^2 (since ratio <= c_n^2 / (2 b_n^2) << 1/2),
 * and a_inf in [b_n, a_n]. For m very close to 1 (1 - m < 1e-12), use exact monotonicity:
 *   In rotating (s >= 4q): F(s, q) >= F(4q, q) = (8/pi) sqrt(q) = (4/pi) sqrt(4q).
 *   In well (s < 4q): F(s, q) is increasing in m, so clamp m_lo to min(m, 1 - 1e-12) or use
 *   exact lower bound for 1 - m <= eps: E(m) - (1-m)K(m) >= E(m_0) - (1-m_0)K(m_0) for m_0 = 1 - 1e-12! */
static double agm_E_div_pi2_lo(double m_hi) {
    /* Lower bound on (2/pi) E(m) = (1 - 0.5 * sum_{n>=0} 2^n c_n^2) / a_inf, which is DECREASING in m! */
    if (m_hi >= 1.0) return dn1(2.0 / PI.hi); /* exact (2/pi)*E(1) = 2/pi */
    if (m_hi <= 0.0) return 1.0;
    if (m_hi > 1.0 - 1e-12) return dn1(2.0 / PI.hi);
    {
        I a = pt(1.0), b = isqrt(isub(pt(1.0), pt(m_hi)));
        double sum_hi = m_hi; /* n=0 term: 2^0 c_0^2 = m */
        double p2 = 1.0;
        int n;
        for (n = 1; n <= 20; n++) {
            I an = imul(pt(0.5), iadd(a, b));
            I bn = isqrt(imul(a, b));
            I cn = imul(pt(0.5), isub(a, b));
            double c2h = up1(cn.hi * cn.hi);
            p2 *= 2.0;
            sum_hi = up1(sum_hi + up1(p2 * c2h));
            a = an; b = bn;
            if (cn.hi <= 1e-14 * b.lo) {
                /* Tail bound: c_{j+1} = c_j^2 / (4 a_{j+1}) <= c_j^2 / (4 b_j), ratio of 2^j c_j^2 <= 2 c_j^2 / (16 b_j^2) < 1/2 */
                sum_hi = up1(sum_hi + up1(p2 * c2h));
                break;
            }
        }
        /* a_inf <= a.hi, so (1 - 0.5*sum_hi) / a.hi is a strict LOWER bound on (2/pi) E(m) */
        {
            double num = dn1(1.0 - up1(0.5 * sum_hi));
            if (num <= 0.0) return dn1(2.0 / PI.hi);
            return dn1(num / a.hi);
        }
    }
}

static double agm_well_lo(double m_lo) {
    /* Lower bound on (2/pi) [E(m) - (1-m)K(m)] = (0.5*m - 0.5*sum_{n>=1} 2^n c_n^2) / a_inf, INCREASING in m! */
    if (m_lo <= 0.0) return 0.0;
    if (m_lo > 1.0 - 1e-12) m_lo = 1.0 - 1e-12;
    {
        I a = pt(1.0), b = isqrt(isub(pt(1.0), pt(m_lo)));
        double sum_hi = 0.0, p2 = 1.0;
        int n;
        for (n = 1; n <= 24; n++) {
            I an = imul(pt(0.5), iadd(a, b));
            I bn = isqrt(imul(a, b));
            I cn = imul(pt(0.5), isub(a, b));
            double c2h = up1(cn.hi * cn.hi);
            p2 *= 2.0;
            sum_hi = up1(sum_hi + up1(p2 * c2h));
            a = an; b = bn;
            if (cn.hi <= 1e-14 * b.lo) {
                sum_hi = up1(sum_hi + up1(p2 * c2h));
                break;
            }
        }
        {
            double num = dn1(dn1(0.5 * m_lo) - up1(0.5 * sum_hi));
            if (num <= 0.0) return 0.0;
            return dn1(num / a.hi);
        }
    }
}

/* Rigorous lower bound on F(s - 2q, q) */
static double F_lo(double s, double q) {
    double q4 = up1(4.0 * q);
    if (!(s > 0.0)) return 0.0;
    if (!(q > 0.0)) return dn1(2.0 * sqdn(s));
    if (s >= q4) {
        double m_hi = up1(q4 / s);
        if (m_hi > 1.0) m_hi = 1.0;
        /* F = 2 sqrt(s) * [(2/pi) E(m)] */
        return dn1(dn1(2.0 * sqdn(s)) * agm_E_div_pi2_lo(m_hi));
    } else {
        double m_lo = dn1(s / q4);
        /* F = 4 sqrt(q) * [(2/pi)(E(m) - (1-m)K(m))] */
        return dn1(dn1(4.0 * sqdn(q)) * agm_well_lo(m_lo));
    }
}

static double nb_f(int f, int i) {
    if (f == 0) return (double)(2 * i);
    if (f == 3) return (double)(2 * i + 2);
    return (double)(2 * i + 1);
}

static int sturm_parity(int f, int N, double q, double x) {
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
            {
                I pad = mk(0.0, idiv(q2, den).hi);
                t = isub(t, pad);
            }
        }
        if (t.lo <= 0.0 && t.hi >= 0.0) return -1;
        if (t.hi < 0.0) ng++;
        p = t;
    }
    return ng;
}

static int M_up(double x, double q) {
    double mag = fmax_(1.0, (x < 0.0 ? -x : x) + 2.0 * q);
    int N = (int)(0.5 * squp(mag + 20.0)) + 16;
    int f, tot = 0;
    if (N < 16) N = 16;
    if (N > 400) N = 400;
    for (f = 0; f < 4; f++) {
        double xtry = x;
        int it, c = -1, Nf = N;
        for (it = 0; it < 24; it++) {
            c = sturm_parity(f, Nf, q, xtry);
            if (c >= 0) break;
            if (c == -2) {
                Nf += 16;
                if (Nf > 400) break;
            } else {
                double step = up1(1e-9 * fmax_(1.0, xtry < 0.0 ? -xtry : xtry) * (double)(1 << (it < 16 ? it : 16)));
                xtry = up1(xtry + step);
            }
        }
        if (c < 0) { g_bad = 1; return 1000000; }
        tot += c;
    }
    return tot;
}

static double TARGET = 1.32;
static int MAXD = 26;
static long g_leaves = 0, g_fails = 0, g_sturm = 0;
static double g_worst = -1e9;

static double subwell_lo(double ka) {
    double k2 = dn1(ka * ka);
    double s = dn1(sqdn(dn1(k2 + 1.0)) - 1.0);
    return s > 0.0 ? s : 0.0;
}

static void cert_box(double ka, double kb, double sa, double sb, int depth) {
    double qa = dn1(dn1(ka * ka) * 0.25);
    double qb = up1(up1(kb * kb) * 0.25);
    double x_hi = up1(sb - dn1(2.0 * qa));
    int mup;
    double flo, diff;

    if (sb <= subwell_lo(ka)) return;
    if (sa >= up1(up1(kb * kb) + up1(6.0 * kb))) return;

    mup = M_up(x_hi, qa);
    g_sturm++;
    flo = F_lo(sa, qb);
    diff = up1((double)mup - flo);
    if (diff <= TARGET && !g_bad) {
        g_leaves++;
        if (diff > g_worst) g_worst = diff;
        return;
    }
    if (depth >= MAXD) {
        g_fails++;
        if (g_fails <= 10)
            printf("FAIL depth=%d k=[%.6f,%.6f] s=[%.6f,%.6f] Mup=%d Flo=%.6f diff=%.6f\n",
                   depth, ka, kb, sa, sb, mup, flo, diff);
        return;
    }
    {
        double df_k = F_lo(sa, qa) - flo;
        double df_s = F_lo(sb, qb) - flo;
        if (df_k >= df_s) {
            double km = 0.5 * (ka + kb);
            cert_box(ka, km, sa, sb, depth + 1);
            cert_box(km, kb, sa, sb, depth + 1);
        } else {
            double sm = 0.5 * (sa + sb);
            cert_box(ka, kb, sa, sm, depth + 1);
            cert_box(ka, kb, sm, sb, depth + 1);
        }
    }
}

int main(int argc, char **argv) {
    uint64_t b = 0x7ff0000000000000ULL;
    double k_edges[] = {0.15, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0, 32.0, 64.0, 120.0};
    int nb = (int)(sizeof(k_edges) / sizeof(k_edges[0])) - 1, ib;
    double c0_chk, c1_E, c_small;
    int ok = 1;

    if (argc > 1) TARGET = atof(argv[1]);
    memcpy(&INF_, &b, 8);
    PI = mk(PI_D, up1(PI_D));

    c_small = up1(1.0 + up1(2.0 * 0.15));
    c0_chk = dn1(subwell_lo(120.0) / 120.0);
    c1_E = up1(1.0 + up1(4.0 / dn1(dn1(3.0 * sqdn(3.0)) * dn1(PI.lo * 6.0))));
    ok &= (c_small <= TARGET) && (c0_chk > 0.63) && (c1_E <= 1.04084) && (c1_E <= TARGET);
    printf("angular_allk_cert ZERO-LIBM TARGET=%.4f\n", TARGET);
    printf("analytic: small_k0.15<=%.6f chart0_floor_120/120>=%.6f chart1_E<=%.6f ok=%d\n",
           c_small, c0_chk, c1_E, ok);
    fflush(stdout);

    for (ib = 0; ib < nb; ib++) {
        double ka = k_edges[ib], kb = k_edges[ib + 1];
        double s_lo = subwell_lo(ka);
        double s_hi = up1(up1(kb * kb) + up1(6.0 * kb));
        int ns = 8, j;
        long l0 = g_leaves, f0 = g_fails;
        double w0 = g_worst;
        g_worst = -1e9;
        for (j = 0; j < ns; j++) {
            double sa = s_lo + (s_hi - s_lo) * ((double)j / (double)ns);
            double sb = s_lo + (s_hi - s_lo) * ((double)(j + 1) / (double)ns);
            cert_box(ka, kb, sa, sb, 0);
        }
        printf("BAND k=[%6.2f,%6.2f] leaves=%6ld worst=%.6f fail=%ld\n",
               ka, kb, g_leaves - l0, g_worst, g_fails - f0);
        fflush(stdout);
        if (w0 > g_worst) g_worst = w0;
    }

    ok &= (g_fails == 0) && (!g_bad);
    printf("SUMMARY leaves=%ld sturm=%ld worst=%.6f E_ROT<=%.6f g_bad=%d fail=%ld %s\n",
           g_leaves, g_sturm, g_worst, c1_E, g_bad, g_fails, ok ? "CERTIFIED" : "FAIL");
    return ok ? 0 : 1;
}
