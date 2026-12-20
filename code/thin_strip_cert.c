/* thin_strip_cert.c  (uniform thin-strip closure certificate)
 *
 * Uniform 2D thin confocal ring theorem across ALL mu1 in [0, infinity),
 * ZERO libm, 0 FMA, -O0 == -O2 byte-identical.
 *
 * Covers every confocal elliptic annulus (mu1, mu1 + h) with mu1 >= 0
 * (including mu1 = 0 and the circular limit mu1 = infinity) and
 * 0 < h <= delta0(box) <= HU = 0.18, in normalized variables
 *     eps = e^{-2 mu1} in [eps_a, eps_b] subset [0, 1],
 *     kn  = k e^{mu1}.
 *
 * Three certified upgrades over earlier uniform-offset estimates:
 *   1. Theorem W''-G (large k):
 *      (a) Row-dependent radial offset with 1 split alpha0 < c1:
 *          on [U, B0], N_rad <= floor(psi + tau0) with tau0 = tau_O(alpha0);
 *          on [B0, B2], N_rad <= psi + min(tau_O, TAU_U) (no sawtooth),
 *          evaluated in Abel form with zero interval cancellation.
 *      (b) Exact 6-line concave-weight sawtooth theorem on [U, B0]:
 *          replaces the uniform-offset (1/2) J2(mu2)/sqrt(pi h) by
 *          (4/(3 sqrt(pi))) int (int_0^h dt / sqrt(s(t)^2 + eps sin^2 nu))^{-1/2} dnu
 *          (factor 2/3 in beta -> 4/9 in beta^2, plus exact radial average).
 *      (c) piecewise angular certified piecewise angular remainder E(alpha) (E0=3.292826966,
 *          E1=2.286207596 on alpha>=2, E2=1.154973783 on alpha>=9/4) for boxes
 *          with eps <= 0.58 (c1 > 2.25), using the elementary Pruefer lower bound
 *          N_rad(b) >= psi(b) - tau_O(b) - 1, and exact quadratic root k0.
 *   2. Theorem W-G (small k):
 *      (a) Exact frozen-potential excess g(h, eps) = g_+(h) - eps^2 g_-(h)
 *          via cancellation-free Taylor series.
 *      (b) Self-verified sharp linear lower bounds D1(x) >= c x - b_c for all
 *          x >= 0 (c in {0.381007808258, 0.45, 0.46, 0.47}), closing [Xc, inf)
 *          analytically by analytic D1(x) >= x/2 - sqrt(2x)/(3 sqrt 3).
 *      (c) piecewise angular piecewise E(alpha) via Sturm lower bound b_n >= 2q cosh 2mu1
 *          - (n pi/h)^2 for boxes with eps <= 0.58.
 *   3. Unified all-mu1 radial offset TAU_U <= 0.40 for h <= HU = 0.18 from
 *      thin_radial_offset_cert.c (covering ALL mu1 >= 0, including mu1 = 0 and
 *      mu1 -> infinity), eliminating the old earlier iterative tstar loop entirely.
 *
 * Build: gcc -std=c99 -Wall -ffp-contract=off -frounding-math -fno-fast-math
 *        -mno-fma -O0|-O2 thin_strip_cert.c -o hthin
 * Run:   ./hthin ma mb n [DH0=5e-4 [TAU_U=0.40 [HU=0.18]]]
 *        mb <= 0 means one box [ma, inf) (eps in [0, e^{-2 ma}]).
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef struct { double lo, hi; } iv;
static long nfail = 0;
static double INF_;

static double up1(double x)
{
  uint64_t b;
  if (x != x || x == INF_) return x;
  if (x == 0.0) { b = 1; memcpy(&x, &b, 8); return x; }
  memcpy(&b, &x, 8);
  if (x > 0.0) b++; else b--;
  memcpy(&x, &b, 8);
  return x;
}
static double dn1(double x) { return -up1(-x); }
static double dmin_(double a, double b) { return a < b ? a : b; }
static double dmax_(double a, double b) { return a > b ? a : b; }
static iv mk(double a, double b) { iv r; r.lo = a; r.hi = b; return r; }
static iv pt(double a) { return mk(a, a); }
static iv add(iv a, iv b) { return mk(dn1(a.lo + b.lo), up1(a.hi + b.hi)); }
static iv sub(iv a, iv b) { return mk(dn1(a.lo - b.hi), up1(a.hi - b.lo)); }
static iv mul(iv a, iv b)
{
  double p0 = a.lo * b.lo, p1 = a.lo * b.hi, p2 = a.hi * b.lo, p3 = a.hi * b.hi;
  return mk(dn1(dmin_(dmin_(p0, p1), dmin_(p2, p3))),
            up1(dmax_(dmax_(p0, p1), dmax_(p2, p3))));
}
static iv divp(iv a, iv b)
{
  if (!(b.lo > 0.0)) { nfail++; return pt(1e300); }
  return mul(a, mk(dn1(1.0 / b.hi), up1(1.0 / b.lo)));
}

static double sq_newton(double x)
{
  uint64_t b;
  int e, p, it;
  double y, yn;
  memcpy(&b, &x, 8);
  e = (int)((b >> 52) & 0x7ff) - 1023;
  p = e / 2 + 1;
  b = (uint64_t)(p + 1023) << 52;
  memcpy(&y, &b, 8);
  for (it = 0; it < 200; it++) {
    yn = 0.5 * (y + x / y);
    if (!(yn < y)) break;
    y = yn;
  }
  return y;
}
static double sqrt_lo(double x)
{
  double l;
  int it = 0;
  if (x <= 1e-290) return 0.0;
  l = sq_newton(x);
  while (up1(l * l) > x) { l = dn1(l); if (++it > 64) { nfail++; return 0.0; } }
  return l;
}
static double sqrt_hi(double x)
{
  double u;
  int it = 0;
  if (x <= 1e-290) return 1e-144;
  u = sq_newton(x);
  while (dn1(u * u) < x) { u = up1(u); if (++it > 64) { nfail++; return 1e300; } }
  return u;
}

/* exp(x), point x, |x| <= 700 */
static iv eexp(double x)
{
  int k = 0, n;
  double y = x;
  iv s, t, R;
  if (x < 0.0) return divp(pt(1.0), eexp(-x));
  while (y > 0.0625) { y *= 0.5; k++; }
  s = pt(1.0); t = pt(1.0);
  for (n = 1; n <= 12; n++) {
    t = divp(mul(t, pt(y)), pt((double)n));
    s = add(s, t);
  }
  R = divp(mul(t, pt(y)), pt(13.0));
  s = add(s, mk(0.0, mul(pt(2.0), R).hi));
  while (k-- > 0) s = mul(s, s);
  return s;
}

/* sin(x), point x in [0, 1.5708] */
static iv esin(double x)
{
  int k;
  iv s = pt(x), t = pt(x), x2 = mul(pt(x), pt(x));
  for (k = 1; k <= 12; k++) {
    t = divp(mul(t, x2), pt((double)(2 * k) * (2 * k + 1)));
    s = (k & 1) ? sub(s, t) : add(s, t);
  }
  t = divp(mul(t, x2), pt(26.0 * 27.0));
  return add(s, mk(-t.hi, t.hi));
}

static iv PI, LN2;

/* ln(x) upper bound for x >= 1, zero libm */
static double ln_hi(double x)
{
  int k = 0, n;
  double y = x;
  iv z, z2, t, s, rem, res;
  if (!(x >= 1.0)) { nfail++; return 1e300; }
  while (y >= 2.0) { y *= 0.5; k++; }
  z = divp(sub(pt(y), pt(1.0)), add(pt(y), pt(1.0)));
  z2 = mul(z, z);
  t = z; s = z;
  for (n = 1; n <= 16; n++) {
    t = mul(t, z2);
    s = add(s, divp(t, pt((double)(2 * n + 1))));
  }
  rem = divp(mul(t, z2), mul(pt(35.0), sub(pt(1.0), z2)));
  res = add(mul(pt((double)k), LN2), mul(pt(2.0), add(s, mk(0.0, rem.hi))));
  return res.hi;
}

static double lo9(double x)
{
  double y = dn1(x * 1e9);
  long long c;
  if (y <= 0.0) return 0.0;
  c = (long long)y;
  return (double)c / 1e9;
}

#define MPI_D 3.141592653589793

/* piecewise angular certified angular row remainders */
static iv E0, E1, E2, E01, E12, E02;

/* ------------------------------------------------------------------ */
/* Part 0: Self-verified sharp linear lower bounds D1(x) >= c x - b_c */
/* ------------------------------------------------------------------ */
#define ND1 4
static const double D1_C[ND1]  = { 0.381007808258, 0.45, 0.46, 0.47 };
static const double D1_B[ND1]  = { 0.0463, 0.0890, 0.1110, 0.1470 };
static const int    D1_XM[ND1] = { 16, 30, 47, 83 };
static double D1_B2PI[ND1];
static long d1_cells = 0;

static double d1_cell_hi(double c, int m, double xa, double xb)
{
  double sum = 0.0, xb2 = up1(xb * xb), xa2 = dn1(xa * xa), d1lo;
  int n;
  for (n = 1; n <= m; n++) {
    double d = up1(xb2 - dn1((double)n * (double)n));
    if (d > 0.0) sum = up1(sum + sqrt_hi(d));
  }
  d1lo = dn1(dn1(dn1(0.25 * PI.lo) * xa2) - sum);
  return up1(up1(c * xb) - d1lo);
}

static void verify_d1_rec(double c, double b, int m, double xa, double xb, int dep)
{
  double v = d1_cell_hi(c, m, xa, xb);
  if (v <= b) { d1_cells++; return; }
  if (dep >= 26) { nfail++; return; }
  {
    double mid = 0.5 * (xa + xb);
    verify_d1_rec(c, b, m, xa, mid, dep + 1);
    verify_d1_rec(c, b, m, mid, xb, dep + 1);
  }
}

static void verify_d1_all(void)
{
  int i, m;
  iv rhs_tail = divp(pt(2.0), pt(27.0));
  for (i = 0; i < ND1; i++) {
    iv dm = sub(pt(0.5), pt(D1_C[i]));
    iv lhs = mul(mul(dm, dm), pt((double)D1_XM[i]));
    if (!(lhs.lo >= rhs_tail.hi)) nfail++;
    for (m = 0; m < D1_XM[i]; m++)
      verify_d1_rec(D1_C[i], D1_B[i], m, (double)m, (double)(m + 1), 0);
    D1_B2PI[i] = mul(mul(pt(2.0), PI), pt(D1_B[i])).hi;
  }
}

/* ------------------------------------------------------------------ */
/* Quadrature tables on [0, pi/2]                                     */
/* ------------------------------------------------------------------ */
#define NQ 1024
static double SL2[NQ], SU2[NQ], C2HI[NQ], C2LO[NQ], WLO, WHI;

static void quad_init(void)
{
  int j;
  for (j = 0; j < NQ; j++) {
    double el = dn1(dn1((double)j * PI.lo) / (2.0 * NQ));
    double eh = up1(up1((double)(j + 1) * PI.hi) / (2.0 * NQ));
    double sl = el <= 0.0 ? 0.0 : esin(el).lo, su;
    if (sl < 0.0) sl = 0.0;
    if (eh > 1.5707963) su = 1.0;
    else { su = esin(eh).hi; if (su > 1.0) su = 1.0; }
    SL2[j] = dn1(sl * sl);
    SU2[j] = up1(su * su);
    C2HI[j] = up1(1.0 - dn1(2.0 * SL2[j]));
    C2LO[j] = dn1(1.0 - up1(2.0 * SU2[j]));
  }
  WLO = dn1(dn1(4.0 * PI.lo) / (2.0 * NQ));
  WHI = up1(up1(4.0 * PI.hi) / (2.0 * NQ));
}

static iv EPS;

static iv snorm_at(double h, double eps_val)
{
  iv s = mul(pt(0.5), sub(eexp(h), mul(pt(eps_val), eexp(-h))));
  if (s.lo < 0.0) s.lo = 0.0;
  return s;
}
static iv snorm_box(double h)
{
  iv s = mul(pt(0.5), sub(eexp(h), mul(EPS, eexp(-h))));
  if (s.lo < 0.0) s.lo = 0.0;
  return s;
}

static double In_lo(double h)
{
  iv s = snorm_box(h);
  double s2 = dn1(s.lo * s.lo), e = EPS.lo, sum = 0.0;
  int j;
  if (s2 < 0.0) s2 = 0.0;
  for (j = 0; j < NQ; j++)
    sum = dn1(sum + sqrt_lo(dn1(s2 + dn1(e * SL2[j]))));
  return dn1(sum * WLO);
}

static double In_hi(double h)
{
  iv sa = snorm_at(h, EPS.lo), sb = snorm_at(h, EPS.hi);
  double sa2 = up1(sa.hi * sa.hi), sb2 = up1(sb.hi * sb.hi), sum = 0.0;
  int j;
  for (j = 0; j < NQ; j++) {
    double va = up1(sa2 + up1(EPS.lo * SU2[j]));
    double vb = up1(sb2 + up1(EPS.hi * SU2[j]));
    sum = up1(sum + sqrt_hi(dmax_(va, vb)));
  }
  return up1(sum * WHI);
}

static double coshn_hi(double h)
{
  return mul(pt(0.5), add(eexp(h), mul(pt(EPS.hi), eexp(-h)))).hi;
}
static double coshn_lo(double h)
{
  return mul(pt(0.5), add(eexp(h), mul(pt(EPS.lo), eexp(-h)))).lo;
}

/* Exact frozen excess g(h, eps) / h^2 = g_+(h)/h^2 - eps^2 g_-(h)/h^2 */
static double freeze_g_over_h2_hi(double h)
{
  iv gp = pt(0.0), gm = pt(0.0), fact = pt(2.0), pow2h = pt(1.0), term, rem;
  int k;
  for (k = 2; k <= 16; k++) {
    if (k > 2) {
      fact = mul(fact, pt((double)k));
      pow2h = mul(pow2h, pt(up1(2.0 * h)));
    }
    term = divp(mul(pt((double)(k - 1)), pow2h), fact);
    gp = add(gp, term);
    gm = (k & 1) ? sub(gm, term) : add(gm, term);
  }
  rem = mul(term, pt(2.0));
  gp = add(gp, mk(0.0, rem.hi));
  gm = add(gm, mk(-rem.hi, rem.hi));
  return sub(gp, mul(mul(pt(EPS.lo), pt(EPS.lo)), gm)).hi;
}

/* ------------------------------------------------------------------ */
/* Part 1: Theorem W-G (small k, normalized kn = k e^{mu1})           */
/* ------------------------------------------------------------------ */
static double KW_lo_cell(double hb, double Ia, int is_first)
{
  double gh2 = freeze_g_over_h2_hi(hb);
  double Bh = up1(up1(0.25 * hb) * up1(up1(hb * hb) * gh2));
  double ch_hi = coshn_hi(hb), ch_lo0 = coshn_lo(0.0);
  double kmin_lo = dn1(PI.lo / up1(hb * ch_hi));
  double kmin_hi_first = up1(PI.hi / dn1(hb * ch_lo0));
  double bestK = -1.0;
  int idx, pw;
  int can_pw = (!is_first && EPS.hi <= 0.58);

  for (pw = 0; pw <= (can_pw ? 1 : 0); pw++) {
    double Ek, Ec;
    if (!pw) {
      Ek = up1(up1(up1(hb * hb) * E0.hi) * ch_hi / PI.lo);
      Ec = 0.0;
    } else {
      double s0_lo = snorm_box(0.0).lo;
      double d94 = dn1(dn1(1.0 + dn1(EPS.hi * EPS.hi)) - up1(2.25 * EPS.hi));
      double r94 = d94 > 0.0 ? dn1(0.5 * sqrt_lo(d94)) : 0.0;
      double eff = up1(up1(E0.hi * ch_hi)
                       - dn1(dn1(E01.lo * s0_lo) + dn1(E12.lo * r94)));
      if (eff < 0.0) eff = 0.0;
      Ek = up1(up1(up1(hb * hb) * eff) / PI.lo);
      Ec = up1(hb * E02.hi);
    }
    for (idx = 0; idx < (is_first ? 1 : ND1); idx++) {
      double Alo = dn1(dn1(dn1(D1_C[idx] * hb) * Ia / PI.hi) - Ek);
      double Chi = up1(D1_B2PI[idx] + Ec);
      double disc, rmin, Kp;
      if (!(Alo > 0.0)) continue;
      if (is_first) {
        rmin = dn1(dn1(Alo * kmin_lo)
                   - up1(up1(Bh * up1(kmin_hi_first * kmin_hi_first)) + Chi));
      } else {
        double kmin_hi = up1(PI.hi / dn1(hb * ch_hi));
        rmin = dn1(dn1(Alo * kmin_lo)
                   - up1(up1(Bh * up1(kmin_hi * kmin_hi)) + Chi));
      }
      if (!(rmin >= 0.0)) continue;
      disc = dn1(dn1(Alo * Alo) - up1(4.0 * up1(Bh * Chi)));
      if (!(disc > 0.0)) continue;
      Kp = dn1(dn1(Alo + sqrt_lo(disc)) / up1(2.0 * Bh));
      if (Kp > bestK) bestK = Kp;
    }
  }
  return bestK;
}

/* ------------------------------------------------------------------ */
/* Part 2: Theorem W''-G (large k, normalized kn = k e^{mu1})         */
/* ------------------------------------------------------------------ */
static double Aan_lo(double atilde)
{
  double sum = 0.0;
  int j;
  for (j = 0; j < NQ; j++) {
    double c = C2HI[j];
    double e2c = up1(2.0 * up1(c * (c >= 0.0 ? EPS.hi : EPS.lo)));
    double v = dn1(atilde - e2c);
    if (v > 0.0) sum = dn1(sum + sqrt_lo(v));
  }
  return dn1(sum / (double)NQ);
}

static double tauO_hi(double atilde, iv num, iv c1l, double tau_u)
{
  iv den = sub(c1l, pt(atilde));
  double arg, val;
  if (!(den.lo > 1e-14)) return tau_u;
  arg = add(pt(1.0), divp(num, den)).hi;
  if (arg < 1.0) arg = 1.0;
  val = up1(ln_hi(arg) / dn1(4.0 * PI.lo));
  return dmin_(val, tau_u);
}

/* Precompute per-panel integrand of beta_n ONCE per cell [ha, hb] */
#define NT 16
static double BPANEL[NQ];
static double MIN2EC[NQ];

static void precompute_beta_panels(double ha, double hb, int is_first)
{
  int j, i;
  for (j = 0; j < NQ; j++) {
    double clo = C2LO[j];
    MIN2EC[j] = dn1(2.0 * dn1(clo * (clo >= 0.0 ? EPS.lo : EPS.hi)));
  }
  if (is_first) {
    iv sa = snorm_at(hb, EPS.lo), sb = snorm_at(hb, EPS.hi);
    double sa2 = up1(sa.hi * sa.hi), sb2 = up1(sb.hi * sb.hi);
    double inv_sh = up1(1.0 / sqrt_lo(ha));
    for (j = 0; j < NQ; j++) {
      double va = up1(sa2 + up1(EPS.lo * SU2[j]));
      double vb = up1(sb2 + up1(EPS.hi * SU2[j]));
      BPANEL[j] = up1(sqrt_hi(sqrt_hi(dmax_(va, vb))) * inv_sh);
    }
  } else {
    double dt_lo = dn1(ha / (double)NT);
    double sa2[NT], sb2[NT];
    for (i = 0; i < NT; i++) {
      double t = up1(ha * (double)(i + 1) / (double)NT);
      iv sa = snorm_at(t, EPS.lo), sb = snorm_at(t, EPS.hi);
      sa2[i] = up1(sa.hi * sa.hi);
      sb2[i] = up1(sb.hi * sb.hi);
    }
    for (j = 0; j < NQ; j++) {
      double inner = 0.0, su2 = SU2[j];
      double e_lo_s = up1(EPS.lo * su2), e_hi_s = up1(EPS.hi * su2);
      for (i = 0; i < NT; i++) {
        double m2 = dmax_(up1(sa2[i] + e_lo_s), up1(sb2[i] + e_hi_s));
        inner = dn1(inner + dn1(dt_lo / sqrt_hi(m2)));
      }
      if (!(inner > 0.0)) { nfail++; BPANEL[j] = 1e300; }
      else BPANEL[j] = up1(1.0 / sqrt_lo(inner));
    }
  }
}

static double beta_hi_from_panels(double atilde0, int is_first)
{
  double sum = 0.0;
  double coef = up1(4.0 / dn1(3.0 * sqrt_lo(PI.lo)));
  int j;
  for (j = 0; j < NQ; j++) {
    if (!is_first && MIN2EC[j] >= atilde0) continue;
    sum = up1(sum + BPANEL[j]);
  }
  return up1(coef * up1(sum * up1(PI.hi / (2.0 * NQ))));
}

static void ang_loss(double ha, double hb, double tau_u, int is_first,
                     iv num, double *L_hi, double *ga_hi)
{
  iv eh = eexp(hb), emh = eexp(-hb);
  double dS_hi = mul(pt(0.5), add(sub(eh, pt(1.0)),
                     mul(pt(EPS.hi), sub(pt(1.0), emh)))).hi;
  double L0 = up1(up1(E0.hi * dS_hi) / PI.lo);
  double g0 = up1(E0.hi * tau_u);
  if (is_first || EPS.hi > 0.58) {
    *L_hi = L0; *ga_hi = g0;
    return;
  }
  {
    iv eha = eexp(ha), emha = eexp(-ha);
    double p2_lo = divp(mul(pt(0.5), sub(sub(eha, pt(1.0)),
                        mul(pt(EPS.hi), sub(pt(1.0), emha)))), PI).lo;
    double p94_lo = 0.0, dt = dn1(ha / 32.0);
    iv eb2 = mul(pt(EPS.hi), pt(EPS.hi));
    iv c94 = mul(pt(2.25), pt(EPS.hi));
    int i;
    for (i = 0; i < 32; i++) {
      double t = dn1(ha * (double)i / 32.0);
      iv e2t = eexp(2.0 * t), em2t = eexp(-2.0 * t);
      iv arg = sub(add(e2t, mul(eb2, em2t)), c94);
      if (arg.lo > 0.0) p94_lo = dn1(p94_lo + sqrt_lo(arg.lo));
    }
    p94_lo = dn1(dn1(p94_lo * dt) / up1(2.0 * PI.hi));
    if (p2_lo < 0.0) p2_lo = 0.0;
    if (p94_lo < 0.0) p94_lo = 0.0;
    *L_hi = up1(L0 - dn1(dn1(E01.lo * p2_lo) + dn1(E12.lo * p94_lo)));
    if (*L_hi < 0.0) *L_hi = 0.0;
    {
      iv den2 = sub(add(pt(1.0), eb2), mul(pt(2.0), pt(EPS.hi)));
      iv den94 = sub(add(pt(1.0), eb2), c94);
      double t2 = tau_u, t94 = tau_u;
      if (den2.lo > 1e-12) {
        double a2 = add(pt(1.0), divp(num, den2)).hi;
        t2 = dmin_(tau_u, up1(ln_hi(a2 < 1.0 ? 1.0 : a2) / dn1(4.0 * PI.lo)));
      }
      if (den94.lo > 1e-12) {
        double a94 = add(pt(1.0), divp(num, den94)).hi;
        t94 = dmin_(tau_u, up1(ln_hi(a94 < 1.0 ? 1.0 : a94) / dn1(4.0 * PI.lo)));
      }
      *ga_hi = up1(g0 + up1(up1(E01.hi * up1(1.0 + t2))
                            + up1(E12.hi * up1(1.0 + t94))));
    }
  }
}

#define KTAIL 20
static double thr_hi_cell(double tau_u, double ha, double hb, double I2hi,
                          int is_first)
{
  static const double TCAND[7] = { 0.05, 0.08, 0.11, 0.14, 0.18, 0.24, 1.0 };
  double L_hi, ga_hi, best_k0 = 1e300;
  iv ea2 = mul(pt(EPS.lo), pt(EPS.lo));
  iv c1l = add(pt(1.0), ea2);
  iv e2h = eexp(2.0 * hb), em2h = eexp(-2.0 * hb);
  iv num = sub(sub(e2h, pt(1.0)), mul(ea2, sub(pt(1.0), em2h)));
  double c1_lo = c1l.lo, dc = num.hi;
  double I2_over_pi = up1(I2hi / PI.lo);
  int ic;

  ang_loss(ha, hb, tau_u, is_first, num, &L_hi, &ga_hi);
  precompute_beta_panels(ha, hb, is_first);

  for (ic = 0; ic < 7; ic++) {
    double tc = TCAND[ic] < tau_u ? TCAND[ic] : tau_u;
    double a0, t0, xs[KTAIL + 1], ts[KTAIL + 2], rad_lo, al_lo, be_hi, s, k0;
    int i;
    if (tc >= tau_u) {
      a0 = c1_lo;
    } else {
      double ex = eexp(4.0 * MPI_D * tc).lo - 1.0;
      if (ex <= 1e-9) continue;
      a0 = c1_lo - dc / ex;
    }
    if (a0 <= -1.98 * EPS.hi) continue;
    if (a0 > c1_lo) a0 = c1_lo;
    t0 = tauO_hi(a0, num, c1l, tau_u);
    xs[0] = a0;
    for (i = 1; i <= KTAIL; i++) {
      double u = 1.0 - (double)i / (double)KTAIL;
      xs[i] = c1_lo - (c1_lo - a0) * u * u;
    }
    xs[KTAIL] = c1_lo;
    ts[0] = t0;
    for (i = 1; i <= KTAIL; i++) {
      double ti = tauO_hi(xs[i], num, c1l, tau_u);
      if (ti < ts[i - 1]) ti = ts[i - 1];
      if (ti > tau_u) ti = tau_u;
      ts[i] = ti;
    }
    ts[KTAIL + 1] = tau_u;
    rad_lo = dn1(dn1(dn1(0.5 - t0) + ts[1]) * Aan_lo(xs[0]));
    for (i = 1; i <= KTAIL; i++) {
      double dt = dn1(ts[i + 1] - ts[i]);
      if (dt > 0.0) rad_lo = dn1(rad_lo + dn1(dt * Aan_lo(xs[i])));
    }
    rad_lo = dn1(rad_lo - up1(tau_u * I2_over_pi));
    al_lo = dn1(rad_lo - L_hi);
    if (!(al_lo > 0.0)) continue;
    be_hi = beta_hi_from_panels(a0, is_first);
    if (be_hi >= 1e200) continue;
    s = up1(up1(be_hi + sqrt_hi(up1(up1(be_hi * be_hi)
                                    + up1(4.0 * up1(al_lo * ga_hi)))))
            / dn1(2.0 * al_lo));
    k0 = up1(s * s);
    if (k0 < best_k0) best_k0 = k0;
    if (is_first) break;
  }
  return best_k0;
}

static double scan_box(double tau_u, double hu, double dh, double *k0_at_end,
                       double *kw_at_end)
{
  double I1L = In_lo(0.0), hmin = dh, del = 0.0;
  int j, m, ok = 0, mmax = (int)(hu / dh + 1e-9);
  *k0_at_end = 0.0; *kw_at_end = 0.0;

  for (j = 0; j < 60; j++) {
    double kw, k0;
    if (j > 0) hmin *= 0.85;
    kw = KW_lo_cell(hmin, I1L, 1);
    if (kw <= 0.0) continue;
    k0 = thr_hi_cell(tau_u, hmin, hmin, In_hi(hmin), 1);
    if (k0 <= kw) { ok = 1; break; }
  }
  if (!ok) return 0.0;
  del = hmin;

  for (m = (hmin < dh ? 1 : 2); m <= mmax; m++) {
    double ha = (double)(m - 1) * dh, hb = (double)m * dh;
    double Ia, kw, k0;
    if (hb > hu) break;
    if (ha < hmin) ha = hmin;
    Ia = In_lo(ha);
    kw = KW_lo_cell(hb, Ia, 0);
    if (kw <= 0.0) break;
    k0 = thr_hi_cell(tau_u, ha, hb, In_hi(hb), 0);
    if (!(k0 <= kw)) break;
    del = hb;
    *k0_at_end = k0;
    *kw_at_end = kw;
  }
  return del;
}

int main(int argc, char **argv)
{
  double ma, mb, dh0 = 5e-4, tau_u = 0.40, hu = 0.18;
  double lo, hi, d, dmin = 1e300, k0e, kwe, worst_lo = 0.0, worst_hi = 0.0;
  double worst_k0 = 0.0, worst_kw = 0.0;
  int i, n, nbox = 0;
  volatile double big = 1e308;
  INF_ = big * 10.0;
  if (argc < 4) {
    printf("usage: %s ma mb n [DH0=5e-4 [TAU_U=0.40 [HU=0.18]]]\n", argv[0]);
    return 1;
  }
  ma = atof(argv[1]);
  mb = atof(argv[2]);
  n = atoi(argv[3]);
  if (argc >= 5) dh0 = atof(argv[4]);
  if (argc >= 6) tau_u = atof(argv[5]);
  if (argc >= 7) hu = atof(argv[6]);

  PI = mk(MPI_D, up1(MPI_D));
  LN2 = mk(0.69314718055980, 0.69314718056010);
  if (!(eexp(LN2.lo).hi <= 2.0 && eexp(LN2.hi).lo >= 2.0)) nfail++;

  E0 = pt(up1(3.292826966));
  E1 = pt(up1(2.286207596));
  E2 = pt(up1(1.154973783));
  E01 = sub(E0, E1);
  E12 = sub(E1, E2);
  E02 = sub(E0, E2);

  verify_d1_all();
  quad_init();
  printf("startup: D1_cells=%ld LN2_ok=%s nfail=%ld\n",
         d1_cells, nfail == 0 ? "OK" : "BAD", nfail);
  fflush(stdout);

  if (mb <= 0.0) {
    EPS.lo = 0.0;
    EPS.hi = eexp(-2.0 * dn1(ma)).hi;
    if (EPS.hi > 1.0) EPS.hi = 1.0;
    d = scan_box(tau_u, hu, dh0, &k0e, &kwe);
    printf("C mu1 in [%.6f,inf) eps in [0,%.6e] delta0=%.9f kn0<=%.3f knW>=%.3f\n",
           ma, EPS.hi, lo9(d), k0e, kwe);
    dmin = d; nbox = 1; worst_lo = ma; worst_hi = 1e9; worst_k0 = k0e; worst_kw = kwe;
  } else {
    for (i = 0; i < n; i++) {
      lo = ma + (mb - ma) * (double)i / (double)n;
      hi = (i + 1 >= n) ? mb : ma + (mb - ma) * (double)(i + 1) / (double)n;
      EPS.lo = eexp(-2.0 * up1(hi)).lo;
      if (EPS.lo < 0.0) EPS.lo = 0.0;
      EPS.hi = (lo <= 0.0) ? 1.0 : eexp(-2.0 * dn1(lo)).hi;
      if (EPS.hi > 1.0) EPS.hi = 1.0;
      d = scan_box(tau_u, hu, dh0, &k0e, &kwe);
      nbox++;
      if (d < dmin) {
        dmin = d; worst_lo = lo; worst_hi = hi; worst_k0 = k0e; worst_kw = kwe;
      }
      printf("B mu1 in [%.6f,%.6f] delta0=%.9f kn0<=%.3f knW>=%.3f\n",
             lo, hi, lo9(d), k0e, kwe);
      fflush(stdout);
    }
  }
  printf("S %d boxes on [%.6f,%s]: min delta0=%.9f (worst [%.4f,%.4f] kn0=%.3f knW=%.3f)\n",
         nbox, ma, mb <= 0.0 ? "inf" : argv[2], lo9(dmin), worst_lo, worst_hi, worst_k0, worst_kw);
  printf("TAU_U=%.9f HU=%.6f DH0=%.3e nfail=%ld\n", tau_u, hu, dh0, nfail);
  return nfail ? 1 : 0;
}
