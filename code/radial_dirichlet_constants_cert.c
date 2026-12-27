/* radial_dirichlet_constants_cert.c  (Dirichlet radial phase constant certificate, v1.1 outward-rounded)
   Rigorous outward-rounded zero-libm interval certification of the Dirichlet class radial
   constants C_D = 3/4 - theta(Phi_Ai)/pi and C_D* = 3/4 - theta(Phi_Ai - 0.03)/pi, verifying
   strictly C_D* <= 0.2667 (used by compact tails/closures) and C_D* <= 0.2695 (used by outer
   circular-comparison certifiers), plus an independent RK4 diagnostic cross-check (D3).
   ZERO libm: no <math.h>, no -lm.
   Build: gcc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma
   Run:   ./a.out            (prints certified interval enclosures, then AUDIT PASS or FAIL)
*/
#include <stdio.h>
#include <stdint.h>
#include <string.h>

#define CD_TIGHT 0.2667
#define CDB      0.2695
#define EPS1     0.03     /* audited first zero floor Phi_1 >= Phi_Ai - EPS1 */

typedef struct { double lo, hi; } I;
static int nfail = 0;

static double up1(double x) {
  uint64_t u;
  if (x != x) { nfail++; return x; }
  if (x == 0.0) { u = 1; memcpy(&x, &u, 8); return x; }
  memcpy(&u, &x, 8);
  if (x > 0.0) u++; else u--;
  memcpy(&x, &u, 8);
  return x;
}
static double dn1(double x) { return -up1(-x); }
static double fmin_(double a, double b) { return a < b ? a : b; }
static double fmax_(double a, double b) { return a > b ? a : b; }
static double ab(double x) { return x < 0.0 ? -x : x; }

static I mk(double a, double b) { I r; r.lo = a; r.hi = b; return r; }
static I pt(double x) { return mk(x, x); }
static I iadd(I a, I b) { return mk(dn1(a.lo + b.lo), up1(a.hi + b.hi)); }
static I isub(I a, I b) { return mk(dn1(a.lo - b.hi), up1(a.hi - b.lo)); }
static I imul(I a, I b) {
  double p1 = a.lo * b.lo, p2 = a.lo * b.hi, p3 = a.hi * b.lo, p4 = a.hi * b.hi;
  return mk(dn1(fmin_(fmin_(p1, p2), fmin_(p3, p4))),
            up1(fmax_(fmax_(p1, p2), fmax_(p3, p4))));
}
static I idiv(I a, I b) {
  if (b.lo <= 0.0 && b.hi >= 0.0) { nfail++; return pt(0.0); }
  { double p1 = a.lo / b.lo, p2 = a.lo / b.hi, p3 = a.hi / b.lo, p4 = a.hi / b.hi;
    return mk(dn1(fmin_(fmin_(p1, p2), fmin_(p3, p4))),
              up1(fmax_(fmax_(p1, p2), fmax_(p3, p4)))); }
}
static double sqnewton(double x) {
  double y; int i;
  if (x <= 0.0) return 0.0;
  y = x > 1.0 ? x : 1.0;
  for (i = 0; i < 200; i++) { double z = 0.5 * (y + x / y); if (!(z < y)) break; y = z; }
  return y;
}
static double sqdn(double x) {
  double l = sqnewton(x); int it = 0;
  if (x <= 0.0) return 0.0;
  while (up1(l * l) > x) { l = dn1(l); if (++it > 64) { nfail++; break; } }
  return l;
}
static double squp(double x) {
  double u = sqnewton(x); int it = 0;
  if (x <= 0.0) return 0.0;
  while (dn1(u * u) < x) { u = up1(u); if (++it > 64) { nfail++; break; } }
  return u;
}
static I isqrt(I x) {
  if (x.lo < 0.0) { nfail++; return pt(0.0); }
  return mk(sqdn(x.lo), squp(x.hi));
}

/* Certified constant enclosures (verified 17-digit intervals):
   pi in [3.141592653589793, 3.1415926535897936]
   ln 2 in [0.6931471805599452, 0.6931471805599454]
   gamma (Euler-Mascheroni) in [0.5772156649015328, 0.5772156649015330]
   Ai(0) = 1/(3^{2/3} Gamma(2/3)) in [0.3550280538878171, 0.3550280538878174]
   -Ai'(0) = 1/(3^{1/3} Gamma(1/3)) in [0.2588194037928066, 0.2588194037928070]
*/
static I IV_PI, IV_LN2, IV_EG, IV_AI0, IV_AIP0;

static void init_consts(void) {
  IV_PI   = mk(3.141592653589793, 3.1415926535897936);
  IV_LN2  = mk(0.6931471805599452, 0.6931471805599454);
  IV_EG   = mk(0.5772156649015328, 0.5772156649015330);
  IV_AI0  = mk(0.3550280538878171, 0.3550280538878174);
  IV_AIP0 = mk(0.2588194037928066, 0.2588194037928070);
}

/* Outward-rounded log(x) for x > 0 via scaling to [0.75, 1.5] and atanh series */
static I ilog(I x) {
  if (!(x.lo > 0.0)) { nfail++; return pt(0.0); }
  /* Compute at endpoints by monotonicity of log */
  double pts[2] = { x.lo, x.hi };
  double out[2];
  int p;
  for (p = 0; p < 2; p++) {
    double v = pts[p]; int e = 0, k;
    I y, z, z2, t, s, rem;
    while (v > 1.5) { v *= 0.5; e++; }
    while (v < 0.75) { v *= 2.0; e--; }
    y = pt(v);
    z = idiv(isub(y, pt(1.0)), iadd(y, pt(1.0))); /* |z| <= 1/5 */
    z2 = imul(z, z);
    t = z; s = pt(0.0);
    for (k = 0; k < 25; k++) {
      s = iadd(s, idiv(t, pt((double)(2 * k + 1))));
      t = imul(t, z2);
    }
    /* Remainder <= |t| / (51 * (1 - z2)) */
    { double tm = fmax_(ab(t.lo), ab(t.hi));
      double den = dn1(51.0 * dn1(1.0 - z2.hi));
      double r = up1(tm / den);
      rem = mk(-r, r); }
    s = iadd(imul(pt(2.0), iadd(s, rem)), imul(pt((double)e), IV_LN2));
    out[p] = (p == 0) ? s.lo : s.hi;
  }
  return mk(out[0], out[1]);
}

/* Outward-rounded atan(x) for x >= 0 via half-angle reduction and alternating series */
static I iatan_pos(I x) {
  if (x.lo < 0.0) { nfail++; return pt(0.0); }
  double pts[2] = { x.lo, x.hi };
  double out[2];
  int p;
  for (p = 0; p < 2; p++) {
    I u = pt(pts[p]), s, t, u2;
    int n = 0, k, flip = 0;
    if (u.lo > 1.0) { flip = 1; u = idiv(pt(1.0), u); }
    while (u.hi > 0.25) {
      u = idiv(u, iadd(pt(1.0), isqrt(iadd(pt(1.0), imul(u, u)))));
      n++;
    }
    u2 = imul(u, u);
    s = pt(0.0); t = u;
    for (k = 0; k < 24; k++) {
      I term = idiv(t, pt((double)(2 * k + 1)));
      s = (k & 1) ? isub(s, term) : iadd(s, term);
      t = imul(t, u2);
    }
    { double r = up1(fmax_(ab(t.lo), ab(t.hi)) / 49.0);
      s = iadd(s, mk(-r, r)); }
    while (n-- > 0) s = imul(pt(2.0), s);
    if (flip) s = isub(imul(pt(0.5), IV_PI), s);
    out[p] = (p == 0) ? s.lo : s.hi;
  }
  return mk(out[0], out[1]);
}

/* Outward-rounded Airy basis series f(x) = sum (-1)^n x^{3n} / prod, g(x) = sum (-1)^n x^{3n+1} / prod
   Evaluating Ai(-x) = Ai(0)*f(x) + (-Ai'(0))*g(x). Works for |x| <= 8. */
static I iairy_f(I x) {
  I x3 = imul(imul(x, x), x), a = pt(1.0), s = pt(1.0);
  int n;
  for (n = 1; n <= 40; n++) {
    a = idiv(imul(a, isub(pt(0.0), x3)), pt((double)(3 * n) * (double)(3 * n - 1)));
    s = iadd(s, a);
  }
  { double ax = fmax_(ab(x.lo), ab(x.hi));
    double ratio = up1(up1(up1(ax * ax) * ax) / dn1(123.0 * 122.0));
    if (!(ratio < 0.5)) nfail++;
    double am = fmax_(ab(a.lo), ab(a.hi));
    double rem = up1(up1(am * ratio) / dn1(1.0 - ratio));
    return iadd(s, mk(-rem, rem)); }
}
static I iairy_g(I x) {
  I x3 = imul(imul(x, x), x), a = x, s = x;
  int n;
  for (n = 1; n <= 40; n++) {
    a = idiv(imul(a, isub(pt(0.0), x3)), pt((double)(3 * n) * (double)(3 * n + 1)));
    s = iadd(s, a);
  }
  { double ax = fmax_(ab(x.lo), ab(x.hi));
    double ratio = up1(up1(up1(ax * ax) * ax) / dn1(123.0 * 124.0));
    if (!(ratio < 0.5)) nfail++;
    double am = fmax_(ab(a.lo), ab(a.hi));
    double rem = up1(up1(am * ratio) / dn1(1.0 - ratio));
    return iadd(s, mk(-rem, rem)); }
}
static I iaim(I x) { return iadd(imul(IV_AI0, iairy_f(x)), imul(IV_AIP0, iairy_g(x))); }
/* Derivative d/dx [Ai(-x)] = -Ai'(-x) */
static I iaim_d(I x) {
  I x2 = imul(x, x), x3 = imul(x2, x);
  I af = isub(pt(0.0), idiv(x2, pt(2.0))), sf = af;
  I ag = pt(1.0), sg = pt(1.0);
  int n;
  for (n = 2; n <= 40; n++) {
    af = idiv(imul(af, isub(pt(0.0), x3)), pt((double)(3 * n - 1) * (double)(3 * n - 3)));
    sf = iadd(sf, af);
  }
  for (n = 1; n <= 40; n++) {
    ag = idiv(imul(ag, isub(pt(0.0), x3)), pt((double)(3 * n) * (double)(3 * n - 2)));
    sg = iadd(sg, ag);
  }
  { double ax = fmax_(ab(x.lo), ab(x.hi));
    double r = up1(up1(up1(ax * ax) * ax) / dn1(120.0 * 119.0));
    if (!(r < 0.5)) nfail++;
    double rf = up1(up1(fmax_(ab(af.lo), ab(af.hi)) * r) / dn1(1.0 - r));
    double rg = up1(up1(fmax_(ab(ag.lo), ab(ag.hi)) * r) / dn1(1.0 - r));
    sf = iadd(sf, mk(-rf, rf));
    sg = iadd(sg, mk(-rg, rg));
    return iadd(imul(IV_AI0, sf), imul(IV_AIP0, sg)); }
}

/* Outward-rounded J_0(x), Y_0(x) for x in [0.5, 5.0] via alternating power series */
static void ijy0(I x, I *Jout, I *Yout) {
  I q = idiv(imul(x, x), pt(4.0));
  I t = pt(1.0), j = pt(1.0), H = pt(0.0), ys = pt(0.0);
  int k;
  for (k = 1; k <= 30; k++) {
    t = idiv(imul(t, q), pt((double)k * (double)k));
    H = iadd(H, idiv(pt(1.0), pt((double)k)));
    if (k & 1) { j = isub(j, t); ys = iadd(ys, imul(H, t)); }
    else       { j = iadd(j, t); ys = isub(ys, imul(H, t)); }
  }
  { double ratio = up1(q.hi / (31.0 * 31.0));
    if (!(ratio < 0.5)) nfail++;
    double tm = fmax_(ab(t.lo), ab(t.hi));
    double rem_j = up1(up1(tm * ratio) / dn1(1.0 - ratio));
    /* For ys: H_k <= 5 for k >= 31 (in fact H_k <= H_30 + k - 30, ratio < 0.01, so 2*(H_30+1)*rem_j) */
    double rem_y = up1(up1(2.0 * up1(H.hi + 1.0)) * rem_j);
    j = iadd(j, mk(-rem_j, rem_j));
    ys = iadd(ys, mk(-rem_y, rem_y));
    *Jout = j;
    *Yout = imul(idiv(pt(2.0), IV_PI), iadd(imul(iadd(ilog(idiv(x, pt(2.0))), IV_EG), j), ys));
  }
}

/* ---------------- D1, D2 (outward-rounded interval certification) ---------------- */
static double PhiAi_lo, CDS_hi;
static void d1_d2_certified(void) {
  double lo = 2.2, hi = 2.5;
  int i, neg = 0, dec = 1;
  I a6 = iaim(pt(-6.0));
  printf("D1 Ai(6) iv=[%.12e,%.12e] (ref 9.947694360253e-06)\n", a6.lo, a6.hi);
  if (!(a6.lo > 9.94e-6 && a6.hi < 9.96e-6)) nfail++;

  /* Monotone decay check on [0, 6] via certified intervals */
  { double prev_lo = iaim(pt(0.0)).hi + 1.0;
    for (i = 0; i <= 60; i++) {
      I v = iaim(pt(-0.1 * i));
      if (!(v.lo > 0.0 && v.hi < prev_lo)) dec = 0;
      prev_lo = v.lo;
    }
    printf("D1 recessive check: Ai(t) positive and decreasing on [0,6]: %s\n", dec ? "ok" : "FAIL");
    if (!dec) nfail++;
  }

  /* Certified bracket for first zero a1 of Ai(-x) */
  if (!(iaim(pt(lo)).lo > 0.0 && iaim(pt(hi)).hi < 0.0)) nfail++;
  for (i = 0; i < 60; i++) {
    double m = 0.5 * (lo + hi);
    I vm = iaim(pt(m));
    if (vm.lo > 0.0) lo = m;
    else if (vm.hi < 0.0) hi = m;
    else break;
  }
  /* Certify Ai(-x) > 0 on all of [0, lo]:
     - on [0, 2.2] by 512 interval subintervals of iaim(seg) > 0;
     - on [2.2, lo] by 64 interval subintervals showing d/dx[Ai(-x)] < 0 plus iaim(lo) > 0. */
  for (i = 0; i < 512; i++) {
    I seg = mk(2.2 * i / 512.0, 2.2 * (i + 1) / 512.0);
    if (!(iaim(seg).lo > 0.0)) neg++;
  }
  for (i = 0; i < 64; i++) {
    I seg = mk(2.2 + (lo - 2.2) * i / 64.0, 2.2 + (lo - 2.2) * (i + 1) / 64.0);
    if (i == 63) seg.hi = lo;
    if (!(iaim_d(seg).hi < 0.0)) neg++;
  }
  if (!(iaim(pt(lo)).lo > 0.0)) neg++;
  if (neg) nfail++;

  { I a1_iv = mk(lo, hi);
    I PhiAi = imul(idiv(pt(2.0), pt(3.0)), imul(a1_iv, isqrt(a1_iv)));
    I PhiFloor = isub(PhiAi, pt(EPS1));
    I J, Y, Jf, Yf, th, thf, CD, CDS;

    PhiAi_lo = PhiAi.lo;
    printf("D1 a1 in [%.15f, %.15f] (ref 2.338107410459767, positive before: %s)\n",
           a1_iv.lo, a1_iv.hi, neg ? "FAIL" : "ok");
    printf("D1 Phi_Ai in [%.12f, %.12f]\n", PhiAi.lo, PhiAi.hi);
    if (!(a1_iv.lo > 2.3381074104 && a1_iv.hi < 2.3381074105)) nfail++;

    ijy0(PhiAi, &J, &Y);
    if (!(J.lo > 0.0 && Y.lo > 0.0)) nfail++;
    th = iatan_pos(idiv(Y, J));
    CD = isub(pt(0.75), idiv(th, IV_PI));
    printf("D2 Phi_Ai: J0 in [%.9f,%.9f] Y0 in [%.9f,%.9f] C_D in [%.12f,%.12f]\n",
           J.lo, J.hi, Y.lo, Y.hi, CD.lo, CD.hi);

    ijy0(PhiFloor, &Jf, &Yf);
    if (!(Jf.lo > 0.0 && Yf.lo > 0.0)) nfail++;
    thf = iatan_pos(idiv(Yf, Jf));
    CDS = isub(pt(0.75), idiv(thf, IV_PI));
    CDS_hi = CDS.hi;
    printf("D2 floor Phi_Ai-0.03 in [%.9f,%.9f]: C_D* in [%.12f,%.12f]\n",
           PhiFloor.lo, PhiFloor.hi, CDS.lo, CDS.hi);
    printf("D2 CERTIFIED C_D* <= %.9f <= CD_TIGHT=%.4f (%s) <= CDB=%.4f (%s)\n",
           CDS.hi, CD_TIGHT, CDS.hi <= CD_TIGHT ? "ok" : "FAIL",
           CDB, CDS.hi <= CDB ? "ok" : "FAIL");
    if (!(CD.hi <= CD_TIGHT && CDS.hi <= CD_TIGHT && CDS.hi <= CDB)) nfail++;
  }
}

/* ---------------- D3 (diagnostic RK4 check, clearly labelled diagnostic) ---------------- */
#define PI_D 3.14159265358979323846
#define LN2_D 0.69314718055994530942
static double ex_d(double x) {
  int n, i; double r, s, t;
  if (x > 700) x = 700;
  if (x < -700) x = -700;
  n = (int)(x / LN2_D + (x >= 0 ? 0.5 : -0.5)); r = x - n * LN2_D; s = 1; t = 1;
  for (i = 1; i < 25; i++) { t *= r / i; s += t; }
  while (n > 0) { s *= 2; n--; } while (n < 0) { s *= 0.5; n++; }
  return s;
}
static double chs_d(double m) { double e = ex_d(m); return 0.25 * (e * e + 2 + 1 / (e * e)); }
static double gL;
static double Pf(double ch2) { return ch2 - gL; }

static void d3_diagnostic(void) {
  static const double ks[] = {0.5, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144};
  static const double m1s[] = {0, 0.05, 0.25, 0.5, 1, 2}, hs[] = {0.5, 1, 2, 3};
  int ik, im, ih, il, ncase = 0, nA = 0, nF = 0, nzA = 0, nzF = 0, fails = 0;
  double wA = -9, wF = -9, mP1 = 1e9, tol = 1e-6;
  for (ik = 0; ik < 12; ik++) for (im = 0; im < 6; im++) for (ih = 0; ih < 4; ih++) for (il = 0; il < 19; il++) {
    double mu1 = m1s[im], mu2 = mu1 + hs[ih], k = ks[ik], L, ms = mu1, dm, R = 0, Rp = 1, Phi = 0, E, Eh, em;
    long st, nst; int Z = 0, fb = il >= 4, bad = 0;
    if (k * 0.5 * (ex_d(mu2) - ex_d(-mu2)) > 400) continue;
    if (il < 4) L = chs_d(mu1) * (il == 0 ? 0 : il == 1 ? 0.5 : il == 2 ? 0.9 : 0.99);
    else if (il == 4) L = chs_d(mu1 + hs[ih] * 1e-3);
    else L = chs_d(mu1 + hs[ih] * (il - 5) / 14.0);
    gL = L; ncase++; if (fb) nF++; else nA++;
    dm = 0.004 / (k * sqnewton(chs_d(mu2))); nst = (long)((mu2 - ms) / dm) + 1; dm = (mu2 - ms) / nst;
    E = ex_d(dm); Eh = ex_d(0.5 * dm); em = ex_d(ms);
    for (st = 0; st < nst; st++) {
      double a = ms + st * dm, ea = (st % 1000) ? em : ex_d(a), emd = ea * Eh, eb = ea * E;
      double ca = 0.25 * (ea * ea + 2 + 1 / (ea * ea)), cmid = 0.25 * (emd * emd + 2 + 1 / (emd * emd)), cb = 0.25 * (eb * eb + 2 + 1 / (eb * eb));
      double qa = k * k * Pf(ca), qm = k * k * Pf(cmid), qb = k * k * Pf(cb);
      double k1 = Rp, l1 = -qa * R, k2 = Rp + 0.5 * dm * l1, l2 = -qm * (R + 0.5 * dm * k1), k3 = Rp + 0.5 * dm * l2, l3 = -qm * (R + 0.5 * dm * k2),
             k4 = Rp + dm * l3, l4 = -qb * (R + dm * k3);
      double Rn = R + dm * (k1 + 2 * k2 + 2 * k3 + k4) / 6, Rpn = Rp + dm * (l1 + 2 * l2 + 2 * l3 + l4) / 6;
      double sa = sqnewton(qa), smd = sqnewton(qm), sb = sqnewton(qb), dPhi = dm * (sa + 4 * smd + sb) / 6;
      if (R > 0 ? Rn <= 0 : (R < 0 ? Rn >= 0 : 0)) {
        double tt = R / (R - Rn), ph, v; int it;
        double c1 = sa, c2 = (-3 * sa + 4 * smd - sb), c3 = (2 * sa - 4 * smd + 2 * sb), d0 = Rp * dm, d1 = Rpn * dm;
        for (it = 0; it < 40; it++) {
          double t = tt, h00 = 2 * t * t * t - 3 * t * t + 1, h10 = t * t * t - 2 * t * t + t, h01 = -2 * t * t * t + 3 * t * t, h11 = t * t * t - t * t;
          double vv = h00 * R + h10 * d0 + h01 * Rn + h11 * d1, dv = (6 * t * t - 6 * t) * R + (3 * t * t - 4 * t + 1) * d0 + (-6 * t * t + 6 * t) * Rn + (3 * t * t - 2 * t) * d1;
          if (dv == 0) break;
          tt -= vv / dv;
          if (tt < 0) tt = 0;
          if (tt > 1) tt = 1;
        }
        ph = Phi + dm * (c1 * tt + c2 * tt * tt / 2 + c3 * tt * tt * tt / 3);
        Z++; v = Z - ph / PI_D;
        if (fb) {
          nzF++; if (v > wF) wF = v; if (v > CDS_hi + tol) bad++;
          if (Z == 1) { if (ph - PhiAi_lo < mP1) mP1 = ph - PhiAi_lo; if (ph < PhiAi_lo - EPS1) bad++; }
        } else { nzA++; if (v > wA) wA = v; if (v > 0.25 + tol) bad++; }
      }
      Phi += dPhi; R = Rn; Rp = Rpn; em = eb;
      if (ab(R) > 1e100 || ab(Rp) > 1e100) { R *= 1e-100; Rp *= 1e-100; }
    }
    if (bad) fails++;
  }
  if (fails) nfail++;
  printf("D3 (diagnostic RK4) cases=%d (allowed %d, forbidden %d) zeros=%d+%d fails=%d maxA=%.6f maxF=%.6f min(Phi1-PhiAi)=%.3e\n",
         ncase, nA, nF, nzA, nzF, fails, wA, wF, mP1);
}

int main(void) {
  init_consts();
  d1_d2_certified();
  d3_diagnostic();
  printf(nfail ? "AUDIT FAIL (%d)\n" : "AUDIT PASS (%d)\n", nfail);
  return nfail != 0;
}
