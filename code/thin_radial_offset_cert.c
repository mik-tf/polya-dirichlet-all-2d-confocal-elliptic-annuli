/* thin_radial_offset_cert.c
 * Thin-strip radial offset certificate: unified all-mu1 in [0, infinity) radial band offset
 * certificate (Lever B, radial Pruefer action) for all h <= HU = 0.18.
 *
 * Covers EVERY confocal annulus (mu1, mu1 + h) with mu1 >= 0 (including
 * the focal slit mu1 = 0 and the circular limit mu1 -> infinity), EVERY
 * k > 0, EVERY 0 < h <= HU = 0.18, and EVERY radial row a:
 *   - a > k^2 cosh^2 mu2 or N_rad = 0: offset <= 0.
 *   - p(mu1) >= L (k^2 sinh 2mu2)^(2/3) (L = 4): Lemma A (modified Pruefer tail lemma),
 *     verified here in interval arithmetic (c0), valid for all mu1 >= 0.
 *   - Band rows p(mu1) < L (k^2 sinh 2mu2)^(2/3) with N_rad >= 1:
 *     necessarily Y = k^2 sinh 2mu2 > YMIN (c1). Split by mu1 <= HU
 *     (Regime I: Weber s <= 3 and Airy s >= 3) vs mu1 > HU (Regime II:
 *     Airy only, all mu1 up to infinity). Both Airy subcases sit inside
 *     one unified Airy box (AD, AS) with 0 <= d <= min(DMAX, g),
 *     g in [0, GMAX], A in [-D, L] (c3), with A > L closed by Lemma LB
 *     plus exact unimodal peak bound (c6). Regime I Weber sits in
 *     (WD, WS) with s in [0, 3], eps in [0, EMAX], C in [-DW, CB] (c2,
 *     c5), with C > CB closed by Lemma LB (c4).
 *   - Inside run(), for both Airy and Weber, the exact identity
 *       Q(mu) - (3/4) k^2 sinh(2mu) tanh(2mu) <= (3/2) Q(mu1) - (1/2) Q(mu)
 *     guarantees rho'(x) <= 0 for all x >= x1 whenever Q(x1) >= 3 Q(mu1),
 *     so once Ql >= max(W2, 3 * p[1]) and rb <= RT < 1, sup_{x >= x1} rho
 *     equals rho(x1) <= rb and Theorem B (Lemma LB) closes the tail.
 *
 * C99, ZERO libm: only +, -, *, / in IEEE double with one-ulp outward
 * widening (up1/dn1).
 * Build: gcc -std=c99 -Wall -ffp-contract=off -frounding-math
 *        -fno-fast-math -mno-fma -O0|-O2 thin_radial_offset_cert.c -o cert
 * Usage: ./cert TARGET MAXD [1/DX=128] [RT=0.20] [MASK=15] [NP IP]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

static double up1(double x)
{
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
#define AU(a,b) up1((a) + (b))
#define AD(a,b) dn1((a) + (b))
#define MU(a,b) up1((a) * (b))
#define MD(a,b) dn1((a) * (b))
#define DU(a,b) up1((a) / (b))
#define DD(a,b) dn1((a) / (b))

static long nfail = 0;
static const double PIL = 3.141592653589793;
static double PIH;

static double sqn(double x)
{
  uint64_t u;
  double g, h;
  int i;
  memcpy(&u, &x, 8);
  u = (u >> 1) + (1023ULL << 51);
  memcpy(&g, &u, 8);
  for (i = 0; i < 80; i++) {
    h = 0.5 * (g + x / g);
    if (h == g) break;
    g = h;
  }
  return g;
}
static double sqlo(double x)
{
  double l;
  if (x <= 0.0) return 0.0;
  l = sqn(x);
  while (up1(l * l) > x) l = dn1(l);
  return l;
}
static double sqhi(double x)
{
  double u;
  if (x <= 0.0) return 0.0;
  u = sqn(x);
  while (dn1(u * u) < x) u = up1(u);
  return u;
}

static double shclo(double z)
{
  double z2, t = 1.0, s = 1.0;
  int n;
  if (z <= 0.0) return 1.0;
  z2 = MD(z, z);
  for (n = 1; n < 80; n++) {
    t = DD(MD(t, z2), (2.0 * n) * (2.0 * n + 1.0));
    s = AD(s, t);
    if (t < 1e-22) break;
  }
  return s;
}
static double shchi(double z)
{
  double z2, t = 1.0, s = 1.0;
  int n;
  if (z <= 0.0) return 1.0;
  if (z > 8.0) { nfail++; return 1e30; }
  z2 = MU(z, z);
  for (n = 1; ; n++) {
    t = DU(MU(t, z2), (2.0 * n) * (2.0 * n + 1.0));
    s = AU(s, t);
    if (t < 1e-18 && z2 <= 0.5 * (2.0 * n + 2.0) * (2.0 * n + 3.0)) break;
  }
  return AU(s, t);
}
static double chlo(double z)
{
  double z2, t = 1.0, s = 1.0;
  int n;
  if (z <= 0.0) return 1.0;
  z2 = MD(z, z);
  for (n = 1; n < 80; n++) {
    t = DD(MD(t, z2), (2.0 * n - 1.0) * (2.0 * n));
    s = AD(s, t);
    if (t < 1e-22) break;
  }
  return s;
}
static double chhi(double z)
{
  double z2, t = 1.0, s = 1.0;
  int n;
  if (z <= 0.0) return 1.0;
  if (z > 8.0) { nfail++; return 1e30; }
  z2 = MU(z, z);
  for (n = 1; ; n++) {
    t = DU(MU(t, z2), (2.0 * n - 1.0) * (2.0 * n));
    s = AU(s, t);
    if (t < 1e-18 && z2 <= 0.5 * (2.0 * n + 1.0) * (2.0 * n + 2.0)) break;
  }
  return AU(s, t);
}

static void sinpt(double x, double *lo, double *hi)
{
  long m = (long)(x / 6.283185307179586);
  double k1 = (double)(2 * m + 1);
  double rl = dn1(x - MU(k1, PIH)), rh = up1(x - MD(k1, PIL));
  double r = rl, r2 = r * r, t = r, s = r, w;
  int n;
  if (rl < -4.0 || rh > 4.0) { nfail++; *lo = -1.0; *hi = 1.0; return; }
  for (n = 1; n <= 30; n++) {
    t = -t * r2 / ((2.0 * n) * (2.0 * n + 1.0));
    s += t;
  }
  w = AU(up1(rh - rl), 1e-11);
  *lo = mx(-1.0, dn1(-s - w));
  *hi = mn(1.0, up1(-s + w));
}
static void sinr(double a, double b, double *lo, double *hi)
{
  double l1, h1, l2, h2;
  long m, m0;
  if (b - a > 3.0) { *lo = -1.0; *hi = 1.0; return; }
  sinpt(a, &l1, &h1);
  sinpt(b, &l2, &h2);
  *lo = mn(l1, l2);
  *hi = mx(h1, h2);
  m0 = (long)(a / PIL) - 1;
  if (m0 < 0) m0 = 0;
  for (m = m0; m <= m0 + 4; m++) {
    double cl = MD(m + 0.5, PIL), ch = MU(m + 0.5, PIH);
    if (ch >= a && cl <= b) {
      if (m % 2 == 0) *hi = 1.0; else *lo = -1.0;
    }
  }
}

static const double W0 = 1.5, W2 = 2.25;
static void Fb(double Ql, double Qh, double Pl, double Ph, double t1, double t2,
               double *Flo, double *Fhi, double *Ehi)
{
  double sl, sh, s2l, s2h, cl, ch, a, b, v;
  int i;
  *Flo = 1e300; *Fhi = -1e300; *Ehi = -1e300;
  if (Ql < W2) {
    double qt = mn(Qh, W2), cand[3];
    sinr(t1, t2, &sl, &sh);
    if (sl <= 0.0 && sh >= 0.0) s2l = 0.0;
    else s2l = mn(MD(sl, sl), MD(sh, sh));
    s2h = mn(1.0, mx(MU(sl, sl), MU(sh, sh)));
    cl = dn1(DD(Ql, W0) - W0);
    ch = up1(DU(qt, W0) - W0);
    *Fhi = AU(W0, (ch >= 0.0) ? MU(ch, s2h) : MU(ch, s2l));
    *Flo = AD(W0, (cl < 0.0) ? MD(cl, s2h) : MD(cl, s2l));
    cand[0] = Ql; cand[1] = qt; cand[2] = (Ql < 0.0 && qt > 0.0) ? 0.0 : Ql;
    for (i = 0; i < 3; i++) {
      double c = up1(DU(cand[i], W0) - W0);
      v = up1(AU(W0, (c >= 0.0) ? MU(c, s2h) : MU(c, s2l))
              - ((cand[i] > 0.0) ? sqlo(cand[i]) : 0.0));
      if (v > *Ehi) *Ehi = v;
    }
  }
  if (Qh >= W2) {
    double q2l = mx(Ql, W2), rh, rl;
    sinr(2.0 * t1, 2.0 * t2, &a, &b);
    rh = DU(Ph, 4.0 * q2l);
    rl = DD(Pl, MU(4.0, Qh));
    if (rl < 0.0) rl = 0.0;
    v = (b >= 0.0) ? MU(rh, b) : MU(rl, b);
    *Fhi = mx(*Fhi, AU(sqhi(Qh), v));
    *Ehi = mx(*Ehi, v);
    v = (a >= 0.0) ? MD(rl, a) : MD(rh, a);
    *Flo = mn(*Flo, AD(sqlo(q2l), v));
  }
}

static int encl(double t, double dx, double Ql, double Qh, double Pl, double Ph,
                double *Rl, double *Rh, double *Flo, double *Fhi)
{
  double Eh, a, b;
  int it;
  Fb(Ql, Qh, Pl, Ph, t, t, Flo, Fhi, &Eh);
  *Rl = t + dx * mn(0.0, *Flo) * 1.1 - 1e-12;
  *Rh = t + dx * mx(0.0, *Fhi) * 1.1 + 1e-12;
  for (it = 0; it < 60; it++) {
    Fb(Ql, Qh, Pl, Ph, *Rl, *Rh, Flo, Fhi, &Eh);
    a = AD(t, MD(dx, mn(0.0, *Flo)));
    b = AU(t, MU(dx, mx(0.0, *Fhi)));
    if (a >= *Rl && b <= *Rh) return 1;
    *Rl = mn(*Rl, a) - dx * 1e-3;
    *Rh = mx(*Rh, b) + dx * 1e-3;
  }
  return 0;
}

typedef struct { int fam; double p[8]; } Box;

/* Unified parameters for HU = 0.18, all mu1 in [0, inf), all k > 0 */
static const double HU = 0.18;
static const double YMIN = 427.0;
static const double K0 = 23.3;
static const double EMAX = 0.2072;
static const double DMAX = 0.1710;
static const double GMAX = 0.4955;
static const double SS = 3.0, CB = 4.0, LL = 4.0, DD_ = 3.0, DW = 11.0;
static double DX = 1.0 / 128.0, RT = 0.20;
static const long NMAX = 15000;

static void Qe(const Box *b, double x0, double x1,
               double *Ql, double *Qh, double *Pl, double *Ph)
{
  if (b->fam == 0) {
    double Al = b->p[0], Ah = b->p[1], gl = b->p[2], gh = b->p[3];
    double dl = b->p[4], dh = mn(b->p[5], mn(DMAX, gh));
    double z = MU(x1, dh), S = MU(x1, shchi(z)), C = chhi(z);
    double z0 = MD(x0, dl), S0 = MD(x0, shclo(z0)), C0 = chlo(z0);
    *Ql = AD(Al, MD(S0, AD(C0, MD(gl, S0))));
    *Pl = AD(MD(C0, C0), MD(MD(2.0 * gl, S0), C0));
    *Qh = AU(Ah, MU(S, AU(C, MU(gh, S))));
    *Ph = AU(AU(MU(C, C), MU(MU(2.0 * gh, S), C)), MU(MU(dh, dh), MU(S, S)));
  } else {
    double Cl = b->p[0], Ch = b->p[1], sl = b->p[2], sh = b->p[3];
    double el = b->p[4], eh = b->p[5];
    double t0 = AD(2.0 * sl, x0), t1 = AU(2.0 * sh, x1);
    *Ql = AD(Cl, MD(MD(x0, t0), MD(shclo(MD(el, x0)), shclo(MD(el, t0)))));
    *Qh = AU(Ch, MU(MU(x1, t1), MU(shchi(MU(eh, x1)), shchi(MU(eh, t1)))));
    *Pl = MD(2.0 * AD(sl, x0), shclo(MD(2.0 * el, AD(sl, x0))));
    *Ph = MU(2.0 * AU(sh, x1), shchi(MU(2.0 * eh, AU(sh, x1))));
  }
}

static double run(const Box *b)
{
  double tl = b->p[6], th = b->p[7], Phl = 0.0, off = 0.0, XW, x0 = 0.0, x1;
  long n;
  if (b->fam == 0 && b->p[4] > mn(DMAX, b->p[3])) return -1.0;
  XW = (b->fam == 1 && b->p[4] > 0.0) ? DU(HU, b->p[4]) : 1e300;
  for (n = 0; n < NMAX; n++) {
    double Ql, Qh, Pl, Ph, Flo, Fhi, Rl, Rh, dx, ntl, nth, es, u1;
    long m;
    if ((b->fam == 0 && x0 * mn(b->p[5], mn(DMAX, b->p[3])) > 7.5) ||
        (b->fam == 1 && 2.0 * b->p[5] * (b->p[3] + x0) > 7.5)) return 1e9;
    Qe(b, x0, x0, &Ql, &Qh, &Pl, &Ph);
    dx = DX;
    if (Qh > 1.0) dx = DX / sqhi(Qh);
    x1 = x0 + dx;
    if ((b->fam == 0 && x1 * mn(b->p[5], mn(DMAX, b->p[3])) > 7.5) ||
        (b->fam == 1 && 2.0 * b->p[5] * (b->p[3] + x1) > 7.5)) return 1e9;
    Qe(b, x0, x1, &Ql, &Qh, &Pl, &Ph);
    if (!encl(th, dx, Ql, Qh, Pl, Ph, &Rl, &Rh, &Flo, &Fhi)) return 1e9;
    nth = AU(th, MU(dx, Fhi));
    u1 = Rh;
    if (!encl(tl, dx, Ql, Qh, Pl, Ph, &Rl, &Rh, &Flo, &Fhi)) return 1e9;
    ntl = AD(tl, MD(dx, Flo));
    Rh = u1;
    m = (long)(Rh / PIL) + 1;
    for (; m >= 1 && MU((double)m, PIH) >= Rl; m--) {
      if (MD((double)m, PIL) <= Rh) {
        es = up1(MU((double)m, PIH) - Phl);
        if (es > off) off = es;
        break;
      }
    }
    if (Ql > 0.0) Phl = AD(Phl, MD(dx, sqlo(Ql)));
    tl = ntl; th = nth; x0 = x1;
    if (x1 >= XW) return DU(off, PIL);
    Qe(b, x1, x1, &Ql, &Qh, &Pl, &Ph);
    /* Once Ql >= W2 and Ql >= 3 * Q_hi(mu1), rho'(x) <= 0 for all x >= x1 */
    if (Ql >= W2 && Ql >= MU(3.0, b->p[1])) {
      double rb = DU(Ph, MD(4.0, MD(Ql, sqlo(Ql)))), r1, sl, sh, s2l, tv;
      r1 = DD(Pl, MU(4.0, MU(Qh, sqhi(Qh))));
      if (r1 < 0.0) r1 = 0.0;
      sinr(tl, th, &sl, &sh);
      s2l = (sl <= 0.0 && sh >= 0.0) ? 0.0 : mn(MD(sl, sl), MD(sh, sh));
      tv = up1(AU(up1(th - Phl), rb) - MD(r1, s2l));
      if (rb <= RT) return DU(mx(off, tv), PIL);
    }
  }
  return 1e9;
}

static double TARGET;
static int MAXD;
static long nbox = 0, nfb = 0, npr = 0;
static double worst;

static void solve(Box b, const int *fr, int nf, int depth)
{
  double v, best = 1e300, vl, vr;
  int k, kb = fr[0], i;
  Box L, R;
  if (b.fam == 0) {
    if (b.p[5] > b.p[3]) b.p[5] = b.p[3];
    if (b.p[4] > b.p[5]) return;
  }
  v = run(&b);
  if (v <= TARGET) {
    nbox++;
    if (v > worst) worst = v;
    return;
  }
  if (depth >= MAXD) {
    nfb++;
    if (v > worst) worst = v;
    if (npr < 5) {
      printf("FAIL fam%d %.6g %.6g %.6g %.6g %.6g %.6g v=%.4g\n", b.fam,
             b.p[0], b.p[1], b.p[2], b.p[3], b.p[4], b.p[5], v);
      fflush(stdout);
      npr++;
    }
    return;
  }
  for (i = 0; i < nf; i++) {
    double m;
    k = fr[i];
    m = 0.5 * (b.p[2 * k] + b.p[2 * k + 1]);
    L = b; R = b;
    L.p[2 * k + 1] = m; R.p[2 * k] = m;
    vl = run(&L); vr = run(&R);
    if (mx(vl, vr) < best) { best = mx(vl, vr); kb = k; }
  }
  if (best >= 1e8) kb = fr[depth % nf];
  {
    double m = 0.5 * (b.p[2 * kb] + b.p[2 * kb + 1]);
    L = b; R = b;
    L.p[2 * kb + 1] = m; R.p[2 * kb] = m;
  }
  solve(L, fr, nf, depth + 1);
  solve(R, fr, nf, depth + 1);
}

static double atanhi(double z)
{
  double w = DU(z, AD(1.0, sqlo(AD(1.0, MD(z, z)))));
  double w2 = MU(w, w), w3 = MD(MD(w, w), w), w5 = MU(MU(w2, w2), w);
  return MU(2.0, AU(up1(w - DD(w3, 3.0)), DU(w5, 5.0)));
}

static int FM = 15, NP = 1, IP = 0;
static void cut(Box *b)
{
  double lo = b->p[0], hi = b->p[1], w = hi - lo;
  if (NP <= 1) return;
  b->p[0] = (IP == 0) ? lo : lo + (w * (double)IP) / (double)NP;
  b->p[1] = (IP + 1 >= NP) ? hi : lo + (w * (double)(IP + 1)) / (double)NP;
  printf("piece %d of %d: first range [%.17g,%.17g]\n", IP, NP, b->p[0], b->p[1]);
}

/* Lemma A (modified Pruefer tail lemma) upper bound tauA for L = 4, h <= HU, all mu1 >= 0 */
static double check_lemmaA(double L, double hu)
{
  double L32 = MD(L, sqlo(L));
  double u = DU(1.0, L32);
  double eps = DU(u, 4.0);
  double r1 = DU(1.0, dn1(1.0 - eps)), r2 = MU(r1, r1);
  double v = MU(AU(1.0, DU(MU(4.0, MU(hu, hu)), 3.0)), u);
  double A = AU(DU(v, 4.0), DU(u, 6.0));
  double I = AU(AU(MU(A, r1), MU(DU(u, 12.0), r2)),
                AU(MU(MU(eps, A), r2), MU(DU(u, 12.0), r1)));
  double EA = AU(MU(eps, r1), DU(I, 2.0));
  if (!(eps < 1.0)) nfail++;
  return DU(EA, PIL);
}

int main(int argc, char **argv)
{
  double sh4h, ch2h, th2h, shh, rhs, lhs, x2l, rpk1, rpk2, tw_rho, ta_rho;
  double tauA, TW, TA, th0, res[4], t;
  int ok = 1, i;
  static const int frAD[3] = {0, 1, 2}, frAS[3] = {1, 2, 3};
  static const int frWD[3] = {0, 1, 2}, frWS[3] = {1, 2, 3};
  Box b;
  if (argc < 3) {
    printf("usage: cert TARGET MAXD [1/DX=128] [RT=0.20] [MASK=15] [NP IP]\n");
    return 2;
  }
  TARGET = atof(argv[1]);
  MAXD = atoi(argv[2]);
  if (argc > 3) DX = 1.0 / atof(argv[3]);
  if (argc > 4) RT = atof(argv[4]);
  if (argc > 5) FM = atoi(argv[5]);
  if (argc > 7) { NP = atoi(argv[6]); IP = atoi(argv[7]); }
  PIH = up1(PIL);
  if (!(RT < 1.0)) ok = 0;

  /* c0: Lemma A (modified Pruefer tail lemma), all mu1 >= 0, all k > 0, h <= HU */
  tauA = check_lemmaA(LL, HU);
  printf("c0 LemmaA tauA<=%.9f (L=%.1f HU=%.2f)\n", tauA, LL, HU);

  /* c1: N_rad >= 1 on band B => Y = k^2 sinh(2mu2) > YMIN */
  /* Verify L * YMIN^(2/3) + sinh(HU) * YMIN <= (pi / HU)^2
     using YMIN^2 <= (y23)^3 with y23 = 56.71 (56.71^3 = 182380 > 427^2 = 182329) */
  shh = MU(HU, shchi(HU));
  {
    double y23 = 56.71;
    ok &= (MD(MD(y23, y23), y23) >= MU(YMIN, YMIN));
    lhs = AU(MU(LL, y23), MU(shh, YMIN));
    rhs = MD(DD(PIL, HU), DD(PIL, HU));
    ok &= (lhs <= rhs);
    printf("c1 YMIN=%.1f lhs=%.6f <= (pi/HU)^2=%.6f\n", YMIN, lhs, rhs);
  }

  /* c2: Regime I (mu1 <= HU => 2mu2 <= 4HU): K0^2 sinh(4HU) <= YMIN, EMAX^2 K0 >= 1 */
  sh4h = shchi(MU(4.0, HU));
  {
    double s4 = MU(MU(4.0, HU), sh4h);
    double k02s4 = MU(MU(K0, K0), s4);
    double em2k0 = MD(MD(EMAX, EMAX), K0);
    ok &= (k02s4 <= YMIN) && (em2k0 >= 1.0);
    printf("c2 K0^2*sinh(4HU)=%.6f<=%.1f EMAX^2*K0=%.9f>=1\n", k02s4, YMIN, em2k0);
  }

  /* c3: Airy bounds covering BOTH Regime I-A (s>=3, mu1<=HU) and Regime II (mu1>HU) */
  ch2h = chhi(MU(2.0, HU));
  x2l = DD(YMIN, MU(2.0, ch2h)); /* lower bound on k^2 sinh(2mu1) in Regime II */
  th2h = DD(MD(MD(2.0, HU), shclo(MD(2.0, HU))), ch2h); /* lower bound on tanh(2HU) */
  {
    /* Regime I-A: d^3 <= 1/(2 S* K0^1.5), g <= (2 S*)^(-4/3) + D_I * (2HU)/3 */
    double d1_3 = MD(MD(MD(DMAX, DMAX), DMAX), MD(2.0 * SS, MD(K0, sqlo(K0))));
    double d2_3 = MD(MD(MD(DMAX, DMAX), DMAX), x2l);
    double gm1 = 0.0918;
    double gm1_ok = MD(MD(MD(gm1, gm1), gm1),
                       MD(MD(2.0 * SS, 2.0 * SS), MD(2.0 * SS, 2.0 * SS)));
    double g1_hi = AU(gm1, DU(MU(DMAX, MU(2.0, HU)), 3.0));
    double g2_hi = DU(DMAX, th2h);
    ok &= (d1_3 >= 1.0) && (d2_3 >= 1.0) && (gm1_ok >= 1.0);
    ok &= (g1_hi <= GMAX) && (g2_hi <= GMAX);
    printf("c3 d1^3=%.6f d2^3=%.6f g1=%.6f g2=%.6f <= GMAX=%.4f\n",
           d1_3, d2_3, g1_hi, g2_hi, GMAX);
  }

  /* c4: Weber C > CB tail via Lemma LB: rho <= (shc(4HU)/2)*(SS/CB^1.5 + 2/(3 sqrt3 CB)) */
  {
    double t1 = DU(SS, MD(CB, sqlo(CB)));
    double t2 = DU(2.0, MD(3.0, MD(sqlo(3.0), CB)));
    tw_rho = MU(DU(sh4h, 2.0), AU(t1, t2));
    TW = DU(tw_rho, PIL);
    ok &= (tw_rho < 1.0);
    printf("c4 TW_rho=%.9f (<1) TW=%.9f\n", tw_rho, TW);
  }

  /* c5: Weber/Airy overlap DW^3 >= D^3 (2 S* sinhc(4HU))^2 */
  {
    double rhs5 = MU(2.0 * SS, sh4h);
    rhs5 = MU(MU(MU(DD_, DD_), DD_), MU(rhs5, rhs5));
    ok &= (MD(MD(DW, DW), DW) >= rhs5);
    printf("c5 DW^3=%.1f >= %.6f\n", MD(MD(DW, DW), DW), rhs5);
  }

  /* c6: Airy A > L tail via Lemma LB + exact unimodal peak bound */
  {
    double rho0 = DU(1.0, MD(4.0, MD(LL, sqlo(LL))));
    /* Regime I-A peak: 2/(3 sqrt 3 * 4 S*^2) * (2HU / tanh(2HU))^(3/2) */
    double rat = DU(MU(2.0, HU), th2h);
    rpk1 = MU(DU(2.0, MD(12.0, MD(sqlo(3.0), MD(SS, SS)))), MU(rat, sqhi(rat)));
    /* Regime II peak: 2/(3 sqrt 3 * sqrt(x2l) * tanh(2HU)^(3/2)) */
    rpk2 = DU(2.0, MD(MD(3.0, sqlo(3.0)), MD(sqlo(x2l), MD(th2h, sqlo(th2h)))));
    ta_rho = mx(rho0, mx(rpk1, rpk2));
    TA = DU(ta_rho, PIL);
    ok &= (ta_rho < 1.0);
    printf("c6 rho0=%.6f rpk1=%.6f rpk2=%.6f (<1) TA=%.9f\n", rho0, rpk1, rpk2, TA);
  }

  /* AD */
  worst = 0.0;
  b.fam = 0; b.p[0] = -DD_; b.p[1] = LL; b.p[2] = 0.0; b.p[3] = GMAX;
  b.p[4] = 0.0; b.p[5] = DMAX; b.p[6] = 0.0; b.p[7] = 0.0;
  if (FM & 1) { Box bp = b; cut(&bp); solve(bp, frAD, 3, 0); }
  res[0] = worst;
  printf("family AD done worst=%.9f boxes=%ld fail=%ld\n", worst, nbox, nfb);
  fflush(stdout);

  /* AS */
  worst = 0.0;
  b.p[1] = -DD_; th0 = atanhi(DU(W0, sqlo(DD_))); b.p[7] = th0;
  if (FM & 2) { Box bp = b; cut(&bp); solve(bp, frAS, 3, 0); }
  res[1] = worst;
  printf("family AS done worst=%.9f boxes=%ld fail=%ld\n", worst, nbox, nfb);
  fflush(stdout);

  /* WD */
  worst = 0.0;
  b.fam = 1; b.p[0] = -DW; b.p[1] = CB; b.p[2] = 0.0; b.p[3] = SS;
  b.p[4] = 0.0; b.p[5] = EMAX; b.p[6] = 0.0; b.p[7] = 0.0;
  if (FM & 4) { Box bp = b; cut(&bp); solve(bp, frWD, 3, 0); }
  res[2] = worst;
  printf("family WD done worst=%.9f boxes=%ld fail=%ld\n", worst, nbox, nfb);
  fflush(stdout);

  /* WS */
  worst = 0.0;
  b.p[1] = -DW; th0 = atanhi(DU(W0, sqlo(DW))); b.p[7] = th0;
  if (FM & 8) { Box bp = b; cut(&bp); solve(bp, frWS, 3, 0); }
  res[3] = worst;
  printf("family WS done worst=%.9f boxes=%ld fail=%ld\n", worst, nbox, nfb);
  fflush(stdout);

  t = mx(tauA, mx(TW, TA));
  for (i = 0; i < 4; i++) t = mx(t, res[i]);
  printf("mask=%d AD=%.9f AS=%.9f WD=%.9f WS=%.9f\n",
         FM, res[0], res[1], res[2], res[3]);
  printf("boxes=%ld failboxes=%ld nfail=%ld checks=%s\n",
         nbox, nfb, nfail, ok ? "OK" : "BAD");
  printf("tauU<=%.9f %s\n", t,
         (nfb == 0 && nfail == 0 && ok)
           ? (FM == 15 ? "CERTIFIED" : "CERTIFIED for mask")
           : "NOT CERTIFIED");
  return (nfb == 0 && nfail == 0 && ok) ? 0 : 1;
}
