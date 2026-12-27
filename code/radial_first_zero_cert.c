/* First-zero floor Sturm comparison certificate: computer-assisted Sturm comparison proof of the first-zero floor
   Phi_1 >= TH for the odd solution of R'' + k^2 (sinh^2 mu - sinh^2 mu_t) R = 0,
   R(0) = 0, R'(0) = 1, for ALL k > 0 and mu_t >= 0.
   Zero libm: every elementary function is an interval enclosure built from + - * /
   with round to nearest followed by a one-ulp outward step.
   Build: gcc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma
   Usage: prog cover | prog probe | prog run TH_micro slice nslices                       */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef struct { double lo, hi; } I;

static double nup(double x){ uint64_t u; if (x != x) { printf("NaN\n"); exit(2); }
  if (x == 0) return 4.9406564584124654e-324;
  if (x > 1.7e308 || x < -1.7e308) { printf("overflow\n"); exit(2); }
  memcpy(&u, &x, 8); if (x > 0) u++; else u--; memcpy(&x, &u, 8); return x; }
static double ndn(double x){ return -nup(-x); }
static double dmin(double a, double b){ return a < b ? a : b; }
static double dmax(double a, double b){ return a > b ? a : b; }
static double dabs(double a){ return a < 0 ? -a : a; }
static I pt(double x){ I r; r.lo = x; r.hi = x; return r; }
static I mk(double a, double b){ I r; r.lo = a; r.hi = b; return r; }
static I iadd(I a, I b){ return mk(ndn(a.lo + b.lo), nup(a.hi + b.hi)); }
static I isub(I a, I b){ return mk(ndn(a.lo - b.hi), nup(a.hi - b.lo)); }
static I imul(I a, I b){ double p1 = a.lo*b.lo, p2 = a.lo*b.hi, p3 = a.hi*b.lo, p4 = a.hi*b.hi;
  return mk(ndn(dmin(dmin(p1, p2), dmin(p3, p4))), nup(dmax(dmax(p1, p2), dmax(p3, p4)))); }
static I isq(I a){ if (a.lo >= 0) return mk(ndn(a.lo*a.lo), nup(a.hi*a.hi));
  if (a.hi <= 0) return mk(ndn(a.hi*a.hi), nup(a.lo*a.lo));
  { double m = dmax(-a.lo, a.hi); return mk(0, nup(m*m)); } }
static I idiv(I a, I b){ double p1, p2, p3, p4;
  if (!(b.lo > 0 || b.hi < 0)) { printf("div0\n"); exit(2); }
  p1 = a.lo/b.lo; p2 = a.lo/b.hi; p3 = a.hi/b.lo; p4 = a.hi/b.hi;
  return mk(ndn(dmin(dmin(p1, p2), dmin(p3, p4))), nup(dmax(dmax(p1, p2), dmax(p3, p4)))); }

/* exp enclosure at a point: scaling and squaring of a Taylor polynomial with remainder */
static I exp_pt(double x){ I s, t, y; int m = 0, n; double r = x;
  if (x < 0) return idiv(pt(1), exp_pt(-x));
  if (x > 700) { printf("exp range\n"); exit(2); }
  while (r > 0.0625) { r *= 0.5; m++; }            /* exact */
  y = pt(r); s = pt(1); t = pt(1);
  for (n = 1; n <= 13; n++) { t = idiv(imul(t, y), pt((double)n)); s = iadd(s, t); }
  s.hi = nup(s.hi + 1e-24);                         /* remainder <= 2 r^14/14! < 1e-27 */
  for (n = 0; n < m; n++) s = isq(s);
  return s; }
static I iexp(I x){ return mk(exp_pt(x.lo).lo, exp_pt(x.hi).hi); }

/* shc(y) = sinh(y)/y, even, increasing in |y| */
static I shc_pt(double a){ int n; I y2, s, t, e, f;
  if (a <= 1.0) { y2 = isq(pt(a)); s = pt(1); t = pt(1);
    for (n = 1; n <= 10; n++) { t = idiv(imul(t, y2), pt((double)((2*n)*(2*n + 1)))); s = iadd(s, t); }
    s.hi = nup(s.hi + 1e-22); return s; }           /* remainder <= 2/23! < 1e-22 */
  e = exp_pt(a); f = idiv(pt(1), e); return idiv(isub(e, f), pt(2*a)); }
static I ishc(I y){ double a, b;
  a = y.lo >= 0 ? y.lo : (y.hi <= 0 ? -y.hi : 0); b = dmax(dabs(y.lo), dabs(y.hi));
  return mk(shc_pt(a).lo, shc_pt(b).hi); }
static I icosh_pt(double a){ I e = exp_pt(a); return idiv(iadd(e, idiv(pt(1), e)), pt(2)); }
static I isinh_pt(double a){ return imul(pt(a), shc_pt(dabs(a))); }

/* lower bound of sqrt(x) for x >= 0 */
static double sqrt_lo(double x){ double y; int i; uint64_t u; if (x <= 0) return 0;
  memcpy(&u, &x, 8); u = (u >> 1) + ((uint64_t)511 << 52); memcpy(&y, &u, 8);
  for (i = 0; i < 80; i++) y = 0.5*(y + x/y);
  while (isq(pt(y)).hi > x) y = ndn(y);
  return y; }

/* ---------------- charts ---------------- */
enum { AIRY = 0, WEBER = 1, EXPC = 2, TAIL = 3 };
static const char *cname[4] = { "airy", "weber", "exp", "exptail" };
#define S0 3.0            /* Airy chart Riccati start s0 = -S0, valid since S = mu_t/h >= S_A >= 3 */
#define HA 0.203125       /* 13/64 */
#define GA 0.375          /* >= HA + 1/(2 S_A) */
#define SW 0.25           /* Weber sigma = k^(-1/2) <= 1/4, i.e. k >= k_m = 16 */
#define BW 8.0            /* Weber b = k sinh^2 mu_t <= 8 */
#define CX 64.0           /* exp chart c = k^2 sinh^2 mu_t <= 64 */
#define UX 2.125          /* exp chart u0 = log(k/2) <= 17/8, i.e. k <= 2 e^(17/8) */
#define UT (-6.0)         /* tail box u0 <= -6 */
#ifndef WA
#define WA 512
#endif
static const double WSTEP[4] = { 1.0/WA, 1.0/1024, 1.0/2048, 1.0/2048 };   /* Airy step 1/WA, WA = 512 or 1024 */
static long ncell_total = 0;

/* exact constant-potential transfer over one cell of width w with potential Q (upper bound) */
static void step(I *R, I *Rp, double Q, double w){ double z = -Q*w*w; int n; I Z, C, S, tc, ts, Rn, Rpn;
  if (z > 0.01 || z < -0.01) { printf("cell too wide z=%g\n", z); exit(2); }
  Z = pt(z); C = pt(1); S = pt(1); tc = pt(1); ts = pt(1);
  for (n = 1; n <= 6; n++) { tc = idiv(imul(tc, Z), pt((double)((2*n - 1)*(2*n))));
    ts = idiv(imul(ts, Z), pt((double)((2*n)*(2*n + 1)))); C = iadd(C, tc); S = iadd(S, ts); }
  C = mk(ndn(C.lo - 1e-24), nup(C.hi + 1e-24)); S = mk(ndn(S.lo - 1e-24), nup(S.hi + 1e-24));
  S = imul(S, pt(w));
  Rn = iadd(imul(C, *R), imul(S, *Rp));
  Rpn = iadd(imul(imul(pt(-Q), S), *R), imul(C, *Rp));
  *R = Rn; *Rp = Rpn; ncell_total++; }

/* returns a rigorous lower bound of Phi_1 over the parameter box, or -1 if invalid */
static double run(int ch, double p0, double p1, double q0, double q1){
  double w = WSTEP[ch], s, sa, sb, phi_from, zmin, eps0 = 0, eps1 = 0, Q, lo, blo, bhi, m;
  I R, Rp, phi = pt(0), V, Ea, Fa, Eb, Fb, Ew, Fw; long j, jmax;
  if (ch == AIRY) { s = -S0; phi_from = 0; zmin = -S0; R = pt(1);
    V = iadd(imul(pt(-S0), ishc(pt(-2*S0*p0))), imul(imul(pt(q1), pt(S0*S0)), isq(ishc(imul(pt(S0), pt(p1))))));
    Rp = pt(sqrt_lo(dmax(0, -V.hi))); jmax = (long)(12/w); }
  else if (ch == WEBER) { s = 0; phi_from = 0; zmin = 0; R = pt(0); Rp = pt(1); jmax = (long)(12/w); }
  else if (ch == EXPC) { s = p0; phi_from = p1; zmin = p1; R = pt(0); Rp = pt(1);
    eps0 = exp_pt(2*p0).lo; eps1 = exp_pt(2*p1).hi; jmax = (long)(10/w); }
  else { I x = exp_pt(UT), x2 = isq(x), r;
    s = UT; phi_from = UT; zmin = UT; eps0 = 0; eps1 = exp_pt(2*UT).hi; R = pt(1);
    r = idiv(imul(x2, pt(0.5)), isub(pt(1), imul(x2, pt(0.25))));   /* x J_{nu+1}/J_nu <= x^2/(2(1-x^2/4)) */
    Rp = pt(ndn(sqrt_lo(q0) - r.hi));   /* r(U) >= x J_nu'(x)/J_nu(x) = nu - x J_{nu+1}/J_nu, nu = sqrt(c) >= sqrt(c0) */ jmax = (long)(10/w); }
  Ea = exp_pt(s); Fa = exp_pt(-s); Ew = exp_pt(w); Fw = exp_pt(-w);
  for (j = 0; j < jmax; j++) { sa = s + j*w; sb = sa + w;   /* exact dyadic grid */
    if (ch == AIRY) {
      if (sb <= 0) V = iadd(imul(pt(sb), ishc(pt(2*p0*sb))), imul(imul(pt(q1), isq(pt(sa))), isq(ishc(imul(pt(p1), pt(sa))))));
      else V = iadd(imul(pt(sb), ishc(imul(pt(2*p1), pt(sb)))), imul(imul(pt(q1), isq(pt(sb))), isq(ishc(imul(pt(p1), pt(sb))))));
      Q = V.hi;
      lo = sa >= 0 ? iadd(imul(pt(sa), ishc(pt(2*p0*sa))), imul(imul(pt(q0), isq(pt(sa))), isq(ishc(pt(p0*sa))))).lo : -1; }
    else if (ch == WEBER) {
      Q = isub(imul(isq(pt(sb)), isq(ishc(imul(pt(p1), pt(sb))))), pt(q0)).hi;
      lo = isub(imul(isq(pt(sa)), isq(ishc(imul(pt(p0), pt(sa))))), pt(q1)).lo; }
    else { Eb = imul(Ea, Ew); Fb = imul(Fa, Fw);
      blo = isub(Ea, imul(pt(eps1), Fa)).lo; bhi = isub(Eb, imul(pt(eps0), Fb)).hi;
      m = dmax(dabs(blo), dabs(bhi)); Q = isub(isq(pt(m)), pt(q0)).hi;
      lo = sa >= phi_from ? isub(isq(pt(dmax(0, blo))), pt(q1)).lo : -1;
      Ea = Eb; Fa = Fb; }
    step(&R, &Rp, Q, w);
    if (R.lo <= 0) { if (sa <= zmin) return -1; return phi.lo; }
    if (sa >= phi_from && lo > 0) phi = iadd(phi, imul(pt(w), pt(sqrt_lo(lo))));
    if (R.hi > 1e200) { R = imul(R, pt(1e-200)); Rp = imul(Rp, pt(1e-200)); } }
  return phi.lo; }   /* no zero found within range: z > end, Phi >= partial sum */

/* ---------------- adaptive bisection ---------------- */
static double TH; static long nleaf[4], nrun[4], nfail[4], nskip[4]; static int maxdep[4];
static double minphi[4], minbox[4][4];
static double RUN(int ch, double p0, double p1, double q0, double q1){ nrun[ch]++; return run(ch, p0, p1, q0, q1); }
static void solve(int ch, double p0, double p1, double q0, double q1, int dep, double known){
  double r = known, a, b, pm, qm; int can0 = (ch != TAIL), d;
  if (ch == AIRY) { double y = nup(6.0*p1);   /* g = h coth(2hS), S >= 3: h <= g <= h coth(6h) = cosh(y)/(6 shc(y)), y = 6h, increasing in h */
    double gmax = idiv(icosh_pt(y), imul(pt(6), shc_pt(y))).hi;
    if (q1 < p0 || q0 > gmax) { nskip[ch]++; return; } }
  if (r < -2) r = RUN(ch, p0, p1, q0, q1);
  if (r >= TH) { nleaf[ch]++; if (dep > maxdep[ch]) maxdep[ch] = dep;
    if (r < minphi[ch]) { minphi[ch] = r; minbox[ch][0] = p0; minbox[ch][1] = p1; minbox[ch][2] = q0; minbox[ch][3] = q1; } return; }
  if (dep >= 40) { nfail[ch]++; printf("FAIL %s [%a,%a]x[%a,%a] phi=%.9f\n", cname[ch], p0, p1, q0, q1, r); return; }
  pm = 0.5*(p0 + p1); qm = 0.5*(q0 + q1);
  if (!can0) d = 1;
  else { a = RUN(ch, p0, pm, q0, q1); b = RUN(ch, p0, p1, q0, qm);
    if (a >= b) { solve(ch, p0, pm, q0, q1, dep + 1, a); solve(ch, pm, p1, q0, q1, dep + 1, -9); return; }
    solve(ch, p0, p1, q0, qm, dep + 1, b); solve(ch, p0, p1, qm, q1, dep + 1, -9); return; }
  (void)d; solve(ch, p0, p1, q0, qm, dep + 1, -9); solve(ch, p0, p1, qm, q1, dep + 1, -9); }

static int cover(void){ int ok = 1; I km = pt(1/(SW*SW)), t, sm1, sm0;
  double m1 = 15.0/32, m0 = 0.5;
  /* exp chart reaches k_x = 2 e^UX >= k_m */
  t = imul(imul(exp_pt(UX), pt(2)), pt(SW*SW)); printf("kx/km lo %.12f\n", t.lo); ok &= t.lo >= 1;
  /* Airy h bound, set B (c > CX): h^-3 >= 2c */
  t = imul(imul(isq(pt(HA)), pt(HA)), pt(2*CX)); printf("HA^3 2CX lo %.12f\n", t.lo); ok &= t.lo >= 1;
  /* set A (k >= km, b > BW): h^-3 >= 2 k^1.5 b^0.5, squared */
  t = imul(imul(isq(imul(isq(pt(HA)), pt(HA))), pt(4*BW)), imul(isq(km), km)); printf("HA^6 4km^3 BW lo %.12f\n", t.lo); ok &= t.lo >= 1;
  /* S >= 3, set B: sinh(m1) <= sqrt(CX)/km, S^3 >= 2 c mu_t^2 >= 2 CX m1^2 */
  sm1 = isinh_pt(m1); t = imul(sm1, km); printf("km sinh m1 hi %.12f (<= 8)\n", t.hi); ok &= t.hi <= 8;
  t = imul(pt(2*CX), isq(pt(m1))); printf("2CX m1^2 lo %.12f (>= 27)\n", t.lo); ok &= t.lo >= S0*S0*S0;
  /* set A, mu_t >= m0: S^6 <= 4 m0^6 km^3 BW */
  t = imul(imul(pt(4*BW), isq(imul(isq(pt(m0)), pt(m0)))), imul(isq(km), km)); printf("4m0^6km^3BW lo %.6f (>= 729)\n", t.lo); ok &= t.lo >= 729;
  /* set A, mu_t < m0: S^3 >= 2 b^2 (mu/sinh mu)^3 >= 2 BW^2 (m0/sinh m0)^3 */
  sm0 = isinh_pt(m0); t = isub(imul(pt(2*BW*BW), imul(isq(pt(m0)), pt(m0))), imul(pt(27), imul(isq(sm0), sm0)));
  printf("2BW^2m0^3-27sinh^3 lo %.9f\n", t.lo); ok &= t.lo > 0;
  printf("cosh check %.15f\n", icosh_pt(1).lo);
  printf("COVER %s\n", ok ? "OK" : "FAILED"); return ok; }

int main(int argc, char **argv){ int ch, sl, ns; long i = 0, ia, ib;
  if (argc >= 2 && !strcmp(argv[1], "cover")) return cover() ? 0 : 1;
  if (argc >= 2 && !strcmp(argv[1], "probe")) {
    printf("airy h0g0 %.9f\n", run(AIRY, 0, 0, 0, 0));
    printf("weber s0b0 %.9f\n", run(WEBER, 0, 0, 0, 0));
    printf("weber s0b8 %.9f\n", run(WEBER, 0, 0, 8, 8));
    printf("exptail c0 %.9f\n", run(TAIL, 0, 0, 0, 0));
    printf("exptail c64 %.9f\n", run(TAIL, 0, 0, 64, 64));
    printf("exp u2 c4 %.9f\n", run(EXPC, 2, 2, 4, 4));
    printf("exp u-6 c0 %.9f\n", run(EXPC, -6, -6, 0, 0)); return 0; }
  if (argc < 5) { printf("usage\n"); return 1; }
  TH = atol(argv[2])*1e-6; sl = atoi(argv[3]); ns = atoi(argv[4]);
  for (ch = 0; ch < 4; ch++) minphi[ch] = 1e9;
  for (ia = 0; ia < 13; ia++) for (ib = 0; ib < 24; ib++, i++) if (i % ns == sl) solve(AIRY, ia/64.0, (ia + 1)/64.0, ib/64.0, (ib + 1)/64.0, 0, -9);
  for (ia = 0; ia < 8; ia++) for (ib = 0; ib < 32; ib++, i++) if (i % ns == sl) solve(WEBER, ia/32.0, (ia + 1)/32.0, ib/4.0, (ib + 1)/4.0, 0, -9);
  for (ia = 0; ia < 65; ia++) for (ib = 0; ib < 64; ib++, i++) if (i % ns == sl) solve(EXPC, UT + ia/8.0, UT + (ia + 1)/8.0, (double)ib, ib + 1.0, 0, -9);
  for (ib = 0; ib < 64; ib++, i++) if (i % ns == sl) solve(TAIL, UT, UT, (double)ib, ib + 1.0, 0, -9);
  { long tot_fail = 0;
    for (ch = 0; ch < 4; ch++) {
      tot_fail += nfail[ch];
      printf("%s leaves %ld runs %ld skip %ld fail %ld maxdep %d minphi %.9f at [%a,%a]x[%a,%a]\n", cname[ch], nleaf[ch], nrun[ch], nskip[ch], nfail[ch], maxdep[ch], minphi[ch], minbox[ch][0], minbox[ch][1], minbox[ch][2], minbox[ch][3]);
    }
    printf("cells %ld\n", ncell_total);
    return tot_fail ? 1 : 0; } }
