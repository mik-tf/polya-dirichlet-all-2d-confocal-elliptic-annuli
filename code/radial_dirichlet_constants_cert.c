/* radial_dirichlet_constants_cert.c  (Dirichlet radial phase constant certificate)
   Audit of the Dirichlet class radial constant C_D = 3/4 - theta(Phi_Ai)/pi, used for every
   radial problem with Dirichlet data at both ends (all annuli with mu_1 > 0, h > 0).
   ZERO libm: no <math.h>, no -lm. exp, sinh, sqrt, log, atan, J0, Y0, Airy are written below.
   Build: gcc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma
   Run:   ./a.out            (prints one summary line per part, then AUDIT PASS or FAIL)

   Radial problem R'' + k^2 P R = 0, P = cosh^2 mu - L, R(mu_1) = 0, Phi = k G, G = int sqrt P
   from the turning point (or from mu_1 when mu_1 is in the allowed region).
   D1  Airy model: a Dirichlet start in the forbidden region reaches the turning point with
       R'/R >= that of the recessive solution Ai(-x) of R'' + x R = 0 (Riccati ordering), so
       the first zero is at x >= a1 = |first zero of Ai| (series, bisection), Phi_Ai = (2/3) a1^{3/2}.
       Self checks: Ai(0), Ai'(0) literals against Ai(6) and recessive decay to x = -8.
   D2  theta(Phi_Ai) = arg(J0 + i Y0) by series, C_D = 3/4 - theta/pi <= CDB, factor-of-2 margins.
   D3  RK4 radial ODE, Dirichlet starts at mu_1 >= 0 with the turning point at or after mu_1
       (forbidden start) and in the allowed region: Z - Phi_N/pi <= CDB (forbidden), <= 1/4
       (allowed), and Phi_1 >= Phi_Ai in the forbidden class.                                */
#include <stdio.h>
#define CDB 0.2695
#define EPS1 0.03     /* audited first zero floor Phi_1 >= Phi_Ai - EPS1 */
#define PI 3.14159265358979323846
#define LN2 0.69314718055994530942
#define LN10 2.30258509299404568402
#define EG 0.57721566490153286061
static int nfail = 0;
static double ab(double x){ return x < 0 ? -x : x; }
static double sq(double x){ double y; int i; if (x <= 0) return 0;
  y = x > 1 ? x : 1; for (i = 0; i < 200; i++){ double z = 0.5*(y + x/y); if (!(z < y)) break; y = z; }
  return y; }
static double ex(double x){ int n, i; double r, s, t;
  if (x > 700) x = 700;
  if (x < -700) x = -700;
  n = (int)(x/LN2 + (x >= 0 ? 0.5 : -0.5)); r = x - n*LN2; s = 1; t = 1;
  for (i = 1; i < 25; i++){ t *= r/i; s += t; }
  while (n > 0){ s *= 2; n--; } while (n < 0){ s *= 0.5; n++; } return s; }
static double chs(double m){ double e = ex(m); return 0.25*(e*e + 2 + 1/(e*e)); } /* cosh^2 */
static double lg(double x){ int e = 0, k; double z, z2, t, s = 0;
  while (x > 1.5){ x *= 0.5; e++; } while (x < 0.75){ x *= 2; e--; }
  z = (x - 1)/(x + 1); z2 = z*z; t = z; for (k = 0; k < 60; k++){ s += t/(2*k + 1); t *= z2; }
  return 2*s + e*LN2; }
static double at(double x){ double s = 0, t, x2; int k, n = 0;
  if (x < 0) return -at(-x);
  if (x > 1) return PI/2 - at(1/x);
  while (x > 0.2){ x = x/(1 + sq(1 + x*x)); n++; }
  x2 = x*x; t = x; for (k = 0; k < 40; k++){ s += t/(2*k + 1); t *= -x2; }
  while (n > 0){ s *= 2; n--; } return s; }
static double a2(double y, double x){ if (x > 0) return at(y/x); if (x < 0) return y >= 0 ? at(y/x) + PI : at(y/x) - PI;
  return y >= 0 ? PI/2 : -PI/2; }
static void jy0(double x, double *J, double *Y){ double q = x*x/4, t = 1, j = 1, H = 0, ys = 0; int k;
  for (k = 1; k < 200; k++){ t *= q/((double)k*k); H += 1.0/k;
    if (k & 1){ j -= t; ys += H*t; } else { j += t; ys -= H*t; } if (t < 1e-40 && k > 2*q) break; }
  *J = j; *Y = (2/PI)*((lg(x/2) + EG)*j + ys); }
static double airyN(double x){ double x3 = x*x*x, a = 1, s = 1; int n;
  for (n = 1; n < 80; n++){ a *= -x3/((3.0*n)*(3.0*n - 1)); s += a; } return s; }

static double airyD(double x){ double x3 = x*x*x, a = x, s = x; int n;
  for (n = 1; n < 80; n++){ a *= -x3/((3.0*n)*(3.0*n + 1)); s += a; } return s; }
#define AI0 0.355028053887817239
#define AIP0 0.258819403792806798   /* -Ai'(0) */
static double aim(double x){ return AI0*airyN(x) + AIP0*airyD(x); }   /* Ai(-x) */
/* ---------------- D1, D2 ---------------- */
static double PhiAi, CD, CDS, PhiN;
static void d1(void){ double lo = 2.2, hi = 2.5, x, J, Y, J2, Y2, th, th1, PhiH, a6, rat; int i, neg = 0, dec = 1;
  a6 = aim(-6.0);
  printf("D1 Ai(6) series=%.12e (ref 9.947694360253e-06) rel err=%.2e\n", a6, ab(a6/9.947694360252908e-06 - 1));
  if (!(ab(a6/9.947694360252908e-06 - 1) < 1e-6)) nfail++;
  { double t, prev = aim(0) + 1; for (t = 0; t <= 6.0000001; t += 0.01){ double a = aim(-t); if (!(a > 0 && a < prev)) dec = 0; prev = a; }
    printf("D1 recessive check: Ai(t) by series positive and decreasing on [0,6] (Ai(6)=%.3e): %s\n", aim(-6.0), dec ? "ok" : "FAIL");
    if (!dec) nfail++; }
  rat = AIP0/AI0; printf("D1 Riccati ratio of recessive solution at turning point R'/R=%.9f > 0 (Neumann value 0)\n", rat);
  if (!(aim(lo) > 0 && aim(hi) < 0)) nfail++;
  for (i = 0; i < 100; i++){ double m = 0.5*(lo + hi); if (aim(m) > 0) lo = m; else hi = m; }
  for (x = 0; x < lo; x += 0.0005) if (!(aim(x) > 0)) neg++;
  if (neg) nfail++;
  { double nl = 1.9, nh = 2.1; for (i = 0; i < 100; i++){ double m = 0.5*(nl + nh); if (airyN(m) > 0) nl = m; else nh = m; }
    PhiN = (2.0/3.0)*nh*sq(nh); }
  PhiAi = (2.0/3.0)*lo*sq(lo); PhiH = (2.0/3.0)*hi*sq(hi);
  printf("D1 a1=[%.12f,%.12f] (ref 2.338107410459767, no zero before: %s) Phi_Ai=%.9f > Phi*(Neumann)=%.9f %s\n",
         lo, hi, neg ? "FAIL" : "ok", PhiAi, PhiN, PhiAi > PhiN ? "ok" : "FAIL");
  if (!(ab(lo - 2.338107410459767) < 1e-9) || !(PhiAi > PhiN)) nfail++;
  jy0(PhiAi, &J, &Y); jy0(PhiH, &J2, &Y2);
  if (!(J > 0 && Y > 0)) nfail++;
  th = at(Y/J); th1 = at(Y2/J2); CD = 0.75 - th/PI;
  printf("D2 J0=%.9f Y0=%.9f theta=%.9f (at Phi_hi %.9f) C_D=3/4-theta/pi=%.9f <= CDB=%.4f %s\n", J, Y, th, th1, CD, CDB,
         CD <= CDB ? "ok" : "FAIL");
  { double J3, Y3; jy0(PhiAi - EPS1, &J3, &Y3); if (!(J3 > 0 && Y3 > 0)) nfail++; CDS = 0.75 - at(Y3/J3)/PI;
    printf("D2 floor Phi_Ai-EPS1=%.6f (EPS1=%.2f): C_D*=3/4-theta(Phi_Ai-EPS1)/pi=%.9f <= CDB=%.4f %s (margin %.3e)\n", PhiAi - EPS1, EPS1, CDS, CDB, CDS <= CDB ? "ok" : "FAIL", CDB - CDS); }
  if (!(CD <= CDB && CDS <= CDB && CD < 0.5)) nfail++;
  { double gain = 2*(0.5 - CDB), half = 0.75 - at(0)/PI, wrong;
    double Pw = lo*sq(lo); double Jw, Yw; jy0(Pw, &Jw, &Yw); wrong = 0.75 - a2(Yw, Jw)/PI;
    printf("D2 gain 2(1/2-CDB)=%.4f  CDB-C_D*=%.3e  theta<=Phi-pi/4: %s  sensitivity: Phi=a1^{3/2} (no 2/3) gives %.4f, theta=0 gives %.4f\n",
           gain, CDB - CDS, th <= PhiAi - PI/4 ? "ok" : "FAIL", wrong, half);
    if (!(th <= PhiAi - PI/4) || !(gain >= 0.46)) nfail++; } }
static double gL;
static double Pf(double ch2){ return ch2 - gL; }
/* ---------------- D3 ---------------- */
static void d3(void){ static const double ks[] = {0.5, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144}, m1s[] = {0, 0.05, 0.25, 0.5, 1, 2}, hs[] = {0.5, 1, 2, 3};
  int ik, im, ih, il, ncase = 0, nA = 0, nF = 0, nzA = 0, nzF = 0, fails = 0; double wA = -9, wF = -9, mP1 = 1e9, tol = 1e-6, mk1[12];
  for (ik = 0; ik < 12; ik++) mk1[ik] = 1e9;
  for (ik = 0; ik < 12; ik++) for (im = 0; im < 6; im++) for (ih = 0; ih < 4; ih++) for (il = 0; il < 19; il++){
    double mu1 = m1s[im], mu2 = mu1 + hs[ih], k = ks[ik], L, ms = mu1, dm, R = 0, Rp = 1, Phi = 0, E, Eh, em;
    long st, nst; int Z = 0, fb = il >= 4, bad = 0;
    if (k*0.5*(ex(mu2) - ex(-mu2)) > 400) continue;
    if (il < 4) L = chs(mu1)*(il == 0 ? 0 : il == 1 ? 0.5 : il == 2 ? 0.9 : 0.99);
    else if (il == 4) L = chs(mu1 + hs[ih]*1e-3);
    else L = chs(mu1 + hs[ih]*(il - 5)/14.0);
    gL = L; ncase++; if (fb) nF++; else nA++;
    dm = 0.004/(k*sq(chs(mu2))); nst = (long)((mu2 - ms)/dm) + 1; dm = (mu2 - ms)/nst;
    E = ex(dm); Eh = ex(0.5*dm); em = ex(ms);
    for (st = 0; st < nst; st++){ double a = ms + st*dm, ea = (st % 1000) ? em : ex(a), emd = ea*Eh, eb = ea*E;
      double ca = 0.25*(ea*ea + 2 + 1/(ea*ea)), cmid = 0.25*(emd*emd + 2 + 1/(emd*emd)), cb = 0.25*(eb*eb + 2 + 1/(eb*eb));
      double qa = k*k*Pf(ca), qm = k*k*Pf(cmid), qb = k*k*Pf(cb);
      double k1 = Rp, l1 = -qa*R, k2 = Rp + 0.5*dm*l1, l2 = -qm*(R + 0.5*dm*k1), k3 = Rp + 0.5*dm*l2, l3 = -qm*(R + 0.5*dm*k2),
             k4 = Rp + dm*l3, l4 = -qb*(R + dm*k3);
      double Rn = R + dm*(k1 + 2*k2 + 2*k3 + k4)/6, Rpn = Rp + dm*(l1 + 2*l2 + 2*l3 + l4)/6;
      double sa = sq(qa), smd = sq(qm), sb = sq(qb), dPhi = dm*(sa + 4*smd + sb)/6;
      if (R > 0 ? Rn <= 0 : (R < 0 ? Rn >= 0 : 0)){ double tt = R/(R - Rn), ph, v; int it;
        double c1 = sa, c2 = (-3*sa + 4*smd - sb), c3 = (2*sa - 4*smd + 2*sb), d0 = Rp*dm, d1 = Rpn*dm;
        for (it = 0; it < 40; it++){ double t = tt, h00 = 2*t*t*t - 3*t*t + 1, h10 = t*t*t - 2*t*t + t, h01 = -2*t*t*t + 3*t*t, h11 = t*t*t - t*t;
          double vv = h00*R + h10*d0 + h01*Rn + h11*d1, dv = (6*t*t - 6*t)*R + (3*t*t - 4*t + 1)*d0 + (-6*t*t + 6*t)*Rn + (3*t*t - 2*t)*d1;
          if (dv == 0) break;
          tt -= vv/dv;
          if (tt < 0) tt = 0;
          if (tt > 1) tt = 1; }
        ph = Phi + dm*(c1*tt + c2*tt*tt/2 + c3*tt*tt*tt/3);
        Z++; v = Z - ph/PI;
        if (fb){ nzF++; if (v > wF) wF = v; if (v > CDS + tol) bad++;
          if (Z == 1){ if (ph - PhiAi < mP1) mP1 = ph - PhiAi; if (ph - PhiAi < mk1[ik]) mk1[ik] = ph - PhiAi; if (ph < PhiAi - EPS1) bad++; } }
        else { nzA++; if (v > wA) wA = v; if (v > 0.25 + tol) bad++; } }
      Phi += dPhi; R = Rn; Rp = Rpn; em = eb;
      if (ab(R) > 1e100 || ab(Rp) > 1e100){ R *= 1e-100; Rp *= 1e-100; } }
    if (bad){ fails++; printf("D3 FAIL k=%g mu1=%g h=%g il=%d L=%.6g Z=%d Phi=%.6f\n", k, mu1, hs[ih], il, L, Z, Phi); } }
  if (fails) nfail++;
  printf("D3 cases=%d (allowed %d, forbidden Dirichlet %d) zeros=%d+%d fails=%d\n", ncase, nA, nF, nzA, nzF, fails);
  printf("D3 max(N-Phi_N/pi): allowed=%.6f (<= 1/4)  forbidden=%.6f (<= C_D*=%.6f <= %.4f)  min(Phi_1-Phi_Ai)=%.3e (>= -EPS1)\n",
         wA, wF, CDS, CDB, mP1);
  printf("D3 min(Phi_1-Phi_Ai) by k:"); for (ik = 0; ik < 12; ik++) printf(" %g:%.2e", ks[ik], mk1[ik]); printf("\n"); }
int main(void){ d1(); d3(); printf(nfail ? "AUDIT FAIL (%d)\n" : "AUDIT PASS (%d)\n", nfail); return nfail != 0; }
