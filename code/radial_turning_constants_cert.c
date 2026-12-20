/* radial_turning_constants_cert.c  (turning-point radial phase constant certificate)
   Audit of the sharp radial constant C_tp = 3/4 - theta0/pi < 1/2.
   ZERO libm: no <math.h>, no -lm. exp, sinh, sqrt, log, atan, J0, Y0 are written below.
   Build: gcc -std=c99 -O0|-O2 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma
   Run:   ./a.out            (prints one summary line per part, then AUDIT PASS or FAIL)

   Radial problem R'' + k^2 P R = 0, P = cosh^2 mu - L, R(mu_1) = 0, Phi = k G, G = int sqrt P.
   Liouville: u = P^{1/4} R solves u'' + (1 + gamma/Phi^2) u = 0 with gamma = G^2 D,
   D = (5/4) S^2 (1+S^2)/P^3 - (2 S^2 + 1)/(2 P^2), S = sinh mu.
   Q1  constants: first zero x* of R'' + x R = 0, R(0)=1, R'(0)=0 (series), Phi* = (2/3) x*^{3/2},
       theta0 = arg(J0 + i Y0)(Phi*_lo) via series, C_tp = 3/4 - theta0/pi.
   Q2  cell certificate gamma <= 1/4 for 2/3 <= L < 1, S <= 2.5 (chart A: y = S/sqrt m,
       chart B: w = m/S^2), with interval upper bounds on every cell.
   Q3  sampled: gamma <= 1/4 for L in [1e-3, 1e5]; for L >= 1, h = S C G/(2 P^{3/2}) >= 1/6
       and h nondecreasing from the turning point.
   Q4  Bessel phase: x (J0^2 + Y0^2) increasing and < 2/pi, phase slope >= 1, phase <= x - pi/4.
   Q5  RK4 radial ODE, Dirichlet starts (allowed region) and turning point starts (forbidden
       Dirichlet starts and Neumann starts at mu_0): Z - Phi_N/pi <= 1/4 (Dirichlet class),
       <= C_tp (turning point class), and Phi_1 >= Phi* in the turning point class.        */
#include <stdio.h>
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
  if (x > 700) x = 700; if (x < -700) x = -700;
  n = (int)(x/LN2 + (x >= 0 ? 0.5 : -0.5)); r = x - n*LN2; s = 1; t = 1;
  for (i = 1; i < 25; i++){ t *= r/i; s += t; }
  while (n > 0){ s *= 2; n--; } while (n < 0){ s *= 0.5; n++; } return s; }
static double sh(double x){ if (ab(x) < 0.5){ double t = x, s = x; int i;
    for (i = 1; i < 20; i++){ t *= x*x/((2.0*i)*(2.0*i + 1)); s += t; } return s; }
  { double e = ex(x); return 0.5*(e - 1/e); } }
static double chs(double m){ double e = ex(m); return 0.25*(e*e + 2 + 1/(e*e)); } /* cosh^2 */
static double lg(double x){ int e = 0, k; double z, z2, t, s = 0;
  while (x > 1.5){ x *= 0.5; e++; } while (x < 0.75){ x *= 2; e--; }
  z = (x - 1)/(x + 1); z2 = z*z; t = z; for (k = 0; k < 60; k++){ s += t/(2*k + 1); t *= z2; }
  return 2*s + e*LN2; }
static double at(double x){ double s = 0, t, x2; int k, n = 0;
  if (x < 0) return -at(-x); if (x > 1) return PI/2 - at(1/x);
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

/* ---------------- Q1 ---------------- */
static double PhiS, CTP;
static void q1(void){ double lo = 1.9, hi = 2.1, x, J, Y, J2, Y2, th0, th1, PhiH; int i, neg = 0;
  if (!(airyN(lo) > 0 && airyN(hi) < 0)) nfail++;
  for (i = 0; i < 100; i++){ double m = 0.5*(lo + hi); if (airyN(m) > 0) lo = m; else hi = m; }
  for (x = 0; x < lo; x += 0.0005) if (!(airyN(x) > 0)) neg++;
  if (neg) nfail++;
  PhiS = (2.0/3.0)*lo*sq(lo); PhiH = (2.0/3.0)*hi*sq(hi);
  jy0(PhiS, &J, &Y); jy0(PhiH, &J2, &Y2);
  if (!(J > 0 && Y > 0)) nfail++;
  th0 = at(Y/J); th1 = at(Y2/J2); CTP = 0.75 - th0/PI;
  if (!(CTP <= 0.4253 && CTP < 0.5)) nfail++;
  printf("Q1 x*=[%.12f,%.12f] (no zero before: %s) Phi*=%.9f J0=%.9f Y0=%.9f\n", lo, hi, neg ? "FAIL" : "ok", PhiS, J, Y);
  printf("Q1 theta0=%.9f (at Phi*_hi %.9f)  C_tp=3/4-theta0/pi=%.9f <= 0.4253 %s\n", th0, th1, CTP,
         CTP <= 0.4253 ? "ok" : "FAIL"); }

/* ---------------- Q2 ---------------- */
static long ncA, ncB; static double mxA = -9, mxB = -9; static int badA, badB;
static double HA(double m, double y){ int n = (int)(y/0.004) + 1, i; double d = y/n, s = 0;
  for (i = 1; i <= n; i++){ double t = i*d; s += sq(1 + t*t)/sq(1 + m*t*t); } return s*d; }
static double WB(double S, double w){ int n = 1000, i; double d = 1.0/n, s = 0;
  for (i = 0; i < n; i++){ double ta = i*d, tb = (i + 1)*d; s += sq(tb*tb + w)/sq(1 + S*S*ta*ta); } return s*d; }
static void cellA(double ya, double yb, double ma, double mb, int dep){ double ua = 1 + ya*ya, ub2 = 1 + yb*yb, u, g;
  u = 1.25*yb*yb*(1 + mb*yb*yb)/(ua*ua*ua) - (1 + 2*ma*ya*ya)/(2*ub2*ub2);
  if (u <= 0){ ncA++; return; }
  g = HA(ma, yb); g = g*g*u;
  if (g <= 0.25 - 1e-9){ ncA++; if (g > mxA) mxA = g; return; }
  if (dep > 40){ badA++; return; }
  if (dep & 1){ cellA(ya, 0.5*(ya + yb), ma, mb, dep + 1); cellA(0.5*(ya + yb), yb, ma, mb, dep + 1); }
  else { cellA(ya, yb, ma, 0.5*(ma + mb), dep + 1); cellA(ya, yb, 0.5*(ma + mb), mb, dep + 1); } }
static void cellB(double Sa, double Sb, double wa, double wb, int dep){ double pa = 1 + wa, pb = 1 + wb, u, g;
  u = 1.25*(1 + Sb*Sb)/(pa*pa*pa) - (1 + 2*Sa*Sa)/(2*pb*pb);
  if (u <= 0){ ncB++; return; }
  g = WB(Sa, wb); g = g*g*u;
  if (g <= 0.25 - 1e-9){ ncB++; if (g > mxB) mxB = g; return; }
  if (dep > 40){ badB++; return; }
  if (dep & 1){ cellB(Sa, 0.5*(Sa + Sb), wa, wb, dep + 1); cellB(0.5*(Sa + Sb), Sb, wa, wb, dep + 1); }
  else { cellB(Sa, Sb, wa, 0.5*(wa + wb), dep + 1); cellB(Sa, Sb, 0.5*(wa + wb), wb, dep + 1); } }
static void q2(void){ int i, j;
  for (i = 0; i < 80; i++) for (j = 0; j < 4; j++) cellA(0.25*i, 0.25*(i + 1), j/12.0, (j + 1)/12.0, 0);
  for (i = 0; i < 25; i++) cellB(0.1*i, 0.1*(i + 1), 0, 1.0/400, 1);
  if (badA || badB) nfail++;
  printf("Q2 chart A (y<=20, m<=1/3): cells=%ld uncertified=%d max cell UB gamma=%.6f\n", ncA, badA, mxA);
  printf("Q2 chart B (S<=2.5, w<=1/400): cells=%ld uncertified=%d max cell UB gamma=%.6f  (need < 0.25)\n", ncB, badB, mxB); }

/* ---------------- Q3 ---------------- */
static double Pq(double L, double mb, double mu){ if (L >= 1) return sh(mu + mb)*sh(mu - mb);
  { double S = sh(mu); return S*S + 1 - L; } }
static double Fq(double L, double mb, double s){ return sq(Pq(L, mb, mb + s*s))*2*s; }
static void q3(void){ int i, j, ns = 4000, bad = 0, npt = 0; double gmax = -9, hmin = 1e9, dhmin = 1e9;
  for (i = 0; i <= 81; i++){ double L = i == 81 ? 1.0 : ex((-3 + 8.0*i/80)*LN10), mb = L > 1 ? lg(sq(L) + sq(L - 1)) : 0;
    double sm = sq(8.0), ds = sm/ns, G = 0, hp = -1;
    for (j = 1; j <= ns; j++){ double sa = (j - 1)*ds, sb = j*ds, mu = mb + sb*sb, S, C2, P, D, g, h;
      G += ds*(Fq(L, mb, sa) + 4*Fq(L, mb, 0.5*(sa + sb)) + Fq(L, mb, sb))/6;
      S = sh(mu); C2 = 1 + S*S; P = Pq(L, mb, mu);
      D = 1.25*S*S*C2/(P*P*P) - (2*S*S + 1)/(2*P*P); g = G*G*D; h = S*sq(C2)*G/(2*P*sq(P)); npt++;
      if (g > gmax) gmax = g; if (g > 0.25 + 1e-9) bad++;
      if (L >= 1 && j >= 5){ if (h < hmin) hmin = h; if (h < 1.0/6 - 1e-7) bad++;
        if (hp > 0){ if (h - hp < dhmin) dhmin = h - hp; if (h < hp - 1e-9) bad++; } hp = h; } } }
  if (bad) nfail++;
  printf("Q3 points=%d fails=%d  max gamma=%.6f (<= 1/4)  L>=1: min h=%.6f (>= 1/6)  min step dh=%.2e\n",
         npt, bad, gmax, hmin, dhmin); }

/* ---------------- Q4 ---------------- */
static void q4(void){ int i, bad = 0; double prev = -1, ph = 0, php = 0, mxm = -9, mslope = 1e9, mgap = 1e9, J, Y;
  for (i = 1; i <= 320; i++){ double x = 0.05*i, v, r;
    jy0(x, &J, &Y); v = x*(J*J + Y*Y); r = a2(Y, J);
    if (i == 1) ph = r; else { while (r < php - PI) r += 2*PI; while (r > php + PI) r -= 2*PI; ph = r;
      if (ph - php - 0.05 < mslope) mslope = ph - php - 0.05; if (ph - php < 0.05 - 1e-10) bad++; }
    if (x - PI/4 - ph < mgap) mgap = x - PI/4 - ph; if (ph > x - PI/4 + 1e-12) bad++;
    if (v >= 2/PI) bad++; if (v > mxm) mxm = v; if (prev >= 0 && v <= prev) bad++; prev = v; php = ph; }
  if (bad) nfail++;
  printf("Q4 x<=16: fails=%d  max x M0^2=%.9f < 2/pi=%.9f  min(phase step - dx)=%.2e  min(x-pi/4-phase)=%.2e\n",
         bad, mxm, 2/PI, mslope, mgap); }

/* ---------------- Q5 ---------------- */
static double gL;
static double Pf(double ch2){ return ch2 - gL; }
static void q5(void){ static const double ks[] = {0.5, 1, 2, 3, 5, 8, 13, 21}, m1s[] = {0, 0.5, 1, 2}, hs[] = {0.5, 1, 2, 3};
  int ik, im, ih, il, ncase = 0, nD = 0, nT = 0, nzD = 0, nzT = 0, fails = 0; double wD = -9, wT = -9, mP1 = 1e9, tol = 1e-6, tol1 = 1e-4;
  for (ik = 0; ik < 8; ik++) for (im = 0; im < 4; im++) for (ih = 0; ih < 4; ih++) for (il = 0; il < 22; il++){
    double mu1 = m1s[im], mu2 = mu1 + hs[ih], k = ks[ik], L, ms = mu1, dm, R = 0, Rp = 1, Phi = 0, E, Eh, em;
    long st, nst; int Z = 0, tp = il >= 4, bad = 0;
    if (k*0.5*(ex(mu2) - ex(-mu2)) > 400) continue;
    if (il < 4) L = chs(mu1)*(il == 0 ? 0 : il == 1 ? 0.5 : il == 2 ? 0.9 : 0.99);
    else if (il < 18) L = chs(mu1 + hs[ih]*(il - 4)/14.0);
    else { ms = mu1 + hs[ih]*(0.1 + 0.2*(il - 18)); L = chs(ms); R = 1; Rp = 0; }
    gL = L; ncase++; if (tp) nT++; else nD++;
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
          if (dv == 0) break; tt -= vv/dv; if (tt < 0) tt = 0; if (tt > 1) tt = 1; }
        ph = Phi + dm*(c1*tt + c2*tt*tt/2 + c3*tt*tt*tt/3);
        Z++; v = Z - ph/PI;
        if (tp){ nzT++; if (v > wT) wT = v; if (v > CTP + tol) bad++;
          if (Z == 1){ if (ph - PhiS < mP1) mP1 = ph - PhiS; if (ph < PhiS - tol1) bad++; } }
        else { nzD++; if (v > wD) wD = v; if (v > 0.25 + tol) bad++; } }
      Phi += dPhi; R = Rn; Rp = Rpn; em = eb;
      if (ab(R) > 1e100 || ab(Rp) > 1e100){ R *= 1e-100; Rp *= 1e-100; } }
    if (bad){ fails++; printf("Q5 FAIL k=%g mu1=%g h=%g il=%d L=%.6g Z=%d Phi=%.6f\n", k, mu1, hs[ih], il, L, Z, Phi); } }
  if (fails) nfail++;
  printf("Q5 cases=%d (Dirichlet %d, turning point %d) zeros=%d+%d fails=%d\n", ncase, nD, nT, nzD, nzT, fails);
  printf("Q5 max(N-Phi_N/pi): Dirichlet=%.6f (<= 1/4)  turning point=%.6f (<= C_tp=%.6f)  min(Phi_1-Phi*)=%.3e\n",
         wD, wT, CTP, mP1); }

int main(void){ q1(); q2(); q3(); q4(); q5(); printf(nfail ? "AUDIT FAIL (%d)\n" : "AUDIT PASS (%d)\n", nfail); return nfail != 0; }
