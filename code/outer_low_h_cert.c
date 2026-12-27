/* Low-thickness outer threshold certificate (confocal elliptic annuli Dirichlet Polya): base-strip body plus three new certified upgrades,
   pushing unconditional zero-libm M_out(h) from Hj = 0.25 all the way down to Hj = 0.03125 (1/32),
   strictly below the certified global thin-strip ceiling h_thin_global = 0.045749999 (thin-strip threshold).
   Together with thin-strip estimate, this closes the unbounded half-strip {mu_1 >= M_out(h), all h > 0} completely.

   New certified mathematics in low-h outer threshold:
   (26.1) Lemma 26.1 (thin-annulus radial phase range bound in Lemma 21.1):
          For bouncing modes t in [T_lo, G_TG] with eH < T_lo <= t <= G_TG < y_1^2 and y_1^2 in [Ya, Ytop],
          beta_ann(t) = (1/pi) int_{y_1}^1 sqrt((y^2 - t)/(y^2 - eps)) dy satisfies 0 <= beta_ann(t) <= (1 - y_1)/pi
          because 0 < (y^2 - t)/(y^2 - eps) < 1 on [y_1, 1]. Hence the level range in Lemma 21.1 satisfies
          D = beta_ann(T_lo) - beta_ann(G_TG) <= min(sqrt(Ytop) J(sqrt(1-ETA)) / pi, (1 - sqrt(Ya)) / pi).
          As h -> 0 (Ya -> 1), (1 - sqrt(Ya))/pi -> 0, removing the 0.37..0.44 k leak that caused kappa_tail = inf
          below Hj = 0.1425 in base-strip, and keeping kappa_tail <= 1.56e5 all the way down to Hj = 0.03125.
   (26.2) Lemma 26.2 (exact u_0 = u(a_j, ra) lower bound in inner sawtooth Vin2):
          For rho in [ra, rb] and m = X u (u in [0, 1)), pi g'(m) = arcsin(u) - arcsin(rho u) =: phi_rho(u)
          is strictly increasing in u and strictly decreasing in rho. Solving phi_{ra}(u_0) = a_j gives
          u_0 = sin(a_j) / sqrt((1 - ra)^2 + 2 ra (1 - cos(a_j))) whenever cos(a_j) > ra (and crossing j is empty
          when cos(a_j) <= ra). Because G(u, rho) = 1/(rho sqrt(1-u^2)) - 1/sqrt(1 - rho^2 u^2) is strictly
          increasing in u and strictly decreasing in rho, g''(m) >= G(u_0, rb)/(pi kb) for every m in crossing j.
          Early-exit at any h with V_h <= vmax returns V_h >= min_h V_h, which is a sound upper bound
          whenever it already proves the cell.
   (26.3) per-strip partition lemma (per-strip Vaaler + count partition):
          For row Hj = (j+1)/32 (j = 0..7, Hj = 0.03125 .. 0.25), partition [0, eexp(-2*Hj).hi] into
          5 touching base sub-strips P_0..P_4 partitioning [0, R2[0]] = [0, eexp(-0.5).hi]
          (certified directly by mode B, matching outer_halfplane_cert's exact P_0..P_4 partition, 2328 blocks)
          plus 7 narrow strips S_s = [R2[s], R2[s+1]] (R2[k] = eexp(-2*(0.25 - k/32)).hi, s = 0..6-j, 5888 blocks).
          Every strip P_0..P_4 and S_0..S_6 is covered independently in absolute normalized excess D_abs = (T_0 - C)/(ka^2/4)
          by count blocks on [2.25, Kv] and vcell_strip on [Kv, kt]. Their union covers [2.25, kt] x [0, e^{-2*Hj}] with zero gaps.

   Zero libm: every transcendental value is an outward-rounded interval built from + - * / with directed rounding.
   Build:  gcc -std=c99 -O0 -ffp-contract=off -frounding-math -fno-fast-math -mno-fma cert.c (no -lm; repeat -O2)
   Run:    ./c B p b0 b1      base sub-strip count blocks [b0, b1) for P_p (p = 0..4, covering [0, e^{-0.5}])
           ./c C s b0 b1      low-h count blocks [b0, b1) for strip S_s (s = 0..6, covering [e^{-0.5}, e^{-0.0625}])
           ./c F j0 j1 < blks front rows j in [j0, j1) (Hj = (j+1)/32, j = 0..7)
   Recipe: build_and_verify.sh. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#define PI_D 3.141592653589793   /* nearest double, below pi */
typedef struct{double lo,hi;}I;
static int g_bad;
static double INF_;
static double up1(double x){uint64_t b; if(x!=x||x==INF_) return x; if(x==0) {b=1;memcpy(&x,&b,8);return x;}
 memcpy(&b,&x,8); if(x>0) b++; else b--; memcpy(&x,&b,8); return x;}
static double dn1(double x){return -up1(-x);}
static double dn(double x,int n){while(n-->0)x=dn1(x);return x;}
static double up(double x,int n){while(n-->0)x=up1(x);return x;}
static double fmin_(double a,double b){return a<b?a:b;}
static double fmax_(double a,double b){return a>b?a:b;}
static double fabs_(double a){return a<0?-a:a;}
static double floorp(double x){return (double)(long long)x;}   /* x>=0, x<2^62 */
/* sqrt: Newton from above, then exact-square certification */
static double sqnewton(double x){ uint64_t b; int e,p,it; double y,yn;
 if(x<=0) return 0; if(x==INF_) return x;
 memcpy(&b,&x,8); e=(int)((b>>52)&0x7ff)-1023; if(e<-1022) p=-500; else p=(e+2)/2+1;
 b=(uint64_t)(p+1023)<<52; memcpy(&y,&b,8);
 for(it=0;it<3000;it++){ yn=0.5*(y+x/y); if(!(yn<y)) break; y=yn; }
 return y; }
static double sqdn(double x){ double l=sqnewton(x); int it=0; if(x<=0) return 0;
 while(up1(l*l)>x){ l=dn1(l); if(++it>64){g_bad=1;break;} } return l; }
static double squp(double x){ double u=sqnewton(x); int it=0; if(x<=0) return 0;
 while(dn1(u*u)<x){ u=up1(u); if(++it>64){g_bad=1;break;} } return u; }
static I mk(double a,double b){I r;r.lo=a;r.hi=b;return r;}
static I pt(double x){return mk(x,x);}
static I add(I x,I y){return mk(dn(x.lo+y.lo,1),up(x.hi+y.hi,1));}
static I sub(I x,I y){return mk(dn(x.lo-y.hi,1),up(x.hi-y.lo,1));}
static I mul(I x,I y){double a=x.lo*y.lo,b=x.lo*y.hi,c=x.hi*y.lo,d=x.hi*y.hi;
 return mk(dn(fmin_(fmin_(a,b),fmin_(c,d)),1),up(fmax_(fmax_(a,b),fmax_(c,d)),1));}
static I dvp(I x,I y){ if(y.lo<=0||x.lo<0){g_bad=1;return pt(1);}
 return mk(dn(x.lo/y.hi,1),up(x.hi/y.lo,1));}
static I isqrt(I x){ if(x.lo<0){g_bad=1;return pt(1);} return mk(fmax_(0,dn(sqdn(x.lo),1)),up(squp(x.hi),1));}
static I irs(I x){ if(x.lo<=0){g_bad=1;return pt(1);} return dvp(pt(1),isqrt(x));}
static I ir32(I x){ if(x.lo<=0){g_bad=1;return pt(1);} return dvp(pt(1),mul(x,isqrt(x)));}
/* exp(x), point argument, |x|<=700 */
static I eexp(double x){ int k=0,n; double y=x; I s,t,R;
 if(x<0) return dvp(pt(1),eexp(-x));
 while(y>0.0625){ y*=0.5; k++; }                 /* exact scaling */
 s=pt(1); t=pt(1);
 for(n=1;n<=12;n++){ t=dvp(mul(t,pt(y)),pt(n)); s=add(s,t); }
 R=dvp(mul(t,pt(y)),pt(13)); s=add(s,mk(0,mul(pt(2),R).hi));   /* tail <= 2 y^13/13!, y<=1/16 */
 while(k-->0) s=mul(s,s);
 return s; }
static I icosh(I x){ I a=mul(pt(0.5),add(eexp(x.lo),eexp(-x.lo))),b=mul(pt(0.5),add(eexp(x.hi),eexp(-x.hi)));
 return mk(a.lo,b.hi);}                         /* x >= 0, cosh increasing */
/* sin(x), point x in [0,1.5708]: alternating Taylor, terms decreasing, error <= |next term| */
static I esin(double x){ int k; I s=pt(x),t=pt(x),x2=mul(pt(x),pt(x));
 for(k=1;k<=12;k++){ t=dvp(mul(t,x2),pt((double)(2*k)*(2*k+1))); s=(k&1)?sub(s,t):add(s,t); }
 t=dvp(mul(t,x2),pt(26.0*27.0)); return add(s,mk(-t.hi,t.hi)); }
static I isinq(I x){ /* true argument in [0, pi/2], x.lo < pi/2: sin increasing, sin <= 1 */
 double lo=x.lo<=0?0:fmax_(0,esin(x.lo).lo);
 double hi=x.hi>=1.5707963267948966?1.0:fmin_(1.0,esin(x.hi).hi); return mk(lo,hi);}
static I PI,PIH,LN2;
#define NQ 2048
static I SN[NQ+1];
typedef struct{int kind;I T,E,R;}P;
static I integrand(const P*p,int i,double u){
 I s,s2,q2;
 if(p->kind<=2){ s=SN[i]; s2=mul(s,s);
  if(p->kind==1) return irs(sub(pt(1),mul(p->R,s2)));
  return mul(s2,ir32(sub(pt(1),mul(p->R,s2)))); }
 q2=mul(pt(u),pt(u));
 if(p->kind==3) return irs(mul(sub(pt(1),mul(p->T,q2)),sub(pt(1),mul(p->E,q2))));
 return mul(q2,mul(irs(sub(pt(1),mul(p->T,q2))),ir32(sub(pt(1),mul(p->E,q2)))));
}
/* all kinds increasing in u on [0,1]; nodes graded toward u=1 */
static double node(int i){double t; if(i==0)return 0; if(i==NQ)return 1; t=1.0-(double)i/NQ;return 1.0-t*t*t;}
static I integ(const P*p){
 int i; double u,up_=0; I slo=pt(0),shi=pt(0),gp=integrand(p,0,0.0),g,d;
 for(i=1;i<=NQ;i++){u=node(i); g=integrand(p,i,u); d=sub(pt(u),pt(up_));
  slo=add(slo,mul(d,pt(gp.lo))); shi=add(shi,mul(d,pt(g.hi))); gp=g; up_=u;}
 return mk(slo.lo,shi.hi);
}
typedef struct{double a,b;int sl;double M,m,dAlo,dAhi,S,dB;}Cell;
#define MAXC 20000
static Cell C[MAXC]; static int nc, nfail, nbis;
static double G_eH;           /* upper bound of eps */
static void push(Cell c){ if(nc>=MAXC){nfail++;return;} C[nc++]=c; }
static void proc(double a,double b,int depth){
 Cell c; P p; I T=mk(a,b),E=mk(0,G_eH),Pv,P2,T1,T2,num,den,gpp,g1,dA; int bad;
 g_bad=0; p.T=T; p.E=E; p.R=dvp(E,T);
 p.kind=1;Pv=integ(&p); p.kind=2;P2=integ(&p); p.kind=3;T1=integ(&p); p.kind=4;T2=integ(&p);
 num=sub(add(irs(mul(sub(pt(1),T),sub(pt(1),E))),mul(dvp(E,T),dvp(mul(T1,P2),Pv))),mul(E,T2));
 den=mul(PI,mul(Pv,Pv));
 gpp=num.lo>0?dvp(num,den):mk(-1,-1);
 g1=sub(dvp(mul(isqrt(T),T1),mul(PI,Pv)),pt(0.5));
 bad=g_bad||!(gpp.lo>0);
 if(bad){ if(depth<30){double m=a+0.5*(b-a); nbis++; proc(a,m,depth+1);proc(m,b,depth+1);return;}
  nfail++; }
 c.a=a;c.b=b;c.sl=0;c.M=gpp.hi;c.m=gpp.lo;
 dA=mul(sub(pt(b),pt(a)),dvp(Pv,mul(pt(2),isqrt(pt(a)))));   /* x-range <= (b-a) sup sigma' */
 c.dAlo=0;c.dAhi=dA.hi;
 c.S=fmin_(0.5,fmax_(fabs_(g1.lo),fabs_(g1.hi)));             /* |g'| <= 1/2 proved by hand */
 c.dB=mul(pt(c.S),pt(c.dAhi)).hi;
 if(g_bad) nfail++;
 push(c);
}
typedef struct{double D,M,m,S,Dl,a;}Pc;
static Pc PC[MAXC]; static int np; static double Dsl,DBsl; static int nsl;
static void close_piece(double M,double m,double S,double dA,double a){ Pc*p=&PC[np];
 p->D=dA;p->M=M;p->m=m;p->S=S;p->a=a;
 p->Dl=fmin_(mul(pt(dA),pt(M)).hi,mul(pt(2),pt(S)).hi); np++; }
static void build(double rho){
 int i,open=0; double M=0,m=0,S=0,dA=0,a=0; np=0;
 for(i=0;i<nc;i++){Cell*c=&C[i];
  if(open&&fmax_(M,c->M)<=rho*fmin_(m,c->m)){M=fmax_(M,c->M);m=fmin_(m,c->m);S=fmax_(S,c->S);dA=up(dA+c->dAhi,1);}
  else{ if(open)close_piece(M,m,S,dA,a); open=1;M=c->M;m=c->m;S=c->S;dA=c->dAhi;a=c->a; } }
 if(open)close_piece(M,m,S,dA,a);
}
static double vaal(double k,const Pc*p){
 I kk=pt(k),N=add(mul(kk,pt(p->D)),pt(1)),lam,a,Dl=pt(p->Dl),q4=dvp(PI,pt(4)); double best=N.hi,H=0.5; int j;
 if(p->m<=0) return N.hi;
 lam=dvp(pt(p->m),kk); a=mul(pt(2),irs(mul(PI,lam)));
 for(j=0;j<62;j++){ I HH,H1,sH,sH1,lnH,T1,T2,V; H*=2; HH=pt(H); H1=mk(dn(H+1,1),up(H+1,1));
  if(mul(HH,lam).hi>q4.lo) break;
  sH=isqrt(HH); sH1=isqrt(H1); lnH=mul(pt((double)j),LN2);
  T1=dvp(add(add(mul(pt(4),mul(a,mul(Dl,sH))),mul(Dl,HH)),add(mul(pt(13.1),a),mul(pt(2),add(pt(1),lnH)))),PI);
  T2=add(add(mul(dvp(pt(4),pt(3)),mul(a,mul(Dl,sH1))),mul(Dl,dvp(HH,pt(2)))),add(dvp(mul(pt(10),mul(a,sH)),H1),pt(2)));
  V=add(dvp(N,mul(pt(2),H1)),add(T1,T2)); best=fmin_(best,V.hi); }
 return best; }
/* ---------- radial phase shift and inner budget proved shift and inner budget ---------- */
static double DELTA_R=1.2695;
static double G_Sg, G_d;
static double G_T4, G_T6, G_TL;
static I ea_t(I kk,I t){ return dvp(pt(G_eH),mul(mul(pt(2),mul(PI,kk)),ir32(sub(t,pt(G_eH))))); }
static I er_t(I kk,I t){ return dvp(pt(3),mul(mul(pt(4),kk),mul(isqrt(t),isqrt(sub(pt(1),dvp(pt(G_eH),t)))))); }
static double eshift(double k,double a){
 I kk=pt(k),T6=pt(G_T6),e6=ea_t(kk,T6),tau,tl; double ta;
 ta=sub(pt(a),dvp(mul(pt(2),e6),kk)).lo; tau=pt(ta>T6.hi?ta:T6.lo);
 tl=sub(tau,dvp(pt(3),mul(kk,kk)));
 return add(er_t(kk,tl),mul(pt(0.5),ea_t(kk,tau))).hi; }
static int valid(double k){
 I kk=pt(k),T4=pt(G_T4),T6=pt(G_T6),gap,c,tl; int ok;
 g_bad=0; gap=mul(kk,sub(isqrt(T4),isqrt(T6))); c=add(pt(3),dvp(pt(4),PI));
 tl=sub(T6,dvp(pt(3),mul(kk,kk)));
 ok=tl.lo>=G_TL && gap.lo>ea_t(kk,T6).hi && mul(pt(2),gap).lo>c.hi;
 return ok&&!g_bad; }
static double G_exc, G_BI;
static int G_BMODE; static double G_TG, G_AG;
#ifndef NOGAIN
#define NOGAIN 0
#endif
static double G_YT=1, G_YA=0, G_JA, G_GAIN;
#ifndef NOL22
#define NOL22 0
#endif
static double G_L22, G_OLD5, G_L22T1, G_dP, G_dS, G_PM, G_NGT, G_LA, G_GM, G_BNU;
static double l22(double k,I kk,I s4){ static const double EL[6]={0.001,0.003,0.01,0.03,0.1,0.3};
 double best=INF_; int j,it,gb=g_bad; I c,h,sl,su,Tu,bdTs;
 G_L22T1=0; if(NOL22) return INF_;
 g_bad=0; c=add(pt(3),dvp(pt(4),PI)); h=dvp(pt(1),mul(pt(2),kk)); sl=sub(s4,h); su=add(s4,h); Tu=mul(su,su);
 if(g_bad||!(sl.lo>0)||!(Tu.hi<1)){ g_bad=gb; return INF_; }
 bdTs=dvp(add(sub(pt(1),isqrt(sub(pt(1),Tu))),mul(PIH,su)),PI);
 for(j=0;j<6;j++){ double s0=G_eH/(2*PI_D*k*EL[j]),u=s0>1?s0:1.0,T1; I t1,eL,r,bd1,L;
  for(it=0;it<200;it++) u=(2*u+s0/(u*u))/3;
  T1=up(G_eH+u*u,1); if(!(T1>G_eH)||!(T1<1)) continue;
  t1=pt(T1); if(!(isqrt(t1).hi<=sl.lo)) continue;
  r=isqrt(sub(pt(1),dvp(pt(G_eH),t1))); if(g_bad||!(r.lo>0)){ g_bad=0; continue; }
  eL=ea_t(kk,t1);
  bd1=dvp(add(sub(pt(1),isqrt(sub(pt(1),t1))),mul(PIH,isqrt(t1))),PI);
  L=add(add(mul(c,mul(kk,bd1)),mul(mul(pt(2),eL),mul(kk,bdTs))),dvp(sub(pt(2),r),mul(pt(8),r)));
  if(!g_bad && L.hi<best){ best=L.hi; G_L22T1=T1; }
  g_bad=0; }
 g_bad=gb; return best; }
static double Ebound(double k){
 I kk=pt(k),T4=pt(G_T4),s4=isqrt(T4),bdiff,inn; double E=0,X=0,x; int i;
 for(i=0;i<np;i++){ E=up(E+mul(pt(2),pt(vaal(k,&PC[i]))).hi,1);
  E=up(E+mul(pt(0.5),pt(PC[i].Dl)).hi,1);
  x=mul(mul(pt(2),add(mul(kk,pt(PC[i].D)),pt(1))),pt(eshift(k,PC[i].a))).hi; X=up(X+x,1); }
 G_dP=E; G_PM=G_NGT=G_LA=G_GM=0; G_BNU=0;
 E=up(E+mul(pt(2),add(mul(kk,pt(Dsl)),pt(nsl))).hi,1);
 E=up(E+mul(pt(2),add(mul(pt(0.5),mul(kk,pt(DBsl))),pt(2*nsl))).hi,1);
 x=mul(mul(pt(2),add(mul(kk,pt(Dsl)),pt(1))),pt(eshift(k,1.0-G_d))).hi; X=up(X+x,1);
 bdiff=dvp(add(sub(pt(1),isqrt(sub(pt(1),T4))),mul(PIH,s4)),PI);
 { double o5=mul(pt(5),mul(kk,bdiff)).hi,lz=l22(k,kk,s4); G_OLD5=o5; G_L22=lz; inn=pt(lz<o5?lz:o5); }
 G_BI=add(inn,
          mul(add(mul(pt(2),mul(kk,s4)),pt(1)),pt(up(DELTA_R+0.5,1)))).hi;
 if(G_BMODE){ I eg=dvp(pt(G_AG),kk);
  if(eg.hi<DELTA_R){ I sg=isqrt(sub(pt(G_TG),pt(G_eH))),ng,bn;
   ng=mul(pt(2),add(mul(kk,sub(s4,mk(sg.lo,sg.lo))),pt(1)));
   bn=add(add(inn,mul(add(mul(pt(2),mul(kk,s4)),pt(1)),add(eg,pt(0.5)))),
          mul(mk(0,fmax_(0,ng.hi)),sub(pt(DELTA_R),eg)));
   G_GAIN=0; G_PM=mul(add(mul(pt(2),mul(kk,s4)),pt(1)),add(eg,pt(0.5))).hi;
   G_NGT=mul(mk(0,fmax_(0,ng.hi)),sub(pt(DELTA_R),eg)).hi;
   { double s0=G_eH/(2*PI_D*k*0.01),u=s0>1?s0:1.0,s,TL; int it; I ea,cc,Lb,d,A2,B2,gm,ls,ga;
     for(it=0;it<200;it++) u=(2*u+s0/(u*u))/3;
     s=u*u; TL=up(G_eH+s,1);
     if(!NOGAIN && TL>G_eH && TL<G_TG && G_YT<1 && G_YA>0){
      ea=ea_t(kk,pt(TL)); cc=add(pt(2),mul(pt(4),ea));
      Lb=dvp(sub(irs(pt(G_YT)),pt(1)),mul(pt(2),PI));
      if(!g_bad && Lb.lo>0){ d=dvp(pt(1),mul(kk,Lb));
       A2=sub(pt(G_TG),add(d,pt(G_eH))); B2=add(pt(TL),d);
       if(A2.lo>0 && B2.lo>0){
        /* Lemma 26.1: D = beta_ann(TL) - beta_ann(G_TG) <= min(sqrt(Ytop)*J/pi, (1 - sqrt(Ya))/pi) */
        I D1=mul(dvp(isqrt(pt(G_YT)),PI),pt(G_JA));
        I D2=dvp(sub(pt(1),isqrt(pt(G_YA))),PI);
        I Dmin=(!g_bad && D2.lo>=0 && D2.hi<D1.hi)?D2:D1;
        gm=mul(kk,sub(isqrt(A2),isqrt(B2)));
        ls=mul(mul(cc,kk),Dmin);
        ga=sub(gm,ls); G_LA=ls.hi; G_GM=gm.lo;
        if(!g_bad && ga.lo>0){ G_GAIN=ga.lo; bn=sub(bn,pt(ga.lo)); } } } } }
   if(bn.hi<G_BI){ G_BI=bn.hi; G_BNU=1; } } }
 G_exc=X; G_dS=E-G_dP;
 E=up(E+X,1); E=up(E+4.0,1); E=up(E+G_BI,1);
 return E; }
static I G_frame;   /* sqrt(1-eH)/2 */
static int Fpos(double k){ return valid(k) && dn(mul(G_frame,pt(k)).lo-Ebound(k),1)>0; }
static double ktail(void){ double lo=1e-3,hi=1e18,mid; int it;
 if(!Fpos(hi)) return INF_;
 for(it=0;it<200;it++){mid=sqdn(lo*hi); if(!(mid>lo&&mid<hi)) break; if(Fpos(mid))hi=mid; else lo=mid;}
 return hi; }
/* ---------- Part 1 (inherited) ---------- */
#define D_P1 5.3e-3
static I W0;
#define KL0 2.25
static double TAIL_BI;
static double G_KTRY;
#ifndef T4CAP
#define T4CAP 1.0
#endif
static double tail_at(double H,double Yb,double fa,double fb){ static const double RHO[3]={4,16,1e300}; int r,j; double t0,s,d=1e-8,best,bestr; I c=icosh(pt(H)),eH;
  g_bad=0; eH=dvp(pt(1),mul(c,c)); G_eH=eH.hi; G_d=d;
  G_TL=fmax_(Yb,mul(pt(50),pt(G_eH)).hi); G_T6=mul(pt(fa),pt(G_TL)).hi; G_T4=mul(pt(fb),pt(G_T6)).hi;
  if(!(G_T4<T4CAP) || !(G_T4<=1.0-2*d)) return INF_;
  G_frame=dvp(isqrt(sub(pt(1),pt(G_eH))),pt(2));
  nc=0;nfail=0;nbis=0; if(g_bad) nfail++;
  t0=G_T4; { double a=t0,b; while(a<0.5){b=fmin_(0.5,a*1.25); proc(a,b,0); a=b;} }
  s=fmin_(0.5,1.0-t0); while(s>d){ double sn=fmax_(d,s/1.25); proc(1-s,1-sn,0); s=sn; }
  { double dsl=1.0-(1.0-d); I q=pt(dn(dn(1.0-dsl,1)-G_eH,1)); Dsl=dvp(pt(dsl),mul(pt(2),isqrt(q))).hi;
    DBsl=dvp(mul(pt(dsl),isqrt(pt(dsl))),mul(PI,isqrt(q))).hi; nsl=1; }
  { double sA=0,Sg=0; for(j=0;j<nc;j++){sA=up(sA+C[j].dAhi,1); Sg=fmax_(Sg,C[j].S);}
    sA=up(sA+Dsl,1); G_Sg=Sg;
    if(!(sA>=sub(isqrt(sub(pt(1),pt(G_eH))),isqrt(pt(t0))).hi)) nfail++; }
  if(nfail) return INF_;
  best=INF_; bestr=0;
  if(G_KTRY>0){ for(r=0;r<3;r++){ build(RHO[r]); if(Fpos(G_KTRY)){ TAIL_BI=RHO[r]; return G_KTRY; } } }
  for(r=0;r<3;r++){double kt; build(RHO[r]); kt=ktail(); if(kt<best){best=kt;bestr=RHO[r];}}
  TAIL_BI=bestr; return best; }
/* ---------- Vaaler outer & inner sawtooth bounds ---------- */
#ifndef KLIM
#define KLIM 5e5
#endif
#define KG0 256.0
#define NG 30000
#define HVMAX 400
static double KG[NG+1], VT[NG];
static double Vgen(I N,I lam,double rng){ I A=pt(0),B=pt(0); double best=INF_; int h;
 for(h=1;h<=HVMAX;h++){ double th=sqdn(dn(dn(h*lam.lo,1)/PI.hi,1)); I Eh,H1,V; if(th>0.5) th=0.5; if(!(th>0)) th=1e-300;
  Eh=mul(add(pt(h*rng),pt(3)),add(add(dvp(pt(2),mul(PI,pt(th))),dvp(pt(2*th),mul(pt(h),lam))),pt(1)));
  A=add(A,dvp(Eh,mul(PI,pt(h)))); B=add(B,Eh); H1=pt(h+1.0);
  V=add(dvp(N,mul(pt(2),H1)),add(A,dvp(B,H1))); best=fmin_(best,V.hi); }
 return best; }
static double Vbound(double kb){ I kk=pt(kb); return Vgen(add(kk,pt(1)),dvp(pt(1),mul(PI,kk)),0.5); }
static double Vin(double kb,double R){ I kk=pt(kb),RR=pt(R),N,lam;
 N=add(mul(kk,RR),pt(1)); lam=dvp(sub(dvp(pt(1),RR),pt(1)),mul(PI,kk));
 if(!(lam.lo>0)) return INF_;
 return Vgen(N,lam,0.5); }
/* Forward declarations for fast zero-libm primitives */
static double facos_hi(double t);
static double fsqdn(double x);
static double fsqup(double x);
static double fu1(double x);
static double fd1(double x);
/* Lemma 26.2: inner sawtooth Vin2 on rho in [ra, rb] with exact u_0 = u(a_j, ra) lower bound.
   If vmax > 0 and some h achieves V.hi <= vmax, return V.hi early (a valid upper bound >= min_h V_h). */
#define HVIN2 120
static I S_AJ[HVIN2+1][HVIN2/2+1], C_AJ[HVIN2+1][HVIN2/2+1];
static void shinit(void){ int h,j;
 for(h=1;h<=HVIN2;h++) for(j=0;j<=h/2;j++){
  if(j==0){ S_AJ[h][0]=pt(0.0); C_AJ[h][0]=pt(1.0); }
  else { I xI=dvp(mul(PI,pt(j-0.5)),pt(h)), sI=isinq(xI), cI=isqrt(sub(pt(1),mul(sI,sI)));
   S_AJ[h][j]=sI; C_AJ[h][j]=cI; } } }
static double Vin2(double kb,double ra,double rb,double vmax){
 I kk=pt(kb), rrb=pt(rb), rra=pt(ra), N=add(mul(kk,rrb),pt(1));
 I rngI=(ra<=0)?pt(0.5):dvp(pt(facos_hi(ra)),PI);
 double rng=fmin_(0.5,rngI.hi), best=INF_;
 I A=pt(0), B=pt(0); int h,j,gb=g_bad;
 if(!(rb>0 && rb<1)) return INF_;
 for(h=1;h<=HVIN2;h++){
  double hr=up(h*rng,1), th[HVIN2/2+2];
  int jmax=h/2, jc=(int)hr, J; I t=pt(2);
  if(jc<hr) jc++;
  J=jc<jmax?jc:jmax;
  g_bad=0;
  for(j=0;j<=J;j++){
   double thj, a, b, lamlo;
   if(j==0){
    double t1lo=dn(1.0/rb,1), qlo=dn(t1lo-1.0,1);
    if(!(qlo>0)){ g_bad=1; break; }
    lamlo=dn(qlo/up(PI.hi*kb,1),1);
   } else {
    I sI=S_AJ[h][j], cI=C_AJ[h][j];
    double u0, u0sq_lo, u0sq_hi, d1, sq1, t1lo, r2u2, d2, t2hi, qlo;
    if(cI.hi<=ra){ th[j]=0.5; continue; }
    if(cI.lo>ra){
     I omr=sub(pt(1),rra), omc=sub(pt(1),cI);
     I D=add(mul(omr,omr),mul(pt(2),mul(rra,omc)));
     if(D.lo>0){ I uI=dvp(sI,isqrt(D)); u0=fmin_(1.0,uI.lo); }
     else u0=sI.lo;
    } else u0=sI.lo;
    if(u0>=1.0){ th[j]=0.5; continue; }
    u0sq_lo=fd1(u0*u0); u0sq_hi=fu1(u0*u0);
    d1=up(1.0-u0sq_lo,1); sq1=fsqup(d1); t1lo=dn(1.0/up(rb*sq1,1),1);
    r2u2=up(up(rb*rb,1)*u0sq_hi,1); d2=dn(1.0-r2u2,1);
    if(!(d2>0)){ g_bad=1; break; }
    t2hi=up(1.0/fsqdn(d2),1);
    qlo=dn(t1lo-t2hi,1);
    if(!(qlo>0)){ g_bad=1; break; }
    lamlo=dn(qlo/up(PI.hi*kb,1),1);
   }
   if(!(lamlo>0)){ g_bad=1; break; }
   thj=fsqdn(dn(dn(h*lamlo,1)/PI.hi,1));
   if(thj>0.5) thj=0.5; if(!(thj>1e-12)) thj=1e-12;
   th[j]=thj;
   a=dn(j-thj,1); if(a<0) a=0;
   b=up(j+thj,1); if(b>hr) b=hr;
   if(b<=a) continue;
   { double wd=up(b-a,1), wh=up(wd/dn(h*lamlo,1),1);
     t=add(t,add(pt(wh),pt(1))); }
  }
  if(g_bad){ g_bad=0; break; }
  for(j=0;j<J;j++){ double d=fmin_(th[j],th[j+1]); t=add(t,add(dvp(pt(2),mul(PI,pt(d))),pt(1))); }
  if(hr>dn(J+th[J],1)){ t=add(t,add(dvp(pt(2),mul(PI,pt(th[J]))),pt(1))); }
  if(g_bad){ g_bad=0; break; }
  A=add(A,dvp(t,mul(PI,pt(h))));
  B=add(B,t);
  { I H1=pt(h+1.0), V=add(dvp(N,mul(pt(2),H1)),add(A,dvp(B,H1)));
    if(!g_bad && V.hi<best){ best=V.hi; if(vmax>0 && best<=vmax){ g_bad=gb; return best; } } }
 }
 g_bad=gb; return best;
}
/* Check if vcell passes on strip rho in [rlo, rhi] using nsp subintervals (top-down, early fail) */
static int vstrip_ok(double kb,I base,double rhs,double rlo,double rhi,int nsp){
 int s;
 for(s=nsp-1;s>=0;s--){
  double t0=(double)s/nsp, t1=(double)(s+1)/nsp;
  double ra=(s==0)?rlo:dn(rlo+(rhi-rlo)*t0,1);
  double rb=(s==nsp-1)?rhi:up(rlo+(rhi-rlo)*t1,1);
  I hole=mul(pt(kb),pt(rb)), c039=mul(hole,pt(0.039));
  I b0=add(base,c039);
  double slack, vmax, v, inn;
  if(add(b0,hole).hi<=rhs) continue;
  slack=dn(rhs-b0.hi,4);
  if(!(slack>0)) return 0;
  vmax=dn(slack*0.5,4);
  v=Vin2(kb,ra,rb,vmax);
  inn=fmin_(mul(pt(2),pt(v)).hi,hole.hi);
  if(add(b0,pt(inn)).hi>rhs) return 0;
 }
 return 1;
}
/* ---------- nonuniform Kusmin-Landau: nonuniform Kusmin Landau for outer sawtooth ---------- */
#define HVN 160
static double SJ[HVN+1][HVN/2+1];
static void sjinit(void){ int h,j; for(h=1;h<=HVN;h++) for(j=0;j<=h/2;j++){
  double x=up(up((double)j/(double)h,1)*PI.hi,1); SJ[h][j]=(j==0)?0:isinq(mk(x,x)).hi; } }
static double Eh2(int h,double kb){ int j,J=h/2; double th[HVN/2+1],t=2,a,c,d;
 for(j=0;j<=J;j++){ double s=SJ[h][j]; if(s<1.0/h) s=1.0/h;
  th[j]=sqdn(dn(dn((double)h/kb,1)/s,1))/PI_D; if(th[j]>0.5) th[j]=0.5; if(!(th[j]>1e-300)) th[j]=1e-300;
  a=up(up(PI.hi*th[j],1)/h,1); c=up(SJ[h][j]+a,1); if(c>1) c=1;
  t=up(t+up(up(up(kb*up(2*a,1),1)*c,1)+1,1),1); }
 for(j=0;j<J;j++){ d=fmin_(th[j],th[j+1]); t=up(t+up(2.0/dn(PI.lo*d,1),1),1); }
 if(h&1) t=up(t+up(2.0/dn(PI.lo*th[J],1),1),1);
 return t; }
static double Vbound2(double kb){ I N=add(pt(kb),pt(1)),A=pt(0),B=pt(0); double best=INF_; int h;
 for(h=1;h<=HVN;h++){ I Eh=pt(Eh2(h,kb)),H1=pt(h+1.0),V;
  A=add(A,dvp(Eh,mul(PI,pt(h)))); B=add(B,Eh);
  V=add(dvp(N,mul(pt(2),H1)),add(A,dvp(B,H1))); best=fmin_(best,V.hi); }
 return best; }
static int ng;
static void vtable(void){ int i; KG[0]=KG0; ng=0;
 for(i=0;i<NG;i++){
  double st=(KG[i]<25000.0)?(1.0/2048):(1.0/256);
  KG[i+1]=up(KG[i]*(1.0+st),1);
  VT[i]=fmin_(Vbound(KG[i+1]),Vbound2(KG[i+1]));
  ng=i+1; if(KG[i+1]>KLIM) break; } }
static int vcell_strip(int i,I del,double rlo,double rhi,int nsp){
 I ka=pt(KG[i]),kb=pt(KG[i+1]),base; double rhs=mul(pt(0.5),ka).lo;
 base=add(add(dvp(mul(del,mul(kb,kb)),pt(4)),pt(1.8945)),add(mul(pt(0.3002),irs(sub(ka,pt(1)))),mul(pt(2),pt(VT[i]))));
 if(base.hi>rhs) return 0;
 { I hole=mul(kb,pt(rhi)); double v1=mul(pt(2),pt(Vin(KG[i+1],rhi))).hi;
   double vf=add(mul(hole,pt(0.039)),pt(fmin_(v1,hole.hi))).hi;
   if(add(base,pt(vf)).hi<=rhs) return 1; }
 if(nsp>1 && vstrip_ok(KG[i+1],base,rhs,rlo,rhi,1)) return 1;
 return vstrip_ok(KG[i+1],base,rhs,rlo,rhi,nsp);
}

/* ---------- low-h outer threshold per-strip annulus count cells (per-strip partition lemma) ---------- */
#define KC0 0.0
#define KWL 0.015625
#define BW 16.0
#define NBASE 5                /* 5 touching base sub-strips P_0..P_4 covering [0, eexp(-0.5).hi] (2328 blocks) */
#define NBBASEMAX 700
#define NSTRIP 7               /* 7 strips covering [eexp(-2*0.25).hi, eexp(-2*0.03125).hi] (5888 blocks) */
#define NROWS 8                /* Hj = (j+1)/32 for j = 0..7: 0.03125, 0.0625, ..., 0.25 */
#define NBMAX 1500
static const double H_BASE[NBASE]={1.75, 1.25, 0.75, 0.50, 0.25};
static const int NB_B[NBASE]={224, 352, 504, 608, 640};
static const double DT_B[NBASE]={1.0e-4, 8.0e-5, 5.5e-5, 3.0e-5, 1.6e-5};
static const double KW_B[NBASE]={0.5, 0.5, 0.5, 0.5, 1.0};
static const int NB_S[NSTRIP]={600, 628, 680, 740, 832, 996, 1412};
static const double KW_S[NSTRIP]={2.0, 2.0, 2.0, 2.0, 4.0, 4.0, 8.0};
static double G_DT = 2e-6;
#undef DT
#define DT G_DT
#ifndef KDEP
#define KDEP 6
#endif
#define MMX 32768
#define MPHI 8192
#define INV_MPHI (1.0/MPHI)
#define KA 12
#define FU1P(x) ((x)+((x)*0x1p-52+0x1p-1074))
#define FD1P(x) ((x)-((x)*0x1p-52+0x1p-1074))
static double fu1(double x){ double a=x<0?-x:x; if(!(a<INF_)) return x==-INF_?-0x1.fffffffffffffp1023:x;
 return x+(a*0x1p-52+0x1p-1074); }
static double fd1(double x){ return -fu1(-x); }
static double fsq(double x){ uint64_t b; double y; int i;
 if(!(x>=0x1p-1000)||x==INF_) return sqnewton(x);
 memcpy(&b,&x,8); b=(b>>1)+0x1ff8000000000000ULL; memcpy(&y,&b,8);
 for(i=0;i<4;i++) y=0.5*(y+x/y); return y; }
static double fsqdn(double x){ double l; int it=0; if(x<=0) return 0; l=fsq(x);
 while(fu1(l*l)>x){ l=fd1(l); if(++it>64){g_bad=1;break;} } return l; }
static double fsqup(double x){ double u; int it=0; if(x<=0) return 0; u=fsq(x);
 while(fd1(u*u)<x){ u=fu1(u); if(++it>64){g_bad=1;break;} } return u; }
static double CL_[KA+2], CH_[KA+2];
static void asin_init(void){ double bl=1,bh=1; int k; CL_[0]=CH_[0]=1;
 for(k=1;k<=KA+1;k++){ bl=dn(dn(bl*(2*k-1),1)/(2*k),1); bh=up(up(bh*(2*k-1),1)/(2*k),1);
  CL_[k]=dn(bl/(2*k+1),1); CH_[k]=up(bh/(2*k+1),1); } }
static double fasin_lo(double w){ double w2=fd1(w*w),s=CL_[KA]; int k;
 for(k=KA-1;k>=0;k--) s=fd1(fd1(s*w2)+CL_[k]); return fd1(s*w); }
static double fasin_hi(double w){ double w2=fu1(w*w),s; int k;
 if(!(w<0.5)) g_bad=1;
 s=fu1(CH_[KA+1]/fd1(1-w2));
 for(k=KA;k>=0;k--) s=fu1(fu1(s*w2)+CH_[k]); return fu1(s*w); }
static double facos_lo(double t){ double c,s; if(t>1) t=1; if(t<0) t=0;
 c=fsqup(fu1(fu1(1+t)*0.5)); if(c>1) c=1; s=fsqdn(fd1(fd1(1-c)*0.5));
 return fd1(4*fasin_lo(s)); }
static double facos_hi(double t){ double c,s; if(t<0) t=0; if(t>1) t=1;
 c=fsqdn(fd1(fd1(1+t)*0.5)); s=fsqup(fu1(fu1(1-c)*0.5));
 return fu1(4*fasin_hi(s)); }
static double fF_up(double X,double z){ double r2=fu1(fu1(X*X)-z*z),r=fsqup(r2>0?r2:0),t=fu1(z/X);
 return fu1(r-fd1(z*facos_lo(t))); }
static double fF_lo(double Xl,double Xh,double z){ double r2,r,t; if(z==0) return Xl;
 r2=fd1(fd1(Xl*Xl)-z*z); r=fsqdn(r2>0?r2:0); t=fd1(z/Xh);
 return fd1(r-fu1(z*facos_hi(t))); }
static double PHI_LO[MPHI], ACOS_HI[MPHI], INV_PI_HI;
static void phi_init(void){ int j;
 INV_PI_HI=fu1(1.0/PI.lo);
 for(j=0;j<MPHI;j++){ double u=j*INV_MPHI, a=facos_hi(u), s=fsqdn(fd1(1.0-fu1(u*u)));
  ACOS_HI[j]=a; PHI_LO[j]=fd1(s-fu1(u*a)); } }
static double R2B_BASE[NBASE+1]; /* R2B_BASE[0]=0, R2B_BASE[p+1]=eexp(-2*H_BASE[p]).hi; R2B_BASE[5]==R2B[0] */
static double RLO_B[NBASE], RHI_B[NBASE];
static double R2B[NSTRIP+1];   /* R2B[k] = eexp(-2*(0.25 - k/32)).hi for k = 0..7 */
static double RLO_S[NSTRIP], RHI_S[NSTRIP];
static void count_init(void){ int k;
 asin_init(); phi_init();
 R2B_BASE[0]=0.0;
 for(k=0;k<NBASE;k++) R2B_BASE[k+1]=eexp(-2.0*H_BASE[k]).hi;
 for(k=0;k<NBASE;k++){ RLO_B[k]=(k==0)?0.0:fsqdn(R2B_BASE[k]); RHI_B[k]=fsqup(R2B_BASE[k+1]); }
 for(k=0;k<=NSTRIP;k++) R2B[k]=eexp(-2.0*(0.25-k/32.0)).hi;
 for(k=0;k<NSTRIP;k++){ RLO_S[k]=fsqdn(R2B[k]); RHI_S[k]=fsqup(R2B[k+1]); }
}
static double NM_[MMX], F1_[MMX], CURKB=-1, C0CUR, MN_CUR;
static long CELLS, EVALS, SPLITS;
static void setC0(double kb){ int m,M=(int)kb; double C0=0; if(kb==CURKB) return;
 for(m=0;m<=M;m++){ double z=m,F=fF_up(kb,z),g,n; if(F<0) F=0; g=fu1(F/PI.lo); n=floorp(fu1(g+0.25));
  C0+=(m?2:1)*n; if(m<MMX){ NM_[m]=n; F1_[m]=F; } EVALS++; }
 CURKB=kb; C0CUR=C0; }
/* kappa cell [ka,kb] times rho^2 in [ra2, r2hi]: greedy rho cells, kappa bisection when thin */
static void kcell_strip(double ka,double kb,double ra2,double r2hi,int dep){
 double T0k=dn(ka*ka,1), smin=fmin_(dn(1.0/(8*kb),1),(r2hi-ra2)*0.0625);
 if(smin<dn(1.0/(16*kb),1)) smin=dn(1.0/(16*kb),1);
 while(ra2<r2hi){ double ra,Xl,Xh,C,rb2,T0,D,g; int m;
  setC0(kb); C=C0CUR;
  ra=fsqdn(ra2); Xl=fd1(kb*ra); Xh=fu1(kb*ra);
  if(Xl>0){
   double Ph0=fu1(F1_[0]-Xl), na0;
   if(Ph0<0) Ph0=0;
   na0=floorp(fu1(fu1(Ph0*INV_PI_HI)+0.2695)); EVALS++;
   if(na0<NM_[0]) C-=(NM_[0]-na0);
   if(Xl>1.0){
    double invXl_hi=fu1(1.0/Xl);
    for(m=1;m<Xl && m<MMX;m++){
     double z=(double)m, Fl, df, Ph, gm, na, p=z*invXl_hi, u=FU1P(p);
     if(u<0.999){
      int j=(int)(u*MPHI);
      double du=u-j*INV_MPHI, duh=FU1P(du), t=ACOS_HI[j]*duh, th=FU1P(t), d=PHI_LO[j]-th;
      if(d>0){ double dl=FD1P(d); if(dl>0){ double q=Xl*dl; Fl=FD1P(q); if(Fl<0) Fl=0; } else Fl=0; }
      else Fl=0;
     } else { Fl=fF_lo(Xl,Xh,z); }
     df=F1_[m]-Fl; Ph=df>0?FU1P(df):0.0;
     gm=Ph*INV_PI_HI; gm=FU1P(gm); gm=gm+0.2695; na=(double)(long long)FU1P(gm);
     EVALS++;
     if(na<NM_[m]) C-=2.0*(NM_[m]-na);
    }
   }
  }
  if(Xl>=MMX) g_bad=1;
  g=1.0-DT-C/(ka*ka*0.25);
  if(!(g-ra2>=smin)){
   if(dep<KDEP){ double km=0.5*(ka+kb); SPLITS++; kcell_strip(km,kb,ra2,r2hi,dep+1); kcell_strip(ka,km,ra2,r2hi,dep+1); return; }
   g=ra2+smin; }
  rb2=g<r2hi?g:r2hi;
  T0=fd1(fd1(fd1(1-rb2)*T0k)*0.25);
  D=(T0>=C)?fd1(fd1(T0-C)/fu1(fu1(ka*ka)*0.25)):-1.0;
  if(D<MN_CUR) MN_CUR=D;
  CELLS++; ra2=rb2; } }
static void count_blocks_base(int p,int b0,int b1){ int b,i;
 double r2lo, r2hi, kw;
 if(p<0||p>=NBASE){ fprintf(stderr,"bad base strip %d\n",p); exit(1); }
 G_DT=DT_B[p];
 count_init(); g_bad=0; CELLS=0; EVALS=0; SPLITS=0;
 r2lo=R2B_BASE[p]; r2hi=R2B_BASE[p+1]; kw=KW_B[p];
 for(b=b0;b<b1&&b<NB_B[p];b++){ double k0=KC0+b*BW;
  MN_CUR=INF_;
  if(b==0){ for(i=0;;i++){ double ka=KL0+i*KWL; if(!(ka<BW)) break; kcell_strip(ka,ka+KWL,r2lo,r2hi,0); } }
  else { double ka=k0, k1=k0+BW, w=(b<16)?0.5:kw;
   while(ka<k1){ double kb=fmin_(k1,ka+w); kcell_strip(ka,kb,r2lo,r2hi,0); ka=kb; } }
  printf("BLK %d %d %d %a\n",p,b,g_bad?0:1,MN_CUR); fflush(stdout); }
 printf("CSUM strip=P_%d blocks=[%d,%d) cells=%ld evals=%ld splits=%ld g_bad=%d\n",p,b0,b1,CELLS,EVALS,SPLITS,g_bad); }
static void count_blocks_strip(int s,int b0,int b1){ int b,i;
 double r2lo, r2hi, kw;
 if(s<0||s>=NSTRIP){ fprintf(stderr,"bad strip %d\n",s); exit(1); }
 G_DT=2e-6;
 count_init(); g_bad=0; CELLS=0; EVALS=0; SPLITS=0;
 r2lo=R2B[s]; r2hi=R2B[s+1]; kw=KW_S[s];
 for(b=b0;b<b1&&b<NB_S[s];b++){ double k0=KC0+b*BW;
  MN_CUR=INF_;
  if(b==0){ for(i=0;;i++){ double ka=KL0+i*KWL; if(!(ka<BW)) break; kcell_strip(ka,ka+KWL,r2lo,r2hi,0); } }
  else { double ka=k0, k1=k0+BW, w=(b<16)?0.5:kw;
   while(ka<k1){ double kb=fmin_(k1,ka+w); kcell_strip(ka,kb,r2lo,r2hi,0); ka=kb; } }
  printf("STR %d %d %d %a\n",s,b,g_bad?0:1,MN_CUR); fflush(stdout); }
 printf("CSUM strip=%d blocks=[%d,%d) cells=%ld evals=%ld splits=%ld g_bad=%d\n",s,b0,b1,CELLS,EVALS,SPLITS,g_bad); }

/* Storage for 5 base sub-strips P_0..P_4 covering [0, e^{-0.5}] and 7 low-h strips S_0..S_6 */
static double BD_B[NBASE][NBBASEMAX]; static int BD_BOK[NBASE][NBBASEMAX];
static double BD_S[NSTRIP][NBMAX]; static int BD_SOK[NSTRIP][NBMAX];
static int NB_B_READ[NBASE], NB_S_READ[NSTRIP];
static void read_blocks(void){ int s,b,ok; char tag[16];
 for(s=0;s<NBASE;s++){ NB_B_READ[s]=0; for(b=0;b<NBBASEMAX;b++) BD_BOK[s][b]=0; }
 for(s=0;s<NSTRIP;s++){ NB_S_READ[s]=0; for(b=0;b<NBMAX;b++) BD_SOK[s][b]=0; }
 while(scanf("%15s",tag)==1){
  if(strcmp(tag,"BLK")==0){ double v;
   if(scanf("%d %d %d %la",&s,&b,&ok,&v)!=4) break;
   if(s>=0&&s<NBASE&&b>=0&&b<NB_B[s]&&ok==1&&!BD_BOK[s][b]){ BD_B[s][b]=v; BD_BOK[s][b]=1; NB_B_READ[s]++; } }
  else if(strcmp(tag,"STR")==0){ double v;
   if(scanf("%d %d %d %la",&s,&b,&ok,&v)!=4) break;
   if(s>=0&&s<NSTRIP&&b>=0&&b<NB_S[s]&&ok==1&&!BD_SOK[s][b]){ BD_S[s][b]=v; BD_SOK[s][b]=1; NB_S_READ[s]++; } }
  else { int c; while((c=getchar())!='\n'&&c!=EOF); } }
}
static double count_cover_base_strip(int p,double Kd,double Kv){ int b; double mn=INF_;
 if(p<0||p>=NBASE||Kd<KC0||Kv>KC0+NB_B[p]*BW) return -1;
 for(b=0;b<NB_B[p];b++){ double lo=KC0+b*BW, hi=lo+BW;
  if(hi>Kd && lo<Kv){ if(!BD_BOK[p][b]) return -1; if(BD_B[p][b]<mn) mn=BD_B[p][b]; } }
 return mn; }
static double count_cover_strip(int s,double Kd,double Kv){ int b; double mn=INF_;
 if(s<0||s>=NSTRIP||Kd<KC0||Kv>KC0+NB_S[s]*BW) return -1;
 for(b=0;b<NB_S[s];b++){ double lo=KC0+b*BW, hi=lo+BW;
  if(hi>Kd && lo<Kv){ if(!BD_SOK[s][b]) return -1; if(BD_S[s][b]<mn) mn=BD_S[s][b]; } }
 return mn; }

/* ---------- Row stitch (per-strip partition lemma per-strip Vaaler + count partition) ---------- */
static I ex2(double M){ return M==0?pt(1):eexp(-2*M); }
static I ch2(double M){ I c; if(M==0) return pt(1); c=icosh(pt(M)); return mul(c,c); }
static int G_NOCOV;
static double LASTKV, CD;
static int row_j(int jrow,double M,double kt,int verbose){
 double Hj=(jrow+1)/32.0;
 int nneed=7-jrow; /* number of new strips S_0..S_{nneed-1} needed (0 for Hj=0.25, 7 for Hj=0.03125) */
 I x=ex2(M), y=eexp(-2*Hj), del, dM;
 double Kd=KL0, maxKv=0, minCD=INF_;
 int i,ihi,ilo,s,ok=1;
 g_bad=0; CD=-2;
 del=mul(mul(pt(4),mul(x,y)),sub(pt(1),dvp(mul(x,sub(pt(1),y)),pt(2))));
 dM=add(y,del);
 if(g_bad || !(kt<INF_)) ok=0;
 if(ok){
  if(kt<=Kd){ maxKv=Kd; minCD=INF_; }
  else if(kt<=KG[0]){ maxKv=kt; /* check count cover on all needed strips */
   if(!G_NOCOV){
    for(s=0;ok&&s<NBASE;s++){ double d0=count_cover_base_strip(s,Kd,kt); if(!(d0>=0 && del.hi<=d0)) ok=0; else if(d0<minCD) minCD=d0; }
    for(s=0;ok&&s<nneed;s++){ double ds=count_cover_strip(s,Kd,kt); if(!(ds>=0 && del.hi<=ds)) ok=0; else if(ds<minCD) minCD=ds; }
   } else minCD=-1;
  } else {
   for(ihi=0;ihi<ng && KG[ihi+1]<kt;ihi++);
   if(ihi>=ng) ok=0;
   /* Check all 5 base sub-strips P_0..P_4 partitioning [0, e^{-0.5}] */
   for(s=0;ok&&s<NBASE;s++){
    int nsp=(s==0)?4:8;
    ilo=ihi+1;
    for(i=ihi;i>=0;i--){ if(vcell_strip(i,del,RLO_B[s],RHI_B[s],nsp)) ilo=i; else break; }
    { double Kv=(ilo==ihi+1)?kt:KG[ilo];
      if(Kv>maxKv) maxKv=Kv;
      if(!G_NOCOV && Kv>Kd){
       double d0=count_cover_base_strip(s,Kd,Kv);
       if(!(d0>=0 && del.hi<=d0)) ok=0; else if(d0<minCD) minCD=d0;
      } else if(G_NOCOV) minCD=-1; }
   }
   /* Check each low-h strip S_s (s = 0..nneed-1) partitioning [e^{-0.5}, e^{-2*Hj}] */
   for(s=0;ok&&s<nneed;s++){
    ilo=ihi+1;
    for(i=ihi;i>=0;i--){ if(vcell_strip(i,del,RLO_S[s],RHI_S[s],4)) ilo=i; else break; }
    { double Kv=(ilo==ihi+1)?kt:KG[ilo];
      if(Kv>maxKv) maxKv=Kv;
      if(!G_NOCOV && Kv>Kd){
       double ds=count_cover_strip(s,Kd,Kv);
       if(!(ds>=0 && del.hi<=ds)) ok=0; else if(ds<minCD) minCD=ds;
      } else if(G_NOCOV) minCD=-1; }
   }
  }
 }
 LASTKV=maxKv; CD=(minCD==INF_)?-2:minCD;
 if(verbose) printf("ROW Hj=%.6g M=%.6g H'=%.6g del<=%.4e dM<=%.4e K_disk=%.6g kappa_tail=%.6g vaaler_from=%.6g countD=%.4e strips=%d %s\n",
   Hj,M,Hj+M,del.hi,dM.hi,Kd,kt,maxKv,CD,nneed,ok?"STITCH":"gap");
 return ok;
}

/* ---------- Tail driver ---------- */
#define NF 1
static const double FA[NF]={1.01}, FB[NF]={1.01};
static int BESTF; static double BESTYB;
#ifndef ETA
#define ETA 0.02
#endif
#ifndef YR
#define YR 1.05
#endif
#ifndef YMIN
#define YMIN 2.0e-3
#endif
static int NYC, G_TOPONLY;
static double tail_row(double Hj,double M){ I eH=dvp(pt(1),ch2(Hj+M)),cth,A; double Yb=mul(ch2(M),eH).hi,Ytop,Ya=0,kt=-1,k1,tg,w; int last;
 BESTYB=Yb; BESTF=0; NYC=0; g_bad=0;
 cth=irs(sub(pt(1),dvp(pt(1),ch2(M))));
 if(g_bad) return INF_;
 for(Ytop=Yb;;){ last=!(Ytop>YMIN); G_BMODE=0;
  if(!last){ Ya=dn(Ytop/YR,1); tg=dn(dn(1.0-ETA,1)*Ya,1); w=sub(pt(Ya),pt(tg)).lo;
   if(sub(pt(tg),eH).lo>0 && w>0){ g_bad=0;
    A=mul(dvp(cth,mul(pt(4),PI)),add(irs(pt(w)),mul(dvp(mul(pt(5),pt(tg)),pt(3)),ir32(pt(w)))));
    if(!g_bad){ G_BMODE=1; G_TG=tg; G_AG=A.hi; } } }
  G_KTRY=kt>0?kt:0; G_YT=Ytop; G_YA=Ya;
  k1=tail_at(Hj+M,Ytop,FA[0],FB[0]); NYC++;
  if(k1==INF_){ G_BMODE=0; G_KTRY=0; return INF_; }
  if(k1>kt) kt=k1;
  if(last||G_TOPONLY) break;
  Ytop=Ya; }
 G_BMODE=0; G_KTRY=0;
 return kt; }
static int try_row_j(int jrow,int m,int verbose){ double Hj=(jrow+1)/32.0, M=m/16.0, kt; int ok;
 G_TOPONLY=1; kt=tail_row(Hj,M); G_TOPONLY=0;
 if(!row_j(jrow,M,kt,0)) kt=INF_; else kt=tail_row(Hj,M);
 ok=row_j(jrow,M,kt,verbose);
 if(verbose) printf("TAILCUT Hj=%.6g M=%.6g Yb<=%.4e fa=%.4g fb=%.4g ycells=%d kappa_tail=%.6g\n",Hj,M,BESTYB,FA[0],FB[0],NYC,kt);
 return ok; }
static int fronts(int j0,int j1){ int j,c,lo,hi,mid,found,ngap=0;
 static const int MC[]={16,32,48,64,96,112,128,160,192};
 int nmc=(int)(sizeof(MC)/sizeof(MC[0]));
 vtable();
 if(j0==0){
  printf("VTABLE cells=%d kappa in [%.0f,%.6g] V(1e3)<=%.4g V(1e5)<=%.6g (Vaaler bound) V2(1e3)<=%.4g V2(1e5)<=%.6g (refined Vaaler bound)\n",ng,KG[0],KG[ng],Vbound(1e3),Vbound(1e5),Vbound2(1e3),Vbound2(1e5));
  printf("RESULT FRONT1 thick half-plane certified separately by outer_halfplane_cert\n"); }
 for(j=j0;j<j1&&j<NROWS;j++){ double Hj=(j+1)/32.0; found=0;
  for(c=0;c<nmc;c++){ if(try_row_j(j,MC[c],0)){ found=1; break; } }
  if(!found){ try_row_j(j,MC[nmc-1],1); printf("FRONT2 Hj=%.6g no stitched M<=%.6g\n",Hj,MC[nmc-1]/16.0); fflush(stdout); ngap++; continue; }
  hi=MC[c]; lo=c>0?MC[c-1]:0;
  while(hi-lo>1){ mid=(lo+hi)/2; if(try_row_j(j,mid,0)) hi=mid; else lo=mid; }
  try_row_j(j,hi,1);
  printf("FRONT2 Hj=%.6g M_out<=%.6g\n",Hj,hi/16.0); fflush(stdout); }
 printf("RESULT FRONT2 rows [%d,%d) done\n",j0,j1);
 return ngap;
}
int main(int argc,char**argv){ uint64_t b=0x7ff0000000000000ULL; int i,k,s; double p2=1;
 memcpy(&INF_,&b,8);
 PI=mk(PI_D,up(PI_D,1)); PIH=mk(PI_D/2,up(PI_D/2,1));
 { double lo=0,hi=0; for(k=1;k<=60;k++){ p2*=2; lo=dn(lo+dn(1.0/(k*p2),1),1); hi=up(hi+up(1.0/(k*p2),1),1); }
   LN2=mk(lo,up(hi+up(1.0/(61*p2),1),1)); }
 for(i=0;i<=NQ;i++) SN[i]=isinq(mul(PIH,pt(node(i)))); sjinit(); shinit(); asin_init();
 W0=sub(dvp(isqrt(pt(3)),mul(pt(2),PI)),dvp(pt(1),pt(6)));
 { double a2=up(1.0-ETA,1),p=1,J=0; int kq;
   for(kq=1;kq<=20000;kq++){ p=up(p*a2,1); J=up(J+up(p/((2.0*kq)*(2.0*kq-1)),1),1); }
   p=up(p*a2,1); J=up(J+up(p/dn(40002.0*40001.0*dn(1.0-a2,1),1),1),1); G_JA=J; }
 printf("ZERO-LIBM build  LN2=[%.17g,%.17g]  delta_r=%.4f  ETA=%.4g J<=%.6f\n",LN2.lo,LN2.hi,DELTA_R,ETA,G_JA);
 if(argc>4&&argv[1][0]=='B'){ int bp=atoi(argv[2]), b0=atoi(argv[3]), b1=atoi(argv[4]);
  count_blocks_base(bp,b0,b1); return g_bad?1:0; }
 if(argc>4&&argv[1][0]=='C'){ int st=atoi(argv[2]), b0=atoi(argv[3]), b1=atoi(argv[4]);
  count_blocks_strip(st,b0,b1); return g_bad?1:0; }
 if(argc>1&&(argv[1][0]=='F'||argv[1][0]=='T')){ int j0=0,j1=NROWS,ngap;
  if(argc>3){ j0=atoi(argv[2]); j1=atoi(argv[3]); }
  count_init();
  if(argv[1][0]=='T'){ vtable(); G_NOCOV=1; try_row_j(j0,j1,1); return 0; }
  read_blocks();
  if(j0==0){
   for(s=0;s<NBASE;s++){ double mnb=INF_; for(i=0;i<NB_B[s];i++) if(BD_BOK[s][i]&&BD_B[s][i]<mnb) mnb=BD_B[s][i];
    printf("COUNT P_%d (Hj>=%.2f) blocks=%d/%d (kappa in [0,%.0f]) minD=%.4e\n",s,H_BASE[s],NB_B_READ[s],NB_B[s],NB_B[s]*BW,mnb); }
   for(s=0;s<NSTRIP;s++){ double mns=INF_; for(i=0;i<NB_S[s];i++) if(BD_SOK[s][i]&&BD_S[s][i]<mns) mns=BD_S[s][i];
    printf("COUNT S_%d (Hj=%.5f) blocks=%d/%d (kappa in [0,%.0f]) minD=%.4e\n",s,0.25-(s+1)/32.0,NB_S_READ[s],NB_S[s],NB_S[s]*BW,mns); }
  }
  ngap=fronts(j0,j1); return ngap?1:0; }
 printf("usage: B p b0 b1 | C strip b0 b1 | F [j0 j1] < blocks | T jrow 16M\n"); return 1;
}
