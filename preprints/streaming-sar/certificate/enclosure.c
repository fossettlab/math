/* Real and imaginary planes are separate, row-major, IEEE binary64. */
#include <math.h>
#include <mpfr.h>
#include <stdint.h>
#include <float.h>
#include <fenv.h>
_Static_assert(DBL_MANT_DIG==53 && FLT_RADIX==2 && FLT_EVAL_METHOD==0,"double");
#define R MPFR_RNDN
#define V 256
#define Q 258
#define L (V*Q)
#define C0 299792458
#define init(a) mpfr_t a; mpfr_init2(a,160)

int environment(void){
    volatile double v=DBL_MIN;
    return fegetround()==FE_TONEAREST && v/2>0;
}

/* First phase and increment in cycles, then a 257-step recursion. */
void taps(double *out){
    init(r); init(d); init(a); init(b); init(x); init(y); init(scale);
    mpfr_set_ui(scale,Q*321,R);
    mpfr_rec_sqrt(scale,scale,R);
    int n=161*L;
    for(int k=0;k<=160;k++) for(long l=0;l<V;l++){
        mpfr_set_ui(r,180000000000UL+l*C0,R);
        mpfr_div_ui(r,r,6000000000UL,R);
        mpfr_set_ui(d,160-k,R); mpfr_div_ui(d,d,75,R);
        mpfr_hypot(d,r,d,R);
        mpfr_mul_ui(a,d,12000000000UL,R); mpfr_div_ui(a,a,C0,R);
        mpfr_div_ui(b,a,514,R);
        mpfr_mul_2ui(a,a,1,R); mpfr_cospi(x,a,R);
        mpfr_sinpi(y,a,R);
        mpfr_mul(x,x,scale,R);mpfr_mul(y,y,scale,R);
        double u=mpfr_get_d(x,R),v=mpfr_get_d(y,R);
        mpfr_mul_2ui(b,b,1,R);
        mpfr_cospi(x,b,R);mpfr_sinpi(y,b,R);
        double h=mpfr_get_d(x,R),j=mpfr_get_d(y,R);
        for(int q=0;q<Q;q++){
            int p=k*L+l*Q+q;
            out[p]=u;out[p+n]=v;
            double tmp=u*h-v*j;
            v=v*h+u*j;u=tmp;
        }
    }
    mpfr_clears(r,d,a,b,x,y,scale,(mpfr_ptr)0);
}

/* turns are exact binary64 inputs. Return the unwrapped phase. */
double node(double turn,const double *p,double *out){
    init(s);init(c);init(x);init(y);init(a);init(b);init(f);init(g);
    mpfr_set_d(x,turn,R);mpfr_mul_2ui(x,x,1,R);
    mpfr_sinpi(s,x,R);mpfr_cospi(c,x,R);
    out[0]=mpfr_get_d(c,R);out[1]=mpfr_get_d(s,R);
    mpfr_const_pi(f,R);mpfr_mul(f,f,x,R);mpfr_mul_ui(f,f,400,R);
    for(int i=0;i<80;i++){
        mpfr_set_d(a,p[i],R);mpfr_set_d(b,p[i+80],R);
        mpfr_mul(x,c,a,R);mpfr_mul(g,s,b,R);mpfr_sub(x,x,g,R);
        mpfr_ui_sub(x,1,x,R);
        mpfr_mul(y,c,b,R);mpfr_mul(g,s,a,R);mpfr_add(y,y,g,R);
        mpfr_atan2(g,y,x,R);mpfr_mul_2ui(g,g,1,R);
        mpfr_add(f,f,g,R);
    }
    double ans=mpfr_get_d(f,R);
    mpfr_clears(s,c,x,y,a,b,f,g,(mpfr_ptr)0);
    return ans;
}

/* A times B, with no library reductions or reassociation. */
void mul(int m,int k,int n,const double *restrict a,const double *restrict b,double *restrict o){
    for(int i=0;i<m;i++){
        double *u=o+i*n,*v=u+m*n;
        for(int j=0;j<n;j++) u[j]=v[j]=0;
        for(int h=0;h<k;h++){
            double ar=a[i*k+h],ai=a[i*k+h+m*k];
            const double *x=b+h*n,*y=x+k*n;
            for(int j=0;j<n;j++){
                u[j]+=ar*x[j]-ai*y[j];
                v[j]+=ar*y[j]+ai*x[j];
            }
        }
    }
}
