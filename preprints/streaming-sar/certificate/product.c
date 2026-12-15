/* Fixed order complex matrix product, four by four output tiles.
   Arrays use separate real and imaginary planes. */
#include <arm_neon.h>
#include <float.h>
#include <fenv.h>
_Static_assert(DBL_MANT_DIG==53 && FLT_RADIX==2 && FLT_EVAL_METHOD==0,"double");
int ready(void){
    volatile double v=DBL_MIN;
    return fegetround()==FE_TONEAREST && v/2>0;
}
typedef float64x2_t vec;
#define STEP(i) { \
 double x=a[(r+i)*k+h],y=a[(r+i+m)*k+h]; \
 u[i]=vfmsq_n_f64(vfmaq_n_f64(u[i],br,x),bi,y); \
 v[i]=vfmaq_n_f64(vfmaq_n_f64(v[i],br,y),bi,x); \
 w[i]=vfmsq_n_f64(vfmaq_n_f64(w[i],cr,x),ci,y); \
 z[i]=vfmaq_n_f64(vfmaq_n_f64(z[i],cr,y),ci,x); }
int multiply(int m,int k,int n,const double *a,const double *b,double *out){
    if(!ready()||m%4||n%4||k<1) return 0;
    for(int j=0;j<n;j+=4) for(int r=0;r<m;r+=4){
        vec u[4]={0},v[4]={0},w[4]={0},z[4]={0};
        for(int h=0;h<k;h++){
            const double *p=b+h*n+j;
            vec br=vld1q_f64(p),bi=vld1q_f64(p+k*n);
            vec cr=vld1q_f64(p+2),ci=vld1q_f64(p+k*n+2);
            STEP(0) STEP(1) STEP(2) STEP(3)
        }
        for(int i=0;i<4;i++){
            double *o=out+(r+i)*n+j;
            vst1q_f64(o,u[i]);vst1q_f64(o+m*n,v[i]);
            vst1q_f64(o+2,w[i]);vst1q_f64(o+m*n+2,z[i]);
        }
    }
    return 1;
}
