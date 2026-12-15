#include <cmath>
#include <complex>
using Z = std::complex<double>;
// Evaluate each finite Fourier polynomial by 8 interleaved Horner chains.
extern "C" void direct(int n, int m, int samples, const double *pos,
    const double* x, const double* y, const Z* data, double f0, double step, Z* image){
  constexpr double K=4*3.14159265358979323846/299792458.;
  constexpr int lanes=8;
  for(int i=0;i<n;i++){
    double dy=pos[1]-y[i];
    double yz=dy*dy+pos[2]*pos[2];
    for(int j=0;j<m;j++){
      double dx=pos[0]-x[j];
      double a=K*(std::sqrt(dx*dx+yz)-pos[3]);
      double cr=std::cos(a*step*lanes), ci=std::sin(a*step*lanes);
      double re[lanes]={},im[lanes]={};
      for(int k=samples-lanes;k>=0;k-=lanes){
        for(int l=0;l<lanes;l++){
          double u=re[l],v=im[l];
          re[l]=cr*u-ci*v+data[k+l].real();
          im[l]=ci*u+cr*v+data[k+l].imag();
        }
      }
      Z s(0,0),r=std::polar(1.,a*step);
      for(int l=lanes-1;l>=0;l--) s=s*r+Z(re[l],im[l]);
      image[i*m+j]+=std::polar(1.,a*f0)*s;
    }
  }
}
