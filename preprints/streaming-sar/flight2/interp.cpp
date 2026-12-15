#include <cmath>
#include <complex>
#include <cstddef>
using Z = std::complex<double>;
constexpr double C=299792458.0;
constexpr double K=4*3.14159265358979323846/C;

// All designs use the same interpolation and accumulate in pulse order.
extern "C" void accumulate(int rows, int cols, int n, const double *p,
    const double *xs, const double *ys, const Z *z, double step,
    double center, Z *image) {
  for (int i=0;i<rows;i++){
    double dy=p[1]-ys[i];
    double yz=dy*dy+p[2]*p[2];
    for(int j=0;j<cols;j++){
      double dx=p[0]-xs[j];
      double r=std::sqrt(dx*dx+yz)-p[3];
      double t=2*r*step*n/C;
      auto m=static_cast<int>(std::floor(t));
      double u=t-m;
      auto at=[&](int index){return z[static_cast<unsigned>(index)&(n-1)];};
      Z a=at(m-1)*(-u*(u-1)*(u-2)/6)+at(m)*((u+1)*(u-1)*(u-2)/2)
          +at(m+1)*(-(u+1)*u*(u-2)/2)+at(m+2)*((u+1)*u*(u-1)/6);
      image[i*cols+j]+=std::polar(1.,K*center*r)*a;
    }
  }
}
