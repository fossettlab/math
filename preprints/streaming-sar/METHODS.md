# Minimum Streaming State for Sampled Oscillatory Filters

The TeX source, archived numerical summaries and figure data build the article without a network connection. The measured phase histories are upstream datasets and are not redistributed. The small projection and rational-model arrays in certificate are numerical witnesses for the fixed line-output problem.

## Build

Use TeX Live with IEEEtran, amsmath, amsthm, pgfplots and latexmk. Run from the directory containing paper.tex.

```sh
latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=build paper.tex
```

Use a fresh unpacked copy when recomputing experiments. Running the numerical scripts replaces generated data and timing files. The published comparisons use the archived traces. They are deterministic except for timing, and small differences in floating point arithmetic can change pivot choices or margins.

## Environment and scalar examples

The Arm tests used Python 3.13, the Xeon tests Python 3.12. Both used NumPy 2.5.5 and SciPy 1.18.1. Keep assertions enabled. The following commands assume a POSIX shell.

```sh
python3 -m venv .venv
. .venv/bin/activate
python -m pip install numpy==2.5.5 scipy==1.18.1
export OPENBLAS_NUM_THREADS=1 VECLIB_MAXIMUM_THREADS=1 OMP_NUM_THREADS=1 MKL_NUM_THREADS=1
python check.py
python study/experiment.py
python study/forecast.py
python native/report.py
```

The spectrum calculation uses complete lag triangles and double precision. Counts use strict inequalities. The margin in counts.dat is the minimum threshold distance over all three series at each size. Gauss--Legendre orders 64 and 128 check the integrated density. The forecast calculation uses the first twice-the-lag output rows for every basis drive of one lag interval. Its stored state matrix bounds the remaining output energy. The parity check and timing experiments have separate error criteria.

## Recorded phase histories

The two SHA-256 manifests pin the source files at an immutable RITSAR commit. The acquisition script verifies both cached and fetched bytes and never replaces existing files. Supply a directory with the six files or allow retrieval from the recorded public URLs. Run the following in a separate copy to retain the archived results.

```sh
python native/fetch.py data
c++ -std=c++17 -O3 -ffp-contract=off -shared -fPIC native/interp.cpp -o native/interp.so
python native/data.py data
python native/benchmark.py data
python native/profile.py data
python native/width.py data
python native/residual.py data
python native/lines.py data
```

The benchmark writes native/results.json. To repeat the other host comparison, run the same benchmark on a second machine in its own unpacked copy, then copy its results.json to native/compute2.json on the first and run python native/report.py. Verify the order of the two hosts before using the generated table. The archived Xeon run used a single scheduled CPU core and GCC 11.5. Both runs limited BLAS concurrency. Wall times include allocations, coefficient construction, FFTs, pixel updates and final expansion. The reference array, trajectory, frequency axis, input arrays and common grid are already resident. The tests use a pulse-order loop on resident data. They do not test device transfers, physical acquisition deadlines or peak process memory. Recorded timing includes all trials. Comparisons pair runs by repetition within a processor and transform length.

The spotlight input contains 117, 117, 118 and 117 pulses in file order. All 424 frequencies are used for each. The per-file images use full geometry for row selection and the corresponding subset of pulses for accumulation. The reference uses the measured frequencies. The FFT grid assumes equal frequency spacing between the endpoints. The thin implementation computes the SVD of the conjugate transpose of the triangular factor of the steering adjoint. Row sets are archived. The steering transpose and adjoint give equivalent pivot norms in exact arithmetic. The uniform control uses 64 rounded evenly spaced indices and the same unregularized square interpolation. Other regularized schemes may behave differently.

The width test uses the full FFT as comparator at each field of view. The profile and combined accuracy use direct spherical summation. The residual program accumulates the full squared matrix norm in pulse blocks and compares the reconstructed image with the independent streaming result. Its ratio field uses the gain attained on the recorded data alone. The report program uses the stronger lower bound from a single row norm for the paper. Neither computation encloses roundoff. The timing and accuracy comparisons are descriptive and use a single scene.

The line-output experiment uses 258 indexed samples from each pulse, including all 1999 Sandia pulses with little-endian signed 16-bit I and Q. This index replay assigns no physical frequency calibration to Sandia. The program computes the direct reference by linear convolution, checks the dense recurrence through 320 additional lines and sums the homogeneous decay by a geometric Gram matrix. A separate range FFT comparator accumulates all pending lines. The remaining-tail upper field uses a looser geometric inequality. The infinite field uses the Gram sum. This test and the native spotlight test describe different operators.

## Sandia RVR spotlight comparison

Run native/fetch.py as above. The Sandia files and their SHA-256 digests are listed in flight2/sandia.json. Use separate copies for each CPU. Keep the single-thread settings above.

```sh
c++ -std=c++17 -O3 -ffp-contract=off -shared -fPIC flight2/direct.cpp flight2/interp.cpp -o flight2/interp.so
python flight2/rvr.py data
python flight2/test_rvr.py data
```

The first script rotates the stored vectors into a basis with z along the normalized plane normal and y along its cross product with the central vector. The x direction is y cross z. The range is the vector norm. Each of the 1800 frequencies uses the endpoint convention of the [reader](https://github.com/dm6718/RITSAR/blob/0e36d2ed50a92304c9b2c92ad1e1e46e042011e5/ritsar/phsRead.py). The frequency offset runs from zero through 1800 times chirp rate divided by sampling rate, inclusive. Case A uses the [AU2 field units](https://github.com/dm6718/RITSAR/blob/0e36d2ed50a92304c9b2c92ad1e1e46e042011e5/examples/data/Sandia/au2_filedefinition.doc). Case R divides both starting frequency and chirp rate by twice pi. No residual video phase correction was applied. The two spatial grids differ. Each direct image uses eight interleaved Horner chains. The control prints relative disagreement with explicit exponentials on the Cartesian product of indices 0, 48 and 95.

The second script uses the same row selection and interpolation code as GOTCHA. Each repetition rotates the four timed cases by one place and checks exact equality to that host's untimed image. The 2048-point case is diagnostic only. To pool the outputs, place the Arm au2.json and reader.json in flight2 and give their Xeon counterparts the prefix xeon-. Run python flight2/report.py to regenerate flight2/paired.tex. The report checks the peak index and timing completeness. Timing variability and differences in selected rows across platforms are retained.

## Finite certificate

Run the checks in a fresh copy on an Apple Silicon host with Apple clang, MPFR and GMP under /opt/homebrew. The ARM64 product kernel is architecture specific. The computation needs several GiB of memory and generates a signed factor of about 1.6 GiB. It does not require a GPU.

```sh
(cd certificate && PYTHON="$(command -v python)" bash test.sh)
```

The input manifest pins source and witness bytes. The factor is regenerated from the supplied projection. Its construction is a numerical proposal. Eight workers verify all lower triangular tiles, including diagonal blocks, using the ordered product kernel. The residual test checks both the signs and the numerical defect of the proposed factor. A different machine may propose different factors. The signed count and the verified inequalities are the acceptance criteria. The gain calculation tests a uniform cosine grid and a separate lower witness. The upper test verifies joint error over four row groups on a rational phase grid. The ledger and margins scripts use rational arithmetic for scalar margins. The computational deductions depend on the numerical premises stated in the article and correct functioning of the compiler, hardware and numerical libraries. These routines do not verify a deployed floating-point kernel.

The [reference outputs](results/certificate/) record a full run of test.sh from a separate copy using the same implementation. The signed factor has 6,039 positive and 4,201 negative directions. The recurrence uses 9,024 coordinates. The rational upper bound on relative induced error is 2335/46904, about 4.9783%. The JSON files record results only. Recompute the factor and residuals to check the numerical premises.

## Impulse example

The [worked example](../../examples/README.md) uses the Section VII taps and the deterministic frequency vector from certificate/stream.py. Run python examples/pulse.py from the repository root. The direct calculation evaluates each tap on demand. The demonstration measures array sizes and finite-interval error. The certificate treats all inputs and includes the infinite tail.

## Lean

From the repository root enter lean, run lake exe cache get, then lake build. The [proof map](../../lean/streaming-sar/README.md) records the precise scope of each module. The [second build](../../lean/topology/README.md) checks the continuous cut lower bound with the HamSandwich theorem dependency on Lean 4.28.0. It ran on a Linux CPU. The formal checks cover parts of Sections II and VII. The general spectral estimates and numerical witnesses remain external.

## Independent numerical implementation

The [cross-check](../../examples/README.md#cross-checking-the-numerical-bounds) evaluates the same fixed inputs in complex128 arithmetic. It evaluates every reference lag individually. FFT compression followed by a pivoted Hermitian factorization produced 6,039 positive directions at the shift 0.085. The uniform gain grid and the equal-phase error grid each have 4,096 nodes. The gain witness at uniform index 77 has norm about 5.72639. A node cap of 5.75 gives an interpolated reference cap of about 5.79357 by the cosine inequality in Section VII. The largest phase gap in the error test was about 0.70870 radians. These measurements are diagnostic. They share input arrays and research authorship with the residual-based calculation.

## Tool and computational resource disclosure

Codex generated the code, mathematical text and reproduction instructions. CPU benchmarks ran on Apple Silicon and on an Intel Xeon Gold 6548Y+ core on Compute2. Energy and monetary cost were unmeasured.
