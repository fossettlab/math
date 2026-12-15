# How much must survive between pulses?

Use the [Python environment](../preprints/streaming-sar/METHODS.md) from the paper. From the repository root run

```sh
python examples/pulse.py
python examples/pulse.py --lag 160 --samples 258
```

The default case drives the line filter with the single nonzero pulse from the coefficient self-test. The direct calculation evaluates the formula in Section VII at each lag. The recursive calculation updates the four groups in pulse order. The two printed errors have the same numerator, the norm of the difference over the 321 reference lines. Their denominators are respectively the direct output norm and input norm. The example excludes the subsequent decaying tail. Neither measurement alone verifies the worst-case bound.

The direct history count assumes a ring of complex128 samples and geometry computed on demand. The recursive counts use the actual NumPy arrays for history, poles and weights. Both exclude current inputs, outputs, temporary storage and runtime overhead. Only the history changes with the recordings. The fixed weights can outweigh the savings in history.

Changing either argument gives a storage calculation for a direct buffer only. New sampling geometry requires new coefficients and new bounds.

## Cross-checking the numerical bounds

Run each command separately from the repository root. The lower test allocates two dense complex matrices of about 1.7 GB each, in addition to the taps and library workspaces.

```sh
python examples/crosscheck.py lower
python examples/crosscheck.py gain
python examples/crosscheck.py upper
```

These floating-point checks use the archived projection and filter coefficients. They recompute the taps from the published geometry and use NumPy and SciPy in place of the Apple-specific kernels. The lower check uses FFT convolution and counts the positive eigenvalues of the shifted compressed Gram matrix via the signs of the one- and two-dimensional blocks in a pivoted Hermitian factorization. It never loads the signed factor. The gain check tests the reference on a uniform grid. The upper check constructs the phase grid with Brent’s method and evaluates the error of all row groups together. Both grid checks require positive definite slack at every node.

The checks can reveal inconsistencies in the implementation. They do not enclose floating-point errors. For the error allowances and residual tests see the [certificate instructions](../preprints/streaming-sar/METHODS.md#finite-certificate).

## Reproducing the tables and recorded examples

Run `python examples/check_release.py` to check local Markdown links, verify certificate hashes and regenerate both paired CPU tables from archived timings. This does not benchmark your machine.

Add `--study` to compare the forecast table and the integer counts at each filter size. Add `--data /path/to/records` to replay the six radar files described in the [methods](../preprints/streaming-sar/METHODS.md). The script works in a temporary copy. It requires exact table and replay matches, so differences in floating-point libraries can trigger a failure even when the printed paper values agree.
