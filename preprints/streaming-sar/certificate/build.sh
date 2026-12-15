set -eu
clang -std=c11 -O3 -fno-fast-math -ffp-contract=off -I/opt/homebrew/include -L/opt/homebrew/lib -dynamiclib enclosure.c -lmpfr -lgmp -o enclosure.dylib
clang -std=c11 -O3 -fno-fast-math -ffp-contract=off -dynamiclib product.c -o product.dylib
