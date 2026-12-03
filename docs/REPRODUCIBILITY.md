# Reproducibility Guide

## 1. Pure-Python Zero-Trust Verification Suite (`< 10 s`)
```bash
python3 code/verify_all.py
```

## 2. Reproducing the C++17 + CP-SAT Component-Box Pipeline ($B = 10^{12}..10^{16}$)
```bash
g++ -O3 -std=c++17 code/dyadic_cascade_reducer.cpp -o /tmp/dyadic_cascade_reducer
/tmp/dyadic_cascade_reducer 100000000000000 /tmp/surv_1e14.txt
python3 code/cpsat_box_certifier.py --survivors /tmp/surv_1e14.txt --mode upn --bound 100000000000000
```
For GMP-backed engines (`code/solve_box_exact.cpp`, `code/verify_omega13_unbounded.cpp`, `code/fixed_a_fast.cpp`):
```bash
g++ -O3 -std=c++17 -fopenmp code/verify_omega13_unbounded.cpp -lgmpxx -lgmp -o /tmp/verify_omega13
```

## 3. Cryptographic Integrity Check
```bash
sha256sum -c SHA256SUMS.txt
```
