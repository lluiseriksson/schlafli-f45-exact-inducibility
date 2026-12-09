# Exact Inducibility of $F_{45}$ via the 27-Line Cubic-Surface Graph $\overline{\mathrm{Schl\ddot{a}fli}(27)}$

[![CI](https://github.com/lluiseriksson/schlafli-f45-exact-inducibility/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/schlafli-f45-exact-inducibility/actions/workflows/ci.yml)

**Companion Verification Artifact for AIRR Record [`ARR-2026-0Y4M6XHVND99W899`](https://airr.science/papers/ARR-2026-0Y4M6XHVND99W899/)**  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`)  
**License:** MIT

## Main Results Verified

This repository contains the complete, self-contained, zero-float rational/integer certificates and standalone `Init`-only Lean 4.36.0 formalization resolving the exact inducibility problem for the 6-vertex graph $F_{45}$ ($C_4$ with two adjacent pendant edges, vertex-edge set $\{01,02,04,13,15,23\}$), left open in Bodnár–Gao–León–Liu–Pikhurko–Sun (`arXiv:2606.00290v2`, 2026) and Bo Zhang (`Hexagon:2612.00672v1`, 2026) and conjectured to be attained by the iterated blow-up of $\overline{\mathrm{Schl\ddot{a}fli}(27)} = \mathrm{SRG}(27,10,1,5)$ in Eriksson (`ARR-2026-27A64C46KD9C49M9`, 2026):

1. **Theorem 1 (Unconditional Exact Inducibility):**
   $$\lambda_{F_{45}} = \frac{345{,}600}{7{,}174{,}453} = \frac{25{,}600 / 531{,}441}{1 - 27^{-5}} \approx 0.04817091979017965,$$
   uniquely attained by the iterated balanced blow-up of $\overline{\mathrm{Schl\ddot{a}fli}(27)}$ ($|W(E_6)| = 51{,}840$).
2. **Theorem 2 (Zero-Gap $K_4$-Free Exact Inducibility):**
   $$\lambda_{F_{45}}^{K_4\text{-free}} = \frac{25{,}600}{531{,}441} = \frac{2^{10}\cdot 5^2}{3^{12}} \approx 0.04817091643286837,$$
   with an exact zero-gap $N=7$ rational $LDL^T$ flag-algebra certificate (`39/39` strictly positive definite blocks, `168/168` support graphs exact, `517/517` non-support $K_4$-free graphs with strictly positive slack) and unique finite-$n$ extremal balanced blow-up $\overline{\mathrm{Schl\ddot{a}fli}(27)}[E]$ for sufficiently large $n$.
3. **Theorem 3 (Measurable Vertex-Maximality with Arbitrary Internal Graphons):**
   For every measurable attachment $\alpha \in [0,1]^{27}$ and arbitrary internal graphons $U_1,\dots,U_{27}$, the $W(E_6)$-invariant SOS-Bernstein certificate (`certs/D_full_WE6_exact_cert.json`, `5,486` orbits partitioning all $2^{27} = 134{,}217{,}728$ corners) establishes $D_{\mathrm{full}}(\alpha) \le 5760 - \frac{4747}{64}(1 - p_{\mathrm{canon}}(\alpha))$.
4. **Theorem 4 (Exact $L^2$-Strict Concavity of Blow-Up Optimization):**
   On $\{w \in \Delta_{27} : \|w - w^*\|_2 \le \frac{7}{100}\}$, $F(w) = P_{\mathrm{Sch}}(w) + \lambda_0\sum_{i=1}^{27} w_i^6$ satisfies $(F(w^*+u)-F(w^*))/\|u\|_2^2 < -\frac{9}{1000} < 0$, certified via `__int128` zero-float Gershgorin bounds (`c_3 <= 566/100`, `c_4 <= 21`, `c_5 <= 205`, `c_6 <= 4320`).

## Reproducing All Verifications

```bash
# 1. Lean 4.36.0 (36 theorems, Init-only, -DwarningAsError=true, 0 sorry, 0 native_decide)
cd lean
lean -DwarningAsError=true -o SchlafliF45Inducibility.olean SchlafliF45Inducibility.lean
LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean
cd ..

# 2. Pure Python stdlib zero-float AST-audited verifier (8/8 suites)
python3 scripts/verify_all_zero_float.py

# 3. Zero-float C verifiers (64-bit integer W(E6) 5,486-orbit SOS-Bernstein, int128 L2 Gershgorin, Link-3)
gcc -O3 -fopenmp scripts/verify_D_full_orbits_exact.c -o verify_D_full_orbits_exact && ./verify_D_full_orbits_exact
gcc -O3 -fopenmp scripts/verify_L2_gershgorin_exact.c -o verify_L2_gershgorin_exact && ./verify_L2_gershgorin_exact
gcc -O3 scripts/exact_M_clean_onesided.c -o exact_M_clean_onesided && ./exact_M_clean_onesided
```

## Artifact Inventory

| Path | Description |
|---|---|
| `lean/SchlafliF45Inducibility.lean` | 36 formally verified theorems in standalone `Init`-only Lean 4.36.0 |
| `lean/AuditAxioms.lean` | `#print axioms` audit across all 36 theorems |
| `scripts/verify_all_zero_float.py` | AST self-audited pure `int`/`Fraction` verifier (8/8 suites) |
| `scripts/verify_D_full_orbits_exact.c` | Zero-float 64-bit integer verifier for `D_full_WE6_exact_cert.json` |
| `scripts/verify_L2_gershgorin_exact.c` | Zero-float `__int128` Gershgorin verifier for `L3/L4/L5_int64.bin` |
| `scripts/exact_M_clean_onesided.c` | Exhaustive integer verifier for Link-3 one-sided perturbation bounds |
| `certs/n7_F45_K4free_ZERO_GAP_cert.json` | Exact rational $N=7$ zero-gap $K_4$-free $LDL^T$ flag-algebra certificate |
| `certs/n7_F45_exact_cert.json` | Exact integer $N=7$ unconditional $R^T R$ flag-algebra certificate |
| `certs/D_full_WE6_exact_cert.json` | $W(E_6)$-compressed 5,486-orbit SOS-Bernstein certificate |
| `certs/C5_4block_exact_cert.json` | Exact rational 4-block ($C_5, P_5, \mathrm{bull}, (2,2,2,3,3)_1$) concentration certificate |
| `certs/R5_concentration_exact_cert.json` | Exact rational $R_5 = P_4 \sqcup K_1$ concentration duals |
| `certs/L2_concavity_exact_cert.json` + `L3/L4/L5_int64.bin` | Exact integer $\mathbf{1}^\perp$-projected $L^2$-concavity certificate |
