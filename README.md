# Exact $K_4$-Free Inducibility, Sharp $N=7$ Flag-Algebra Bounds, and Variational Local Exactness for $F_{45}$ via the 27-Line Cubic-Surface Graph

[![CI](https://github.com/lluiseriksson/schlafli-f45-exact-inducibility/actions/workflows/ci.yml/badge.svg)](https://github.com/lluiseriksson/schlafli-f45-exact-inducibility/actions/workflows/ci.yml)

**Companion Verification Artifact for AIRR Record [`ARR-2026-0Y4M6XHVND99W899`](https://airr.science/papers/ARR-2026-0Y4M6XHVND99W899/)**  
**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden; `editor@airr.science`)  
**License:** MIT

## Main Results Verified

This repository contains the complete, self-contained, zero-float rational/integer certificates and standalone `Init`-only Lean 4.36.0 formalization for the inducibility of the 6-vertex graph $F_{45}$ ($C_4$ with two adjacent pendant edges, edge set $\{01,02,04,13,15,23\}$), left open in Bodnár–Gao–León–Liu–Pikhurko–Sun (`arXiv:2606.00290v2`, 2026) and Bo Zhang (`Hexagon:2612.00672v1`, 2026) and conjectured to be attained by the iterated blow-up of $B = \overline{\mathrm{Schl\ddot{a}fli}(27)} = \mathrm{SRG}(27,10,1,5)$ in Eriksson (`ARR-2026-27A64C46KD9C49M9`, 2026):

1. **Theorem 1.1 (Unconditional Exact $K_4$-Free Inducibility & Finite-$n$ Uniqueness):**
   $$\lambda_{F_{45}}^{K_4\text{-free}} = \frac{25{,}600}{531{,}441} = \frac{2^{10}\cdot 5^2}{3^{12}} \approx 0.04817091643286837,$$
   with an exact zero-gap $N=7$ rational $LDL^T$ flag-algebra certificate (`39/39` strictly positive definite blocks, `168/168` support graphs exact, `517/517` non-support $K_4$-free graphs with strictly positive slack), unique graphon extremizer $B[E]$, and self-contained finite-$n$ balanced blow-up uniqueness via an exact quadratic imbalance step ($\Delta Q \ge 10$) for all sufficiently large $n$.
2. **Theorem 1.2 (Sharp Unconditional General Bounds & Structural Concentration):**
   $$\lambda_0 := \frac{345{,}600}{7{,}174{,}453} \le \lambda_{F_{45}} \le \lambda_{\mathrm{cert}} < \lambda_0 + 1.1185 \times 10^{-8},$$
   closing $>99.9998\%$ of the open gap above Zhang's $0.041199$ lower bound, together with exact rational lower bounds on $p_{\mathrm{lab}}(C_5, W) \ge 0.0017553$, 4-block PSD variance dominance ($C_5, P_5, \mathrm{bull}, (2,2,2,3,3)_1$), and full 16-bucket invariant dominance $Q_{31} - \frac{1}{60}M_{16} \succ 0$ on Block 31.
3. **Theorem 1.3 (Measurable Vertex-Maximality with Arbitrary Internal Graphons):**
   Classifying all four modular placement shapes of $F_{45}\setminus\{x\}$ — $(1,1,1,1,1)$, $(2,1,1,1)$, $(4,1)$, and $(5)$ — and applying an exact edge-by-edge SOS-Bernstein multilinearization compressed over all `5,486` $W(E_6)$ orbits of $\{0,1\}^{27}$ (`certs/D_full_WE6_exact_cert.json`), proves $D_{\mathrm{full}}(\alpha) \le 5760 - \frac{4747}{64}(1 - p_{\mathrm{canon}}(\alpha))$ for all three crossing shapes across arbitrary internal graphons $H_1,\dots,H_{27}$, plus the universal single-part $(5)$-module bound $d_{(5)}(x; w^*) < 2.26 \times 10^{-7}$.
4. **Theorem 1.4 (Strict $L^2$-Concavity & Variational Local Exactness):**
   Proves strict $L^2$-concavity of $F(w) = P_{\mathrm{Sch}}(w) + \lambda_0\sum_{i=1}^{27} w_i^6$ on $\|w - w^*\|_2 \le 7/100$ ($c_F(7/100) > 9/1000$, $c_F(3/100) > 48/100$, $c_F(1/1000) > 67/100$) via `__int128` zero-float Gershgorin bounds, and proves that every extremal graphon $W \in \mathcal{W}_0$ admitting a measurable 27-partition with $\max_i |w_i - \frac{1}{27}| \le \frac{1}{200}$ and $e_{\mathrm{bad}}^{\mathrm{ord}}(W; \mathcal{P}) \le 1.5\times 10^{-6}$ satisfies $e_{\mathrm{bad}}^{\mathrm{ord}} = 0$, $w = w^*$, $p(F_{45}, W) = \lambda_0 = \frac{345{,}600}{7{,}174{,}453}$, and $W = B[H_1,\dots,H_{27}]$ with each $H_i$ itself extremal. Global unconditional exactness ($\lambda_{F_{45}} = \lambda_0$) is stated transparently as **Conjecture 1.5**.

## Reproducing All Verifications

```bash
# 1. Lean 4.36.0 (40 theorems, Init-only, -DwarningAsError=true, 0 sorry, 0 native_decide)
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
| `lean/SchlafliF45Inducibility.lean` | 40 formally verified theorems in standalone `Init`-only Lean 4.36.0 |
| `lean/AuditAxioms.lean` | `#print axioms` audit across all 40 theorems |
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
