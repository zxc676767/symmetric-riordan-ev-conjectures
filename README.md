# Orthogonal–Symplectic Weyl Duality and Complete Resolutions of Symmetric Group Character Conjectures

This repository contains the complete LaTeX manuscript (`main.tex`), a **16,157-line machine-checked formalization in Lean 4.37.1 + Mathlib4** (`lean/`, with **40 axiom-audited theorems, propositions, and lemmas**, **0 `sorry`**, **0 `admit`**, **0 `native_decide`**, **0 custom axioms**, and **0 compiler warnings**), and a **standalone zero-dependency Rust verification suite** (`scripts/verify_symmetric_riordan_ev.rs`) resolving general-rank and generating-function open problems of **Tewodros Amdeberhan** (*MathOverflow 442499*) and **David J. Hemmer, Armin Straub, and Karlee J. Westrem** (*Electronic Journal of Combinatorics* **33**(1), 2026, Paper P1.57, 17 pp., `doi:10.37236/14401`; `arXiv:2509.02796`).

> **Context & Prior Low-Rank Work**: Ranks $N = 1$ and $N = 2$ were studied via symmetric-function specialization by S. Patel (2026, MathDB Problem 370115 Solution 1, for $N = 1$ Conjecture 2.3 and $\gcd(\lambda) > 1$ scale invariance) and H. Ma and W. Zhang (Nov 2026, `doi:10.5281/zenodo.24415599`, for $N = 1$ Conjecture 6.1 and paper proofs of the $N = 2$ equalities, with Lean 4 for $N = 1$). Higher-rank $N \ge 3$ classifications and the closed $N = 2$ rational generating function $H_2(t)$ remained open; this repository establishes general-$N$ Orthogonal–Symplectic Weyl Constant-Term Duality for all $N \ge 0$, the complete all-rank `N ∈ {1, 2}` classification and universal $+8$ counterexample family for Question 2.2, the Lean-verified 14th-degree Gorenstein palindromic rational closed form of $H_2(t)$ and its $n = 7$ odd-parity phase transition, and the Langlands-dual infinite $q$-product adjoint integral formulation of Conjecture 6.2.

---

## Main Mathematical Results

For a partition $\lambda = (\lambda_1, \dots, \lambda_\ell) \vdash n$, let $\mathrm{Ev}(\lambda)$ be the $2^{\ell(\lambda)}$-element indexed family of partitions of $2n$ obtained by independently either doubling a part ($k \mapsto 2k$) or duplicating it ($k \mapsto (k, k)$), and compare the signed even-row sum and unsigned even-column sum:

$$\operatorname{LHS}(N, \lambda) = \sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} (-1)^{\ell(\tilde{\lambda})} \sum_{\mu \in \mathcal{R}_{2N+1}(2n)} \chi^\mu_{\tilde{\lambda}}, \qquad \operatorname{RHS}(N, \lambda) = \sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} \sum_{\mu \in \mathcal{C}_{2N}(2n)} \chi^\mu_{\tilde{\lambda}}.$$

1. **Theorem 1.3 — Orthogonal–Symplectic Weyl Constant-Term Duality (`WeylDuality.lean`)**:
   Establishes exact division-free Laurent constant-term formulas over an $N$-torus for all $N \ge 0$ and all $\lambda \vdash n$, identifying $\operatorname{LHS}(N,\lambda)$ and $\operatorname{RHS}(N,\lambda)$ with $SO(2N+1)$ (type $B_N$) and $USp(2N)$ (type $C_N$) Weyl constant terms of adjoint trace products.
2. **Theorem 1.5 — Complete Proof of Conjecture 2.3 & Universal Scale Invariance (`MainTheorems.lean`)**:
   Proves Conjecture 2.3 ($\operatorname{LHS}(1,\lambda) = \operatorname{RHS}(1,\lambda) = \sum_{\tilde{\lambda}\in\mathrm{Ev}(\lambda)} \chi^{(n,n)}_{\tilde{\lambda}}$) for **all** partitions $\lambda \vdash n$, establishes the closed univariate constant-term formula
   $$\operatorname{LHS}(1,\lambda) = 2^{\ell(\lambda)} [u^0]\!\left((1 - u)\prod_{k\in\lambda}(u^{-k} + 1 + u^k)\right),$$
   and proves universal scale invariance $\operatorname{LHS}(1, c \cdot \eta) = 2^{\ell(\eta)} [u^0]\prod_{k\in\eta}(u^{-k} + 1 + u^k)$ for all $c \ge 2$ and all $\eta \vdash m$.
3. **Theorem 1.6 — Complete Affirmative Proof of Question 2.2 & Question 2.1 at $N = 2$ (`MainTheorems.lean`)**:
   Proves $\operatorname{LHS}(2,\lambda) = \operatorname{RHS}(2,\lambda)$ for **all** partitions $\lambda \vdash n$ via the injective root-lattice homomorphism $A(e_0, e_1) = (e_0 + e_1, e_0 - e_1)$ realizing $B_2 \cong C_2$ ($\mathfrak{so}_5 \cong \mathfrak{sp}_4$).
4. **Theorem 1.7 — Top-Row Reduction, Sharp Threshold $n \le 2N+1$, & Complete Dichotomy for Question 2.2 (`MainTheorems.lean`)**:
   Proves $\sum_{\tilde{\lambda}\in\mathrm{Ev}(\lambda)} (-1)^{\ell(\tilde{\lambda})} \chi^{(n,\nu)}_{\tilde{\lambda}} = 2^{\ell(\lambda)} \chi^\nu_\lambda$, establishes $\operatorname{LHS}(N,\lambda) = \operatorname{RHS}(N,\lambda)$ for all $N \ge 0$ and all $n \le 2N + 1$, and exhibits the universal counterexample family $\lambda_N = (2N-1, 2, 1) \vdash 2N + 2$ for every $N \ge 3$ with constant discrepancy $\operatorname{LHS}(N,\lambda_N) - \operatorname{RHS}(N,\lambda_N) = 0 - (-8) = +8$. Consequently, for $N \ge 1$, universal partition-wise equality holds **if and only if $N \in \{1, 2\}$**.
5. **Theorem 1.8 — Complete Proof of Conjecture 6.1 (`GeneratingFunctions.lean`)**:
   Proves $\sum_{\lambda \vdash n} z_\lambda^{-1} \operatorname{LHS}(1,\lambda) = \sum_{\lambda \vdash n} z_\lambda^{-1} \operatorname{RHS}(1,\lambda) = \binom{n/2 + 2}{2}$ for even $n$ and $0$ for odd $n$, with rational generating series $(1 - t^2)^{-3}$.
6. **Theorem 1.9 — $N = 2$ Molien–Weyl Series, Gorenstein Rational Generating Function, & Odd-Parity Phase Transition (`GeneratingFunctions.lean`)**:
   Proves the exact 10-weight $Sp(4)$ Molien–Weyl inverse-square product formula and formally proves in Lean 4 the 14th-degree Gorenstein palindromic rational generating function
   $$H_2(t) = \frac{1 - 2t^3 + 2t^4 + 3t^6 - 2t^7 + 3t^8 + 2t^{10} - 2t^{11} + t^{14}}{(1 - t^2)^3 (1 - t^3)^2 (1 - t^4)^4 (1 - t^6)},$$
   together with its odd-parity phase transition from $0, 0, 0$ at $n \in \{1, 3, 5\}$ to $2, 10, 36, 104, \dots$ ($> 0$ for every odd $n \ge 7$).
7. **Theorem 1.10 — Amdeberhan's $q$-Series Conjecture 6.2 (`GeneratingFunctions.lean`)**:
   Formally proves in Lean 4 Conjecture 6.2 identically to all orders in $\mathbb{Q}[[q]]$ for $N \in \{1, 2\}$ and up to order $q^{2N+1}$ for every $N \ge 0$, together with the general-rank Langlands-dual infinite $q$-product adjoint constant-term representations over $SO(2N+1)$ (type $B_N$) and $USp(2N)$ (type $C_N$) for all $N \ge 0$ (`conjecture_6_2_orthogonal_product` and `conjecture_6_2_symplectic_product`), while the standalone Rust suite verifies exact $N = 3$ cancellation $\mathcal{Q}^{\operatorname{LHS}}_3(q) = \mathcal{Q}^{\operatorname{RHS}}_3(q)$ through $q^{24}$ ($c_3(24) = 2{,}080{,}060$).

---

## Repository Structure

```text
.
├── main.tex                                      # Publication-ready amsart LaTeX manuscript
├── lean/
│   ├── lakefile.toml                             # Lake package config (Mathlib4 v4.37.1)
│   ├── lean-toolchain                            # leanprover/lean4:v4.37.1
│   ├── SymmetricRiordanEv.lean                   # Root library import (10 lines)
│   └── SymmetricRiordanEv/
│       ├── Defs.lean                             # Partitions, Frobenius characters, Ev(λ), Laurent polynomials (937 lines)
│       ├── WestremEv.lean                        # Power-sum factorizations & first-row vanishing (534 lines)
│       ├── Alternant.lean                        # Vandermonde alternants & division-free bialternant expansion (1,189 lines)
│       ├── CharacterDuality.lean                 # Maya diagrams, Murnaghan-Nakayama equivalence & sign duality (1,384 lines)
│       ├── WeylDuality.lean                      # Theorem 1.3: Orthogonal-Symplectic Weyl Constant-Term Duality (3,538 lines)
│       ├── MainTheorems.lean                     # Theorems 1.5, 1.6, 1.7: Conjecture 2.3, N=2, threshold & dichotomy (2,165 lines)
│       ├── GeneratingFunctions.lean              # Theorems 1.8, 1.9(a)-(b), 1.10(a)-(c): Conj. 6.1, H_2(t), Conj. 6.2 (6,134 lines)
│       └── AxiomAudit.lean                       # Compile-time #guard_msgs in #print axioms audit (40 theorems, 266 lines)
├── scripts/
│   └── verify_symmetric_riordan_ev.rs            # Standalone zero-dependency Rust verification suite (through q^24)
├── .github/workflows/verify.yml                  # CI pipeline (Lean 4 + Rust + TeX Live pdflatex)
└── LICENSE                                       # MIT License
```

---

## Formal Verification Mapping Table

Every theorem listed below (all 40 main theorems, numbered propositions and lemmas, and character-equivalence theorems) is audited in `lean/SymmetricRiordanEv/AxiomAudit.lean` via `#guard_msgs in #print axioms` and depends **only** on Lean's standard foundational axioms `[propext, Classical.choice, Quot.sound]`:

| Paper Result / Specification | Lean 4 Theorem Identifier | File |
| :--- | :--- | :--- |
| Frobenius character zero-padding invariance | `SymmetricRiordanEv.chi_eq_frobeniusEval` | `Defs.lean` |
| Partition conjugation involution $(\mu')' = \mu$ | `SymmetricRiordanEv.conj_conj` | `CharacterDuality.lean` |
| Paired-row characterization of $\mathcal{C}_{2N}(2n)$ | `SymmetricRiordanEv.mem_Rc_set_iff_paired` | `CharacterDuality.lean` |
| Murnaghan–Nakayama rim-hook recurrence | `SymmetricRiordanEv.charList_cons_eq_sum_maya` | `CharacterDuality.lean` |
| Transpose character sign duality | `SymmetricRiordanEv.chi_conj` | `CharacterDuality.lean` |
| Lemma 2.1 (Signed $\mathrm{Ev}(\lambda)$ power sums) | `SymmetricRiordanEv.sum_Ev_signed_pSum` | `WestremEv.lean` |
| Lemma 2.1 (Unsigned $\mathrm{Ev}(\lambda)$ power sums) | `SymmetricRiordanEv.sum_Ev_unsigned_pSum` | `WestremEv.lean` |
| Proposition 2.2 (Division-free Weyl bialternant) | `SymmetricRiordanEv.vdmPoly_mul_symm_eq_sum_alternant` | `Alternant.lean` |
| Proposition 2.2(a) ($Sp(2N)$ Schur constant term) | `SymmetricRiordanEv.ct_sympEval_alternant` | `WeylDuality.lean` |
| Proposition 2.2(b) ($O(2N+1)$ Schur constant term) | `SymmetricRiordanEv.two_pow_orthEval_alternant_sum` | `WeylDuality.lean` |
| Theorem 1.3 ($O(2N+1)$ Weyl constant term) | `SymmetricRiordanEv.amdeberhanLHS_eq_orthogonal_ct` | `WeylDuality.lean` |
| Theorem 1.3 ($Sp(2N)$ Weyl constant term) | `SymmetricRiordanEv.amdeberhanRHS_eq_symplectic_ct` | `WeylDuality.lean` |
| Lemma 3.1 (Injective lattice $\operatorname{ct}$ invariance) | `SymmetricRiordanEv.ct_mapLattice_of_injective` | `MainTheorems.lean` |
| Lemma 3.2(a) ($\mathcal{C}_2(2n) = \{(n,n)\}$) | `SymmetricRiordanEv.Rc_set_two_eq_singleton` | `MainTheorems.lean` |
| Lemma 3.2(b) (First-row vanishing $\mu_1 > n$) | `SymmetricRiordanEv.sum_Ev_signed_chi_eq_zero_of_head_gt` | `WestremEv.lean` |
| Theorem 1.5(a) (Conjecture 2.3, all $\lambda \vdash n$) | `SymmetricRiordanEv.conjecture_2_3_all_partitions` | `MainTheorems.lean` |
| Theorem 1.5(a) (Explicit two-row $(n,n)$ form) | `SymmetricRiordanEv.conjecture_2_3_two_row_form` | `MainTheorems.lean` |
| Theorem 1.5(b) (Closed univariate constant term) | `SymmetricRiordanEv.conjecture_2_3_closed_ct` | `MainTheorems.lean` |
| Theorem 1.5(c) (Universal scale invariance, $c \ge 2$) | `SymmetricRiordanEv.conjecture_2_3_scale_invariance` | `MainTheorems.lean` |
| Theorem 1.6 (Question 2.2 at $N = 2$, all $\lambda$) | `SymmetricRiordanEv.question_2_2_N2_all_partitions` | `MainTheorems.lean` |
| Theorem 1.6 (Question 2.1 at $N = 2$, all $n$) | `SymmetricRiordanEv.question_2_1_N2_all_n` | `MainTheorems.lean` |
| Lemma 5.1 (Boundary discrepancy decomposition) | `SymmetricRiordanEv.amdeberhan_sub_eq_boundary_signedEvSum` | `MainTheorems.lean` |
| Theorem 1.7(a) (Top-row character reduction) | `SymmetricRiordanEv.signedEvSum_prependTop` | `MainTheorems.lean` |
| Theorem 1.7(b) (Sharp universal threshold $n \le 2N+1$) | `SymmetricRiordanEv.amdeberhan_eq_below_threshold` | `MainTheorems.lean` |
| Theorem 1.7(c) ($+8$ counterexample for all $N \ge 3$) | `SymmetricRiordanEv.counterexample_N_ge_3` | `MainTheorems.lean` |
| Theorem 1.7(d) (Complete $N \in \{1,2\}$ dichotomy) | `SymmetricRiordanEv.universal_partition_dichotomy` | `MainTheorems.lean` |
| Proposition 6.1(a) (Universal cycle-index recurrence) | `SymmetricRiordanEv.cycleIndexSum_recurrence` | `GeneratingFunctions.lean` |
| Proposition 6.1(b) (Molien–Weyl product series) | `SymmetricRiordanEv.cycleIndexSum_eq_coeff_molienProductSeries` | `GeneratingFunctions.lean` |
| Theorem 1.8 (Rational series $(1 - t^2)^3 H_1(t) = 1$) | `SymmetricRiordanEv.conjecture_6_1_powerSeries` | `GeneratingFunctions.lean` |
| Theorem 1.8 (Conjecture 6.1 closed form, LHS) | `SymmetricRiordanEv.conjecture_6_1_closed_form` | `GeneratingFunctions.lean` |
| Theorem 1.8 (Conjecture 6.1 closed form, RHS) | `SymmetricRiordanEv.conjecture_6_1_rhs_closed_form` | `GeneratingFunctions.lean` |
| Theorem 1.9(a) ($10$-weight $Sp(4)$ Molien–Weyl series) | `SymmetricRiordanEv.question_2_1_N2_molien_weyl` | `GeneratingFunctions.lean` |
| Theorem 1.9(b) (Rational closed form of $H_2(t)$) | `SymmetricRiordanEv.question_2_1_N2_rational_gf` | `GeneratingFunctions.lean` |
| Theorem 1.9(b) (Odd-parity phase transition at $n = 7$) | `SymmetricRiordanEv.question_2_1_N2_odd_phase_transition` | `GeneratingFunctions.lean` |
| Theorem 1.10(c) ($(q)$-adic finite-horizon stabilization) | `SymmetricRiordanEv.coeff_adjointQProductTrunc_stabilize` | `GeneratingFunctions.lean` |
| Theorem 1.10(a) (Conjecture 6.2 to all orders, $N = 1$) | `SymmetricRiordanEv.conjecture_6_2_N1` | `GeneratingFunctions.lean` |
| Theorem 1.10(a) (Conjecture 6.2 to all orders, $N = 2$) | `SymmetricRiordanEv.conjecture_6_2_N2` | `GeneratingFunctions.lean` |
| Theorem 1.10(b) (Conjecture 6.2 for $d \le 2N+1$) | `SymmetricRiordanEv.conjecture_6_2_below_threshold` | `GeneratingFunctions.lean` |
| Theorem 1.10(c) ($SO(2N+1)$ adjoint infinite $q$-product) | `SymmetricRiordanEv.conjecture_6_2_orthogonal_product` | `GeneratingFunctions.lean` |
| Theorem 1.10(c) ($USp(2N)$ adjoint infinite $q$-product) | `SymmetricRiordanEv.conjecture_6_2_symplectic_product` | `GeneratingFunctions.lean` |

---

## Reproducing Verification Locally

### 1. Lean 4.37.1 Formal Proof & Axiom Audit

```bash
cd lean
lake exe cache get
lake build
```

### 2. Standalone Rust Verification Suite

```bash
rustc --edition 2021 -O -D warnings scripts/verify_symmetric_riordan_ev.rs -o verify_ev
./verify_ev
```

### 3. LaTeX Manuscript Compilation

```bash
pdflatex -interaction=nonstopmode -halt-on-error main.tex
pdflatex -interaction=nonstopmode -halt-on-error main.tex
```

---

## License

Released under the [MIT License](LICENSE).
