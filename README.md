# Orthogonal–Symplectic Weyl Duality and Complete Resolutions of Symmetric Group Character Conjectures

This repository contains the complete LaTeX manuscript (`main.tex`), a **11,140-line machine-checked formalization in Lean 4.37.1 + Mathlib4** (`lean/`, with **0 `sorry`**, **0 `admit`**, **0 custom axioms**, and **0 compiler warnings**), and a **standalone zero-dependency Rust verification suite** (`scripts/verify_symmetric_riordan_ev.rs`) resolving open conjectures and questions of **Tewodros Amdeberhan** (*MathOverflow 442499*) and **David J. Hemmer, Armin Straub, and Karlee J. Westrem** (*Electronic Journal of Combinatorics* **33**(1), 2026, Paper P1.50; `arXiv:2509.02796`).

---

## Main Mathematical Results

For a partition $\lambda = (\lambda_1, \dots, \lambda_\ell) \vdash n$, let $\mathrm{Ev}(\lambda)$ be the $2^{\ell(\lambda)}$-element indexed family of partitions of $2n$ obtained by independently either doubling a part ($k \mapsto 2k$) or duplicating it ($k \mapsto (k, k)$), and compare the signed even-row sum and unsigned even-column sum:

$$\operatorname{LHS}(N, \lambda) = \sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} (-1)^{\ell(\tilde{\lambda})} \sum_{\mu \in \mathcal{R}_{2N+1}(2n)} \chi^\mu_{\tilde{\lambda}}, \qquad \operatorname{RHS}(N, \lambda) = \sum_{\tilde{\lambda} \in \mathrm{Ev}(\lambda)} \sum_{\mu \in \mathcal{C}_{2N}(2n)} \chi^\mu_{\tilde{\lambda}}.$$

1. **Theorem 1.1 — Orthogonal–Symplectic Weyl Constant-Term Duality (`WeylDuality.lean`)**:
   Establishes exact division-free Laurent constant-term formulas over an $N$-torus for all $N \ge 0$ and all $\lambda \vdash n$, identifying $\operatorname{LHS}(N,\lambda)$ and $\operatorname{RHS}(N,\lambda)$ with $SO(2N+1)$ (type $B_N$) and $USp(2N)$ (type $C_N$) Weyl constant terms of adjoint trace products.
2. **Theorem 1.2 — Complete Proof of Conjecture 2.3 & Universal Scale Invariance (`MainTheorems.lean`)**:
   Proves Conjecture 2.3 ($\operatorname{LHS}(1,\lambda) = \operatorname{RHS}(1,\lambda) = \sum_{\tilde{\lambda}\in\mathrm{Ev}(\lambda)} \chi^{(n,n)}_{\tilde{\lambda}}$) for **all** partitions $\lambda \vdash n$ (previously proved only for single-part-size rectangles $\lambda = (c^d)$), establishes the closed univariate constant-term formula
   $$\operatorname{LHS}(1,\lambda) = 2^{\ell(\lambda)} [u^0]\!\left((1 - u)\prod_{k\in\lambda}(u^{-k} + 1 + u^k)\right),$$
   and proves universal scale invariance $\operatorname{LHS}(1, c \cdot \eta) = 2^{\ell(\eta)} [u^0]\prod_{k\in\eta}(u^{-k} + 1 + u^k)$ for all $c \ge 2$ and all $\eta \vdash m$.
3. **Theorem 1.3 — Complete Affirmative Proof of Question 2.2 & Question 2.1 at $N = 2$ (`MainTheorems.lean`)**:
   Proves $\operatorname{LHS}(2,\lambda) = \operatorname{RHS}(2,\lambda)$ for **all** partitions $\lambda \vdash n$ via the injective root-lattice homomorphism $A(e_0, e_1) = (e_0 + e_1, e_0 - e_1)$ realizing $B_2 \cong C_2$ ($\mathfrak{so}_5 \cong \mathfrak{sp}_4$).
4. **Theorem 1.4 — Top-Row Reduction, Sharp Threshold $n \le 2N+1$, & Complete Dichotomy for Question 2.2 (`MainTheorems.lean`)**:
   Proves $\sum_{\tilde{\lambda}\in\mathrm{Ev}(\lambda)} (-1)^{\ell(\tilde{\lambda})} \chi^{(n,\nu)}_{\tilde{\lambda}} = 2^{\ell(\lambda)} \chi^\nu_\lambda$, establishes $\operatorname{LHS}(N,\lambda) = \operatorname{RHS}(N,\lambda)$ for all $N \ge 0$ and all $n \le 2N + 1$, and exhibits the universal counterexample family $\lambda_N = (2N-1, 2, 1) \vdash 2N + 2$ for every $N \ge 3$ with constant discrepancy $\operatorname{LHS}(N,\lambda_N) - \operatorname{RHS}(N,\lambda_N) = 0 - (-8) = +8$. Consequently, for $N \ge 1$, universal partition-wise equality holds **if and only if $N \in \{1, 2\}$**.
5. **Theorem 1.5 — Complete Proof of Conjecture 6.1 (`GeneratingFunctions.lean`)**:
   Proves $\sum_{\lambda \vdash n} z_\lambda^{-1} \operatorname{LHS}(1,\lambda) = \sum_{\lambda \vdash n} z_\lambda^{-1} \operatorname{RHS}(1,\lambda) = \binom{n/2 + 2}{2}$ for even $n$ and $0$ for odd $n$, with rational generating series $(1 - t^2)^{-3}$.
6. **Theorem 1.6 — $N = 2$ Molien–Weyl Series, Gorenstein Rational Generating Function, & Odd-Parity Phase Transition (`GeneratingFunctions.lean` & Section 7)**:
   Proves the exact 10-weight $Sp(4)$ Molien–Weyl inverse-square product formula and derives the Gorenstein palindromic rational generating function
   $$H_2(t) = \frac{1 - 2t^3 + 2t^4 + 3t^6 - 2t^7 + 3t^8 + 2t^{10} - 2t^{11} + t^{14}}{(1 - t^2)^3 (1 - t^3)^2 (1 - t^4)^4 (1 - t^6)},$$
   explaining why odd-$n$ terms vanish for $n \in \{1, 3, 5\}$ and transition to $2, 10, 36, 104, \dots$ starting at $n = 7$.
7. **Theorem 1.7 — Amdeberhan's $q$-Series Conjecture 6.2 (`GeneratingFunctions.lean` & Section 8)**:
   Proves Conjecture 6.2 identically to all orders in $\mathbb{Q}[[q]]$ for $N \in \{1, 2\}$ and up to order $q^{2N+1}$ for every $N \ge 0$, and reformulates the general-$N$ series as Langlands-dual adjoint Haar integrals over $SO(2N+1)$ and $USp(2N)$.

---

## Repository Structure

```text
.
├── main.tex                                      # Publication-ready amsart LaTeX manuscript
├── lean/
│   ├── lakefile.toml                             # Lake package config (Mathlib4 v4.37.1)
│   ├── lean-toolchain                            # leanprover/lean4:v4.37.1
│   ├── SymmetricRiordanEv.lean                   # Root library import
│   └── SymmetricRiordanEv/
│       ├── Defs.lean                             # Partitions, beta-numbers, Murnaghan-Nakayama, Ev(λ), Weyl kernels
│       ├── WestremEv.lean                        # First-row rim-hook vanishing & C_2(2n) = {(n,n)}
│       ├── Alternant.lean                        # Vandermonde alternants & division-free Littlewood identities
│       ├── CharacterDuality.lean                 # Frobenius character formula & power-sum character duality
│       ├── WeylDuality.lean                      # Theorem 1.1: Orthogonal-Symplectic Weyl Constant-Term Duality
│       ├── MainTheorems.lean                     # Theorems 1.2, 1.3, 1.4: Conjecture 2.3, N=2, threshold & dichotomy
│       ├── GeneratingFunctions.lean              # Theorems 1.5, 1.6(a), 1.7(a)-(b): cycle-index, Conj. 6.1 & 6.2
│       └── AxiomAudit.lean                       # Compile-time #guard_msgs in #print axioms audit (19 theorems)
├── scripts/
│   └── verify_symmetric_riordan_ev.rs            # Standalone zero-dependency Rust verification suite
├── .github/workflows/verify.yml                  # CI pipeline (Lean 4 + Rust + TeX Live pdflatex)
└── LICENSE                                       # MIT License
```

---

## Formal Verification Mapping Table

Every theorem listed below is audited in `lean/SymmetricRiordanEv/AxiomAudit.lean` via `#guard_msgs in #print axioms` and depends **only** on Lean's standard foundational axioms `[propext, Classical.choice, Quot.sound]`:

| Paper Result | Lean 4 Theorem Identifier | File |
| :--- | :--- | :--- |
| Theorem 1.1 ($O(2N+1)$ Weyl constant term) | `SymmetricRiordanEv.amdeberhanLHS_eq_orthogonal_ct` | `WeylDuality.lean` |
| Theorem 1.1 ($Sp(2N)$ Weyl constant term) | `SymmetricRiordanEv.amdeberhanRHS_eq_symplectic_ct` | `WeylDuality.lean` |
| Theorem 1.2(a) (Conjecture 2.3, all $\lambda \vdash n$) | `SymmetricRiordanEv.conjecture_2_3_all_partitions` | `MainTheorems.lean` |
| Theorem 1.2(a) (Explicit two-row $(n,n)$ form) | `SymmetricRiordanEv.conjecture_2_3_two_row_form` | `MainTheorems.lean` |
| Theorem 1.2(b) (Closed univariate constant term) | `SymmetricRiordanEv.conjecture_2_3_closed_ct` | `MainTheorems.lean` |
| Theorem 1.2(c) (Universal scale invariance, $c \ge 2$) | `SymmetricRiordanEv.conjecture_2_3_scale_invariance` | `MainTheorems.lean` |
| Theorem 1.3 (Question 2.2 at $N = 2$, all $\lambda$) | `SymmetricRiordanEv.question_2_2_N2_all_partitions` | `MainTheorems.lean` |
| Theorem 1.3 (Question 2.1 at $N = 2$, all $n$) | `SymmetricRiordanEv.question_2_1_N2_all_n` | `MainTheorems.lean` |
| Theorem 1.4(a) (Top-row character reduction) | `SymmetricRiordanEv.signedEvSum_prependTop` | `MainTheorems.lean` |
| Theorem 1.4(b) (Sharp universal threshold $n \le 2N+1$) | `SymmetricRiordanEv.amdeberhan_eq_below_threshold` | `MainTheorems.lean` |
| Theorem 1.4(c) ($+8$ counterexample for all $N \ge 3$) | `SymmetricRiordanEv.counterexample_N_ge_3` | `MainTheorems.lean` |
| Theorem 1.4(d) (Complete $N \in \{1,2\}$ dichotomy) | `SymmetricRiordanEv.universal_partition_dichotomy` | `MainTheorems.lean` |
| Theorem 1.5 (Rational series $(1 - t^2)^3 H_1(t) = 1$) | `SymmetricRiordanEv.conjecture_6_1_powerSeries` | `GeneratingFunctions.lean` |
| Theorem 1.5 (Conjecture 6.1 closed form, LHS) | `SymmetricRiordanEv.conjecture_6_1_closed_form` | `GeneratingFunctions.lean` |
| Theorem 1.5 (Conjecture 6.1 closed form, RHS) | `SymmetricRiordanEv.conjecture_6_1_rhs_closed_form` | `GeneratingFunctions.lean` |
| Theorem 1.6(a) ($10$-weight $Sp(4)$ Molien–Weyl series) | `SymmetricRiordanEv.question_2_1_N2_molien_weyl` | `GeneratingFunctions.lean` |
| Theorem 1.7(a) (Conjecture 6.2 to all orders, $N = 1$) | `SymmetricRiordanEv.conjecture_6_2_N1` | `GeneratingFunctions.lean` |
| Theorem 1.7(a) (Conjecture 6.2 to all orders, $N = 2$) | `SymmetricRiordanEv.conjecture_6_2_N2` | `GeneratingFunctions.lean` |
| Theorem 1.7(b) (Conjecture 6.2 for $d \le 2N+1$) | `SymmetricRiordanEv.conjecture_6_2_below_threshold` | `GeneratingFunctions.lean` |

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
