module

public import SymmetricRiordanEv.Defs

@[expose] public noncomputable section

/-!
# Westrem's Symmetric-Function Identity on `Ev(λ)` and the First-Row Vanishing Theorem

This module proves:
1. **Westrem's Signed Power-Sum Factorization** (Theorem 3.2 of Hemmer–Straub–Westrem,
   `arXiv:2509.02796`):
   `∑_{λ̃ ∈ Ev(λ)} (-1)^{ℓ(λ̃)} p_{λ̃}(x) = 2^{ℓ(λ)} ∏_{k ∈ λ} ∑_{0 ≤ a < b < m} x_a^k x_b^k`;
2. **Unsigned Dual Power-Sum Factorization**:
   `∑_{λ̃ ∈ Ev(λ)} p_{λ̃}(x) = 2^{ℓ(λ)} ∏_{k ∈ λ} ∑_{0 ≤ a ≤ b < m} x_a^k x_b^k`;
3. **First-Row Vanishing Theorem** (`sum_Ev_signed_chi_eq_zero_of_head_gt`):
   Whenever `μ ⊢ 2n` has largest part `μ₁ > n`, the signed `Ev(λ)` character sum
   `∑_{λ̃ ∈ Ev(λ)} (-1)^{ℓ(λ̃)} χ^μ_{λ̃}` vanishes identically for every partition `λ ⊢ n`.
-/

namespace SymmetricRiordanEv

/-! ## 1. Permutation Invariance and Quadratic Power-Sum Identities -/

lemma pSumList_perm (m : ℕ) {L₁ L₂ : List ℕ} (h : L₁.Perm L₂) :
    pSumList m L₁ = pSumList m L₂ := by
  unfold pSumList
  exact (h.map (pSumSingle m)).prod_eq

lemma lvar_mul_same {m : ℕ} (i : Fin m) (a b : ℤ) :
    lvar i a * lvar i b = lvar i (a + b) := by
  unfold lvar
  rw [AddMonoidAlgebra.single_mul_single, Pi.single_add, one_mul]

/-- Elementary quadratic symmetric polynomial in `k`-th powers:
`e₂(x₀^k, …, x_{m-1}^k) = ∑_{0 ≤ a < b < m} x_a^k x_b^k`. -/
def e2Power (m : ℕ) (k : ℕ) : LPoly m :=
  ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
    lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)

/-- Complete homogeneous quadratic symmetric polynomial in `k`-th powers:
`h₂(x₀^k, …, x_{m-1}^k) = ∑_{0 ≤ a ≤ b < m} x_a^k x_b^k`. -/
def h2Power (m : ℕ) (k : ℕ) : LPoly m :=
  ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≤ p.2),
    lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)

lemma pSumSingle_sq_sub (m : ℕ) (k : ℕ) :
    pSumSingle m k * pSumSingle m k - pSumSingle m (2 * k) = 2 * e2Power m k := by
  unfold pSumSingle e2Power
  rw [Finset.sum_mul_sum, ← Fintype.sum_prod_type']
  -- Split `Fin m × Fin m` into `p.1 = p.2` and `p.1 ≠ p.2`, then `p.1 < p.2` and `p.2 < p.1`.
  have hsplit1 :
      (∑ p : Fin m × Fin m, lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) =
        (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2),
          lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) +
        (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2),
          lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hdiag :
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2),
        lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) =
      ∑ i : Fin m, lvar i ((2 * k : ℕ) : ℤ) := by
    symm
    refine Finset.sum_bij (fun i _ => (i, i)) ?_ ?_ ?_ ?_
    · intro i _; simp
    · intro i1 _ i2 _ h; exact (Prod.mk.inj h).1
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.2⟩
    · intro i _
      rw [lvar_mul_same]
      congr 1
      push_cast
      ring
  have hoff :
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≠ p.2),
        lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) =
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) +
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1),
        lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) := by
    rw [← Finset.sum_union]
    · congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact ne_iff_lt_or_gt
    · rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact lt_asymm h1 h2
  have hswap :
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.2 < p.1),
        lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) =
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, hp.2⟩
    · intro p1 _ p2 _ h
      rcases p1 with ⟨a1, b1⟩
      rcases p2 with ⟨a2, b2⟩
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 h.1
    · intro q hq
      rw [Finset.mem_filter] at hq
      refine ⟨(q.2, q.1), ?_, ?_⟩
      · rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, hq.2⟩
      · simp
    · intro p _
      exact mul_comm _ _
  rw [hsplit1, hdiag, hoff, hswap]
  ring

lemma h2Power_eq_pSum_add_e2 (m : ℕ) (k : ℕ) :
    h2Power m k = pSumSingle m (2 * k) + e2Power m k := by
  unfold h2Power e2Power pSumSingle
  have hsplit :
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 ≤ p.2),
        lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) =
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 = p.2),
        lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) +
      (∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) := by
    rw [← Finset.sum_union]
    · congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      exact le_iff_eq_or_lt
    · rw [Finset.disjoint_left]
      intro ⟨a, b⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  rw [hsplit]
  congr 1
  symm
  refine Finset.sum_bij (fun i _ => (i, i)) ?_ ?_ ?_ ?_
  · intro i _; simp
  · intro i1 _ i2 _ h; exact (Prod.mk.inj h).1
  · intro p hp
    rw [Finset.mem_filter] at hp
    exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl hp.2⟩
  · intro i _
    rw [lvar_mul_same]
    congr 1
    push_cast
    ring

lemma pSumSingle_sq_add (m : ℕ) (k : ℕ) :
    pSumSingle m k * pSumSingle m k + pSumSingle m (2 * k) = 2 * h2Power m k := by
  have hsub := pSumSingle_sq_sub m k
  rw [h2Power_eq_pSum_add_e2]
  linear_combination hsub

/-! ## 2. Boolean Choice-Vector Equivalences and Westrem's Identities -/

/-- Split a Boolean vector `Fin (r + 1) → Bool` into its head `Bool` and tail `Fin r → Bool`. -/
def finBoolConsEquiv (r : ℕ) : (Bool × (Fin r → Bool)) ≃ (Fin (r + 1) → Bool) where
  toFun p := Fin.cons p.1 p.2
  invFun b := (b 0, fun i => b i.succ)
  left_inv p := by
    rcases p with ⟨b0, tl⟩
    ext
    · simp
    · simp
  right_inv b := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

lemma sum_expandEvRaw_signed (m : ℕ) : ∀ (L : List ℕ),
    (∑ b : Fin L.length → Bool,
      ((-1 : ℤ) ^ (expandEvRaw L b).length : ℤ) • pSumList m (expandEvRaw L b)) =
    (2 : LPoly m) ^ L.length * (L.map (e2Power m)).prod
  | [] => by
    simp [expandEvRaw, pSumList]
  | a :: tl => by
    change (∑ b : Fin (tl.length + 1) → Bool,
      ((-1 : ℤ) ^ (expandEvRaw (a :: tl) b).length : ℤ) • pSumList m (expandEvRaw (a :: tl) b)) = _
    rw [← (finBoolConsEquiv tl.length).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, finBoolConsEquiv, Equiv.coe_fn_mk]
    have htrue : ∀ b' : Fin tl.length → Bool,
        expandEvRaw (a :: tl) (Fin.cons true b') = (2 * a) :: expandEvRaw tl b' := by
      intro b'
      simp [expandEvRaw]
    have hfalse : ∀ b' : Fin tl.length → Bool,
        expandEvRaw (a :: tl) (Fin.cons false b') = a :: a :: expandEvRaw tl b' := by
      intro b'
      simp [expandEvRaw]
    simp only [htrue, hfalse, List.length_cons, pSumList, List.map_cons, List.prod_cons]
    have hlin :
        (∑ x : Fin tl.length → Bool,
          (-1 : ℤ) ^ ((expandEvRaw tl x).length + 1) •
            (pSumSingle m (2 * a) * (List.map (pSumSingle m) (expandEvRaw tl x)).prod)) +
        (∑ x : Fin tl.length → Bool,
          (-1 : ℤ) ^ ((expandEvRaw tl x).length + 1 + 1) •
            (pSumSingle m a * (pSumSingle m a * (List.map (pSumSingle m) (expandEvRaw tl x)).prod))) =
        (pSumSingle m a * pSumSingle m a - pSumSingle m (2 * a)) *
          ∑ x : Fin tl.length → Bool,
            (-1 : ℤ) ^ (expandEvRaw tl x).length • pSumList m (expandEvRaw tl x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      unfold pSumList
      rw [pow_succ, pow_succ, pow_succ]
      simp only [zsmul_eq_mul, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one]
      ring
    rw [hlin, pSumSingle_sq_sub, sum_expandEvRaw_signed m tl]
    ring

lemma sum_expandEvRaw_unsigned (m : ℕ) : ∀ (L : List ℕ),
    (∑ b : Fin L.length → Bool, pSumList m (expandEvRaw L b)) =
    (2 : LPoly m) ^ L.length * (L.map (h2Power m)).prod
  | [] => by
    simp [expandEvRaw, pSumList]
  | a :: tl => by
    change (∑ b : Fin (tl.length + 1) → Bool, pSumList m (expandEvRaw (a :: tl) b)) = _
    rw [← (finBoolConsEquiv tl.length).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, finBoolConsEquiv, Equiv.coe_fn_mk]
    have htrue : ∀ b' : Fin tl.length → Bool,
        expandEvRaw (a :: tl) (Fin.cons true b') = (2 * a) :: expandEvRaw tl b' := by
      intro b'; simp [expandEvRaw]
    have hfalse : ∀ b' : Fin tl.length → Bool,
        expandEvRaw (a :: tl) (Fin.cons false b') = a :: a :: expandEvRaw tl b' := by
      intro b'; simp [expandEvRaw]
    simp only [htrue, hfalse, pSumList, List.map_cons, List.prod_cons]
    have hlin :
        (∑ x : Fin tl.length → Bool,
          pSumSingle m (2 * a) * (List.map (pSumSingle m) (expandEvRaw tl x)).prod) +
        (∑ x : Fin tl.length → Bool,
          pSumSingle m a * (pSumSingle m a * (List.map (pSumSingle m) (expandEvRaw tl x)).prod)) =
        (pSumSingle m a * pSumSingle m a + pSumSingle m (2 * a)) *
          ∑ x : Fin tl.length → Bool, pSumList m (expandEvRaw tl x) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      unfold pSumList
      ring
    rw [hlin, pSumSingle_sq_add, sum_expandEvRaw_unsigned m tl]
    simp only [List.length_cons, pow_succ]
    ring

/-- **Westrem's Signed `Ev(λ)` Power-Sum Identity** (Theorem 3.2 of Hemmer–Straub–Westrem). -/
theorem sum_Ev_signed_pSum {n : ℕ} (m : ℕ) (lam : Partition n) :
    ((Ev lam).map fun tl => ((-1 : ℤ) ^ tl.parts.length : ℤ) • pSumList m tl.parts).sum =
      (2 : LPoly m) ^ lam.parts.length * (lam.parts.map (e2Power m)).prod := by
  unfold Ev
  rw [Multiset.map_map]
  change (∑ b : Fin lam.parts.length → Bool,
    ((-1 : ℤ) ^ (evPart lam b).parts.length : ℤ) • pSumList m (evPart lam b).parts) = _
  have hcongr :
      (∑ b : Fin lam.parts.length → Bool,
        ((-1 : ℤ) ^ (evPart lam b).parts.length : ℤ) • pSumList m (evPart lam b).parts) =
      (∑ b : Fin lam.parts.length → Bool,
        ((-1 : ℤ) ^ (expandEvRaw lam.parts b).length : ℤ) • pSumList m (expandEvRaw lam.parts b)) := by
    apply Finset.sum_congr rfl
    intro b _
    have hperm := List.mergeSort_perm (expandEvRaw lam.parts b) (fun x y => decide (y ≤ x))
    have hlen : (evPart lam b).parts.length = (expandEvRaw lam.parts b).length := hperm.length_eq
    have hp : pSumList m (evPart lam b).parts = pSumList m (expandEvRaw lam.parts b) :=
      pSumList_perm m hperm
    rw [hlen, hp]
  rw [hcongr, sum_expandEvRaw_signed]

/-- **Unsigned `Ev(λ)` Power-Sum Identity**. -/
theorem sum_Ev_unsigned_pSum {n : ℕ} (m : ℕ) (lam : Partition n) :
    ((Ev lam).map fun tl => pSumList m tl.parts).sum =
      (2 : LPoly m) ^ lam.parts.length * (lam.parts.map (h2Power m)).prod := by
  unfold Ev
  rw [Multiset.map_map]
  change (∑ b : Fin lam.parts.length → Bool, pSumList m (evPart lam b).parts) = _
  have hcongr :
      (∑ b : Fin lam.parts.length → Bool, pSumList m (evPart lam b).parts) =
      (∑ b : Fin lam.parts.length → Bool, pSumList m (expandEvRaw lam.parts b)) := by
    apply Finset.sum_congr rfl
    intro b _
    exact pSumList_perm m (List.mergeSort_perm _ _)
  rw [hcongr, sum_expandEvRaw_unsigned]

lemma ct_zsmul {m : ℕ} (c : ℤ) (P : LPoly m) : ct (c • P) = c * ct P := by
  unfold ct
  change (c • P.coeff) 0 = c * P.coeff 0
  simp

/-- Signed `Ev(λ)` character sum for a single irreducible character `χ^μ` evaluated in `m ≥ ℓ(μ)`
variables via Westrem's factorization. -/
theorem sum_Ev_signed_chi_eq_ct {n : ℕ} (lam : Partition n) (mu : Partition (2 * n))
    {m : ℕ} (hm : mu.parts.length ≤ m) :
    ((Ev lam).map fun tl => (-1 : ℤ) ^ tl.parts.length * chi mu tl).sum =
      2 ^ lam.parts.length *
        ct (invPartMonom m mu * vdmRatio m * (lam.parts.map (e2Power m)).prod) := by
  unfold Ev
  rw [Multiset.map_map]
  change (∑ b : Fin lam.parts.length → Bool,
    (-1 : ℤ) ^ (evPart lam b).parts.length * chi mu (evPart lam b)) = _
  have hstep :
      (∑ b : Fin lam.parts.length → Bool,
        (-1 : ℤ) ^ (evPart lam b).parts.length * chi mu (evPart lam b)) =
      ct (invPartMonom m mu * vdmRatio m *
        ∑ b : Fin lam.parts.length → Bool,
          ((-1 : ℤ) ^ (evPart lam b).parts.length : ℤ) • pSumList m (evPart lam b).parts) := by
    rw [Finset.mul_sum, ct_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [chi_eq_frobeniusEval mu (evPart lam b) hm]
    unfold frobeniusEval
    rw [mul_smul_comm, ct_zsmul]
  rw [hstep]
  have hw := sum_Ev_signed_pSum m lam
  unfold Ev at hw
  rw [Multiset.map_map] at hw
  change (∑ b : Fin lam.parts.length → Bool,
    ((-1 : ℤ) ^ (evPart lam b).parts.length : ℤ) • pSumList m (evPart lam b).parts) = _ at hw
  rw [hw]
  have h2 :
      invPartMonom m mu * vdmRatio m *
        ((2 : LPoly m) ^ lam.parts.length * (lam.parts.map (e2Power m)).prod) =
      (2 ^ lam.parts.length : ℤ) •
        (invPartMonom m mu * vdmRatio m * (lam.parts.map (e2Power m)).prod) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [h2, ct_zsmul]

/-- Unsigned `Ev(λ)` character sum for a single irreducible character `χ^μ` evaluated in `m ≥ ℓ(μ)`
variables. -/
theorem sum_Ev_unsigned_chi_eq_ct {n : ℕ} (lam : Partition n) (mu : Partition (2 * n))
    {m : ℕ} (hm : mu.parts.length ≤ m) :
    ((Ev lam).map fun tl => chi mu tl).sum =
      2 ^ lam.parts.length *
        ct (invPartMonom m mu * vdmRatio m * (lam.parts.map (h2Power m)).prod) := by
  unfold Ev
  rw [Multiset.map_map]
  change (∑ b : Fin lam.parts.length → Bool, chi mu (evPart lam b)) = _
  have hstep :
      (∑ b : Fin lam.parts.length → Bool, chi mu (evPart lam b)) =
      ct (invPartMonom m mu * vdmRatio m *
        ∑ b : Fin lam.parts.length → Bool, pSumList m (evPart lam b).parts) := by
    rw [Finset.mul_sum, ct_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [chi_eq_frobeniusEval mu (evPart lam b) hm]
    rfl
  rw [hstep]
  have hw := sum_Ev_unsigned_pSum m lam
  unfold Ev at hw
  rw [Multiset.map_map] at hw
  change (∑ b : Fin lam.parts.length → Bool, pSumList m (evPart lam b).parts) = _ at hw
  rw [hw]
  have h2 :
      invPartMonom m mu * vdmRatio m *
        ((2 : LPoly m) ^ lam.parts.length * (lam.parts.map (h2Power m)).prod) =
      ((2 ^ lam.parts.length : ℤ) : ℤ) •
        (invPartMonom m mu * vdmRatio m * (lam.parts.map (h2Power m)).prod) := by
    rw [zsmul_eq_mul]
    push_cast
    ring
  rw [h2]
  rfl

/-! ## 3. First-Row Vanishing Theorem (`μ₁ > n`) -/

/-- Upper bound `B` on the exponent of variable `0` across the support of `P : LPoly (m + 1)`. -/
def DegZeroLe {m : ℕ} (P : LPoly (m + 1)) (B : ℤ) : Prop :=
  ∀ e ∈ P.coeff.support, e 0 ≤ B

lemma degZeroLe_zero {m : ℕ} (B : ℤ) : DegZeroLe (0 : LPoly (m + 1)) B := by
  intro e he; simp at he

lemma degZeroLe_one {m : ℕ} : DegZeroLe (1 : LPoly (m + 1)) 0 := by
  intro e he
  rw [AddMonoidAlgebra.one_def] at he
  have he' : e ∈ (Finsupp.single (0 : Fin (m + 1) → ℤ) (1 : ℤ)).support := he
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
  subst this
  simp

lemma degZeroLe_add {m : ℕ} {P Q : LPoly (m + 1)} {B : ℤ}
    (hP : DegZeroLe P B) (hQ : DegZeroLe Q B) :
    DegZeroLe (P + Q) B := by
  intro e he
  have he' : e ∈ (P.coeff + Q.coeff).support := he
  rcases Finset.mem_union.mp (Finsupp.support_add he') with h | h
  · exact hP e h
  · exact hQ e h

lemma degZeroLe_neg {m : ℕ} {P : LPoly (m + 1)} {B : ℤ} (hP : DegZeroLe P B) :
    DegZeroLe (-P) B := by
  intro e he
  have he' : e ∈ (-P.coeff).support := he
  rw [Finsupp.support_neg] at he'
  exact hP e he'

lemma degZeroLe_sub {m : ℕ} {P Q : LPoly (m + 1)} {B : ℤ}
    (hP : DegZeroLe P B) (hQ : DegZeroLe Q B) :
    DegZeroLe (P - Q) B := by
  rw [sub_eq_add_neg]
  exact degZeroLe_add hP (degZeroLe_neg hQ)

lemma degZeroLe_mul {m : ℕ} {P Q : LPoly (m + 1)} {A B : ℤ}
    (hP : DegZeroLe P A) (hQ : DegZeroLe Q B) :
    DegZeroLe (P * Q) (A + B) := by
  intro e he
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul, Finsupp.sum] at he
  obtain ⟨a, ha, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [Finsupp.sum] at hsum_ne
  obtain ⟨b, hb, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  split_ifs at hterm_ne with hab
  · subst hab
    have h1 := hP a ha
    have h2 := hQ b hb
    simp only [Pi.add_apply]
    omega
  · exact False.elim (hterm_ne rfl)

lemma degZeroLe_prod {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → LPoly (m + 1))
    (hg : ∀ i ∈ s, DegZeroLe (g i) 0) :
    DegZeroLe (∏ i ∈ s, g i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact degZeroLe_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, ← zero_add (0 : ℤ)]
    exact degZeroLe_mul (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma degZeroLe_vdmRatio (m : ℕ) : DegZeroLe (vdmRatio (m + 1)) 0 := by
  unfold vdmRatio
  apply degZeroLe_prod
  intro p hp
  rw [Finset.mem_filter] at hp
  apply degZeroLe_sub degZeroLe_one
  rw [← zero_add (0 : ℤ)]
  apply degZeroLe_mul
  · intro e he
    have he' : e ∈ (Finsupp.single (Pi.single p.2 (1 : ℤ)) (1 : ℤ)).support := he
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
    subst this
    have hp2_ne : (0 : Fin (m + 1)) ≠ p.2 := ne_of_lt (lt_of_le_of_lt (Fin.zero_le p.1) hp.2)
    rw [Pi.single_eq_of_ne hp2_ne]
  · intro e he
    have he' : e ∈ (Finsupp.single (Pi.single p.1 (-1 : ℤ)) (1 : ℤ)).support := he
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
    subst this
    by_cases h0 : (0 : Fin (m + 1)) = p.1
    · rw [← h0]; simp
    · rw [Pi.single_eq_of_ne h0]

lemma degZeroLe_sum {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → LPoly (m + 1)) (B : ℤ)
    (hg : ∀ i ∈ s, DegZeroLe (g i) B) :
    DegZeroLe (∑ i ∈ s, g i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => exact degZeroLe_zero B
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact degZeroLe_add (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma degZeroLe_e2Power (m : ℕ) (k : ℕ) : DegZeroLe (e2Power (m + 1) k) (k : ℤ) := by
  unfold e2Power
  apply degZeroLe_sum
  intro p hp
  rw [Finset.mem_filter] at hp
  rw [← add_zero (k : ℤ)]
  apply degZeroLe_mul
  · intro e he
    have he' : e ∈ (Finsupp.single (Pi.single p.1 (k : ℤ)) (1 : ℤ)).support := he
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
    subst this
    by_cases h0 : (0 : Fin (m + 1)) = p.1
    · rw [← h0]; simp
    · rw [Pi.single_eq_of_ne h0]; omega
  · intro e he
    have he' : e ∈ (Finsupp.single (Pi.single p.2 (k : ℤ)) (1 : ℤ)).support := he
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
    subst this
    have hp2_ne : (0 : Fin (m + 1)) ≠ p.2 := ne_of_lt (lt_of_le_of_lt (Fin.zero_le p.1) hp.2)
    rw [Pi.single_eq_of_ne hp2_ne]

lemma degZeroLe_e2Power_list (m : ℕ) : ∀ (L : List ℕ),
    DegZeroLe ((L.map (e2Power (m + 1))).prod) (L.sum : ℤ)
  | [] => by simpa using degZeroLe_one
  | k :: tl => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.cast_add]
    exact degZeroLe_mul (degZeroLe_e2Power m k) (degZeroLe_e2Power_list m tl)

/-- **First-Row Vanishing Theorem**: For any partition `λ ⊢ n` and any partition `μ ⊢ 2n` whose
largest part satisfies `n < μ₁`, the signed `Ev(λ)` character sum vanishes identically:
`∑_{λ̃ ∈ Ev(λ)} (-1)^{ℓ(λ̃)} χ^μ_{λ̃} = 0`. -/
theorem sum_Ev_signed_chi_eq_zero_of_head_gt {n : ℕ} (lam : Partition n)
    (mu : Partition (2 * n)) (hgt : n < mu.head) :
    ((Ev lam).map fun tl => (-1 : ℤ) ^ tl.parts.length * chi mu tl).sum = 0 := by
  cases hmu : mu.parts with
  | nil =>
    simp [Partition.head, hmu] at hgt
  | cons a rest =>
    have hhead : mu.head = a := by simp [Partition.head, hmu]
    have hget0 : mu.get 0 = a := by simp [Partition.get, hmu]
    have hlen : mu.parts.length = rest.length + 1 := by simp [hmu]
    rw [sum_Ev_signed_chi_eq_ct lam mu (m := rest.length + 1) (by omega)]
    suffices hct :
        ct (invPartMonom (rest.length + 1) mu * vdmRatio (rest.length + 1) *
          (lam.parts.map (e2Power (rest.length + 1))).prod) = 0 by
      rw [hct, mul_zero]
    have hdeg_inv : DegZeroLe (invPartMonom (rest.length + 1) mu) (-(a : ℤ)) := by
      intro e he
      have he' :
          e ∈ (Finsupp.single (fun i : Fin (rest.length + 1) => -(mu.get i.val : ℤ))
            (1 : ℤ)).support := he
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
      subst this
      simp [hget0]
    have hdeg_tot :
        DegZeroLe
          (invPartMonom (rest.length + 1) mu * vdmRatio (rest.length + 1) *
            (lam.parts.map (e2Power (rest.length + 1))).prod)
          (-(a : ℤ) + 0 + (n : ℤ)) := by
      refine degZeroLe_mul (degZeroLe_mul hdeg_inv (degZeroLe_vdmRatio rest.length)) ?_
      have hsum_cast : (lam.parts.sum : ℤ) = (n : ℤ) := by exact_mod_cast lam.sum_eq
      rw [← hsum_cast]
      exact degZeroLe_e2Power_list rest.length lam.parts
    unfold ct
    by_contra hne
    have hmem : (0 : Fin (rest.length + 1) → ℤ) ∈
        (invPartMonom (rest.length + 1) mu * vdmRatio (rest.length + 1) *
          (lam.parts.map (e2Power (rest.length + 1))).prod).coeff.support :=
      Finsupp.mem_support_iff.mpr hne
    have hle := hdeg_tot 0 hmem
    simp only [Pi.zero_apply] at hle
    omega

end SymmetricRiordanEv
