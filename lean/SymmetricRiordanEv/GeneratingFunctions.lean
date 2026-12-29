module

public import SymmetricRiordanEv.MainTheorems
public import Mathlib.RingTheory.PowerSeries.Basic

@[expose] public noncomputable section

/-!
# Generating Functions and Exact Resolutions of Conjecture 6.1, Question 2.1, and Conjecture 6.2

This module establishes the universal cycle-index differential recurrence over arbitrary
`ℚ`-algebras, derives the exact Molien–Weyl inverse-square product generating series for
centralizer-weighted `Ev(λ)` character sums, and proves:

1. **Theorem 5 (`conjecture_6_1_closed_form`, `conjecture_6_1_rhs_closed_form`,
   `conjecture_6_1_powerSeries`)**:
   Complete proof of Conjecture 6.1 of Hemmer, Straub, and Westrem (*Electron. J. Combin.* 33(1),
   2026, Paper P1.57): for all `n ≥ 0`,
   `∑_{λ ⊢ n} z_λ⁻¹ · amdeberhanLHS 1 λ = ∑_{λ ⊢ n} z_λ⁻¹ · amdeberhanRHS 1 λ`
   equals `C(n/2 + 2, 2)` for even `n` and `0` for odd `n`, with rational generating series
   `(1 - t^2)⁻³`.
2. **Theorem 6 (`question_2_1_N2_molien_weyl`, `question_2_1_N2_rational_gf`,
   `question_2_1_N2_odd_phase_transition`)**:
   Exact 10-root `Sp(4)` Molien–Weyl inverse-square product constant-term representation for the
   `N = 2` centralizer-weighted character sum of Question 2.1 for all `n ≥ 0`, its 14th-degree
   Gorenstein palindromic rational closed form `H_2(t)`, and the odd-parity phase transition from
   `0, 0, 0` at `n = 1, 3, 5` to `2, 10, 36, …` (`> 0` for all odd `n ≥ 7`).
3. **Theorem 7 (`conjecture_6_2_N1`, `conjecture_6_2_N2`, `conjecture_6_2_below_threshold`,
   `conjecture_6_2_orthogonal_product`, `conjecture_6_2_symplectic_product`)**:
   Complete proof of Amdeberhan's `q`-series Conjecture 6.2 to all orders in `ℚ⟦q⟧` for `N = 1`
   and `N = 2`, up to order `q^{2N+1}` (`d ≤ 2N + 1`) for every `N ≥ 0`, and the general-rank
   Langlands-dual adjoint infinite `q`-product constant-term representations over `SO(2N+1)`
   (type `B_N`) and `USp(2N)` (type `C_N`) for every `N ≥ 0`.
-/

namespace SymmetricRiordanEv

/-! ## 1. Universal Cycle-Index Recurrence over Commutative `ℚ`-Algebras -/

/-- Insert `k` into a nonincreasing (`≥`) list of natural numbers preserving sortedness. -/
def insertDesc (k : ℕ) : List ℕ → List ℕ
  | [] => [k]
  | a :: tl => if a ≤ k then k :: a :: tl else a :: insertDesc k tl

/-- Remove the first occurrence of `k` from a list of natural numbers. -/
def removeOne (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: tl => if a = k then tl else a :: removeOne k tl

lemma insertDesc_perm (k : ℕ) : ∀ L : List ℕ, (insertDesc k L).Perm (k :: L)
  | [] => List.Perm.refl _
  | a :: tl => by
    unfold insertDesc
    split_ifs
    · exact List.Perm.refl _
    · exact ((insertDesc_perm k tl).cons a).trans (List.Perm.swap k a tl)

lemma insertDesc_sorted (k : ℕ) :
    ∀ {L : List ℕ}, L.Pairwise (· ≥ ·) → (insertDesc k L).Pairwise (· ≥ ·)
  | [], _ => by simp [insertDesc]
  | a :: tl, hpw => by
    rw [List.pairwise_cons] at hpw
    unfold insertDesc
    split_ifs with hak
    · rw [List.pairwise_cons]
      refine ⟨?_, List.pairwise_cons.mpr hpw⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact hak
      · exact le_trans (hpw.1 x hmem) hak
    · rw [List.pairwise_cons]
      refine ⟨?_, insertDesc_sorted k hpw.2⟩
      intro x hx
      rw [(insertDesc_perm k tl).mem_iff] at hx
      rcases List.mem_cons.mp hx with rfl | hmem
      · omega
      · exact hpw.1 x hmem

lemma removeOne_perm_cons {k : ℕ} :
    ∀ {L : List ℕ}, k ∈ L → (k :: removeOne k L).Perm L
  | [], h => by simp at h
  | a :: tl, h => by
    unfold removeOne
    by_cases hak : a = k
    · subst hak
      simp only [↓reduceIte]
      exact List.Perm.refl _
    · simp only [hak, ↓reduceIte]
      rcases List.mem_cons.mp h with rfl | htl
      · exact False.elim (hak rfl)
      · exact (List.Perm.swap a k (removeOne k tl)).trans ((removeOne_perm_cons htl).cons a)

lemma mem_of_mem_removeOne {k x : ℕ} :
    ∀ {L : List ℕ}, x ∈ removeOne k L → x ∈ L
  | [], h => by simp [removeOne] at h
  | a :: tl, h => by
    unfold removeOne at h
    by_cases hak : a = k
    · subst hak
      simp only [↓reduceIte] at h
      exact List.mem_cons_of_mem a h
    · simp only [hak, ↓reduceIte] at h
      rcases List.mem_cons.mp h with rfl | htl
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (mem_of_mem_removeOne htl)

lemma removeOne_sorted (k : ℕ) :
    ∀ {L : List ℕ}, L.Pairwise (· ≥ ·) → (removeOne k L).Pairwise (· ≥ ·)
  | [], _ => by simp [removeOne]
  | a :: tl, hpw => by
    rw [List.pairwise_cons] at hpw
    unfold removeOne
    by_cases hak : a = k
    · simp only [hak, ↓reduceIte]; exact hpw.2
    · simp only [hak, ↓reduceIte, List.pairwise_cons]
      exact ⟨fun x hx => hpw.1 x (mem_of_mem_removeOne hx), removeOne_sorted k hpw.2⟩

lemma sorted_eq_of_perm :
    ∀ {L1 L2 : List ℕ},
      L1.Pairwise (· ≥ ·) → L2.Pairwise (· ≥ ·) → L1.Perm L2 → L1 = L2
  | [], L2, _, _, hperm => by
    cases L2 with
    | nil => rfl
    | cons b tl2 =>
      have := hperm.length_eq
      simp at this
  | a :: tl1, [], _, _, hperm => by
    have := hperm.length_eq
    simp at this
  | a :: tl1, b :: tl2, h1, h2, hperm => by
    rw [List.pairwise_cons] at h1 h2
    have hab1 : a ≤ b := by
      have ha_mem : a ∈ b :: tl2 := hperm.subset List.mem_cons_self
      rcases List.mem_cons.mp ha_mem with rfl | hmem
      · exact le_rfl
      · exact h2.1 a hmem
    have hab2 : b ≤ a := by
      have hb_mem : b ∈ a :: tl1 := hperm.symm.subset List.mem_cons_self
      rcases List.mem_cons.mp hb_mem with rfl | hmem
      · exact le_rfl
      · exact h1.1 b hmem
    have hab : a = b := le_antisymm hab1 hab2
    subst hab
    rw [sorted_eq_of_perm h1.2 h2.2 (hperm.cons_inv)]

lemma count_cons_nat (k x : ℕ) (L : List ℕ) :
    (k :: L).count x = (if x = k then 1 else 0) + L.count x := by
  rw [List.count_cons]
  by_cases h : x = k
  · subst h; simp [Nat.add_comm]
  · have hne : (k == x) = false := beq_false_of_ne (Ne.symm h)
    simp [hne, h]

lemma list_sum_eq_sum_toFinset_mul_count :
    ∀ L : List ℕ, L.sum = ∑ k ∈ L.toFinset, k * L.count k
  | [] => by simp
  | a :: tl => by
    rw [List.sum_cons, list_sum_eq_sum_toFinset_mul_count tl, List.toFinset_cons]
    by_cases ha : a ∈ tl.toFinset
    · rw [Finset.insert_eq_of_mem ha]
      have hsplit :
          (∑ k ∈ tl.toFinset, k * (a :: tl).count k) =
            a + ∑ k ∈ tl.toFinset, k * tl.count k := by
        rw [← Finset.insert_erase ha, Finset.sum_insert (Finset.notMem_erase a _),
          Finset.sum_insert (Finset.notMem_erase a _)]
        have hrest :
            (∑ k ∈ tl.toFinset.erase a, k * (a :: tl).count k) =
              ∑ k ∈ tl.toFinset.erase a, k * tl.count k := by
          apply Finset.sum_congr rfl
          intro k hk
          have hka : k ≠ a := (Finset.mem_erase.mp hk).1
          rw [count_cons_nat, ite_eq_right_iff.mpr (fun h => False.elim (hka h)), zero_add]
        rw [hrest, count_cons_nat, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
        ring
      rw [hsplit]
    · rw [Finset.sum_insert ha]
      have hcount0 : tl.count a = 0 :=
        List.count_eq_zero.mpr (fun h => ha (List.mem_toFinset.mpr h))
      rw [count_cons_nat, ite_eq_left_iff.mpr (fun h => False.elim (h rfl)), hcount0]
      have hrest :
          (∑ k ∈ tl.toFinset, k * (a :: tl).count k) =
            ∑ k ∈ tl.toFinset, k * tl.count k := by
        apply Finset.sum_congr rfl
        intro k hk
        have hka : k ≠ a := fun h => ha (h ▸ hk)
        rw [count_cons_nat, ite_eq_right_iff.mpr (fun h => False.elim (hka h)), zero_add]
      rw [hrest]
      ring

/-- Insert a part `k > 0` into `μ ⊢ m` when `m + k = n`, producing a partition of `n`. -/
def insertPart {m n : ℕ} (k : ℕ) (hk : 0 < k) (hmk : m + k = n)
    (mu : Partition m) : Partition n where
  parts := insertDesc k mu.parts
  pos := by
    intro x hx
    rw [(insertDesc_perm k mu.parts).mem_iff] at hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hk
    · exact mu.pos x hmem
  sorted := insertDesc_sorted k mu.sorted
  sum_eq := by
    rw [(insertDesc_perm k mu.parts).sum_eq, List.sum_cons, mu.sum_eq]
    omega

/-- Remove one occurrence of `k ∈ λ.parts` from `λ ⊢ n` (`k ≤ n`), producing a partition of `n - k`. -/
def erasePart {n : ℕ} (k : ℕ) (lam : Partition n) (hmem : k ∈ lam.parts) :
    Partition (n - k) where
  parts := removeOne k lam.parts
  pos := fun x hx => lam.pos x (mem_of_mem_removeOne hx)
  sorted := removeOne_sorted k lam.sorted
  sum_eq := by
    have hsum := (removeOne_perm_cons hmem).sum_eq
    rw [List.sum_cons, lam.sum_eq] at hsum
    have hle : k ≤ n := by rw [← lam.sum_eq]; exact List.le_sum_of_mem hmem
    omega

lemma zLambda_insertPart {m n : ℕ} (k : ℕ) (hk : 0 < k) (hmk : m + k = n)
    (mu : Partition m) :
    zLambda (insertPart k hk hmk mu) = (k * (mu.parts.count k + 1)) * zLambda mu := by
  unfold zLambda
  have hperm : (insertPart k hk hmk mu).parts.Perm (k :: mu.parts) :=
    insertDesc_perm k mu.parts
  have hfinset : (insertPart k hk hmk mu).parts.toFinset = insert k mu.parts.toFinset := by
    ext x
    simp [hperm.mem_iff]
  have hcount : ∀ x : ℕ,
      (insertPart k hk hmk mu).parts.count x =
        (if x = k then 1 else 0) + mu.parts.count x := by
    intro x
    rw [hperm.count_eq, count_cons_nat]
  rw [hfinset]
  by_cases hkin : k ∈ mu.parts.toFinset
  · conv_rhs => rw [← Finset.insert_erase hkin]
    conv_lhs => rw [← Finset.insert_erase hkin, Finset.insert_idem]
    rw [Finset.prod_insert (Finset.notMem_erase k _),
      Finset.prod_insert (Finset.notMem_erase k _)]
    have hrest :
        (∏ x ∈ mu.parts.toFinset.erase k,
          x ^ (insertPart k hk hmk mu).parts.count x *
            ((insertPart k hk hmk mu).parts.count x).factorial) =
        ∏ x ∈ mu.parts.toFinset.erase k,
          x ^ mu.parts.count x * (mu.parts.count x).factorial := by
      apply Finset.prod_congr rfl
      intro x hx
      have hxk : x ≠ k := (Finset.mem_erase.mp hx).1
      rw [hcount x, ite_eq_right_iff.mpr (fun h => False.elim (hxk h)), zero_add]
    rw [hrest, hcount k, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
    set c := mu.parts.count k
    have hc1 : 1 + c = c + 1 := Nat.add_comm 1 c
    rw [hc1, pow_succ, Nat.factorial_succ]
    ring
  · rw [Finset.prod_insert hkin]
    have hc0 : mu.parts.count k = 0 :=
      List.count_eq_zero.mpr (fun h => hkin (List.mem_toFinset.mpr h))
    have hrest :
        (∏ x ∈ mu.parts.toFinset,
          x ^ (insertPart k hk hmk mu).parts.count x *
            ((insertPart k hk hmk mu).parts.count x).factorial) =
        ∏ x ∈ mu.parts.toFinset,
          x ^ mu.parts.count x * (mu.parts.count x).factorial := by
      apply Finset.prod_congr rfl
      intro x hx
      have hxk : x ≠ k := fun h => hkin (h ▸ hx)
      rw [hcount x, ite_eq_right_iff.mpr (fun h => False.elim (hxk h)), zero_add]
    rw [hrest, hcount k, ite_eq_left_iff.mpr (fun h => False.elim (h rfl)), hc0]
    simp

/-- Cycle-index weighted partition sum `Z_n(w) = ∑_{λ ⊢ n} z_λ⁻¹ ∏_{k ∈ λ} w(k)` in any
commutative `ℚ`-algebra `R`. -/
def cycleIndexSum {R : Type*} [CommRing R] [Algebra ℚ R] (w : ℕ → R) (n : ℕ) : R :=
  ∑ lam : Partition n, algebraMap ℚ R ((zLambda lam : ℚ)⁻¹) * (lam.parts.map w).prod

lemma cycleIndexSum_zero {R : Type*} [CommRing R] [Algebra ℚ R] (w : ℕ → R) :
    cycleIndexSum w 0 = 1 := by
  unfold cycleIndexSum
  let p0 : Partition 0 :=
    { parts := []
      pos := by simp
      sorted := by simp
      sum_eq := by simp }
  have huniv : (Finset.univ : Finset (Partition 0)) = {p0} := by
    ext lam
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    apply Partition.ext
    cases h : lam.parts with
    | nil => rfl
    | cons a tl =>
      have hpos := lam.pos a (by rw [h]; exact List.mem_cons_self)
      have hsum := lam.sum_eq
      rw [h, List.sum_cons] at hsum
      omega
  rw [huniv, Finset.sum_singleton]
  simp [p0, zLambda]

/-- **Universal Cycle-Index Differential Recurrence**:
For every weight function `w : ℕ → R` into a commutative `ℚ`-algebra `R` and every `n ≥ 0`,
`n · Z_n(w) = ∑_{k=1}^n w(k) · Z_{n-k}(w)`. -/
theorem cycleIndexSum_recurrence {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℕ → R) (n : ℕ) :
    (n : R) * cycleIndexSum w n =
      ∑ k ∈ Finset.Icc 1 n, w k * cycleIndexSum w (n - k) := by
  cases n with
  | zero => simp
  | succ n' =>
    set n := n' + 1
    unfold cycleIndexSum
    rw [Finset.mul_sum]
    have hexpand_lam :
        ∀ lam : Partition n,
          (n : R) * (algebraMap ℚ R ((zLambda lam : ℚ)⁻¹) * (lam.parts.map w).prod) =
            ∑ k ∈ Finset.Icc 1 n,
              ((k * lam.parts.count k : ℕ) : R) *
                algebraMap ℚ R ((zLambda lam : ℚ)⁻¹) * (lam.parts.map w).prod := by
      intro lam
      have hn_sum : n = ∑ k ∈ Finset.Icc 1 n, k * lam.parts.count k := by
        have hsub : lam.parts.toFinset ⊆ Finset.Icc 1 n := by
          intro k hk
          rw [List.mem_toFinset] at hk
          rw [Finset.mem_Icc]
          refine ⟨lam.pos k hk, ?_⟩
          rw [← lam.sum_eq]
          exact List.le_sum_of_mem hk
        conv_lhs => rw [← lam.sum_eq, list_sum_eq_sum_toFinset_mul_count]
        apply Finset.sum_subset hsub
        intro k _ hknot
        have hc0 : lam.parts.count k = 0 :=
          List.count_eq_zero.mpr (fun h => hknot (List.mem_toFinset.mpr h))
        rw [hc0, mul_zero]
      have hn_cast : (n : R) = ∑ k ∈ Finset.Icc 1 n, ((k * lam.parts.count k : ℕ) : R) := by
        conv_lhs => rw [hn_sum]
        push_cast; rfl
      rw [hn_cast, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro k _
      ring
    simp_rw [hexpand_lam]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    rcases hk with ⟨hk1, hkn⟩
    have hk_pos : 0 < k := by omega
    have hmk : (n - k) + k = n := by omega
    rw [Finset.mul_sum]
    let S_has_k := (Finset.univ : Finset (Partition n)).filter (fun lam => k ∈ lam.parts)
    rw [← Finset.sum_subset (Finset.subset_univ S_has_k)]
    · symm
      refine Finset.sum_bij (fun mu _ => insertPart k hk_pos hmk mu) ?_ ?_ ?_ ?_
      · intro mu _
        simp only [S_has_k, Finset.mem_filter, Finset.mem_univ, true_and]
        change k ∈ insertDesc k mu.parts
        rw [(insertDesc_perm k mu.parts).mem_iff]
        exact List.mem_cons_self
      · intro mu1 _ mu2 _ heq
        have hparts_eq : insertDesc k mu1.parts = insertDesc k mu2.parts :=
          congrArg Partition.parts heq
        have hp1 := insertDesc_perm k mu1.parts
        have hp2 := insertDesc_perm k mu2.parts
        have hcons_perm : (k :: mu1.parts).Perm (k :: mu2.parts) :=
          hp1.symm.trans (hparts_eq ▸ hp2)
        exact Partition.ext (sorted_eq_of_perm mu1.sorted mu2.sorted hcons_perm.cons_inv)
      · intro lam hlam
        simp only [S_has_k, Finset.mem_filter, Finset.mem_univ, true_and] at hlam
        refine ⟨erasePart k lam hlam, Finset.mem_univ _, ?_⟩
        apply Partition.ext
        change insertDesc k (removeOne k lam.parts) = lam.parts
        have hp : (insertDesc k (removeOne k lam.parts)).Perm lam.parts :=
          (insertDesc_perm k (removeOne k lam.parts)).trans (removeOne_perm_cons hlam)
        exact sorted_eq_of_perm (insertDesc_sorted k (removeOne_sorted k lam.sorted))
          lam.sorted hp
      · intro mu _
        have hperm := insertDesc_perm k mu.parts
        have hprod :
            ((insertPart k hk_pos hmk mu).parts.map w).prod =
              w k * (mu.parts.map w).prod := by
          change ((insertDesc k mu.parts).map w).prod = w k * (mu.parts.map w).prod
          rw [(hperm.map w).prod_eq, List.map_cons, List.prod_cons]
        have hcnt : (insertPart k hk_pos hmk mu).parts.count k = mu.parts.count k + 1 := by
          change (insertDesc k mu.parts).count k = mu.parts.count k + 1
          rw [hperm.count_eq, count_cons_nat, ite_eq_left_iff.mpr (fun h => False.elim (h rfl)),
            Nat.add_comm]
        rw [hprod, hcnt, zLambda_insertPart]
        have hrat :
            ((k * (mu.parts.count k + 1) : ℕ) : ℚ) *
              (((k * (mu.parts.count k + 1)) * zLambda mu : ℕ) : ℚ)⁻¹ =
            (zLambda mu : ℚ)⁻¹ := by
          have ha_ne : ((k * (mu.parts.count k + 1) : ℕ) : ℚ) ≠ 0 := by positivity
          have hz_ne : (zLambda mu : ℚ) ≠ 0 := by
            exact_mod_cast (ne_of_gt (zLambda_pos mu))
          push_cast
          field_simp [ha_ne, hz_ne]
        have halg :
            ((k * (mu.parts.count k + 1) : ℕ) : R) *
              algebraMap ℚ R ((((k * (mu.parts.count k + 1)) * zLambda mu : ℕ) : ℚ)⁻¹) =
            algebraMap ℚ R ((zLambda mu : ℚ)⁻¹) := by
          rw [← map_natCast (algebraMap ℚ R), ← map_mul, hrat]
        rw [halg]
        ring
    · intro lam _ hnot
      simp only [S_has_k, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hc0 : lam.parts.count k = 0 := List.count_eq_zero.mpr hnot
      simp [hc0]

/-- Uniqueness of sequences satisfying the cycle-index recurrence over any `ℚ`-algebra `R`. -/
lemma cycleIndexSum_eq_of_rec {R : Type*} [CommRing R] [Algebra ℚ R]
    (w : ℕ → R) (A : ℕ → R)
    (h0 : A 0 = 1)
    (hrec : ∀ n : ℕ, 1 ≤ n → (n : R) * A n = ∑ k ∈ Finset.Icc 1 n, w k * A (n - k)) :
    ∀ n : ℕ, cycleIndexSum w n = A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => rw [cycleIndexSum_zero, h0]
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have h1 := cycleIndexSum_recurrence w (m + 1)
      have h2 := hrec (m + 1) hm1
      have hsum_eq :
          (∑ k ∈ Finset.Icc 1 (m + 1), w k * cycleIndexSum w (m + 1 - k)) =
            ∑ k ∈ Finset.Icc 1 (m + 1), w k * A (m + 1 - k) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [ih (m + 1 - k) (by omega)]
      rw [hsum_eq, ← h2] at h1
      have hinv : algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * ((m + 1 : ℕ) : R) = 1 := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul]
        have hne : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        rw [inv_mul_cancel₀ hne, map_one]
      calc
        cycleIndexSum w (m + 1)
          = (algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * ((m + 1 : ℕ) : R)) *
              cycleIndexSum w (m + 1) := by rw [hinv, one_mul]
        _ = algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) *
              (((m + 1 : ℕ) : R) * cycleIndexSum w (m + 1)) := by ring
        _ = algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) *
              (((m + 1 : ℕ) : R) * A (m + 1)) := by rw [h1]
        _ = (algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * ((m + 1 : ℕ) : R)) * A (m + 1) := by ring
        _ = A (m + 1) := by rw [hinv, one_mul]

/-! ## 2. Logarithmic Derivative on `PowerSeries` and Molien–Weyl Product Series -/

/-- Rational `N`-variable Laurent polynomial ring `ℚ[u₀^{±1}, …, u_{N-1}^{±1}]`. -/
abbrev LPolyQ (N : ℕ) := AddMonoidAlgebra ℚ (Fin N → ℤ)

/-- Constant term `[u^0] P ∈ ℚ` of `P ∈ LPolyQ N`. -/
def ctQ {N : ℕ} (P : LPolyQ N) : ℚ := P.coeff 0

@[simp] lemma ctQ_add {N : ℕ} (P Q : LPolyQ N) : ctQ (P + Q) = ctQ P + ctQ Q := rfl
@[simp] lemma ctQ_sub {N : ℕ} (P Q : LPolyQ N) : ctQ (P - Q) = ctQ P - ctQ Q := rfl
@[simp] lemma ctQ_zero {N : ℕ} : ctQ (0 : LPolyQ N) = 0 := rfl

lemma ctQ_sum {N : ℕ} {ι : Type*} (s : Finset ι) (g : ι → LPolyQ N) :
    ctQ (∑ x ∈ s, g x) = ∑ x ∈ s, ctQ (g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ctQ_add, ih, Finset.sum_insert ha]

/-- Monomial `c · u^e` in `LPolyQ N`. -/
def lmonomQ {N : ℕ} (e : Fin N → ℤ) (c : ℚ) : LPolyQ N :=
  AddMonoidAlgebra.single e c

/-- Underlying map of the canonical coefficient inclusion `LPoly N →+* LPolyQ N`. -/
def intToQPolyFun {N : ℕ} (P : LPoly N) : LPolyQ N :=
  P.coeff.sum fun e c => AddMonoidAlgebra.single e (c : ℚ)

lemma coeff_intToQPolyFun {N : ℕ} (P : LPoly N) (d : Fin N → ℤ) :
    (intToQPolyFun P).coeff d = (P.coeff d : ℚ) := by
  unfold intToQPolyFun
  rw [Finsupp.sum]
  have hsum_c :
      ∀ (s : Finset (Fin N → ℤ)) (g : (Fin N → ℤ) → LPolyQ N),
        (∑ x ∈ s, g x).coeff d = ∑ x ∈ s, (g x).coeff d := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((g a).coeff d + ·) ih
  rw [hsum_c]
  have hsingle : ∀ e : Fin N → ℤ,
      (AddMonoidAlgebra.single e (P.coeff e : ℚ)).coeff d =
        if e = d then (P.coeff e : ℚ) else 0 := by
    intro e
    change (Finsupp.single e (P.coeff e : ℚ)) d = _
    by_cases h : e = d
    · subst h; simp
    · have h' : d ≠ e := Ne.symm h
      simp [h, h']
  simp_rw [hsingle]
  by_cases hd : d ∈ P.coeff.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro e _ hed; simp [hed]
    · intro hnot; exact False.elim (hnot hd)
  · rw [Finsupp.notMem_support_iff.mp hd, Int.cast_zero, Finset.sum_eq_zero]
    intro e he
    have hed : e ≠ d := fun h => hd (h ▸ he)
    simp [hed]

lemma support_coeff_intToQPolyFun {N : ℕ} (P : LPoly N) :
    (intToQPolyFun P).coeff.support = P.coeff.support := by
  ext e
  simp [Finsupp.mem_support_iff, coeff_intToQPolyFun]

/-- Canonical coefficient inclusion `LPoly N →+* LPolyQ N`. -/
def intToQPoly {N : ℕ} : LPoly N →+* LPolyQ N where
  toFun := intToQPolyFun
  map_zero' := by
    ext d
    simp [coeff_intToQPolyFun]
  map_one' := by
    ext d
    rw [coeff_intToQPolyFun, AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def]
    change (((Finsupp.single 0 (1 : ℤ)) d : ℤ) : ℚ) = (Finsupp.single 0 (1 : ℚ)) d
    by_cases hd : (0 : Fin N → ℤ) = d
    · subst hd; simp
    · have hd' : d ≠ 0 := Ne.symm hd
      simp [hd']
  map_add' P Q := by
    ext d
    change (intToQPolyFun (P + Q)).coeff d = (intToQPolyFun P).coeff d + (intToQPolyFun Q).coeff d
    rw [coeff_intToQPolyFun, coeff_intToQPolyFun, coeff_intToQPolyFun]
    change ((P.coeff d + Q.coeff d : ℤ) : ℚ) = _
    push_cast; rfl
  map_mul' P Q := by
    ext d
    rw [coeff_intToQPolyFun, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum, Finsupp.sum, support_coeff_intToQPolyFun P]
    simp_rw [Finsupp.sum, support_coeff_intToQPolyFun Q, coeff_intToQPolyFun]
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro m₁ _
    rw [Int.cast_sum]
    apply Finset.sum_congr rfl
    intro m₂ _
    split_ifs <;> simp

lemma ctQ_intToQPoly {N : ℕ} (P : LPoly N) : ctQ (intToQPoly P) = (ct P : ℚ) :=
  coeff_intToQPolyFun P 0

lemma intToQPoly_lvar {N : ℕ} (a : Fin N) (d : ℤ) :
    intToQPoly (lvar a d) = lmonomQ (Pi.single a d) 1 := by
  ext e
  change (intToQPolyFun (lvar a d)).coeff e = (AddMonoidAlgebra.single (Pi.single a d) (1 : ℚ)).coeff e
  rw [coeff_intToQPolyFun]
  unfold lvar
  change (((Finsupp.single (Pi.single a d) (1 : ℤ)) e : ℤ) : ℚ) =
    (Finsupp.single (Pi.single a d) (1 : ℚ)) e
  by_cases h : Pi.single a d = e
  · subst h; simp
  · have h' : e ≠ Pi.single a d := Ne.symm h
    simp [h']

lemma natCast_lpolyQ {N : ℕ} (n : ℕ) : (n : LPolyQ N) = lmonomQ 0 (n : ℚ) := by
  unfold lmonomQ
  induction n with
  | zero => simp
  | succ m ih =>
    push_cast
    rw [ih, AddMonoidAlgebra.one_def, ← AddMonoidAlgebra.single_add]

lemma ofNat_two_lpolyQ {N : ℕ} : (2 : LPolyQ N) = lmonomQ 0 2 := by
  simpa using natCast_lpolyQ (N := N) 2

lemma ctQ_algebraMap_mul {N : ℕ} (q : ℚ) (P : LPolyQ N) :
    ctQ (algebraMap ℚ (LPolyQ N) q * P) = q * ctQ P := by
  rw [← Algebra.smul_def]
  rfl

/-- Euler degree operator `X · d/dX` on `PowerSeries R`. -/
def xDeriv {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n => (n : R) * PowerSeries.coeff n F

lemma xDeriv_mul {R : Type*} [CommRing R] (F G : PowerSeries R) :
    xDeriv (F * G) = xDeriv F * G + F * xDeriv G := by
  apply PowerSeries.ext
  intro n
  simp only [xDeriv, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  rw [← hp]
  push_cast
  ring

/-- Inverse-square geometric series `(1 - X · u^e)⁻² = ∑_{n ≥ 0} (n + 1) u^{n e} X^n`. -/
def invSqSeries {N : ℕ} (e : Fin N → ℤ) : PowerSeries (LPolyQ N) :=
  PowerSeries.mk fun n => lmonomQ (n • e) ((n + 1 : ℕ) : ℚ)

/-- Logarithmic derivative weight series `∑_{k ≥ 1} 2 u^{k e} X^k` of `(1 - X · u^e)⁻²`. -/
def weightSeriesSingle {N : ℕ} (e : Fin N → ℤ) : PowerSeries (LPolyQ N) :=
  PowerSeries.mk fun k => if k = 0 then 0 else lmonomQ (k • e) 2

lemma sum_two_mul_rev_succ :
    ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, 2 * (n - k + 1)) = n * (n + 1)
  | 0 => by simp
  | m + 1 => by
    have hbij :
        (∑ k ∈ Finset.Icc 1 (m + 1), 2 * (m + 1 - k + 1)) =
          2 * (m + 1) + ∑ j ∈ Finset.Icc 1 m, 2 * (m - j + 1) := by
      have hins : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hins, Finset.sum_insert (by simp)]
      have hfirst : 2 * (m + 1 - 1 + 1) = 2 * (m + 1) := by omega
      rw [hfirst]
      congr 1
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_Icc] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; rw [Finset.mem_Icc] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_Icc] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro k hk; rw [Finset.mem_Icc] at hk; congr 1; omega
    rw [hbij, sum_two_mul_rev_succ m]
    ring

lemma xDeriv_invSqSeries {N : ℕ} (e : Fin N → ℤ) :
    xDeriv (invSqSeries e) = weightSeriesSingle e * invSqSeries e := by
  apply PowerSeries.ext
  intro n
  simp only [xDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  cases n with
  | zero => simp [weightSeriesSingle, invSqSeries]
  | succ m =>
    set n := m + 1
    have hbij :
        (∑ p ∈ Finset.antidiagonal n,
          PowerSeries.coeff p.1 (weightSeriesSingle e) *
            PowerSeries.coeff p.2 (invSqSeries e)) =
        ∑ k ∈ Finset.Icc 1 n,
          lmonomQ (k • e) 2 * lmonomQ ((n - k) • e) ((n - k + 1 : ℕ) : ℚ) := by
      let S_pos := (Finset.antidiagonal n).filter (fun p => p.1 ≠ 0)
      rw [← Finset.sum_subset (Finset.filter_subset _ _ : S_pos ⊆ Finset.antidiagonal n)]
      · refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
          rw [Finset.mem_Icc]; omega
        · intro p1 hp1 p2 hp2 h
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp1 hp2
          ext <;> omega
        · intro k hk
          rw [Finset.mem_Icc] at hk
          refine ⟨(k, n - k), ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_antidiagonal]
          omega
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
          have hp2 : p.2 = n - p.1 := by omega
          simp [weightSeriesSingle, invSqSeries, hp.2, hp2]
      · intro p _ hnot
        simp only [Finset.mem_filter, not_and, not_not] at hnot
        have hp0 : p.1 = 0 := hnot (by assumption)
        simp [weightSeriesSingle, hp0]
    rw [hbij]
    have hmul_mon : ∀ k ∈ Finset.Icc 1 n,
        lmonomQ (k • e) 2 * lmonomQ ((n - k) • e) ((n - k + 1 : ℕ) : ℚ) =
          lmonomQ (n • e) (((2 * (n - k + 1) : ℕ) : ℚ)) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      unfold lmonomQ
      rw [AddMonoidAlgebra.single_mul_single, ← add_nsmul]
      have hnk : k + (n - k) = n := by omega
      rw [hnk]
      congr 1
      push_cast; ring
    have hsum_single :
        ∀ (s : Finset ℕ) (f : ℕ → ℚ),
          (∑ k ∈ s, lmonomQ (n • e) (f k)) = lmonomQ (n • e) (∑ k ∈ s, f k) := by
      intro s f
      classical
      induction s using Finset.induction_on with
      | empty => simp [lmonomQ]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, ih, Finset.sum_insert ha]
        unfold lmonomQ
        rw [AddMonoidAlgebra.single_add]
    rw [Finset.sum_congr rfl hmul_mon, hsum_single]
    have hsum_q :
        (∑ k ∈ Finset.Icc 1 n, ((2 * (n - k + 1) : ℕ) : ℚ)) = ((n * (n + 1) : ℕ) : ℚ) := by
      exact_mod_cast sum_two_mul_rev_succ n
    rw [hsum_q]
    simp only [invSqSeries, PowerSeries.coeff_mk]
    have hnat_mul :
        (n : LPolyQ N) * lmonomQ (n • e) ((n + 1 : ℕ) : ℚ) =
          lmonomQ (n • e) (((n * (n + 1) : ℕ) : ℚ)) := by
      rw [natCast_lpolyQ n]
      unfold lmonomQ
      rw [AddMonoidAlgebra.single_mul_single, zero_add]
      congr 1
      push_cast; ring
    exact hnat_mul

/-- Product `∏_{e ∈ L} (1 - X · u^e)⁻²` in `PowerSeries (LPolyQ N)`. -/
def molienProductSeries {N : ℕ} (L : List (Fin N → ℤ)) : PowerSeries (LPolyQ N) :=
  (L.map invSqSeries).prod

lemma molienProductSeries_coeff_zero {N : ℕ} :
    ∀ L : List (Fin N → ℤ), PowerSeries.coeff 0 (molienProductSeries L) = 1
  | [] => by simp [molienProductSeries]
  | e :: tl => by
    simp only [molienProductSeries, List.map_cons, List.prod_cons, PowerSeries.coeff_mul]
    have hant0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    rw [hant0, Finset.sum_singleton]
    have htl := molienProductSeries_coeff_zero tl
    unfold molienProductSeries at htl
    rw [htl, mul_one]
    simp only [invSqSeries, PowerSeries.coeff_mk, zero_nsmul, zero_add, Nat.cast_one]
    rfl

lemma xDeriv_molienProductSeries {N : ℕ} :
    ∀ L : List (Fin N → ℤ),
      xDeriv (molienProductSeries L) =
        (L.map weightSeriesSingle).sum * molienProductSeries L
  | [] => by
    apply PowerSeries.ext
    intro n
    cases n <;> simp [molienProductSeries, xDeriv]
  | e :: tl => by
    have ih := xDeriv_molienProductSeries tl
    unfold molienProductSeries at ih ⊢
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [xDeriv_mul, xDeriv_invSqSeries, ih]
    ring

lemma coeff_sum_weightSeriesSingle {N : ℕ} (L : List (Fin N → ℤ)) {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.coeff k ((L.map weightSeriesSingle).sum) =
      (L.map (fun e => lmonomQ (k • e) 2)).sum := by
  have hne : k ≠ 0 := by omega
  induction L with
  | nil => simp
  | cons e tl ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih]
    congr 1
    simp [weightSeriesSingle, hne]

lemma coeff_zero_sum_weightSeriesSingle {N : ℕ} (L : List (Fin N → ℤ)) :
    PowerSeries.coeff 0 ((L.map weightSeriesSingle).sum) = 0 := by
  induction L with
  | nil => simp
  | cons e tl ih =>
    rw [List.map_cons, List.sum_cons, map_add, ih, add_zero]
    unfold weightSeriesSingle
    rw [PowerSeries.coeff_mk]
    simp

/-- **Universal Molien–Weyl Product Evaluation of Cycle-Index Sums**:
Whenever `w(k) = ∑_{e ∈ L} 2 u^{k e}` for all `k ≥ 1`, the cycle-index sum `Z_n(w)` equals the
`X^n`-coefficient of `∏_{e ∈ L} (1 - X · u^e)⁻²`. -/
theorem cycleIndexSum_eq_coeff_molienProductSeries {N : ℕ}
    (w : ℕ → LPolyQ N) (L : List (Fin N → ℤ))
    (hw : ∀ k : ℕ, 1 ≤ k → w k = (L.map (fun e => lmonomQ (k • e) 2)).sum) :
    ∀ n : ℕ, cycleIndexSum w n = PowerSeries.coeff n (molienProductSeries L) := by
  apply cycleIndexSum_eq_of_rec w (fun n => PowerSeries.coeff n (molienProductSeries L))
  · exact molienProductSeries_coeff_zero L
  · intro n hn1
    have hderiv := congrArg (PowerSeries.coeff n) (xDeriv_molienProductSeries L)
    simp only [xDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hderiv
    rw [hderiv]
    let S_pos := (Finset.antidiagonal n).filter (fun p => p.1 ≠ 0)
    rw [← Finset.sum_subset (Finset.filter_subset _ _ : S_pos ⊆ Finset.antidiagonal n)]
    · refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        rw [Finset.mem_Icc]; omega
      · intro p1 hp1 p2 hp2 h
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp1 hp2
        ext <;> omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨(k, n - k), ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_antidiagonal]
        omega
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        have hp1_ge : 1 ≤ p.1 := by omega
        have hp2 : p.2 = n - p.1 := by omega
        rw [coeff_sum_weightSeriesSingle L hp1_ge, ← hw p.1 hp1_ge, hp2]
    · intro p _ hnot
      simp only [Finset.mem_filter, not_and, not_not] at hnot
      have hp0 : p.1 = 0 := hnot (by assumption)
      rw [hp0, coeff_zero_sum_weightSeriesSingle L, zero_mul]

/-! ## 3. Theorem 5: Complete Proof of Hemmer–Straub–Westrem Conjecture 6.1 -/

private lemma powerSeries_cancel_left_of_coeff_zero_one {U A B : PowerSeries ℚ}
    (hU : PowerSeries.coeff 0 U = 1) (h : U * A = U * B) :
    A = B := by
  suffices hzero : ∀ C : PowerSeries ℚ, U * C = 0 → ∀ n : ℕ, PowerSeries.coeff n C = 0 by
    have hsub : U * (A - B) = 0 := by rw [mul_sub, h, sub_self]
    ext n
    exact sub_eq_zero.mp (by simpa [map_sub] using hzero (A - B) hsub n)
  intro C hUC n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn0 : PowerSeries.coeff n (U * C) = 0 := by rw [hUC]; simp
    rw [PowerSeries.coeff_mul] at hn0
    have hmem0 : (0, n) ∈ Finset.antidiagonal n := by simp
    rw [← Finset.insert_erase hmem0, Finset.sum_insert (Finset.notMem_erase _ _)] at hn0
    have hrest :
        (∑ p ∈ (Finset.antidiagonal n).erase (0, n),
          PowerSeries.coeff p.1 U * PowerSeries.coeff p.2 C) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rcases Finset.mem_erase.mp hp with ⟨hne, hant⟩
      rw [Finset.mem_antidiagonal] at hant
      have hp2_lt : p.2 < n := by
        by_contra hge
        apply hne
        ext <;> omega
      rw [ih p.2 hp2_lt, mul_zero]
    rw [hrest, add_zero, hU, one_mul] at hn0
    exact hn0

/-- Root list `[-1, 0, 1]` for `N = 1` (`B_1`). -/
def b1RootList : List (Fin 1 → ℤ) :=
  [fun _ => -1, fun _ => 0, fun _ => 1]

lemma intToQPoly_orthogonalFactor_one (k : ℕ) :
    intToQPoly (orthogonalFactor 1 k) =
      (b1RootList.map (fun e => lmonomQ (k • e) 2)).sum := by
  rw [orthogonalFactor_one]
  unfold trinomFactor1 b1RootList
  simp only [map_mul, map_ofNat, map_add, intToQPoly_lvar,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have h1 : intToQPoly (1 : LPoly 1) = lmonomQ 0 1 := by
    unfold intToQPoly lmonomQ
    rw [map_one, AddMonoidAlgebra.one_def]
  rw [h1]
  have hmul2 : ∀ e : Fin 1 → ℤ, (2 : LPolyQ 1) * lmonomQ e 1 = lmonomQ e 2 := by
    intro e
    rw [ofNat_two_lpolyQ]
    unfold lmonomQ
    rw [AddMonoidAlgebra.single_mul_single, zero_add]
    norm_num
  rw [mul_add, mul_add, hmul2, hmul2, hmul2]
  have he1 : Pi.single (0 : Fin 1) (-(k : ℤ)) = k • (fun _ : Fin 1 => (-1 : ℤ)) := by
    ext i; have hi := Subsingleton.elim i 0; subst hi; simp
  have he0 : (0 : Fin 1 → ℤ) = k • (fun _ : Fin 1 => (0 : ℤ)) := by
    ext i; simp
  have he2 : Pi.single (0 : Fin 1) (k : ℤ) = k • (fun _ : Fin 1 => (1 : ℤ)) := by
    ext i; have hi := Subsingleton.elim i 0; subst hi; simp
  rw [he1, he0, he2]
  abel

/-- Alternating square/oblong series
`∑_{a ≥ 0} (a+1)² t^{2a} - ∑_{a ≥ 0} (a+1)(a+2) t^{2a+1}` arising from
`1/2 · ct_u[(2 - u - u⁻¹)(1 - tu)⁻²(1 - tu⁻¹)⁻²]`. -/
def altSqSeries : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    if m % 2 = 0 then (((m / 2 + 1) ^ 2 : ℕ) : ℚ)
    else - ((((m / 2 + 1) * (m / 2 + 2) : ℕ) : ℚ))

/-- Generating series `H_1(t) = ∑_{n ≥ 0} (∑_{λ ⊢ n} z_λ⁻¹ · amdeberhanLHS 1 λ) t^n`. -/
def H1Series : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ lam : Partition n, (amdeberhanLHS 1 lam : ℚ) / (zLambda lam : ℚ)

lemma question_2_1_N1_eq_cycleIndex (n : ℕ) :
    (2 : ℚ) * PowerSeries.coeff n H1Series =
      ctQ (intToQPoly (orthogonalKernel 1) *
        cycleIndexSum (fun k => intToQPoly (orthogonalFactor 1 k)) n) := by
  simp only [H1Series, PowerSeries.coeff_mk, Finset.mul_sum]
  unfold cycleIndexSum
  rw [Finset.mul_sum, ctQ_sum]
  apply Finset.sum_congr rfl
  intro lam _
  have hlhs := amdeberhanLHS_eq_orthogonal_ct 1 lam
  have hfac : ((2 ^ 1 * (1 : ℕ).factorial : ℕ) : ℤ) = 2 := by norm_num
  rw [hfac] at hlhs
  have hlhs_q :
      (2 : ℚ) * (amdeberhanLHS 1 lam : ℚ) =
        ctQ (intToQPoly (orthogonalKernel 1 * (lam.parts.map (orthogonalFactor 1)).prod)) := by
    rw [ctQ_intToQPoly]
    exact_mod_cast hlhs
  have hdiv :
      (2 : ℚ) * ((amdeberhanLHS 1 lam : ℚ) / (zLambda lam : ℚ)) =
        (zLambda lam : ℚ)⁻¹ * ((2 : ℚ) * (amdeberhanLHS 1 lam : ℚ)) := by
    ring
  rw [hdiv, hlhs_q, map_mul, map_listProd, List.map_map, Function.comp_def]
  have hmul_comm :
      intToQPoly (orthogonalKernel 1) *
        (algebraMap ℚ (LPolyQ 1) ((zLambda lam : ℚ)⁻¹) *
          (List.map (fun k => intToQPoly (orthogonalFactor 1 k)) lam.parts).prod) =
      algebraMap ℚ (LPolyQ 1) ((zLambda lam : ℚ)⁻¹) *
        (intToQPoly (orthogonalKernel 1) *
          (List.map (fun k => intToQPoly (orthogonalFactor 1 k)) lam.parts).prod) := by
    ring
  rw [hmul_comm, ctQ_algebraMap_mul]

private lemma eq_sum_single_lpolyQ (P : LPolyQ 1) :
    P = ∑ e ∈ P.coeff.support, AddMonoidAlgebra.single e (P.coeff e) := by
  ext d
  have hsum_c :
      ∀ (s : Finset (Fin 1 → ℤ)) (g : (Fin 1 → ℤ) → LPolyQ 1),
        (∑ x ∈ s, g x).coeff d = ∑ x ∈ s, (g x).coeff d := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((g a).coeff d + ·) ih
  rw [hsum_c]
  have hsingle : ∀ e : Fin 1 → ℤ,
      (AddMonoidAlgebra.single e (P.coeff e)).coeff d =
        if e = d then P.coeff e else 0 := by
    intro e
    change (Finsupp.single e (P.coeff e)) d = _
    by_cases h : e = d
    · subst h; simp
    · have h' : d ≠ e := Ne.symm h
      simp [h, h']
  simp_rw [hsingle]
  by_cases hd : d ∈ P.coeff.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro e _ hed; simp [hed]
    · intro hnot; exact False.elim (hnot hd)
  · rw [Finsupp.notMem_support_iff.mp hd, eq_comm, Finset.sum_eq_zero]
    intro e he
    have hed : e ≠ d := fun h => hd (h ▸ he)
    simp [hed]

private lemma ctQ_lmonomQ_mul_one (s : ℤ) (P : LPolyQ 1) :
    ctQ (lmonomQ (Pi.single (0 : Fin 1) s) 1 * P) = P.coeff (fun _ => -s) := by
  conv_lhs => rw [eq_sum_single_lpolyQ P]
  unfold lmonomQ
  rw [Finset.mul_sum, ctQ_sum]
  have hterm : ∀ e : Fin 1 → ℤ,
      ctQ (AddMonoidAlgebra.single (Pi.single (0 : Fin 1) s) (1 : ℚ) *
        AddMonoidAlgebra.single e (P.coeff e)) =
      if e = (fun _ : Fin 1 => -s) then P.coeff e else 0 := by
    intro e
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    unfold ctQ
    change (Finsupp.single (Pi.single (0 : Fin 1) s + e) (P.coeff e)) 0 = _
    by_cases he : e = (fun _ : Fin 1 => -s)
    · subst he
      have h0 : Pi.single (0 : Fin 1) s + (fun _ : Fin 1 => -s) = 0 := by
        ext i; have hi := Subsingleton.elim i 0; subst hi; simp
      rw [h0]
      simp
    · have hne0 : (0 : Fin 1 → ℤ) ≠ Pi.single (0 : Fin 1) s + e := by
        intro h
        apply he
        ext i
        have hi := Subsingleton.elim i 0; subst hi
        have h0 := congrFun h 0
        simp at h0; omega
      simp [he, hne0]
  simp_rw [hterm]
  by_cases hsupp : (fun _ : Fin 1 => -s) ∈ P.coeff.support
  · rw [Finset.sum_eq_single (fun _ : Fin 1 => -s)]
    · simp
    · intro b _ hbne; simp [hbne]
    · intro hnot; exact False.elim (hnot hsupp)
  · rw [Finsupp.notMem_support_iff.mp hsupp, Finset.sum_eq_zero]
    intro b hb
    have hbne : b ≠ (fun _ : Fin 1 => -s) := fun h => hsupp (h ▸ hb)
    simp [hbne]

private lemma ctQ_orthogonalKernel_one_mul (P : LPolyQ 1) :
    ctQ (intToQPoly (orthogonalKernel 1) * P) =
      (2 : ℚ) * P.coeff (fun _ => 0) -
        P.coeff (fun _ => -1) - P.coeff (fun _ => 1) := by
  rw [orthogonalKernel_one]
  simp only [map_sub, map_ofNat, intToQPoly_lvar, sub_mul, ctQ_sub]
  have h2m : ctQ ((2 : LPolyQ 1) * P) = (2 : ℚ) * P.coeff (fun _ => 0) := by
    have h2a : (2 : LPolyQ 1) = algebraMap ℚ (LPolyQ 1) 2 :=
      (map_ofNat (algebraMap ℚ (LPolyQ 1)) 2).symm
    rw [h2a, ctQ_algebraMap_mul]
    rfl
  rw [h2m, ctQ_lmonomQ_mul_one 1 P, ctQ_lmonomQ_mul_one (-1) P, neg_neg]

private lemma coeff_invSqPair (m : ℕ) (d : ℤ) :
    (PowerSeries.coeff m
      (invSqSeries (fun _ : Fin 1 => (-1 : ℤ)) *
        invSqSeries (fun _ : Fin 1 => (1 : ℤ)))).coeff (fun _ : Fin 1 => d) =
      ∑ p ∈ Finset.antidiagonal m,
        if (p.2 : ℤ) - (p.1 : ℤ) = d then (((p.1 + 1) * (p.2 + 1) : ℕ) : ℚ) else 0 := by
  rw [PowerSeries.coeff_mul]
  have hsum_c :
      ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → LPolyQ 1),
        (∑ x ∈ s, g x).coeff (fun _ => d) = ∑ x ∈ s, (g x).coeff (fun _ => d) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((g a).coeff (fun _ => d) + ·) ih
  rw [hsum_c]
  apply Finset.sum_congr rfl
  intro p _
  simp only [invSqSeries, PowerSeries.coeff_mk]
  unfold lmonomQ
  rw [AddMonoidAlgebra.single_mul_single]
  change (Finsupp.single (p.1 • (fun _ : Fin 1 => (-1 : ℤ)) +
      p.2 • (fun _ : Fin 1 => (1 : ℤ)))
    (((p.1 + 1 : ℕ) : ℚ) * ((p.2 + 1 : ℕ) : ℚ))) (fun _ => d) = _
  have hcond :
      ((p.1 • (fun _ : Fin 1 => (-1 : ℤ)) + p.2 • (fun _ : Fin 1 => (1 : ℤ))) =
        (fun _ : Fin 1 => d)) ↔
      ((p.2 : ℤ) - (p.1 : ℤ) = d) := by
    constructor
    · intro h
      have h0 := congrFun h 0
      simp at h0
      omega
    · intro hd
      ext i
      simp; omega
  by_cases h : (p.2 : ℤ) - (p.1 : ℤ) = d
  · have heq : (p.1 • (fun _ : Fin 1 => (-1 : ℤ)) + p.2 • (fun _ : Fin 1 => (1 : ℤ))) =
        (fun _ : Fin 1 => d) := hcond.mpr h
    rw [heq]
    simp [h]
  · have hne' : (fun _ : Fin 1 => d) ≠
        (p.1 • (fun _ : Fin 1 => (-1 : ℤ)) + p.2 • (fun _ : Fin 1 => (1 : ℤ))) :=
      fun hh => h (hcond.mp hh.symm)
    rw [Finsupp.single_apply,
      ite_eq_right_iff.mpr (fun hh => False.elim (hne' hh)),
      ite_eq_right_iff.mpr (fun hh => False.elim (h hh))]

private lemma ctQ_orthogonalKernel_one_mul_invSqPair (m : ℕ) :
    ctQ (intToQPoly (orthogonalKernel 1) *
      PowerSeries.coeff m
        (invSqSeries (fun _ : Fin 1 => (-1 : ℤ)) *
          invSqSeries (fun _ : Fin 1 => (1 : ℤ)))) =
      (2 : ℚ) * PowerSeries.coeff m altSqSeries := by
  rw [ctQ_orthogonalKernel_one_mul,
    coeff_invSqPair m 0, coeff_invSqPair m (-1), coeff_invSqPair m 1]
  simp only [altSqSeries, PowerSeries.coeff_mk]
  by_cases hmod : m % 2 = 0
  · simp only [hmod, ↓reduceIte]
    let a := m / 2
    have hm_eq : m = 2 * a := by dsimp [a]; omega
    have h0_val :
        (∑ p ∈ Finset.antidiagonal m,
          if (p.2 : ℤ) - (p.1 : ℤ) = 0 then (((p.1 + 1) * (p.2 + 1) : ℕ) : ℚ) else 0) =
        (((a + 1) ^ 2 : ℕ) : ℚ) := by
      have hmem_aa : (a, a) ∈ Finset.antidiagonal m := by
        rw [Finset.mem_antidiagonal]; omega
      rw [Finset.sum_eq_single (a, a)]
      · simp; ring
      · intro p hp hpne
        rw [Finset.mem_antidiagonal] at hp
        have hne : (p.2 : ℤ) - (p.1 : ℤ) ≠ 0 := by
          intro h; apply hpne; ext <;> omega
        simp [hne]
      · intro hnot; exact False.elim (hnot hmem_aa)
    have hm1_val :
        (∑ p ∈ Finset.antidiagonal m,
          if (p.2 : ℤ) - (p.1 : ℤ) = -1 then (((p.1 + 1) * (p.2 + 1) : ℕ) : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      have hne : (p.2 : ℤ) - (p.1 : ℤ) ≠ -1 := by omega
      simp [hne]
    have hp1_val :
        (∑ p ∈ Finset.antidiagonal m,
          if (p.2 : ℤ) - (p.1 : ℤ) = 1 then (((p.1 + 1) * (p.2 + 1) : ℕ) : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      have hne : (p.2 : ℤ) - (p.1 : ℤ) ≠ 1 := by omega
      simp [hne]
    rw [h0_val, hm1_val, hp1_val]
    dsimp [a]
    ring
  · simp only [hmod, ↓reduceIte]
    let a := m / 2
    have hm_eq : m = 2 * a + 1 := by dsimp [a]; omega
    have h0_val :
        (∑ p ∈ Finset.antidiagonal m,
          if (p.2 : ℤ) - (p.1 : ℤ) = 0 then (((p.1 + 1) * (p.2 + 1) : ℕ) : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      have hne : (p.2 : ℤ) - (p.1 : ℤ) ≠ 0 := by omega
      simp [hne]
    have hm1_val :
        (∑ p ∈ Finset.antidiagonal m,
          if (p.2 : ℤ) - (p.1 : ℤ) = -1 then (((p.1 + 1) * (p.2 + 1) : ℕ) : ℚ) else 0) =
        ((((a + 1) * (a + 2) : ℕ) : ℚ)) := by
      have hmem : (a + 1, a) ∈ Finset.antidiagonal m := by
        rw [Finset.mem_antidiagonal]; omega
      rw [Finset.sum_eq_single (a + 1, a)]
      · have hd : (a : ℤ) - ((a + 1 : ℕ) : ℤ) = -1 := by omega
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hd))]
        push_cast; ring
      · intro p hp hpne
        rw [Finset.mem_antidiagonal] at hp
        have hne : (p.2 : ℤ) - (p.1 : ℤ) ≠ -1 := by
          intro h; apply hpne; ext <;> omega
        simp [hne]
      · intro hnot; exact False.elim (hnot hmem)
    have hp1_val :
        (∑ p ∈ Finset.antidiagonal m,
          if (p.2 : ℤ) - (p.1 : ℤ) = 1 then (((p.1 + 1) * (p.2 + 1) : ℕ) : ℚ) else 0) =
        ((((a + 1) * (a + 2) : ℕ) : ℚ)) := by
      have hmem : (a, a + 1) ∈ Finset.antidiagonal m := by
        rw [Finset.mem_antidiagonal]; omega
      rw [Finset.sum_eq_single (a, a + 1)]
      · have hd : ((a + 1 : ℕ) : ℤ) - (a : ℤ) = 1 := by omega
        rw [ite_eq_left_iff.mpr (fun hn => False.elim (hn hd))]
      · intro p hp hpne
        rw [Finset.mem_antidiagonal] at hp
        have hne : (p.2 : ℤ) - (p.1 : ℤ) ≠ 1 := by
          intro h; apply hpne; ext <;> omega
        simp [hne]
      · intro hnot; exact False.elim (hnot hmem)
    rw [h0_val, hm1_val, hp1_val]
    dsimp [a]
    ring

lemma H1Series_eq_linear_mul_altSqSeries :
    H1Series = (PowerSeries.mk fun b => ((b + 1 : ℕ) : ℚ)) * altSqSeries := by
  ext n
  have h2 := question_2_1_N1_eq_cycleIndex n
  rw [cycleIndexSum_eq_coeff_molienProductSeries _ b1RootList
    (fun k _ => intToQPoly_orthogonalFactor_one k)] at h2
  have hprod_b1 :
      molienProductSeries b1RootList =
        invSqSeries (fun _ : Fin 1 => (0 : ℤ)) *
          (invSqSeries (fun _ : Fin 1 => (-1 : ℤ)) *
            invSqSeries (fun _ : Fin 1 => (1 : ℤ))) := by
    simp [molienProductSeries, b1RootList]
    ring
  rw [hprod_b1, PowerSeries.coeff_mul] at h2
  rw [Finset.mul_sum, ctQ_sum] at h2
  have h0_scalar :
      ∀ b : ℕ,
        PowerSeries.coeff b (invSqSeries (fun _ : Fin 1 => (0 : ℤ))) =
          algebraMap ℚ (LPolyQ 1) ((b + 1 : ℕ) : ℚ) := by
    intro b
    simp only [invSqSeries, PowerSeries.coeff_mk]
    have hz : b • (fun _ : Fin 1 => (0 : ℤ)) = 0 := by ext i; simp
    rw [hz]
    unfold lmonomQ
    simp
  have hrhs_collapse :
      (∑ p ∈ Finset.antidiagonal n,
        ctQ (intToQPoly (orthogonalKernel 1) *
          (PowerSeries.coeff p.1 (invSqSeries (fun _ : Fin 1 => (0 : ℤ))) *
            PowerSeries.coeff p.2
              (invSqSeries (fun _ : Fin 1 => (-1 : ℤ)) *
                invSqSeries (fun _ : Fin 1 => (1 : ℤ)))))) =
      (2 : ℚ) * PowerSeries.coeff n
        ((PowerSeries.mk fun b => ((b + 1 : ℕ) : ℚ)) * altSqSeries) := by
    rw [PowerSeries.coeff_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    rw [h0_scalar p.1]
    have hpull :
        intToQPoly (orthogonalKernel 1) *
          (algebraMap ℚ (LPolyQ 1) ((p.1 + 1 : ℕ) : ℚ) *
            PowerSeries.coeff p.2
              (invSqSeries (fun _ : Fin 1 => (-1 : ℤ)) *
                invSqSeries (fun _ : Fin 1 => (1 : ℤ)))) =
        algebraMap ℚ (LPolyQ 1) ((p.1 + 1 : ℕ) : ℚ) *
          (intToQPoly (orthogonalKernel 1) *
            PowerSeries.coeff p.2
              (invSqSeries (fun _ : Fin 1 => (-1 : ℤ)) *
                invSqSeries (fun _ : Fin 1 => (1 : ℤ)))) := by
      ring
    rw [hpull, ctQ_algebraMap_mul, ctQ_orthogonalKernel_one_mul_invSqPair p.2,
      PowerSeries.coeff_mk]
    ring
  rw [hrhs_collapse] at h2
  linarith

private lemma coeff_shift_mul {R : Type*} [CommRing R] (k n : ℕ) (F : PowerSeries R) :
    PowerSeries.coeff n ((PowerSeries.X : PowerSeries R) ^ k * F) =
      if k ≤ n then PowerSeries.coeff (n - k) F else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hkn : k ≤ n
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hkn))]
    have hmem : (k, n - k) ∈ Finset.antidiagonal n := by
      rw [Finset.mem_antidiagonal]; omega
    rw [Finset.sum_eq_single (k, n - k)]
    · simp
    · intro p hp hpne
      rw [Finset.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ k := fun h => hpne (by ext <;> omega)
      simp [PowerSeries.coeff_X_pow, hp1]
    · intro hnot; exact False.elim (hnot hmem)
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hkn h))]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ k := by omega
    simp [PowerSeries.coeff_X_pow, hp1]

/-- **Theorem 5A (Rational Generating Series of Conjecture 6.1)**:
In `ℚ⟦t⟧`, `(1 - t^2)^3 · H_1(t) = 1`. -/
theorem conjecture_6_1_powerSeries :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 3 * H1Series = 1 := by
  let linSer : PowerSeries ℚ := PowerSeries.mk fun b => ((b + 1 : ℕ) : ℚ)
  let oneSubXSq : PowerSeries ℚ :=
    1 - 2 * (PowerSeries.X : PowerSeries ℚ) + (PowerSeries.X : PowerSeries ℚ) ^ 2
  have hcube_expand :
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 3 =
        1 - 3 * (PowerSeries.X : PowerSeries ℚ) ^ 2 +
          3 * (PowerSeries.X : PowerSeries ℚ) ^ 4 -
          (PowerSeries.X : PowerSeries ℚ) ^ 6 := by
    ring
  have hlin_inv : oneSubXSq * linSer = 1 := by
    ext n
    have hmul_expand :
        oneSubXSq * linSer =
          linSer - (2 : ℚ) • ((PowerSeries.X : PowerSeries ℚ) * linSer) +
            (PowerSeries.X : PowerSeries ℚ) ^ 2 * linSer := by
      dsimp [oneSubXSq]
      rw [Algebra.smul_def, map_ofNat]
      ring
    have hX1 : (PowerSeries.X : PowerSeries ℚ) * linSer =
        (PowerSeries.X : PowerSeries ℚ) ^ 1 * linSer := by rw [pow_one]
    rw [hmul_expand, map_add, map_sub, PowerSeries.coeff_smul, hX1,
      coeff_shift_mul 1 n linSer, coeff_shift_mul 2 n linSer, PowerSeries.coeff_one]
    simp only [linSer, PowerSeries.coeff_mk, smul_eq_mul]
    match n with
    | 0 => norm_num
    | 1 => norm_num
    | m + 2 =>
      have h1 : 1 ≤ m + 2 := by omega
      have h2 : 2 ≤ m + 2 := by omega
      have hne0 : m + 2 ≠ 0 := by omega
      have hs1 : m + 2 - 1 = m + 1 := by omega
      have hs2 : m + 2 - 2 = m := by omega
      simp only [h1, h2, hne0, ↓reduceIte, hs1, hs2]
      push_cast
      ring
  have hcube_alt :
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 3 * altSqSeries = oneSubXSq := by
    ext m
    have hexp :
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 3 * altSqSeries =
          altSqSeries -
            (3 : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ 2 * altSqSeries) +
            (3 : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ 4 * altSqSeries) -
            (PowerSeries.X : PowerSeries ℚ) ^ 6 * altSqSeries := by
      simp only [hcube_expand, Algebra.smul_def, map_ofNat]
      ring
    have hrhs_exp :
        PowerSeries.coeff m oneSubXSq =
          if m = 0 then 1 else if m = 1 then -2 else if m = 2 then 1 else 0 := by
      dsimp [oneSubXSq]
      have hX1 : (2 : PowerSeries ℚ) * PowerSeries.X =
          (2 : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ 1 * 1) := by
        rw [Algebra.smul_def, map_ofNat, pow_one, mul_one]
      rw [map_add, map_sub, hX1, PowerSeries.coeff_smul,
        coeff_shift_mul 1 m 1, PowerSeries.coeff_X_pow, PowerSeries.coeff_one]
      simp only [PowerSeries.coeff_one, smul_eq_mul]
      match m with
      | 0 => norm_num
      | 1 => norm_num
      | 2 => norm_num
      | r + 3 =>
        have h1 : 1 ≤ r + 3 := by omega
        have hn2 : r + 3 ≠ 2 := by omega
        have hn1' : r + 3 ≠ 1 := by omega
        simp [h1, hn2, hn1']
    rw [hexp, hrhs_exp, map_sub, map_add, map_sub,
      PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      coeff_shift_mul 2 m altSqSeries,
      coeff_shift_mul 4 m altSqSeries,
      coeff_shift_mul 6 m altSqSeries]
    simp only [smul_eq_mul]
    match m with
    | 0 => norm_num [altSqSeries]
    | 1 => norm_num [altSqSeries]
    | 2 => norm_num [altSqSeries]
    | 3 => norm_num [altSqSeries]
    | 4 => norm_num [altSqSeries]
    | 5 => norm_num [altSqSeries]
    | k + 6 =>
      have h2 : 2 ≤ k + 6 := by omega
      have h4 : 4 ≤ k + 6 := by omega
      have h6 : 6 ≤ k + 6 := by omega
      have hn0 : k + 6 ≠ 0 := by omega
      have hn1 : k + 6 ≠ 1 := by omega
      have hn2 : k + 6 ≠ 2 := by omega
      simp only [h2, h4, h6, hn0, hn1, hn2, ↓reduceIte,
        show k + 6 - 2 = k + 4 by omega,
        show k + 6 - 4 = k + 2 by omega,
        show k + 6 - 6 = k by omega]
      simp only [altSqSeries, PowerSeries.coeff_mk]
      by_cases hmod : k % 2 = 0
      · have hm2 : (k + 2) % 2 = 0 := by omega
        have hm4 : (k + 4) % 2 = 0 := by omega
        have hm6 : (k + 6) % 2 = 0 := by omega
        let a := k / 2
        have hd2 : (k + 2) / 2 = a + 1 := by dsimp [a]; omega
        have hd4 : (k + 4) / 2 = a + 2 := by dsimp [a]; omega
        have hd6 : (k + 6) / 2 = a + 3 := by dsimp [a]; omega
        simp only [hmod, hm2, hm4, hm6, ↓reduceIte, hd2, hd4, hd6]
        change ((((a + 3 + 1) ^ 2 : ℕ) : ℚ) - 3 * (((a + 2 + 1) ^ 2 : ℕ) : ℚ) +
            3 * (((a + 1 + 1) ^ 2 : ℕ) : ℚ) - (((a + 1) ^ 2 : ℕ) : ℚ)) = 0
        push_cast; ring
      · have hm2 : (k + 2) % 2 ≠ 0 := by omega
        have hm4 : (k + 4) % 2 ≠ 0 := by omega
        have hm6 : (k + 6) % 2 ≠ 0 := by omega
        let a := k / 2
        have hd2 : (k + 2) / 2 = a + 1 := by dsimp [a]; omega
        have hd4 : (k + 4) / 2 = a + 2 := by dsimp [a]; omega
        have hd6 : (k + 6) / 2 = a + 3 := by dsimp [a]; omega
        simp only [hmod, hm2, hm4, hm6, ↓reduceIte, hd2, hd4, hd6]
        change (- ((((a + 3 + 1) * (a + 3 + 2) : ℕ) : ℚ)) -
            3 * (- ((((a + 2 + 1) * (a + 2 + 2) : ℕ) : ℚ))) +
            3 * (- ((((a + 1 + 1) * (a + 1 + 2) : ℕ) : ℚ))) -
            (- ((((a + 1) * (a + 2) : ℕ) : ℚ)))) = 0
        push_cast; ring
  rw [H1Series_eq_linear_mul_altSqSeries]
  calc
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 3 * (linSer * altSqSeries)
      = ((1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 3 * altSqSeries) * linSer := by ring
    _ = oneSubXSq * linSer := by rw [hcube_alt]
    _ = 1 := hlin_inv

/-- **Theorem 5B (Complete Proof of Hemmer–Straub–Westrem Conjecture 6.1)**:
For every integer `n ≥ 0`,
`∑_{λ ⊢ n} z_λ⁻¹ · amdeberhanLHS 1 λ = C(n/2 + 2, 2)` if `n` is even, and `0` if `n` is odd. -/
theorem conjecture_6_1_closed_form (n : ℕ) :
    (∑ lam : Partition n, (amdeberhanLHS 1 lam : ℚ) / (zLambda lam : ℚ)) =
      if Even n then (Nat.choose (n / 2 + 2) 2 : ℚ) else 0 := by
  let U : PowerSeries ℚ := (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 3
  let targetSer : PowerSeries ℚ :=
    PowerSeries.mk fun m => if Even m then (Nat.choose (m / 2 + 2) 2 : ℚ) else 0
  have hU0 : PowerSeries.coeff 0 U = 1 := by
    have hexp :
        U = 1 - (3 : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ 2 * 1) +
              (3 : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ 4 * 1) -
              (PowerSeries.X : PowerSeries ℚ) ^ 6 * 1 := by
      dsimp [U]
      simp only [Algebra.smul_def, map_ofNat]
      ring
    rw [hexp, map_sub, map_add, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      coeff_shift_mul 2 0 1, coeff_shift_mul 4 0 1, coeff_shift_mul 6 0 1]
    simp
  have hchoose_two : ∀ a : ℕ, (2 : ℚ) * (Nat.choose (a + 2) 2 : ℚ) =
      (((a + 1) * (a + 2) : ℕ) : ℚ) := by
    intro a
    have hnat : ∀ b : ℕ, 2 * Nat.choose (b + 2) 2 = (b + 1) * (b + 2) := by
      intro b
      induction b with
      | zero => decide
      | succ b ih =>
        rw [show b + 1 + 2 = (b + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
        linarith
    exact_mod_cast hnat a
  have htarget : U * targetSer = 1 := by
    ext m
    have hexp :
        U * targetSer =
          targetSer -
            (3 : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ 2 * targetSer) +
            (3 : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ 4 * targetSer) -
            (PowerSeries.X : PowerSeries ℚ) ^ 6 * targetSer := by
      dsimp [U]
      simp only [Algebra.smul_def, map_ofNat]
      ring
    rw [hexp, map_sub, map_add, map_sub,
      PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      coeff_shift_mul 2 m targetSer,
      coeff_shift_mul 4 m targetSer,
      coeff_shift_mul 6 m targetSer,
      PowerSeries.coeff_one]
    simp only [smul_eq_mul, targetSer, PowerSeries.coeff_mk]
    have hev_iff : ∀ r : ℕ, Even r ↔ r % 2 = 0 := by
      intro r
      constructor
      · rintro ⟨s, hs⟩; omega
      · intro hr; exact ⟨r / 2, by omega⟩
    match m with
    | 0 =>
      have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
      simp [h0]
    | 1 =>
      have h1 : ¬ Even (1 : ℕ) := by rw [hev_iff]; omega
      simp [h1]
    | 2 =>
      have h2 : Even (2 : ℕ) := ⟨1, rfl⟩
      have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
      simp [h2, h0]
    | 3 =>
      have h3 : ¬ Even (3 : ℕ) := by rw [hev_iff]; omega
      have h1 : ¬ Even (1 : ℕ) := by rw [hev_iff]; omega
      simp [h3, h1]
    | 4 =>
      have h4 : Even (4 : ℕ) := ⟨2, rfl⟩
      have h2 : Even (2 : ℕ) := ⟨1, rfl⟩
      have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
      have hc42 : Nat.choose 4 2 = 6 := by decide
      simp [h4, h2, h0, hc42]; norm_num
    | 5 =>
      have h5 : ¬ Even (5 : ℕ) := by rw [hev_iff]; omega
      have h3 : ¬ Even (3 : ℕ) := by rw [hev_iff]; omega
      have h1 : ¬ Even (1 : ℕ) := by rw [hev_iff]; omega
      simp [h5, h3, h1]
    | k + 6 =>
      have h2 : 2 ≤ k + 6 := by omega
      have h4 : 4 ≤ k + 6 := by omega
      have h6 : 6 ≤ k + 6 := by omega
      have hn0 : k + 6 ≠ 0 := by omega
      simp only [h2, h4, h6, hn0, ↓reduceIte,
        show k + 6 - 2 = k + 4 by omega,
        show k + 6 - 4 = k + 2 by omega,
        show k + 6 - 6 = k by omega]
      by_cases hev : Even k
      · have hk0 : k % 2 = 0 := (hev_iff k).mp hev
        have hev2 : Even (k + 2) := (hev_iff _).mpr (by omega)
        have hev4 : Even (k + 4) := (hev_iff _).mpr (by omega)
        have hev6 : Even (k + 6) := (hev_iff _).mpr (by omega)
        let a := k / 2
        have hd2 : (k + 2) / 2 = a + 1 := by dsimp [a]; omega
        have hd4 : (k + 4) / 2 = a + 2 := by dsimp [a]; omega
        have hd6 : (k + 6) / 2 = a + 3 := by dsimp [a]; omega
        simp only [hev, hev2, hev4, hev6, ↓reduceIte, hd2, hd4, hd6]
        suffices hmul2 :
            (2 : ℚ) *
              ((Nat.choose (a + 3 + 2) 2 : ℚ) -
                3 * (Nat.choose (a + 2 + 2) 2 : ℚ) +
                3 * (Nat.choose (a + 1 + 2) 2 : ℚ) -
                (Nat.choose (a + 2) 2 : ℚ)) = 0 by
          linarith
        have h_a3 := hchoose_two (a + 3)
        have h_a2 := hchoose_two (a + 2)
        have h_a1 := hchoose_two (a + 1)
        have h_a0 := hchoose_two a
        calc
          (2 : ℚ) *
              ((Nat.choose (a + 3 + 2) 2 : ℚ) -
                3 * (Nat.choose (a + 2 + 2) 2 : ℚ) +
                3 * (Nat.choose (a + 1 + 2) 2 : ℚ) -
                (Nat.choose (a + 2) 2 : ℚ))
            = (2 : ℚ) * (Nat.choose (a + 3 + 2) 2 : ℚ) -
                3 * ((2 : ℚ) * (Nat.choose (a + 2 + 2) 2 : ℚ)) +
                3 * ((2 : ℚ) * (Nat.choose (a + 1 + 2) 2 : ℚ)) -
                (2 : ℚ) * (Nat.choose (a + 2) 2 : ℚ) := by ring
          _ = (((a + 3 + 1) * (a + 3 + 2) : ℕ) : ℚ) -
                3 * (((a + 2 + 1) * (a + 2 + 2) : ℕ) : ℚ) +
                3 * (((a + 1 + 1) * (a + 1 + 2) : ℕ) : ℚ) -
                (((a + 1) * (a + 2) : ℕ) : ℚ) := by
                rw [h_a3, h_a2, h_a1, h_a0]
          _ = 0 := by push_cast; ring
      · have hk1 : k % 2 ≠ 0 := fun h => hev ((hev_iff k).mpr h)
        have hnev2 : ¬ Even (k + 2) := fun h => by have := (hev_iff _).mp h; omega
        have hnev4 : ¬ Even (k + 4) := fun h => by have := (hev_iff _).mp h; omega
        have hnev6 : ¬ Even (k + 6) := fun h => by have := (hev_iff _).mp h; omega
        simp [hev, hnev2, hnev4, hnev6]
  have hser_eq : H1Series = targetSer :=
    powerSeries_cancel_left_of_coeff_zero_one hU0
      (conjecture_6_1_powerSeries.trans htarget.symm)
  have hcoeff := congrArg (PowerSeries.coeff n) hser_eq
  simpa [H1Series, targetSer] using hcoeff

/-- Right-hand side form of Conjecture 6.1 (`amdeberhanRHS 1`). -/
theorem conjecture_6_1_rhs_closed_form (n : ℕ) :
    (∑ lam : Partition n, (amdeberhanRHS 1 lam : ℚ) / (zLambda lam : ℚ)) =
      if Even n then (Nat.choose (n / 2 + 2) 2 : ℚ) else 0 := by
  have heq :
      (∑ lam : Partition n, (amdeberhanRHS 1 lam : ℚ) / (zLambda lam : ℚ)) =
        ∑ lam : Partition n, (amdeberhanLHS 1 lam : ℚ) / (zLambda lam : ℚ) := by
    apply Finset.sum_congr rfl
    intro lam _
    rw [conjecture_2_3_all_partitions lam]
  rw [heq, conjecture_6_1_closed_form]

/-! ## 4. Theorem 6 (`N = 2` `Sp(4)` Molien–Weyl Series) & Theorem 7 (Conjecture 6.2) -/

/-- Explicit 10-element `Sp(4)` root/zero weight list for `symplecticFactor 2 k`:
`(±2, 0), (0, ±2), (0, 0), (0, 0), (±1, ±1)`. -/
def sp4RootList : List (Fin 2 → ℤ) :=
  [ fun i => if i = 0 then 2 else 0,
    fun i => if i = 0 then -2 else 0,
    fun i => if i = 0 then 0 else 2,
    fun i => if i = 0 then 0 else -2,
    fun _ => 0,
    fun _ => 0,
    fun _ => 1,
    fun i => if i = 0 then 1 else -1,
    fun i => if i = 0 then -1 else 1,
    fun _ => -1 ]

lemma intToQPoly_symplecticFactor_two (k : ℕ) :
    intToQPoly (symplecticFactor 2 k) =
      (sp4RootList.map (fun e => lmonomQ (k • e) 2)).sum := by
  unfold symplecticFactor tauPower
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  unfold torusCos
  simp only [map_add, map_pow, intToQPoly_lvar]
  set w0 : LPolyQ 2 := lmonomQ (Pi.single 0 (k : ℤ)) 1
  set w0i : LPolyQ 2 := lmonomQ (Pi.single 0 (-(k : ℤ))) 1
  set w1 : LPolyQ 2 := lmonomQ (Pi.single 1 (k : ℤ)) 1
  set w1i : LPolyQ 2 := lmonomQ (Pi.single 1 (-(k : ℤ))) 1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hlmon_mul : ∀ (e1 e2 : Fin 2 → ℤ),
      lmonomQ e1 1 * lmonomQ e2 1 = lmonomQ (e1 + e2) 1 := by
    intro e1 e2; unfold lmonomQ; rw [AddMonoidAlgebra.single_mul_single, one_mul]
  have hlmon_two : ∀ (e : Fin 2 → ℤ),
      (2 : LPolyQ 2) * lmonomQ e 1 = lmonomQ e 2 := by
    intro e
    rw [ofNat_two_lpolyQ]
    unfold lmonomQ
    rw [AddMonoidAlgebra.single_mul_single, zero_add]
    norm_num
  have hlmon_add11 : ∀ (e : Fin 2 → ℤ),
      lmonomQ e 1 + lmonomQ e 1 = lmonomQ e 2 := by
    intro e; unfold lmonomQ; rw [← AddMonoidAlgebra.single_add]; norm_num
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  have hexp_sq :
      ((w0 + w0i) + (w1 + w1i)) ^ 2 +
        ((lmonomQ (Pi.single 0 (2 * (k : ℤ))) 1 +
          lmonomQ (Pi.single 0 (-(2 * (k : ℤ)))) 1) +
         (lmonomQ (Pi.single 1 (2 * (k : ℤ))) 1 +
          lmonomQ (Pi.single 1 (-(2 * (k : ℤ)))) 1)) =
      (w0 * w0 + lmonomQ (Pi.single 0 (2 * (k : ℤ))) 1) +
      (w0i * w0i + lmonomQ (Pi.single 0 (-(2 * (k : ℤ)))) 1) +
      (w1 * w1 + lmonomQ (Pi.single 1 (2 * (k : ℤ))) 1) +
      (w1i * w1i + lmonomQ (Pi.single 1 (-(2 * (k : ℤ)))) 1) +
      2 * (w0 * w0i) + 2 * (w1 * w1i) +
      2 * (w0 * w1) + 2 * (w0 * w1i) + 2 * (w0i * w1) + 2 * (w0i * w1i) := by
    ring
  rw [hexp_sq]
  dsimp [w0, w0i, w1, w1i]
  repeat rw [hlmon_mul]
  have he_20 : (Pi.single (0 : Fin 2) (k : ℤ) + Pi.single 0 (k : ℤ)) =
      k • (fun i : Fin 2 => if i = 0 then (2 : ℤ) else 0) := by
    ext ⟨i, hi⟩; match i with | 0 => simp; omega | 1 => simp [h10]
  have he_20' : (Pi.single (0 : Fin 2) (2 * (k : ℤ))) =
      k • (fun i : Fin 2 => if i = 0 then (2 : ℤ) else 0) := by
    ext ⟨i, hi⟩; match i with | 0 => simp; omega | 1 => simp [h10]
  have he_m20 : (Pi.single (0 : Fin 2) (-(k : ℤ)) + Pi.single 0 (-(k : ℤ))) =
      k • (fun i : Fin 2 => if i = 0 then (-2 : ℤ) else 0) := by
    ext ⟨i, hi⟩; match i with | 0 => simp; omega | 1 => simp [h10]
  have he_m20' : (Pi.single (0 : Fin 2) (-(2 * (k : ℤ)))) =
      k • (fun i : Fin 2 => if i = 0 then (-2 : ℤ) else 0) := by
    ext ⟨i, hi⟩; match i with | 0 => simp; omega | 1 => simp [h10]
  have he_02 : (Pi.single (1 : Fin 2) (k : ℤ) + Pi.single 1 (k : ℤ)) =
      k • (fun i : Fin 2 => if i = 0 then (0 : ℤ) else 2) := by
    ext ⟨i, hi⟩; match i with | 0 => simp [h01] | 1 => simp [h10]; omega
  have he_02' : (Pi.single (1 : Fin 2) (2 * (k : ℤ))) =
      k • (fun i : Fin 2 => if i = 0 then (0 : ℤ) else 2) := by
    ext ⟨i, hi⟩; match i with | 0 => simp [h01] | 1 => simp [h10]; omega
  have he_0m2 : (Pi.single (1 : Fin 2) (-(k : ℤ)) + Pi.single 1 (-(k : ℤ))) =
      k • (fun i : Fin 2 => if i = 0 then (0 : ℤ) else -2) := by
    ext ⟨i, hi⟩; match i with | 0 => simp [h01] | 1 => simp [h10]; omega
  have he_0m2' : (Pi.single (1 : Fin 2) (-(2 * (k : ℤ)))) =
      k • (fun i : Fin 2 => if i = 0 then (0 : ℤ) else -2) := by
    ext ⟨i, hi⟩; match i with | 0 => simp [h01] | 1 => simp [h10]; omega
  have he_z0 : (Pi.single (0 : Fin 2) (k : ℤ) + Pi.single 0 (-(k : ℤ))) =
      k • (fun _ : Fin 2 => (0 : ℤ)) := by
    ext ⟨i, hi⟩; match i with | 0 => simp | 1 => simp [h10]
  have he_z1 : (Pi.single (1 : Fin 2) (k : ℤ) + Pi.single 1 (-(k : ℤ))) =
      k • (fun _ : Fin 2 => (0 : ℤ)) := by
    ext ⟨i, hi⟩; match i with | 0 => simp [h01] | 1 => simp
  have he_pp : (Pi.single (0 : Fin 2) (k : ℤ) + Pi.single 1 (k : ℤ)) =
      k • (fun _ : Fin 2 => (1 : ℤ)) := by
    ext ⟨i, hi⟩; match i with | 0 => simp [h01] | 1 => simp [h10]
  have he_pm : (Pi.single (0 : Fin 2) (k : ℤ) + Pi.single 1 (-(k : ℤ))) =
      k • (fun i : Fin 2 => if i = 0 then (1 : ℤ) else -1) := by
    ext ⟨i, hi⟩; match i with | 0 => simp [h01] | 1 => simp [h10]
  have he_mp : (Pi.single (0 : Fin 2) (-(k : ℤ)) + Pi.single 1 (k : ℤ)) =
      k • (fun i : Fin 2 => if i = 0 then (-1 : ℤ) else 1) := by
    ext ⟨i, hi⟩; match i with | 0 => simp [h01] | 1 => simp [h10]
  have he_mm : (Pi.single (0 : Fin 2) (-(k : ℤ)) + Pi.single 1 (-(k : ℤ))) =
      k • (fun _ : Fin 2 => (-1 : ℤ)) := by
    ext ⟨i, hi⟩; match i with | 0 => simp [h01] | 1 => simp [h10]
  rw [he_20, he_20', he_m20, he_m20', he_02, he_02', he_0m2, he_0m2',
    he_z0, he_z1, he_pp, he_pm, he_mp, he_mm]
  repeat rw [hlmon_add11]
  repeat rw [hlmon_two]
  simp only [sp4RootList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  abel

/-- **Theorem 6 (`N = 2` Exact 10-Root `Sp(4)` Molien–Weyl Constant-Term Series)**:
For every integer `n ≥ 0`,
`8 · ∑_{λ ⊢ n} z_λ⁻¹ · amdeberhanLHS 2 λ = ct_{v₀, v₁} [ Δ_{C₂}(v) · [t^n] ∏_{α ∈ Φ(sp₄)} (1 - t v^α)⁻² ]`. -/
theorem question_2_1_N2_molien_weyl (n : ℕ) :
    (8 : ℚ) * (∑ lam : Partition n, (amdeberhanLHS 2 lam : ℚ) / (zLambda lam : ℚ)) =
      ctQ (intToQPoly (symplecticKernel 2) *
        PowerSeries.coeff n (molienProductSeries sp4RootList)) := by
  rw [question_2_1_N2_all_n, Finset.mul_sum,
    ← cycleIndexSum_eq_coeff_molienProductSeries
      (fun k => intToQPoly (symplecticFactor 2 k)) sp4RootList
      (fun k _ => intToQPoly_symplecticFactor_two k) n]
  unfold cycleIndexSum
  rw [Finset.mul_sum, ctQ_sum]
  apply Finset.sum_congr rfl
  intro lam _
  have hrhs := amdeberhanRHS_eq_symplectic_ct 2 lam
  have hfac : ((2 ^ 2 * (2 : ℕ).factorial : ℕ) : ℤ) = 8 := by norm_num
  rw [hfac] at hrhs
  have hrhs_q :
      (8 : ℚ) * (amdeberhanRHS 2 lam : ℚ) =
        ctQ (intToQPoly (symplecticKernel 2 * (lam.parts.map (symplecticFactor 2)).prod)) := by
    rw [ctQ_intToQPoly]
    exact_mod_cast hrhs
  have hdiv :
      (8 : ℚ) * ((amdeberhanRHS 2 lam : ℚ) / (zLambda lam : ℚ)) =
        (zLambda lam : ℚ)⁻¹ * ((8 : ℚ) * (amdeberhanRHS 2 lam : ℚ)) := by
    ring
  rw [hdiv, hrhs_q, map_mul, map_listProd, List.map_map, Function.comp_def]
  have hmul_comm :
      intToQPoly (symplecticKernel 2) *
        (algebraMap ℚ (LPolyQ 2) ((zLambda lam : ℚ)⁻¹) *
          (List.map (fun k => intToQPoly (symplecticFactor 2 k)) lam.parts).prod) =
      algebraMap ℚ (LPolyQ 2) ((zLambda lam : ℚ)⁻¹) *
        (intToQPoly (symplecticKernel 2) *
          (List.map (fun k => intToQPoly (symplecticFactor 2 k)) lam.parts).prod) := by
    ring
  rw [hmul_comm, ctQ_algebraMap_mul]

/-! ### Theorem 6B & 6C: Gorenstein Rational Generating Function `H_2(t)` and Odd-Parity Phase Transition -/

/-- Generating series `H_2(t) = ∑_{n ≥ 0} (∑_{λ ⊢ n} z_λ⁻¹ · amdeberhanLHS 2 λ) t^n` for Question 2.1
at rank `N = 2`. -/
def H2Series : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ lam : Partition n, (amdeberhanLHS 2 lam : ℚ) / (zLambda lam : ℚ)

/-- Two-component integer lattice vector `(r, s) : Fin 2 → ℤ`. -/
private def mkVec2 (r s : ℤ) : Fin 2 → ℤ :=
  fun i => if i = 0 then r else s

private lemma mkVec2_zero : mkVec2 0 0 = 0 := by
  ext i; dsimp [mkVec2]; split_ifs <;> rfl

private lemma mkVec2_neg (r s : ℤ) : -mkVec2 r s = mkVec2 (-r) (-s) := by
  ext i; dsimp [mkVec2]; split_ifs <;> rfl

private lemma mkVec2_add (r1 s1 r2 s2 : ℤ) :
    mkVec2 r1 s1 + mkVec2 r2 s2 = mkVec2 (r1 + r2) (s1 + s2) := by
  ext i; dsimp [mkVec2]; split_ifs <;> rfl

private lemma zsmul_mkVec2 (d r s : ℤ) :
    d • mkVec2 r s = mkVec2 (d * r) (d * s) := by
  ext i; dsimp [mkVec2]; split_ifs <;> simp

private lemma mkVec2_inj {r1 s1 r2 s2 : ℤ} (h : mkVec2 r1 s1 = mkVec2 r2 s2) :
    r1 = r2 ∧ s1 = s2 := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp [mkVec2, h10] at h0 h1
  exact ⟨h0, h1⟩

/-- Product of `(1 - X v^α)⁻²` over the 8 nonzero roots `α ∈ Φ(C₂)` of `Sp(4)`. -/
private def sp4EightRootSeries : PowerSeries (LPolyQ 2) :=
  ((invSqSeries (mkVec2 2 0) * invSqSeries (mkVec2 (-2) 0)) *
   (invSqSeries (mkVec2 0 2) * invSqSeries (mkVec2 0 (-2)))) *
  ((invSqSeries (mkVec2 1 1) * invSqSeries (mkVec2 (-1) (-1))) *
   (invSqSeries (mkVec2 1 (-1)) * invSqSeries (mkVec2 (-1) 1)))

/-- Constant-term series `J_2(t) = ct_{v₀,v₁}[Δ_{C₂}(v) · sp4EightRootSeries]`, satisfying
`8 (1 - t)^4 H_2(t) = J_2(t)`. -/
private def J2Series : PowerSeries ℚ :=
  PowerSeries.mk fun m =>
    ctQ (intToQPoly (symplecticKernel 2) * PowerSeries.coeff m sp4EightRootSeries)

private lemma molienProductSeries_sp4_split :
    molienProductSeries sp4RootList =
      (invSqSeries (0 : Fin 2 → ℤ) * invSqSeries (0 : Fin 2 → ℤ)) * sp4EightRootSeries := by
  have h00 : (fun _ : Fin 2 => (0 : ℤ)) = (0 : Fin 2 → ℤ) := rfl
  have h11 : (fun _ : Fin 2 => (1 : ℤ)) = (fun i : Fin 2 => if i = 0 then 1 else 1) := by
    ext i; split_ifs <;> rfl
  have hm11 : (fun _ : Fin 2 => (-1 : ℤ)) = (fun i : Fin 2 => if i = 0 then -1 else -1) := by
    ext i; split_ifs <;> rfl
  unfold molienProductSeries sp4RootList sp4EightRootSeries mkVec2
  simp only [List.map, List.prod_cons, List.prod_nil]
  rw [h00, h11, hm11]
  ring

private lemma eight_mul_one_sub_X_pow_four_mul_H2Series :
    (8 : PowerSeries ℚ) * (1 - (PowerSeries.X : PowerSeries ℚ)) ^ 4 * H2Series = J2Series := by
  let linSer : PowerSeries ℚ := PowerSeries.mk fun b => ((b + 1 : ℕ) : ℚ)
  let zeroSq : PowerSeries ℚ := linSer * linSer
  have hlin_inv : (1 - (PowerSeries.X : PowerSeries ℚ)) ^ 2 * linSer = 1 := by
    ext n
    have hexp :
        (1 - (PowerSeries.X : PowerSeries ℚ)) ^ 2 * linSer =
          linSer - (2 : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ 1 * linSer) +
            (PowerSeries.X : PowerSeries ℚ) ^ 2 * linSer := by
      rw [Algebra.smul_def, map_ofNat]
      ring
    rw [hexp, map_add, map_sub, PowerSeries.coeff_smul,
      coeff_shift_mul 1 n linSer, coeff_shift_mul 2 n linSer, PowerSeries.coeff_one]
    simp only [linSer, PowerSeries.coeff_mk, smul_eq_mul]
    match n with
    | 0 => norm_num
    | 1 => norm_num
    | m + 2 =>
      have h1 : 1 ≤ m + 2 := by omega
      have h2 : 2 ≤ m + 2 := by omega
      have hne0 : m + 2 ≠ 0 := by omega
      simp only [h1, h2, hne0, ↓reduceIte,
        show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]
      push_cast; ring
  have hzeroSq_inv : (1 - (PowerSeries.X : PowerSeries ℚ)) ^ 4 * zeroSq = 1 := by
    dsimp [zeroSq]
    calc
      (1 - (PowerSeries.X : PowerSeries ℚ)) ^ 4 * (linSer * linSer)
        = ((1 - (PowerSeries.X : PowerSeries ℚ)) ^ 2 * linSer) *
            ((1 - (PowerSeries.X : PowerSeries ℚ)) ^ 2 * linSer) := by ring
      _ = 1 * 1 := by rw [hlin_inv]
      _ = 1 := mul_one 1
  have h8 : (8 : PowerSeries ℚ) * H2Series = zeroSq * J2Series := by
    ext n
    have h8c : PowerSeries.coeff n ((8 : PowerSeries ℚ) * H2Series) =
        (8 : ℚ) * PowerSeries.coeff n H2Series := by
      have h8s : (8 : PowerSeries ℚ) * H2Series = (8 : ℚ) • H2Series := by
        rw [Algebra.smul_def, map_ofNat]
      rw [h8s, PowerSeries.coeff_smul, smul_eq_mul]
    rw [h8c]
    have hmw : (8 : ℚ) * PowerSeries.coeff n H2Series =
        ctQ (intToQPoly (symplecticKernel 2) *
          PowerSeries.coeff n (molienProductSeries sp4RootList)) := by
      simpa [H2Series] using question_2_1_N2_molien_weyl n
    rw [hmw, molienProductSeries_sp4_split, PowerSeries.coeff_mul, Finset.mul_sum, ctQ_sum,
      PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p _
    have h0_scalar :
        ∀ b : ℕ,
          PowerSeries.coeff b (invSqSeries (0 : Fin 2 → ℤ)) =
            algebraMap ℚ (LPolyQ 2) (PowerSeries.coeff b linSer) := by
      intro b
      simp only [invSqSeries, linSer, PowerSeries.coeff_mk, smul_zero]
      rfl
    have h00_scalar :
        PowerSeries.coeff p.1 (invSqSeries (0 : Fin 2 → ℤ) * invSqSeries (0 : Fin 2 → ℤ)) =
          algebraMap ℚ (LPolyQ 2) (PowerSeries.coeff p.1 zeroSq) := by
      change PowerSeries.coeff p.1 (invSqSeries (0 : Fin 2 → ℤ) * invSqSeries (0 : Fin 2 → ℤ)) =
        (algebraMap ℚ (LPolyQ 2)) (PowerSeries.coeff p.1 (linSer * linSer))
      rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
      apply Finset.sum_congr rfl
      intro q _
      rw [h0_scalar q.1, h0_scalar q.2, map_mul]
    rw [h00_scalar]
    have hpull :
        intToQPoly (symplecticKernel 2) *
          (algebraMap ℚ (LPolyQ 2) (PowerSeries.coeff p.1 zeroSq) *
            PowerSeries.coeff p.2 sp4EightRootSeries) =
        algebraMap ℚ (LPolyQ 2) (PowerSeries.coeff p.1 zeroSq) *
          (intToQPoly (symplecticKernel 2) * PowerSeries.coeff p.2 sp4EightRootSeries) := by
      ring
    rw [hpull, ctQ_algebraMap_mul]
    simp only [J2Series, PowerSeries.coeff_mk]
  calc
    (8 : PowerSeries ℚ) * (1 - (PowerSeries.X : PowerSeries ℚ)) ^ 4 * H2Series
      = (1 - (PowerSeries.X : PowerSeries ℚ)) ^ 4 * ((8 : PowerSeries ℚ) * H2Series) := by ring
    _ = (1 - (PowerSeries.X : PowerSeries ℚ)) ^ 4 * (zeroSq * J2Series) := by rw [h8]
    _ = ((1 - (PowerSeries.X : PowerSeries ℚ)) ^ 4 * zeroSq) * J2Series := by ring
    _ = 1 * J2Series := by rw [hzeroSq_inv]
    _ = J2Series := one_mul _

/-- `D₄`-symmetrized orbit sum in `LPolyQ 2` for `(r, s) ∈ ℤ²`. -/
private def d4OrbitQ (r s : ℤ) : LPolyQ 2 :=
  lmonomQ (mkVec2 r s) 1 + lmonomQ (mkVec2 r (-s)) 1 +
  lmonomQ (mkVec2 (-r) s) 1 + lmonomQ (mkVec2 (-r) (-s)) 1 +
  lmonomQ (mkVec2 s r) 1 + lmonomQ (mkVec2 s (-r)) 1 +
  lmonomQ (mkVec2 (-s) r) 1 + lmonomQ (mkVec2 (-s) (-r)) 1

private lemma intToQPoly_symplecticKernel_two_eq_d4Orbits :
    intToQPoly (symplecticKernel 2) =
      d4OrbitQ 0 0 - d4OrbitQ 2 0 - d4OrbitQ 4 0 + d4OrbitQ 4 2 -
        d4OrbitQ 1 1 + 2 * d4OrbitQ 3 1 - d4OrbitQ 3 3 := by
  have hcross_set :
      ((Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2)) = {(0, 1)} := by
    decide
  unfold symplecticKernel weylCrossKernel
  rw [Fin.prod_univ_two, hcross_set, Finset.prod_singleton]
  set c0 : ℤ → LPolyQ 2 := fun k => lmonomQ (mkVec2 k 0) 1 + lmonomQ (mkVec2 (-k) 0) 1
  set c1 : ℤ → LPolyQ 2 := fun k => lmonomQ (mkVec2 0 k) 1 + lmonomQ (mkVec2 0 (-k)) 1
  have hlvar0 : ∀ k : ℤ, intToQPoly (lvar (0 : Fin 2) k) = lmonomQ (mkVec2 k 0) 1 := by
    intro k
    rw [intToQPoly_lvar]
    congr 1
    ext ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  have hlvar1 : ∀ k : ℤ, intToQPoly (lvar (1 : Fin 2) k) = lmonomQ (mkVec2 0 k) 1 := by
    intro k
    rw [intToQPoly_lvar]
    congr 1
    ext ⟨i, hi⟩
    match i with
    | 0 => rfl
    | 1 => rfl
  have htc0 : ∀ k : ℤ, intToQPoly (torusCos (0 : Fin 2) k) = c0 k := by
    intro k; unfold torusCos; simp [hlvar0, c0]
  have htc1 : ∀ k : ℤ, intToQPoly (torusCos (1 : Fin 2) k) = c1 k := by
    intro k; unfold torusCos; simp [hlvar1, c1]
  simp only [map_mul, map_sub, map_pow, map_ofNat, htc0, htc1]
  have hmon_mul : ∀ r1 s1 r2 s2 : ℤ,
      lmonomQ (mkVec2 r1 s1) 1 * lmonomQ (mkVec2 r2 s2) 1 =
        lmonomQ (mkVec2 (r1 + r2) (s1 + s2)) 1 := by
    intro r1 s1 r2 s2
    unfold lmonomQ
    rw [AddMonoidAlgebra.single_mul_single, mkVec2_add, one_mul]
  have h1_eq : (1 : LPolyQ 2) = lmonomQ (mkVec2 0 0) 1 := by
    rw [mkVec2_zero]; rfl
  have hc0_sq1 : c0 1 ^ 2 = c0 2 + 2 := by
    dsimp [c0]
    calc
      (lmonomQ (mkVec2 1 0) 1 + lmonomQ (mkVec2 (-1) 0) 1) ^ 2
        = lmonomQ (mkVec2 1 0) 1 * lmonomQ (mkVec2 1 0) 1 +
          lmonomQ (mkVec2 (-1) 0) 1 * lmonomQ (mkVec2 (-1) 0) 1 +
          2 * (lmonomQ (mkVec2 1 0) 1 * lmonomQ (mkVec2 (-1) 0) 1) := by ring
      _ = lmonomQ (mkVec2 2 0) 1 + lmonomQ (mkVec2 (-2) 0) 1 + 2 * (1 : LPolyQ 2) := by
          rw [hmon_mul, hmon_mul, hmon_mul]; norm_num; rw [← h1_eq]; ring
      _ = (lmonomQ (mkVec2 2 0) 1 + lmonomQ (mkVec2 (-2) 0) 1) + 2 := by ring
  have hc1_sq1 : c1 1 ^ 2 = c1 2 + 2 := by
    dsimp [c1]
    calc
      (lmonomQ (mkVec2 0 1) 1 + lmonomQ (mkVec2 0 (-1)) 1) ^ 2
        = lmonomQ (mkVec2 0 1) 1 * lmonomQ (mkVec2 0 1) 1 +
          lmonomQ (mkVec2 0 (-1)) 1 * lmonomQ (mkVec2 0 (-1)) 1 +
          2 * (lmonomQ (mkVec2 0 1) 1 * lmonomQ (mkVec2 0 (-1)) 1) := by ring
      _ = lmonomQ (mkVec2 0 2) 1 + lmonomQ (mkVec2 0 (-2)) 1 + 2 * (1 : LPolyQ 2) := by
          rw [hmon_mul, hmon_mul, hmon_mul]; norm_num; rw [← h1_eq]; ring
      _ = (lmonomQ (mkVec2 0 2) 1 + lmonomQ (mkVec2 0 (-2)) 1) + 2 := by ring
  have hc0_sq2 : c0 2 * c0 2 = c0 4 + 2 := by
    dsimp [c0]
    calc
      (lmonomQ (mkVec2 2 0) 1 + lmonomQ (mkVec2 (-2) 0) 1) *
          (lmonomQ (mkVec2 2 0) 1 + lmonomQ (mkVec2 (-2) 0) 1)
        = lmonomQ (mkVec2 2 0) 1 * lmonomQ (mkVec2 2 0) 1 +
          lmonomQ (mkVec2 (-2) 0) 1 * lmonomQ (mkVec2 (-2) 0) 1 +
          2 * (lmonomQ (mkVec2 2 0) 1 * lmonomQ (mkVec2 (-2) 0) 1) := by ring
      _ = lmonomQ (mkVec2 4 0) 1 + lmonomQ (mkVec2 (-4) 0) 1 + 2 * (1 : LPolyQ 2) := by
          rw [hmon_mul, hmon_mul, hmon_mul]; norm_num; rw [← h1_eq]; ring
      _ = (lmonomQ (mkVec2 4 0) 1 + lmonomQ (mkVec2 (-4) 0) 1) + 2 := by ring
  have hc1_sq2 : c1 2 * c1 2 = c1 4 + 2 := by
    dsimp [c1]
    calc
      (lmonomQ (mkVec2 0 2) 1 + lmonomQ (mkVec2 0 (-2)) 1) *
          (lmonomQ (mkVec2 0 2) 1 + lmonomQ (mkVec2 0 (-2)) 1)
        = lmonomQ (mkVec2 0 2) 1 * lmonomQ (mkVec2 0 2) 1 +
          lmonomQ (mkVec2 0 (-2)) 1 * lmonomQ (mkVec2 0 (-2)) 1 +
          2 * (lmonomQ (mkVec2 0 2) 1 * lmonomQ (mkVec2 0 (-2)) 1) := by ring
      _ = lmonomQ (mkVec2 0 4) 1 + lmonomQ (mkVec2 0 (-4)) 1 + 2 * (1 : LPolyQ 2) := by
          rw [hmon_mul, hmon_mul, hmon_mul]; norm_num; rw [← h1_eq]; ring
      _ = (lmonomQ (mkVec2 0 4) 1 + lmonomQ (mkVec2 0 (-4)) 1) + 2 := by ring
  have hc0_21 : c0 2 * c0 1 = c0 3 + c0 1 := by
    dsimp [c0]
    calc
      (lmonomQ (mkVec2 2 0) 1 + lmonomQ (mkVec2 (-2) 0) 1) *
          (lmonomQ (mkVec2 1 0) 1 + lmonomQ (mkVec2 (-1) 0) 1)
        = lmonomQ (mkVec2 2 0) 1 * lmonomQ (mkVec2 1 0) 1 +
          lmonomQ (mkVec2 (-2) 0) 1 * lmonomQ (mkVec2 (-1) 0) 1 +
          lmonomQ (mkVec2 2 0) 1 * lmonomQ (mkVec2 (-1) 0) 1 +
          lmonomQ (mkVec2 (-2) 0) 1 * lmonomQ (mkVec2 1 0) 1 := by ring
      _ = (lmonomQ (mkVec2 3 0) 1 + lmonomQ (mkVec2 (-3) 0) 1) +
          (lmonomQ (mkVec2 1 0) 1 + lmonomQ (mkVec2 (-1) 0) 1) := by
          repeat rw [hmon_mul]
          norm_num
          abel
  have hc1_21 : c1 2 * c1 1 = c1 3 + c1 1 := by
    dsimp [c1]
    calc
      (lmonomQ (mkVec2 0 2) 1 + lmonomQ (mkVec2 0 (-2)) 1) *
          (lmonomQ (mkVec2 0 1) 1 + lmonomQ (mkVec2 0 (-1)) 1)
        = lmonomQ (mkVec2 0 2) 1 * lmonomQ (mkVec2 0 1) 1 +
          lmonomQ (mkVec2 0 (-2)) 1 * lmonomQ (mkVec2 0 (-1)) 1 +
          lmonomQ (mkVec2 0 2) 1 * lmonomQ (mkVec2 0 (-1)) 1 +
          lmonomQ (mkVec2 0 (-2)) 1 * lmonomQ (mkVec2 0 1) 1 := by ring
      _ = (lmonomQ (mkVec2 0 3) 1 + lmonomQ (mkVec2 0 (-3)) 1) +
          (lmonomQ (mkVec2 0 1) 1 + lmonomQ (mkVec2 0 (-1)) 1) := by
          repeat rw [hmon_mul]
          norm_num
          abel
  have hker_expand :
      (2 - c0 2) * (2 - c1 2) * (c0 1 - c1 1) ^ 2 =
        8 - 2 * (c0 2 + c1 2) - 2 * (c0 4 + c1 4) + (c0 4 * c1 2 + c0 2 * c1 4) -
          2 * (c0 1 * c1 1) + 2 * (c0 3 * c1 1 + c0 1 * c1 3) - 2 * (c0 3 * c1 3) := by
    have hdiff : (c0 1 - c1 1) ^ 2 = c0 2 + c1 2 + 4 - 2 * (c0 1 * c1 1) := by
      calc
        (c0 1 - c1 1) ^ 2 = c0 1 ^ 2 + c1 1 ^ 2 - 2 * (c0 1 * c1 1) := by ring
        _ = c0 2 + c1 2 + 4 - 2 * (c0 1 * c1 1) := by rw [hc0_sq1, hc1_sq1]; ring
    rw [hdiff]
    calc
      (2 - c0 2) * (2 - c1 2) * (c0 2 + c1 2 + 4 - 2 * (c0 1 * c1 1))
        = 16 - 4 * (c0 2 + c1 2) - 2 * (c0 2 * c0 2 + c1 2 * c1 2) +
          (c0 2 * c0 2) * c1 2 + c0 2 * (c1 2 * c1 2) - 8 * (c0 1 * c1 1) +
          4 * ((c0 2 * c0 1) * c1 1 + c0 1 * (c1 2 * c1 1)) -
          2 * ((c0 2 * c0 1) * (c1 2 * c1 1)) := by ring
      _ = 8 - 2 * (c0 2 + c1 2) - 2 * (c0 4 + c1 4) + (c0 4 * c1 2 + c0 2 * c1 4) -
          2 * (c0 1 * c1 1) + 2 * (c0 3 * c1 1 + c0 1 * c1 3) - 2 * (c0 3 * c1 3) := by
          rw [hc0_sq2, hc1_sq2, hc0_21, hc1_21]; ring
  rw [hker_expand]
  have hprod_c : ∀ r s : ℤ,
      c0 r * c1 s =
        lmonomQ (mkVec2 r s) 1 + lmonomQ (mkVec2 r (-s)) 1 +
          lmonomQ (mkVec2 (-r) s) 1 + lmonomQ (mkVec2 (-r) (-s)) 1 := by
    intro r s
    dsimp [c0, c1]
    calc
      (lmonomQ (mkVec2 r 0) 1 + lmonomQ (mkVec2 (-r) 0) 1) *
          (lmonomQ (mkVec2 0 s) 1 + lmonomQ (mkVec2 0 (-s)) 1)
        = lmonomQ (mkVec2 r 0) 1 * lmonomQ (mkVec2 0 s) 1 +
          lmonomQ (mkVec2 r 0) 1 * lmonomQ (mkVec2 0 (-s)) 1 +
          lmonomQ (mkVec2 (-r) 0) 1 * lmonomQ (mkVec2 0 s) 1 +
          lmonomQ (mkVec2 (-r) 0) 1 * lmonomQ (mkVec2 0 (-s)) 1 := by ring
      _ = lmonomQ (mkVec2 r s) 1 + lmonomQ (mkVec2 r (-s)) 1 +
          lmonomQ (mkVec2 (-r) s) 1 + lmonomQ (mkVec2 (-r) (-s)) 1 := by
          repeat rw [hmon_mul]
          simp
  rw [hprod_c 4 2, hprod_c 2 4, hprod_c 1 1, hprod_c 3 1, hprod_c 1 3, hprod_c 3 3]
  dsimp [d4OrbitQ, c0, c1]
  have h8_eq : (8 : LPolyQ 2) = 8 * lmonomQ (mkVec2 0 0) 1 := by
    rw [← h1_eq, mul_one]
  rw [h8_eq]
  ring

private lemma eq_sum_single_lpolyQ_two (P : LPolyQ 2) :
    P = ∑ e ∈ P.coeff.support, AddMonoidAlgebra.single e (P.coeff e) := by
  ext d
  have hsum_c :
      ∀ (s : Finset (Fin 2 → ℤ)) (g : (Fin 2 → ℤ) → LPolyQ 2),
        (∑ x ∈ s, g x).coeff d = ∑ x ∈ s, (g x).coeff d := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((g a).coeff d + ·) ih
  rw [hsum_c]
  have hsingle : ∀ e : Fin 2 → ℤ,
      (AddMonoidAlgebra.single e (P.coeff e)).coeff d =
        if e = d then P.coeff e else 0 := by
    intro e
    change (Finsupp.single e (P.coeff e)) d = _
    by_cases h : e = d
    · subst h; simp
    · have h' : d ≠ e := Ne.symm h
      simp [h, h']
  simp_rw [hsingle]
  by_cases hd : d ∈ P.coeff.support
  · rw [Finset.sum_eq_single d]
    · simp
    · intro e _ hed; simp [hed]
    · intro hnot; exact False.elim (hnot hd)
  · rw [Finsupp.notMem_support_iff.mp hd, eq_comm, Finset.sum_eq_zero]
    intro e he
    have hed : e ≠ d := fun h => hd (h ▸ he)
    simp [hed]

private lemma ctQ_lmonomQ_mul_two (v : Fin 2 → ℤ) (P : LPolyQ 2) :
    ctQ (lmonomQ v 1 * P) = P.coeff (-v) := by
  conv_lhs => rw [eq_sum_single_lpolyQ_two P]
  unfold lmonomQ
  rw [Finset.mul_sum, ctQ_sum]
  have hterm : ∀ e : Fin 2 → ℤ,
      ctQ (AddMonoidAlgebra.single v (1 : ℚ) * AddMonoidAlgebra.single e (P.coeff e)) =
        if e = -v then P.coeff e else 0 := by
    intro e
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    unfold ctQ
    change (Finsupp.single (v + e) (P.coeff e)) 0 = _
    by_cases he : e = -v
    · subst he; simp
    · have hne0 : (0 : Fin 2 → ℤ) ≠ v + e := by
        intro h
        apply he
        ext i
        have hi := congrFun h i
        simp only [Pi.zero_apply, Pi.add_apply] at hi
        simp only [Pi.neg_apply]
        omega
      simp [he, hne0]
  simp_rw [hterm]
  by_cases hsupp : -v ∈ P.coeff.support
  · rw [Finset.sum_eq_single (-v)]
    · simp
    · intro b _ hbne; simp [hbne]
    · intro hnot; exact False.elim (hnot hsupp)
  · rw [Finsupp.notMem_support_iff.mp hsupp, Finset.sum_eq_zero]
    intro b hb
    have hbne : b ≠ -v := fun h => hsupp (h ▸ hb)
    simp [hbne]

/-- Univariate root-pair series `F_m(X) = ∑_{q ≥ 0} (q + 1)(q + m + 1) X^{2q + m}` giving the
`z^{±m}`-coefficient of `(1 - X z)⁻² (1 - X z⁻¹)⁻²`. -/
private def rootPairSeries (m : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    if m ≤ n ∧ (n - m) % 2 = 0 then
      ((((n - m) / 2 + 1) * ((n - m) / 2 + m + 1) : ℕ) : ℚ)
    else 0

/-- Cleared two-term polynomial `G_m(X) = (1 - X²)³ F_m(X) = (m + 1) X^m - (m - 1) X^{m + 2}`. -/
private def rootPairPoly (m : ℕ) : PowerSeries ℚ :=
  ((m + 1 : ℕ) : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ m -
    ((m : PowerSeries ℚ) - 1) * (PowerSeries.X : PowerSeries ℚ) ^ (m + 2)

private lemma coeff_rootPairSeries_eq_zero_of_lt {m n : ℕ} (h : n < m) :
    PowerSeries.coeff n (rootPairSeries m) = 0 := by
  simp only [rootPairSeries, PowerSeries.coeff_mk]
  have hnot : ¬ (m ≤ n ∧ (n - m) % 2 = 0) := by omega
  simp [hnot]

private lemma coeff_rootPairPoly_eq_zero_of_lt {m n : ℕ} (h : n < m) :
    PowerSeries.coeff n (rootPairPoly m) = 0 := by
  unfold rootPairPoly
  have hs1 : ((m + 1 : ℕ) : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ m =
      ((m + 1 : ℕ) : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ m) := by
    rw [Algebra.smul_def, map_natCast]
  have hs2 : ((m : PowerSeries ℚ) - 1) * (PowerSeries.X : PowerSeries ℚ) ^ (m + 2) =
      ((m : ℚ) - 1) • ((PowerSeries.X : PowerSeries ℚ) ^ (m + 2)) := by
    rw [Algebra.smul_def, map_sub, map_natCast, map_one]
  rw [hs1, hs2, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
  have hne1 : n ≠ m := by omega
  have hne2 : n ≠ m + 2 := by omega
  simp [hne1, hne2]

private lemma one_sub_X_sq_cube_mul_rootPairSeries (m : ℕ) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 3 * rootPairSeries m = rootPairPoly m := by
  ext n
  have hexp :
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 3 * rootPairSeries m =
        rootPairSeries m -
          (3 : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ 2 * rootPairSeries m) +
          (3 : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ 4 * rootPairSeries m) -
          (PowerSeries.X : PowerSeries ℚ) ^ 6 * rootPairSeries m := by
    simp only [Algebra.smul_def, map_ofNat]
    ring
  have hrhs :
      PowerSeries.coeff n (rootPairPoly m) =
        if n = m then ((m + 1 : ℕ) : ℚ)
        else if n = m + 2 then -((m : ℚ) - 1)
        else 0 := by
    unfold rootPairPoly
    have hs1 : ((m + 1 : ℕ) : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ m =
        ((m + 1 : ℕ) : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ m) := by
      rw [Algebra.smul_def, map_natCast]
    have hs2 : ((m : PowerSeries ℚ) - 1) * (PowerSeries.X : PowerSeries ℚ) ^ (m + 2) =
        ((m : ℚ) - 1) • ((PowerSeries.X : PowerSeries ℚ) ^ (m + 2)) := by
      rw [Algebra.smul_def, map_sub, map_natCast, map_one]
    rw [hs1, hs2, map_sub, PowerSeries.coeff_smul, PowerSeries.coeff_smul,
      PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    simp only [smul_eq_mul]
    by_cases h1 : n = m
    · subst h1; simp
    · by_cases h2 : n = m + 2
      · subst h2; simp
      · simp [h1, h2]
  rw [hexp, hrhs, map_sub, map_add, map_sub,
    PowerSeries.coeff_smul, PowerSeries.coeff_smul,
    coeff_shift_mul 2 n (rootPairSeries m),
    coeff_shift_mul 4 n (rootPairSeries m),
    coeff_shift_mul 6 n (rootPairSeries m)]
  simp only [smul_eq_mul]
  by_cases hlt : n < m
  · have h0 := coeff_rootPairSeries_eq_zero_of_lt hlt
    have h2 : (if 2 ≤ n then PowerSeries.coeff (n - 2) (rootPairSeries m) else 0) = 0 := by
      split_ifs with hle
      · exact coeff_rootPairSeries_eq_zero_of_lt (by omega)
      · rfl
    have h4 : (if 4 ≤ n then PowerSeries.coeff (n - 4) (rootPairSeries m) else 0) = 0 := by
      split_ifs with hle
      · exact coeff_rootPairSeries_eq_zero_of_lt (by omega)
      · rfl
    have h6 : (if 6 ≤ n then PowerSeries.coeff (n - 6) (rootPairSeries m) else 0) = 0 := by
      split_ifs with hle
      · exact coeff_rootPairSeries_eq_zero_of_lt (by omega)
      · rfl
    have hne1 : n ≠ m := by omega
    have hne2 : n ≠ m + 2 := by omega
    simp [h0, h2, h4, h6, hne1, hne2]
  · have hle_m : m ≤ n := Nat.le_of_not_lt hlt
    by_cases hpar : (n - m) % 2 = 0
    · obtain ⟨q, hq⟩ : ∃ q : ℕ, n = m + 2 * q := ⟨(n - m) / 2, by omega⟩
      subst hq
      have hterm : ∀ k : ℕ,
          (if 2 * k ≤ m + 2 * q then
            PowerSeries.coeff (m + 2 * q - 2 * k) (rootPairSeries m)
          else 0) =
          if k ≤ q then ((((q - k + 1) * (q - k + m + 1) : ℕ) : ℚ)) else 0 := by
        intro k
        by_cases hkq : k ≤ q
        · have hle : 2 * k ≤ m + 2 * q := by omega
          rw [ite_eq_left_iff.mpr (fun h => False.elim (h hle)),
            ite_eq_left_iff.mpr (fun h => False.elim (h hkq))]
          simp only [rootPairSeries, PowerSeries.coeff_mk]
          have hcond : m ≤ m + 2 * q - 2 * k ∧ (m + 2 * q - 2 * k - m) % 2 = 0 := by omega
          rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcond))]
          have hdiv : (m + 2 * q - 2 * k - m) / 2 = q - k := by omega
          rw [hdiv]
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (hkq h))]
          by_cases hle : 2 * k ≤ m + 2 * q
          · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hle))]
            exact coeff_rootPairSeries_eq_zero_of_lt (by omega)
          · rw [ite_eq_right_iff.mpr (fun h => False.elim (hle h))]
      have ht0 : PowerSeries.coeff (m + 2 * q) (rootPairSeries m) =
          ((((q + 1) * (q + m + 1) : ℕ) : ℚ)) := by
        have := hterm 0
        simpa using this
      rw [ht0, show (2 : ℕ) = 2 * 1 by rfl, hterm 1,
        show (4 : ℕ) = 2 * 2 by rfl, hterm 2,
        show (6 : ℕ) = 2 * 3 by rfl, hterm 3]
      match q with
      | 0 =>
        simp
      | 1 =>
        have hne1 : m + 2 * 1 ≠ m := by omega
        have heq2 : m + 2 * 1 = m + 2 := by omega
        simp only [hne1, heq2, ↓reduceIte, show (1 : ℕ) ≤ 1 by omega,
          show ¬ (2 ≤ 1) by omega, show ¬ (3 ≤ 1) by omega, Nat.sub_self, zero_add]
        push_cast; ring
      | 2 =>
        have hne1 : m + 2 * 2 ≠ m := by omega
        have hne2 : m + 2 * 2 ≠ m + 2 := by omega
        simp only [hne1, hne2, ↓reduceIte, show (1 : ℕ) ≤ 2 by omega,
          show (2 : ℕ) ≤ 2 by omega, show ¬ (3 ≤ 2) by omega]
        norm_num; ring
      | r + 3 =>
        have hne1 : m + 2 * (r + 3) ≠ m := by omega
        have hne2 : m + 2 * (r + 3) ≠ m + 2 := by omega
        have h1 : 1 ≤ r + 3 := by omega
        have h2 : 2 ≤ r + 3 := by omega
        have h3 : 3 ≤ r + 3 := by omega
        simp only [hne1, hne2, h1, h2, h3, ↓reduceIte,
          show r + 3 - 1 = r + 2 by omega,
          show r + 3 - 2 = r + 1 by omega,
          show r + 3 - 3 = r by omega]
        push_cast; ring
    · have ht_odd : ∀ s : ℕ, s % 2 = 0 →
          (if s ≤ n then PowerSeries.coeff (n - s) (rootPairSeries m) else 0) = 0 := by
        intro s hs
        by_cases hle : s ≤ n
        · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hle))]
          simp only [rootPairSeries, PowerSeries.coeff_mk]
          have hnot : ¬ (m ≤ n - s ∧ (n - s - m) % 2 = 0) := by omega
          simp [hnot]
        · rw [ite_eq_right_iff.mpr (fun h => False.elim (hle h))]
      have h0 : PowerSeries.coeff n (rootPairSeries m) = 0 := by
        simpa using ht_odd 0 (by omega)
      have hne1 : n ≠ m := by omega
      have hne2 : n ≠ m + 2 := by omega
      rw [h0, ht_odd 2 (by omega), ht_odd 4 (by omega), ht_odd 6 (by omega)]
      simp [hne1, hne2]

private lemma coeff_invSqPair_general (r : Fin 2 → ℤ) (n M : ℕ) (hnM : n ≤ M) :
    PowerSeries.coeff n (invSqSeries r * invSqSeries (-r)) =
      ∑ d ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        lmonomQ (d • r) (PowerSeries.coeff n (rootPairSeries d.natAbs)) := by
  rw [PowerSeries.coeff_mul]
  have hterm : ∀ p : ℕ × ℕ,
      PowerSeries.coeff p.1 (invSqSeries r) * PowerSeries.coeff p.2 (invSqSeries (-r)) =
        lmonomQ (((p.1 : ℤ) - (p.2 : ℤ)) • r)
          ((((p.1 + 1) * (p.2 + 1) : ℕ) : ℚ)) := by
    intro p
    simp only [invSqSeries, PowerSeries.coeff_mk]
    unfold lmonomQ
    rw [AddMonoidAlgebra.single_mul_single]
    congr 1
    · ext i; simp; ring
    · push_cast; ring
  simp_rw [hterm]
  let S_par := (Finset.Icc (-(M : ℤ)) (M : ℤ)).filter
    (fun d => d.natAbs ≤ n ∧ (n - d.natAbs) % 2 = 0)
  rw [← Finset.sum_subset (Finset.filter_subset _ _ : S_par ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ))]
  · refine Finset.sum_bij (fun p _ => (p.1 : ℤ) - (p.2 : ℤ)) ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    · intro p1 hp1 p2 hp2 heq
      rw [Finset.mem_antidiagonal] at hp1 hp2
      ext <;> omega
    · intro d hd
      simp only [Finset.mem_filter, Finset.mem_Icc] at hd
      let q := (n - d.natAbs) / 2
      by_cases hd0 : 0 ≤ d
      · refine ⟨(q + d.natAbs, q), ?_, ?_⟩
        · rw [Finset.mem_antidiagonal]; dsimp [q]; omega
        · dsimp [q]; omega
      · refine ⟨(q, q + d.natAbs), ?_, ?_⟩
        · rw [Finset.mem_antidiagonal]; dsimp [q]; omega
        · dsimp [q]; omega
    · intro p hp
      rw [Finset.mem_antidiagonal] at hp
      set d : ℤ := (p.1 : ℤ) - (p.2 : ℤ)
      simp only [rootPairSeries, PowerSeries.coeff_mk]
      have hcond : d.natAbs ≤ n ∧ (n - d.natAbs) % 2 = 0 := by dsimp [d]; omega
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcond))]
      congr 1
      have hnat : (p.1 + 1) * (p.2 + 1) =
          ((n - d.natAbs) / 2 + 1) * ((n - d.natAbs) / 2 + d.natAbs + 1) := by
        by_cases hle : p.2 ≤ p.1
        · have h1 : (n - d.natAbs) / 2 = p.2 := by dsimp [d]; omega
          have h2 : p.2 + d.natAbs = p.1 := by dsimp [d]; omega
          rw [h1, h2, Nat.mul_comm]
        · have h1 : (n - d.natAbs) / 2 = p.1 := by dsimp [d]; omega
          have h2 : p.1 + d.natAbs = p.2 := by dsimp [d]; omega
          rw [h1, h2]
      exact_mod_cast hnat
  · intro d _ hnot
    simp only [Finset.mem_filter] at hnot
    have hcoeff0 : PowerSeries.coeff n (rootPairSeries d.natAbs) = 0 := by
      simp only [rootPairSeries, PowerSeries.coeff_mk]
      have hnc : ¬ (d.natAbs ≤ n ∧ (n - d.natAbs) % 2 = 0) := fun hc =>
        hnot ⟨by omega, hc⟩
      simp [hnc]
    rw [hcoeff0]
    unfold lmonomQ
    exact AddMonoidAlgebra.single_zero _

private lemma lmonomQ_sum {N : ℕ} {ι : Type*} (e : Fin N → ℤ) (s : Finset ι) (f : ι → ℚ) :
    (∑ x ∈ s, lmonomQ e (f x)) = lmonomQ e (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lmonomQ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, ih, Finset.sum_insert ha]
    unfold lmonomQ
    rw [AddMonoidAlgebra.single_add]

private lemma coeff_twoPairs_sp4 (r1 r2 : Fin 2 → ℤ) (k M : ℕ) (hkM : k ≤ M) :
    PowerSeries.coeff k
      ((invSqSeries r1 * invSqSeries (-r1)) * (invSqSeries r2 * invSqSeries (-r2))) =
      ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          lmonomQ (a • r1 + b • r2)
            (PowerSeries.coeff k (rootPairSeries a.natAbs * rootPairSeries b.natAbs)) := by
  rw [PowerSeries.coeff_mul]
  have hexp : ∀ p ∈ Finset.antidiagonal k,
      PowerSeries.coeff p.1 (invSqSeries r1 * invSqSeries (-r1)) *
        PowerSeries.coeff p.2 (invSqSeries r2 * invSqSeries (-r2)) =
      ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          lmonomQ (a • r1 + b • r2)
            (PowerSeries.coeff p.1 (rootPairSeries a.natAbs) *
              PowerSeries.coeff p.2 (rootPairSeries b.natAbs)) := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_invSqPair_general r1 p.1 M (by omega),
      coeff_invSqPair_general r2 p.2 M (by omega), Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    unfold lmonomQ
    rw [AddMonoidAlgebra.single_mul_single]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [lmonomQ_sum, PowerSeries.coeff_mul]

/-- Locally finite formal sum `∑_{u ≥ 0} Φ(u)` in `PowerSeries ℚ` (well-defined whenever
`coeff n (Φ u) = 0` for `u > n`). -/
private def psSumNat (Φ : ℕ → PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => ∑ u ∈ Finset.range (n + 1), PowerSeries.coeff n (Φ u)

/-- Locally finite 2D formal sum `∑_{u, v ≥ 0} Ξ(u, v)` in `PowerSeries ℚ`. -/
private def psSumNat2 (Ξ : ℕ × ℕ → PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1), PowerSeries.coeff n (Ξ (u, v))

/-- Locally finite 2D integer formal sum `∑_{(a, b) ∈ ℤ²} Ψ(a, b)` in `PowerSeries ℚ`. -/
private def psSumInt2 (Ψ : ℤ × ℤ → PowerSeries ℚ) : PowerSeries ℚ :=
  PowerSeries.mk fun n =>
    ∑ a ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ∑ b ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        PowerSeries.coeff n (Ψ (a, b))

private lemma coeff_psSumNat_eq_range {Φ : ℕ → PowerSeries ℚ}
    (hvan : ∀ u n : ℕ, n < u → PowerSeries.coeff n (Φ u) = 0)
    (n M : ℕ) (hnM : n ≤ M) :
    PowerSeries.coeff n (psSumNat Φ) =
      ∑ u ∈ Finset.range (M + 1), PowerSeries.coeff n (Φ u) := by
  simp only [psSumNat, PowerSeries.coeff_mk]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro u _ hnot
  rw [Finset.mem_range] at hnot
  exact hvan u n (by omega)

private lemma mul_psSumNat (A : PowerSeries ℚ) {Φ : ℕ → PowerSeries ℚ}
    (hvan : ∀ u n : ℕ, n < u → PowerSeries.coeff n (Φ u) = 0) :
    A * psSumNat Φ = psSumNat (fun u => A * Φ u) := by
  ext n
  conv_rhs => rw [psSumNat, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_mul]
  have hexp : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (psSumNat Φ) =
        ∑ u ∈ Finset.range (n + 1), PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (Φ u) := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_psSumNat_eq_range hvan p.2 n (by omega), Finset.mul_sum]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [← PowerSeries.coeff_mul]

private lemma mul_psSumNat2 (A : PowerSeries ℚ) {Ξ : ℕ × ℕ → PowerSeries ℚ}
    (hvan : ∀ u v n : ℕ, (n < u ∨ n < v) → PowerSeries.coeff n (Ξ (u, v)) = 0) :
    A * psSumNat2 Ξ = psSumNat2 (fun uv => A * Ξ uv) := by
  ext n
  have hrect : ∀ m M : ℕ, m ≤ M →
      PowerSeries.coeff m (psSumNat2 Ξ) =
        ∑ u ∈ Finset.range (M + 1), ∑ v ∈ Finset.range (M + 1),
          PowerSeries.coeff m (Ξ (u, v)) := by
    intro m M hmM
    simp only [psSumNat2, PowerSeries.coeff_mk]
    trans ∑ u ∈ Finset.range (m + 1), ∑ v ∈ Finset.range (M + 1),
        PowerSeries.coeff m (Ξ (u, v))
    · apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro v _ hnot
      rw [Finset.mem_range] at hnot
      exact hvan u v m (Or.inr (by omega))
    · apply Finset.sum_subset (Finset.range_mono (by omega))
      intro u _ hnot
      rw [Finset.mem_range] at hnot
      apply Finset.sum_eq_zero
      intro v _
      exact hvan u v m (Or.inl (by omega))
  conv_rhs => rw [psSumNat2, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_mul]
  have hexp : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (psSumNat2 Ξ) =
        ∑ u ∈ Finset.range (n + 1), ∑ v ∈ Finset.range (n + 1),
          PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (Ξ (u, v)) := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [hrect p.2 n (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [← PowerSeries.coeff_mul]

private lemma coeff_psSumInt2_eq_box {Ψ : ℤ × ℤ → PowerSeries ℚ}
    (hvan : ∀ (a b : ℤ) (n : ℕ), (n < a.natAbs ∨ n < b.natAbs) →
      PowerSeries.coeff n (Ψ (a, b)) = 0)
    (n M : ℕ) (hnM : n ≤ M) :
    PowerSeries.coeff n (psSumInt2 Ψ) =
      ∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          PowerSeries.coeff n (Ψ (a, b)) := by
  simp only [psSumInt2, PowerSeries.coeff_mk]
  have hsub : Finset.Icc (-(n : ℤ)) (n : ℤ) ⊆ Finset.Icc (-(M : ℤ)) (M : ℤ) := by
    intro x hx; rw [Finset.mem_Icc] at hx ⊢; omega
  trans ∑ a ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
      ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), PowerSeries.coeff n (Ψ (a, b))
  · apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_subset hsub
    intro b _ hnot
    rw [Finset.mem_Icc] at hnot
    exact hvan a b n (Or.inr (by omega))
  · apply Finset.sum_subset hsub
    intro a _ hnot
    rw [Finset.mem_Icc] at hnot
    apply Finset.sum_eq_zero
    intro b _
    exact hvan a b n (Or.inl (by omega))

private lemma mul_psSumInt2 (A : PowerSeries ℚ) {Ψ : ℤ × ℤ → PowerSeries ℚ}
    (hvan : ∀ (a b : ℤ) (n : ℕ), (n < a.natAbs ∨ n < b.natAbs) →
      PowerSeries.coeff n (Ψ (a, b)) = 0) :
    A * psSumInt2 Ψ = psSumInt2 (fun ab => A * Ψ ab) := by
  ext n
  conv_rhs => rw [psSumInt2, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_mul]
  have hexp : ∀ p ∈ Finset.antidiagonal n,
      PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (psSumInt2 Ψ) =
        ∑ a ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          ∑ b ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
            PowerSeries.coeff p.1 A * PowerSeries.coeff p.2 (Ψ (a, b)) := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [coeff_psSumInt2_eq_box hvan p.2 n (by omega), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← PowerSeries.coeff_mul]

private def fTermSeries (x y α β : ℤ) : PowerSeries ℚ :=
  rootPairSeries x.natAbs * rootPairSeries y.natAbs *
    (rootPairSeries (x + y + α).natAbs * rootPairSeries (x - y + β).natAbs)

private lemma coeff_sp4EightRootSeries_at_neg (α β : ℤ) (hα : α.natAbs ≤ 3) (hβ : β.natAbs ≤ 3)
    (n : ℕ) :
    (PowerSeries.coeff n sp4EightRootSeries).coeff (-(mkVec2 (α + β) (α - β))) =
      PowerSeries.coeff n (psSumInt2 fun ab => fTermSeries ab.1 ab.2 α β) := by
  unfold sp4EightRootSeries
  rw [PowerSeries.coeff_mul]
  have hsum_c :
      ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → LPolyQ 2),
        (∑ x ∈ s, g x).coeff (-(mkVec2 (α + β) (α - β))) =
          ∑ x ∈ s, (g x).coeff (-(mkVec2 (α + β) (α - β))) := by
    intro s g
    classical
    induction s using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact congrArg ((g x).coeff _ + ·) ih
  rw [hsum_c]
  have hsum_c_int :
      ∀ (M : ℕ) (g : ℤ → LPolyQ 2) (target : Fin 2 → ℤ),
        (∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g x).coeff target =
          ∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), (g x).coeff target := by
    intro M g target
    classical
    induction (Finset.Icc (-(M : ℤ)) (M : ℤ)) using Finset.induction_on with
    | empty => rfl
    | insert x s hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx]
      exact congrArg ((g x).coeff target + ·) ih
  have hm20 : -mkVec2 2 0 = mkVec2 (-2) 0 := by rw [mkVec2_neg]; simp
  have hm02 : -mkVec2 0 2 = mkVec2 0 (-2) := by rw [mkVec2_neg]; simp
  have hm11 : -mkVec2 1 1 = mkVec2 (-1) (-1) := by rw [mkVec2_neg]
  have hm1m1 : -mkVec2 1 (-1) = mkVec2 (-1) 1 := by rw [mkVec2_neg]; simp
  have hterm : ∀ p ∈ Finset.antidiagonal n,
      (PowerSeries.coeff p.1
        ((invSqSeries (mkVec2 2 0) * invSqSeries (mkVec2 (-2) 0)) *
         (invSqSeries (mkVec2 0 2) * invSqSeries (mkVec2 0 (-2)))) *
       PowerSeries.coeff p.2
        ((invSqSeries (mkVec2 1 1) * invSqSeries (mkVec2 (-1) (-1))) *
         (invSqSeries (mkVec2 1 (-1)) * invSqSeries (mkVec2 (-1) 1)))).coeff
        (-(mkVec2 (α + β) (α - β))) =
      ∑ a ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
        ∑ b ∈ Finset.Icc (-(n : ℤ)) (n : ℤ),
          PowerSeries.coeff p.1 (rootPairSeries a.natAbs * rootPairSeries b.natAbs) *
            PowerSeries.coeff p.2
              (rootPairSeries (a + b + α).natAbs * rootPairSeries (a - b + β).natAbs) := by
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [← hm20, ← hm02, ← hm11, ← hm1m1,
      coeff_twoPairs_sp4 (mkVec2 2 0) (mkVec2 0 2) p.1 n (by omega),
      coeff_twoPairs_sp4 (mkVec2 1 1) (mkVec2 1 (-1)) p.2 (2 * n + 4) (by omega)]
    rw [Finset.sum_mul, hsum_c_int]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.mem_Icc] at ha
    rw [Finset.sum_mul, hsum_c_int]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mem_Icc] at hb
    rw [Finset.mul_sum, hsum_c_int]
    have hc_in : -(a + b + α) ∈ Finset.Icc (-((2 * n + 4 : ℕ) : ℤ)) ((2 * n + 4 : ℕ) : ℤ) := by
      rw [Finset.mem_Icc]; omega
    rw [Finset.sum_eq_single (-(a + b + α))]
    · rw [Finset.mul_sum, hsum_c_int]
      have hd_in : -(a - b + β) ∈ Finset.Icc (-((2 * n + 4 : ℕ) : ℤ)) ((2 * n + 4 : ℕ) : ℤ) := by
        rw [Finset.mem_Icc]; omega
      rw [Finset.sum_eq_single (-(a - b + β))]
      · unfold lmonomQ
        rw [AddMonoidAlgebra.single_mul_single]
        have heq_vec :
            (a • mkVec2 2 0 + b • mkVec2 0 2) +
              ((-(a + b + α)) • mkVec2 1 1 + (-(a - b + β)) • mkVec2 1 (-1)) =
            -(mkVec2 (α + β) (α - β)) := by
          simp only [zsmul_mkVec2, mkVec2_add, mkVec2_neg]
          congr 1 <;> ring
        rw [heq_vec, Int.natAbs_neg, Int.natAbs_neg]
        change (Finsupp.single (-(mkVec2 (α + β) (α - β))) _) (-(mkVec2 (α + β) (α - β))) = _
        simp
      · intro d _ hd_ne
        unfold lmonomQ
        rw [AddMonoidAlgebra.single_mul_single]
        have hne_vec :
            -(mkVec2 (α + β) (α - β)) ≠
              (a • mkVec2 2 0 + b • mkVec2 0 2) +
                ((-(a + b + α)) • mkVec2 1 1 + d • mkVec2 1 (-1)) := by
          intro h
          rw [mkVec2_neg] at h
          simp only [zsmul_mkVec2, mkVec2_add] at h
          have ⟨h0, h1⟩ := mkVec2_inj h
          omega
        change (Finsupp.single _ _) (-(mkVec2 (α + β) (α - β))) = 0
        rw [Finsupp.single_apply]
        split_ifs with hh
        · exact False.elim (hne_vec hh)
        · rfl
      · intro hnot; exact False.elim (hnot hd_in)
    · intro c _ hc_ne
      rw [Finset.mul_sum, hsum_c_int]
      apply Finset.sum_eq_zero
      intro d _
      unfold lmonomQ
      rw [AddMonoidAlgebra.single_mul_single]
      have hne_vec :
          -(mkVec2 (α + β) (α - β)) ≠
            (a • mkVec2 2 0 + b • mkVec2 0 2) +
              (c • mkVec2 1 1 + d • mkVec2 1 (-1)) := by
        intro h
        rw [mkVec2_neg] at h
        simp only [zsmul_mkVec2, mkVec2_add] at h
        have ⟨h0, h1⟩ := mkVec2_inj h
        omega
      change (Finsupp.single _ _) (-(mkVec2 (α + β) (α - β))) = 0
      rw [Finsupp.single_apply]
      split_ifs with hh
      · exact False.elim (hne_vec hh)
      · rfl
    · intro hnot; exact False.elim (hnot hc_in)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
  simp only [psSumInt2, fTermSeries, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← PowerSeries.coeff_mul]

private lemma ctQ_d4OrbitQ_mul_sp4EightRootSeries (α β : ℤ)
    (hα : α.natAbs ≤ 3) (hβ : β.natAbs ≤ 3) (n : ℕ) :
    ctQ (d4OrbitQ (α + β) (α - β) * PowerSeries.coeff n sp4EightRootSeries) =
      PowerSeries.coeff n (psSumInt2 fun ab =>
        fTermSeries ab.1 ab.2 α β + fTermSeries ab.1 (-ab.2) α β +
        fTermSeries (-ab.1) ab.2 α β + fTermSeries (-ab.1) (-ab.2) α β +
        fTermSeries ab.2 ab.1 α β + fTermSeries ab.2 (-ab.1) α β +
        fTermSeries (-ab.2) ab.1 α β + fTermSeries (-ab.2) (-ab.1) α β) := by
  unfold d4OrbitQ
  simp only [add_mul, ctQ_add, ctQ_lmonomQ_mul_two]
  have hr1 : mkVec2 (α + β) (-(α - β)) = mkVec2 (β + α) (β - α) := by congr 1 <;> ring
  have hr2 : mkVec2 (-(α + β)) (α - β) = mkVec2 ((-β) + (-α)) ((-β) - (-α)) := by congr 1 <;> ring
  have hr3 : mkVec2 (-(α + β)) (-(α - β)) = mkVec2 ((-α) + (-β)) ((-α) - (-β)) := by
    congr 1 <;> ring
  have hr4 : mkVec2 (α - β) (α + β) = mkVec2 (α + (-β)) (α - (-β)) := by congr 1; ring
  have hr5 : mkVec2 (α - β) (-(α + β)) = mkVec2 ((-β) + α) ((-β) - α) := by congr 1 <;> ring
  have hr6 : mkVec2 (-(α - β)) (α + β) = mkVec2 (β + (-α)) (β - (-α)) := by congr 1 <;> ring
  have hr7 : mkVec2 (-(α - β)) (-(α + β)) = mkVec2 ((-α) + β) ((-α) - β) := by congr 1 <;> ring
  rw [hr1, hr2, hr3, hr4, hr5, hr6, hr7,
    coeff_sp4EightRootSeries_at_neg α β hα hβ n,
    coeff_sp4EightRootSeries_at_neg β α hβ hα n,
    coeff_sp4EightRootSeries_at_neg (-β) (-α) (by simpa using hβ) (by simpa using hα) n,
    coeff_sp4EightRootSeries_at_neg (-α) (-β) (by simpa using hα) (by simpa using hβ) n,
    coeff_sp4EightRootSeries_at_neg α (-β) hα (by simpa using hβ) n,
    coeff_sp4EightRootSeries_at_neg (-β) α (by simpa using hβ) hα n,
    coeff_sp4EightRootSeries_at_neg β (-α) hβ (by simpa using hα) n,
    coeff_sp4EightRootSeries_at_neg (-α) β (by simpa using hα) hβ n]
  simp only [psSumInt2, PowerSeries.coeff_mk, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  have heq : ∀ x y : ℤ,
      fTermSeries x y β α = fTermSeries x (-y) α β ∧
      fTermSeries x y (-β) (-α) = fTermSeries (-x) y α β ∧
      fTermSeries x y (-α) (-β) = fTermSeries (-x) (-y) α β ∧
      fTermSeries x y α (-β) = fTermSeries y x α β ∧
      fTermSeries x y (-β) α = fTermSeries (-y) x α β ∧
      fTermSeries x y β (-α) = fTermSeries y (-x) α β ∧
      fTermSeries x y (-α) β = fTermSeries (-y) (-x) α β := by
    intro x y
    unfold fTermSeries
    have hn1 : (x - y + α).natAbs = (x + -y + α).natAbs := rfl
    have hn2 : (x + y + β).natAbs = (x - -y + β).natAbs := by congr 1; ring
    have hn3 : (x + y + -β).natAbs = (-x - y + β).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    have hn4 : (x - y + -α).natAbs = (-x + y + α).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    have hn5 : (x + y + -α).natAbs = (-x + -y + α).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    have hn6 : (x - y + -β).natAbs = (-x - -y + β).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    have hn7 : (x + y + α).natAbs = (y + x + α).natAbs := by congr 1; ring
    have hn8 : (x - y + -β).natAbs = (y - x + β).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    have hn9 : (x + y + -β).natAbs = (-y - x + β).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    have hn10 : (x - y + α).natAbs = (-y + x + α).natAbs := by congr 1; ring
    have hn11 : (x + y + β).natAbs = (y - -x + β).natAbs := by congr 1; ring
    have hn12 : (x - y + -α).natAbs = (y + -x + α).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    have hn13 : (x + y + -α).natAbs = (-y + -x + α).natAbs := by
      rw [← Int.natAbs_neg]; congr 1; ring
    have hn14 : (x - y + β).natAbs = (-y - -x + β).natAbs := by congr 1; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [Int.natAbs_neg, hn1, hn2]; ring
    · rw [Int.natAbs_neg, hn3, hn4]; ring
    · rw [Int.natAbs_neg, Int.natAbs_neg, hn5, hn6]
    · rw [hn7, hn8]; ring
    · rw [Int.natAbs_neg, hn9, hn10]; ring
    · rw [Int.natAbs_neg, hn11, hn12]; ring
    · rw [Int.natAbs_neg, Int.natAbs_neg, hn13, hn14]; ring
  rcases heq a b with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  simp only [map_add, h1, h2, h3, h4, h5, h6, h7]
  ring

/-- 7-orbit cleared polynomial kernel `W_raw(x, y)` before `D₄`-symmetrization. -/
private def wRawPoly (x y : ℤ) : PowerSeries ℚ :=
  rootPairPoly x.natAbs * rootPairPoly y.natAbs *
    (rootPairPoly (x + y).natAbs * rootPairPoly (x - y).natAbs -
     rootPairPoly (x + y + 1).natAbs * rootPairPoly (x - y + 1).natAbs -
     rootPairPoly (x + y + 2).natAbs * rootPairPoly (x - y + 2).natAbs +
     rootPairPoly (x + y + 3).natAbs * rootPairPoly (x - y + 1).natAbs -
     rootPairPoly (x + y + 1).natAbs * rootPairPoly (x - y).natAbs +
     2 * (rootPairPoly (x + y + 2).natAbs * rootPairPoly (x - y + 1).natAbs) -
     rootPairPoly (x + y + 3).natAbs * rootPairPoly (x - y).natAbs)

/-- `D₄`-symmetrized cleared polynomial kernel `W̃(a, b)` on `ℤ²`. -/
private def wTildePoly (a b : ℤ) : PowerSeries ℚ :=
  wRawPoly a b + wRawPoly a (-b) + wRawPoly (-a) b + wRawPoly (-a) (-b) +
  wRawPoly b a + wRawPoly b (-a) + wRawPoly (-b) a + wRawPoly (-b) (-a)

private lemma wTildePoly_neg_left (a b : ℤ) : wTildePoly (-a) b = wTildePoly a b := by
  unfold wTildePoly; simp only [neg_neg]; abel

private lemma wTildePoly_neg_right (a b : ℤ) : wTildePoly a (-b) = wTildePoly a b := by
  unfold wTildePoly; simp only [neg_neg]; abel

private lemma wTildePoly_swap (a b : ℤ) : wTildePoly b a = wTildePoly a b := by
  unfold wTildePoly; abel

private lemma coeff_prod_eq_zero_of_lt {A B : PowerSeries ℚ} {mA mB n : ℕ}
    (hA : ∀ k < mA, PowerSeries.coeff k A = 0)
    (hB : ∀ k < mB, PowerSeries.coeff k B = 0)
    (hn : n < mA + mB) :
    PowerSeries.coeff n (A * B) = 0 := by
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : p.1 < mA
  · rw [hA p.1 h1, zero_mul]
  · rw [hB p.2 (by omega), mul_zero]

private lemma coeff_wRawPoly_eq_zero_of_lt {x y : ℤ} {n : ℕ}
    (hn : n < x.natAbs + y.natAbs) :
    PowerSeries.coeff n (wRawPoly x y) = 0 := by
  unfold wRawPoly
  refine coeff_prod_eq_zero_of_lt (mA := x.natAbs + y.natAbs) (mB := 0) ?_ ?_ (by omega)
  · intro k hk
    exact coeff_prod_eq_zero_of_lt
      (fun _ h => coeff_rootPairPoly_eq_zero_of_lt h)
      (fun _ h => coeff_rootPairPoly_eq_zero_of_lt h) hk
  · intro k hk; omega

private lemma coeff_wTildePoly_eq_zero_of_lt {a b : ℤ} {n : ℕ}
    (hn : n < a.natAbs + b.natAbs) :
    PowerSeries.coeff n (wTildePoly a b) = 0 := by
  have hw : ∀ x y : ℤ, x.natAbs + y.natAbs = a.natAbs + b.natAbs →
      PowerSeries.coeff n (wRawPoly x y) = 0 :=
    fun _ _ h => coeff_wRawPoly_eq_zero_of_lt (h ▸ hn)
  unfold wTildePoly
  simp only [map_add]
  rw [hw a b rfl, hw a (-b) (by simp), hw (-a) b (by simp), hw (-a) (-b) (by simp),
    hw b a (Nat.add_comm _ _), hw b (-a) (by simp [Nat.add_comm]),
    hw (-b) a (by simp [Nat.add_comm]), hw (-b) (-a) (by simp [Nat.add_comm])]
  ring

private lemma one_sub_X_sq_pow12_mul_J2Series :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 12 * J2Series =
      psSumInt2 (fun ab => wTildePoly ab.1 ab.2) := by
  let fRaw : ℤ → ℤ → PowerSeries ℚ := fun x y =>
    fTermSeries x y 0 0 - fTermSeries x y 1 1 - fTermSeries x y 2 2 +
      fTermSeries x y 3 1 - fTermSeries x y 1 0 + 2 * fTermSeries x y 2 1 -
      fTermSeries x y 3 0
  let fTilde : ℤ × ℤ → PowerSeries ℚ := fun ab =>
    fRaw ab.1 ab.2 + fRaw ab.1 (-ab.2) + fRaw (-ab.1) ab.2 + fRaw (-ab.1) (-ab.2) +
    fRaw ab.2 ab.1 + fRaw ab.2 (-ab.1) + fRaw (-ab.2) ab.1 + fRaw (-ab.2) (-ab.1)
  have hJ2 : J2Series = psSumInt2 fTilde := by
    ext n
    simp only [J2Series, PowerSeries.coeff_mk]
    rw [intToQPoly_symplecticKernel_two_eq_d4Orbits]
    simp only [sub_mul, add_mul, ctQ_sub, ctQ_add]
    have h2m : ctQ (2 * d4OrbitQ 3 1 * PowerSeries.coeff n sp4EightRootSeries) =
        2 * ctQ (d4OrbitQ 3 1 * PowerSeries.coeff n sp4EightRootSeries) := by
      have h2a : (2 : LPolyQ 2) * d4OrbitQ 3 1 * PowerSeries.coeff n sp4EightRootSeries =
          algebraMap ℚ (LPolyQ 2) 2 * (d4OrbitQ 3 1 * PowerSeries.coeff n sp4EightRootSeries) := by
        rw [map_ofNat]; ring
      rw [h2a, ctQ_algebraMap_mul]
    rw [h2m,
      show d4OrbitQ 0 0 = d4OrbitQ (0 + 0) (0 - 0) by rfl,
      show d4OrbitQ 2 0 = d4OrbitQ (1 + 1) (1 - 1) by rfl,
      show d4OrbitQ 4 0 = d4OrbitQ (2 + 2) (2 - 2) by rfl,
      show d4OrbitQ 4 2 = d4OrbitQ (3 + 1) (3 - 1) by rfl,
      show d4OrbitQ 1 1 = d4OrbitQ (1 + 0) (1 - 0) by rfl,
      show d4OrbitQ 3 1 = d4OrbitQ (2 + 1) (2 - 1) by rfl,
      show d4OrbitQ 3 3 = d4OrbitQ (3 + 0) (3 - 0) by rfl]
    repeat rw [ctQ_d4OrbitQ_mul_sp4EightRootSeries _ _ (by decide) (by decide) n]
    simp only [psSumInt2, PowerSeries.coeff_mk]
    rw [Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.mul_sum]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro b _
    have h2c : ∀ S : PowerSeries ℚ, PowerSeries.coeff n (2 * S) = 2 * PowerSeries.coeff n S := by
      intro S
      have : (2 : PowerSeries ℚ) * S = (2 : ℚ) • S := by rw [Algebra.smul_def, map_ofNat]
      rw [this, PowerSeries.coeff_smul, smul_eq_mul]
    dsimp [fTilde, fRaw]
    simp only [map_add, map_sub, h2c]
    ring
  have hfTerm_van : ∀ (x y α β : ℤ) (n : ℕ), n < x.natAbs + y.natAbs →
      PowerSeries.coeff n (fTermSeries x y α β) = 0 := by
    intro x y α β n hn
    unfold fTermSeries
    refine coeff_prod_eq_zero_of_lt (mA := x.natAbs + y.natAbs) (mB := 0) ?_ ?_ (by omega)
    · intro k hk
      exact coeff_prod_eq_zero_of_lt
        (fun _ h => coeff_rootPairSeries_eq_zero_of_lt h)
        (fun _ h => coeff_rootPairSeries_eq_zero_of_lt h) hk
    · intro k hk; omega
  have hfTilde_van : ∀ (a b : ℤ) (n : ℕ), (n < a.natAbs ∨ n < b.natAbs) →
      PowerSeries.coeff n (fTilde (a, b)) = 0 := by
    intro a b n h
    have hab : n < a.natAbs + b.natAbs := by omega
    have hfRaw_van : ∀ (x y : ℤ), n < x.natAbs + y.natAbs →
        PowerSeries.coeff n (fRaw x y) = 0 := by
      intro x y hxy
      dsimp [fRaw]
      have h2c : ∀ S : PowerSeries ℚ, PowerSeries.coeff n (2 * S) = 2 * PowerSeries.coeff n S := by
        intro S
        have : (2 : PowerSeries ℚ) * S = (2 : ℚ) • S := by rw [Algebra.smul_def, map_ofNat]
        rw [this, PowerSeries.coeff_smul, smul_eq_mul]
      simp only [map_sub, map_add, h2c, hfTerm_van x y _ _ n hxy]
      ring
    dsimp [fTilde]
    simp only [map_add]
    rw [hfRaw_van a b hab, hfRaw_van a (-b) (by simpa using hab),
      hfRaw_van (-a) b (by simpa using hab), hfRaw_van (-a) (-b) (by simpa using hab),
      hfRaw_van b a (by simpa [Nat.add_comm] using hab),
      hfRaw_van b (-a) (by simpa [Nat.add_comm] using hab),
      hfRaw_van (-b) a (by simpa [Nat.add_comm] using hab),
      hfRaw_van (-b) (-a) (by simpa [Nat.add_comm] using hab)]
    ring
  rw [hJ2, mul_psSumInt2 _ hfTilde_van]
  congr 1
  ext ⟨a, b⟩
  have hclear_fTerm : ∀ x y α β : ℤ,
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 12 * fTermSeries x y α β =
        rootPairPoly x.natAbs * rootPairPoly y.natAbs *
          (rootPairPoly (x + y + α).natAbs * rootPairPoly (x - y + β).natAbs) := by
    intro x y α β
    unfold fTermSeries
    set U3 : PowerSeries ℚ := (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 3
    calc
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 12 *
          (rootPairSeries x.natAbs * rootPairSeries y.natAbs *
            (rootPairSeries (x + y + α).natAbs * rootPairSeries (x - y + β).natAbs))
        = (U3 * rootPairSeries x.natAbs) * (U3 * rootPairSeries y.natAbs) *
            ((U3 * rootPairSeries (x + y + α).natAbs) *
             (U3 * rootPairSeries (x - y + β).natAbs)) := by
            dsimp [U3]; ring
      _ = rootPairPoly x.natAbs * rootPairPoly y.natAbs *
            (rootPairPoly (x + y + α).natAbs * rootPairPoly (x - y + β).natAbs) := by
            simp only [U3, one_sub_X_sq_cube_mul_rootPairSeries]
  have hclear_fRaw : ∀ x y : ℤ,
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 12 * fRaw x y = wRawPoly x y := by
    intro x y
    dsimp [fRaw, wRawPoly]
    have hexp :
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 12 *
          (fTermSeries x y 0 0 - fTermSeries x y 1 1 - fTermSeries x y 2 2 +
            fTermSeries x y 3 1 - fTermSeries x y 1 0 + 2 * fTermSeries x y 2 1 -
            fTermSeries x y 3 0) =
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 12 * fTermSeries x y 0 0 -
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 12 * fTermSeries x y 1 1 -
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 12 * fTermSeries x y 2 2 +
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 12 * fTermSeries x y 3 1 -
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 12 * fTermSeries x y 1 0 +
        2 * ((1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 12 * fTermSeries x y 2 1) -
        (1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 12 * fTermSeries x y 3 0 := by
      ring
    rw [hexp]
    simp only [hclear_fTerm, add_zero]
    ring
  dsimp [fTilde, wTildePoly]
  simp only [mul_add, hclear_fRaw]

private lemma sum_Icc_symm_int (g : ℤ → ℚ) (hg : ∀ x : ℤ, g (-x) = g x) :
    ∀ M : ℕ,
      (∑ x ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), g x) =
        g 0 + 2 * ∑ k ∈ Finset.Icc 1 M, g (k : ℤ)
  | 0 => by simp
  | m + 1 => by
    have hsplit1 :
        Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ))
            (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : -((m + 1 : ℕ) : ℤ) ∉
        insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    have hsplit2 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot3 : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hsplit1, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      sum_Icc_symm_int g hg m, hg, hsplit2, Finset.sum_insert hnot3]
    ring

private lemma sum_box_d4_symm (φ : ℤ → ℤ → ℚ)
    (hneg1 : ∀ a b : ℤ, φ (-a) b = φ a b)
    (hneg2 : ∀ a b : ℤ, φ a (-b) = φ a b)
    (hswap : ∀ a b : ℤ, φ b a = φ a b) :
    ∀ M : ℕ,
      (∑ a ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        ∑ b ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), φ a b) =
      φ 0 0 +
        4 * (∑ a ∈ Finset.Icc 1 M, φ (a : ℤ) 0) +
        4 * (∑ a ∈ Finset.Icc 1 M, φ (a : ℤ) (a : ℤ)) +
        8 * (∑ a ∈ Finset.Icc 1 M, ∑ b ∈ Finset.Icc 1 (a - 1), φ (a : ℤ) (b : ℤ))
  | 0 => by simp
  | m + 1 => by
    have hsplit1 :
        Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
          insert (-((m + 1 : ℕ) : ℤ))
            (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot1 : -((m + 1 : ℕ) : ℤ) ∉
        insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hnot2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]; omega
    rw [hsplit1, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have hin : ∀ a : ℤ,
        (∑ b ∈ insert (-((m + 1 : ℕ) : ℤ))
          (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))), φ a b) =
        (∑ b ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), φ a b) + 2 * φ a ((m + 1 : ℕ) : ℤ) := by
      intro a
      rw [Finset.sum_insert hnot1, Finset.sum_insert hnot2, hneg2]
      ring
    simp_rw [hin]
    have hout_m :
        (∑ b ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), φ (-((m + 1 : ℕ) : ℤ)) b) =
          ∑ b ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), φ ((m + 1 : ℕ) : ℤ) b := by
      apply Finset.sum_congr rfl
      intro b _; exact hneg1 _ b
    rw [hout_m, hneg1 ((m + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ)]
    rw [Finset.sum_add_distrib, sum_box_d4_symm φ hneg1 hneg2 hswap m, ← Finset.mul_sum]
    have hrow : (∑ a ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), φ a ((m + 1 : ℕ) : ℤ)) =
        φ ((m + 1 : ℕ) : ℤ) 0 + 2 * ∑ b ∈ Finset.Icc 1 m, φ ((m + 1 : ℕ) : ℤ) (b : ℤ) := by
      have hsw : ∀ a : ℤ, φ a ((m + 1 : ℕ) : ℤ) = φ ((m + 1 : ℕ) : ℤ) a :=
        fun a => hswap ((m + 1 : ℕ) : ℤ) a
      simp_rw [hsw]
      exact sum_Icc_symm_int (fun b => φ ((m + 1 : ℕ) : ℤ) b)
        (fun b => hneg2 _ b) m
    have hcol : (∑ b ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), φ ((m + 1 : ℕ) : ℤ) b) =
        φ ((m + 1 : ℕ) : ℤ) 0 + 2 * ∑ b ∈ Finset.Icc 1 m, φ ((m + 1 : ℕ) : ℤ) (b : ℤ) :=
      sum_Icc_symm_int (fun b => φ ((m + 1 : ℕ) : ℤ) b) (fun b => hneg2 _ b) m
    rw [hrow, hcol]
    have hsplit_m : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot_m : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    rw [hsplit_m, Finset.sum_insert hnot_m, Finset.sum_insert hnot_m,
      Finset.sum_insert hnot_m]
    simp only [Nat.add_sub_cancel]
    ring

private lemma wedge_split_rays_cone (φ : ℤ → ℤ → ℚ) :
    ∀ K : ℕ,
      φ 0 0 +
        4 * (∑ a ∈ Finset.Icc 1 (K + 3), φ (a : ℤ) 0) +
        4 * (∑ a ∈ Finset.Icc 1 (K + 3), φ (a : ℤ) (a : ℤ)) +
        8 * (∑ a ∈ Finset.Icc 1 (K + 3), ∑ b ∈ Finset.Icc 1 (a - 1), φ (a : ℤ) (b : ℤ)) =
      (φ 0 0 + 4 * φ 1 0 + 4 * φ 1 1 + 4 * φ 2 0 + 8 * φ 2 1 + 4 * φ 2 2) +
        4 * (∑ u ∈ Finset.range (K + 1), φ ((3 + u : ℕ) : ℤ) 0) +
        4 * (∑ u ∈ Finset.range (K + 1), φ ((3 + u : ℕ) : ℤ) ((3 + u : ℕ) : ℤ)) +
        8 * (∑ u ∈ Finset.range (K + 1), φ ((3 + u : ℕ) : ℤ) ((2 + u : ℕ) : ℤ)) +
        8 * (∑ u ∈ Finset.range (K + 1), φ ((3 + u : ℕ) : ℤ) ((1 + u : ℕ) : ℤ)) +
        8 * (∑ w ∈ Finset.range K,
              ∑ u ∈ Finset.range (w + 1),
                φ ((4 + u + (w - u) : ℕ) : ℤ) ((1 + u : ℕ) : ℤ))
  | 0 => by
    have h13 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
    have h12 : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
    rw [Nat.zero_add, h13]
    simp [h12]
    ring
  | K + 1 => by
    have hsplit : Finset.Icc 1 (K + 1 + 3) = insert (K + 4) (Finset.Icc 1 (K + 3)) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : K + 4 ∉ Finset.Icc 1 (K + 3) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot, Finset.sum_insert hnot, Finset.sum_insert hnot]
    have hprev := wedge_split_rays_cone φ K
    have hb_split :
        Finset.Icc 1 (K + 4 - 1) =
          insert (K + 3) (insert (K + 2) (Finset.Icc 1 (K + 1))) := by
      ext b; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hb_not1 : K + 3 ∉ insert (K + 2) (Finset.Icc 1 (K + 1)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hb_not2 : K + 2 ∉ Finset.Icc 1 (K + 1) := by simp only [Finset.mem_Icc]; omega
    rw [hb_split, Finset.sum_insert hb_not1, Finset.sum_insert hb_not2]
    have hcone_row :
        (∑ b ∈ Finset.Icc 1 (K + 1), φ ((K + 4 : ℕ) : ℤ) (b : ℤ)) =
          ∑ u ∈ Finset.range (K + 1), φ ((4 + u + (K - u) : ℕ) : ℤ) ((1 + u : ℕ) : ℤ) := by
      refine Finset.sum_bij (fun b _ => b - 1) ?_ ?_ ?_ ?_
      · intro b hb; rw [Finset.mem_Icc] at hb; rw [Finset.mem_range]; omega
      · intro b1 hb1 b2 hb2 h; rw [Finset.mem_Icc] at hb1 hb2; omega
      · intro u hu; rw [Finset.mem_range] at hu
        exact ⟨1 + u, Finset.mem_Icc.mpr (by omega), by omega⟩
      · intro b hb; rw [Finset.mem_Icc] at hb
        have h1 : 4 + (b - 1) + (K - (b - 1)) = K + 4 := by omega
        have h2 : 1 + (b - 1) = b := by omega
        rw [h1, h2]
    rw [hcone_row, Finset.sum_range_succ (fun u => φ ((3 + u : ℕ) : ℤ) 0) (K + 1),
      Finset.sum_range_succ (fun u => φ ((3 + u : ℕ) : ℤ) ((3 + u : ℕ) : ℤ)) (K + 1),
      Finset.sum_range_succ (fun u => φ ((3 + u : ℕ) : ℤ) ((2 + u : ℕ) : ℤ)) (K + 1),
      Finset.sum_range_succ (fun u => φ ((3 + u : ℕ) : ℤ) ((1 + u : ℕ) : ℤ)) (K + 1),
      Finset.sum_range_succ
        (fun w => ∑ u ∈ Finset.range (w + 1),
          φ ((4 + u + (w - u) : ℕ) : ℤ) ((1 + u : ℕ) : ℤ)) K]
    have ha1 : 3 + (K + 1) = K + 4 := by omega
    have ha2 : 2 + (K + 1) = K + 3 := by omega
    have ha3 : 1 + (K + 1) = K + 2 := by omega
    rw [ha1, ha2, ha3]
    linarith

private lemma psSumInt2_wTildePoly_eq_wedge :
    psSumInt2 (fun ab => wTildePoly ab.1 ab.2) =
      (wTildePoly 0 0 + (4 : ℚ) • wTildePoly 1 0 + (4 : ℚ) • wTildePoly 1 1 +
        (4 : ℚ) • wTildePoly 2 0 + (8 : ℚ) • wTildePoly 2 1 + (4 : ℚ) • wTildePoly 2 2) +
      (4 : ℚ) • psSumNat (fun u => wTildePoly ((3 + u : ℕ) : ℤ) 0) +
      psSumNat (fun u =>
        (4 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) ((3 + u : ℕ) : ℤ) +
        (8 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) ((2 + u : ℕ) : ℤ) +
        (8 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) ((1 + u : ℕ) : ℤ)) +
      (8 : ℚ) • psSumNat2 (fun uv =>
        wTildePoly ((4 + uv.1 + uv.2 : ℕ) : ℤ) ((1 + uv.1 : ℕ) : ℤ)) := by
  ext n
  have hvan_int : ∀ (a b : ℤ) (m : ℕ), (m < a.natAbs ∨ m < b.natAbs) →
      PowerSeries.coeff m (wTildePoly a b) = 0 := by
    intro a b m h
    exact coeff_wTildePoly_eq_zero_of_lt (by omega)
  rw [coeff_psSumInt2_eq_box hvan_int n (n + 1 + 3) (by omega)]
  let φ : ℤ → ℤ → ℚ := fun a b => PowerSeries.coeff n (wTildePoly a b)
  change (∑ a ∈ Finset.Icc (-((n + 1 + 3 : ℕ) : ℤ)) ((n + 1 + 3 : ℕ) : ℤ),
    ∑ b ∈ Finset.Icc (-((n + 1 + 3 : ℕ) : ℤ)) ((n + 1 + 3 : ℕ) : ℤ), φ a b) = _
  rw [sum_box_d4_symm φ
    (fun a b => congrArg (PowerSeries.coeff n) (wTildePoly_neg_left a b))
    (fun a b => congrArg (PowerSeries.coeff n) (wTildePoly_neg_right a b))
    (fun a b => congrArg (PowerSeries.coeff n) (wTildePoly_swap a b))
    (n + 1 + 3),
    wedge_split_rays_cone φ (n + 1)]
  have hr1_eq : (∑ u ∈ Finset.range (n + 1 + 1), φ ((3 + u : ℕ) : ℤ) 0) =
      ∑ u ∈ Finset.range (n + 1), φ ((3 + u : ℕ) : ℤ) 0 := by
    rw [Finset.sum_range_succ]
    have hz : φ ((3 + (n + 1) : ℕ) : ℤ) 0 = 0 :=
      coeff_wTildePoly_eq_zero_of_lt (by simp; omega)
    rw [hz, add_zero]
  have hr2_eq : (∑ u ∈ Finset.range (n + 1 + 1), φ ((3 + u : ℕ) : ℤ) ((3 + u : ℕ) : ℤ)) =
      ∑ u ∈ Finset.range (n + 1), φ ((3 + u : ℕ) : ℤ) ((3 + u : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ]
    have hz : φ ((3 + (n + 1) : ℕ) : ℤ) ((3 + (n + 1) : ℕ) : ℤ) = 0 :=
      coeff_wTildePoly_eq_zero_of_lt (by simp; omega)
    rw [hz, add_zero]
  have hr3_eq : (∑ u ∈ Finset.range (n + 1 + 1), φ ((3 + u : ℕ) : ℤ) ((2 + u : ℕ) : ℤ)) =
      ∑ u ∈ Finset.range (n + 1), φ ((3 + u : ℕ) : ℤ) ((2 + u : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ]
    have hz : φ ((3 + (n + 1) : ℕ) : ℤ) ((2 + (n + 1) : ℕ) : ℤ) = 0 :=
      coeff_wTildePoly_eq_zero_of_lt (by simp; omega)
    rw [hz, add_zero]
  have hr4_eq : (∑ u ∈ Finset.range (n + 1 + 1), φ ((3 + u : ℕ) : ℤ) ((1 + u : ℕ) : ℤ)) =
      ∑ u ∈ Finset.range (n + 1), φ ((3 + u : ℕ) : ℤ) ((1 + u : ℕ) : ℤ) := by
    rw [Finset.sum_range_succ]
    have hz : φ ((3 + (n + 1) : ℕ) : ℤ) ((1 + (n + 1) : ℕ) : ℤ) = 0 :=
      coeff_wTildePoly_eq_zero_of_lt (by simp; omega)
    rw [hz, add_zero]
  have hcone_eq :
      (∑ w ∈ Finset.range (n + 1),
        ∑ u ∈ Finset.range (w + 1),
          φ ((4 + u + (w - u) : ℕ) : ℤ) ((1 + u : ℕ) : ℤ)) =
      ∑ u ∈ Finset.range (n + 1),
        ∑ v ∈ Finset.range (n + 1),
          φ ((4 + u + v : ℕ) : ℤ) ((1 + u : ℕ) : ℤ) := by
    let S_tri := ((Finset.range (n + 1)).product (Finset.range (n + 1))).filter
      (fun uv => uv.1 + uv.2 ≤ n)
    have htri1 :
        (∑ w ∈ Finset.range (n + 1),
          ∑ u ∈ Finset.range (w + 1),
            φ ((4 + u + (w - u) : ℕ) : ℤ) ((1 + u : ℕ) : ℤ)) =
        ∑ uv ∈ S_tri, φ ((4 + uv.1 + uv.2 : ℕ) : ℤ) ((1 + uv.1 : ℕ) : ℤ) := by
      rw [Finset.sum_sigma']
      refine Finset.sum_bij (fun p _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_range] at hp
        simp only [S_tri, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
          Finset.mem_range]
        omega
      · intro p1 hp1 p2 hp2 heq
        rcases p1 with ⟨w1, u1⟩
        rcases p2 with ⟨w2, u2⟩
        simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
        simp only [Prod.mk.injEq] at heq
        have hw_eq : w1 = w2 := by omega
        have hu_eq : u1 = u2 := by omega
        subst hw_eq hu_eq
        rfl
      · intro uv huv
        simp only [S_tri, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
          Finset.mem_range] at huv
        refine ⟨⟨uv.1 + uv.2, uv.1⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_range]; omega
        · rcases uv with ⟨u, v⟩
          ext <;> simp
      · intro _ _; rfl
    have htri2 :
        (∑ uv ∈ S_tri, φ ((4 + uv.1 + uv.2 : ℕ) : ℤ) ((1 + uv.1 : ℕ) : ℤ)) =
        ∑ u ∈ Finset.range (n + 1),
          ∑ v ∈ Finset.range (n + 1),
            φ ((4 + u + v : ℕ) : ℤ) ((1 + u : ℕ) : ℤ) := by
      rw [← Finset.sum_product']
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro uv huv hnot
      simp only [Finset.mem_filter] at hnot
      have hgt : n < uv.1 + uv.2 := by
        by_contra hle; exact hnot ⟨huv, by omega⟩
      exact coeff_wTildePoly_eq_zero_of_lt (by simp; omega)
    exact htri1.trans htri2
  rw [hr1_eq, hr2_eq, hr3_eq, hr4_eq, hcone_eq]
  simp only [psSumNat, psSumNat2, map_add, PowerSeries.coeff_smul, PowerSeries.coeff_mk,
    smul_eq_mul, Finset.sum_add_distrib, Finset.mul_sum, φ]
  ring

/-- Linear-shift helper `linG s d = X^d ((s + d + 1) - (s + d - 1) X²)` for factoring `rootPairPoly`. -/
private def linG (s : PowerSeries ℚ) (d : ℕ) : PowerSeries ℚ :=
  (PowerSeries.X : PowerSeries ℚ) ^ d *
    ((s + (d : PowerSeries ℚ) + 1) -
      (s + (d : PowerSeries ℚ) - 1) * (PowerSeries.X : PowerSeries ℚ) ^ 2)

private lemma rootPairPoly_eq_X_pow_mul_linG (sh d : ℕ) :
    rootPairPoly (sh + d) =
      (PowerSeries.X : PowerSeries ℚ) ^ sh * linG (sh : PowerSeries ℚ) d := by
  unfold rootPairPoly linG
  have h1 : ((sh + d + 1 : ℕ) : PowerSeries ℚ) =
      (sh : PowerSeries ℚ) + (d : PowerSeries ℚ) + 1 := by
    push_cast; ring
  have h2 : ((sh + d : ℕ) : PowerSeries ℚ) - 1 =
      (sh : PowerSeries ℚ) + (d : PowerSeries ℚ) - 1 := by
    push_cast; ring
  rw [h1, h2, show sh + d + 2 = sh + (d + 2) by omega,
    pow_add (PowerSeries.X : PowerSeries ℚ) sh (d + 2),
    pow_add (PowerSeries.X : PowerSeries ℚ) sh d,
    pow_add (PowerSeries.X : PowerSeries ℚ) d 2]
  ring

private lemma rootPairPoly_zero_add (d : ℕ) :
    rootPairPoly d = linG 0 d := by
  simpa using rootPairPoly_eq_X_pow_mul_linG 0 d

private lemma rootPairPoly_natAbs_pos {z : ℤ} {sh d : ℕ} (h : z = ((sh + d : ℕ) : ℤ)) :
    rootPairPoly z.natAbs =
      (PowerSeries.X : PowerSeries ℚ) ^ sh * linG (sh : PowerSeries ℚ) d := by
  rw [h, Int.natAbs_natCast]
  exact rootPairPoly_eq_X_pow_mul_linG sh d

private lemma rootPairPoly_natAbs_neg {z : ℤ} {sh d : ℕ} (h : z = -((sh + d : ℕ) : ℤ)) :
    rootPairPoly z.natAbs =
      (PowerSeries.X : PowerSeries ℚ) ^ sh * linG (sh : PowerSeries ℚ) d := by
  rw [h, Int.natAbs_neg, Int.natAbs_natCast]
  exact rootPairPoly_eq_X_pow_mul_linG sh d

private lemma wRawPoly_eval_linear {tot sh1 sh2 d1 d2 : ℕ} {x y : ℤ}
    {sh_p0 d_p0 sh_p1 d_p1 sh_p2 d_p2 sh_p3 d_p3 : ℕ}
    {sh_m0 d_m0 sh_m1 d_m1 sh_m2 d_m2 : ℕ}
    (hx : rootPairPoly x.natAbs =
      (PowerSeries.X : PowerSeries ℚ) ^ sh1 * linG (sh1 : PowerSeries ℚ) d1)
    (hy : rootPairPoly y.natAbs =
      (PowerSeries.X : PowerSeries ℚ) ^ sh2 * linG (sh2 : PowerSeries ℚ) d2)
    (hp0 : rootPairPoly (x + y).natAbs =
      (PowerSeries.X : PowerSeries ℚ) ^ sh_p0 * linG (sh_p0 : PowerSeries ℚ) d_p0)
    (hp1 : rootPairPoly (x + y + 1).natAbs =
      (PowerSeries.X : PowerSeries ℚ) ^ sh_p1 * linG (sh_p1 : PowerSeries ℚ) d_p1)
    (hp2 : rootPairPoly (x + y + 2).natAbs =
      (PowerSeries.X : PowerSeries ℚ) ^ sh_p2 * linG (sh_p2 : PowerSeries ℚ) d_p2)
    (hp3 : rootPairPoly (x + y + 3).natAbs =
      (PowerSeries.X : PowerSeries ℚ) ^ sh_p3 * linG (sh_p3 : PowerSeries ℚ) d_p3)
    (hm0 : rootPairPoly (x - y).natAbs =
      (PowerSeries.X : PowerSeries ℚ) ^ sh_m0 * linG (sh_m0 : PowerSeries ℚ) d_m0)
    (hm1 : rootPairPoly (x - y + 1).natAbs =
      (PowerSeries.X : PowerSeries ℚ) ^ sh_m1 * linG (sh_m1 : PowerSeries ℚ) d_m1)
    (hm2 : rootPairPoly (x - y + 2).natAbs =
      (PowerSeries.X : PowerSeries ℚ) ^ sh_m2 * linG (sh_m2 : PowerSeries ℚ) d_m2)
    (ht00 : sh1 + sh2 + sh_p0 + sh_m0 = tot)
    (ht11 : sh1 + sh2 + sh_p1 + sh_m1 = tot)
    (ht22 : sh1 + sh2 + sh_p2 + sh_m2 = tot)
    (ht31 : sh1 + sh2 + sh_p3 + sh_m1 = tot)
    (ht10 : sh1 + sh2 + sh_p1 + sh_m0 = tot)
    (ht21 : sh1 + sh2 + sh_p2 + sh_m1 = tot)
    (ht30 : sh1 + sh2 + sh_p3 + sh_m0 = tot) :
    wRawPoly x y =
      (PowerSeries.X : PowerSeries ℚ) ^ tot *
        (linG (sh1 : PowerSeries ℚ) d1 * linG (sh2 : PowerSeries ℚ) d2 *
          (linG (sh_p0 : PowerSeries ℚ) d_p0 * linG (sh_m0 : PowerSeries ℚ) d_m0 -
           linG (sh_p1 : PowerSeries ℚ) d_p1 * linG (sh_m1 : PowerSeries ℚ) d_m1 -
           linG (sh_p2 : PowerSeries ℚ) d_p2 * linG (sh_m2 : PowerSeries ℚ) d_m2 +
           linG (sh_p3 : PowerSeries ℚ) d_p3 * linG (sh_m1 : PowerSeries ℚ) d_m1 -
           linG (sh_p1 : PowerSeries ℚ) d_p1 * linG (sh_m0 : PowerSeries ℚ) d_m0 +
           2 * (linG (sh_p2 : PowerSeries ℚ) d_p2 * linG (sh_m1 : PowerSeries ℚ) d_m1) -
           linG (sh_p3 : PowerSeries ℚ) d_p3 * linG (sh_m0 : PowerSeries ℚ) d_m0)) := by
  unfold wRawPoly
  rw [hx, hy, hp0, hp1, hp2, hp3, hm0, hm1, hm2]
  have hp : ∀ c d : ℕ, sh1 + sh2 + c + d = tot →
      (PowerSeries.X : PowerSeries ℚ) ^ sh1 *
        ((PowerSeries.X : PowerSeries ℚ) ^ sh2 *
          ((PowerSeries.X : PowerSeries ℚ) ^ c * (PowerSeries.X : PowerSeries ℚ) ^ d)) =
      (PowerSeries.X : PowerSeries ℚ) ^ tot := by
    intro c d h; rw [← h, pow_add, pow_add, pow_add]; ring
  calc
    ((PowerSeries.X : PowerSeries ℚ) ^ sh1 * linG (sh1 : PowerSeries ℚ) d1 *
      ((PowerSeries.X : PowerSeries ℚ) ^ sh2 * linG (sh2 : PowerSeries ℚ) d2)) * _
      = (linG (sh1 : PowerSeries ℚ) d1 * linG (sh2 : PowerSeries ℚ) d2) *
          (((PowerSeries.X : PowerSeries ℚ) ^ sh1 * ((PowerSeries.X : PowerSeries ℚ) ^ sh2 *
              ((PowerSeries.X : PowerSeries ℚ) ^ sh_p0 * (PowerSeries.X : PowerSeries ℚ) ^ sh_m0))) *
            (linG (sh_p0 : PowerSeries ℚ) d_p0 * linG (sh_m0 : PowerSeries ℚ) d_m0) -
           ((PowerSeries.X : PowerSeries ℚ) ^ sh1 * ((PowerSeries.X : PowerSeries ℚ) ^ sh2 *
              ((PowerSeries.X : PowerSeries ℚ) ^ sh_p1 * (PowerSeries.X : PowerSeries ℚ) ^ sh_m1))) *
            (linG (sh_p1 : PowerSeries ℚ) d_p1 * linG (sh_m1 : PowerSeries ℚ) d_m1) -
           ((PowerSeries.X : PowerSeries ℚ) ^ sh1 * ((PowerSeries.X : PowerSeries ℚ) ^ sh2 *
              ((PowerSeries.X : PowerSeries ℚ) ^ sh_p2 * (PowerSeries.X : PowerSeries ℚ) ^ sh_m2))) *
            (linG (sh_p2 : PowerSeries ℚ) d_p2 * linG (sh_m2 : PowerSeries ℚ) d_m2) +
           ((PowerSeries.X : PowerSeries ℚ) ^ sh1 * ((PowerSeries.X : PowerSeries ℚ) ^ sh2 *
              ((PowerSeries.X : PowerSeries ℚ) ^ sh_p3 * (PowerSeries.X : PowerSeries ℚ) ^ sh_m1))) *
            (linG (sh_p3 : PowerSeries ℚ) d_p3 * linG (sh_m1 : PowerSeries ℚ) d_m1) -
           ((PowerSeries.X : PowerSeries ℚ) ^ sh1 * ((PowerSeries.X : PowerSeries ℚ) ^ sh2 *
              ((PowerSeries.X : PowerSeries ℚ) ^ sh_p1 * (PowerSeries.X : PowerSeries ℚ) ^ sh_m0))) *
            (linG (sh_p1 : PowerSeries ℚ) d_p1 * linG (sh_m0 : PowerSeries ℚ) d_m0) +
           2 * (((PowerSeries.X : PowerSeries ℚ) ^ sh1 * ((PowerSeries.X : PowerSeries ℚ) ^ sh2 *
              ((PowerSeries.X : PowerSeries ℚ) ^ sh_p2 * (PowerSeries.X : PowerSeries ℚ) ^ sh_m1))) *
            (linG (sh_p2 : PowerSeries ℚ) d_p2 * linG (sh_m1 : PowerSeries ℚ) d_m1)) -
           ((PowerSeries.X : PowerSeries ℚ) ^ sh1 * ((PowerSeries.X : PowerSeries ℚ) ^ sh2 *
              ((PowerSeries.X : PowerSeries ℚ) ^ sh_p3 * (PowerSeries.X : PowerSeries ℚ) ^ sh_m0))) *
            (linG (sh_p3 : PowerSeries ℚ) d_p3 * linG (sh_m0 : PowerSeries ℚ) d_m0)) := by
          ring
    _ = _ := by
          rw [hp _ _ ht00, hp _ _ ht11, hp _ _ ht22, hp _ _ ht31, hp _ _ ht10, hp _ _ ht21,
            hp _ _ ht30]
          ring

private lemma wTildePoly_fin6_eval :
    let X : PowerSeries ℚ := PowerSeries.X
    wTildePoly 0 0 + (4 : ℚ) • wTildePoly 1 0 + (4 : ℚ) • wTildePoly 1 1 +
      (4 : ℚ) • wTildePoly 2 0 + (8 : ℚ) • wTildePoly 2 1 + (4 : ℚ) • wTildePoly 2 2 =
    (1 - X) ^ 5 * (1 + X) ^ 3 *
      (8 - 16 * X - 40 * X ^ 2 + 96 * X ^ 3 + 120 * X ^ 4 - 304 * X ^ 5 - 192 * X ^ 6 +
        336 * X ^ 7 + 224 * X ^ 8 - 128 * X ^ 9 - 104 * X ^ 10 + 16 * X ^ 11 + 16 * X ^ 12) := by
  intro X
  simp only [Algebra.smul_def, map_ofNat]
  unfold wTildePoly wRawPoly
  norm_num [rootPairPoly]
  dsimp [X]
  ring

private lemma wTildePoly_ray1_eval (u : ℕ) :
    let X : PowerSeries ℚ := PowerSeries.X
    (4 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) 0 =
      (X ^ 5 * (1 - X) ^ 8 * (1 + X) ^ 4 * (-32 - 16 * X ^ 2 + 16 * X ^ 4)) *
        ((u ^ 0 : ℕ) : PowerSeries ℚ) * X ^ (3 * u) +
      (X ^ 5 * (1 - X) ^ 9 * (1 + X) ^ 5 * (-8 - 8 * X ^ 2)) *
        ((u ^ 1 : ℕ) : PowerSeries ℚ) * X ^ (3 * u) := by
  intro X
  rw [Algebra.smul_def, map_ofNat]
  set a : ℤ := ((3 + u : ℕ) : ℤ)
  have h1 : wRawPoly a 0 = X ^ (3 * u) *
      (linG (u : PowerSeries ℚ) 3 * linG ((0 : ℕ) : PowerSeries ℚ) 0 *
        (linG (u : PowerSeries ℚ) 3 * linG (u : PowerSeries ℚ) 3 -
         linG (u : PowerSeries ℚ) 4 * linG (u : PowerSeries ℚ) 4 -
         linG (u : PowerSeries ℚ) 5 * linG (u : PowerSeries ℚ) 5 +
         linG (u : PowerSeries ℚ) 6 * linG (u : PowerSeries ℚ) 4 -
         linG (u : PowerSeries ℚ) 4 * linG (u : PowerSeries ℚ) 3 +
         2 * (linG (u : PowerSeries ℚ) 5 * linG (u : PowerSeries ℚ) 4) -
         linG (u : PowerSeries ℚ) 6 * linG (u : PowerSeries ℚ) 3)) := by
    apply wRawPoly_eval_linear
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega)) <;> omega
  have h2 : wRawPoly (-a) 0 = X ^ (3 * u) *
      (linG (u : PowerSeries ℚ) 3 * linG ((0 : ℕ) : PowerSeries ℚ) 0 *
        (linG (u : PowerSeries ℚ) 3 * linG (u : PowerSeries ℚ) 3 -
         linG (u : PowerSeries ℚ) 2 * linG (u : PowerSeries ℚ) 2 -
         linG (u : PowerSeries ℚ) 1 * linG (u : PowerSeries ℚ) 1 +
         linG (u : PowerSeries ℚ) 0 * linG (u : PowerSeries ℚ) 2 -
         linG (u : PowerSeries ℚ) 2 * linG (u : PowerSeries ℚ) 3 +
         2 * (linG (u : PowerSeries ℚ) 1 * linG (u : PowerSeries ℚ) 2) -
         linG (u : PowerSeries ℚ) 0 * linG (u : PowerSeries ℚ) 3)) := by
    apply wRawPoly_eval_linear
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega)) <;> omega
  have h3 : wRawPoly 0 a = X ^ (3 * u) *
      (linG ((0 : ℕ) : PowerSeries ℚ) 0 * linG (u : PowerSeries ℚ) 3 *
        (linG (u : PowerSeries ℚ) 3 * linG (u : PowerSeries ℚ) 3 -
         linG (u : PowerSeries ℚ) 4 * linG (u : PowerSeries ℚ) 2 -
         linG (u : PowerSeries ℚ) 5 * linG (u : PowerSeries ℚ) 1 +
         linG (u : PowerSeries ℚ) 6 * linG (u : PowerSeries ℚ) 2 -
         linG (u : PowerSeries ℚ) 4 * linG (u : PowerSeries ℚ) 3 +
         2 * (linG (u : PowerSeries ℚ) 5 * linG (u : PowerSeries ℚ) 2) -
         linG (u : PowerSeries ℚ) 6 * linG (u : PowerSeries ℚ) 3)) := by
    apply wRawPoly_eval_linear
      (rootPairPoly_natAbs_pos (by omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega)) <;> omega
  have h4 : wRawPoly 0 (-a) = X ^ (3 * u) *
      (linG ((0 : ℕ) : PowerSeries ℚ) 0 * linG (u : PowerSeries ℚ) 3 *
        (linG (u : PowerSeries ℚ) 3 * linG (u : PowerSeries ℚ) 3 -
         linG (u : PowerSeries ℚ) 2 * linG (u : PowerSeries ℚ) 4 -
         linG (u : PowerSeries ℚ) 1 * linG (u : PowerSeries ℚ) 5 +
         linG (u : PowerSeries ℚ) 0 * linG (u : PowerSeries ℚ) 4 -
         linG (u : PowerSeries ℚ) 2 * linG (u : PowerSeries ℚ) 3 +
         2 * (linG (u : PowerSeries ℚ) 1 * linG (u : PowerSeries ℚ) 4) -
         linG (u : PowerSeries ℚ) 0 * linG (u : PowerSeries ℚ) 3)) := by
    apply wRawPoly_eval_linear
      (rootPairPoly_natAbs_pos (by omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (by dsimp [a]; omega)) <;> omega
  unfold wTildePoly
  change (4 : PowerSeries ℚ) *
    (wRawPoly a 0 + wRawPoly a (-0) + wRawPoly (-a) 0 + wRawPoly (-a) (-0) +
     wRawPoly 0 a + wRawPoly 0 (-a) + wRawPoly (-0) a + wRawPoly (-0) (-a)) = _
  simp only [neg_zero, h1, h2, h3, h4, pow_zero, pow_one]
  unfold linG
  push_cast
  dsimp [X]
  ring

private lemma wTildePoly_ray_diag_offset_eval (u b0 d0 : ℕ) (hb0 : 1 ≤ b0) (hd0 : b0 + d0 = 3) :
    let X : PowerSeries ℚ := PowerSeries.X
    wTildePoly ((3 + u : ℕ) : ℤ) ((b0 + u : ℕ) : ℤ) =
      X ^ (4 * u) *
        (linG (u : PowerSeries ℚ) 3 * linG (u : PowerSeries ℚ) b0 *
          ((linG (2 * (u : PowerSeries ℚ)) (3 + b0) * linG 0 d0 -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 1) * linG 0 (d0 + 1) -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 2) * linG 0 (d0 + 2) +
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 3) * linG 0 (d0 + 1) -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 1) * linG 0 d0 +
            2 * (linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 2) * linG 0 (d0 + 1)) -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 3) * linG 0 d0) +
           (linG 0 d0 * linG (2 * (u : PowerSeries ℚ)) (3 + b0) -
            linG 0 (d0 + 1) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 1) -
            linG 0 (d0 + 2) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 2) +
            linG 0 (d0 + 3) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 1) -
            linG 0 (d0 + 1) * linG (2 * (u : PowerSeries ℚ)) (3 + b0) +
            2 * (linG 0 (d0 + 2) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 1)) -
            linG 0 (d0 + 3) * linG (2 * (u : PowerSeries ℚ)) (3 + b0)) +
           (linG 0 d0 * linG (2 * (u : PowerSeries ℚ)) (3 + b0) -
            linG 0 ((1 - (d0 : ℤ)).natAbs) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 1) -
            linG 0 ((2 - (d0 : ℤ)).natAbs) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 2) +
            linG 0 ((3 - (d0 : ℤ)).natAbs) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 1) -
            linG 0 ((1 - (d0 : ℤ)).natAbs) * linG (2 * (u : PowerSeries ℚ)) (3 + b0) +
            2 * (linG 0 ((2 - (d0 : ℤ)).natAbs) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 1)) -
            linG 0 ((3 - (d0 : ℤ)).natAbs) * linG (2 * (u : PowerSeries ℚ)) (3 + b0)) +
           (linG (2 * (u : PowerSeries ℚ)) (3 + b0) * linG 0 d0 -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 1) * linG 0 ((1 - (d0 : ℤ)).natAbs) -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 2) * linG 0 ((2 - (d0 : ℤ)).natAbs) +
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 3) * linG 0 ((1 - (d0 : ℤ)).natAbs) -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 1) * linG 0 d0 +
            2 * (linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 2) * linG 0 ((1 - (d0 : ℤ)).natAbs)) -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 3) * linG 0 d0)) +
        linG (u : PowerSeries ℚ) b0 * linG (u : PowerSeries ℚ) 3 *
          ((linG (2 * (u : PowerSeries ℚ)) (3 + b0) * linG 0 d0 -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 1) * linG 0 ((1 - (d0 : ℤ)).natAbs) -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 2) * linG 0 ((2 - (d0 : ℤ)).natAbs) +
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 3) * linG 0 ((1 - (d0 : ℤ)).natAbs) -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 1) * linG 0 d0 +
            2 * (linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 2) * linG 0 ((1 - (d0 : ℤ)).natAbs)) -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 3) * linG 0 d0) +
           (linG 0 d0 * linG (2 * (u : PowerSeries ℚ)) (3 + b0) -
            linG 0 ((1 - (d0 : ℤ)).natAbs) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 1) -
            linG 0 ((2 - (d0 : ℤ)).natAbs) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 2) +
            linG 0 ((3 - (d0 : ℤ)).natAbs) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 1) -
            linG 0 ((1 - (d0 : ℤ)).natAbs) * linG (2 * (u : PowerSeries ℚ)) (3 + b0) +
            2 * (linG 0 ((2 - (d0 : ℤ)).natAbs) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 + 1)) -
            linG 0 ((3 - (d0 : ℤ)).natAbs) * linG (2 * (u : PowerSeries ℚ)) (3 + b0)) +
           (linG 0 d0 * linG (2 * (u : PowerSeries ℚ)) (3 + b0) -
            linG 0 (d0 + 1) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 1) -
            linG 0 (d0 + 2) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 2) +
            linG 0 (d0 + 3) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 1) -
            linG 0 (d0 + 1) * linG (2 * (u : PowerSeries ℚ)) (3 + b0) +
            2 * (linG 0 (d0 + 2) * linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 1)) -
            linG 0 (d0 + 3) * linG (2 * (u : PowerSeries ℚ)) (3 + b0)) +
           (linG (2 * (u : PowerSeries ℚ)) (3 + b0) * linG 0 d0 -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 1) * linG 0 (d0 + 1) -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 2) * linG 0 (d0 + 2) +
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 3) * linG 0 (d0 + 1) -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 1) * linG 0 d0 +
            2 * (linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 2) * linG 0 (d0 + 1)) -
            linG (2 * (u : PowerSeries ℚ)) (3 + b0 - 3) * linG 0 d0))) := by
  intro X
  set a : ℤ := ((3 + u : ℕ) : ℤ)
  set b : ℤ := ((b0 + u : ℕ) : ℤ)
  have h2u_cast : ((2 * u : ℕ) : PowerSeries ℚ) = 2 * (u : PowerSeries ℚ) := by
    push_cast; ring
  have h0_cast : ((0 : ℕ) : PowerSeries ℚ) = 0 := by simp
  have h_const : ∀ (z : ℤ) (m : ℕ), z.natAbs = m →
      rootPairPoly z.natAbs = X ^ 0 * linG ((0 : ℕ) : PowerSeries ℚ) m := by
    intro z m hm
    rw [hm, pow_zero, one_mul, h0_cast, rootPairPoly_zero_add]
  have h1 : wRawPoly a b = X ^ (4 * u) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_pos (sh := u) (d := 3) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (sh := u) (d := b0) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0 + 1) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0 + 2) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0 + 3) (by dsimp [a, b]; omega))
      (h_const _ d0 (by dsimp [a, b]; omega))
      (h_const _ (d0 + 1) (by dsimp [a, b]; omega))
      (h_const _ (d0 + 2) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 : wRawPoly a (-b) = X ^ (4 * u) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_pos (sh := u) (d := 3) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (sh := u) (d := b0) (by dsimp [b]; omega))
      (h_const _ d0 (by dsimp [a, b]; omega))
      (h_const _ (d0 + 1) (by dsimp [a, b]; omega))
      (h_const _ (d0 + 2) (by dsimp [a, b]; omega))
      (h_const _ (d0 + 3) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0 + 1) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0 + 2) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3 : wRawPoly (-a) b = X ^ (4 * u) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_neg (sh := u) (d := 3) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (sh := u) (d := b0) (by dsimp [b]; omega))
      (h_const _ d0 (by dsimp [a, b]; omega))
      (h_const _ (1 - (d0 : ℤ)).natAbs (by dsimp [a, b]; congr 1; omega))
      (h_const _ (2 - (d0 : ℤ)).natAbs (by dsimp [a, b]; congr 1; omega))
      (h_const _ (3 - (d0 : ℤ)).natAbs (by dsimp [a, b]; congr 1; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0 - 1) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0 - 2) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 : wRawPoly (-a) (-b) = X ^ (4 * u) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_neg (sh := u) (d := 3) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (sh := u) (d := b0) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0 - 1) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0 - 2) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0 - 3) (by dsimp [a, b]; omega))
      (h_const _ d0 (by dsimp [a, b]; omega))
      (h_const _ (1 - (d0 : ℤ)).natAbs (by dsimp [a, b]; congr 1; omega))
      (h_const _ (2 - (d0 : ℤ)).natAbs (by dsimp [a, b]; congr 1; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h5 : wRawPoly b a = X ^ (4 * u) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_pos (sh := u) (d := b0) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_pos (sh := u) (d := 3) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0 + 1) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0 + 2) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0 + 3) (by dsimp [a, b]; omega))
      (h_const _ d0 (by dsimp [a, b]; omega))
      (h_const _ (1 - (d0 : ℤ)).natAbs (by dsimp [a, b]; congr 1; omega))
      (h_const _ (2 - (d0 : ℤ)).natAbs (by dsimp [a, b]; congr 1; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h6 : wRawPoly b (-a) = X ^ (4 * u) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_pos (sh := u) (d := b0) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_neg (sh := u) (d := 3) (by dsimp [a]; omega))
      (h_const _ d0 (by dsimp [a, b]; omega))
      (h_const _ (1 - (d0 : ℤ)).natAbs (by dsimp [a, b]; congr 1; omega))
      (h_const _ (2 - (d0 : ℤ)).natAbs (by dsimp [a, b]; congr 1; omega))
      (h_const _ (3 - (d0 : ℤ)).natAbs (by dsimp [a, b]; congr 1; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0 + 1) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u) (d := 3 + b0 + 2) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h7 : wRawPoly (-b) a = X ^ (4 * u) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_neg (sh := u) (d := b0) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_pos (sh := u) (d := 3) (by dsimp [a]; omega))
      (h_const _ d0 (by dsimp [a, b]; omega))
      (h_const _ (d0 + 1) (by dsimp [a, b]; omega))
      (h_const _ (d0 + 2) (by dsimp [a, b]; omega))
      (h_const _ (d0 + 3) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0 - 1) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0 - 2) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h8 : wRawPoly (-b) (-a) = X ^ (4 * u) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_neg (sh := u) (d := b0) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_neg (sh := u) (d := 3) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0 - 1) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0 - 2) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u) (d := 3 + b0 - 3) (by dsimp [a, b]; omega))
      (h_const _ d0 (by dsimp [a, b]; omega))
      (h_const _ (d0 + 1) (by dsimp [a, b]; omega))
      (h_const _ (d0 + 2) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold wTildePoly
  change wRawPoly a b + wRawPoly a (-b) + wRawPoly (-a) b + wRawPoly (-a) (-b) +
    wRawPoly b a + wRawPoly b (-a) + wRawPoly (-b) a + wRawPoly (-b) (-a) = _
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  simp only [h2u_cast, h0_cast]
  dsimp [X]
  ring

private lemma wTildePoly_ray234_eval (u : ℕ) :
    let X : PowerSeries ℚ := PowerSeries.X
    (4 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) ((3 + u : ℕ) : ℤ) +
      (8 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) ((2 + u : ℕ) : ℤ) +
      (8 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) ((1 + u : ℕ) : ℤ) =
    (X ^ 6 * (1 - X) ^ 6 * (1 + X) ^ 4 *
      (-128 + 544 * X + 128 * X ^ 2 - 1072 * X ^ 3 - 288 * X ^ 4 +
        720 * X ^ 5 + 256 * X ^ 6 - 160 * X ^ 7 - 64 * X ^ 8)) *
      ((u ^ 0 : ℕ) : PowerSeries ℚ) * X ^ (4 * u) +
    (X ^ 6 * (1 - X) ^ 7 * (1 + X) ^ 5 *
      (-96 + 552 * X + 48 * X ^ 2 - 728 * X ^ 3 - 128 * X ^ 4 + 240 * X ^ 5 + 64 * X ^ 6)) *
      ((u ^ 1 : ℕ) : PowerSeries ℚ) * X ^ (4 * u) +
    (X ^ 6 * (1 - X) ^ 8 * (1 + X) ^ 6 *
      (-16 + 168 * X - 112 * X ^ 3 - 16 * X ^ 4)) *
      ((u ^ 2 : ℕ) : PowerSeries ℚ) * X ^ (4 * u) +
    (16 * X ^ 7 * (1 - X) ^ 9 * (1 + X) ^ 7) *
      ((u ^ 3 : ℕ) : PowerSeries ℚ) * X ^ (4 * u) := by
  intro X
  simp only [Algebra.smul_def, map_ofNat]
  rw [wTildePoly_ray_diag_offset_eval u 3 0 (by omega) (by omega),
    wTildePoly_ray_diag_offset_eval u 2 1 (by omega) (by omega),
    wTildePoly_ray_diag_offset_eval u 1 2 (by omega) (by omega)]
  norm_num [linG]
  dsimp [X]
  ring

private lemma wTildePoly_cone_eval (u v : ℕ) :
    let X : PowerSeries ℚ := PowerSeries.X
    (8 : ℚ) • wTildePoly ((4 + u + v : ℕ) : ℤ) ((1 + u : ℕ) : ℤ) =
      (8 * X ^ 9 * (1 - X) ^ 8 * (1 + X) ^ 4 * (-20 + 12 * X ^ 2)) *
        (((u ^ 0 : ℕ) : PowerSeries ℚ) * ((v ^ 0 : ℕ) : PowerSeries ℚ) *
          X ^ (4 * u + 3 * v)) +
      (8 * X ^ 9 * (1 - X) ^ 9 * (1 + X) ^ 5 * (-4)) *
        (((u ^ 0 : ℕ) : PowerSeries ℚ) * ((v ^ 1 : ℕ) : PowerSeries ℚ) *
          X ^ (4 * u + 3 * v)) +
      (8 * X ^ 9 * (1 - X) ^ 9 * (1 + X) ^ 5 * (-14 + 6 * X ^ 2)) *
        (((u ^ 1 : ℕ) : PowerSeries ℚ) * ((v ^ 0 : ℕ) : PowerSeries ℚ) *
          X ^ (4 * u + 3 * v)) +
      (8 * X ^ 9 * (1 - X) ^ 10 * (1 + X) ^ 6 * (-2)) *
        (((u ^ 1 : ℕ) : PowerSeries ℚ) * ((v ^ 1 : ℕ) : PowerSeries ℚ) *
          X ^ (4 * u + 3 * v)) +
      (8 * X ^ 9 * (1 - X) ^ 10 * (1 + X) ^ 6 * (-2)) *
        (((u ^ 2 : ℕ) : PowerSeries ℚ) * ((v ^ 0 : ℕ) : PowerSeries ℚ) *
          X ^ (4 * u + 3 * v)) := by
  intro X
  rw [Algebra.smul_def, map_ofNat]
  set a : ℤ := ((4 + u + v : ℕ) : ℤ)
  set b : ℤ := ((1 + u : ℕ) : ℤ)
  have h1 : wRawPoly a b = X ^ (4 * u + 3 * v) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_pos (sh := u + v) (d := 4) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (sh := u) (d := 1) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 5) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 6) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 7) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 8) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 3) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 4) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 5) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h2 : wRawPoly a (-b) = X ^ (4 * u + 3 * v) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_pos (sh := u + v) (d := 4) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (sh := u) (d := 1) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 3) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 4) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 5) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 6) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 5) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 6) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 7) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h3 : wRawPoly (-a) b = X ^ (4 * u + 3 * v) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_neg (sh := u + v) (d := 4) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (sh := u) (d := 1) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 3) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 2) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 1) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 0) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 5) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 4) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 3) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h4 : wRawPoly (-a) (-b) = X ^ (4 * u + 3 * v) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_neg (sh := u + v) (d := 4) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (sh := u) (d := 1) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 5) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 4) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 3) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 2) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 3) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 2) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 1) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h5 : wRawPoly b a = X ^ (4 * u + 3 * v) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_pos (sh := u) (d := 1) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_pos (sh := u + v) (d := 4) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 5) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 6) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 7) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 8) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 3) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 2) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 1) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h6 : wRawPoly b (-a) = X ^ (4 * u + 3 * v) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_pos (sh := u) (d := 1) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_neg (sh := u + v) (d := 4) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 3) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 2) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 1) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := v) (d := 0) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 5) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 6) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := 2 * u + v) (d := 7) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h7 : wRawPoly (-b) a = X ^ (4 * u + 3 * v) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_neg (sh := u) (d := 1) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_pos (sh := u + v) (d := 4) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 3) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 4) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 5) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 6) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 5) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 4) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 3) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h8 : wRawPoly (-b) (-a) = X ^ (4 * u + 3 * v) * _ :=
    wRawPoly_eval_linear
      (rootPairPoly_natAbs_neg (sh := u) (d := 1) (by dsimp [b]; omega))
      (rootPairPoly_natAbs_neg (sh := u + v) (d := 4) (by dsimp [a]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 5) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 4) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 3) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_neg (sh := 2 * u + v) (d := 2) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 3) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 4) (by dsimp [a, b]; omega))
      (rootPairPoly_natAbs_pos (sh := v) (d := 5) (by dsimp [a, b]; omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold wTildePoly
  change (8 : PowerSeries ℚ) *
    (wRawPoly a b + wRawPoly a (-b) + wRawPoly (-a) b + wRawPoly (-a) (-b) +
     wRawPoly b a + wRawPoly b (-a) + wRawPoly (-b) a + wRawPoly (-b) (-a)) = _
  rw [h1, h2, h3, h4, h5, h6, h7, h8]
  norm_num [linG]
  dsimp [X]
  ring

/-- 1D power-moment series `M(k, p) = ∑_{u ≥ 0} u^p X^{k u}` in `PowerSeries ℚ`. -/
private def momentSeries (k p : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => if 0 < k ∧ k ∣ n then (((n / k) ^ p : ℕ) : ℚ) else 0

private lemma psSumNat_add (Φ₁ Φ₂ : ℕ → PowerSeries ℚ) :
    psSumNat (fun u => Φ₁ u + Φ₂ u) = psSumNat Φ₁ + psSumNat Φ₂ := by
  ext n; simp [psSumNat, Finset.sum_add_distrib]

private lemma psSumNat2_add (Ξ₁ Ξ₂ : ℕ × ℕ → PowerSeries ℚ) :
    psSumNat2 (fun uv => Ξ₁ uv + Ξ₂ uv) = psSumNat2 Ξ₁ + psSumNat2 Ξ₂ := by
  ext n
  simp only [psSumNat2, PowerSeries.coeff_mk, map_add]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [← Finset.sum_add_distrib]

private lemma psSumNat_const_mul_moment {k : ℕ} (hk : 1 ≤ k) (p : ℕ) (C : PowerSeries ℚ) :
    psSumNat (fun u => C * ((u ^ p : ℕ) : PowerSeries ℚ) *
      (PowerSeries.X : PowerSeries ℚ) ^ (k * u)) =
    C * momentSeries k p := by
  have hvan : ∀ u n : ℕ, n < u →
      PowerSeries.coeff n (((u ^ p : ℕ) : PowerSeries ℚ) *
        (PowerSeries.X : PowerSeries ℚ) ^ (k * u)) = 0 := by
    intro u n hnu
    have hs : ((u ^ p : ℕ) : PowerSeries ℚ) *
        (PowerSeries.X : PowerSeries ℚ) ^ (k * u) =
      ((u ^ p : ℕ) : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ (k * u)) := by
      rw [Algebra.smul_def, map_natCast]
    rw [hs, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
    have hne : n ≠ k * u := by
      have : u ≤ k * u := Nat.le_mul_of_pos_left u hk
      omega
    simp [hne]
  have hbase : psSumNat (fun u => ((u ^ p : ℕ) : PowerSeries ℚ) *
      (PowerSeries.X : PowerSeries ℚ) ^ (k * u)) = momentSeries k p := by
    ext n
    simp only [psSumNat, momentSeries, PowerSeries.coeff_mk]
    have hk_pos : 0 < k := by omega
    have hterm : ∀ u : ℕ,
        PowerSeries.coeff n (((u ^ p : ℕ) : PowerSeries ℚ) *
          (PowerSeries.X : PowerSeries ℚ) ^ (k * u)) =
        if n = k * u then (((u ^ p : ℕ) : ℚ)) else 0 := by
      intro u
      have hs : ((u ^ p : ℕ) : PowerSeries ℚ) *
          (PowerSeries.X : PowerSeries ℚ) ^ (k * u) =
        ((u ^ p : ℕ) : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ (k * u)) := by
        rw [Algebra.smul_def, map_natCast]
      rw [hs, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
      split_ifs <;> ring
    simp_rw [hterm]
    by_cases hdvd : k ∣ n
    · have hu_in : n / k ∈ Finset.range (n + 1) := by
        rw [Finset.mem_range]; exact Nat.lt_succ_of_le (Nat.div_le_self n k)
      rw [Finset.sum_eq_single (n / k)]
      · have hmul : k * (n / k) = n := Nat.mul_div_cancel' hdvd
        simp only [hk_pos, hdvd, and_self, hmul, ↓reduceIte]
      · intro u _ hne
        have hne_mul : n ≠ k * u := by
          intro h; apply hne; rw [h, Nat.mul_div_right u hk_pos]
        simp [hne_mul]
      · intro hnot; exact False.elim (hnot hu_in)
    · simp only [hk_pos, hdvd, and_false, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro u _
      have hne_mul : n ≠ k * u := fun h => hdvd ⟨u, h⟩
      simp [hne_mul]
  have hassoc : (fun u => C * ((u ^ p : ℕ) : PowerSeries ℚ) *
      (PowerSeries.X : PowerSeries ℚ) ^ (k * u)) =
    (fun u => C * (((u ^ p : ℕ) : PowerSeries ℚ) *
      (PowerSeries.X : PowerSeries ℚ) ^ (k * u))) := by
    funext u; ring
  rw [hassoc, ← mul_psSumNat C hvan, hbase]

private lemma psSumNat2_const_mul_moment (p q : ℕ) (C : PowerSeries ℚ) :
    psSumNat2 (fun uv => C *
      (((uv.1 ^ p : ℕ) : PowerSeries ℚ) *
        ((uv.2 ^ q : ℕ) : PowerSeries ℚ) *
        (PowerSeries.X : PowerSeries ℚ) ^ (4 * uv.1 + 3 * uv.2))) =
    C * (momentSeries 4 p * momentSeries 3 q) := by
  have hvan : ∀ u v n : ℕ, (n < u ∨ n < v) →
      PowerSeries.coeff n
        (((u ^ p : ℕ) : PowerSeries ℚ) *
          ((v ^ q : ℕ) : PowerSeries ℚ) *
          (PowerSeries.X : PowerSeries ℚ) ^ (4 * u + 3 * v)) = 0 := by
    intro u v n h
    have hs : (((u ^ p : ℕ) : PowerSeries ℚ) *
        ((v ^ q : ℕ) : PowerSeries ℚ) *
        (PowerSeries.X : PowerSeries ℚ) ^ (4 * u + 3 * v)) =
      (((u ^ p * v ^ q : ℕ) : ℚ)) •
        ((PowerSeries.X : PowerSeries ℚ) ^ (4 * u + 3 * v)) := by
      rw [Algebra.smul_def, map_natCast]; push_cast; ring
    rw [hs, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow]
    have hne : n ≠ 4 * u + 3 * v := by omega
    simp [hne]
  rw [← mul_psSumNat2 C hvan]
  congr 1
  ext n
  conv_lhs => simp only [psSumNat2, PowerSeries.coeff_mk]
  conv_rhs => rw [PowerSeries.coeff_mul]; simp only [momentSeries, PowerSeries.coeff_mk]
  have hterm : ∀ u v : ℕ,
      PowerSeries.coeff n
        (((u ^ p : ℕ) : PowerSeries ℚ) *
          ((v ^ q : ℕ) : PowerSeries ℚ) *
          (PowerSeries.X : PowerSeries ℚ) ^ (4 * u + 3 * v)) =
      if n = 4 * u + 3 * v then ((((u ^ p : ℕ) : ℚ)) * (((v ^ q : ℕ) : ℚ))) else 0 := by
    intro u v
    have hs : (((u ^ p : ℕ) : PowerSeries ℚ) *
        ((v ^ q : ℕ) : PowerSeries ℚ) *
        (PowerSeries.X : PowerSeries ℚ) ^ (4 * u + 3 * v)) =
      ((((u ^ p : ℕ) : ℚ) * ((v ^ q : ℕ) : ℚ))) •
        ((PowerSeries.X : PowerSeries ℚ) ^ (4 * u + 3 * v)) := by
      rw [Algebra.smul_def, map_mul, map_natCast, map_natCast]
    rw [hs, PowerSeries.coeff_smul, PowerSeries.coeff_X_pow, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hterm]
  rw [← Finset.sum_product']
  let S_lhs := (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    (fun uv => n = 4 * uv.1 + 3 * uv.2)
  let S_rhs := (Finset.antidiagonal n).filter (fun ij => 4 ∣ ij.1 ∧ 3 ∣ ij.2)
  rw [← Finset.sum_subset (Finset.filter_subset _ _ : S_lhs ⊆ _)]
  · symm
    rw [← Finset.sum_subset (Finset.filter_subset _ _ : S_rhs ⊆ _)]
    · refine Finset.sum_bij (fun ij _ => (ij.1 / 4, ij.2 / 3)) ?_ ?_ ?_ ?_
      · intro ij hij
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij
        rcases hij with ⟨hsum, ⟨u, hu⟩, ⟨v, hv⟩⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        omega
      · intro ij1 hij1 ij2 hij2 heq
        simp only [Finset.mem_filter] at hij1 hij2
        rcases hij1.2 with ⟨⟨u1, hu1⟩, ⟨v1, hv1⟩⟩
        rcases hij2.2 with ⟨⟨u2, hu2⟩, ⟨v2, hv2⟩⟩
        simp only [Prod.mk.injEq] at heq
        ext <;> omega
      · intro uv huv
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at huv
        refine ⟨(4 * uv.1, 3 * uv.2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_antidiagonal]
          exact ⟨huv.2.symm, ⟨uv.1, rfl⟩, ⟨uv.2, rfl⟩⟩
        · rcases uv with ⟨u, v⟩
          ext <;> dsimp <;> omega
      · intro ij hij
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hij
        have heq_n : n = 4 * (ij.1 / 4) + 3 * (ij.2 / 3) := by
          rw [Nat.mul_div_cancel' hij.2.1, Nat.mul_div_cancel' hij.2.2, hij.1]
        simp [hij.2.1, hij.2.2, heq_n]
    · intro ij hij_in hnot
      simp only [Finset.mem_filter] at hnot
      by_cases h4 : 4 ∣ ij.1
      · have h3 : ¬ (3 ∣ ij.2) := fun h3 => hnot ⟨hij_in, h4, h3⟩
        simp [h4, h3]
      · simp [h4]
  · intro uv huv_in hnot
    simp only [Finset.mem_filter] at hnot
    have hne : n ≠ 4 * uv.1 + 3 * uv.2 := fun h => hnot ⟨huv_in, h⟩
    simp [hne]

private lemma one_sub_X_pow_mul_momentSeries_zero {k : ℕ} (hk : 1 ≤ k) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) * momentSeries k 0 = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, coeff_shift_mul k n (momentSeries k 0), PowerSeries.coeff_one]
  simp only [momentSeries, PowerSeries.coeff_mk, pow_zero, Nat.cast_one]
  have hk_pos : 0 < k := by omega
  by_cases hn0 : n = 0
  · subst hn0
    have hnot : ¬ (k ≤ 0) := by omega
    simp [hk_pos, hnot]
  · simp only [hn0, ↓reduceIte]
    by_cases hle : k ≤ n
    · simp only [hle, hk_pos, true_and, ↓reduceIte]
      have hdvd_iff : k ∣ n ↔ k ∣ (n - k) := by
        constructor
        · rintro ⟨m, rfl⟩
          exact ⟨m - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩
        · intro h
          have heq : n = (n - k) + k := by omega
          rw [heq]; exact dvd_add h (dvd_refl k)
      by_cases hd : k ∣ n
      · simp [hd, hdvd_iff.mp hd]
      · simp [hd, mt hdvd_iff.mpr hd]
    · simp only [hle, hk_pos, true_and, ↓reduceIte, sub_zero]
      have hnd : ¬ (k ∣ n) :=
        fun h => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) h)
      simp [hnd]

private lemma xDeriv_momentSeries {k : ℕ} (hk : 1 ≤ k) (p : ℕ) :
    xDeriv (momentSeries k p) = (k : PowerSeries ℚ) * momentSeries k (p + 1) := by
  ext n
  have hs : (k : PowerSeries ℚ) * momentSeries k (p + 1) =
      (k : ℚ) • momentSeries k (p + 1) := by rw [Algebra.smul_def, map_natCast]
  rw [hs, PowerSeries.coeff_smul, smul_eq_mul]
  simp only [xDeriv, momentSeries, PowerSeries.coeff_mk]
  have hk_pos : 0 < k := by omega
  by_cases hd : k ∣ n
  · obtain ⟨q, rfl⟩ := hd
    have hdiv : (k * q) / k = q := Nat.mul_div_right q hk_pos
    simp only [hk_pos, dvd_mul_right, and_self, ↓reduceIte, hdiv, pow_succ]
    push_cast; ring
  · simp [hk_pos, hd]

private lemma xDeriv_X_pow_Q (m : ℕ) :
    xDeriv ((PowerSeries.X : PowerSeries ℚ) ^ m) =
      (m : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ m := by
  ext n
  have hs : (m : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ m =
      (m : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ m) := by rw [Algebra.smul_def, map_natCast]
  rw [hs, PowerSeries.coeff_smul, smul_eq_mul]
  simp only [xDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_X_pow]
  by_cases h : n = m
  · subst h; simp
  · simp [h]

private lemma xDeriv_one_sub_X_pow (k : ℕ) :
    xDeriv (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) =
      -(k : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ k := by
  ext n
  have hs : -(k : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ k =
      (-(k : ℚ)) • ((PowerSeries.X : PowerSeries ℚ) ^ k) := by
    rw [Algebra.smul_def, map_neg, map_natCast]
  rw [hs, PowerSeries.coeff_smul, smul_eq_mul]
  simp only [xDeriv, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_one,
    PowerSeries.coeff_X_pow]
  by_cases h0 : n = 0
  · subst h0
    by_cases hk0 : 0 = k
    · subst hk0; simp
    · simp [hk0]
  · by_cases hk : n = k
    · subst hk; simp [h0]
    · simp [h0, hk]

private lemma one_sub_X_pow_sq_mul_momentSeries_one {k : ℕ} (hk : 1 ≤ k) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2 * momentSeries k 1 =
      (PowerSeries.X : PowerSeries ℚ) ^ k := by
  have h0 := congrArg xDeriv (one_sub_X_pow_mul_momentSeries_zero hk)
  have hd1 : xDeriv (1 : PowerSeries ℚ) = 0 := by
    ext n; simp only [xDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases h : n = 0 <;> simp [h]
  rw [xDeriv_mul, xDeriv_one_sub_X_pow, xDeriv_momentSeries hk 0, hd1] at h0
  have hmul :
      (k : PowerSeries ℚ) *
        ((1 - (PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2 * momentSeries k 1 -
          (PowerSeries.X : PowerSeries ℚ) ^ k) = 0 := by
    calc
      (k : PowerSeries ℚ) *
          ((1 - (PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2 * momentSeries k 1 -
            (PowerSeries.X : PowerSeries ℚ) ^ k)
        = (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) *
            (-(k : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ k * momentSeries k 0 +
             (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) *
               ((k : PowerSeries ℚ) * momentSeries k 1)) +
          (k : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ k *
            ((1 - (PowerSeries.X : PowerSeries ℚ) ^ k) * momentSeries k 0 - 1) := by ring
      _ = 0 := by rw [h0, one_sub_X_pow_mul_momentSeries_zero hk, sub_self, mul_zero, mul_zero, add_zero]
  have hk_inv : algebraMap ℚ (PowerSeries ℚ) ((k : ℚ)⁻¹) * (k : PowerSeries ℚ) = 1 := by
    rw [← map_natCast (algebraMap ℚ (PowerSeries ℚ)) k, ← map_mul,
      inv_mul_cancel₀ (by positivity : (k : ℚ) ≠ 0), map_one]
  have hdiff0 : (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2 * momentSeries k 1 -
      (PowerSeries.X : PowerSeries ℚ) ^ k = 0 := by
    calc
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2 * momentSeries k 1 -
          (PowerSeries.X : PowerSeries ℚ) ^ k
        = (algebraMap ℚ (PowerSeries ℚ) ((k : ℚ)⁻¹) * (k : PowerSeries ℚ)) *
            ((1 - (PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2 * momentSeries k 1 -
              (PowerSeries.X : PowerSeries ℚ) ^ k) := by rw [hk_inv, one_mul]
      _ = algebraMap ℚ (PowerSeries ℚ) ((k : ℚ)⁻¹) *
            ((k : PowerSeries ℚ) *
              ((1 - (PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2 * momentSeries k 1 -
                (PowerSeries.X : PowerSeries ℚ) ^ k)) := by ring
      _ = 0 := by rw [hmul, mul_zero]
  exact sub_eq_zero.mp hdiff0

private lemma one_sub_X_pow_cube_mul_momentSeries_two {k : ℕ} (hk : 1 ≤ k) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) ^ 3 * momentSeries k 2 =
      (PowerSeries.X : PowerSeries ℚ) ^ k * (1 + (PowerSeries.X : PowerSeries ℚ) ^ k) := by
  set U : PowerSeries ℚ := 1 - (PowerSeries.X : PowerSeries ℚ) ^ k
  have h1 := congrArg xDeriv (one_sub_X_pow_sq_mul_momentSeries_one hk)
  have hUsq : xDeriv (U ^ 2) = -2 * (k : PowerSeries ℚ) *
      (PowerSeries.X : PowerSeries ℚ) ^ k * U := by
    have : U ^ 2 = U * U := sq U
    rw [this, xDeriv_mul, xDeriv_one_sub_X_pow]
    ring
  rw [xDeriv_mul, hUsq, xDeriv_momentSeries hk 1, xDeriv_X_pow_Q k] at h1
  have hmul :
      (k : PowerSeries ℚ) *
        (U ^ 3 * momentSeries k 2 -
          (PowerSeries.X : PowerSeries ℚ) ^ k * (1 + (PowerSeries.X : PowerSeries ℚ) ^ k)) = 0 := by
    calc
      (k : PowerSeries ℚ) *
          (U ^ 3 * momentSeries k 2 -
            (PowerSeries.X : PowerSeries ℚ) ^ k * (1 + (PowerSeries.X : PowerSeries ℚ) ^ k))
        = U * (-2 * (k : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ k * U *
              momentSeries k 1 + U ^ 2 * ((k : PowerSeries ℚ) * momentSeries k 2) -
              (k : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ k) +
          2 * (k : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ k *
            (U ^ 2 * momentSeries k 1 - (PowerSeries.X : PowerSeries ℚ) ^ k) := by
            dsimp [U]; ring
      _ = 0 := by
            rw [sub_eq_zero.mpr h1, one_sub_X_pow_sq_mul_momentSeries_one hk,
              sub_self, mul_zero, mul_zero, add_zero]
  have hk_inv : algebraMap ℚ (PowerSeries ℚ) ((k : ℚ)⁻¹) * (k : PowerSeries ℚ) = 1 := by
    rw [← map_natCast (algebraMap ℚ (PowerSeries ℚ)) k, ← map_mul,
      inv_mul_cancel₀ (by positivity : (k : ℚ) ≠ 0), map_one]
  apply sub_eq_zero.mp
  calc
    U ^ 3 * momentSeries k 2 -
        (PowerSeries.X : PowerSeries ℚ) ^ k * (1 + (PowerSeries.X : PowerSeries ℚ) ^ k)
      = (algebraMap ℚ (PowerSeries ℚ) ((k : ℚ)⁻¹) * (k : PowerSeries ℚ)) *
          (U ^ 3 * momentSeries k 2 -
            (PowerSeries.X : PowerSeries ℚ) ^ k * (1 + (PowerSeries.X : PowerSeries ℚ) ^ k)) := by
          rw [hk_inv, one_mul]
    _ = algebraMap ℚ (PowerSeries ℚ) ((k : ℚ)⁻¹) *
          ((k : PowerSeries ℚ) *
            (U ^ 3 * momentSeries k 2 -
              (PowerSeries.X : PowerSeries ℚ) ^ k * (1 + (PowerSeries.X : PowerSeries ℚ) ^ k))) := by
          ring
    _ = 0 := by rw [hmul, mul_zero]

private lemma one_sub_X_pow_four_mul_momentSeries_three {k : ℕ} (hk : 1 ≤ k) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ k) ^ 4 * momentSeries k 3 =
      (PowerSeries.X : PowerSeries ℚ) ^ k *
        (1 + 4 * (PowerSeries.X : PowerSeries ℚ) ^ k +
          (PowerSeries.X : PowerSeries ℚ) ^ (2 * k)) := by
  set U : PowerSeries ℚ := 1 - (PowerSeries.X : PowerSeries ℚ) ^ k
  have h2 := congrArg xDeriv (one_sub_X_pow_cube_mul_momentSeries_two hk)
  have hU3 : xDeriv (U ^ 3) = -3 * (k : PowerSeries ℚ) *
      (PowerSeries.X : PowerSeries ℚ) ^ k * U ^ 2 := by
    have hU2 : xDeriv (U ^ 2) = -2 * (k : PowerSeries ℚ) *
        (PowerSeries.X : PowerSeries ℚ) ^ k * U := by
      rw [sq U, xDeriv_mul, xDeriv_one_sub_X_pow]; ring
    have : U ^ 3 = U ^ 2 * U := by ring
    rw [this, xDeriv_mul, hU2, xDeriv_one_sub_X_pow]; ring
  have hrhs_d : xDeriv ((PowerSeries.X : PowerSeries ℚ) ^ k *
      (1 + (PowerSeries.X : PowerSeries ℚ) ^ k)) =
      (k : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ k *
        (1 + 2 * (PowerSeries.X : PowerSeries ℚ) ^ k) := by
    have hexp : (PowerSeries.X : PowerSeries ℚ) ^ k *
        (1 + (PowerSeries.X : PowerSeries ℚ) ^ k) =
      (PowerSeries.X : PowerSeries ℚ) ^ k + (PowerSeries.X : PowerSeries ℚ) ^ (2 * k) := by
      rw [two_mul, pow_add]; ring
    have hlin : ∀ A B : PowerSeries ℚ, xDeriv (A + B) = xDeriv A + xDeriv B := by
      intro A B; ext n; simp [xDeriv, mul_add]
    rw [hexp, hlin, xDeriv_X_pow_Q k, xDeriv_X_pow_Q (2 * k), two_mul, pow_add]
    push_cast; ring
  rw [xDeriv_mul, hU3, xDeriv_momentSeries hk 2, hrhs_d] at h2
  have h2k : (PowerSeries.X : PowerSeries ℚ) ^ (2 * k) =
      ((PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2 := by
    rw [two_mul, pow_add, sq]
  rw [h2k]
  have hmul :
      (k : PowerSeries ℚ) *
        (U ^ 4 * momentSeries k 3 -
          (PowerSeries.X : PowerSeries ℚ) ^ k *
            (1 + 4 * (PowerSeries.X : PowerSeries ℚ) ^ k +
              ((PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2)) = 0 := by
    calc
      (k : PowerSeries ℚ) *
          (U ^ 4 * momentSeries k 3 -
            (PowerSeries.X : PowerSeries ℚ) ^ k *
              (1 + 4 * (PowerSeries.X : PowerSeries ℚ) ^ k +
                ((PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2))
        = U * (-3 * (k : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ k * U ^ 2 *
              momentSeries k 2 + U ^ 3 * ((k : PowerSeries ℚ) * momentSeries k 3) -
              (k : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ k *
                (1 + 2 * (PowerSeries.X : PowerSeries ℚ) ^ k)) +
          3 * (k : PowerSeries ℚ) * (PowerSeries.X : PowerSeries ℚ) ^ k *
            (U ^ 3 * momentSeries k 2 -
              (PowerSeries.X : PowerSeries ℚ) ^ k * (1 + (PowerSeries.X : PowerSeries ℚ) ^ k)) := by
            dsimp [U]; ring
      _ = 0 := by
            rw [sub_eq_zero.mpr h2, one_sub_X_pow_cube_mul_momentSeries_two hk,
              sub_self, mul_zero, mul_zero, add_zero]
  have hk_inv : algebraMap ℚ (PowerSeries ℚ) ((k : ℚ)⁻¹) * (k : PowerSeries ℚ) = 1 := by
    rw [← map_natCast (algebraMap ℚ (PowerSeries ℚ)) k, ← map_mul,
      inv_mul_cancel₀ (by positivity : (k : ℚ) ≠ 0), map_one]
  apply sub_eq_zero.mp
  calc
    U ^ 4 * momentSeries k 3 -
        (PowerSeries.X : PowerSeries ℚ) ^ k *
          (1 + 4 * (PowerSeries.X : PowerSeries ℚ) ^ k +
            ((PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2)
      = (algebraMap ℚ (PowerSeries ℚ) ((k : ℚ)⁻¹) * (k : PowerSeries ℚ)) *
          (U ^ 4 * momentSeries k 3 -
            (PowerSeries.X : PowerSeries ℚ) ^ k *
              (1 + 4 * (PowerSeries.X : PowerSeries ℚ) ^ k +
                ((PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2)) := by
          rw [hk_inv, one_mul]
    _ = algebraMap ℚ (PowerSeries ℚ) ((k : ℚ)⁻¹) *
          ((k : PowerSeries ℚ) *
            (U ^ 4 * momentSeries k 3 -
              (PowerSeries.X : PowerSeries ℚ) ^ k *
                (1 + 4 * (PowerSeries.X : PowerSeries ℚ) ^ k +
                  ((PowerSeries.X : PowerSeries ℚ) ^ k) ^ 2))) := by
          ring
    _ = 0 := by rw [hmul, mul_zero]

/-- **Theorem 6B (14th-Degree Gorenstein Palindromic Rational Generating Function `H_2(t)`)**:
In `ℚ⟦t⟧`, the centralizer-weighted `N = 2` generating series `H2Series` of Question 2.1 satisfies
`((1 - t²)³ (1 - t³)² (1 - t⁴)⁴ (1 - t⁶)) · H_2(t) =`
`  1 - 2t³ + 2t⁴ + 3t⁶ - 2t⁷ + 3t⁸ + 2t¹⁰ - 2t¹¹ + t¹⁴`. -/
theorem question_2_1_N2_rational_gf :
    ((1 - (PowerSeries.X : PowerSeries ℚ) ^ 2) ^ 3 *
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ 3) ^ 2 *
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ 4) ^ 4 *
      (1 - (PowerSeries.X : PowerSeries ℚ) ^ 6)) * H2Series =
    1 - 2 * (PowerSeries.X : PowerSeries ℚ) ^ 3 +
      2 * (PowerSeries.X : PowerSeries ℚ) ^ 4 +
      3 * (PowerSeries.X : PowerSeries ℚ) ^ 6 -
      2 * (PowerSeries.X : PowerSeries ℚ) ^ 7 +
      3 * (PowerSeries.X : PowerSeries ℚ) ^ 8 +
      2 * (PowerSeries.X : PowerSeries ℚ) ^ 10 -
      2 * (PowerSeries.X : PowerSeries ℚ) ^ 11 +
      (PowerSeries.X : PowerSeries ℚ) ^ 14 := by
  let X : PowerSeries ℚ := PowerSeries.X
  let D2 : PowerSeries ℚ :=
    (1 - X ^ 2) ^ 3 * (1 - X ^ 3) ^ 2 * (1 - X ^ 4) ^ 4 * (1 - X ^ 6)
  let N2 : PowerSeries ℚ :=
    1 - 2 * X ^ 3 + 2 * X ^ 4 + 3 * X ^ 6 - 2 * X ^ 7 +
      3 * X ^ 8 + 2 * X ^ 10 - 2 * X ^ 11 + X ^ 14
  let U : PowerSeries ℚ := (1 - X) ^ 4 * (1 - X ^ 2) ^ 8
  change D2 * H2Series = N2
  have hU0 : PowerSeries.coeff 0 U = 1 := by
    dsimp [U, X]
    simp [map_mul, map_pow, map_sub]
  apply powerSeries_cancel_left_of_coeff_zero_one hU0
  suffices h8 : (8 : PowerSeries ℚ) * (U * (D2 * H2Series)) = (8 : PowerSeries ℚ) * (U * N2) by
    have hinv8 : algebraMap ℚ (PowerSeries ℚ) (8⁻¹ : ℚ) * (8 : PowerSeries ℚ) = 1 := by
      rw [← map_ofNat (algebraMap ℚ (PowerSeries ℚ)) 8, ← map_mul]
      norm_num
    calc
      U * (D2 * H2Series) = (algebraMap ℚ (PowerSeries ℚ) (8⁻¹ : ℚ) * (8 : PowerSeries ℚ)) *
          (U * (D2 * H2Series)) := by rw [hinv8, one_mul]
      _ = algebraMap ℚ (PowerSeries ℚ) (8⁻¹ : ℚ) *
          ((8 : PowerSeries ℚ) * (U * (D2 * H2Series))) := by ring
      _ = algebraMap ℚ (PowerSeries ℚ) (8⁻¹ : ℚ) * ((8 : PowerSeries ℚ) * (U * N2)) := by rw [h8]
      _ = (algebraMap ℚ (PowerSeries ℚ) (8⁻¹ : ℚ) * (8 : PowerSeries ℚ)) * (U * N2) := by ring
      _ = U * N2 := by rw [hinv8, one_mul]
  have hUD2 :
      (8 : PowerSeries ℚ) * (U * (D2 * H2Series)) =
        (1 + X ^ 2 + X ^ 4) * ((1 - X ^ 3) ^ 2 * (1 - X ^ 4) ^ 4 *
          ((1 - X ^ 2) ^ 12 * ((8 : PowerSeries ℚ) * (1 - X) ^ 4 * H2Series))) := by
    dsimp [U, D2]
    ring
  rw [hUD2, eight_mul_one_sub_X_pow_four_mul_H2Series, one_sub_X_sq_pow12_mul_J2Series,
    psSumInt2_wTildePoly_eq_wedge]
  have hray1 :
      (4 : ℚ) • psSumNat (fun u => wTildePoly ((3 + u : ℕ) : ℤ) 0) =
        (X ^ 5 * (1 - X) ^ 8 * (1 + X) ^ 4 * (-32 - 16 * X ^ 2 + 16 * X ^ 4)) * momentSeries 3 0 +
        (X ^ 5 * (1 - X) ^ 9 * (1 + X) ^ 5 * (-8 - 8 * X ^ 2)) * momentSeries 3 1 := by
    have hsm : (4 : ℚ) • psSumNat (fun u => wTildePoly ((3 + u : ℕ) : ℤ) 0) =
        psSumNat (fun u => (4 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) 0) := by
      ext n; simp [psSumNat, Finset.mul_sum]
    rw [hsm, show (fun u => (4 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) 0) = _ from
      funext wTildePoly_ray1_eval, psSumNat_add,
      psSumNat_const_mul_moment (by omega : 1 ≤ 3) 0,
      psSumNat_const_mul_moment (by omega : 1 ≤ 3) 1]
  have hray234 :
      psSumNat (fun u =>
        (4 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) ((3 + u : ℕ) : ℤ) +
        (8 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) ((2 + u : ℕ) : ℤ) +
        (8 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) ((1 + u : ℕ) : ℤ)) =
      (X ^ 6 * (1 - X) ^ 6 * (1 + X) ^ 4 *
        (-128 + 544 * X + 128 * X ^ 2 - 1072 * X ^ 3 - 288 * X ^ 4 +
          720 * X ^ 5 + 256 * X ^ 6 - 160 * X ^ 7 - 64 * X ^ 8)) * momentSeries 4 0 +
      (X ^ 6 * (1 - X) ^ 7 * (1 + X) ^ 5 *
        (-96 + 552 * X + 48 * X ^ 2 - 728 * X ^ 3 - 128 * X ^ 4 + 240 * X ^ 5 + 64 * X ^ 6)) *
        momentSeries 4 1 +
      (X ^ 6 * (1 - X) ^ 8 * (1 + X) ^ 6 *
        (-16 + 168 * X - 112 * X ^ 3 - 16 * X ^ 4)) * momentSeries 4 2 +
      (16 * X ^ 7 * (1 - X) ^ 9 * (1 + X) ^ 7) * momentSeries 4 3 := by
    rw [show (fun u =>
        (4 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) ((3 + u : ℕ) : ℤ) +
        (8 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) ((2 + u : ℕ) : ℤ) +
        (8 : ℚ) • wTildePoly ((3 + u : ℕ) : ℤ) ((1 + u : ℕ) : ℤ)) = _ from
      funext wTildePoly_ray234_eval,
      psSumNat_add, psSumNat_add, psSumNat_add,
      psSumNat_const_mul_moment (by omega : 1 ≤ 4) 0,
      psSumNat_const_mul_moment (by omega : 1 ≤ 4) 1,
      psSumNat_const_mul_moment (by omega : 1 ≤ 4) 2,
      psSumNat_const_mul_moment (by omega : 1 ≤ 4) 3]
  have hcone :
      (8 : ℚ) • psSumNat2 (fun uv =>
        wTildePoly ((4 + uv.1 + uv.2 : ℕ) : ℤ) ((1 + uv.1 : ℕ) : ℤ)) =
      (8 * X ^ 9 * (1 - X) ^ 8 * (1 + X) ^ 4 * (-20 + 12 * X ^ 2)) *
        (momentSeries 4 0 * momentSeries 3 0) +
      (8 * X ^ 9 * (1 - X) ^ 9 * (1 + X) ^ 5 * (-4)) *
        (momentSeries 4 0 * momentSeries 3 1) +
      (8 * X ^ 9 * (1 - X) ^ 9 * (1 + X) ^ 5 * (-14 + 6 * X ^ 2)) *
        (momentSeries 4 1 * momentSeries 3 0) +
      (8 * X ^ 9 * (1 - X) ^ 10 * (1 + X) ^ 6 * (-2)) *
        (momentSeries 4 1 * momentSeries 3 1) +
      (8 * X ^ 9 * (1 - X) ^ 10 * (1 + X) ^ 6 * (-2)) *
        (momentSeries 4 2 * momentSeries 3 0) := by
    have hsm : (8 : ℚ) • psSumNat2 (fun uv =>
        wTildePoly ((4 + uv.1 + uv.2 : ℕ) : ℤ) ((1 + uv.1 : ℕ) : ℤ)) =
      psSumNat2 (fun uv =>
        (8 : ℚ) • wTildePoly ((4 + uv.1 + uv.2 : ℕ) : ℤ) ((1 + uv.1 : ℕ) : ℤ)) := by
      ext n; simp [psSumNat2, Finset.mul_sum]
    rw [hsm, show (fun uv : ℕ × ℕ =>
        (8 : ℚ) • wTildePoly ((4 + uv.1 + uv.2 : ℕ) : ℤ) ((1 + uv.1 : ℕ) : ℤ)) = _ from
      funext (fun uv => wTildePoly_cone_eval uv.1 uv.2),
      psSumNat2_add, psSumNat2_add, psSumNat2_add, psSumNat2_add,
      psSumNat2_const_mul_moment 0 0, psSumNat2_const_mul_moment 0 1,
      psSumNat2_const_mul_moment 1 0, psSumNat2_const_mul_moment 1 1,
      psSumNat2_const_mul_moment 2 0]
  rw [wTildePoly_fin6_eval, hray1, hray234, hcone]
  have hm30 : (1 - X ^ 3) ^ 2 * momentSeries 3 0 = 1 - X ^ 3 := by
    calc
      (1 - X ^ 3) ^ 2 * momentSeries 3 0
        = (1 - X ^ 3) * ((1 - X ^ 3) * momentSeries 3 0) := by ring
      _ = (1 - X ^ 3) * 1 := by rw [one_sub_X_pow_mul_momentSeries_zero (by omega : 1 ≤ 3)]
      _ = 1 - X ^ 3 := mul_one _
  have hm31 : (1 - X ^ 3) ^ 2 * momentSeries 3 1 = X ^ 3 :=
    one_sub_X_pow_sq_mul_momentSeries_one (by omega : 1 ≤ 3)
  have hm40 : (1 - X ^ 4) ^ 4 * momentSeries 4 0 = (1 - X ^ 4) ^ 3 := by
    calc
      (1 - X ^ 4) ^ 4 * momentSeries 4 0
        = (1 - X ^ 4) ^ 3 * ((1 - X ^ 4) * momentSeries 4 0) := by ring
      _ = (1 - X ^ 4) ^ 3 * 1 := by rw [one_sub_X_pow_mul_momentSeries_zero (by omega : 1 ≤ 4)]
      _ = (1 - X ^ 4) ^ 3 := mul_one _
  have hm41 : (1 - X ^ 4) ^ 4 * momentSeries 4 1 = X ^ 4 * (1 - X ^ 4) ^ 2 := by
    calc
      (1 - X ^ 4) ^ 4 * momentSeries 4 1
        = (1 - X ^ 4) ^ 2 * ((1 - X ^ 4) ^ 2 * momentSeries 4 1) := by ring
      _ = (1 - X ^ 4) ^ 2 * X ^ 4 := by
          rw [one_sub_X_pow_sq_mul_momentSeries_one (by omega : 1 ≤ 4)]
      _ = X ^ 4 * (1 - X ^ 4) ^ 2 := by ring
  have hm42 : (1 - X ^ 4) ^ 4 * momentSeries 4 2 = X ^ 4 * (1 + X ^ 4) * (1 - X ^ 4) := by
    calc
      (1 - X ^ 4) ^ 4 * momentSeries 4 2
        = (1 - X ^ 4) * ((1 - X ^ 4) ^ 3 * momentSeries 4 2) := by ring
      _ = (1 - X ^ 4) * (X ^ 4 * (1 + X ^ 4)) := by
          rw [one_sub_X_pow_cube_mul_momentSeries_two (by omega : 1 ≤ 4)]
      _ = X ^ 4 * (1 + X ^ 4) * (1 - X ^ 4) := by ring
  have hm43 : (1 - X ^ 4) ^ 4 * momentSeries 4 3 = X ^ 4 * (1 + 4 * X ^ 4 + X ^ 8) := by
    simpa [X] using one_sub_X_pow_four_mul_momentSeries_three (by omega : 1 ≤ 4)
  set F6 : PowerSeries ℚ :=
    (1 - X) ^ 5 * (1 + X) ^ 3 *
      (8 - 16 * X - 40 * X ^ 2 + 96 * X ^ 3 + 120 * X ^ 4 - 304 * X ^ 5 - 192 * X ^ 6 +
        336 * X ^ 7 + 224 * X ^ 8 - 128 * X ^ 9 - 104 * X ^ 10 + 16 * X ^ 11 + 16 * X ^ 12)
  set R10 : PowerSeries ℚ := X ^ 5 * (1 - X) ^ 8 * (1 + X) ^ 4 * (-32 - 16 * X ^ 2 + 16 * X ^ 4)
  set R11 : PowerSeries ℚ := X ^ 5 * (1 - X) ^ 9 * (1 + X) ^ 5 * (-8 - 8 * X ^ 2)
  set R40 : PowerSeries ℚ :=
    X ^ 6 * (1 - X) ^ 6 * (1 + X) ^ 4 *
      (-128 + 544 * X + 128 * X ^ 2 - 1072 * X ^ 3 - 288 * X ^ 4 +
        720 * X ^ 5 + 256 * X ^ 6 - 160 * X ^ 7 - 64 * X ^ 8)
  set R41 : PowerSeries ℚ :=
    X ^ 6 * (1 - X) ^ 7 * (1 + X) ^ 5 *
      (-96 + 552 * X + 48 * X ^ 2 - 728 * X ^ 3 - 128 * X ^ 4 + 240 * X ^ 5 + 64 * X ^ 6)
  set R42 : PowerSeries ℚ :=
    X ^ 6 * (1 - X) ^ 8 * (1 + X) ^ 6 * (-16 + 168 * X - 112 * X ^ 3 - 16 * X ^ 4)
  set R43 : PowerSeries ℚ := 16 * X ^ 7 * (1 - X) ^ 9 * (1 + X) ^ 7
  set C00 : PowerSeries ℚ := 8 * X ^ 9 * (1 - X) ^ 8 * (1 + X) ^ 4 * (-20 + 12 * X ^ 2)
  set C01 : PowerSeries ℚ := 8 * X ^ 9 * (1 - X) ^ 9 * (1 + X) ^ 5 * (-4)
  set C10 : PowerSeries ℚ := 8 * X ^ 9 * (1 - X) ^ 9 * (1 + X) ^ 5 * (-14 + 6 * X ^ 2)
  set C11 : PowerSeries ℚ := 8 * X ^ 9 * (1 - X) ^ 10 * (1 + X) ^ 6 * (-2)
  have hclear_all :
      (1 - X ^ 3) ^ 2 * (1 - X ^ 4) ^ 4 *
        (F6 + (R10 * momentSeries 3 0 + R11 * momentSeries 3 1) +
          (R40 * momentSeries 4 0 + R41 * momentSeries 4 1 +
            R42 * momentSeries 4 2 + R43 * momentSeries 4 3) +
          (C00 * (momentSeries 4 0 * momentSeries 3 0) +
           C01 * (momentSeries 4 0 * momentSeries 3 1) +
           C10 * (momentSeries 4 1 * momentSeries 3 0) +
           C11 * (momentSeries 4 1 * momentSeries 3 1) +
           C11 * (momentSeries 4 2 * momentSeries 3 0))) =
      (1 - X ^ 3) ^ 2 * (1 - X ^ 4) ^ 4 * F6 +
      (1 - X ^ 4) ^ 4 * (R10 * ((1 - X ^ 3) ^ 2 * momentSeries 3 0) +
        R11 * ((1 - X ^ 3) ^ 2 * momentSeries 3 1)) +
      (1 - X ^ 3) ^ 2 * (R40 * ((1 - X ^ 4) ^ 4 * momentSeries 4 0) +
        R41 * ((1 - X ^ 4) ^ 4 * momentSeries 4 1) +
        R42 * ((1 - X ^ 4) ^ 4 * momentSeries 4 2) +
        R43 * ((1 - X ^ 4) ^ 4 * momentSeries 4 3)) +
      (C00 * ((1 - X ^ 4) ^ 4 * momentSeries 4 0) * ((1 - X ^ 3) ^ 2 * momentSeries 3 0) +
       C01 * ((1 - X ^ 4) ^ 4 * momentSeries 4 0) * ((1 - X ^ 3) ^ 2 * momentSeries 3 1) +
       C10 * ((1 - X ^ 4) ^ 4 * momentSeries 4 1) * ((1 - X ^ 3) ^ 2 * momentSeries 3 0) +
       C11 * ((1 - X ^ 4) ^ 4 * momentSeries 4 1) * ((1 - X ^ 3) ^ 2 * momentSeries 3 1) +
       C11 * ((1 - X ^ 4) ^ 4 * momentSeries 4 2) * ((1 - X ^ 3) ^ 2 * momentSeries 3 0)) := by
    ring
  rw [hclear_all, hm30, hm31, hm40, hm41, hm42, hm43]
  dsimp [F6, R10, R11, R40, R41, R42, R43, C00, C01, C10, C11, U, N2, X]
  ring

private lemma nonneg_coeff_mul {A B : PowerSeries ℚ}
    (hA : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n A)
    (hB : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n B) :
    ∀ n : ℕ, 0 ≤ PowerSeries.coeff n (A * B) := by
  intro n
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun p _ => mul_nonneg (hA p.1) (hB p.2)

private lemma nonneg_coeff_pow {A : PowerSeries ℚ}
    (hA : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n A) :
    ∀ (r n : ℕ), 0 ≤ PowerSeries.coeff n (A ^ r)
  | 0, n => by
    rw [pow_zero, PowerSeries.coeff_one]
    split_ifs <;> norm_num
  | r + 1, n => by
    rw [pow_succ]
    exact nonneg_coeff_mul (nonneg_coeff_pow hA r) hA n

private lemma odd_coeff_zero_mul {A B : PowerSeries ℚ}
    (hA : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) A = 0)
    (hB : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) B = 0) :
    ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) (A * B) = 0 := by
  intro m
  rw [PowerSeries.coeff_mul]
  apply Finset.sum_eq_zero
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  by_cases h1 : p.1 % 2 = 0
  · have h2 : p.2 = 2 * (p.2 / 2) + 1 := by omega
    rw [h2, hB (p.2 / 2), mul_zero]
  · have h1' : p.1 = 2 * (p.1 / 2) + 1 := by omega
    rw [h1', hA (p.1 / 2), zero_mul]

private lemma odd_coeff_zero_pow {A : PowerSeries ℚ}
    (hA : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) A = 0) :
    ∀ (r m : ℕ), PowerSeries.coeff (2 * m + 1) (A ^ r) = 0
  | 0, m => by
    rw [pow_zero, PowerSeries.coeff_one]
    simp
  | r + 1, m => by
    rw [pow_succ]
    exact odd_coeff_zero_mul (odd_coeff_zero_pow hA r) hA m

/-- **Theorem 6C (Odd-Parity Phase Transition of `H_2(t)` at `n = 7`)**:
The odd coefficients `[t^{2m+1}] H_2(t)` vanish for `2m + 1 ∈ {1, 3, 5}`, jump to
`[t^7] H_2(t) = 2`, `[t^9] H_2(t) = 10`, `[t^{11}] H_2(t) = 36`, and satisfy
`0 < [t^{2m+1}] H_2(t)` for every integer `m ≥ 3`. -/
theorem question_2_1_N2_odd_phase_transition :
    PowerSeries.coeff 1 H2Series = 0 ∧
    PowerSeries.coeff 3 H2Series = 0 ∧
    PowerSeries.coeff 5 H2Series = 0 ∧
    PowerSeries.coeff 7 H2Series = 2 ∧
    PowerSeries.coeff 9 H2Series = 10 ∧
    PowerSeries.coeff 11 H2Series = 36 ∧
    ∀ m ≥ 3, 0 < PowerSeries.coeff (2 * m + 1) H2Series := by
  let X : PowerSeries ℚ := PowerSeries.X
  let Qeven : PowerSeries ℚ := (1 - X ^ 2) ^ 3 * (1 - X ^ 4) ^ 4 * (1 - X ^ 6) ^ 3
  let Peven : PowerSeries ℚ :=
    1 + 2 * X ^ 4 + 3 * X ^ 8 + 3 * X ^ 12 + 2 * X ^ 16 + X ^ 20
  let Podd : PowerSeries ℚ :=
    2 * X ^ 7 + 4 * X ^ 9 + 4 * X ^ 11 + 2 * X ^ 13
  let Rinv : PowerSeries ℚ :=
    momentSeries 2 0 ^ 2 * momentSeries 4 0 ^ 4 * momentSeries 6 0 ^ 3
  let Dinv : PowerSeries ℚ := momentSeries 2 0 * Rinv
  have hQeven_H2 : Qeven * H2Series = Peven + Podd := by
    have hmul :
        Qeven * H2Series =
          (1 + X ^ 3) ^ 2 *
            (((1 - X ^ 2) ^ 3 * (1 - X ^ 3) ^ 2 * (1 - X ^ 4) ^ 4 * (1 - X ^ 6)) * H2Series) := by
      dsimp [Qeven]; ring
    rw [hmul, question_2_1_N2_rational_gf]
    dsimp [Peven, Podd, X]
    ring
  have hQeven_Dinv : Qeven * Dinv = 1 := by
    have h2 : (1 - X ^ 2) * momentSeries 2 0 = 1 :=
      one_sub_X_pow_mul_momentSeries_zero (by omega : 1 ≤ 2)
    have h4 : (1 - X ^ 4) * momentSeries 4 0 = 1 :=
      one_sub_X_pow_mul_momentSeries_zero (by omega : 1 ≤ 4)
    have h6 : (1 - X ^ 6) * momentSeries 6 0 = 1 :=
      one_sub_X_pow_mul_momentSeries_zero (by omega : 1 ≤ 6)
    dsimp [Qeven, Dinv, Rinv]
    calc
      ((1 - X ^ 2) ^ 3 * (1 - X ^ 4) ^ 4 * (1 - X ^ 6) ^ 3) *
          (momentSeries 2 0 *
            (momentSeries 2 0 ^ 2 * momentSeries 4 0 ^ 4 * momentSeries 6 0 ^ 3))
        = ((1 - X ^ 2) * momentSeries 2 0) ^ 3 *
            ((1 - X ^ 4) * momentSeries 4 0) ^ 4 *
            ((1 - X ^ 6) * momentSeries 6 0) ^ 3 := by ring
      _ = 1 := by rw [h2, h4, h6]; ring
  have hQeven0 : PowerSeries.coeff 0 Qeven = 1 := by
    dsimp [Qeven, X]
    simp [map_mul, map_pow, map_sub]
  have hH2_eq : H2Series = Peven * Dinv + Podd * Dinv := by
    apply powerSeries_cancel_left_of_coeff_zero_one hQeven0
    calc
      Qeven * H2Series = Peven + Podd := hQeven_H2
      _ = (Peven + Podd) * 1 := (mul_one _).symm
      _ = (Peven + Podd) * (Qeven * Dinv) := by rw [hQeven_Dinv]
      _ = Qeven * (Peven * Dinv + Podd * Dinv) := by ring
  have hmom_nonneg : ∀ k : ℕ, ∀ n : ℕ, 0 ≤ PowerSeries.coeff n (momentSeries k 0) := by
    intro k n
    simp only [momentSeries, PowerSeries.coeff_mk, pow_zero, Nat.cast_one]
    split_ifs <;> norm_num
  have hRinv_nonneg : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n Rinv := by
    dsimp [Rinv]
    exact nonneg_coeff_mul
      (nonneg_coeff_mul
        (nonneg_coeff_pow (hmom_nonneg 2) 2)
        (nonneg_coeff_pow (hmom_nonneg 4) 4))
      (nonneg_coeff_pow (hmom_nonneg 6) 3)
  have hDinv_nonneg : ∀ n : ℕ, 0 ≤ PowerSeries.coeff n Dinv :=
    nonneg_coeff_mul (hmom_nonneg 2) hRinv_nonneg
  have hRinv0 : PowerSeries.coeff 0 Rinv = 1 := by
    have hm0 : ∀ k : ℕ, 1 ≤ k → PowerSeries.constantCoeff (momentSeries k 0) = 1 := by
      intro k hk
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp only [momentSeries, PowerSeries.coeff_mk, pow_zero, Nat.cast_one]
      have hpos : 0 < k := by omega
      simp [hpos]
    dsimp [Rinv]
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    simp only [map_mul, map_pow, hm0 2 (by omega), hm0 4 (by omega), hm0 6 (by omega)]
    norm_num
  have hDinv_even_ge_one : ∀ r : ℕ, 1 ≤ PowerSeries.coeff (2 * r) Dinv := by
    intro r
    dsimp [Dinv]
    rw [PowerSeries.coeff_mul]
    have hmem : (2 * r, 0) ∈ Finset.antidiagonal (2 * r) := by simp
    rw [← Finset.insert_erase hmem, Finset.sum_insert (Finset.notMem_erase _ _)]
    have hfirst : PowerSeries.coeff (2 * r) (momentSeries 2 0) * PowerSeries.coeff 0 Rinv = 1 := by
      rw [hRinv0, mul_one]
      simp [momentSeries]
    have hrest : 0 ≤ ∑ p ∈ (Finset.antidiagonal (2 * r)).erase (2 * r, 0),
        PowerSeries.coeff p.1 (momentSeries 2 0) * PowerSeries.coeff p.2 Rinv :=
      Finset.sum_nonneg fun p _ => mul_nonneg (hmom_nonneg 2 p.1) (hRinv_nonneg p.2)
    linarith
  have hmom_odd : ∀ k : ℕ, 1 ≤ k →
      ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) (momentSeries (2 * k) 0) = 0 := by
    intro k _ m
    simp only [momentSeries, PowerSeries.coeff_mk]
    have hnd : ¬ (2 * k ∣ 2 * m + 1) := by
      rintro ⟨q, hq⟩
      have hev : 2 * (k * q) = 2 * m + 1 := by rw [← mul_assoc]; exact hq.symm
      omega
    simp [hnd]
  have hDinv_odd : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) Dinv = 0 := by
    dsimp [Dinv, Rinv]
    exact odd_coeff_zero_mul (hmom_odd 1 (by omega))
      (odd_coeff_zero_mul
        (odd_coeff_zero_mul
          (odd_coeff_zero_pow (hmom_odd 1 (by omega)) 2)
          (odd_coeff_zero_pow (hmom_odd 2 (by omega)) 4))
        (odd_coeff_zero_pow (hmom_odd 3 (by omega)) 3))
  have hPeven_odd : ∀ m : ℕ, PowerSeries.coeff (2 * m + 1) Peven = 0 := by
    intro m
    have hXodd : ∀ r : ℕ, PowerSeries.coeff (2 * m + 1) (X ^ (2 * r)) = 0 := by
      intro r
      dsimp [X]
      rw [PowerSeries.coeff_X_pow]
      simp; omega
    have h1 : PowerSeries.coeff (2 * m + 1) (1 : PowerSeries ℚ) = 0 := by simp
    have hexp :
        Peven = 1 + (2 : ℚ) • (X ^ (2 * 2)) + (3 : ℚ) • (X ^ (2 * 4)) +
          (3 : ℚ) • (X ^ (2 * 6)) + (2 : ℚ) • (X ^ (2 * 8)) + X ^ (2 * 10) := by
      dsimp [Peven]
      simp only [Algebra.smul_def, map_ofNat]
    rw [hexp]
    simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, h1, hXodd, mul_zero, add_zero]
  have hH2_odd_formula : ∀ m : ℕ,
      PowerSeries.coeff (2 * m + 1) H2Series =
        2 * (if 7 ≤ 2 * m + 1 then PowerSeries.coeff (2 * m + 1 - 7) Dinv else 0) +
        4 * (if 9 ≤ 2 * m + 1 then PowerSeries.coeff (2 * m + 1 - 9) Dinv else 0) +
        4 * (if 11 ≤ 2 * m + 1 then PowerSeries.coeff (2 * m + 1 - 11) Dinv else 0) +
        2 * (if 13 ≤ 2 * m + 1 then PowerSeries.coeff (2 * m + 1 - 13) Dinv else 0) := by
    intro m
    rw [hH2_eq, map_add, odd_coeff_zero_mul hPeven_odd hDinv_odd m, zero_add]
    have hexp :
        Podd * Dinv =
          (2 : ℚ) • (X ^ 7 * Dinv) + (4 : ℚ) • (X ^ 9 * Dinv) +
          (4 : ℚ) • (X ^ 11 * Dinv) + (2 : ℚ) • (X ^ 13 * Dinv) := by
      dsimp [Podd]
      simp only [Algebra.smul_def, map_ofNat]
      ring
    rw [hexp]
    simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul, X,
      coeff_shift_mul 7 (2 * m + 1) Dinv,
      coeff_shift_mul 9 (2 * m + 1) Dinv,
      coeff_shift_mul 11 (2 * m + 1) Dinv,
      coeff_shift_mul 13 (2 * m + 1) Dinv]
  have hD0 : PowerSeries.coeff 0 Dinv = 1 := by
    dsimp [Dinv]
    rw [PowerSeries.coeff_mul]
    have hant0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    rw [hant0, Finset.sum_singleton, hRinv0, mul_one]
    simp [momentSeries]
  have hQeven_expand :
      Qeven * Dinv =
        Dinv - (3 : ℚ) • (X ^ 2 * Dinv) - (1 : ℚ) • (X ^ 4 * Dinv) +
        X ^ 6 * ((8 + 3 * X ^ 2 - 11 * X ^ 4 - 16 * X ^ 6 + 15 * X ^ 8 +
          28 * X ^ 10 - 9 * X ^ 12 - 30 * X ^ 14 - 9 * X ^ 16 + 28 * X ^ 18 +
          15 * X ^ 20 - 16 * X ^ 22 - 11 * X ^ 24 + 3 * X ^ 26 + 8 * X ^ 28 -
          X ^ 30 - 3 * X ^ 32 + X ^ 34) * Dinv) := by
    dsimp [Qeven]
    simp only [Algebra.smul_def, map_ofNat, map_one]
    ring
  have hD2 : PowerSeries.coeff 2 Dinv = 3 := by
    have hc := congrArg (PowerSeries.coeff 2) hQeven_Dinv
    rw [hQeven_expand] at hc
    simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul, X,
      coeff_shift_mul 2 2 Dinv, coeff_shift_mul 4 2 Dinv,
      coeff_shift_mul 6 2, PowerSeries.coeff_one] at hc
    norm_num [hD0] at hc
    linarith
  have hD4 : PowerSeries.coeff 4 Dinv = 10 := by
    have hc := congrArg (PowerSeries.coeff 4) hQeven_Dinv
    rw [hQeven_expand] at hc
    simp only [map_add, map_sub, PowerSeries.coeff_smul, smul_eq_mul, X,
      coeff_shift_mul 2 4 Dinv, coeff_shift_mul 4 4 Dinv,
      coeff_shift_mul 6 4, PowerSeries.coeff_one] at hc
    norm_num [hD0, hD2] at hc
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using hH2_odd_formula 0
  · simpa using hH2_odd_formula 1
  · simpa using hH2_odd_formula 2
  · have h := hH2_odd_formula 3
    norm_num [hD0] at h
    exact h
  · have h := hH2_odd_formula 4
    norm_num [hD0, hD2] at h
    exact h
  · have h := hH2_odd_formula 5
    norm_num [hD0, hD2, hD4] at h
    exact h
  · intro m hm3
    rw [hH2_odd_formula m]
    have h7 : 7 ≤ 2 * m + 1 := by omega
    rw [ite_eq_left_iff.mpr (fun h => False.elim (h h7))]
    have hev : 2 * m + 1 - 7 = 2 * (m - 3) := by omega
    rw [hev]
    have hge1 : 1 ≤ PowerSeries.coeff (2 * (m - 3)) Dinv := hDinv_even_ge_one (m - 3)
    have hn9 : 0 ≤ (if 9 ≤ 2 * m + 1 then PowerSeries.coeff (2 * m + 1 - 9) Dinv else 0) := by
      split_ifs <;> [exact hDinv_nonneg _; exact le_rfl]
    have hn11 : 0 ≤ (if 11 ≤ 2 * m + 1 then PowerSeries.coeff (2 * m + 1 - 11) Dinv else 0) := by
      split_ifs <;> [exact hDinv_nonneg _; exact le_rfl]
    have hn13 : 0 ≤ (if 13 ≤ 2 * m + 1 then PowerSeries.coeff (2 * m + 1 - 13) Dinv else 0) := by
      split_ifs <;> [exact hDinv_nonneg _; exact le_rfl]
    linarith

/-! ### Theorem 7: Amdeberhan's `q`-Series Conjecture 6.2 -/

/-- Formal power series `q^k / (1 + q^k) = ∑_{m ≥ 1} (-1)^{m-1} q^{m k}` in `ℚ⟦q⟧`. -/
def gPartSeries (k : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun d =>
    if 0 < k ∧ 0 < d ∧ k ∣ d then (-1 : ℚ) ^ (d / k - 1) else 0

/-- Verification of the defining rational identity `(1 + q^k) · gPartSeries k = q^k` for `k > 0`. -/
theorem one_add_X_pow_mul_gPartSeries {k : ℕ} (hk : 0 < k) :
    (1 + (PowerSeries.X : PowerSeries ℚ) ^ k) * gPartSeries k =
      (PowerSeries.X : PowerSeries ℚ) ^ k := by
  ext d
  rw [add_mul, one_mul, map_add, coeff_shift_mul k d (gPartSeries k), PowerSeries.coeff_X_pow]
  simp only [gPartSeries, PowerSeries.coeff_mk]
  by_cases hkd : d = k
  · subst hkd
    have hself : d / d = 1 := Nat.div_self hk
    simp [hk, hself]
  · simp only [hkd, ↓reduceIte]
    by_cases hle : k ≤ d
    · simp only [hle, ↓reduceIte]
      have hsub_pos : 0 < d - k := by omega
      have hd_pos : 0 < d := by omega
      by_cases hdvd : k ∣ d
      · obtain ⟨m, rfl⟩ := hdvd
        have hm2 : 2 ≤ m := by
          by_contra hlt
          have hm1 : m = 0 ∨ m = 1 := by omega
          rcases hm1 with rfl | rfl <;> omega
        have hdvd_sub : k ∣ k * m - k := ⟨m - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩
        have hdiv1 : (k * m) / k = m := Nat.mul_div_right m hk
        have hdiv2 : (k * m - k) / k = m - 1 := by
          have heq : k * m - k = k * (m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          rw [heq, Nat.mul_div_right _ hk]
        simp only [hk, hd_pos, hsub_pos, dvd_mul_right, hdvd_sub, and_self, ↓reduceIte,
          hdiv1, hdiv2]
        set r := m - 2
        have hr1 : m - 1 = r + 1 := by dsimp [r]; omega
        have hr2 : m - 1 - 1 = r := by dsimp [r]; omega
        rw [hr2, hr1, pow_succ]
        ring
      · have hndvd_sub : ¬ (k ∣ d - k) := by
          intro h
          apply hdvd
          have heq : d = (d - k) + k := by omega
          rw [heq]
          exact dvd_add h (dvd_refl k)
        simp [hdvd, hndvd_sub]
    · simp only [hle, ↓reduceIte, add_zero]
      by_cases hd0 : d = 0
      · subst hd0; simp
      · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
        have hnd : ¬ (k ∣ d) := fun h => hle (Nat.le_of_dvd hd_pos h)
        simp [hnd]

/-- Partition `q`-series `g_λ(q) = ∏_{k ∈ λ} q^k / (1 + q^k)` of Conjecture 6.2. -/
def gLambdaSeries {n : ℕ} (lam : Partition n) : PowerSeries ℚ :=
  (lam.parts.map gPartSeries).prod

lemma gLambdaSeries_coeff_eq_zero_of_lt {n : ℕ} (lam : Partition n) :
    ∀ {d : ℕ}, d < n → PowerSeries.coeff d (gLambdaSeries lam) = 0 := by
  have hlist :
      ∀ (L : List ℕ), (∀ k ∈ L, 0 < k) →
        ∀ d < L.sum, PowerSeries.coeff d ((L.map gPartSeries).prod) = 0 := by
    intro L
    induction L with
    | nil =>
      intro _ d hd; simp at hd
    | cons k tl ih =>
      intro hpos d hd
      have hk : 0 < k := hpos k List.mem_cons_self
      have htl : ∀ x ∈ tl, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem k hx)
      simp only [List.sum_cons, List.map_cons, List.prod_cons, PowerSeries.coeff_mul] at hd ⊢
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp1 : p.1 < k
      · have hz1 : PowerSeries.coeff p.1 (gPartSeries k) = 0 := by
          simp only [gPartSeries, PowerSeries.coeff_mk]
          by_cases hp10 : p.1 = 0
          · simp [hp10]
          · have hnd : ¬ (k ∣ p.1) :=
              fun h => (not_le.mpr hp1) (Nat.le_of_dvd (Nat.pos_of_ne_zero hp10) h)
            simp [hnd]
        rw [hz1, zero_mul]
      · have hp2 : p.2 < tl.sum := by omega
        rw [ih htl p.2 hp2, mul_zero]
  intro d hd
  unfold gLambdaSeries
  rw [← lam.sum_eq] at hd
  exact hlist lam.parts lam.pos d hd

/-- Left-hand `q`-series of Amdeberhan's Conjecture 6.2 (Hemmer–Straub–Westrem, Eq. (6.2)). -/
def amdeberhanQSeriesLHS (N : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun d =>
    ∑ n ∈ Finset.range (d + 1),
      ∑ lam : Partition n,
        ((amdeberhanLHS N lam : ℚ) / (zLambda lam : ℚ)) *
          PowerSeries.coeff d (gLambdaSeries lam)

/-- Right-hand `q`-series of Amdeberhan's Conjecture 6.2 (Hemmer–Straub–Westrem, Eq. (6.2)). -/
def amdeberhanQSeriesRHS (N : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun d =>
    ∑ n ∈ Finset.range (d + 1),
      ∑ lam : Partition n,
        ((amdeberhanRHS N lam : ℚ) / (zLambda lam : ℚ)) *
          PowerSeries.coeff d (gLambdaSeries lam)

/-- Truncation invariance of `amdeberhanQSeriesLHS` for any cutoff `M ≥ d` (since `g_λ(q) = O(q^{|λ|})`). -/
lemma coeff_amdeberhanQSeriesLHS_eq_range (N d M : ℕ) (hM : d ≤ M) :
    PowerSeries.coeff d (amdeberhanQSeriesLHS N) =
      ∑ n ∈ Finset.range (M + 1),
        ∑ lam : Partition n,
          ((amdeberhanLHS N lam : ℚ) / (zLambda lam : ℚ)) *
            PowerSeries.coeff d (gLambdaSeries lam) := by
  simp only [amdeberhanQSeriesLHS, PowerSeries.coeff_mk]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro n _ hnot
  rw [Finset.mem_range] at hnot
  apply Finset.sum_eq_zero
  intro lam _
  rw [gLambdaSeries_coeff_eq_zero_of_lt lam (by omega), mul_zero]

/-- **Theorem 7A (Complete Proof of Amdeberhan's `q`-Series Conjecture 6.2 at `N = 1`)**:
`amdeberhanQSeriesLHS 1 = amdeberhanQSeriesRHS 1` identically to all orders in `ℚ⟦q⟧`. -/
theorem conjecture_6_2_N1 :
    amdeberhanQSeriesLHS 1 = amdeberhanQSeriesRHS 1 := by
  ext d
  simp only [amdeberhanQSeriesLHS, amdeberhanQSeriesRHS, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro lam _
  rw [conjecture_2_3_all_partitions lam]

/-- **Theorem 7B (Complete Proof of Amdeberhan's `q`-Series Conjecture 6.2 at `N = 2`)**:
`amdeberhanQSeriesLHS 2 = amdeberhanQSeriesRHS 2` identically to all orders in `ℚ⟦q⟧`. -/
theorem conjecture_6_2_N2 :
    amdeberhanQSeriesLHS 2 = amdeberhanQSeriesRHS 2 := by
  ext d
  simp only [amdeberhanQSeriesLHS, amdeberhanQSeriesRHS, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro lam _
  rw [question_2_2_N2_all_partitions lam]

/-- **Theorem 7C (Universal Sharp Threshold for Amdeberhan's `q`-Series Conjecture 6.2)**:
For every `N ≥ 0` and every degree `d ≤ 2N + 1`,
`[q^d] amdeberhanQSeriesLHS N = [q^d] amdeberhanQSeriesRHS N`. -/
theorem conjecture_6_2_below_threshold (N d : ℕ) (hd : d ≤ 2 * N + 1) :
    PowerSeries.coeff d (amdeberhanQSeriesLHS N) =
      PowerSeries.coeff d (amdeberhanQSeriesRHS N) := by
  simp only [amdeberhanQSeriesLHS, amdeberhanQSeriesRHS, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro n hn
  rw [Finset.mem_range] at hn
  apply Finset.sum_congr rfl
  intro lam _
  rw [amdeberhan_eq_below_threshold N (by omega) lam]

/-! ### Theorem 7D: General-Rank Langlands-Dual Adjoint Infinite `q`-Product Representations -/

private lemma list_map_sum_eq_finset_sum {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (f : α → M) : ∀ {L : List α}, L.Nodup → (L.map f).sum = ∑ x ∈ L.toFinset, f x
  | [], _ => by simp
  | a :: tl, hnd => by
    rw [List.nodup_cons] at hnd
    have ha : a ∉ tl.toFinset := by simpa using hnd.1
    simp [Finset.sum_insert ha, list_map_sum_eq_finset_sum f hnd.2]

private lemma list_map_flatMap_sum {α β M : Type*} [AddCommMonoid M]
    (L : List α) (h : α → List β) (g : β → M) :
    ((L.flatMap h).map g).sum = (L.map fun a => ((h a).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma list_map_sum_finRange {N : ℕ} {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ((List.finRange N).map f).sum = ∑ a : Fin N, f a := by
  have hnd : (List.finRange N).Nodup := List.nodup_finRange N
  have hto : (List.finRange N).toFinset = (Finset.univ : Finset (Fin N)) := by
    ext a; simp
  rw [← hto]
  exact list_map_sum_eq_finset_sum f hnd

/-- Ordered coordinate pairs `(a, b) ∈ Fin N × Fin N` with `a < b`. -/
def finPairsLt (N : ℕ) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun a =>
    ((List.finRange N).filter fun b => decide (a < b)).map fun b => (a, b)

private lemma list_map_sum_finPairsLt {N : ℕ} {M : Type*} [AddCommMonoid M]
    (g : Fin N × Fin N → M) :
    ((finPairsLt N).map g).sum =
      ∑ a : Fin N, ∑ b ∈ (Finset.univ : Finset (Fin N)).filter (fun b => a < b), g (a, b) := by
  unfold finPairsLt
  rw [list_map_flatMap_sum, list_map_sum_finRange]
  apply Finset.sum_congr rfl
  intro a _
  rw [List.map_map]
  have hnd : ((List.finRange N).filter fun b => decide (a < b)).Nodup :=
    (List.nodup_finRange N).filter _
  have hto : ((List.finRange N).filter fun b => decide (a < b)).toFinset =
      (Finset.univ : Finset (Fin N)).filter (fun b => a < b) := by
    ext b; simp
  rw [← hto]
  exact list_map_sum_eq_finset_sum (g ∘ fun b => (a, b)) hnd

/-- Shared cross-roots `{± e_a ± e_b : 0 ≤ a < b < N}` of types `B_N` and `C_N` (`2 N (N - 1)` roots). -/
def crossRootList (N : ℕ) : List (Fin N → ℤ) :=
  (finPairsLt N).flatMap fun p =>
    [Pi.single p.1 1 + Pi.single p.2 1,
     Pi.single p.1 1 + Pi.single p.2 (-1),
     Pi.single p.1 (-1) + Pi.single p.2 1,
     Pi.single p.1 (-1) + Pi.single p.2 (-1)]

/-- Short axial roots `{± e_a : 0 ≤ a < N}` of type `B_N`. -/
def bShortRootList (N : ℕ) : List (Fin N → ℤ) :=
  (List.finRange N).flatMap fun a => [Pi.single a 1, Pi.single a (-1)]

/-- Long axial roots `{± 2 e_a : 0 ≤ a < N}` of type `C_N`. -/
def cLongRootList (N : ℕ) : List (Fin N → ℤ) :=
  (List.finRange N).flatMap fun a => [Pi.single a 2, Pi.single a (-2)]

/-- Complete root list `Φ(B_N)` of `SO(2N+1)` (`2 N^2` nonzero roots). -/
def phiBList (N : ℕ) : List (Fin N → ℤ) :=
  bShortRootList N ++ crossRootList N

/-- Complete root list `Φ(C_N)` of `USp(2N)` (`2 N^2` nonzero roots). -/
def phiCList (N : ℕ) : List (Fin N → ℤ) :=
  cLongRootList N ++ crossRootList N

/-- Full adjoint weight list of `𝔰𝔬_{2N+1}` (`N` Cartan zero weights together with `Φ(B_N)`). -/
def orthAdjointList (N : ℕ) : List (Fin N → ℤ) :=
  List.replicate N 0 ++ phiBList N

/-- Full adjoint weight list of `𝔰𝔭_{2N}` (`N` Cartan zero weights together with `Φ(C_N)`). -/
def sympAdjointList (N : ℕ) : List (Fin N → ℤ) :=
  List.replicate N 0 ++ phiCList N

private lemma sq_sum_fin {N : ℕ} {R : Type*} [CommRing R] (c : Fin N → R) :
    (∑ a : Fin N, c a) ^ 2 =
      (∑ a : Fin N, c a ^ 2) +
        ∑ a : Fin N, ∑ b ∈ (Finset.univ : Finset (Fin N)).filter (fun b => a < b),
          2 * (c a * c b) := by
  rw [sq, Finset.sum_mul]
  have hrow : ∀ a : Fin N,
      c a * (∑ b : Fin N, c b) =
        c a ^ 2 +
          (∑ b ∈ (Finset.univ : Finset (Fin N)).filter (fun b => a < b), c a * c b) +
          (∑ b ∈ (Finset.univ : Finset (Fin N)).filter (fun b => b < a), c a * c b) := by
    intro a
    rw [Finset.mul_sum]
    have h1 := (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin N))
      (fun b : Fin N => b = a) (fun b => c a * c b)).symm
    rw [h1]
    have heq_a : (Finset.univ : Finset (Fin N)).filter (fun b => b = a) = {a} := by
      ext b; simp
    rw [heq_a, Finset.sum_singleton, ← sq]
    have h2 := (Finset.sum_filter_add_sum_filter_not
      ((Finset.univ : Finset (Fin N)).filter (fun b => ¬ b = a))
      (fun b : Fin N => a < b) (fun b => c a * c b)).symm
    rw [h2, Finset.filter_filter, Finset.filter_filter]
    have hf1 : (Finset.univ : Finset (Fin N)).filter (fun b => ¬ b = a ∧ a < b) =
        (Finset.univ : Finset (Fin N)).filter (fun b => a < b) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.2, fun h => ⟨ne_of_gt h, h⟩⟩
    have hf2 : (Finset.univ : Finset (Fin N)).filter (fun b => ¬ b = a ∧ ¬ a < b) =
        (Finset.univ : Finset (Fin N)).filter (fun b => b < a) := by
      ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hnlt⟩
        exact lt_of_le_of_ne (not_lt.mp hnlt) hne
      · intro hlt
        exact ⟨ne_of_lt hlt, not_lt_of_gt hlt⟩
    rw [hf1, hf2, add_assoc]
  simp_rw [hrow]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  have hswap :
      (∑ a : Fin N, ∑ b ∈ (Finset.univ : Finset (Fin N)).filter (fun b => b < a), c a * c b) =
        ∑ a : Fin N, ∑ b ∈ (Finset.univ : Finset (Fin N)).filter (fun b => a < b), c a * c b := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    split_ifs <;> [exact mul_comm _ _; rfl]
  rw [hswap, add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  ring

private lemma nsmul_pi_single_int {N : ℕ} (k : ℕ) (a : Fin N) (c : ℤ) :
    k • (Pi.single a c : Fin N → ℤ) = Pi.single a ((k : ℤ) * c) := by
  ext i
  by_cases h : i = a
  · subst h; simp
  · simp [h]

private lemma two_mul_lmonomQ_one {N : ℕ} (e : Fin N → ℤ) :
    (2 : LPolyQ N) * lmonomQ e 1 = lmonomQ e 2 := by
  rw [ofNat_two_lpolyQ]
  unfold lmonomQ
  rw [AddMonoidAlgebra.single_mul_single, zero_add]
  norm_num

private lemma crossRootList_weight_sum (N k : ℕ) :
    ((crossRootList N).map (fun α => lmonomQ (k • α) 2)).sum =
      ∑ a : Fin N, ∑ b ∈ (Finset.univ : Finset (Fin N)).filter (fun b => a < b),
        (2 : LPolyQ N) * (intToQPoly (torusCos a (k : ℤ)) * intToQPoly (torusCos b (k : ℤ))) := by
  unfold crossRootList
  rw [list_map_flatMap_sum, list_map_sum_finPairsLt]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  unfold torusCos
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    map_add, intToQPoly_lvar, nsmul_add, nsmul_pi_single_int, mul_one, mul_neg]
  have hm : ∀ (e₁ e₂ : Fin N → ℤ),
      (2 : LPolyQ N) * (lmonomQ e₁ 1 * lmonomQ e₂ 1) = lmonomQ (e₁ + e₂) 2 := by
    intro e₁ e₂
    unfold lmonomQ
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    exact two_mul_lmonomQ_one (e₁ + e₂)
  calc
    lmonomQ (Pi.single a (k : ℤ) + Pi.single b (k : ℤ)) 2 +
        (lmonomQ (Pi.single a (k : ℤ) + Pi.single b (-(k : ℤ))) 2 +
          (lmonomQ (Pi.single a (-(k : ℤ)) + Pi.single b (k : ℤ)) 2 +
            lmonomQ (Pi.single a (-(k : ℤ)) + Pi.single b (-(k : ℤ))) 2))
      = (2 : LPolyQ N) * (lmonomQ (Pi.single a (k : ℤ)) 1 * lmonomQ (Pi.single b (k : ℤ)) 1) +
        (2 : LPolyQ N) * (lmonomQ (Pi.single a (k : ℤ)) 1 * lmonomQ (Pi.single b (-(k : ℤ))) 1) +
        (2 : LPolyQ N) * (lmonomQ (Pi.single a (-(k : ℤ))) 1 * lmonomQ (Pi.single b (k : ℤ)) 1) +
        (2 : LPolyQ N) * (lmonomQ (Pi.single a (-(k : ℤ))) 1 * lmonomQ (Pi.single b (-(k : ℤ))) 1) := by
        rw [hm, hm, hm, hm]; ring
    _ = (2 : LPolyQ N) *
          ((lmonomQ (Pi.single a (k : ℤ)) 1 + lmonomQ (Pi.single a (-(k : ℤ))) 1) *
            (lmonomQ (Pi.single b (k : ℤ)) 1 + lmonomQ (Pi.single b (-(k : ℤ))) 1)) := by ring

private lemma torusCos_sq_lpolyQ {N : ℕ} (a : Fin N) (k : ℕ) :
    intToQPoly (torusCos a (k : ℤ)) ^ 2 =
      intToQPoly (torusCos a ((2 * k : ℕ) : ℤ)) + lmonomQ 0 2 := by
  unfold torusCos
  simp only [map_add, intToQPoly_lvar]
  have h1 : lmonomQ (Pi.single a (k : ℤ)) 1 * lmonomQ (Pi.single a (k : ℤ)) 1 =
      lmonomQ (Pi.single a ((2 * k : ℕ) : ℤ)) 1 := by
    unfold lmonomQ
    rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
    congr 2; push_cast; ring
  have h2 : lmonomQ (Pi.single a (-(k : ℤ))) 1 * lmonomQ (Pi.single a (-(k : ℤ))) 1 =
      lmonomQ (Pi.single a (-((2 * k : ℕ) : ℤ))) 1 := by
    unfold lmonomQ
    rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add]
    congr 2; push_cast; ring
  have h3 : (2 : LPolyQ N) *
      (lmonomQ (Pi.single a (k : ℤ)) 1 * lmonomQ (Pi.single a (-(k : ℤ))) 1) =
      lmonomQ 0 2 := by
    have hm : lmonomQ (Pi.single a (k : ℤ)) 1 * lmonomQ (Pi.single a (-(k : ℤ))) 1 =
        lmonomQ 0 1 := by
      unfold lmonomQ
      rw [AddMonoidAlgebra.single_mul_single, one_mul, ← Pi.single_add, add_neg_cancel,
        Pi.single_zero]
    rw [hm, two_mul_lmonomQ_one]
  calc
    (lmonomQ (Pi.single a (k : ℤ)) 1 + lmonomQ (Pi.single a (-(k : ℤ))) 1) ^ 2
      = lmonomQ (Pi.single a (k : ℤ)) 1 * lmonomQ (Pi.single a (k : ℤ)) 1 +
          lmonomQ (Pi.single a (-(k : ℤ))) 1 * lmonomQ (Pi.single a (-(k : ℤ))) 1 +
          (2 : LPolyQ N) *
            (lmonomQ (Pi.single a (k : ℤ)) 1 * lmonomQ (Pi.single a (-(k : ℤ))) 1) := by ring
    _ = (lmonomQ (Pi.single a ((2 * k : ℕ) : ℤ)) 1 +
          lmonomQ (Pi.single a (-((2 * k : ℕ) : ℤ))) 1) + lmonomQ 0 2 := by
        rw [h1, h2, h3]

lemma intToQPoly_orthogonalFactor (N k : ℕ) :
    intToQPoly (orthogonalFactor N k) =
      ((orthAdjointList N).map (fun α => lmonomQ (k • α) 2)).sum := by
  unfold orthogonalFactor orthAdjointList phiBList tauPower
  simp only [map_sub, map_add, map_pow, map_mul, map_ofNat, map_sum,
    List.map_append, List.sum_append]
  rw [sq_sum_fin, crossRootList_weight_sum]
  have hrep : ((List.replicate N (0 : Fin N → ℤ)).map (fun α => lmonomQ (k • α) 2)).sum =
      ∑ _a : Fin N, lmonomQ (0 : Fin N → ℤ) 2 := by
    simp
  have hshort : ((bShortRootList N).map (fun α => lmonomQ (k • α) 2)).sum =
      (2 : LPolyQ N) * ∑ a : Fin N, intToQPoly (torusCos a (k : ℤ)) := by
    unfold bShortRootList
    rw [list_map_flatMap_sum, list_map_sum_finRange, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    unfold torusCos
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      map_add, intToQPoly_lvar, nsmul_pi_single_int, mul_one, mul_neg, mul_add,
      two_mul_lmonomQ_one]
  rw [hrep, hshort]
  have hdiag :
      (∑ a : Fin N, intToQPoly (torusCos a (k : ℤ)) ^ 2) =
        (∑ a : Fin N, intToQPoly (torusCos a ((2 * k : ℕ) : ℤ))) +
          ∑ _a : Fin N, lmonomQ (0 : Fin N → ℤ) 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => torusCos_sq_lpolyQ a k
  rw [hdiag]
  ring

lemma intToQPoly_symplecticFactor (N k : ℕ) :
    intToQPoly (symplecticFactor N k) =
      ((sympAdjointList N).map (fun α => lmonomQ (k • α) 2)).sum := by
  unfold symplecticFactor sympAdjointList phiCList tauPower
  simp only [map_add, map_pow, map_sum, List.map_append, List.sum_append]
  rw [sq_sum_fin, crossRootList_weight_sum]
  have hrep : ((List.replicate N (0 : Fin N → ℤ)).map (fun α => lmonomQ (k • α) 2)).sum =
      ∑ _a : Fin N, lmonomQ (0 : Fin N → ℤ) 2 := by
    simp
  have hlong : ((cLongRootList N).map (fun α => lmonomQ (k • α) 2)).sum =
      (2 : LPolyQ N) * ∑ a : Fin N, intToQPoly (torusCos a ((2 * k : ℕ) : ℤ)) := by
    unfold cLongRootList
    rw [list_map_flatMap_sum, list_map_sum_finRange, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    unfold torusCos
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      map_add, intToQPoly_lvar, nsmul_pi_single_int, mul_add, two_mul_lmonomQ_one]
    have hp : (k : ℤ) * 2 = ((2 * k : ℕ) : ℤ) := by push_cast; ring
    have hn : (k : ℤ) * (-2) = -((2 * k : ℕ) : ℤ) := by push_cast; ring
    rw [hp, hn]
  rw [hrep, hlong]
  have hdiag :
      (∑ a : Fin N, intToQPoly (torusCos a (k : ℤ)) ^ 2) =
        (∑ a : Fin N, intToQPoly (torusCos a ((2 * k : ℕ) : ℤ))) +
          ∑ _a : Fin N, lmonomQ (0 : Fin N → ℤ) 2 := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => torusCos_sq_lpolyQ a k
  rw [hdiag]
  ring

/-- Monomial series `(c · u^α) q^r` in `PowerSeries (LPolyQ N)`. -/
def monomQPowSeries {N : ℕ} (α : Fin N → ℤ) (r : ℕ) (c : ℚ) : PowerSeries (LPolyQ N) :=
  PowerSeries.mk fun d => if d = r then lmonomQ α c else 0

private lemma coeff_monomQPowSeries_mul {N : ℕ} (α : Fin N → ℤ) (r : ℕ) (c : ℚ)
    (F : PowerSeries (LPolyQ N)) (d : ℕ) :
    PowerSeries.coeff d (monomQPowSeries α r c * F) =
      if r ≤ d then lmonomQ α c * PowerSeries.coeff (d - r) F else 0 := by
  rw [PowerSeries.coeff_mul]
  by_cases hrd : r ≤ d
  · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hrd))]
    have hmem : (r, d - r) ∈ Finset.antidiagonal d := by
      rw [Finset.mem_antidiagonal]; omega
    rw [Finset.sum_eq_single (r, d - r)]
    · simp [monomQPowSeries]
    · intro p hp hpne
      rw [Finset.mem_antidiagonal] at hp
      have hp1 : p.1 ≠ r := fun h => hpne (by ext <;> omega)
      simp [monomQPowSeries, hp1]
    · intro hnot; exact False.elim (hnot hmem)
  · rw [ite_eq_right_iff.mpr (fun h => False.elim (hrd h))]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    have hp1 : p.1 ≠ r := by omega
    simp [monomQPowSeries, hp1]

/-- Elementary `q`-factor `1 - u^α q^r` in `PowerSeries (LPolyQ N)`. -/
def oneSubMonomQPow {N : ℕ} (α : Fin N → ℤ) (r : ℕ) : PowerSeries (LPolyQ N) :=
  1 - monomQPowSeries α r 1

/-- Geometric inverse `(1 - u^α q^r)⁻¹ = ∑_{s ≥ 0} u^{s α} q^{r s}` in `PowerSeries (LPolyQ N)`. -/
def invOneSubMonomQPow {N : ℕ} (α : Fin N → ℤ) (r : ℕ) : PowerSeries (LPolyQ N) :=
  PowerSeries.mk fun d => if 0 < r ∧ r ∣ d then lmonomQ ((d / r) • α) 1 else 0

theorem oneSubMonomQPow_mul_invOneSubMonomQPow {N : ℕ} (α : Fin N → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    oneSubMonomQPow α r * invOneSubMonomQPow α r = 1 := by
  apply PowerSeries.ext
  intro d
  unfold oneSubMonomQPow
  rw [sub_mul, one_mul, map_sub, coeff_monomQPowSeries_mul, PowerSeries.coeff_one]
  simp only [invOneSubMonomQPow, PowerSeries.coeff_mk]
  have hr_pos : 0 < r := by omega
  by_cases hd0 : d = 0
  · subst hd0
    have hnot : ¬ (r ≤ 0) := by omega
    simp only [hr_pos, dvd_zero, and_self, ↓reduceIte, Nat.zero_div, zero_nsmul, hnot, sub_zero]
    rfl
  · simp only [hd0, ↓reduceIte]
    by_cases hle : r ≤ d
    · simp only [hle, hr_pos, true_and, ↓reduceIte]
      have hdvd_iff : r ∣ d ↔ r ∣ (d - r) := by
        constructor
        · rintro ⟨m, rfl⟩
          exact ⟨m - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩
        · intro h
          have heq : d = (d - r) + r := by omega
          rw [heq]; exact dvd_add h (dvd_refl r)
      by_cases hd : r ∣ d
      · obtain ⟨m, rfl⟩ := hd
        have hm1 : 1 ≤ m := by
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · simp at hd0
          · exact hm_pos
        have hdsub : r ∣ r * m - r := ⟨m - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩
        have hdiv1 : (r * m) / r = m := Nat.mul_div_right m hr_pos
        have hdiv2 : (r * m - r) / r = m - 1 := by
          have heq : r * m - r = r * (m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
          rw [heq, Nat.mul_div_right _ hr_pos]
        simp only [dvd_mul_right, hdsub, ↓reduceIte, hdiv1, hdiv2]
        unfold lmonomQ
        rw [AddMonoidAlgebra.single_mul_single, one_mul]
        have hnsm : α + (m - 1) • α = m • α := by
          conv_rhs => rw [show m = 1 + (m - 1) by omega, add_nsmul, one_nsmul]
        rw [hnsm, sub_self]
      · simp [hd, mt hdvd_iff.mpr hd]
    · simp only [hle, hr_pos, true_and, ↓reduceIte, sub_zero]
      have hnd : ¬ (r ∣ d) := fun h => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h)
      simp [hnd]

/-- Single-weight `m`-th alternating `q`-layer `((1 - u^α q^{2m}) / (1 - u^α q^{2m-1}))^2`. -/
def qLayerSingle {N : ℕ} (α : Fin N → ℤ) (m : ℕ) : PowerSeries (LPolyQ N) :=
  (oneSubMonomQPow α (2 * m)) ^ 2 * (invOneSubMonomQPow α (2 * m - 1)) ^ 2

/-- Product of `qLayerSingle α m` across a weight list `L`. -/
def qLayerList {N : ℕ} (L : List (Fin N → ℤ)) (m : ℕ) : PowerSeries (LPolyQ N) :=
  (L.map fun α => qLayerSingle α m).prod

/-- Finite-horizon `M`-truncated adjoint `q`-product
`∏_{m=1}^M ∏_{α ∈ L} ((1 - u^α q^{2m}) / (1 - u^α q^{2m-1}))^2`. -/
def adjointQProductTrunc {N : ℕ} (L : List (Fin N → ℤ)) (M : ℕ) : PowerSeries (LPolyQ N) :=
  ∏ m ∈ Finset.Icc 1 M, qLayerList L m

private def EqOneModPow {R : Type*} [Semiring R] (K : ℕ) (F : PowerSeries R) : Prop :=
  PowerSeries.coeff 0 F = 1 ∧ ∀ d : ℕ, 1 ≤ d → d < K → PowerSeries.coeff d F = 0

private lemma eqOneModPow_one {R : Type*} [Semiring R] (K : ℕ) :
    EqOneModPow K (1 : PowerSeries R) := by
  refine ⟨by simp, ?_⟩
  intro d hd1 _
  rw [PowerSeries.coeff_one]
  have hne : d ≠ 0 := by omega
  simp [hne]

private lemma eqOneModPow_mul {R : Type*} [Semiring R] {K : ℕ} {F G : PowerSeries R}
    (hF : EqOneModPow K F) (hG : EqOneModPow K G) :
    EqOneModPow K (F * G) := by
  refine ⟨?_, ?_⟩
  · rw [PowerSeries.coeff_mul]
    have hant0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    rw [hant0, Finset.sum_singleton, hF.1, hG.1, mul_one]
  · intro d hd1 hdK
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    by_cases hp1 : p.1 = 0
    · rw [hp1, hG.2 p.2 (by omega) (by omega), mul_zero]
    · rw [hF.2 p.1 (by omega) (by omega), zero_mul]

private lemma eqOneModPow_listProd {R : Type*} [Semiring R] {K : ℕ}
    : ∀ {L : List (PowerSeries R)}, (∀ F ∈ L, EqOneModPow K F) → EqOneModPow K L.prod
  | [], _ => eqOneModPow_one K
  | F :: _tl, h =>
    eqOneModPow_mul (h F List.mem_cons_self)
      (eqOneModPow_listProd fun G hG => h G (List.mem_cons_of_mem F hG))

private lemma coeff_mul_eq_of_eqOneModPow {R : Type*} [Semiring R] {K d : ℕ}
    (F : PowerSeries R) {G : PowerSeries R} (hG : EqOneModPow K G) (hd : d < K) :
    PowerSeries.coeff d (F * G) = PowerSeries.coeff d F := by
  rw [PowerSeries.coeff_mul]
  have hmem : (d, 0) ∈ Finset.antidiagonal d := by simp
  rw [Finset.sum_eq_single (d, 0)]
  · rw [hG.1, mul_one]
  · intro p hp hpne
    rw [Finset.mem_antidiagonal] at hp
    have hp2_pos : 1 ≤ p.2 := by
      by_contra h0; apply hpne; ext <;> omega
    rw [hG.2 p.2 hp2_pos (by omega), mul_zero]
  · intro hnot; exact False.elim (hnot hmem)

private lemma eqOneModPow_qLayerList {N : ℕ} (L : List (Fin N → ℤ)) {m : ℕ} (hm : 1 ≤ m) :
    EqOneModPow (2 * m - 1) (qLayerList L m) := by
  unfold qLayerList
  apply eqOneModPow_listProd
  intro F hF
  rcases List.mem_map.mp hF with ⟨α, _, rfl⟩
  have hA : EqOneModPow (2 * m - 1) (oneSubMonomQPow α (2 * m)) := by
    refine ⟨?_, ?_⟩
    · unfold oneSubMonomQPow monomQPowSeries
      rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
      have hne : (0 : ℕ) ≠ 2 * m := by omega
      simp [hne]
    · intro d hd1 hdlt
      unfold oneSubMonomQPow monomQPowSeries
      rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk]
      have h1 : d ≠ 0 := by omega
      have h2 : d ≠ 2 * m := by omega
      simp [h1, h2]
  have hB : EqOneModPow (2 * m - 1) (invOneSubMonomQPow α (2 * m - 1)) := by
    refine ⟨?_, ?_⟩
    · unfold invOneSubMonomQPow
      rw [PowerSeries.coeff_mk]
      have hpos : 0 < 2 * m - 1 := by omega
      simp only [hpos, dvd_zero, and_self, ↓reduceIte, Nat.zero_div, zero_nsmul]
      rfl
    · intro d hd1 hdlt
      unfold invOneSubMonomQPow
      rw [PowerSeries.coeff_mk]
      have hnd : ¬ (2 * m - 1 ∣ d) :=
        fun h => (not_le_of_gt hdlt) (Nat.le_of_dvd (by omega) h)
      simp [hnd]
  unfold qLayerSingle
  rw [sq, sq]
  exact eqOneModPow_mul (eqOneModPow_mul hA hA) (eqOneModPow_mul hB hB)

private lemma adjointQProductTrunc_succ {N : ℕ} (L : List (Fin N → ℤ)) (M : ℕ) :
    adjointQProductTrunc L (M + 1) = adjointQProductTrunc L M * qLayerList L (M + 1) := by
  unfold adjointQProductTrunc
  have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnot : M + 1 ∉ Finset.Icc 1 M := by simp only [Finset.mem_Icc]; omega
  rw [hsplit, Finset.prod_insert hnot, mul_comm]

/-- **`(q)`-Adic Stabilization of Finite-Horizon Adjoint `q`-Products**:
For every horizon `M ≥ d`, `[q^d] adjointQProductTrunc L M = [q^d] adjointQProductTrunc L d`. -/
theorem coeff_adjointQProductTrunc_stabilize {N : ℕ} (L : List (Fin N → ℤ))
    {d M : ℕ} (hdM : d ≤ M) :
    PowerSeries.coeff d (adjointQProductTrunc L M) =
      PowerSeries.coeff d (adjointQProductTrunc L d) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdM
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.add_succ, adjointQProductTrunc_succ,
      coeff_mul_eq_of_eqOneModPow _ (eqOneModPow_qLayerList L (by omega)) (by omega), ih (by omega)]

/-- Canonical formal infinite `q`-product
`∏_{m ≥ 1} ∏_{α ∈ L} ((1 - u^α q^{2m}) / (1 - u^α q^{2m-1}))^2` in `PowerSeries (LPolyQ N)`. -/
def adjointQProduct {N : ℕ} (L : List (Fin N → ℤ)) : PowerSeries (LPolyQ N) :=
  PowerSeries.mk fun d => PowerSeries.coeff d (adjointQProductTrunc L d)

lemma coeff_adjointQProduct_eq_trunc {N : ℕ} (L : List (Fin N → ℤ)) {d M : ℕ} (hdM : d ≤ M) :
    PowerSeries.coeff d (adjointQProduct L) =
      PowerSeries.coeff d (adjointQProductTrunc L M) := by
  unfold adjointQProduct
  rw [PowerSeries.coeff_mk, coeff_adjointQProductTrunc_stabilize L hdM]

lemma adjointQProduct_coeff_zero {N : ℕ} (L : List (Fin N → ℤ)) :
    PowerSeries.coeff 0 (adjointQProduct L) = 1 := by
  unfold adjointQProduct adjointQProductTrunc
  rw [PowerSeries.coeff_mk]
  have hemp : Finset.Icc 1 0 = ∅ := by decide
  rw [hemp, Finset.prod_empty, PowerSeries.coeff_one]
  simp

lemma adjointQProduct_append {N : ℕ} (L₁ L₂ : List (Fin N → ℤ)) :
    adjointQProduct (L₁ ++ L₂) = adjointQProduct L₁ * adjointQProduct L₂ := by
  apply PowerSeries.ext
  intro d
  have hlayer : ∀ m : ℕ, qLayerList (L₁ ++ L₂) m = qLayerList L₁ m * qLayerList L₂ m := by
    intro m; unfold qLayerList; rw [List.map_append, List.prod_append]
  have htrunc : adjointQProductTrunc (L₁ ++ L₂) d =
      adjointQProductTrunc L₁ d * adjointQProductTrunc L₂ d := by
    unfold adjointQProductTrunc
    simp_rw [hlayer]
    exact Finset.prod_mul_distrib
  rw [coeff_adjointQProduct_eq_trunc (L₁ ++ L₂) (le_refl d), htrunc,
    PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mem_antidiagonal] at hp
  rw [coeff_adjointQProduct_eq_trunc L₁ (by omega : p.1 ≤ d),
    coeff_adjointQProduct_eq_trunc L₂ (by omega : p.2 ≤ d)]

lemma adjointQProduct_replicate {N : ℕ} (α : Fin N → ℤ) :
    ∀ r : ℕ, adjointQProduct (List.replicate r α) = (adjointQProduct [α]) ^ r
  | 0 => by
    apply PowerSeries.ext
    intro d
    unfold adjointQProduct adjointQProductTrunc qLayerList
    simp
  | r + 1 => by
    have hrep : List.replicate (r + 1) α = [α] ++ List.replicate r α := rfl
    rw [hrep, adjointQProduct_append, adjointQProduct_replicate α r, pow_succ, mul_comm]

/-- Logarithmic-derivative weight series `∑_{k ≥ 1} (w(k) / k) · (q d/dq g_{(k)}(q))` in
`PowerSeries (LPolyQ N)`. -/
def qLogWeightSeries {N : ℕ} (w : ℕ → LPolyQ N) : PowerSeries (LPolyQ N) :=
  PowerSeries.mk fun d =>
    ∑ k ∈ Finset.Icc 1 d,
      algebraMap ℚ (LPolyQ N) (((d : ℚ) / (k : ℚ)) * PowerSeries.coeff d (gPartSeries k)) * w k

/-- Cycle-index `q`-series `∑_{n ≥ 0} ∑_{λ ⊢ n} z_λ⁻¹ (∏_{k ∈ λ} w(k)) g_λ(q)` in
`PowerSeries (LPolyQ N)`. -/
def cycleIndexQSeries {N : ℕ} (w : ℕ → LPolyQ N) : PowerSeries (LPolyQ N) :=
  PowerSeries.mk fun d =>
    ∑ n ∈ Finset.range (d + 1),
      ∑ lam : Partition n,
        algebraMap ℚ (LPolyQ N)
          ((zLambda lam : ℚ)⁻¹ * PowerSeries.coeff d (gLambdaSeries lam)) *
          (lam.parts.map w).prod

private lemma eq_of_xDeriv_eq_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    (Ω F G : PowerSeries R)
    (hΩ0 : PowerSeries.coeff 0 Ω = 0)
    (h0 : PowerSeries.coeff 0 F = PowerSeries.coeff 0 G)
    (hF : xDeriv F = Ω * F)
    (hG : xDeriv G = Ω * G) :
    F = G := by
  apply PowerSeries.ext
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    cases d with
    | zero => exact h0
    | succ m =>
      have hdF := congrArg (PowerSeries.coeff (m + 1)) hF
      have hdG := congrArg (PowerSeries.coeff (m + 1)) hG
      simp only [xDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hdF hdG
      have hsum_eq :
          (∑ p ∈ Finset.antidiagonal (m + 1),
            PowerSeries.coeff p.1 Ω * PowerSeries.coeff p.2 F) =
          (∑ p ∈ Finset.antidiagonal (m + 1),
            PowerSeries.coeff p.1 Ω * PowerSeries.coeff p.2 G) := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Finset.mem_antidiagonal] at hp
        by_cases hp1 : p.1 = 0
        · rw [hp1, hΩ0, zero_mul, zero_mul]
        · rw [ih p.2 (by omega)]
      have hmul_eq :
          ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) F =
            ((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) G := by
        rw [hdF, hdG, hsum_eq]
      have hinv : algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * ((m + 1 : ℕ) : R) = 1 := by
        rw [← map_natCast (algebraMap ℚ R), ← map_mul,
          inv_mul_cancel₀ (by positivity : ((m + 1 : ℕ) : ℚ) ≠ 0), map_one]
      calc
        PowerSeries.coeff (m + 1) F
          = (algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * ((m + 1 : ℕ) : R)) *
              PowerSeries.coeff (m + 1) F := by rw [hinv, one_mul]
        _ = algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) *
              (((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) F) := by ring
        _ = algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) *
              (((m + 1 : ℕ) : R) * PowerSeries.coeff (m + 1) G) := by rw [hmul_eq]
        _ = (algebraMap ℚ R (((m + 1 : ℕ) : ℚ)⁻¹) * ((m + 1 : ℕ) : R)) *
              PowerSeries.coeff (m + 1) G := by ring
        _ = PowerSeries.coeff (m + 1) G := by rw [hinv, one_mul]

private lemma xDeriv_list_map_prod_count (f : ℕ → PowerSeries ℚ) :
    ∀ (L : List ℕ) (S : Finset ℕ), (∀ x ∈ L, x ∈ S) →
      xDeriv ((L.map f).prod) =
        ∑ k ∈ S,
          ((L.count k : ℕ) : ℚ) • (xDeriv (f k) * ((removeOne k L).map f).prod)
  | [], S, _ => by
    have hd1 : xDeriv (1 : PowerSeries ℚ) = 0 := by
      ext d; simp only [xDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      by_cases h : d = 0 <;> simp [h]
    simp [hd1]
  | a :: tl, S, hS => by
    have ha_in : a ∈ S := hS a List.mem_cons_self
    have htl_in : ∀ x ∈ tl, x ∈ S := fun x hx => hS x (List.mem_cons_of_mem a hx)
    simp only [List.map_cons, List.prod_cons]
    rw [xDeriv_mul, xDeriv_list_map_prod_count f tl S htl_in, Finset.mul_sum]
    conv_rhs => rw [← Finset.insert_erase ha_in, Finset.sum_insert (Finset.notMem_erase a S)]
    conv_lhs =>
      arg 2
      rw [← Finset.insert_erase ha_in, Finset.sum_insert (Finset.notMem_erase a S)]
    rw [← add_assoc]
    congr 1
    · have hrem_aa : removeOne a (a :: tl) = tl := by simp [removeOne]
      have hcnt_aa : (a :: tl).count a = 1 + tl.count a := by
        rw [count_cons_nat, ite_eq_left_iff.mpr (fun h => False.elim (h rfl))]
      rw [hrem_aa, hcnt_aa]
      by_cases hatl : a ∈ tl
      · have hprod_tl : f a * ((removeOne a tl).map f).prod = (tl.map f).prod := by
          have hp := (removeOne_perm_cons hatl).map f
          simpa using hp.prod_eq
        have hpull :
            f a * (((tl.count a : ℕ) : ℚ) • (xDeriv (f a) * ((removeOne a tl).map f).prod)) =
              ((tl.count a : ℕ) : ℚ) • (xDeriv (f a) * (f a * ((removeOne a tl).map f).prod)) := by
          simp only [Algebra.smul_def]; ring
        rw [hpull, hprod_tl]
        simp only [Algebra.smul_def, Nat.cast_add, Nat.cast_one, map_add, map_one]
        ring
      · have hc0 : tl.count a = 0 := List.count_eq_zero.mpr hatl
        simp [hc0]
    · apply Finset.sum_congr rfl
      intro k hk
      have hka : k ≠ a := (Finset.mem_erase.mp hk).1
      have hrem_ka : removeOne k (a :: tl) = a :: removeOne k tl := by
        simp [removeOne, Ne.symm hka]
      have hcnt_ka : (a :: tl).count k = tl.count k := by
        rw [count_cons_nat, ite_eq_right_iff.mpr (fun h => False.elim (hka h)), zero_add]
      rw [hrem_ka, hcnt_ka, List.map_cons, List.prod_cons]
      simp only [Algebra.smul_def]
      ring

private lemma coeff_gPartSeries_eq_zero_of_lt {d k : ℕ} (hdk : d < k) :
    PowerSeries.coeff d (gPartSeries k) = 0 := by
  unfold gPartSeries
  rw [PowerSeries.coeff_mk]
  by_cases hd0 : d = 0
  · simp [hd0]
  · have hnd : ¬ (k ∣ d) :=
      fun h => (not_le_of_gt hdk) (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) h)
    simp [hnd]

private lemma xDeriv_cycleIndexQSeries {N : ℕ} (w : ℕ → LPolyQ N) :
    xDeriv (cycleIndexQSeries w) = qLogWeightSeries w * cycleIndexQSeries w := by
  apply PowerSeries.ext
  intro d
  cases d with
  | zero =>
    simp only [xDeriv, qLogWeightSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hant0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    simp [hant0]
  | succ d' =>
    set d := d' + 1
    have hd_pos : 1 ≤ d := by omega
    simp only [xDeriv, cycleIndexQSeries, qLogWeightSeries, PowerSeries.coeff_mk]
    have hlhs_d :
        (d : LPolyQ N) *
          (∑ n ∈ Finset.range (d + 1),
            ∑ lam : Partition n,
              algebraMap ℚ (LPolyQ N)
                ((zLambda lam : ℚ)⁻¹ * PowerSeries.coeff d (gLambdaSeries lam)) *
                (lam.parts.map w).prod) =
        ∑ n ∈ Finset.range (d + 1),
          ∑ lam : Partition n,
            algebraMap ℚ (LPolyQ N)
              ((zLambda lam : ℚ)⁻¹ * PowerSeries.coeff d (xDeriv (gLambdaSeries lam))) *
              (lam.parts.map w).prod := by
      have hdn : (d : LPolyQ N) = algebraMap ℚ (LPolyQ N) (d : ℚ) :=
        (map_natCast (algebraMap ℚ (LPolyQ N)) d).symm
      rw [hdn, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro lam _
      rw [← mul_assoc, ← map_mul]
      congr 2
      simp only [xDeriv, PowerSeries.coeff_mk]
      ring
    rw [hlhs_d]
    have hlam_deriv : ∀ {n : ℕ}, n ≤ d → ∀ lam : Partition n,
        PowerSeries.coeff d (xDeriv (gLambdaSeries lam)) =
          ∑ k ∈ Finset.Icc 1 d,
            ((lam.parts.count k : ℕ) : ℚ) *
              PowerSeries.coeff d
                (xDeriv (gPartSeries k) * ((removeOne k lam.parts).map gPartSeries).prod) := by
      intro n hnd lam
      unfold gLambdaSeries
      have hS : ∀ x ∈ lam.parts, x ∈ Finset.Icc 1 d := by
        intro x hx
        rw [Finset.mem_Icc]
        refine ⟨lam.pos x hx, ?_⟩
        calc x ≤ lam.parts.sum := List.le_sum_of_mem hx
          _ = n := lam.sum_eq
          _ ≤ d := hnd
      rw [xDeriv_list_map_prod_count gPartSeries lam.parts (Finset.Icc 1 d) hS, map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [PowerSeries.coeff_smul, smul_eq_mul]
    have hlhs_swap :
        (∑ n ∈ Finset.range (d + 1),
          ∑ lam : Partition n,
            algebraMap ℚ (LPolyQ N)
              ((zLambda lam : ℚ)⁻¹ * PowerSeries.coeff d (xDeriv (gLambdaSeries lam))) *
              (lam.parts.map w).prod) =
        ∑ k ∈ Finset.Icc 1 d,
          ∑ n ∈ Finset.range (d + 1),
            ∑ lam : Partition n,
              algebraMap ℚ (LPolyQ N)
                ((zLambda lam : ℚ)⁻¹ * (((lam.parts.count k : ℕ) : ℚ) *
                  PowerSeries.coeff d
                    (xDeriv (gPartSeries k) * ((removeOne k lam.parts).map gPartSeries).prod))) *
                (lam.parts.map w).prod := by
      trans ∑ n ∈ Finset.range (d + 1),
          ∑ k ∈ Finset.Icc 1 d,
            ∑ lam : Partition n,
              algebraMap ℚ (LPolyQ N)
                ((zLambda lam : ℚ)⁻¹ * (((lam.parts.count k : ℕ) : ℚ) *
                  PowerSeries.coeff d
                    (xDeriv (gPartSeries k) * ((removeOne k lam.parts).map gPartSeries).prod))) *
                (lam.parts.map w).prod
      · apply Finset.sum_congr rfl
        intro n hn
        rw [Finset.mem_range] at hn
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro lam _
        rw [hlam_deriv (by omega) lam, Finset.mul_sum, map_sum, Finset.sum_mul]
      · exact Finset.sum_comm
    rw [hlhs_swap]
    have hinner_lhs : ∀ k ∈ Finset.Icc 1 d,
        (∑ n ∈ Finset.range (d + 1),
          ∑ lam : Partition n,
            algebraMap ℚ (LPolyQ N)
              ((zLambda lam : ℚ)⁻¹ * (((lam.parts.count k : ℕ) : ℚ) *
                PowerSeries.coeff d
                  (xDeriv (gPartSeries k) * ((removeOne k lam.parts).map gPartSeries).prod))) *
              (lam.parts.map w).prod) =
        ∑ p ∈ Finset.antidiagonal d,
          ∑ m ∈ Finset.range (d - k + 1),
            ∑ mu : Partition m,
              (algebraMap ℚ (LPolyQ N)
                ((((p.1 : ℚ) / (k : ℚ)) * PowerSeries.coeff p.1 (gPartSeries k))) * w k) *
              (algebraMap ℚ (LPolyQ N)
                ((zLambda mu : ℚ)⁻¹ * PowerSeries.coeff p.2 (gLambdaSeries mu)) *
                (mu.parts.map w).prod) := by
      intro k hk
      rw [Finset.mem_Icc] at hk
      have hk_pos : 0 < k := by omega
      have hsub_n : Finset.Icc k d ⊆ Finset.range (d + 1) := by
        intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
      rw [← Finset.sum_subset hsub_n]
      · have hbij_n :
            (∑ n ∈ Finset.Icc k d,
              ∑ lam : Partition n,
                algebraMap ℚ (LPolyQ N)
                  ((zLambda lam : ℚ)⁻¹ * (((lam.parts.count k : ℕ) : ℚ) *
                    PowerSeries.coeff d
                      (xDeriv (gPartSeries k) * ((removeOne k lam.parts).map gPartSeries).prod))) *
                  (lam.parts.map w).prod) =
            ∑ m ∈ Finset.range (d - k + 1),
              ∑ mu : Partition m,
                ∑ p ∈ Finset.antidiagonal d,
                  (algebraMap ℚ (LPolyQ N)
                    ((((p.1 : ℚ) / (k : ℚ)) * PowerSeries.coeff p.1 (gPartSeries k))) * w k) *
                  (algebraMap ℚ (LPolyQ N)
                    ((zLambda mu : ℚ)⁻¹ * PowerSeries.coeff p.2 (gLambdaSeries mu)) *
                    (mu.parts.map w).prod) := by
          refine Finset.sum_bij (fun n _ => n - k) ?_ ?_ ?_ ?_
          · intro n hn; rw [Finset.mem_Icc] at hn; rw [Finset.mem_range]; omega
          · intro n1 hn1 n2 hn2 h; rw [Finset.mem_Icc] at hn1 hn2; omega
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨m + k, Finset.mem_Icc.mpr (by omega), by omega⟩
          · intro n hn
            rw [Finset.mem_Icc] at hn
            have hmk : (n - k) + k = n := by omega
            let S_has_k := (Finset.univ : Finset (Partition n)).filter (fun lam => k ∈ lam.parts)
            rw [← Finset.sum_subset (Finset.subset_univ S_has_k)]
            · symm
              refine Finset.sum_bij (fun mu _ => insertPart k hk_pos hmk mu) ?_ ?_ ?_ ?_
              · intro mu _
                simp only [S_has_k, Finset.mem_filter, Finset.mem_univ, true_and]
                change k ∈ insertDesc k mu.parts
                rw [(insertDesc_perm k mu.parts).mem_iff]
                exact List.mem_cons_self
              · intro mu1 _ mu2 _ heq
                have hparts_eq : insertDesc k mu1.parts = insertDesc k mu2.parts :=
                  congrArg Partition.parts heq
                have hp1 := insertDesc_perm k mu1.parts
                have hp2 := insertDesc_perm k mu2.parts
                have hcons_perm : (k :: mu1.parts).Perm (k :: mu2.parts) :=
                  hp1.symm.trans (hparts_eq ▸ hp2)
                exact Partition.ext (sorted_eq_of_perm mu1.sorted mu2.sorted hcons_perm.cons_inv)
              · intro lam hlam
                simp only [S_has_k, Finset.mem_filter, Finset.mem_univ, true_and] at hlam
                refine ⟨erasePart k lam hlam, Finset.mem_univ _, ?_⟩
                apply Partition.ext
                change insertDesc k (removeOne k lam.parts) = lam.parts
                have hp : (insertDesc k (removeOne k lam.parts)).Perm lam.parts :=
                  (insertDesc_perm k (removeOne k lam.parts)).trans (removeOne_perm_cons hlam)
                exact sorted_eq_of_perm (insertDesc_sorted k (removeOne_sorted k lam.sorted))
                  lam.sorted hp
              · intro mu _
                have hperm := insertDesc_perm k mu.parts
                have hprod_w :
                    ((insertPart k hk_pos hmk mu).parts.map w).prod =
                      w k * (mu.parts.map w).prod := by
                  change ((insertDesc k mu.parts).map w).prod = w k * (mu.parts.map w).prod
                  rw [(hperm.map w).prod_eq, List.map_cons, List.prod_cons]
                have hrem_eq :
                    removeOne k (insertPart k hk_pos hmk mu).parts = mu.parts := by
                  have hmem_ins : k ∈ (insertPart k hk_pos hmk mu).parts := by
                    change k ∈ insertDesc k mu.parts
                    rw [hperm.mem_iff]; exact List.mem_cons_self
                  have hp_rem :
                      (k :: removeOne k (insertPart k hk_pos hmk mu).parts).Perm (k :: mu.parts) :=
                    (removeOne_perm_cons hmem_ins).trans hperm
                  exact sorted_eq_of_perm
                    (removeOne_sorted k (insertPart k hk_pos hmk mu).sorted)
                    mu.sorted hp_rem.cons_inv
                have hcnt :
                    (insertPart k hk_pos hmk mu).parts.count k = mu.parts.count k + 1 := by
                  change (insertDesc k mu.parts).count k = mu.parts.count k + 1
                  rw [hperm.count_eq, count_cons_nat,
                    ite_eq_left_iff.mpr (fun h => False.elim (h rfl)), Nat.add_comm]
                rw [hprod_w, hrem_eq, hcnt, zLambda_insertPart]
                change (∑ p ∈ Finset.antidiagonal d, _) =
                  algebraMap ℚ (LPolyQ N)
                    ((((k * (mu.parts.count k + 1)) * zLambda mu : ℕ) : ℚ)⁻¹ *
                      (((mu.parts.count k + 1 : ℕ) : ℚ) *
                        PowerSeries.coeff d (xDeriv (gPartSeries k) * gLambdaSeries mu))) *
                    (w k * (mu.parts.map w).prod)
                have hrat :
                    (((k * (mu.parts.count k + 1)) * zLambda mu : ℕ) : ℚ)⁻¹ *
                      ((mu.parts.count k + 1 : ℕ) : ℚ) =
                    (k : ℚ)⁻¹ * (zLambda mu : ℚ)⁻¹ := by
                  have hk_ne : (k : ℚ) ≠ 0 := by positivity
                  have hc_ne : ((mu.parts.count k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
                  have hz_ne : (zLambda mu : ℚ) ≠ 0 := by
                    exact_mod_cast (ne_of_gt (zLambda_pos mu))
                  push_cast
                  field_simp [hk_ne, hc_ne, hz_ne]
                have hrat' :
                    (((k * (mu.parts.count k + 1)) * zLambda mu : ℕ) : ℚ)⁻¹ *
                      (((mu.parts.count k + 1 : ℕ) : ℚ) *
                        PowerSeries.coeff d (xDeriv (gPartSeries k) * gLambdaSeries mu)) =
                    ((k : ℚ)⁻¹ * (zLambda mu : ℚ)⁻¹) *
                      PowerSeries.coeff d (xDeriv (gPartSeries k) * gLambdaSeries mu) := by
                  rw [← mul_assoc, hrat]
                rw [hrat', PowerSeries.coeff_mul, Finset.mul_sum, map_sum,
                  Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro p _
                have halg_split : ∀ (a b : ℚ) (X Y : LPolyQ N),
                    (algebraMap ℚ (LPolyQ N) a * X) * (algebraMap ℚ (LPolyQ N) b * Y) =
                      algebraMap ℚ (LPolyQ N) (a * b) * (X * Y) := by
                  intro a b X Y; rw [map_mul]; ring
                rw [halg_split]
                congr 2
                simp only [xDeriv, PowerSeries.coeff_mk]
                ring
            · intro lam _ hnot
              simp only [S_has_k, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
              have hc0 : lam.parts.count k = 0 := List.count_eq_zero.mpr hnot
              simp [hc0]
        rw [hbij_n, Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro m _
        exact Finset.sum_comm
      · intro n hn hnot
        rw [Finset.mem_range] at hn
        rw [Finset.mem_Icc] at hnot
        have hnk : n < k := by omega
        apply Finset.sum_eq_zero
        intro lam _
        have hk_not : k ∉ lam.parts := by
          intro hmem
          have hle : k ≤ n := by rw [← lam.sum_eq]; exact List.le_sum_of_mem hmem
          omega
        have hc0 : lam.parts.count k = 0 := List.count_eq_zero.mpr hk_not
        simp [hc0]
    rw [Finset.sum_congr rfl hinner_lhs, PowerSeries.coeff_mul]
    simp only [PowerSeries.coeff_mk]
    have hrhs_swap :
        (∑ x ∈ Finset.antidiagonal d,
          (∑ k ∈ Finset.Icc 1 x.1,
            algebraMap ℚ (LPolyQ N) (((x.1 : ℚ) / (k : ℚ)) * PowerSeries.coeff x.1 (gPartSeries k)) *
              w k) *
          (∑ n ∈ Finset.range (x.2 + 1),
            ∑ lam : Partition n,
              algebraMap ℚ (LPolyQ N)
                ((zLambda lam : ℚ)⁻¹ * PowerSeries.coeff x.2 (gLambdaSeries lam)) *
                (lam.parts.map w).prod)) =
        ∑ k ∈ Finset.Icc 1 d,
          ∑ x ∈ Finset.antidiagonal d,
            ∑ m ∈ Finset.range (d - k + 1),
              ∑ mu : Partition m,
                (algebraMap ℚ (LPolyQ N)
                  ((((x.1 : ℚ) / (k : ℚ)) * PowerSeries.coeff x.1 (gPartSeries k))) * w k) *
                (algebraMap ℚ (LPolyQ N)
                  ((zLambda mu : ℚ)⁻¹ * PowerSeries.coeff x.2 (gLambdaSeries mu)) *
                  (mu.parts.map w).prod) := by
      trans ∑ x ∈ Finset.antidiagonal d,
          ∑ k ∈ Finset.Icc 1 d,
            ∑ m ∈ Finset.range (d - k + 1),
              ∑ mu : Partition m,
                (algebraMap ℚ (LPolyQ N)
                  ((((x.1 : ℚ) / (k : ℚ)) * PowerSeries.coeff x.1 (gPartSeries k))) * w k) *
                (algebraMap ℚ (LPolyQ N)
                  ((zLambda mu : ℚ)⁻¹ * PowerSeries.coeff x.2 (gLambdaSeries mu)) *
                  (mu.parts.map w).prod)
      · apply Finset.sum_congr rfl
        intro x hx
        rw [Finset.mem_antidiagonal] at hx
        have hexp_k :
            (∑ k ∈ Finset.Icc 1 x.1,
              algebraMap ℚ (LPolyQ N)
                (((x.1 : ℚ) / (k : ℚ)) * PowerSeries.coeff x.1 (gPartSeries k)) * w k) =
            ∑ k ∈ Finset.Icc 1 d,
              algebraMap ℚ (LPolyQ N)
                (((x.1 : ℚ) / (k : ℚ)) * PowerSeries.coeff x.1 (gPartSeries k)) * w k := by
          apply Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : x.1 ≤ d))
          intro k hk_in hnot
          rw [Finset.mem_Icc] at hk_in hnot
          have hxk : x.1 < k := by omega
          rw [coeff_gPartSeries_eq_zero_of_lt hxk]
          simp
        rw [hexp_k, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_Icc] at hk
        by_cases hkx : x.1 < k
        · rw [coeff_gPartSeries_eq_zero_of_lt hkx]
          simp
        · have hx2_le : x.2 ≤ d - k := by omega
          have hexp_m :
              (∑ n ∈ Finset.range (x.2 + 1),
                ∑ lam : Partition n,
                  algebraMap ℚ (LPolyQ N)
                    ((zLambda lam : ℚ)⁻¹ * PowerSeries.coeff x.2 (gLambdaSeries lam)) *
                    (lam.parts.map w).prod) =
              ∑ m ∈ Finset.range (d - k + 1),
                ∑ mu : Partition m,
                  algebraMap ℚ (LPolyQ N)
                    ((zLambda mu : ℚ)⁻¹ * PowerSeries.coeff x.2 (gLambdaSeries mu)) *
                    (mu.parts.map w).prod := by
            apply Finset.sum_subset (Finset.range_mono (by omega))
            intro m _ hnot
            rw [Finset.mem_range] at hnot
            apply Finset.sum_eq_zero
            intro mu _
            rw [gLambdaSeries_coeff_eq_zero_of_lt mu (by omega)]
            simp
          rw [hexp_m, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro m _
          rw [Finset.mul_sum]
      · exact Finset.sum_comm
    rw [hrhs_swap]

/-- Logarithmic derivative series `∑_{s ≥ 1} (2 r) u^{s α} q^{r s}` of `(1 - u^α q^r)⁻²`. -/
def geomLogSeries {N : ℕ} (α : Fin N → ℤ) (r : ℕ) : PowerSeries (LPolyQ N) :=
  PowerSeries.mk fun n =>
    if 0 < r ∧ 0 < n ∧ r ∣ n then lmonomQ ((n / r) • α) ((2 * r : ℕ) : ℚ) else 0

private lemma xDeriv_oneSubMonomQPow {N : ℕ} (α : Fin N → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    xDeriv (oneSubMonomQPow α r) = - monomQPowSeries α r (r : ℚ) := by
  apply PowerSeries.ext
  intro d
  unfold xDeriv oneSubMonomQPow monomQPowSeries
  simp only [PowerSeries.coeff_mk, map_sub, map_neg, PowerSeries.coeff_one]
  by_cases hd0 : d = 0
  · subst hd0
    have h0r : (0 : ℕ) ≠ r := by omega
    simp [h0r]
  · by_cases hdr : d = r
    · subst hdr
      simp only [hd0, ↓reduceIte, zero_sub, mul_neg]
      rw [natCast_lpolyQ d]
      unfold lmonomQ
      rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
    · simp [hd0, hdr]

private lemma monomQPowSeries_mul_invOneSubMonomQPow {N : ℕ} (α : Fin N → ℤ) {r : ℕ} (hr : 1 ≤ r) :
    monomQPowSeries α r ((2 * r : ℕ) : ℚ) * invOneSubMonomQPow α r = geomLogSeries α r := by
  apply PowerSeries.ext
  intro d
  rw [coeff_monomQPowSeries_mul]
  unfold invOneSubMonomQPow geomLogSeries
  simp only [PowerSeries.coeff_mk]
  have hr_pos : 0 < r := by omega
  by_cases hle : r ≤ d
  · have hd_pos : 0 < d := by omega
    simp only [hle, hr_pos, hd_pos, true_and, ↓reduceIte]
    have hdvd_iff : r ∣ d ↔ r ∣ (d - r) := by
      constructor
      · rintro ⟨m, rfl⟩
        exact ⟨m - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩
      · intro h
        have heq : d = (d - r) + r := by omega
        rw [heq]; exact dvd_add h (dvd_refl r)
    by_cases hd : r ∣ d
    · obtain ⟨m, rfl⟩ := hd
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · omega
        · exact hm_pos
      have hdsub : r ∣ r * m - r := ⟨m - 1, by rw [Nat.mul_sub_left_distrib, mul_one]⟩
      have hdiv1 : (r * m) / r = m := Nat.mul_div_right m hr_pos
      have hdiv2 : (r * m - r) / r = m - 1 := by
        have heq : r * m - r = r * (m - 1) := by rw [Nat.mul_sub_left_distrib, mul_one]
        rw [heq, Nat.mul_div_right _ hr_pos]
      simp only [dvd_mul_right, hdsub, ↓reduceIte, hdiv1, hdiv2]
      unfold lmonomQ
      rw [AddMonoidAlgebra.single_mul_single, mul_one]
      have hnsm : α + (m - 1) • α = m • α := by
        conv_rhs => rw [show m = 1 + (m - 1) by omega, add_nsmul, one_nsmul]
      rw [hnsm]
    · simp [hd, mt hdvd_iff.mpr hd]
  · simp only [hle, hr_pos, true_and, ↓reduceIte]
    by_cases hd0 : d = 0
    · subst hd0; simp
    · have hd_pos : 0 < d := Nat.pos_of_ne_zero hd0
      have hnd : ¬ (r ∣ d) := fun h => hle (Nat.le_of_dvd hd_pos h)
      simp [hd_pos, hnd]

private lemma xDeriv_qLayerSingle {N : ℕ} (α : Fin N → ℤ) {m : ℕ} (hm : 1 ≤ m) :
    xDeriv (qLayerSingle α m) =
      (geomLogSeries α (2 * m - 1) - geomLogSeries α (2 * m)) * qLayerSingle α m := by
  have hr_even : 1 ≤ 2 * m := by omega
  have hr_odd : 1 ≤ 2 * m - 1 := by omega
  have hdouble : ∀ r : ℕ,
      monomQPowSeries α r (r : ℚ) + monomQPowSeries α r (r : ℚ) =
        monomQPowSeries α r ((2 * r : ℕ) : ℚ) := by
    intro r
    apply PowerSeries.ext
    intro d
    unfold monomQPowSeries
    simp only [map_add, PowerSeries.coeff_mk]
    by_cases h : d = r
    · subst h
      simp only [↓reduceIte]
      unfold lmonomQ
      rw [← AddMonoidAlgebra.single_add]
      congr 1; push_cast; ring
    · simp [h]
  have hsq_num : ∀ {r : ℕ}, 1 ≤ r →
      xDeriv ((oneSubMonomQPow α r) ^ 2) =
        (- geomLogSeries α r) * (oneSubMonomQPow α r) ^ 2 := by
    intro r hr
    set A := oneSubMonomQPow α r
    set B := invOneSubMonomQPow α r
    have hAB : A * B = 1 := oneSubMonomQPow_mul_invOneSubMonomQPow α hr
    have hdA : xDeriv A = - monomQPowSeries α r (r : ℚ) := xDeriv_oneSubMonomQPow α hr
    have hMB : monomQPowSeries α r ((2 * r : ℕ) : ℚ) * B = geomLogSeries α r :=
      monomQPowSeries_mul_invOneSubMonomQPow α hr
    calc
      xDeriv (A ^ 2)
        = xDeriv (A * A) := by rw [sq]
      _ = (xDeriv A + xDeriv A) * A := by rw [xDeriv_mul]; ring
      _ = (- (monomQPowSeries α r (r : ℚ) + monomQPowSeries α r (r : ℚ))) * (1 * A) := by
          rw [hdA, one_mul]; ring
      _ = (- monomQPowSeries α r ((2 * r : ℕ) : ℚ)) * ((A * B) * A) := by rw [hdouble, hAB]
      _ = (- (monomQPowSeries α r ((2 * r : ℕ) : ℚ) * B)) * A ^ 2 := by ring
      _ = (- geomLogSeries α r) * A ^ 2 := by rw [hMB]
  have hsq_den : ∀ {r : ℕ}, 1 ≤ r →
      xDeriv ((invOneSubMonomQPow α r) ^ 2) =
        geomLogSeries α r * (invOneSubMonomQPow α r) ^ 2 := by
    intro r hr
    set A := oneSubMonomQPow α r
    set B := invOneSubMonomQPow α r
    have hAB : A * B = 1 := oneSubMonomQPow_mul_invOneSubMonomQPow α hr
    have hd1 : xDeriv (1 : PowerSeries (LPolyQ N)) = 0 := by
      apply PowerSeries.ext
      intro d
      simp only [xDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_one]
      by_cases h : d = 0 <;> simp [h]
    have hdAB : xDeriv A * B + A * xDeriv B = 0 := by
      rw [← xDeriv_mul, hAB, hd1]
    have hAxB : A * xDeriv B = monomQPowSeries α r (r : ℚ) * B := by
      have h0 := hdAB
      rw [xDeriv_oneSubMonomQPow α hr] at h0
      calc
        A * xDeriv B = ((- monomQPowSeries α r (r : ℚ)) * B + A * xDeriv B) +
            monomQPowSeries α r (r : ℚ) * B := by ring
        _ = 0 + monomQPowSeries α r (r : ℚ) * B := by rw [h0]
        _ = monomQPowSeries α r (r : ℚ) * B := zero_add _
    have hMB : monomQPowSeries α r ((2 * r : ℕ) : ℚ) * B = geomLogSeries α r :=
      monomQPowSeries_mul_invOneSubMonomQPow α hr
    calc
      xDeriv (B ^ 2)
        = 1 * xDeriv (B * B) := by rw [sq, one_mul]
      _ = (A * B) * (xDeriv B * B + B * xDeriv B) := by rw [hAB, xDeriv_mul]
      _ = (A * xDeriv B + A * xDeriv B) * B ^ 2 := by ring
      _ = ((monomQPowSeries α r (r : ℚ) + monomQPowSeries α r (r : ℚ)) * B) * B ^ 2 := by
          rw [hAxB]; ring
      _ = (monomQPowSeries α r ((2 * r : ℕ) : ℚ) * B) * B ^ 2 := by rw [hdouble]
      _ = geomLogSeries α r * B ^ 2 := by rw [hMB]
  unfold qLayerSingle
  rw [xDeriv_mul, hsq_num hr_even, hsq_den hr_odd]
  ring

private lemma xDeriv_qLayerList {N : ℕ} (L : List (Fin N → ℤ)) {m : ℕ} (hm : 1 ≤ m) :
    xDeriv (qLayerList L m) =
      (L.map fun α => geomLogSeries α (2 * m - 1) - geomLogSeries α (2 * m)).sum *
        qLayerList L m := by
  induction L with
  | nil =>
    unfold qLayerList
    simp only [List.map_nil, List.prod_nil, List.sum_nil, zero_mul]
    apply PowerSeries.ext
    intro d
    simp only [xDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases h : d = 0 <;> simp [h]
  | cons α tl ih =>
    unfold qLayerList at ih ⊢
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    rw [xDeriv_mul, xDeriv_qLayerSingle α hm, ih]
    ring

private lemma xDeriv_adjointQProductTrunc {N : ℕ} (L : List (Fin N → ℤ)) :
    ∀ M : ℕ,
      xDeriv (adjointQProductTrunc L M) =
        (∑ m ∈ Finset.Icc 1 M,
          (L.map fun α => geomLogSeries α (2 * m - 1) - geomLogSeries α (2 * m)).sum) *
          adjointQProductTrunc L M
  | 0 => by
    unfold adjointQProductTrunc
    have hemp : Finset.Icc 1 0 = ∅ := by decide
    rw [hemp, Finset.prod_empty, Finset.sum_empty, zero_mul]
    apply PowerSeries.ext
    intro d
    simp only [xDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_one]
    by_cases h : d = 0 <;> simp [h]
  | M + 1 => by
    rw [adjointQProductTrunc_succ, xDeriv_mul, xDeriv_adjointQProductTrunc L M,
      xDeriv_qLayerList L (by omega)]
    have hsplit : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M + 1 ∉ Finset.Icc 1 M := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnot]
    ring

private lemma sum_Icc_odd_even {M : Type*} [AddCommGroup M] (g : ℕ → M) :
    ∀ K : ℕ,
      (∑ m ∈ Finset.Icc 1 K, (g (2 * m - 1) + g (2 * m))) =
        ∑ r ∈ Finset.Icc 1 (2 * K), g r
  | 0 => by simp
  | K + 1 => by
    have hs1 : Finset.Icc 1 (K + 1) = insert (K + 1) (Finset.Icc 1 K) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn1 : K + 1 ∉ Finset.Icc 1 K := by simp only [Finset.mem_Icc]; omega
    have hs2 : Finset.Icc 1 (2 * (K + 1)) =
        insert (2 * K + 2) (insert (2 * K + 1) (Finset.Icc 1 (2 * K))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hn2a : 2 * K + 2 ∉ insert (2 * K + 1) (Finset.Icc 1 (2 * K)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    have hn2b : 2 * K + 1 ∉ Finset.Icc 1 (2 * K) := by simp only [Finset.mem_Icc]; omega
    rw [hs1, Finset.sum_insert hn1, sum_Icc_odd_even g K, hs2,
      Finset.sum_insert hn2a, Finset.sum_insert hn2b]
    have h1 : 2 * (K + 1) - 1 = 2 * K + 1 := by omega
    have h2 : 2 * (K + 1) = 2 * K + 2 := by omega
    rw [h1, h2]
    abel

private lemma coeff_geomLog_alt_sum_single {N : ℕ} (α : Fin N → ℤ) {n d : ℕ}
    (hn1 : 1 ≤ n) (hnd : n ≤ d) :
    PowerSeries.coeff n
      (∑ m ∈ Finset.Icc 1 d, (geomLogSeries α (2 * m - 1) - geomLogSeries α (2 * m))) =
    ∑ k ∈ Finset.Icc 1 n,
      algebraMap ℚ (LPolyQ N) (((n : ℚ) / (k : ℚ)) * PowerSeries.coeff n (gPartSeries k)) *
        lmonomQ (k • α) 2 := by
  rw [map_sum]
  let g : ℕ → LPolyQ N := fun r =>
    if r % 2 = 1 then PowerSeries.coeff n (geomLogSeries α r)
    else - PowerSeries.coeff n (geomLogSeries α r)
  have hpair : ∀ m ∈ Finset.Icc 1 d,
      PowerSeries.coeff n (geomLogSeries α (2 * m - 1) - geomLogSeries α (2 * m)) =
        g (2 * m - 1) + g (2 * m) := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hodd : (2 * m - 1) % 2 = 1 := by omega
    have heven : (2 * m) % 2 ≠ 1 := by omega
    dsimp [g]
    rw [map_sub, sub_eq_add_neg, ite_eq_left_iff.mpr (fun h => False.elim (h hodd)),
      ite_eq_right_iff.mpr (fun h => False.elim (heven h))]
  rw [Finset.sum_congr rfl hpair, sum_Icc_odd_even g d]
  have hsub_r : Finset.Icc 1 n ⊆ Finset.Icc 1 (2 * d) :=
    Finset.Icc_subset_Icc_right (by omega)
  rw [← Finset.sum_subset hsub_r]
  · let D_set := (Finset.Icc 1 n).filter (fun r => r ∣ n)
    rw [← Finset.sum_subset (Finset.filter_subset _ _ : D_set ⊆ Finset.Icc 1 n)]
    · symm
      rw [← Finset.sum_subset (Finset.filter_subset _ _ : D_set ⊆ Finset.Icc 1 n)]
      · refine Finset.sum_bij (fun k _ => n / k) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢
          rcases hk with ⟨⟨hk1, hkn⟩, ⟨r, hr⟩⟩
          have hr_pos : 1 ≤ r := by
            rcases Nat.eq_zero_or_pos r with rfl | hpos
            · omega
            · exact hpos
          have hdiv : n / k = r := by rw [hr, Nat.mul_div_right r (by omega)]
          rw [hdiv]
          refine ⟨⟨hr_pos, ?_⟩, ⟨k, by rw [hr, mul_comm]⟩⟩
          calc r ≤ k * r := Nat.le_mul_of_pos_left r (by omega)
            _ = n := hr.symm
        · intro k1 hk1 k2 hk2 heq
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk1 hk2
          have h1 : k1 * (n / k1) = n := Nat.mul_div_cancel' hk1.2
          have h2 : k2 * (n / k2) = n := Nat.mul_div_cancel' hk2.2
          rw [heq] at h1
          have hpos : 0 < n / k2 := by
            rcases hk2.2 with ⟨r, hr⟩
            have hr1 : 1 ≤ r := by
              rcases Nat.eq_zero_or_pos r with rfl | hpos
              · omega
              · exact hpos
            rw [hr, Nat.mul_div_right r (by omega)]; omega
          exact Nat.eq_of_mul_eq_mul_right hpos (h1.trans h2.symm)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_Icc] at hr
          rcases hr with ⟨⟨hr1, hrn⟩, ⟨k, hk⟩⟩
          have hk1 : 1 ≤ k := by
            rcases Nat.eq_zero_or_pos k with rfl | hpos
            · omega
            · exact hpos
          have hdiv1 : n / r = k := by rw [hk, Nat.mul_div_right k (by omega)]
          have hdiv2 : n / k = r := by rw [hk, mul_comm, Nat.mul_div_right r (by omega)]
          refine ⟨k, ?_, hdiv2⟩
          simp only [Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨hk1, ?_⟩, ⟨r, by rw [hk, mul_comm]⟩⟩
          calc k ≤ r * k := Nat.le_mul_of_pos_left k (by omega)
            _ = n := hk.symm
        · intro k hk
          simp only [Finset.mem_filter, Finset.mem_Icc] at hk
          rcases hk with ⟨⟨hk1, hkn⟩, hkdvd⟩
          set r := n / k
          have hkr : k * r = n := Nat.mul_div_cancel' hkdvd
          have hr1 : 1 ≤ r := by
            rcases Nat.eq_zero_or_pos r with hr0 | hpos
            · rw [hr0, mul_zero] at hkr; omega
            · exact hpos
          have hrdvd : r ∣ n := ⟨k, by rw [← hkr, mul_comm]⟩
          have hnr : n / r = k := by rw [← hkr, mul_comm, Nat.mul_div_right k (by omega)]
          dsimp [g]
          unfold geomLogSeries gPartSeries
          simp only [PowerSeries.coeff_mk]
          have hr_pos : 0 < r := by omega
          have hk_pos : 0 < k := by omega
          have hn_pos : 0 < n := by omega
          simp only [hr_pos, hk_pos, hn_pos, hrdvd, hkdvd, and_self, ↓reduceIte, hnr]
          change algebraMap ℚ (LPolyQ N)
              (((n : ℚ) / (k : ℚ)) * (-1 : ℚ) ^ (r - 1)) * lmonomQ (k • α) 2 =
            if r % 2 = 1 then lmonomQ (k • α) ((2 * r : ℕ) : ℚ)
            else - lmonomQ (k • α) ((2 * r : ℕ) : ℚ)
          have hnk_q : (n : ℚ) / (k : ℚ) = (r : ℚ) := by
            have hk_ne : (k : ℚ) ≠ 0 := by positivity
            have hkr_q : (k : ℚ) * (r : ℚ) = (n : ℚ) := by exact_mod_cast hkr
            rw [← hkr_q, mul_div_cancel_left₀ _ hk_ne]
          rw [hnk_q, ← Algebra.smul_def]
          unfold lmonomQ
          rw [AddMonoidAlgebra.smul_single, smul_eq_mul]
          by_cases hodd : r % 2 = 1
          · rw [ite_eq_left_iff.mpr (fun h => False.elim (h hodd))]
            have hev_sub : Even (r - 1) := by
              refine ⟨(r - 1) / 2, ?_⟩; omega
            rw [hev_sub.neg_one_pow]
            congr 1; push_cast; ring
          · rw [ite_eq_right_iff.mpr (fun h => False.elim (hodd h)),
              ← AddMonoidAlgebra.single_neg]
            have hodd_sub : Odd (r - 1) := by
              refine ⟨(r - 2) / 2, ?_⟩; omega
            rw [hodd_sub.neg_one_pow]
            congr 1; push_cast; ring
      · intro k hk hnot
        simp only [Finset.mem_filter] at hnot
        have hndvd : ¬ (k ∣ n) := fun hd => hnot ⟨hk, hd⟩
        unfold gPartSeries
        rw [PowerSeries.coeff_mk]
        simp [hndvd]
    · intro r hr hnot
      simp only [Finset.mem_filter] at hnot
      have hndvd : ¬ (r ∣ n) := fun hd => hnot ⟨hr, hd⟩
      dsimp [g]
      unfold geomLogSeries
      rw [PowerSeries.coeff_mk]
      simp [hndvd]
  · intro r hr hnot
    rw [Finset.mem_Icc] at hr hnot
    have hgt : n < r := by omega
    have hndvd : ¬ (r ∣ n) :=
      fun hd => (not_le_of_gt hgt) (Nat.le_of_dvd (by omega) hd)
    dsimp [g]
    unfold geomLogSeries
    rw [PowerSeries.coeff_mk]
    simp [hndvd]

private lemma xDeriv_adjointQProduct {N : ℕ} (L : List (Fin N → ℤ)) :
    xDeriv (adjointQProduct L) =
      qLogWeightSeries (fun k => (L.map (fun α => lmonomQ (k • α) 2)).sum) *
        adjointQProduct L := by
  apply PowerSeries.ext
  intro d
  cases d with
  | zero =>
    simp only [xDeriv, qLogWeightSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    have hant0 : Finset.antidiagonal 0 = {(0, 0)} := rfl
    simp [hant0]
  | succ d' =>
    set d := d' + 1
    have hlhs :
        PowerSeries.coeff d (xDeriv (adjointQProduct L)) =
          PowerSeries.coeff d (xDeriv (adjointQProductTrunc L d)) := by
      simp only [xDeriv, PowerSeries.coeff_mk,
        coeff_adjointQProduct_eq_trunc L (le_refl d)]
    rw [hlhs, xDeriv_adjointQProductTrunc L d, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.mem_antidiagonal] at hp
    rw [← coeff_adjointQProduct_eq_trunc L (by omega : p.2 ≤ d)]
    congr 1
    by_cases hp1 : p.1 = 0
    · rw [hp1]
      simp only [qLogWeightSeries, PowerSeries.coeff_mk]
      have hemp : Finset.Icc 1 0 = ∅ := by decide
      rw [hemp, Finset.sum_empty, map_sum]
      apply Finset.sum_eq_zero
      intro m _
      have h0_list :
          ∀ L' : List (Fin N → ℤ),
            PowerSeries.coeff 0
              ((L'.map fun α => geomLogSeries α (2 * m - 1) - geomLogSeries α (2 * m)).sum) = 0 := by
        intro L'
        induction L' with
        | nil => simp
        | cons α tl ih =>
          rw [List.map_cons, List.sum_cons, map_add, ih, add_zero, map_sub]
          simp [geomLogSeries]
      exact h0_list L
    · have hp1_ge : 1 ≤ p.1 := by omega
      have hp1_le : p.1 ≤ d := by omega
      have hlist_coeff :
          ∀ L' : List (Fin N → ℤ),
            PowerSeries.coeff p.1
              (∑ m ∈ Finset.Icc 1 d,
                (L'.map fun α => geomLogSeries α (2 * m - 1) - geomLogSeries α (2 * m)).sum) =
            ∑ k ∈ Finset.Icc 1 p.1,
              algebraMap ℚ (LPolyQ N)
                (((p.1 : ℚ) / (k : ℚ)) * PowerSeries.coeff p.1 (gPartSeries k)) *
                (L'.map (fun α => lmonomQ (k • α) 2)).sum := by
        intro L'
        induction L' with
        | nil => simp
        | cons α tl ih =>
          have hsplit_sum :
              (∑ m ∈ Finset.Icc 1 d,
                ((α :: tl).map fun β =>
                  geomLogSeries β (2 * m - 1) - geomLogSeries β (2 * m)).sum) =
              (∑ m ∈ Finset.Icc 1 d,
                (geomLogSeries α (2 * m - 1) - geomLogSeries α (2 * m))) +
              (∑ m ∈ Finset.Icc 1 d,
                (tl.map fun β =>
                  geomLogSeries β (2 * m - 1) - geomLogSeries β (2 * m)).sum) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro m _; simp
          rw [hsplit_sum, map_add, coeff_geomLog_alt_sum_single α hp1_ge hp1_le, ih,
            ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro k _
          simp only [List.map_cons, List.sum_cons, mul_add]
      rw [hlist_coeff L]
      simp [qLogWeightSeries]

theorem cycleIndexQSeries_eq_adjointQProduct {N : ℕ}
    (w : ℕ → LPolyQ N) (L : List (Fin N → ℤ))
    (hw : ∀ k : ℕ, w k = (L.map (fun α => lmonomQ (k • α) 2)).sum) :
    cycleIndexQSeries w = adjointQProduct L := by
  have hw_fun : w = fun k => (L.map (fun α => lmonomQ (k • α) 2)).sum := funext hw
  subst hw_fun
  apply eq_of_xDeriv_eq_mul
    (qLogWeightSeries (fun k => (L.map (fun α => lmonomQ (k • α) 2)).sum))
  · simp [qLogWeightSeries]
  · rw [adjointQProduct_coeff_zero]
    unfold cycleIndexQSeries
    rw [PowerSeries.coeff_mk]
    let p0 : Partition 0 :=
      { parts := []
        pos := by simp
        sorted := by simp
        sum_eq := by simp }
    have huniv : (Finset.univ : Finset (Partition 0)) = {p0} := by
      ext lam
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Partition.ext
      cases h : lam.parts with
      | nil => rfl
      | cons a tl =>
        have hpos := lam.pos a (by rw [h]; exact List.mem_cons_self)
        have hsum := lam.sum_eq
        rw [h, List.sum_cons] at hsum
        omega
    simp [huniv, p0, zLambda, gLambdaSeries]
    exact AddMonoidAlgebra.one_def.symm
  · exact xDeriv_cycleIndexQSeries _
  · exact xDeriv_adjointQProduct L

/-- **Theorem 7D-LHS (Langlands-Dual Orthogonal Adjoint `q`-Product Formula for Conjecture 6.2)**:
For every rank `N ≥ 0`, the left-hand `q`-series `amdeberhanQSeriesLHS N` equals the normalized
`SO(2N+1)` (type `B_N`) Weyl constant term of the infinite alternating `q`-product
`∏_{m ≥ 1} ((1 - q^{2m}) / (1 - q^{2m-1}))^{2N} ∏_{α ∈ Φ(B_N)} ((1 - q^{2m} u^α) / (1 - q^{2m-1} u^α))^2`. -/
theorem conjecture_6_2_orthogonal_product (N : ℕ) :
    amdeberhanQSeriesLHS N =
      PowerSeries.mk fun d =>
        ((2 ^ N * N.factorial : ℕ) : ℚ)⁻¹ *
          ctQ (intToQPoly (orthogonalKernel N) *
            PowerSeries.coeff d
              ((adjointQProduct [(0 : Fin N → ℤ)]) ^ N * adjointQProduct (phiBList N))) := by
  ext d
  simp only [amdeberhanQSeriesLHS, PowerSeries.coeff_mk]
  have hW_ne : ((2 ^ N * N.factorial : ℕ) : ℚ) ≠ 0 := by
    have hpos : 0 < 2 ^ N * N.factorial := Nat.mul_pos (by positivity) (Nat.factorial_pos N)
    exact_mod_cast (ne_of_gt hpos)
  suffices hmul :
      ((2 ^ N * N.factorial : ℕ) : ℚ) *
        (∑ n ∈ Finset.range (d + 1),
          ∑ lam : Partition n,
            ((amdeberhanLHS N lam : ℚ) / (zLambda lam : ℚ)) *
              PowerSeries.coeff d (gLambdaSeries lam)) =
      ctQ (intToQPoly (orthogonalKernel N) *
        PowerSeries.coeff d
          ((adjointQProduct [(0 : Fin N → ℤ)]) ^ N * adjointQProduct (phiBList N))) by
    rw [← hmul, inv_mul_cancel_left₀ hW_ne]
  have hprod_eq :
      (adjointQProduct [(0 : Fin N → ℤ)]) ^ N * adjointQProduct (phiBList N) =
        cycleIndexQSeries (fun k => intToQPoly (orthogonalFactor N k)) := by
    rw [cycleIndexQSeries_eq_adjointQProduct _ (orthAdjointList N) (intToQPoly_orthogonalFactor N)]
    unfold orthAdjointList
    rw [adjointQProduct_append, adjointQProduct_replicate]
  rw [hprod_eq]
  simp only [cycleIndexQSeries, PowerSeries.coeff_mk, Finset.mul_sum, ctQ_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro lam _
  have hlhs := amdeberhanLHS_eq_orthogonal_ct N lam
  have hlhs_q :
      ((2 ^ N * N.factorial : ℕ) : ℚ) * (amdeberhanLHS N lam : ℚ) =
        ctQ (intToQPoly (orthogonalKernel N * (lam.parts.map (orthogonalFactor N)).prod)) := by
    rw [ctQ_intToQPoly]
    exact_mod_cast hlhs
  have hdiv :
      ((2 ^ N * N.factorial : ℕ) : ℚ) *
        (((amdeberhanLHS N lam : ℚ) / (zLambda lam : ℚ)) *
          PowerSeries.coeff d (gLambdaSeries lam)) =
      ((zLambda lam : ℚ)⁻¹ * PowerSeries.coeff d (gLambdaSeries lam)) *
        (((2 ^ N * N.factorial : ℕ) : ℚ) * (amdeberhanLHS N lam : ℚ)) := by
    ring
  rw [hdiv, hlhs_q, map_mul, map_listProd, List.map_map, Function.comp_def]
  have hpull :
      intToQPoly (orthogonalKernel N) *
        (algebraMap ℚ (LPolyQ N)
          ((zLambda lam : ℚ)⁻¹ * PowerSeries.coeff d (gLambdaSeries lam)) *
          (List.map (fun k => intToQPoly (orthogonalFactor N k)) lam.parts).prod) =
      algebraMap ℚ (LPolyQ N)
        ((zLambda lam : ℚ)⁻¹ * PowerSeries.coeff d (gLambdaSeries lam)) *
        (intToQPoly (orthogonalKernel N) *
          (List.map (fun k => intToQPoly (orthogonalFactor N k)) lam.parts).prod) := by
    ring
  rw [hpull, ctQ_algebraMap_mul]

/-- **Theorem 7D-RHS (Langlands-Dual Symplectic Adjoint `q`-Product Formula for Conjecture 6.2)**:
For every rank `N ≥ 0`, the right-hand `q`-series `amdeberhanQSeriesRHS N` equals the normalized
`USp(2N)` (type `C_N`) Weyl constant term of the infinite alternating `q`-product
`∏_{m ≥ 1} ((1 - q^{2m}) / (1 - q^{2m-1}))^{2N} ∏_{α ∈ Φ(C_N)} ((1 - q^{2m} u^α) / (1 - q^{2m-1} u^α))^2`. -/
theorem conjecture_6_2_symplectic_product (N : ℕ) :
    amdeberhanQSeriesRHS N =
      PowerSeries.mk fun d =>
        ((2 ^ N * N.factorial : ℕ) : ℚ)⁻¹ *
          ctQ (intToQPoly (symplecticKernel N) *
            PowerSeries.coeff d
              ((adjointQProduct [(0 : Fin N → ℤ)]) ^ N * adjointQProduct (phiCList N))) := by
  ext d
  simp only [amdeberhanQSeriesRHS, PowerSeries.coeff_mk]
  have hW_ne : ((2 ^ N * N.factorial : ℕ) : ℚ) ≠ 0 := by
    have hpos : 0 < 2 ^ N * N.factorial := Nat.mul_pos (by positivity) (Nat.factorial_pos N)
    exact_mod_cast (ne_of_gt hpos)
  suffices hmul :
      ((2 ^ N * N.factorial : ℕ) : ℚ) *
        (∑ n ∈ Finset.range (d + 1),
          ∑ lam : Partition n,
            ((amdeberhanRHS N lam : ℚ) / (zLambda lam : ℚ)) *
              PowerSeries.coeff d (gLambdaSeries lam)) =
      ctQ (intToQPoly (symplecticKernel N) *
        PowerSeries.coeff d
          ((adjointQProduct [(0 : Fin N → ℤ)]) ^ N * adjointQProduct (phiCList N))) by
    rw [← hmul, inv_mul_cancel_left₀ hW_ne]
  have hprod_eq :
      (adjointQProduct [(0 : Fin N → ℤ)]) ^ N * adjointQProduct (phiCList N) =
        cycleIndexQSeries (fun k => intToQPoly (symplecticFactor N k)) := by
    rw [cycleIndexQSeries_eq_adjointQProduct _ (sympAdjointList N) (intToQPoly_symplecticFactor N)]
    unfold sympAdjointList
    rw [adjointQProduct_append, adjointQProduct_replicate]
  rw [hprod_eq]
  simp only [cycleIndexQSeries, PowerSeries.coeff_mk, Finset.mul_sum, ctQ_sum]
  apply Finset.sum_congr rfl
  intro n _
  apply Finset.sum_congr rfl
  intro lam _
  have hrhs := amdeberhanRHS_eq_symplectic_ct N lam
  have hrhs_q :
      ((2 ^ N * N.factorial : ℕ) : ℚ) * (amdeberhanRHS N lam : ℚ) =
        ctQ (intToQPoly (symplecticKernel N * (lam.parts.map (symplecticFactor N)).prod)) := by
    rw [ctQ_intToQPoly]
    exact_mod_cast hrhs
  have hdiv :
      ((2 ^ N * N.factorial : ℕ) : ℚ) *
        (((amdeberhanRHS N lam : ℚ) / (zLambda lam : ℚ)) *
          PowerSeries.coeff d (gLambdaSeries lam)) =
      ((zLambda lam : ℚ)⁻¹ * PowerSeries.coeff d (gLambdaSeries lam)) *
        (((2 ^ N * N.factorial : ℕ) : ℚ) * (amdeberhanRHS N lam : ℚ)) := by
    ring
  rw [hdiv, hrhs_q, map_mul, map_listProd, List.map_map, Function.comp_def]
  have hpull :
      intToQPoly (symplecticKernel N) *
        (algebraMap ℚ (LPolyQ N)
          ((zLambda lam : ℚ)⁻¹ * PowerSeries.coeff d (gLambdaSeries lam)) *
          (List.map (fun k => intToQPoly (symplecticFactor N k)) lam.parts).prod) =
      algebraMap ℚ (LPolyQ N)
        ((zLambda lam : ℚ)⁻¹ * PowerSeries.coeff d (gLambdaSeries lam)) *
        (intToQPoly (symplecticKernel N) *
          (List.map (fun k => intToQPoly (symplecticFactor N k)) lam.parts).prod) := by
    ring
  rw [hpull, ctQ_algebraMap_mul]

end SymmetricRiordanEv
