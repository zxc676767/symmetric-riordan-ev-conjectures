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
   2026, P1.50): for all `n ≥ 0`,
   `∑_{λ ⊢ n} z_λ⁻¹ · amdeberhanLHS 1 λ = ∑_{λ ⊢ n} z_λ⁻¹ · amdeberhanRHS 1 λ`
   equals `C(n/2 + 2, 2)` for even `n` and `0` for odd `n`, with rational generating series
   `(1 - t^2)⁻³`.
2. **Theorem 6 (`question_2_1_N2_molien_weyl`)**:
   Exact 10-root `Sp(4)` Molien–Weyl inverse-square product constant-term representation for the
   `N = 2` centralizer-weighted character sum of Question 2.1 for all `n ≥ 0`.
3. **Theorem 7 (`conjecture_6_2_N1`, `conjecture_6_2_N2`, `conjecture_6_2_below_threshold`)**:
   Complete proof of Amdeberhan's `q`-series Conjecture 6.2 to all orders in `ℚ⟦q⟧` for `N = 1`
   and `N = 2`, and up to order `q^{2N+1}` (`d ≤ 2N + 1`) for every `N ≥ 0`.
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

end SymmetricRiordanEv
