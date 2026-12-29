module

public import SymmetricRiordanEv.WestremEv
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.Data.Fin.Tuple.Sort

@[expose] public noncomputable section

/-!
# Weyl's Polynomial Bialternant Expansion (Division-Free Form)

For any `m ≥ 0` and any `S_m`-symmetric, nonnegative homogeneous polynomial `F ∈ LPoly m` of total
degree `M`, this module proves Weyl's division-free bialternant expansion:
`vdmPoly m * F = ∑_{μ ⊢ M, ℓ(μ) ≤ m} ct(invPartMonom m μ * vdmRatio m * F) • alternant m μ`,
where `vdmPoly m = ∏_{0 ≤ i < j < m} (xᵢ - xⱼ)` and
`alternant m μ = ∑_{σ ∈ S_m} sgn(σ) • x^{β(μ) ∘ σ}`.
-/

namespace SymmetricRiordanEv

/-! ## 1. Permutation Action on `LPoly m` -/

lemma mapDomain_apply_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {g : α → β} (hg : Function.Injective g) (x : α →₀ ℤ) (a : α) :
    (Finsupp.mapDomain g x) (g a) = x a := by
  rw [Finsupp.mapDomain_apply]
  have hcongr :
      (fun (a' : α) (m : ℤ) => (Finsupp.single (g a') m) (g a)) =
      (fun (a' : α) (m : ℤ) => (Finsupp.single a' m) a) := by
    ext a' m
    simp only [Finsupp.single_apply, hg.eq_iff]
  rw [hcongr, ← Finsupp.sum_apply, Finsupp.sum_single]

/-- Additive monoid homomorphism permuting exponent coordinates by `σ : Perm (Fin m)`. -/
def permExpHom {m : ℕ} (σ : Equiv.Perm (Fin m)) : (Fin m → ℤ) →+ (Fin m → ℤ) where
  toFun e i := e (σ.symm i)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Ring homomorphism on `LPoly m` permuting variables `xᵢ ↦ x_{σ(i)}`. -/
def permPoly {m : ℕ} (σ : Equiv.Perm (Fin m)) : LPoly m →+* LPoly m :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (permExpHom σ)

lemma permExpHom_injective {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    Function.Injective (permExpHom σ) := by
  intro e1 e2 h
  ext i
  have := congrFun h (σ i)
  simpa [permExpHom] using this

lemma permPoly_coeff {m : ℕ} (σ : Equiv.Perm (Fin m)) (P : LPoly m) (e : Fin m → ℤ) :
    (permPoly σ P).coeff e = P.coeff (fun i => e (σ i)) := by
  have heq : e = permExpHom σ (fun i => e (σ i)) := by
    ext j
    simp [permExpHom]
  conv_lhs => rw [heq]
  exact mapDomain_apply_of_injective (permExpHom_injective σ) P.coeff (fun i => e (σ i))

lemma permPoly_lvar {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) (d : ℤ) :
    permPoly σ (lvar i d) = lvar (σ i) d := by
  ext e
  rw [permPoly_coeff]
  change (Finsupp.single (Pi.single i d) (1 : ℤ)) (fun j => e (σ j)) =
    (Finsupp.single (Pi.single (σ i) d) (1 : ℤ)) e
  simp only [Finsupp.single_apply]
  have hcond : ((fun j => e (σ j)) = Pi.single i d) ↔ (e = Pi.single (σ i) d) := by
    constructor
    · intro h
      ext k
      have := congrFun h (σ.symm k)
      simp only [Equiv.apply_symm_apply] at this
      rw [this]
      by_cases hk : k = σ i
      · subst hk; simp
      · have hne : σ.symm k ≠ i := fun h0 => hk (by rw [← h0, Equiv.apply_symm_apply])
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hk]
    · rintro rfl
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · have hne : σ j ≠ σ i := σ.injective.ne hj
        rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hj]
  simp only [hcond]

lemma permPoly_one {m : ℕ} (P : LPoly m) : permPoly (1 : Equiv.Perm (Fin m)) P = P := by
  ext e
  rw [permPoly_coeff]
  rfl

lemma permPoly_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) (P : LPoly m) :
    permPoly (σ * τ) P = permPoly σ (permPoly τ P) := by
  ext e
  simp only [permPoly_coeff, Equiv.Perm.coe_mul, Function.comp_apply]

lemma permPoly_zsmul {m : ℕ} (σ : Equiv.Perm (Fin m)) (c : ℤ) (P : LPoly m) :
    permPoly σ (c • P) = c • permPoly σ P := by
  rw [zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast]

/-! ## 2. Polynomial Vandermonde `vdmPoly m` and Alternating Sign Law -/

/-- Polynomial Vandermonde `∏_{0 ≤ i < j < m} (xᵢ - xⱼ)`. -/
def vdmPoly (m : ℕ) : LPoly m :=
  ∏ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
    (lvar p.1 1 - lvar p.2 1)

/-- Staircase exponent vector `δ_m = (m - 1, m - 2, …, 0)`. -/
def staircaseExp (m : ℕ) : Fin m → ℤ :=
  fun i => ((m - 1 - i.val : ℕ) : ℤ)

/-- Shifted partition exponent vector `β(μ)_i = μ_i + m - 1 - i`. -/
def betaExp {M : ℕ} (m : ℕ) (mu : Partition M) : Fin m → ℤ :=
  fun i => ((mu.get i.val + (m - 1 - i.val) : ℕ) : ℤ)

lemma staircaseExp_eq_sum_pairs (m : ℕ) :
    staircaseExp m =
      ∑ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
        (Pi.single p.1 (1 : ℤ) : Fin m → ℤ) := by
  ext i
  let S := (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)
  change ((m - 1 - i.val : ℕ) : ℤ) = (∑ p ∈ S, (Pi.single p.1 (1 : ℤ) : Fin m → ℤ)) i
  rw [Finset.sum_apply]
  have hsum :
      (∑ p ∈ S, (Pi.single p.1 (1 : ℤ) : Fin m → ℤ) i) =
      ((S.filter (fun p => p.1 = i)).card : ℤ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro p _
    by_cases hpi : p.1 = i
    · simp [hpi]
    · simp [hpi]
  rw [hsum]
  congr 1
  have hcard :
      (S.filter (fun p => p.1 = i)).card =
      ((Finset.univ : Finset (Fin m)).filter (fun j => i < j)).card := by
    symm
    refine Finset.card_bij (fun j _ => (i, j)) ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_filter] at hj
      simp [S, hj.2]
    · intro j1 _ j2 _ h
      exact (Prod.mk.inj h).2
    · intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨p.2, ?_, Prod.ext hp.2.symm rfl⟩
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hp.2 ▸ hp.1⟩
  rw [hcard]
  have hIoi : (Finset.univ : Finset (Fin m)).filter (fun j => i < j) = Finset.Ioi i := by
    ext j; simp
  rw [hIoi, Fin.card_Ioi]

lemma lmonom_sum_one {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → (Fin m → ℤ)) :
    lmonom (∑ a ∈ s, g a) 1 = ∏ a ∈ s, lmonom (g a) 1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [lmonom, AddMonoidAlgebra.one_def]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, ← ih]
    unfold lmonom
    rw [AddMonoidAlgebra.single_mul_single, one_mul]

lemma lmonom_staircase_mul_vdmRatio (m : ℕ) :
    lmonom (staircaseExp m) 1 * vdmRatio m = vdmPoly m := by
  rw [staircaseExp_eq_sum_pairs, lmonom_sum_one]
  unfold vdmRatio vdmPoly
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro p _
  change lvar p.1 1 * (1 - lvar p.2 1 * lvar p.1 (-1)) = lvar p.1 1 - lvar p.2 1
  rw [mul_sub, mul_one, mul_comm (lvar p.2 1), ← mul_assoc, lvar_mul_same]
  have h1 : (1 : ℤ) + (-1 : ℤ) = 0 := by ring
  rw [h1]
  have h0 : lvar p.1 0 = 1 := by
    unfold lvar
    rw [Pi.single_zero, AddMonoidAlgebra.one_def]
  rw [h0, one_mul]

lemma coeff_eq_ct_mul_neg {m : ℕ} (Q : LPoly m) (b : Fin m → ℤ) :
    ct (lmonom (-b) 1 * Q) = Q.coeff b := by
  unfold ct lmonom
  rw [AddMonoidAlgebra.coeff_mul]
  change ((Finsupp.single (-b) (1 : ℤ)).sum fun m₁ r₁ =>
    Q.coeff.sum fun m₂ r₂ => if m₁ + m₂ = 0 then r₁ * r₂ else 0) = Q.coeff b
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum]
  by_cases hb : b ∈ Q.coeff.support
  · rw [Finset.sum_eq_single b]
    · simp
    · intro e _ heb
      have hne : -b + e ≠ 0 := by
        intro h
        apply heb
        ext i
        have := congrFun h i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
        omega
      simp only [hne, ↓reduceIte]
    · intro hnot
      exact False.elim (hnot hb)
  · rw [Finset.sum_eq_zero]
    · exact (Finsupp.notMem_support_iff.mp hb).symm
    · intro e he
      have heb : e ≠ b := fun h => hb (h ▸ he)
      have hne : -b + e ≠ 0 := by
        intro h
        apply heb
        ext i
        have := congrFun h i
        simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
        omega
      simp only [hne, ↓reduceIte]

/-- Frobenius evaluation against `F` equals the `β(μ)`-coefficient of `vdmPoly m * F`. -/
lemma ct_invPartMonom_vdmRatio_eq_coeff {M : ℕ} (m : ℕ) (mu : Partition M) (F : LPoly m) :
    ct (invPartMonom m mu * vdmRatio m * F) = (vdmPoly m * F).coeff (betaExp m mu) := by
  rw [← coeff_eq_ct_mul_neg (vdmPoly m * F) (betaExp m mu)]
  congr 1
  rw [← lmonom_staircase_mul_vdmRatio]
  have hmon : lmonom (-betaExp m mu) 1 * lmonom (staircaseExp m) 1 = invPartMonom m mu := by
    unfold lmonom invPartMonom
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    ext i
    simp only [Pi.add_apply, Pi.neg_apply, betaExp, staircaseExp]
    push_cast
    ring
  calc
    invPartMonom m mu * vdmRatio m * F
      = (lmonom (-betaExp m mu) 1 * lmonom (staircaseExp m) 1) * vdmRatio m * F := by rw [hmon]
    _ = lmonom (-betaExp m mu) 1 * (lmonom (staircaseExp m) 1 * vdmRatio m * F) := by ring

/-- Embedding `LPoly m →+* LPoly (m + 1)` into the first `m` variables. -/
def liftFirstPoly (m : ℕ) : LPoly m →+* LPoly (m + 1) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ
    { toFun := snocZero
      map_zero' := snocZero_zero
      map_add' := snocZero_add }

lemma liftFirstPoly_coeff_of_last_zero {m : ℕ} (P : LPoly m) (e : Fin (m + 1) → ℤ)
    (hlast : e (Fin.last m) = 0) :
    (liftFirstPoly m P).coeff e = P.coeff (fun j : Fin m => e j.castSucc) := by
  have he : e = snocZero (fun j : Fin m => e j.castSucc) := by
    ext k
    refine Fin.lastCases ?_ ?_ k
    · simpa using hlast
    · intro j; simp
  conv_lhs => rw [he]
  exact mapDomain_apply_of_injective (snoc_zero_injective m) P.coeff _

lemma liftFirstPoly_coeff_of_last_ne {m : ℕ} (P : LPoly m) (e : Fin (m + 1) → ℤ)
    (hlast : e (Fin.last m) ≠ 0) :
    (liftFirstPoly m P).coeff e = 0 := by
  have hnot : e ∉ Set.range (snocZero (m := m)) := by
    rintro ⟨f, hf⟩
    have := congrFun hf (Fin.last m)
    simp at this
    exact hlast this.symm
  exact Finsupp.mapDomain_of_notMem_range P.coeff _ hnot

lemma liftFirstPoly_lvar (m : ℕ) (i : Fin m) (d : ℤ) :
    liftFirstPoly m (lvar i d) = lvar i.castSucc d := by
  ext e
  have hsingle : ∀ j : Fin m,
      (Pi.single i.castSucc d : Fin (m + 1) → ℤ) j.castSucc =
        (Pi.single i d : Fin m → ℤ) j := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hji]
  by_cases hlast : e (Fin.last m) = 0
  · rw [liftFirstPoly_coeff_of_last_zero _ _ hlast]
    change (Finsupp.single (Pi.single i d) (1 : ℤ)) (fun j => e j.castSucc) =
      (Finsupp.single (Pi.single i.castSucc d) (1 : ℤ)) e
    simp only [Finsupp.single_apply]
    have hcond : ((fun j => e j.castSucc) = Pi.single i d) ↔ (e = Pi.single i.castSucc d) := by
      constructor
      · intro h
        ext k
        refine Fin.lastCases ?_ ?_ k
        · have hne : Fin.last m ≠ i.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last i)
          rw [hlast, Pi.single_eq_of_ne hne]
        · intro j
          have := congrFun h j
          change e j.castSucc = (Pi.single i d : Fin m → ℤ) j at this
          rw [this, hsingle j]
      · rintro rfl
        ext j
        exact hsingle j
    simp only [hcond]
  · rw [liftFirstPoly_coeff_of_last_ne _ _ hlast]
    change 0 = (Finsupp.single (Pi.single i.castSucc d) (1 : ℤ)) e
    simp only [Finsupp.single_apply]
    have hne : e ≠ Pi.single i.castSucc d := by
      intro h
      apply hlast
      rw [h, Pi.single_eq_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last i))]
    simp [hne]

lemma vdmPoly_succ (m : ℕ) :
    vdmPoly (m + 1) =
      liftFirstPoly m (vdmPoly m) *
        ∏ i : Fin m, (lvar i.castSucc 1 - lvar (Fin.last m) 1) := by
  unfold vdmPoly
  let S := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p => p.1 < p.2)
  let S0 := S.filter (fun p => p.2 ≠ Fin.last m)
  let S1 := S.filter (fun p => p.2 = Fin.last m)
  have hunion : S = S0 ∪ S1 := by
    ext p
    simp only [S0, S1, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro p h0 h1
    simp only [S0, S1, Finset.mem_filter] at h0 h1
    exact h0.2 h1.2
  change (∏ p ∈ S, (lvar p.1 1 - lvar p.2 1)) = _
  rw [hunion, Finset.prod_union hdisj]
  congr 1
  · rw [map_prod]
    symm
    refine Finset.prod_bij (fun q _ => (q.1.castSucc, q.2.castSucc)) ?_ ?_ ?_ ?_
    · intro q hq
      rw [Finset.mem_filter] at hq
      simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hq.2, ne_of_lt (Fin.castSucc_lt_last q.2)⟩
    · intro q1 _ q2 _ h
      rcases q1 with ⟨a1, b1⟩
      rcases q2 with ⟨a2, b2⟩
      simp only [Prod.mk.injEq, Fin.castSucc_inj] at h
      exact Prod.ext h.1 h.2
    · intro p hp
      have hp1 : p.1 ≠ Fin.last m :=
        ne_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp (Finset.filter_subset _ _ hp)).2 (Fin.le_last _))
      have hp2 : p.2 ≠ Fin.last m := (Finset.mem_filter.mp hp).2
      refine ⟨(p.1.castPred hp1, p.2.castPred hp2), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact Fin.castPred_lt_castPred_iff.mpr (Finset.mem_filter.mp (Finset.filter_subset _ _ hp)).2
      · exact Prod.ext (Fin.castSucc_castPred p.1 hp1) (Fin.castSucc_castPred p.2 hp2)
    · intro q _
      simp [map_sub, liftFirstPoly_lvar]
  · symm
    refine Finset.prod_bij (fun i _ => (i.castSucc, Fin.last m)) ?_ ?_ ?_ ?_
    · intro i _
      simp [S1, S, Fin.castSucc_lt_last]
    · intro i1 _ i2 _ h
      exact Fin.castSucc_inj.mp (Prod.mk.inj h).1
    · intro p hp
      simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have hp1 : p.1 ≠ Fin.last m := by
        rw [← hp.2]
        exact ne_of_lt hp.1
      refine ⟨p.1.castPred hp1, Finset.mem_univ _, ?_⟩
      exact Prod.ext (Fin.castSucc_castPred p.1 hp1) hp.2.symm
    · intro _ _
      rfl

/-- Embed a permutation of `Fin m` into `Fin (m + 1)` fixing `Fin.last m`. -/
def liftPermLast {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.Perm.extendDomain σ (Fin.castSuccEmb.toEquivRange)

lemma liftPermLast_castSucc {m : ℕ} (σ : Equiv.Perm (Fin m)) (i : Fin m) :
    liftPermLast σ i.castSucc = (σ i).castSucc := by
  exact Equiv.Perm.extendDomain_apply_image σ (Fin.castSuccEmb.toEquivRange) i

lemma liftPermLast_last {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    liftPermLast σ (Fin.last m) = Fin.last m := by
  unfold liftPermLast
  apply Equiv.Perm.extendDomain_apply_not_subtype
  rintro ⟨i, hi⟩
  exact ne_of_lt (Fin.castSucc_lt_last i) hi

lemma permPoly_liftFirstPoly {m : ℕ} (σ : Equiv.Perm (Fin m)) (P : LPoly m) :
    permPoly (liftPermLast σ) (liftFirstPoly m P) = liftFirstPoly m (permPoly σ P) := by
  ext e
  rw [permPoly_coeff]
  by_cases hlast : e (Fin.last m) = 0
  · have hlast' : (fun i : Fin (m + 1) => e (liftPermLast σ i)) (Fin.last m) = 0 := by
      simp [liftPermLast_last, hlast]
    rw [liftFirstPoly_coeff_of_last_zero _ _ hlast',
      liftFirstPoly_coeff_of_last_zero _ _ hlast, permPoly_coeff]
    congr 1
    ext j
    simp [liftPermLast_castSucc]
  · have hlast' : (fun i : Fin (m + 1) => e (liftPermLast σ i)) (Fin.last m) ≠ 0 := by
      simpa [liftPermLast_last] using hlast
    rw [liftFirstPoly_coeff_of_last_ne _ _ hlast',
      liftFirstPoly_coeff_of_last_ne _ _ hlast]

lemma swap_conj_eq {α : Type*} [DecidableEq α] {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Equiv.swap a c = Equiv.swap a b * Equiv.swap b c * Equiv.swap a b := by
  apply Equiv.ext
  intro x
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hxa : x = a
  · subst hxa
    rw [Equiv.swap_apply_left, Equiv.swap_apply_left, Equiv.swap_apply_left,
      Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm]
  · by_cases hxb : x = b
    · subst hxb
      rw [Equiv.swap_apply_of_ne_of_ne hab.symm hbc, Equiv.swap_apply_right,
        Equiv.swap_apply_of_ne_of_ne hab hac, Equiv.swap_apply_left]
    · by_cases hxc : x = c
      · subst hxc
        rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm,
          Equiv.swap_apply_right, Equiv.swap_apply_right]
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb,
          Equiv.swap_apply_of_ne_of_ne hxb hxc, Equiv.swap_apply_of_ne_of_ne hxa hxb]

lemma permPoly_vdmPoly_swap : ∀ (m : ℕ) (i j : Fin m), i ≠ j →
    permPoly (Equiv.swap i j) (vdmPoly m) = - vdmPoly m
  | 0, i, _, _ => Fin.elim0 i
  | 1, i, j, hij => False.elim (hij (Subsingleton.elim i j))
  | m + 2, i, j, hij => by
    have hcast : ∀ (a b : Fin (m + 1)), a ≠ b →
        permPoly (Equiv.swap a.castSucc b.castSucc) (vdmPoly (m + 2)) = - vdmPoly (m + 2) := by
      intro a b hab
      have hlift : Equiv.swap a.castSucc b.castSucc = liftPermLast (Equiv.swap a b) := by
        apply Equiv.ext
        intro k
        refine Fin.lastCases ?_ ?_ k
        · rw [liftPermLast_last, Equiv.swap_apply_of_ne_of_ne
            (ne_of_gt (Fin.castSucc_lt_last a)) (ne_of_gt (Fin.castSucc_lt_last b))]
        · intro c
          rw [liftPermLast_castSucc]
          by_cases hca : c = a
          · subst hca; simp
          · by_cases hcb : c = b
            · subst hcb; simp
            · have hca' : c.castSucc ≠ a.castSucc := fun h => hca (Fin.castSucc_inj.mp h)
              have hcb' : c.castSucc ≠ b.castSucc := fun h => hcb (Fin.castSucc_inj.mp h)
              rw [Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_of_ne_of_ne hca' hcb']
      rw [hlift, vdmPoly_succ (m + 1), map_mul, permPoly_liftFirstPoly,
        permPoly_vdmPoly_swap (m + 1) a b hab, map_neg, neg_mul]
      congr 2
      rw [map_prod]
      refine Fintype.prod_equiv (Equiv.swap a b) _ _ fun c => ?_
      simp [map_sub, permPoly_lvar, liftPermLast_castSucc, liftPermLast_last]
    let u : Fin (m + 2) := (Fin.last m).castSucc
    let v : Fin (m + 2) := Fin.last (m + 1)
    have hadj : permPoly (Equiv.swap u v) (vdmPoly (m + 2)) = - vdmPoly (m + 2) := by
      have hfix0 : ∀ P : LPoly m,
          permPoly (Equiv.swap u v) (liftFirstPoly (m + 1) (liftFirstPoly m P)) =
            liftFirstPoly (m + 1) (liftFirstPoly m P) := by
        intro P
        ext e
        rw [permPoly_coeff]
        by_cases h2 : e v = 0 ∧ e u = 0
        · have he_eq : (fun k => e (Equiv.swap u v k)) = e := by
            ext k
            by_cases hku : k = u
            · subst hku; rw [Equiv.swap_apply_left, h2.1, h2.2]
            · by_cases hkv : k = v
              · subst hkv; rw [Equiv.swap_apply_right, h2.2, h2.1]
              · rw [Equiv.swap_apply_of_ne_of_ne hku hkv]
          rw [he_eq]
        · have hzero : ∀ e' : Fin (m + 2) → ℤ, ¬ (e' v = 0 ∧ e' u = 0) →
              (liftFirstPoly (m + 1) (liftFirstPoly m P)).coeff e' = 0 := by
            intro e' hnot
            by_cases hv0 : e' v = 0
            · have hu_ne : e' u ≠ 0 := fun hu0 => hnot ⟨hv0, hu0⟩
              rw [liftFirstPoly_coeff_of_last_zero _ _ hv0,
                liftFirstPoly_coeff_of_last_ne _ _ hu_ne]
            · exact liftFirstPoly_coeff_of_last_ne _ _ hv0
          have hnot_perm : ¬ ((fun k => e (Equiv.swap u v k)) v = 0 ∧
              (fun k => e (Equiv.swap u v k)) u = 0) := by
            simp only [Equiv.swap_apply_left, Equiv.swap_apply_right]
            exact fun ⟨h1, h0⟩ => h2 ⟨h0, h1⟩
          rw [hzero _ hnot_perm, hzero _ h2]
      have hmid :
          (∏ x : Fin m, permPoly (Equiv.swap u v)
            (liftFirstPoly (m + 1) (lvar x.castSucc 1 - lvar (Fin.last m) 1))) *
          (∏ x : Fin m, permPoly (Equiv.swap u v)
            (lvar x.castSucc.castSucc 1 - lvar v 1)) =
          (∏ x : Fin m, liftFirstPoly (m + 1) (lvar x.castSucc 1 - lvar (Fin.last m) 1)) *
          (∏ x : Fin m, (lvar x.castSucc.castSucc 1 - lvar v 1)) := by
        rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
        apply Finset.prod_congr rfl
        intro x _
        have hx_ne_u : x.castSucc.castSucc ≠ u := by
          intro h
          have := Fin.castSucc_inj.mp h
          exact ne_of_lt (Fin.castSucc_lt_last x) this
        have hx_ne_v : x.castSucc.castSucc ≠ v :=
          ne_of_lt (Fin.castSucc_lt_last x.castSucc)
        simp only [map_sub, liftFirstPoly_lvar, permPoly_lvar, u, v,
          Equiv.swap_apply_of_ne_of_ne hx_ne_u hx_ne_v,
          Equiv.swap_apply_left, Equiv.swap_apply_right]
        ring
      have hlast :
          permPoly (Equiv.swap u v) (lvar u 1 - lvar v 1) = - (lvar u 1 - lvar v 1) := by
        simp only [map_sub, permPoly_lvar, Equiv.swap_apply_left, Equiv.swap_apply_right]
        ring
      have hexp :
          vdmPoly (m + 2) =
            liftFirstPoly (m + 1) (liftFirstPoly m (vdmPoly m)) *
              ((∏ x : Fin m, liftFirstPoly (m + 1) (lvar x.castSucc 1 - lvar (Fin.last m) 1)) *
               (∏ x : Fin m, (lvar x.castSucc.castSucc 1 - lvar v 1))) *
              (lvar u 1 - lvar v 1) := by
        rw [vdmPoly_succ (m + 1), vdmPoly_succ m, Fin.prod_univ_castSucc, map_mul, map_prod]
        dsimp only [u, v]
        ring
      rw [hexp, map_mul, map_mul, map_mul, map_prod, map_prod, hfix0 (vdmPoly m), hmid, hlast]
      ring
    have huv : u ≠ v := ne_of_lt (Fin.castSucc_lt_last _)
    by_cases hiv : i = v
    · subst hiv
      rw [Equiv.swap_comm]
      have hju : j ≠ v := hij.symm
      rcases Fin.exists_castSucc_eq.mpr hju with ⟨j', rfl⟩
      by_cases hjlast : j' = Fin.last m
      · subst hjlast; exact hadj
      · have hju' : j'.castSucc ≠ u := fun h => hjlast (Fin.castSucc_inj.mp h)
        rw [swap_conj_eq hju' hju huv, permPoly_mul, permPoly_mul]
        have h1 : permPoly (Equiv.swap j'.castSucc u) (vdmPoly (m + 2)) = - vdmPoly (m + 2) :=
          hcast j' (Fin.last m) hjlast
        rw [h1, map_neg, hadj, neg_neg, h1]
    · by_cases hjv : j = v
      · subst hjv
        rcases Fin.exists_castSucc_eq.mpr hiv with ⟨i', rfl⟩
        by_cases hilast : i' = Fin.last m
        · subst hilast; exact hadj
        · have hiu' : i'.castSucc ≠ u := fun h => hilast (Fin.castSucc_inj.mp h)
          rw [swap_conj_eq hiu' hiv huv, permPoly_mul, permPoly_mul]
          have h1 : permPoly (Equiv.swap i'.castSucc u) (vdmPoly (m + 2)) = - vdmPoly (m + 2) :=
            hcast i' (Fin.last m) hilast
          rw [h1, map_neg, hadj, neg_neg, h1]
      · rcases Fin.exists_castSucc_eq.mpr hiv with ⟨i', rfl⟩
        rcases Fin.exists_castSucc_eq.mpr hjv with ⟨j', rfl⟩
        exact hcast i' j' (fun h => hij (congrArg Fin.castSucc h))

theorem permPoly_vdmPoly {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    permPoly σ (vdmPoly m) = (Equiv.Perm.sign σ : ℤ) • vdmPoly m := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    simp [permPoly_one]
  | swap_mul τ i j hij ih =>
    rw [permPoly_mul, ih, permPoly_zsmul, permPoly_vdmPoly_swap m i j hij,
      Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hij]
    simp [smul_neg, neg_smul]

/-! ## 3. Symmetric & Homogeneous Polynomials and Alternants -/

/-- `F` is symmetric under all variable permutations `S_m`. -/
def IsSymmPoly (m : ℕ) (F : LPoly m) : Prop :=
  ∀ σ : Equiv.Perm (Fin m), permPoly σ F = F

/-- `F` is supported on nonnegative exponent vectors summing to `deg`. -/
def IsHomogNonneg (m : ℕ) (deg : ℕ) (F : LPoly m) : Prop :=
  ∀ e ∈ F.coeff.support, (∀ i : Fin m, 0 ≤ e i) ∧ (∑ i : Fin m, e i) = (deg : ℤ)

lemma isSymmPoly_one (m : ℕ) : IsSymmPoly m 1 := fun _ => map_one _

lemma isSymmPoly_mul {m : ℕ} {P Q : LPoly m} (hP : IsSymmPoly m P) (hQ : IsSymmPoly m Q) :
    IsSymmPoly m (P * Q) := fun σ => by rw [map_mul, hP σ, hQ σ]

lemma isSymmPoly_pSumSingle (m k : ℕ) : IsSymmPoly m (pSumSingle m k) := by
  intro σ
  unfold pSumSingle
  rw [map_sum]
  refine Fintype.sum_equiv σ _ _ fun i => ?_
  exact permPoly_lvar σ i k

lemma isSymmPoly_e2Power (m k : ℕ) : IsSymmPoly m (e2Power m k) := by
  intro σ
  have h1 : permPoly σ (2 * e2Power m k) = 2 * e2Power m k := by
    rw [← pSumSingle_sq_sub]
    simp [map_sub, map_mul, isSymmPoly_pSumSingle m k σ, isSymmPoly_pSumSingle m (2 * k) σ]
  have h2 : permPoly σ (e2Power m k) + permPoly σ (e2Power m k) = e2Power m k + e2Power m k := by
    calc permPoly σ (e2Power m k) + permPoly σ (e2Power m k)
        = permPoly σ (2 * e2Power m k) := by rw [two_mul, map_add]
      _ = 2 * e2Power m k := h1
      _ = e2Power m k + e2Power m k := two_mul _
  ext e
  have := congrArg (fun P : LPoly m => P.coeff e) h2
  change (permPoly σ (e2Power m k)).coeff e + (permPoly σ (e2Power m k)).coeff e =
    (e2Power m k).coeff e + (e2Power m k).coeff e at this
  omega

lemma isSymmPoly_h2Power (m k : ℕ) : IsSymmPoly m (h2Power m k) := by
  intro σ
  rw [h2Power_eq_pSum_add_e2, map_add, isSymmPoly_pSumSingle, isSymmPoly_e2Power]

lemma isSymmPoly_listProd (m : ℕ) {L : List (LPoly m)} (hL : ∀ P ∈ L, IsSymmPoly m P) :
    IsSymmPoly m L.prod := by
  induction L with
  | nil => exact isSymmPoly_one m
  | cons P tl ih =>
    rw [List.prod_cons]
    exact isSymmPoly_mul (hL P List.mem_cons_self)
      (ih fun Q hQ => hL Q (List.mem_cons_of_mem P hQ))

lemma isHomogNonneg_zero (m deg : ℕ) : IsHomogNonneg m deg 0 := by
  intro e he; simp at he

lemma isHomogNonneg_one (m : ℕ) : IsHomogNonneg m 0 1 := by
  intro e he
  rw [AddMonoidAlgebra.one_def] at he
  have he' : e ∈ (Finsupp.single (0 : Fin m → ℤ) (1 : ℤ)).support := he
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
  subst this
  simp

lemma isHomogNonneg_add {m deg : ℕ} {P Q : LPoly m}
    (hP : IsHomogNonneg m deg P) (hQ : IsHomogNonneg m deg Q) :
    IsHomogNonneg m deg (P + Q) := by
  intro e he
  have he' : e ∈ (P.coeff + Q.coeff).support := he
  rcases Finset.mem_union.mp (Finsupp.support_add he') with h | h
  · exact hP e h
  · exact hQ e h

lemma isHomogNonneg_neg {m deg : ℕ} {P : LPoly m} (hP : IsHomogNonneg m deg P) :
    IsHomogNonneg m deg (-P) := by
  intro e he
  have he' : e ∈ (-P.coeff).support := he
  rw [Finsupp.support_neg] at he'
  exact hP e he'

lemma isHomogNonneg_sub {m deg : ℕ} {P Q : LPoly m}
    (hP : IsHomogNonneg m deg P) (hQ : IsHomogNonneg m deg Q) :
    IsHomogNonneg m deg (P - Q) := by
  rw [sub_eq_add_neg]
  exact isHomogNonneg_add hP (isHomogNonneg_neg hQ)

lemma isHomogNonneg_mul {m d1 d2 : ℕ} {P Q : LPoly m}
    (hP : IsHomogNonneg m d1 P) (hQ : IsHomogNonneg m d2 Q) :
    IsHomogNonneg m (d1 + d2) (P * Q) := by
  intro e he
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul, Finsupp.sum] at he
  obtain ⟨a, ha, hsum_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
  rw [Finsupp.sum] at hsum_ne
  obtain ⟨b, hb, hterm_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  split_ifs at hterm_ne with hab
  · subst hab
    rcases hP a ha with ⟨ha_pos, ha_sum⟩
    rcases hQ b hb with ⟨hb_pos, hb_sum⟩
    refine ⟨fun i => add_nonneg (ha_pos i) (hb_pos i), ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib, ha_sum, hb_sum]
    push_cast
    ring
  · exact False.elim (hterm_ne rfl)

lemma isHomogNonneg_lvar (m : ℕ) (i : Fin m) (k : ℕ) :
    IsHomogNonneg m k (lvar i (k : ℤ)) := by
  intro e he
  have he' : e ∈ (Finsupp.single (Pi.single i (k : ℤ)) (1 : ℤ)).support := he
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
  subst this
  refine ⟨fun j => ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji; simp
    · rw [Pi.single_eq_of_ne hji]
  · simp

lemma isHomogNonneg_sum {m deg : ℕ} {ι : Type*} (s : Finset ι) (g : ι → LPoly m)
    (hg : ∀ x ∈ s, IsHomogNonneg m deg (g x)) :
    IsHomogNonneg m deg (∑ x ∈ s, g x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact isHomogNonneg_zero m deg
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHomogNonneg_add (hg a (Finset.mem_insert_self a s))
      (ih fun x hx => hg x (Finset.mem_insert_of_mem hx))

lemma isHomogNonneg_e2Power (m k : ℕ) : IsHomogNonneg m (2 * k) (e2Power m k) := by
  unfold e2Power
  apply isHomogNonneg_sum
  intro p _
  have h2k : 2 * k = k + k := Nat.two_mul k
  rw [h2k]
  exact isHomogNonneg_mul (isHomogNonneg_lvar m p.1 k) (isHomogNonneg_lvar m p.2 k)

lemma isHomogNonneg_h2Power (m k : ℕ) : IsHomogNonneg m (2 * k) (h2Power m k) := by
  unfold h2Power
  apply isHomogNonneg_sum
  intro p _
  have h2k : 2 * k = k + k := Nat.two_mul k
  rw [h2k]
  exact isHomogNonneg_mul (isHomogNonneg_lvar m p.1 k) (isHomogNonneg_lvar m p.2 k)

lemma isHomogNonneg_map_prod (m : ℕ) (g : ℕ → LPoly m)
    (hg : ∀ k, IsHomogNonneg m (2 * k) (g k)) :
    ∀ L : List ℕ, IsHomogNonneg m (2 * L.sum) ((L.map g).prod)
  | [] => by simpa using isHomogNonneg_one m
  | k :: tl => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons, Nat.mul_add]
    exact isHomogNonneg_mul (hg k) (isHomogNonneg_map_prod m g hg tl)

/-- Staircase degree `∑_{i < m} (m - 1 - i) = #{(i, j) : 0 ≤ i < j < m}`. -/
def staircaseSum (m : ℕ) : ℕ :=
  ∑ i : Fin m, (m - 1 - i.val)

lemma isHomogNonneg_vdmPoly (m : ℕ) : IsHomogNonneg m (staircaseSum m) (vdmPoly m) := by
  have hsum : staircaseSum m =
      ∑ _p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2), 1 := by
    have h1 := congrArg (fun f : Fin m → ℤ => ∑ i : Fin m, f i) (staircaseExp_eq_sum_pairs m)
    simp only [staircaseExp, Finset.sum_apply] at h1
    rw [Finset.sum_comm] at h1
    have h2 :
        (∑ x ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
          ∑ y : Fin m, (Pi.single x.1 (1 : ℤ) : Fin m → ℤ) y) =
        ∑ _x ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2), (1 : ℤ) := by
      apply Finset.sum_congr rfl
      intro x _
      simp
    rw [h2] at h1
    unfold staircaseSum
    exact_mod_cast h1
  rw [hsum]
  unfold vdmPoly
  classical
  induction ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2))
      using Finset.induction_on with
  | empty => simpa using isHomogNonneg_one m
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    exact isHomogNonneg_mul
      (isHomogNonneg_sub (isHomogNonneg_lvar m p.1 1) (isHomogNonneg_lvar m p.2 1)) ih

/-! ## 4. Strictly Decreasing Exponent Vectors and Weyl's Bialternant Decomposition -/

/-- Cauchy's alternant `A_{μ + δ_m}(x) = ∑_{σ ∈ S_m} sgn(σ) • x^{β(μ) ∘ σ}`. -/
def alternant {M : ℕ} (m : ℕ) (mu : Partition M) : LPoly m :=
  ∑ σ : Equiv.Perm (Fin m),
    (Equiv.Perm.sign σ : ℤ) • lmonom (fun i => betaExp m mu (σ i)) 1

lemma pairwise_ge_getElem : ∀ (L : List ℕ), L.Pairwise (· ≥ ·) →
    ∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length), a < b → L[b] ≤ L[a]
  | [], _, a, _, ha, _, _ => by simp at ha
  | x :: tl, hpw, 0, b + 1, _, hb, _ => by
    rw [List.pairwise_cons] at hpw
    have hmem : tl[b]'(by simp at hb; omega) ∈ tl := List.getElem_mem _
    exact hpw.1 _ hmem
  | _ :: tl, hpw, a + 1, b + 1, ha, hb, hab => by
    rw [List.pairwise_cons] at hpw
    exact pairwise_ge_getElem tl hpw.2 a b (by simp at ha; omega) (by simp at hb; omega) (by omega)

lemma betaExp_strictAnti {M : ℕ} (m : ℕ) (mu : Partition M) :
    StrictAnti (betaExp m mu) := by
  intro i j hij
  simp only [betaExp]
  have hle : mu.get j.val ≤ mu.get i.val := by
    by_cases hj : j.val < mu.parts.length
    · have hi : i.val < mu.parts.length := lt_trans hij hj
      have hgi : mu.get i.val = mu.parts[i.val] := by simp [Partition.get, hi]
      have hgj : mu.get j.val = mu.parts[j.val] := by simp [Partition.get, hj]
      rw [hgi, hgj]
      exact pairwise_ge_getElem mu.parts mu.sorted i.val j.val hi hj hij
    · rw [mu.get_eq_zero_of_le (Nat.not_lt.mp hj)]
      exact Nat.zero_le _
  have hi_lt : i.val < m := i.isLt
  have hj_lt : j.val < m := j.isLt
  have hij_val : i.val < j.val := hij
  exact_mod_cast (by omega : mu.get j.val + (m - 1 - j.val) < mu.get i.val + (m - 1 - i.val))

lemma betaExp_injective {M : ℕ} (m : ℕ) (mu : Partition M) :
    Function.Injective (betaExp m mu) :=
  (betaExp_strictAnti m mu).injective

lemma betaExp_nonneg {M : ℕ} (m : ℕ) (mu : Partition M) (i : Fin m) :
    0 ≤ betaExp m mu i := by
  simp only [betaExp]
  exact Nat.cast_nonneg _

lemma sum_mu_get_of_le {M : ℕ} (mu : Partition M) {m : ℕ} (hm : mu.parts.length ≤ m) :
    (∑ i : Fin m, mu.get i.val) = M := by
  have hlist :
      ∀ (L : List ℕ) (k : ℕ), L.length ≤ k →
        (∑ i : Fin k, (L[i.val]?).getD 0) = L.sum := by
    intro L
    induction L with
    | nil =>
      intro k _
      simp
    | cons a tl ih =>
      intro k hk
      cases k with
      | zero => simp at hk
      | succ k' =>
        rw [Fin.sum_univ_succ]
        simp only [Fin.val_zero, List.getElem?_cons_zero, Option.getD_some,
          Fin.val_succ, List.getElem?_cons_succ, List.sum_cons]
        rw [ih k' (by simp at hk; omega)]
  unfold Partition.get
  rw [hlist mu.parts m hm, mu.sum_eq]

lemma sum_betaExp {M : ℕ} (m : ℕ) (mu : Partition M) (hm : mu.parts.length ≤ m) :
    (∑ i : Fin m, betaExp m mu i) = ((M + staircaseSum m : ℕ) : ℤ) := by
  unfold betaExp staircaseSum
  push_cast
  rw [Finset.sum_add_distrib]
  congr 1
  exact_mod_cast sum_mu_get_of_le mu hm

/-- Two strictly antitone tuples on `Fin m` that differ by a permutation must be equal,
and the permutation must be the identity. -/
lemma strictAnti_eq_of_comp_perm {m : ℕ} {b1 b2 : Fin m → ℤ}
    (hb1 : StrictAnti b1) (hb2 : StrictAnti b2) (σ : Equiv.Perm (Fin m))
    (h : ∀ i, b1 i = b2 (σ i)) :
    b1 = b2 ∧ σ = 1 := by
  have hσ : ∀ k : ℕ, ∀ i : Fin m, i.val = k → σ i = i := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro i rfl
      have hge1 : i ≤ σ i := by
        by_contra hlt
        rw [not_le] at hlt
        have hfix := ih (σ i).val hlt (σ i) rfl
        have : σ i = i := σ.injective hfix
        exact (ne_of_lt hlt) this
      have hge2 : i ≤ σ.symm i := by
        by_contra hlt
        rw [not_le] at hlt
        have hfix := ih (σ.symm i).val hlt (σ.symm i) rfl
        have : i = σ.symm i := by rw [← hfix, Equiv.apply_symm_apply]
        exact (ne_of_lt hlt) this.symm
      have hle1 : b2 (σ i) ≤ b2 i := hb2.antitone hge1
      have hle2 : b1 (σ.symm i) ≤ b1 i := hb1.antitone hge2
      have heq_b2 : b2 i = b1 (σ.symm i) := by
        have := h (σ.symm i)
        simpa using this.symm
      have h_eq : b2 (σ i) = b2 i := le_antisymm hle1 (by rw [← h i, heq_b2]; exact hle2)
      exact hb2.injective h_eq
  have hσ1 : σ = 1 := by
    apply Equiv.ext
    intro i
    exact hσ i.val i rfl
  subst hσ1
  refine ⟨?_, rfl⟩
  ext i
  exact h i

lemma mu_eq_of_betaExp_eq {M m : ℕ} {mu1 mu2 : Partition M}
    (hm1 : mu1.parts.length ≤ m) (hm2 : mu2.parts.length ≤ m)
    (h : betaExp m mu1 = betaExp m mu2) :
    mu1 = mu2 := by
  have hget : ∀ i : ℕ, mu1.get i = mu2.get i := by
    intro i
    by_cases hi : i < m
    · have := congrFun h ⟨i, hi⟩
      simp only [betaExp] at this
      have hnat : mu1.get i + (m - 1 - i) = mu2.get i + (m - 1 - i) := Int.ofNat.inj this
      omega
    · rw [mu1.get_eq_zero_of_le (by omega), mu2.get_eq_zero_of_le (by omega)]
  have hlen : mu1.parts.length = mu2.parts.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : mu1.get mu1.parts.length = 0 := mu1.get_eq_zero_of_le le_rfl
      have hpos : 0 < mu2.get mu1.parts.length := by
        simp only [Partition.get, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact mu2.pos _ (List.getElem_mem hlt)
      rw [hget] at h0
      omega
    · have h0 : mu2.get mu2.parts.length = 0 := mu2.get_eq_zero_of_le le_rfl
      have hpos : 0 < mu1.get mu2.parts.length := by
        simp only [Partition.get, List.getElem?_eq_getElem hgt, Option.getD_some]
        exact mu1.pos _ (List.getElem_mem hgt)
      rw [← hget] at h0
      omega
  ext1
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have := hget i
  simpa [Partition.get, hi1, hi2] using this

/-- Construct a `Partition M` of length `≤ m` from any strictly decreasing nonnegative integer
tuple `b : Fin m → ℤ` of sum `M + staircaseSum m`. -/
def partitionOfStrictAnti {M m : ℕ} (b : Fin m → ℤ)
    (hnonneg : ∀ i, 0 ≤ b i) (hanti : StrictAnti b)
    (hsum : (∑ i : Fin m, b i) = ((M + staircaseSum m : ℕ) : ℤ)) :
    { mu : Partition M // mu.parts.length ≤ m ∧ betaExp m mu = b } := by
  have hge_stair : ∀ k : ℕ, ∀ i : Fin m, m - 1 - i.val = k → (k : ℤ) ≤ b i := by
    intro k
    induction k with
    | zero => intro i _; simpa using hnonneg i
    | succ k' ih =>
      intro i hik
      have hi1 : i.val + 1 < m := by omega
      let j : Fin m := ⟨i.val + 1, hi1⟩
      have hij : i < j := Nat.lt_succ_self i.val
      have hlt : b j < b i := hanti hij
      have hjk : m - 1 - j.val = k' := by dsimp [j]; omega
      have hbj : (k' : ℤ) ≤ b j := ih j hjk
      push_cast
      omega
  let raw : Fin m → ℕ := fun i => (b i - ((m - 1 - i.val : ℕ) : ℤ)).toNat
  have hraw_cast : ∀ i : Fin m, (raw i : ℤ) + ((m - 1 - i.val : ℕ) : ℤ) = b i := by
    intro i
    have hge := hge_stair (m - 1 - i.val) i rfl
    dsimp [raw]
    rw [Int.toNat_of_nonneg (by omega)]
    ring
  have hraw_anti : Antitone raw := by
    intro i j hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · have hbi := hraw_cast i
      have hbj := hraw_cast j
      have hdiff : b j + ((j.val - i.val : ℕ) : ℤ) ≤ b i := by
        have hstep : ∀ d : ℕ, ∀ x y : Fin m, d > 0 → y.val = x.val + d →
            b y + (d : ℤ) ≤ b x := by
          intro d
          induction d with
          | zero => intro _ _ hd; omega
          | succ d' ihd =>
            intro x y _ hxy
            cases d' with
            | zero =>
              have hlt' : x < y := by change x.val < y.val; omega
              have := hanti hlt'
              push_cast
              omega
            | succ d'' =>
              have hx1 : x.val + 1 < m := by have := y.isLt; omega
              let z : Fin m := ⟨x.val + 1, hx1⟩
              have hxz : b z < b x := hanti (Nat.lt_succ_self x.val)
              have hzy : b y + ((d'' + 1 : ℕ) : ℤ) ≤ b z :=
                ihd z y (by omega) (by dsimp [z]; omega)
              push_cast at hzy ⊢
              omega
        exact hstep (j.val - i.val) i j (by omega) (by omega)
      have hi_lt := i.isLt
      have hj_lt := j.isLt
      have hlt_val : i.val < j.val := hlt
      have : (raw j : ℤ) ≤ (raw i : ℤ) := by omega
      exact_mod_cast this
  have hraw_sum : (∑ i : Fin m, raw i) = M := by
    have h1 : (∑ i : Fin m, ((raw i : ℤ) + ((m - 1 - i.val : ℕ) : ℤ))) = ∑ i : Fin m, b i := by
      apply Finset.sum_congr rfl
      intro i _
      exact hraw_cast i
    rw [Finset.sum_add_distrib, hsum] at h1
    unfold staircaseSum at h1
    push_cast at h1
    have h2 : (∑ i : Fin m, (raw i : ℤ)) = (M : ℤ) := by omega
    exact_mod_cast h2
  let L := (List.ofFn raw).filter (fun x => decide (0 < x))
  have hL_pos : ∀ x ∈ L, 0 < x := by
    intro x hx
    rw [List.mem_filter] at hx
    exact of_decide_eq_true hx.2
  have hofFn_sorted : (List.ofFn raw).Pairwise (· ≥ ·) := by
    rw [List.pairwise_ofFn]
    intro i j hij
    exact hraw_anti (le_of_lt hij)
  have hL_sorted : L.Pairwise (· ≥ ·) := hofFn_sorted.filter _
  have hL_sum : L.sum = M := by
    have hsum_ofFn : (List.ofFn raw).sum = M := by
      rw [List.sum_ofFn]
      exact hraw_sum
    rw [← hsum_ofFn]
    have hfilter_zero : ∀ l : List ℕ, (l.filter (fun x => decide (0 < x))).sum = l.sum := by
      intro l
      induction l with
      | nil => rfl
      | cons a tl ih =>
        by_cases ha : 0 < a
        · simp [ha, ih]
        · have ha0 : a = 0 := by omega
          subst ha0
          simp [ih]
    exact hfilter_zero (List.ofFn raw)
  let mu : Partition M := ⟨L, hL_pos, hL_sorted, hL_sum⟩
  have hmu_len : mu.parts.length ≤ m := by
    calc L.length ≤ (List.ofFn raw).length := List.length_filter_le _ _
      _ = m := List.length_ofFn
  have hmu_get : ∀ i : Fin m, mu.get i.val = raw i := by
    intro i
    have hprefix :
        ∀ (l : List ℕ), l.Pairwise (· ≥ ·) → ∀ k : ℕ,
          ((l.filter (fun x => decide (0 < x)))[k]?).getD 0 = (l[k]?).getD 0 := by
      intro l
      induction l with
      | nil => intro _ _; simp
      | cons a tl ih =>
        intro hpw k
        rw [List.pairwise_cons] at hpw
        by_cases ha : 0 < a
        · simp only [List.filter_cons, decide_eq_true ha, ↓reduceIte]
          cases k with
          | zero => simp
          | succ k' => simp [ih hpw.2 k']
        · have ha0 : a = 0 := by omega
          have htl0 : ∀ x ∈ tl, x = 0 := fun x hx => by
            have := hpw.1 x hx
            omega
          have hfilt_nil : (a :: tl).filter (fun x => decide (0 < x)) = [] := by
            rw [List.filter_eq_nil_iff]
            intro x hx
            rcases List.mem_cons.mp hx with rfl | hmem
            · simp [ha0]
            · simp [htl0 x hmem]
          rw [hfilt_nil]
          simp only [List.getElem?_nil, Option.getD_none]
          cases k with
          | zero => simp [ha0]
          | succ k' =>
            simp only [List.getElem?_cons_succ]
            cases hget : tl[k']? with
            | none => rfl
            | some v =>
              simp only [Option.getD_some]
              exact (htl0 v (List.mem_of_getElem? hget)).symm
    change ((L[i.val]?).getD 0) = raw i
    rw [hprefix (List.ofFn raw) hofFn_sorted i.val]
    have hi_len : i.val < (List.ofFn raw).length := by
      rw [List.length_ofFn]
      exact i.isLt
    rw [List.getElem?_eq_getElem hi_len, Option.getD_some, List.getElem_ofFn]
  refine ⟨mu, hmu_len, ?_⟩
  ext i
  simp only [betaExp, hmu_get i]
  exact hraw_cast i

lemma sum_coeff_apply {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → LPoly m) (e : Fin m → ℤ) :
    (∑ x ∈ s, g x).coeff e = ∑ x ∈ s, (g x).coeff e := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    change (g a).coeff e + (∑ x ∈ s, g x).coeff e = _
    rw [ih]

/-- **Weyl's Division-Free Bialternant Expansion**:
For any `S_m`-symmetric, nonnegative homogeneous polynomial `F` of total degree `M`,
`vdmPoly m * F = ∑_{μ ⊢ M, ℓ(μ) ≤ m} ct(invPartMonom m μ * vdmRatio m * F) • alternant m μ`. -/
theorem vdmPoly_mul_symm_eq_sum_alternant {M m : ℕ} (F : LPoly m)
    (hsym : IsSymmPoly m F) (hhom : IsHomogNonneg m M F) :
    vdmPoly m * F =
      ∑ mu ∈ (Finset.univ : Finset (Partition M)).filter (fun mu => mu.parts.length ≤ m),
        ct (invPartMonom m mu * vdmRatio m * F) • alternant m mu := by
  set Q := vdmPoly m * F
  have hQ_alt : ∀ σ : Equiv.Perm (Fin m), permPoly σ Q = (Equiv.Perm.sign σ : ℤ) • Q := by
    intro σ
    dsimp [Q]
    rw [map_mul, permPoly_vdmPoly, hsym σ, smul_mul_assoc]
  have hQ_hom : IsHomogNonneg m (staircaseSum m + M) Q :=
    isHomogNonneg_mul (isHomogNonneg_vdmPoly m) hhom
  ext e
  have hrhs_coeff :
      (∑ mu ∈ (Finset.univ : Finset (Partition M)).filter (fun mu => mu.parts.length ≤ m),
        ct (invPartMonom m mu * vdmRatio m * F) • alternant m mu).coeff e =
      ∑ mu ∈ (Finset.univ : Finset (Partition M)).filter (fun mu => mu.parts.length ≤ m),
        ct (invPartMonom m mu * vdmRatio m * F) *
          ∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℤ) * (if (fun i => betaExp m mu (σ i)) = e then 1 else 0) := by
    rw [sum_coeff_apply]
    apply Finset.sum_congr rfl
    intro mu _
    change (ct (invPartMonom m mu * vdmRatio m * F)) * (alternant m mu).coeff e = _
    congr 1
    unfold alternant
    rw [sum_coeff_apply]
    apply Finset.sum_congr rfl
    intro σ _
    change (Equiv.Perm.sign σ : ℤ) * (Finsupp.single (fun i => betaExp m mu (σ i)) (1 : ℤ)) e = _
    simp only [Finsupp.single_apply]
    by_cases h : (fun i => betaExp m mu (σ i)) = e
    · simp [h]
    · simp [h, Ne.symm h]
  rw [hrhs_coeff]
  by_cases hvalid :
      (∀ i, 0 ≤ e i) ∧ (∑ i, e i) = ((M + staircaseSum m : ℕ) : ℤ) ∧ Function.Injective e
  · rcases hvalid with ⟨hnonneg, hsum, hinj⟩
    let τ : Equiv.Perm (Fin m) := Tuple.sort (fun i => OrderDual.toDual (e i))
    let b : Fin m → ℤ := fun i => e (τ i)
    have hb_anti_le : Antitone b := by
      intro i j hij
      exact Tuple.monotone_sort (fun k => OrderDual.toDual (e k)) hij
    have hb_inj : Function.Injective b := hinj.comp τ.injective
    have hb_anti : StrictAnti b :=
      hb_anti_le.strictAnti_of_injective hb_inj
    have hb_nonneg : ∀ i, 0 ≤ b i := fun i => hnonneg (τ i)
    have hb_sum : (∑ i, b i) = ((M + staircaseSum m : ℕ) : ℤ) := by
      rw [← hsum]
      exact Fintype.sum_equiv τ b e (fun _ => rfl)
    obtain ⟨mu0, hmu0_len, hmu0_beta⟩ := partitionOfStrictAnti (M := M) b hb_nonneg hb_anti hb_sum
    have hmu0_mem :
        mu0 ∈ (Finset.univ : Finset (Partition M)).filter (fun mu => mu.parts.length ≤ m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmu0_len⟩
    rw [Finset.sum_eq_single mu0]
    · rw [Finset.sum_eq_single τ.symm]
      · have hit : (fun i => betaExp m mu0 (τ.symm i)) = e := by
          ext i
          rw [hmu0_beta]
          dsimp [b]
          simp
        simp only [hit, ↓reduceIte, mul_one]
        rw [ct_invPartMonom_vdmRatio_eq_coeff]
        change Q.coeff e = Q.coeff (betaExp m mu0) * (Equiv.Perm.sign τ.symm : ℤ)
        have hperm := congrArg (fun P : LPoly m => P.coeff e) (hQ_alt τ)
        rw [permPoly_coeff] at hperm
        change Q.coeff (fun i => e (τ i)) = (Equiv.Perm.sign τ : ℤ) * Q.coeff e at hperm
        have hbe : (fun i => e (τ i)) = betaExp m mu0 := hmu0_beta.symm
        rw [hbe] at hperm
        have hsq : ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
        calc
          Q.coeff e = ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) * Q.coeff e := by
            rw [hsq, one_mul]
          _ = (Equiv.Perm.sign τ : ℤ) * ((Equiv.Perm.sign τ : ℤ) * Q.coeff e) := by ring
          _ = (Equiv.Perm.sign τ : ℤ) * Q.coeff (betaExp m mu0) := by rw [← hperm]
          _ = Q.coeff (betaExp m mu0) * (Equiv.Perm.sign τ.symm : ℤ) := by
            rw [Equiv.Perm.sign_symm]
            ring
      · intro σ _ hσ
        have hne_eq : (fun i => betaExp m mu0 (σ i)) ≠ e := by
          intro heq
          apply hσ
          apply Equiv.ext
          intro i
          have := congrFun heq i
          rw [hmu0_beta] at this
          have h1 : b (σ i) = b (τ.symm i) := by
            dsimp [b] at this ⊢
            simpa using this
          exact hb_inj h1
        simp only [hne_eq, ↓reduceIte, mul_zero]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ _))
    · intro mu hmu hne
      rw [Finset.mem_filter] at hmu
      suffices hzero :
          (∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℤ) * (if (fun i => betaExp m mu (σ i)) = e then 1 else 0)) = 0 by
        rw [hzero, mul_zero]
      apply Finset.sum_eq_zero
      intro σ _
      have hne_eq : (fun i => betaExp m mu (σ i)) ≠ e := by
        intro heq
        apply hne
        have hcomp : ∀ i, b i = betaExp m mu ((σ * τ) i) := by
          intro i
          have := congrFun heq (τ i)
          simpa [b] using this.symm
        have hb_eq := (strictAnti_eq_of_comp_perm hb_anti (betaExp_strictAnti m mu) (σ * τ) hcomp).1
        rw [← hmu0_beta] at hb_eq
        exact (mu_eq_of_betaExp_eq hmu0_len hmu.2 hb_eq).symm
      simp only [hne_eq, ↓reduceIte, mul_zero]
    · intro hnot
      exact False.elim (hnot hmu0_mem)
  · have hlhs0 : Q.coeff e = 0 := by
      by_contra hne
      have hmem : e ∈ Q.coeff.support := Finsupp.mem_support_iff.mpr hne
      rcases hQ_hom e hmem with ⟨hnonneg, hsum⟩
      have hsum' : (∑ i, e i) = ((M + staircaseSum m : ℕ) : ℤ) := by
        rw [hsum]; push_cast; ring
      have hinj : Function.Injective e := by
        intro i j hij
        by_contra hne_ij
        have hswap := congrArg (fun P : LPoly m => P.coeff e) (hQ_alt (Equiv.swap i j))
        rw [permPoly_coeff, Equiv.Perm.sign_swap hne_ij] at hswap
        have he_swap : (fun k => e (Equiv.swap i j k)) = e := by
          ext k
          by_cases hki : k = i
          · subst hki; simp [hij]
          · by_cases hkj : k = j
            · subst hkj; simp [hij]
            · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        rw [he_swap] at hswap
        change Q.coeff e = (-1 : ℤ) * Q.coeff e at hswap
        omega
      exact hvalid ⟨hnonneg, hsum', hinj⟩
    rw [hlhs0]
    symm
    apply Finset.sum_eq_zero
    intro mu hmu
    rw [Finset.mem_filter] at hmu
    suffices hzero :
        (∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℤ) * (if (fun i => betaExp m mu (σ i)) = e then 1 else 0)) = 0 by
      rw [hzero, mul_zero]
    apply Finset.sum_eq_zero
    intro σ _
    have hne_eq : (fun i => betaExp m mu (σ i)) ≠ e := by
      intro heq
      subst heq
      apply hvalid
      refine ⟨fun i => betaExp_nonneg m mu (σ i), ?_, (betaExp_injective m mu).comp σ.injective⟩
      rw [← sum_betaExp m mu hmu.2]
      exact Fintype.sum_equiv σ (fun i => betaExp m mu (σ i)) (betaExp m mu) (fun _ => rfl)
    simp only [hne_eq, ↓reduceIte, mul_zero]

end SymmetricRiordanEv
