module

public import SymmetricRiordanEv.CharacterDuality

@[expose] public noncomputable section

/-!
# Orthogonal–Symplectic Weyl Constant-Term Duality for Symmetric Group `Ev(λ)` Sums

For every `N ≥ 0` and every partition `λ ⊢ n`, this module proves the exact division-free
Weyl constant-term formulas for both character sums of Hemmer, Straub, and Westrem
(Question 2.2 / Conjecture 2.3):

1. **Symplectic Weyl Constant-Term Formula (`amdeberhanRHS_eq_symplectic_ct`)**:
   `(2 ^ N * N.factorial : ℤ) * amdeberhanRHS N lam =`
   `  ct (symplecticKernel N * (lam.parts.map (symplecticFactor N)).prod)`
2. **Orthogonal Weyl Constant-Term Formula (`amdeberhanLHS_eq_orthogonal_ct`)**:
   `(2 ^ N * N.factorial : ℤ) * amdeberhanLHS N lam =`
   `  ct (orthogonalKernel N * (lam.parts.map (orthogonalFactor N)).prod)`

Both formulas are proved purely algebraically over `LPoly` from Weyl's division-free bialternant
expansion (`vdmPoly_mul_symm_eq_sum_alternant`) without analytic integration or external character
tables.
-/

namespace SymmetricRiordanEv

/-! ## 1. Torus Power Sums, Weyl Kernels, Sign Twists, and Axis Factorization -/

/-- `u_a^k + u_a^{-k}` in `LPoly N`. -/
def torusCos {N : ℕ} (a : Fin N) (k : ℤ) : LPoly N :=
  lvar a k + lvar a (-k)

/-- `u_a^k - u_a^{-k}` in `LPoly N`. -/
def torusSin {N : ℕ} (a : Fin N) (k : ℤ) : LPoly N :=
  lvar a k - lvar a (-k)

/-- Torus symmetric power sum `τ_k(u) = ∑_{a=0}^{N-1} (u_a^k + u_a^{-k})`. -/
def tauPower (N : ℕ) (k : ℕ) : LPoly N :=
  ∑ a : Fin N, torusCos a (k : ℤ)

/-- Shared cross-root Weyl kernel factor `∏_{0 ≤ a < b < N} (u_a + u_a⁻¹ - u_b - u_b⁻¹)^2`. -/
def weylCrossKernel (N : ℕ) : LPoly N :=
  ∏ p ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1 < p.2),
    (torusCos p.1 1 - torusCos p.2 1) ^ 2

/-- Symplectic (`C_N` / `Sp(2N)`) Weyl constant-term kernel
`Δ_{C_N}(v) = (∏_a (2 - v_a^2 - v_a⁻²)) · ∏_{a < b} (v_a + v_a⁻¹ - v_b - v_b⁻¹)^2`. -/
def symplecticKernel (N : ℕ) : LPoly N :=
  (∏ a : Fin N, ((2 : LPoly N) - torusCos a 2)) * weylCrossKernel N

/-- Orthogonal (`B_N` / `O(2N+1)`) Weyl constant-term kernel
`Δ_{B_N}(u) = (∏_a (2 - u_a - u_a⁻¹)) · ∏_{a < b} (u_a + u_a⁻¹ - u_b - u_b⁻¹)^2`. -/
def orthogonalKernel (N : ℕ) : LPoly N :=
  (∏ a : Fin N, ((2 : LPoly N) - torusCos a 1)) * weylCrossKernel N

/-- Symplectic factor `τ_k(v)^2 + τ_{2k}(v)` corresponding to part `k ∈ λ`. -/
def symplecticFactor (N : ℕ) (k : ℕ) : LPoly N :=
  tauPower N k ^ 2 + tauPower N (2 * k)

/-- Orthogonal factor `τ_k(u)^2 + 2 τ_k(u) - τ_{2k}(u)` corresponding to part `k ∈ λ`. -/
def orthogonalFactor (N : ℕ) (k : ℕ) : LPoly N :=
  tauPower N k ^ 2 + 2 * tauPower N k - tauPower N (2 * k)

lemma lvar_zero_eq_one {m : ℕ} (i : Fin m) : lvar i 0 = 1 := by
  unfold lvar
  rw [Pi.single_zero, AddMonoidAlgebra.one_def]

lemma lvar_mul_inv {m : ℕ} (i : Fin m) (d : ℤ) : lvar i d * lvar i (-d) = 1 := by
  rw [lvar_mul_same, add_neg_cancel, lvar_zero_eq_one]

lemma two_sub_torusCos_two {N : ℕ} (a : Fin N) :
    (2 : LPoly N) - torusCos a 2 = - (torusSin a 1 ^ 2) := by
  unfold torusCos torusSin
  have h11 : lvar a 1 * lvar a 1 = lvar a 2 := by
    rw [lvar_mul_same]; norm_num
  have hm11 : lvar a (-1) * lvar a (-1) = lvar a (-2) := by
    rw [lvar_mul_same]; norm_num
  have h1m1 : lvar a 1 * lvar a (-1) = 1 := lvar_mul_inv a 1
  have hm11' : lvar a (-1) * lvar a 1 = 1 := by rw [mul_comm]; exact h1m1
  calc
    (2 : LPoly N) - (lvar a 2 + lvar a (-2))
      = (lvar a 1 * lvar a (-1) + lvar a (-1) * lvar a 1) -
          (lvar a 1 * lvar a 1 + lvar a (-1) * lvar a (-1)) := by
          rw [h1m1, hm11', h11, hm11]; ring
    _ = - ((lvar a 1 - lvar a (-1)) ^ 2) := by ring

lemma cross_four_factor_eq_sq {N : ℕ} (a b : Fin N) :
    (lvar a 1 - lvar b 1) * (lvar a 1 - lvar b (-1)) *
      (lvar a (-1) - lvar b 1) * (lvar a (-1) - lvar b (-1)) =
      (torusCos a 1 - torusCos b 1) ^ 2 := by
  unfold torusCos
  have ha : lvar a 1 * lvar a (-1) = 1 := lvar_mul_inv a 1
  have ha' : lvar a (-1) * lvar a 1 = 1 := by rw [mul_comm]; exact ha
  have hb : lvar b 1 * lvar b (-1) = 1 := lvar_mul_inv b 1
  have hfirst :
      (lvar a 1 - lvar b 1) * (lvar a 1 - lvar b (-1)) =
        lvar a 1 * ((lvar a 1 + lvar a (-1)) - (lvar b 1 + lvar b (-1))) := by
    calc
      (lvar a 1 - lvar b 1) * (lvar a 1 - lvar b (-1))
        = lvar a 1 * lvar a 1 - lvar a 1 * (lvar b 1 + lvar b (-1)) +
            lvar b 1 * lvar b (-1) := by ring
      _ = lvar a 1 * lvar a 1 - lvar a 1 * (lvar b 1 + lvar b (-1)) +
            lvar a 1 * lvar a (-1) := by rw [hb, ha]
      _ = lvar a 1 * ((lvar a 1 + lvar a (-1)) - (lvar b 1 + lvar b (-1))) := by ring
  have hsecond :
      (lvar a (-1) - lvar b 1) * (lvar a (-1) - lvar b (-1)) =
        lvar a (-1) * ((lvar a 1 + lvar a (-1)) - (lvar b 1 + lvar b (-1))) := by
    calc
      (lvar a (-1) - lvar b 1) * (lvar a (-1) - lvar b (-1))
        = lvar a (-1) * lvar a (-1) - lvar a (-1) * (lvar b 1 + lvar b (-1)) +
            lvar b 1 * lvar b (-1) := by ring
      _ = lvar a (-1) * lvar a (-1) - lvar a (-1) * (lvar b 1 + lvar b (-1)) +
            lvar a (-1) * lvar a 1 := by rw [hb, ha']
      _ = lvar a (-1) * ((lvar a 1 + lvar a (-1)) - (lvar b 1 + lvar b (-1))) := by ring
  calc
    (lvar a 1 - lvar b 1) * (lvar a 1 - lvar b (-1)) *
        (lvar a (-1) - lvar b 1) * (lvar a (-1) - lvar b (-1))
      = ((lvar a 1 - lvar b 1) * (lvar a 1 - lvar b (-1))) *
          ((lvar a (-1) - lvar b 1) * (lvar a (-1) - lvar b (-1))) := by ring
    _ = (lvar a 1 * lvar a (-1)) *
          ((lvar a 1 + lvar a (-1)) - (lvar b 1 + lvar b (-1))) ^ 2 := by
          rw [hfirst, hsecond]; ring
    _ = ((lvar a 1 + lvar a (-1)) - (lvar b 1 + lvar b (-1))) ^ 2 := by rw [ha, one_mul]

/-- Left multiplication by `torusSin a 1 = u_a - u_a⁻¹` is injective on `LPoly N`. -/
lemma torusSin_mul_eq_zero {N : ℕ} (a : Fin N) {P : LPoly N}
    (h : torusSin a 1 * P = 0) : P = 0 := by
  by_contra hP
  have hne : P.coeff.support.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hP
    ext e
    by_contra hc
    have hmem : e ∈ P.coeff.support := Finsupp.mem_support_iff.mpr hc
    rw [hemp] at hmem
    simp at hmem
  let S_val := P.coeff.support.image (fun e => e a)
  let M_max := S_val.max' (hne.image _)
  have hM_mem : M_max ∈ S_val := Finset.max'_mem S_val (hne.image _)
  rcases Finset.mem_image.mp hM_mem with ⟨e0, he0_supp, he0_val⟩
  let e_shift : Fin N → ℤ := e0 + Pi.single a (1 : ℤ)
  have hcoeff0 : (torusSin a 1 * P).coeff e_shift = 0 := by
    rw [h]; rfl
  unfold torusSin at hcoeff0
  rw [sub_mul] at hcoeff0
  change (lvar a 1 * P).coeff e_shift - (lvar a (-1) * P).coeff e_shift = 0 at hcoeff0
  rw [coeff_lvar_mul, coeff_lvar_mul] at hcoeff0
  have he1 : e_shift - Pi.single a (1 : ℤ) = e0 := by
    ext i; dsimp [e_shift]; simp
  rw [he1] at hcoeff0
  let e_high : Fin N → ℤ := e_shift - Pi.single a (-1 : ℤ)
  have he2_not : e_high ∉ P.coeff.support := by
    intro hmem
    have hle : e_high a ≤ M_max :=
      Finset.le_max' S_val _ (Finset.mem_image_of_mem (fun e => e a) hmem)
    have hval : e_high a = e0 a + 2 := by
      dsimp [e_high, e_shift]
      simp only [Pi.single_eq_same]
      ring
    omega
  have he2_zero : P.coeff e_high = 0 := Finsupp.notMem_support_iff.mp he2_not
  change P.coeff e0 - P.coeff e_high = 0 at hcoeff0
  rw [he2_zero, sub_zero] at hcoeff0
  exact (Finsupp.mem_support_iff.mp he0_supp) hcoeff0

lemma prod_torusSin_mul_cancel {N : ℕ} {A B : LPoly N}
    (h : (∏ a : Fin N, torusSin a 1) * A = (∏ a : Fin N, torusSin a 1) * B) :
    A = B := by
  suffices hzero :
      ∀ s : Finset (Fin N), ∀ P : LPoly N, (∏ a ∈ s, torusSin a 1) * P = 0 → P = 0 by
    have hsub : (∏ a : Fin N, torusSin a 1) * (A - B) = 0 := by
      rw [mul_sub, h, sub_self]
    exact sub_eq_zero.mp (hzero Finset.univ (A - B) hsub)
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
    intro P hP
    simpa using hP
  | insert a s ha ih =>
    intro P hP
    rw [Finset.prod_insert ha, mul_assoc] at hP
    exact ih P (torusSin_mul_eq_zero a hP)

/-- Additive monoid homomorphism embedding `Fin 1 → ℤ` into axis `a : Fin N`. -/
def axisExpHom {N : ℕ} (a : Fin N) : (Fin 1 → ℤ) →+ (Fin N → ℤ) where
  toFun f := (Pi.single a (f 0) : Fin N → ℤ)
  map_zero' := by
    ext b; by_cases hb : b = a <;> simp [hb]
  map_add' x y := by
    ext b; by_cases hb : b = a <;> simp [hb]

/-- Embedding `LPoly 1 →+* LPoly N` along coordinate axis `a : Fin N`. -/
def embedAxis {N : ℕ} (a : Fin N) : LPoly 1 →+* LPoly N :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (axisExpHom a)

lemma axisExpHom_injective {N : ℕ} (a : Fin N) :
    Function.Injective (axisExpHom a) := by
  intro f1 f2 h
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  have := congrFun h a
  simpa [axisExpHom] using this

lemma embedAxis_coeff_single {N : ℕ} (a : Fin N) (Q : LPoly 1) (z : ℤ) :
    (embedAxis a Q).coeff (Pi.single a z) = Q.coeff (fun _ => z) := by
  have heq : (Pi.single a z : Fin N → ℤ) = axisExpHom a (fun _ : Fin 1 => z) := rfl
  conv_lhs => rw [heq]
  exact mapDomain_apply_of_injective (axisExpHom_injective a) Q.coeff (fun _ => z)

lemma embedAxis_coeff_of_off_ne {N : ℕ} (a : Fin N) (Q : LPoly 1) (e : Fin N → ℤ)
    {b : Fin N} (hb : b ≠ a) (hne : e b ≠ 0) :
    (embedAxis a Q).coeff e = 0 := by
  have hnot : e ∉ Set.range (axisExpHom a) := by
    rintro ⟨f, hf⟩
    have := congrFun hf b
    simp only [axisExpHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.single_eq_of_ne hb] at this
    exact hne this.symm
  exact Finsupp.mapDomain_of_notMem_range Q.coeff _ hnot

lemma embedAxis_lvar {N : ℕ} (a : Fin N) (d : ℤ) :
    embedAxis a (lvar 0 d) = lvar a d := by
  ext e
  by_cases hoff : ∀ b : Fin N, b ≠ a → e b = 0
  · have he : e = Pi.single a (e a) := by
      ext b
      by_cases hba : b = a
      · subst hba; simp
      · rw [hoff b hba, Pi.single_eq_of_ne hba]
    rw [he, embedAxis_coeff_single]
    change (Finsupp.single (Pi.single (0 : Fin 1) d) (1 : ℤ)) (fun _ => e a) =
      (Finsupp.single (Pi.single a d : Fin N → ℤ) (1 : ℤ)) (Pi.single a (e a) : Fin N → ℤ)
    simp only [Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso
      apply h2
      have h0 := congrFun h1 0
      simp at h0
      rw [h0]
    · exfalso
      apply h1
      ext i
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      have ha := congrFun h2 a
      simpa using ha
    · rfl
  · push Not at hoff
    rcases hoff with ⟨b, hba, hne⟩
    rw [embedAxis_coeff_of_off_ne a _ e hba hne]
    change 0 = (Finsupp.single (Pi.single a d : Fin N → ℤ) (1 : ℤ)) e
    simp only [Finsupp.single_apply]
    split_ifs with h
    · exfalso
      have := congrFun h b
      rw [Pi.single_eq_of_ne hba] at this
      exact hne this
    · rfl

lemma coeff_prod_embedAxis {N : ℕ} (s : Finset (Fin N)) (g : Fin N → LPoly 1) (e : Fin N → ℤ) :
    (∏ a ∈ s, embedAxis a (g a)).coeff e =
      if ∀ b : Fin N, b ∉ s → e b = 0 then
        ∏ a ∈ s, (g a).coeff (fun _ => e a)
      else 0 := by
  classical
  induction s using Finset.induction_on generalizing e with
  | empty =>
    simp only [Finset.prod_empty, Finset.notMem_empty, not_false_eq_true, forall_const]
    rw [AddMonoidAlgebra.one_def]
    change (Finsupp.single (0 : Fin N → ℤ) (1 : ℤ)) e = _
    simp only [Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exfalso; apply h2; intro b; rw [h1]; rfl
    · exfalso; apply h1; ext b; exact h2 b
    · rfl
  | insert a0 s ha0 ih =>
    rw [Finset.prod_insert ha0, AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    split_ifs with hvalid
    · rw [Finset.prod_insert ha0]
      let e1_target : Fin N → ℤ := Pi.single a0 (e a0)
      let e2_target : Fin N → ℤ := fun b => e b - (Pi.single a0 (e a0) : Fin N → ℤ) b
      have he2_valid : ∀ b : Fin N, b ∉ s → e2_target b = 0 := by
        intro b hbs
        dsimp [e2_target]
        by_cases hba : b = a0
        · subst hba; simp
        · rw [Pi.single_eq_of_ne hba, sub_zero]
          exact hvalid b (by simp [hba, hbs])
      have hfactor1 : (embedAxis a0 (g a0)).coeff e1_target = (g a0).coeff (fun _ => e a0) :=
        embedAxis_coeff_single a0 (g a0) (e a0)
      have hfactor2 :
          (∏ a ∈ s, embedAxis a (g a)).coeff e2_target =
            ∏ a ∈ s, (g a).coeff (fun _ => e a) := by
        rw [ih e2_target, ite_eq_left_iff.mpr (fun h => False.elim (h he2_valid))]
        apply Finset.prod_congr rfl
        intro a has
        have ha_ne : a ≠ a0 := fun h => ha0 (h ▸ has)
        congr 1
        ext _
        dsimp [e2_target]
        rw [Pi.single_eq_of_ne ha_ne, sub_zero]
      rw [← hfactor1, ← hfactor2]
      by_cases hsupp1 : e1_target ∈ (embedAxis a0 (g a0)).coeff.support
      · rw [Finset.sum_eq_single e1_target]
        · rw [Finsupp.sum]
          by_cases hsupp2 : e2_target ∈ (∏ a ∈ s, embedAxis a (g a)).coeff.support
          · rw [Finset.sum_eq_single e2_target]
            · have hsum_eq : e1_target + e2_target = e := by
                ext b; dsimp [e1_target, e2_target]; simp
              split_ifs with hs
              · rfl
              · exact False.elim (hs hsum_eq)
            · intro e2 _ he2_ne
              split_ifs with hsum
              · exfalso
                apply he2_ne
                ext b
                have := congrFun hsum b
                dsimp [e1_target, e2_target] at this ⊢
                omega
              · rfl
            · intro hnot; exact False.elim (hnot hsupp2)
          · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hsupp2, mul_zero]
            intro e2 he2
            have he2_ne : e2 ≠ e2_target := fun h => hsupp2 (h ▸ he2)
            split_ifs with hsum
            · exfalso
              apply he2_ne
              ext b
              have := congrFun hsum b
              dsimp [e1_target, e2_target] at this ⊢
              omega
            · rfl
        · intro e1 he1 he1_ne
          rw [Finsupp.sum]
          apply Finset.sum_eq_zero
          intro e2 he2
          split_ifs with hsum
          · exfalso
            have he1_off : ∀ b : Fin N, b ≠ a0 → e1 b = 0 := by
              intro b hba
              by_contra hneb
              exact (Finsupp.mem_support_iff.mp he1)
                (embedAxis_coeff_of_off_ne a0 (g a0) e1 hba hneb)
            have he2_a0 : e2 a0 = 0 := by
              by_contra hnea0
              have hc2 := Finsupp.mem_support_iff.mp he2
              rw [ih e2] at hc2
              split_ifs at hc2 with hv2
              · exact hnea0 (hv2 a0 ha0)
              · exact hc2 rfl
            apply he1_ne
            ext b
            by_cases hba : b = a0
            · subst hba
              have := congrFun hsum b
              simp only [Pi.add_apply, he2_a0, add_zero] at this
              dsimp [e1_target]
              rw [this, Pi.single_eq_same]
            · dsimp [e1_target]
              rw [he1_off b hba, Pi.single_eq_of_ne hba]
          · rfl
        · intro hnot; exact False.elim (hnot hsupp1)
      · rw [Finsupp.notMem_support_iff.mp hsupp1, zero_mul]
        apply Finset.sum_eq_zero
        intro e1 he1
        have he1_ne : e1 ≠ e1_target := fun h => hsupp1 (h ▸ he1)
        rw [Finsupp.sum]
        apply Finset.sum_eq_zero
        intro e2 he2
        split_ifs with hsum
        · exfalso
          have he1_off : ∀ b : Fin N, b ≠ a0 → e1 b = 0 := by
            intro b hba
            by_contra hneb
            exact (Finsupp.mem_support_iff.mp he1)
              (embedAxis_coeff_of_off_ne a0 (g a0) e1 hba hneb)
          have he2_a0 : e2 a0 = 0 := by
            by_contra hnea0
            have hc2 := Finsupp.mem_support_iff.mp he2
            rw [ih e2] at hc2
            split_ifs at hc2 with hv2
            · exact hnea0 (hv2 a0 ha0)
            · exact hc2 rfl
          apply he1_ne
          ext b
          by_cases hba : b = a0
          · subst hba
            have := congrFun hsum b
            simp only [Pi.add_apply, he2_a0, add_zero] at this
            dsimp [e1_target]
            rw [this, Pi.single_eq_same]
          · dsimp [e1_target]
            rw [he1_off b hba, Pi.single_eq_of_ne hba]
        · rfl
    · apply Finset.sum_eq_zero
      intro e1 he1
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro e2 he2
      split_ifs with hsum
      · exfalso
        apply hvalid
        intro b hb_not
        have hba : b ≠ a0 := fun h => hb_not (by simp [h])
        have hbs : b ∉ s := fun h => hb_not (Finset.mem_insert_of_mem h)
        have he1_b : e1 b = 0 := by
          by_contra hneb
          exact (Finsupp.mem_support_iff.mp he1)
            (embedAxis_coeff_of_off_ne a0 (g a0) e1 hba hneb)
        have he2_b : e2 b = 0 := by
          by_contra hneb
          have hc2 := Finsupp.mem_support_iff.mp he2
          rw [ih e2] at hc2
          split_ifs at hc2 with hv2
          · exact hneb (hv2 b hbs)
          · exact hc2 rfl
        rw [← hsum, Pi.add_apply, he1_b, he2_b, add_zero]
      · rfl

/-- Constant term of a product of univariate Laurent polynomials in distinct variables equals the
product of their constant terms. -/
lemma ct_prod_embedAxis {N : ℕ} (g : Fin N → LPoly 1) :
    ct (∏ a : Fin N, embedAxis a (g a)) = ∏ a : Fin N, ct (g a) := by
  unfold ct
  rw [coeff_prod_embedAxis]
  simp only [Finset.mem_univ, not_true_eq_false, Pi.zero_apply, IsEmpty.forall_iff,
    implies_true, ↓reduceIte]
  apply Finset.prod_congr rfl
  intro a _
  congr 1

/-! ### Sign-Twisting Ring Automorphisms `xᵢ ↦ (±1) xᵢ` on `LPoly m` -/

def paritySign1 (z : ℤ) : ℤ :=
  if z % 2 = 0 then 1 else -1

lemma paritySign1_zero : paritySign1 0 = 1 := rfl

lemma paritySign1_add (a b : ℤ) : paritySign1 (a + b) = paritySign1 a * paritySign1 b := by
  unfold paritySign1
  by_cases ha : a % 2 = 0 <;> by_cases hb : b % 2 = 0
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 ≠ 0 := by omega
    simp [ha, hb, hab]
  · have hab : (a + b) % 2 = 0 := by omega
    simp [ha, hb, hab]

lemma paritySign1_ne_zero (z : ℤ) : paritySign1 z ≠ 0 := by
  unfold paritySign1
  split_ifs <;> norm_num

def twistSign {m : ℕ} (s : Fin m → Bool) (e : Fin m → ℤ) : ℤ :=
  ∏ i : Fin m, if s i then paritySign1 (e i) else 1

lemma twistSign_zero {m : ℕ} (s : Fin m → Bool) : twistSign s 0 = 1 := by
  unfold twistSign
  apply Finset.prod_eq_one
  intro i _
  split_ifs <;> rfl

lemma twistSign_add {m : ℕ} (s : Fin m → Bool) (e1 e2 : Fin m → ℤ) :
    twistSign s (e1 + e2) = twistSign s e1 * twistSign s e2 := by
  unfold twistSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  by_cases hsi : s i
  · simp [hsi, paritySign1_add]
  · simp [hsi]

lemma twistSign_ne_zero {m : ℕ} (s : Fin m → Bool) (e : Fin m → ℤ) :
    twistSign s e ≠ 0 := by
  unfold twistSign
  apply Finset.prod_ne_zero_iff.mpr
  intro i _
  split_ifs
  · exact paritySign1_ne_zero (e i)
  · norm_num

/-- Ring homomorphism scaling each variable `xᵢ` by `-1` when `s i = true` and `+1` otherwise. -/
def twistPoly {m : ℕ} (s : Fin m → Bool) : LPoly m →+* LPoly m where
  toFun P := AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset P.coeff.support (fun e => twistSign s e * P.coeff e)
      (fun e he => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul he))
  map_zero' := by
    ext e; simp
  map_one' := by
    ext e
    change twistSign s e * (Finsupp.single (0 : Fin m → ℤ) (1 : ℤ)) e =
      (Finsupp.single (0 : Fin m → ℤ) (1 : ℤ)) e
    simp only [Finsupp.single_apply]
    split_ifs with he
    · rw [he, twistSign_zero, mul_one]
    · rw [mul_zero]
  map_add' P Q := by
    ext e
    change twistSign s e * (P.coeff e + Q.coeff e) =
      twistSign s e * P.coeff e + twistSign s e * Q.coeff e
    ring
  map_mul' P Q := by
    ext e
    have hsupp_eq :
        ∀ R : LPoly m,
          (Finsupp.onFinset R.coeff.support (fun x => twistSign s x * R.coeff x)
            (fun x hx => Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hx))).support =
            R.coeff.support := by
      intro R
      ext x
      simp only [Finsupp.mem_support_iff, Finsupp.onFinset_apply, ne_eq,
        mul_eq_zero, twistSign_ne_zero s x, false_or]
    change twistSign s e * (P * Q).coeff e = _
    rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finsupp.sum,
      hsupp_eq P, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finsupp.sum, Finsupp.sum, hsupp_eq Q, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    simp only [Finsupp.onFinset_apply]
    split_ifs with hab
    · subst hab
      rw [twistSign_add]
      ring
    · simp

lemma twistPoly_coeff {m : ℕ} (s : Fin m → Bool) (P : LPoly m) (e : Fin m → ℤ) :
    (twistPoly s P).coeff e = twistSign s e * P.coeff e := rfl

lemma ct_twistPoly {m : ℕ} (s : Fin m → Bool) (P : LPoly m) :
    ct (twistPoly s P) = ct P := by
  unfold ct
  rw [twistPoly_coeff, twistSign_zero, one_mul]

lemma twistPoly_lvar {m : ℕ} (s : Fin m → Bool) (i : Fin m) (d : ℤ) :
    twistPoly s (lvar i d) =
      ((if s i then paritySign1 d else 1 : ℤ) : LPoly m) * lvar i d := by
  rw [← zsmul_eq_mul]
  ext e
  rw [twistPoly_coeff]
  change twistSign s e * (Finsupp.single (Pi.single i d) (1 : ℤ)) e =
    (if s i then paritySign1 d else 1 : ℤ) * (Finsupp.single (Pi.single i d) (1 : ℤ)) e
  by_cases he : e = Pi.single i d
  · subst he
    rw [Finsupp.single_eq_same, mul_one, mul_one]
    unfold twistSign
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hji
      rw [Pi.single_eq_of_ne hji]
      split_ifs <;> rfl
    · intro hnot; exact False.elim (hnot (Finset.mem_univ i))
  · simp only [Finsupp.single_apply, he, ↓reduceIte, mul_zero]

/-! ## 2. Symplectic Specialization (`m = 2N`, `Sp(2N)`) and `amdeberhanRHS` -/

/-- Pairing bijection `Fin N × Bool ≃ Fin (2 * N)`: `(a, false) ↦ 2a`, `(a, true) ↦ 2a + 1`. -/
def pairEquiv (N : ℕ) : Fin N × Bool ≃ Fin (2 * N) where
  toFun p := if p.2 then ⟨2 * p.1.val + 1, by omega⟩ else ⟨2 * p.1.val, by omega⟩
  invFun i := (⟨i.val / 2, by omega⟩, decide (i.val % 2 = 1))
  left_inv := by
    rintro ⟨a, b⟩
    cases b
    · apply Prod.ext
      · ext; simp
      · simp
    · apply Prod.ext
      · ext; simp; omega
      · simp
  right_inv := by
    intro i
    ext
    by_cases hodd : i.val % 2 = 1
    · simp [hodd]; omega
    · simp [hodd]; omega

/-- Symplectic exponent specialization `y_{2a} ↦ v_a, y_{2a+1} ↦ v_a⁻¹`. -/
def sympExpHom (N : ℕ) : (Fin (2 * N) → ℤ) →+ (Fin N → ℤ) where
  toFun e a := e ⟨2 * a.val, by omega⟩ - e ⟨2 * a.val + 1, by omega⟩
  map_zero' := by ext a; simp
  map_add' e1 e2 := by ext a; simp; ring

/-- Symplectic ring homomorphism `LPoly (2 * N) →+* LPoly N`. -/
def sympEval (N : ℕ) : LPoly (2 * N) →+* LPoly N :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (sympExpHom N)

lemma sympEval_lmonom {N : ℕ} (e : Fin (2 * N) → ℤ) (c : ℤ) :
    sympEval N (lmonom e c) = lmonom (sympExpHom N e) c := by
  unfold sympEval lmonom
  simp

lemma sympEval_lvar_even {N : ℕ} (a : Fin N) (d : ℤ) :
    sympEval N (lvar ⟨2 * a.val, by omega⟩ d) = lvar a d := by
  unfold lvar
  change sympEval N (lmonom (Pi.single ⟨2 * a.val, by omega⟩ d) 1) = lmonom (Pi.single a d) 1
  rw [sympEval_lmonom]
  congr 1
  ext b
  simp only [sympExpHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  by_cases hba : b = a
  · subst hba
    have hne : (⟨2 * b.val + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * b.val, by omega⟩ := by
      intro h; have := Fin.mk.inj h; omega
    simp [hne]
  · have h1 : (⟨2 * b.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * a.val, by omega⟩ := by
      intro h; apply hba; ext; have := Fin.mk.inj h; omega
    have h2 : (⟨2 * b.val + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * a.val, by omega⟩ := by
      intro h; have := Fin.mk.inj h; omega
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne hba, sub_zero]

lemma sympEval_lvar_odd {N : ℕ} (a : Fin N) (d : ℤ) :
    sympEval N (lvar ⟨2 * a.val + 1, by omega⟩ d) = lvar a (-d) := by
  unfold lvar
  change sympEval N (lmonom (Pi.single ⟨2 * a.val + 1, by omega⟩ d) 1) =
    lmonom (Pi.single a (-d)) 1
  rw [sympEval_lmonom]
  congr 1
  ext b
  simp only [sympExpHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  by_cases hba : b = a
  · subst hba
    have hne : (⟨2 * b.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * b.val + 1, by omega⟩ := by
      intro h; have := Fin.mk.inj h; omega
    simp [hne]
  · have h1 : (⟨2 * b.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * a.val + 1, by omega⟩ := by
      intro h; have := Fin.mk.inj h; omega
    have h2 : (⟨2 * b.val + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * a.val + 1, by omega⟩ := by
      intro h; apply hba; ext; have := Fin.mk.inj h; omega
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne hba, sub_zero]

lemma sympEval_pSumSingle (N r : ℕ) :
    sympEval N (pSumSingle (2 * N) r) = tauPower N r := by
  unfold pSumSingle tauPower torusCos
  rw [map_sum, ← (pairEquiv N).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_bool]
  have hp1 : pairEquiv N (a, true) = ⟨2 * a.val + 1, by omega⟩ := rfl
  have hp0 : pairEquiv N (a, false) = ⟨2 * a.val, by omega⟩ := rfl
  rw [hp1, hp0, sympEval_lvar_odd, sympEval_lvar_even, add_comm]

lemma sympEval_two_mul_h2Power (N k : ℕ) :
    sympEval N (2 * h2Power (2 * N) k) = symplecticFactor N k := by
  rw [← pSumSingle_sq_add, map_add, map_mul, sympEval_pSumSingle, sympEval_pSumSingle]
  unfold symplecticFactor
  ring

lemma sympEval_vdmPoly_mul_neg_torusSin (N : ℕ) :
    sympEval N (vdmPoly (2 * N)) * (∏ a : Fin N, - torusSin a 1) = symplecticKernel N := by
  unfold vdmPoly symplecticKernel weylCrossKernel
  rw [map_prod]
  let S := (Finset.univ : Finset (Fin (2 * N) × Fin (2 * N))).filter (fun p => p.1 < p.2)
  let S_diag := S.filter (fun p => p.1.val / 2 = p.2.val / 2)
  let S_cross := S.filter (fun p => p.1.val / 2 < p.2.val / 2)
  have hunion : S = S_diag ∪ S_cross := by
    ext p
    simp only [S, S_diag, S_cross, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hlt
      have h1 : p.1.val < p.2.val := hlt
      by_cases heq : p.1.val / 2 = p.2.val / 2
      · exact Or.inl ⟨hlt, heq⟩
      · exact Or.inr ⟨hlt, by omega⟩
    · rintro (⟨hlt, _⟩ | ⟨hlt, _⟩) <;> exact hlt
  have hdisj : Disjoint S_diag S_cross := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [S_diag, S_cross, Finset.mem_filter] at h1 h2
    omega
  change (∏ x ∈ S, sympEval N (lvar x.1 1 - lvar x.2 1)) * _ = _
  rw [hunion, Finset.prod_union hdisj, mul_right_comm]
  congr 1
  · have hdiag :
        (∏ x ∈ S_diag, sympEval N (lvar x.1 1 - lvar x.2 1)) =
          ∏ a : Fin N, torusSin a 1 := by
      symm
      refine Finset.prod_bij
        (fun a _ => (⟨2 * a.val, by omega⟩, ⟨2 * a.val + 1, by omega⟩)) ?_ ?_ ?_ ?_
      · intro a _
        simp only [S_diag, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by change 2 * a.val < 2 * a.val + 1; omega, by omega⟩
      · intro a1 _ a2 _ h
        have := Fin.mk.inj (Prod.mk.inj h).1
        ext; omega
      · intro p hp
        simp only [S_diag, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp1_lt : p.1.val < p.2.val := hp.1
        have ha_lt : p.1.val / 2 < N := by have := p.1.isLt; omega
        refine ⟨⟨p.1.val / 2, ha_lt⟩, Finset.mem_univ _, ?_⟩
        ext <;> dsimp <;> omega
      · intro a _
        rw [map_sub, sympEval_lvar_even, sympEval_lvar_odd]
        rfl
    rw [hdiag, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    rw [two_sub_torusCos_two]
    ring
  · let Pairs := (Finset.univ : Finset (Fin N × Fin N)).filter (fun q => q.1 < q.2)
    let Quad : (Fin N × Fin N) → Finset (Fin (2 * N) × Fin (2 * N)) := fun q =>
      { (⟨2 * q.1.val, by omega⟩, ⟨2 * q.2.val, by omega⟩),
        (⟨2 * q.1.val, by omega⟩, ⟨2 * q.2.val + 1, by omega⟩),
        (⟨2 * q.1.val + 1, by omega⟩, ⟨2 * q.2.val, by omega⟩),
        (⟨2 * q.1.val + 1, by omega⟩, ⟨2 * q.2.val + 1, by omega⟩) }
    have hbiUnion : S_cross = Pairs.biUnion Quad := by
      ext p
      simp only [S_cross, S, Pairs, Quad, Finset.mem_biUnion, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hdiv⟩
        have ha_lt : p.1.val / 2 < N := by have := p.1.isLt; omega
        have hb_lt : p.2.val / 2 < N := by have := p.2.isLt; omega
        refine ⟨(⟨p.1.val / 2, ha_lt⟩, ⟨p.2.val / 2, hb_lt⟩), hdiv, ?_⟩
        by_cases h1 : p.1.val % 2 = 0 <;> by_cases h2 : p.2.val % 2 = 0
        · left; ext <;> dsimp <;> omega
        · right; left; ext <;> dsimp <;> omega
        · right; right; left; ext <;> dsimp <;> omega
        · right; right; right; ext <;> dsimp <;> omega
      · rintro ⟨q, hq, hcase⟩
        have hq_val : q.1.val < q.2.val := hq
        rcases hcase with rfl | rfl | rfl | rfl
        · exact ⟨by change 2 * q.1.val < 2 * q.2.val; omega, by dsimp; omega⟩
        · exact ⟨by change 2 * q.1.val < 2 * q.2.val + 1; omega, by dsimp; omega⟩
        · exact ⟨by change 2 * q.1.val + 1 < 2 * q.2.val; omega, by dsimp; omega⟩
        · exact ⟨by change 2 * q.1.val + 1 < 2 * q.2.val + 1; omega, by dsimp; omega⟩
    have hpwDisj : (Pairs : Set (Fin N × Fin N)).PairwiseDisjoint Quad := by
      intro q1 _ q2 _ hne
      change Disjoint (Quad q1) (Quad q2)
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      apply hne
      have hdiv1 : (p.1.val / 2, p.2.val / 2) = (q1.1.val, q1.2.val) := by
        simp only [Quad, Finset.mem_insert, Finset.mem_singleton] at hp1
        rcases hp1 with rfl | rfl | rfl | rfl <;> ext <;> dsimp <;> omega
      have hdiv2 : (p.1.val / 2, p.2.val / 2) = (q2.1.val, q2.2.val) := by
        simp only [Quad, Finset.mem_insert, Finset.mem_singleton] at hp2
        rcases hp2 with rfl | rfl | rfl | rfl <;> ext <;> dsimp <;> omega
      have heq := hdiv1.symm.trans hdiv2
      rcases q1 with ⟨a1, b1⟩
      rcases q2 with ⟨a2, b2⟩
      simp only [Prod.mk.injEq] at heq ⊢
      exact ⟨Fin.ext heq.1, Fin.ext heq.2⟩
    rw [hbiUnion, Finset.prod_biUnion hpwDisj]
    apply Finset.prod_congr rfl
    intro q hq
    have hq_lt : q.1.val < q.2.val := (Finset.mem_filter.mp hq).2
    let p00 : Fin (2 * N) × Fin (2 * N) := (⟨2 * q.1.val, by omega⟩, ⟨2 * q.2.val, by omega⟩)
    let p01 : Fin (2 * N) × Fin (2 * N) := (⟨2 * q.1.val, by omega⟩, ⟨2 * q.2.val + 1, by omega⟩)
    let p10 : Fin (2 * N) × Fin (2 * N) := (⟨2 * q.1.val + 1, by omega⟩, ⟨2 * q.2.val, by omega⟩)
    let p11 : Fin (2 * N) × Fin (2 * N) :=
      (⟨2 * q.1.val + 1, by omega⟩, ⟨2 * q.2.val + 1, by omega⟩)
    have hn1 : p00 ∉ ({p01, p10, p11} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_, ?_⟩
      · intro h; have := Fin.mk.inj (Prod.mk.inj h).2; omega
      · intro h; have := Fin.mk.inj (Prod.mk.inj h).1; omega
      · intro h; have := Fin.mk.inj (Prod.mk.inj h).1; omega
    have hn2 : p01 ∉ ({p10, p11} : Finset _) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      refine ⟨?_, ?_⟩ <;> (intro h; have := Fin.mk.inj (Prod.mk.inj h).1; omega)
    have hn3 : p10 ∉ ({p11} : Finset _) := by
      simp only [Finset.mem_singleton]
      intro h; have := Fin.mk.inj (Prod.mk.inj h).2; omega
    change (∏ x ∈ ({p00, p01, p10, p11} : Finset _), sympEval N (lvar x.1 1 - lvar x.2 1)) = _
    rw [Finset.prod_insert hn1, Finset.prod_insert hn2, Finset.prod_insert hn3,
      Finset.prod_singleton]
    simp only [p00, p01, p10, p11, map_sub, sympEval_lvar_even, sympEval_lvar_odd]
    rw [← cross_four_factor_eq_sq q.1 q.2]
    ring

lemma ct_lvar1 (z : ℤ) : ct (lvar (0 : Fin 1) z) = if z = 0 then 1 else 0 := by
  unfold ct lvar
  change (Finsupp.single (Pi.single (0 : Fin 1) z : Fin 1 → ℤ) (1 : ℤ)) (0 : Fin 1 → ℤ) = _
  simp only [Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exfalso; apply h2; have := congrFun h1 0; simpa using this.symm
  · exfalso; apply h1; rw [h2]; exact (Pi.single_zero _).symm
  · rfl

lemma ct_lmonom_mul_prod_neg_torusSin {N : ℕ} (d : Fin N → ℤ) :
    ct (lmonom d 1 * ∏ a : Fin N, - torusSin a 1) =
      ∏ a : Fin N, (if d a = 1 then (1 : ℤ) else if d a = -1 then -1 else 0) := by
  have hmon : lmonom d 1 = ∏ a : Fin N, embedAxis a (lvar 0 (d a)) := by
    have hd : d = ∑ a : Fin N, Pi.single a (d a) := by
      ext b; simp
    conv_lhs => rw [hd]
    rw [lmonom_sum_one]
    apply Finset.prod_congr rfl
    intro a _
    rw [embedAxis_lvar]
    rfl
  have hsin : (∏ a : Fin N, - torusSin a 1) =
      ∏ a : Fin N, embedAxis a (lvar 0 (-1) - lvar 0 1) := by
    apply Finset.prod_congr rfl
    intro a _
    rw [map_sub, embedAxis_lvar, embedAxis_lvar]
    unfold torusSin
    ring
  rw [hmon, hsin, ← Finset.prod_mul_distrib]
  have hcombine :
      (∏ a : Fin N, embedAxis a (lvar 0 (d a)) * embedAxis a (lvar 0 (-1) - lvar 0 1)) =
        ∏ a : Fin N, embedAxis a (lvar 0 (d a - 1) - lvar 0 (d a + 1)) := by
    apply Finset.prod_congr rfl
    intro a _
    rw [← map_mul, mul_sub, lvar_mul_same, lvar_mul_same]
    rfl
  rw [hcombine, ct_prod_embedAxis]
  apply Finset.prod_congr rfl
  intro a _
  rw [ct_sub, ct_lvar1, ct_lvar1]
  by_cases h1 : d a = 1
  · rw [h1]; norm_num
  · by_cases hm1 : d a = -1
    · rw [hm1]; norm_num
    · have hn1 : d a - 1 ≠ 0 := by omega
      have hn2 : d a + 1 ≠ 0 := by omega
      simp [h1, hm1, hn1, hn2]

lemma strictAnti_diff_ge_dist {m : ℕ} {b : Fin m → ℤ} (hb : StrictAnti b) :
    ∀ (d : ℕ) (x y : Fin m), y.val = x.val + d → b y + (d : ℤ) ≤ b x
  | 0, x, y, hxy => by
    have h : x = y := Fin.ext (by omega)
    subst h; simp
  | d + 1, x, y, hxy => by
    have hx1_lt : x.val + 1 < m := by have := y.isLt; omega
    let z : Fin m := ⟨x.val + 1, hx1_lt⟩
    have hxz : b z < b x := hb (Nat.lt_succ_self x.val)
    have hzy : b y + (d : ℤ) ≤ b z := strictAnti_diff_ge_dist hb d z y (by dsimp [z]; omega)
    push_cast
    omega

lemma adjacent_of_abs_beta_diff_one {M m : ℕ} (nu : Partition M) {x y : Fin m}
    (h : betaExp m nu x - betaExp m nu y = 1 ∨ betaExp m nu x - betaExp m nu y = -1) :
    (x.val + 1 = y.val ∧ betaExp m nu x - betaExp m nu y = 1) ∨
      (y.val + 1 = x.val ∧ betaExp m nu y - betaExp m nu x = 1) := by
  have hb := betaExp_strictAnti m nu
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hdist := strictAnti_diff_ge_dist hb (y.val - x.val) x y (by have : x.val < y.val := hxy; omega)
    have hlt_val : x.val < y.val := hxy
    left
    rcases h with h1 | hm1 <;> omega
  · rcases h with h1 | hm1 <;> omega
  · have hdist := strictAnti_diff_ge_dist hb (x.val - y.val) y x (by have : y.val < x.val := hyx; omega)
    have hlt_val : y.val < x.val := hyx
    right
    rcases h with h1 | hm1 <;> omega

/-- If a permutation `σ ∈ S_{2N}` maps every pair `{2a, 2a+1}` to adjacent indices in `Fin (2N)`,
then every pair `{σ(2a), σ(2a+1)}` is one of the canonical blocks `{2k, 2k+1}`. -/
lemma adjacent_pairing_blocks {N : ℕ} (σ : Equiv.Perm (Fin (2 * N)))
    (hadj : ∀ a : Fin N,
      (σ ⟨2 * a.val, by omega⟩).val + 1 = (σ ⟨2 * a.val + 1, by omega⟩).val ∨
        (σ ⟨2 * a.val + 1, by omega⟩).val + 1 = (σ ⟨2 * a.val, by omega⟩).val) :
    ∀ k : ℕ, ∀ hk : k < N,
      ∃ a : Fin N,
        (σ ⟨2 * a.val, by omega⟩ = ⟨2 * k, by omega⟩ ∧
          σ ⟨2 * a.val + 1, by omega⟩ = ⟨2 * k + 1, by omega⟩) ∨
        (σ ⟨2 * a.val + 1, by omega⟩ = ⟨2 * k, by omega⟩ ∧
          σ ⟨2 * a.val, by omega⟩ = ⟨2 * k + 1, by omega⟩) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk
    let target0 : Fin (2 * N) := ⟨2 * k, by omega⟩
    let pre := (pairEquiv N).symm (σ.symm target0)
    let a : Fin N := pre.1
    have hpair_apply : pairEquiv N pre = σ.symm target0 := (pairEquiv N).apply_symm_apply _
    refine ⟨a, ?_⟩
    cases hbit : pre.2 with
    | false =>
      have hσ0 : σ ⟨2 * a.val, by omega⟩ = target0 := by
        have : pairEquiv N (a, false) = σ.symm target0 := by
          rw [← hpair_apply]; congr 1; ext <;> simp [a, hbit]
        simpa [pairEquiv] using congrArg σ this
      left
      refine ⟨hσ0, ?_⟩
      rcases hadj a with h1 | h2
      · rw [hσ0] at h1
        have h1' : 2 * k + 1 = (σ ⟨2 * a.val + 1, by omega⟩).val := h1
        exact Fin.ext h1'.symm
      · exfalso
        rw [hσ0] at h2
        have h2' : (σ ⟨2 * a.val + 1, by omega⟩).val + 1 = 2 * k := h2
        have hk_pos : 0 < k := by omega
        obtain ⟨a', ha'⟩ := ih (k - 1) (by omega) (by omega)
        have hpartner : σ ⟨2 * a.val + 1, by omega⟩ = ⟨2 * (k - 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rcases ha' with ⟨hg0, hg1⟩ | ⟨hg1, hg0⟩
        · have hinj := Fin.mk.inj (σ.injective (hpartner.trans hg1.symm))
          have hfin : (⟨2 * a.val, by omega⟩ : Fin (2 * N)) = ⟨2 * a'.val, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h0_eq : target0 = ⟨2 * (k - 1), by omega⟩ := (hfin ▸ hσ0).symm.trans hg0
          have := Fin.mk.inj h0_eq
          omega
        · have hinj := Fin.mk.inj (σ.injective (hpartner.trans hg0.symm))
          omega
    | true =>
      have hσ1 : σ ⟨2 * a.val + 1, by omega⟩ = target0 := by
        have : pairEquiv N (a, true) = σ.symm target0 := by
          rw [← hpair_apply]; congr 1; ext <;> simp [a, hbit]
        simpa [pairEquiv] using congrArg σ this
      right
      refine ⟨hσ1, ?_⟩
      rcases hadj a with h1 | h2
      · exfalso
        rw [hσ1] at h1
        have h1' : (σ ⟨2 * a.val, by omega⟩).val + 1 = 2 * k := h1
        have hk_pos : 0 < k := by omega
        obtain ⟨a', ha'⟩ := ih (k - 1) (by omega) (by omega)
        have hpartner : σ ⟨2 * a.val, by omega⟩ = ⟨2 * (k - 1) + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rcases ha' with ⟨hg0, hg1⟩ | ⟨hg1, hg0⟩
        · have hinj := Fin.mk.inj (σ.injective (hpartner.trans hg1.symm))
          omega
        · have hinj := Fin.mk.inj (σ.injective (hpartner.trans hg0.symm))
          have hfin : (⟨2 * a.val + 1, by omega⟩ : Fin (2 * N)) = ⟨2 * a'.val + 1, by omega⟩ :=
            Fin.ext (by dsimp; omega)
          have h1_eq : target0 = ⟨2 * (k - 1), by omega⟩ := (hfin ▸ hσ1).symm.trans hg1
          have := Fin.mk.inj h1_eq
          omega
      · rw [hσ1] at h2
        have h2' : 2 * k + 1 = (σ ⟨2 * a.val, by omega⟩).val := h2
        exact Fin.ext h2'.symm

/-- Hyperoctahedral wreath-product permutation `(π, flip) ∈ S_N ⋉ (ℤ/2ℤ)^N ⊆ S_{2N}`. -/
def wreathPerm {N : ℕ} (π : Equiv.Perm (Fin N)) (flip : Fin N → Bool) :
    Equiv.Perm (Fin (2 * N)) :=
  (pairEquiv N).symm.trans <|
    ({ toFun := fun p => (π p.1, xor p.2 (flip p.1))
       invFun := fun p => (π.symm p.1, xor p.2 (flip (π.symm p.1)))
       left_inv := fun ⟨a, b⟩ => by
         simp only [Equiv.symm_apply_apply]
         cases b <;> cases flip a <;> rfl
       right_inv := fun ⟨a, b⟩ => by
         simp only [Equiv.apply_symm_apply]
         cases b <;> cases flip (π.symm a) <;> rfl } :
      Equiv.Perm (Fin N × Bool)).trans (pairEquiv N)

lemma wreathPerm_even {N : ℕ} (π : Equiv.Perm (Fin N)) (flip : Fin N → Bool) (a : Fin N) :
    wreathPerm π flip ⟨2 * a.val, by omega⟩ =
      if flip a then ⟨2 * (π a).val + 1, by omega⟩ else ⟨2 * (π a).val, by omega⟩ := by
  have hsymm : (pairEquiv N).symm ⟨2 * a.val, by omega⟩ = (a, false) := by
    apply (pairEquiv N).injective
    rw [Equiv.apply_symm_apply]
    rfl
  unfold wreathPerm
  simp only [Equiv.trans_apply, hsymm]
  cases hfa : flip a <;> simp [pairEquiv, hfa]

lemma wreathPerm_odd {N : ℕ} (π : Equiv.Perm (Fin N)) (flip : Fin N → Bool) (a : Fin N) :
    wreathPerm π flip ⟨2 * a.val + 1, by omega⟩ =
      if flip a then ⟨2 * (π a).val, by omega⟩ else ⟨2 * (π a).val + 1, by omega⟩ := by
  have hsymm : (pairEquiv N).symm ⟨2 * a.val + 1, by omega⟩ = (a, true) := by
    apply (pairEquiv N).injective
    rw [Equiv.apply_symm_apply]
    rfl
  unfold wreathPerm
  simp only [Equiv.trans_apply, hsymm]
  cases hfa : flip a <;> simp [pairEquiv, hfa]

lemma sign_wreathPerm {N : ℕ} (π : Equiv.Perm (Fin N)) (flip : Fin N → Bool) :
    (Equiv.Perm.sign (wreathPerm π flip) : ℤ) =
      ∏ a : Fin N, (if flip a then (-1 : ℤ) else 1) := by
  have hdecomp :
      wreathPerm π flip = wreathPerm π (fun _ => false) * wreathPerm 1 flip := by
    apply Equiv.ext
    intro i
    obtain ⟨⟨a, bit⟩, rfl⟩ := (pairEquiv N).surjective i
    cases bit
    · have hp0 : pairEquiv N (a, false) = ⟨2 * a.val, by omega⟩ := rfl
      rw [hp0, Equiv.Perm.mul_apply, wreathPerm_even 1 flip a, wreathPerm_even π flip a]
      cases flip a
      · simp [wreathPerm_even π (fun _ => false)]
      · simp [wreathPerm_odd π (fun _ => false)]
    · have hp1 : pairEquiv N (a, true) = ⟨2 * a.val + 1, by omega⟩ := rfl
      rw [hp1, Equiv.Perm.mul_apply, wreathPerm_odd 1 flip a, wreathPerm_odd π flip a]
      cases flip a
      · simp [wreathPerm_odd π (fun _ => false)]
      · simp [wreathPerm_even π (fun _ => false)]
  have hsign_block : ∀ ρ : Equiv.Perm (Fin N),
      Equiv.Perm.sign (wreathPerm ρ (fun _ => false)) = 1 := by
    intro ρ
    induction ρ using Equiv.Perm.swap_induction_on with
    | one =>
      have hone : wreathPerm (1 : Equiv.Perm (Fin N)) (fun _ => false) = 1 := by
        apply Equiv.ext
        intro i
        obtain ⟨⟨a, bit⟩, rfl⟩ := (pairEquiv N).surjective i
        cases bit
        · change wreathPerm 1 (fun _ => false) ⟨2 * a.val, by omega⟩ = ⟨2 * a.val, by omega⟩
          rw [wreathPerm_even]; rfl
        · change wreathPerm 1 (fun _ => false) ⟨2 * a.val + 1, by omega⟩ =
            ⟨2 * a.val + 1, by omega⟩
          rw [wreathPerm_odd]; rfl
      rw [hone, map_one]
    | swap_mul τ a b hab ih =>
      have hmul :
          wreathPerm (Equiv.swap a b * τ) (fun _ => false) =
            (Equiv.swap ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩ *
              Equiv.swap ⟨2 * a.val + 1, by omega⟩ ⟨2 * b.val + 1, by omega⟩) *
              wreathPerm τ (fun _ => false) := by
        apply Equiv.ext
        intro i
        obtain ⟨⟨c, bit⟩, rfl⟩ := (pairEquiv N).surjective i
        have hev_ne : ∀ x y : Fin N, (⟨2 * x.val, by omega⟩ : Fin (2 * N)) ≠
            ⟨2 * y.val + 1, by omega⟩ := by
          intro x y h; have := Fin.mk.inj h; omega
        cases bit
        · have hp0 : pairEquiv N (c, false) = ⟨2 * c.val, by omega⟩ := rfl
          have hlhs :
              wreathPerm (Equiv.swap a b * τ) (fun _ => false) ⟨2 * c.val, by omega⟩ =
                ⟨2 * (Equiv.swap a b (τ c)).val, by omega⟩ := by
            rw [wreathPerm_even]; rfl
          have hrhs0 :
              wreathPerm τ (fun _ => false) ⟨2 * c.val, by omega⟩ =
                ⟨2 * (τ c).val, by omega⟩ := by
            rw [wreathPerm_even]; rfl
          rw [hp0, hlhs]
          change _ = Equiv.swap ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩
            (Equiv.swap ⟨2 * a.val + 1, by omega⟩ ⟨2 * b.val + 1, by omega⟩
              (wreathPerm τ (fun _ => false) ⟨2 * c.val, by omega⟩))
          rw [hrhs0]
          apply Fin.ext
          change 2 * (Equiv.swap a b (τ c)).val =
            (Equiv.swap (⟨2 * a.val, by omega⟩ : Fin (2 * N)) ⟨2 * b.val, by omega⟩
              (Equiv.swap (⟨2 * a.val + 1, by omega⟩ : Fin (2 * N)) ⟨2 * b.val + 1, by omega⟩
                ⟨2 * (τ c).val, by omega⟩)).val
          by_cases hca : τ c = a
          · have hfin : (⟨2 * (τ c).val, by omega⟩ : Fin (2 * N)) = ⟨2 * a.val, by omega⟩ :=
              Fin.ext (by dsimp; rw [hca])
            rw [hfin, hca, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (hev_ne a a) (hev_ne a b), Equiv.swap_apply_left]
          · by_cases hcb : τ c = b
            · have hfin : (⟨2 * (τ c).val, by omega⟩ : Fin (2 * N)) = ⟨2 * b.val, by omega⟩ :=
                Fin.ext (by dsimp; rw [hcb])
              rw [hfin, hcb, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne (hev_ne b a) (hev_ne b b), Equiv.swap_apply_right]
            · have hne0 : (⟨2 * (τ c).val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * a.val, by omega⟩ := by
                intro h; apply hca; ext; have := Fin.mk.inj h; omega
              have hne1 : (⟨2 * (τ c).val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * b.val, by omega⟩ := by
                intro h; apply hcb; ext; have := Fin.mk.inj h; omega
              rw [Equiv.swap_apply_of_ne_of_ne hca hcb,
                Equiv.swap_apply_of_ne_of_ne (hev_ne (τ c) a) (hev_ne (τ c) b),
                Equiv.swap_apply_of_ne_of_ne hne0 hne1]
        · have hp1 : pairEquiv N (c, true) = ⟨2 * c.val + 1, by omega⟩ := rfl
          have hlhs :
              wreathPerm (Equiv.swap a b * τ) (fun _ => false) ⟨2 * c.val + 1, by omega⟩ =
                ⟨2 * (Equiv.swap a b (τ c)).val + 1, by omega⟩ := by
            rw [wreathPerm_odd]; rfl
          have hrhs1 :
              wreathPerm τ (fun _ => false) ⟨2 * c.val + 1, by omega⟩ =
                ⟨2 * (τ c).val + 1, by omega⟩ := by
            rw [wreathPerm_odd]; rfl
          rw [hp1, hlhs]
          change _ = Equiv.swap ⟨2 * a.val, by omega⟩ ⟨2 * b.val, by omega⟩
            (Equiv.swap ⟨2 * a.val + 1, by omega⟩ ⟨2 * b.val + 1, by omega⟩
              (wreathPerm τ (fun _ => false) ⟨2 * c.val + 1, by omega⟩))
          rw [hrhs1]
          apply Fin.ext
          change 2 * (Equiv.swap a b (τ c)).val + 1 =
            (Equiv.swap (⟨2 * a.val, by omega⟩ : Fin (2 * N)) ⟨2 * b.val, by omega⟩
              (Equiv.swap (⟨2 * a.val + 1, by omega⟩ : Fin (2 * N)) ⟨2 * b.val + 1, by omega⟩
                ⟨2 * (τ c).val + 1, by omega⟩)).val
          by_cases hca : τ c = a
          · have hfin : (⟨2 * (τ c).val + 1, by omega⟩ : Fin (2 * N)) =
                ⟨2 * a.val + 1, by omega⟩ := Fin.ext (by dsimp; rw [hca])
            rw [hfin, hca, Equiv.swap_apply_left, Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne (hev_ne a b).symm (hev_ne b b).symm]
          · by_cases hcb : τ c = b
            · have hfin : (⟨2 * (τ c).val + 1, by omega⟩ : Fin (2 * N)) =
                ⟨2 * b.val + 1, by omega⟩ := Fin.ext (by dsimp; rw [hcb])
              rw [hfin, hcb, Equiv.swap_apply_right, Equiv.swap_apply_right,
                Equiv.swap_apply_of_ne_of_ne (hev_ne a a).symm (hev_ne b a).symm]
            · have hne0 : (⟨2 * (τ c).val + 1, by omega⟩ : Fin (2 * N)) ≠
                  ⟨2 * a.val + 1, by omega⟩ := by
                intro h; apply hca; ext; have := Fin.mk.inj h; omega
              have hne1 : (⟨2 * (τ c).val + 1, by omega⟩ : Fin (2 * N)) ≠
                  ⟨2 * b.val + 1, by omega⟩ := by
                intro h; apply hcb; ext; have := Fin.mk.inj h; omega
              rw [Equiv.swap_apply_of_ne_of_ne hca hcb,
                Equiv.swap_apply_of_ne_of_ne hne0 hne1,
                Equiv.swap_apply_of_ne_of_ne (hev_ne a (τ c)).symm (hev_ne b (τ c)).symm]
      have hab0 : (⟨2 * a.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * b.val, by omega⟩ := by
        intro h; apply hab; ext; have := Fin.mk.inj h; omega
      have hab1 : (⟨2 * a.val + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * b.val + 1, by omega⟩ := by
        intro h; apply hab; ext; have := Fin.mk.inj h; omega
      rw [hmul, map_mul, map_mul, ih, Equiv.Perm.sign_swap hab0, Equiv.Perm.sign_swap hab1]
      decide
  have hsign_flip :
      ∀ (s : Finset (Fin N)) (fl : Fin N → Bool),
        (∀ a ∉ s, fl a = false) →
          (Equiv.Perm.sign (wreathPerm 1 fl) : ℤ) =
            ∏ a ∈ s, (if fl a then (-1 : ℤ) else 1) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro fl hfl
      have hone : wreathPerm (1 : Equiv.Perm (Fin N)) fl = 1 := by
        apply Equiv.ext
        intro i
        obtain ⟨⟨a, bit⟩, rfl⟩ := (pairEquiv N).surjective i
        have ha : fl a = false := hfl a (Finset.notMem_empty a)
        cases bit
        · change wreathPerm 1 fl ⟨2 * a.val, by omega⟩ = ⟨2 * a.val, by omega⟩
          rw [wreathPerm_even, ha]; rfl
        · change wreathPerm 1 fl ⟨2 * a.val + 1, by omega⟩ = ⟨2 * a.val + 1, by omega⟩
          rw [wreathPerm_odd, ha]; rfl
      rw [hone, map_one]
      simp
    | insert a0 s ha0 ih =>
      intro fl hfl
      let fl' : Fin N → Bool := fun a => if a = a0 then false else fl a
      have hfl'_s : ∀ a ∉ s, fl' a = false := by
        intro a has
        dsimp [fl']
        by_cases haa0 : a = a0
        · simp [haa0]
        · simp [haa0, hfl a (by simp [haa0, has])]
      have hprod_fl' :
          (∏ a ∈ s, if fl a then (-1 : ℤ) else 1) =
            ∏ a ∈ s, if fl' a then (-1 : ℤ) else 1 := by
        apply Finset.prod_congr rfl
        intro a has
        have hne : a ≠ a0 := fun h => ha0 (h ▸ has)
        simp [fl', hne]
      rw [Finset.prod_insert ha0, hprod_fl', ← ih fl' hfl'_s]
      cases hfa0 : fl a0
      · have heq_fl : fl = fl' := by
          ext a; dsimp [fl']
          by_cases haa0 : a = a0
          · subst haa0; simp [hfa0]
          · simp [haa0]
        rw [heq_fl]
        simp [fl']
      · have hmul :
            wreathPerm 1 fl =
              Equiv.swap ⟨2 * a0.val, by omega⟩ ⟨2 * a0.val + 1, by omega⟩ *
                wreathPerm 1 fl' := by
          apply Equiv.ext
          intro i
          obtain ⟨⟨c, bit⟩, rfl⟩ := (pairEquiv N).surjective i
          cases bit
          · have hp0 : pairEquiv N (c, false) = ⟨2 * c.val, by omega⟩ := rfl
            rw [hp0, Equiv.Perm.mul_apply, wreathPerm_even, wreathPerm_even]
            by_cases hca0 : c = a0
            · subst hca0
              simp [fl', hfa0]
            · have h0 : (⟨2 * c.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * a0.val, by omega⟩ := by
                intro h; apply hca0; ext; have := Fin.mk.inj h; omega
              have h1 : (⟨2 * c.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * a0.val + 1, by omega⟩ := by
                intro h; have := Fin.mk.inj h; omega
              have h2 : (⟨2 * c.val + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * a0.val, by omega⟩ := by
                intro h; have := Fin.mk.inj h; omega
              have h3 : (⟨2 * c.val + 1, by omega⟩ : Fin (2 * N)) ≠
                  ⟨2 * a0.val + 1, by omega⟩ := by
                intro h; apply hca0; ext; have := Fin.mk.inj h; omega
              dsimp [fl']
              simp only [hca0, ↓reduceIte]
              cases fl c <;> simp [Equiv.swap_apply_of_ne_of_ne, h0, h1, h2, h3]
          · have hp1 : pairEquiv N (c, true) = ⟨2 * c.val + 1, by omega⟩ := rfl
            rw [hp1, Equiv.Perm.mul_apply, wreathPerm_odd, wreathPerm_odd]
            by_cases hca0 : c = a0
            · subst hca0
              simp [fl', hfa0]
            · have h0 : (⟨2 * c.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * a0.val, by omega⟩ := by
                intro h; apply hca0; ext; have := Fin.mk.inj h; omega
              have h1 : (⟨2 * c.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * a0.val + 1, by omega⟩ := by
                intro h; have := Fin.mk.inj h; omega
              have h2 : (⟨2 * c.val + 1, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * a0.val, by omega⟩ := by
                intro h; have := Fin.mk.inj h; omega
              have h3 : (⟨2 * c.val + 1, by omega⟩ : Fin (2 * N)) ≠
                  ⟨2 * a0.val + 1, by omega⟩ := by
                intro h; apply hca0; ext; have := Fin.mk.inj h; omega
              dsimp [fl']
              simp only [hca0, ↓reduceIte]
              cases fl c <;> simp [Equiv.swap_apply_of_ne_of_ne, h0, h1, h2, h3]
        have hne_adj : (⟨2 * a0.val, by omega⟩ : Fin (2 * N)) ≠ ⟨2 * a0.val + 1, by omega⟩ := by
          intro h; have := Fin.mk.inj h; omega
        rw [hmul, Equiv.Perm.sign_mul, Units.val_mul, Equiv.Perm.sign_swap hne_adj]
        simp
  rw [hdecomp, Equiv.Perm.sign_mul, Units.val_mul, hsign_block π]
  simp only [Units.val_one, one_mul]
  exact hsign_flip Finset.univ flip (by simp)

lemma ct_sympEval_alternant {N n : ℕ} (nu : Partition (2 * n))
    (hlen : nu.parts.length ≤ 2 * N) :
    ct (sympEval N (alternant (2 * N) nu) * ∏ a : Fin N, - torusSin a 1) =
      if nu ∈ Rc_set (2 * N) n then (2 ^ N * N.factorial : ℤ) else 0 := by
  unfold alternant
  rw [map_sum, Finset.sum_mul, ct_sum]
  set b := betaExp (2 * N) nu
  have hterm :
      ∀ σ : Equiv.Perm (Fin (2 * N)),
        ct (sympEval N ((Equiv.Perm.sign σ : ℤ) • lmonom (fun i => b (σ i)) 1) *
            ∏ a : Fin N, - torusSin a 1) =
          (Equiv.Perm.sign σ : ℤ) *
            ∏ a : Fin N,
              (if b (σ ⟨2 * a.val, by omega⟩) - b (σ ⟨2 * a.val + 1, by omega⟩) = 1 then (1 : ℤ)
               else if b (σ ⟨2 * a.val, by omega⟩) - b (σ ⟨2 * a.val + 1, by omega⟩) = -1 then -1
               else 0) := by
    intro σ
    rw [zsmul_eq_mul, map_mul, map_intCast, mul_assoc, sympEval_lmonom]
    have hct_int :
        ∀ (c : ℤ) (P : LPoly N), ct ((c : LPoly N) * P) = c * ct P := by
      intro c P
      rw [← zsmul_eq_mul]
      rfl
    rw [hct_int, ct_lmonom_mul_prod_neg_torusSin]
    rfl
  simp_rw [hterm]
  split_ifs with hmem
  · have hpaired := (mem_Rc_set_iff_paired N n nu).mp hmem
    have hb_pair : ∀ k : Fin N,
        b ⟨2 * k.val, by omega⟩ - b ⟨2 * k.val + 1, by omega⟩ = 1 := by
      intro k
      have hk := hpaired.2 k.val k.isLt
      dsimp [b, betaExp]
      have hk_lt := k.isLt
      have h1 : 2 * N - 1 - 2 * k.val = (2 * N - 1 - (2 * k.val + 1)) + 1 := by omega
      rw [hk, h1]
      push_cast
      ring
    let W : Finset (Equiv.Perm (Fin (2 * N))) :=
      (Finset.univ : Finset (Equiv.Perm (Fin N) × (Fin N → Bool))).image
        (fun p => wreathPerm p.1 p.2)
    have hW_inj : Function.Injective
        (fun p : Equiv.Perm (Fin N) × (Fin N → Bool) => wreathPerm p.1 p.2) := by
      rintro ⟨π1, f1⟩ ⟨π2, f2⟩ heq
      have hπ : π1 = π2 := by
        apply Equiv.ext
        intro a
        have h0 : (wreathPerm π1 f1 ⟨2 * a.val, by omega⟩).val / 2 =
            (wreathPerm π2 f2 ⟨2 * a.val, by omega⟩).val / 2 :=
          congrArg (fun σ : Equiv.Perm (Fin (2 * N)) => (σ ⟨2 * a.val, by omega⟩).val / 2) heq
        rw [wreathPerm_even, wreathPerm_even] at h0
        cases h1 : f1 a <;> cases h2 : f2 a <;>
          simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk] at h0 <;>
          exact Fin.ext (by omega)
      subst hπ
      have hf : f1 = f2 := by
        ext a
        have h0 : (wreathPerm π1 f1 ⟨2 * a.val, by omega⟩).val % 2 =
            (wreathPerm π1 f2 ⟨2 * a.val, by omega⟩).val % 2 :=
          congrArg (fun σ : Equiv.Perm (Fin (2 * N)) => (σ ⟨2 * a.val, by omega⟩).val % 2) heq
        rw [wreathPerm_even, wreathPerm_even] at h0
        cases h1 : f1 a <;> cases h2 : f2 a
        · rfl
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk] at h0; omega
        · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, Fin.val_mk] at h0; omega
        · rfl
      subst hf
      rfl
    rw [← Finset.sum_subset (Finset.subset_univ W)]
    · rw [Finset.sum_image (fun p1 _ p2 _ h => hW_inj h)]
      have hconst :
          ∀ p : Equiv.Perm (Fin N) × (Fin N → Bool),
            (Equiv.Perm.sign (wreathPerm p.1 p.2) : ℤ) *
              (∏ a : Fin N,
                if b (wreathPerm p.1 p.2 ⟨2 * a.val, by omega⟩) -
                    b (wreathPerm p.1 p.2 ⟨2 * a.val + 1, by omega⟩) = 1 then (1 : ℤ)
                else if b (wreathPerm p.1 p.2 ⟨2 * a.val, by omega⟩) -
                    b (wreathPerm p.1 p.2 ⟨2 * a.val + 1, by omega⟩) = -1 then -1
                else 0) = 1 := by
        rintro ⟨π, flip⟩
        rw [sign_wreathPerm, ← Finset.prod_mul_distrib]
        apply Finset.prod_eq_one
        intro a _
        rw [wreathPerm_even, wreathPerm_odd]
        have hbp := hb_pair (π a)
        cases hfa : flip a
        · simp only [hfa, Bool.false_eq_true, ↓reduceIte]
          rw [hbp]
          norm_num
        · simp only [hfa, ↓reduceIte]
          have hneg : b ⟨2 * (π a).val + 1, by omega⟩ - b ⟨2 * (π a).val, by omega⟩ = -1 := by
            omega
          rw [hneg]
          norm_num
      simp_rw [hconst]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_perm, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool]
      ring
    · intro σ _ hnotW
      by_contra hnonzero
      have hall : ∀ a : Fin N,
          b (σ ⟨2 * a.val, by omega⟩) - b (σ ⟨2 * a.val + 1, by omega⟩) = 1 ∨
            b (σ ⟨2 * a.val, by omega⟩) - b (σ ⟨2 * a.val + 1, by omega⟩) = -1 := by
        intro a
        by_contra hna
        push Not at hna
        apply hnonzero
        have hza :
            (if b (σ ⟨2 * a.val, by omega⟩) - b (σ ⟨2 * a.val + 1, by omega⟩) = 1 then (1 : ℤ)
             else if b (σ ⟨2 * a.val, by omega⟩) - b (σ ⟨2 * a.val + 1, by omega⟩) = -1 then -1
             else 0) = 0 := by simp [hna.1, hna.2]
        rw [Finset.prod_eq_zero (Finset.mem_univ a) hza, mul_zero]
      have hadj : ∀ a : Fin N,
          (σ ⟨2 * a.val, by omega⟩).val + 1 = (σ ⟨2 * a.val + 1, by omega⟩).val ∨
            (σ ⟨2 * a.val + 1, by omega⟩).val + 1 = (σ ⟨2 * a.val, by omega⟩).val := by
        intro a
        rcases adjacent_of_abs_beta_diff_one nu (hall a) with ⟨h1, _⟩ | ⟨h2, _⟩
        · exact Or.inl h1
        · exact Or.inr h2
      have hblocks := adjacent_pairing_blocks σ hadj
      have hsame_div : ∀ a : Fin N,
          (σ ⟨2 * a.val, by omega⟩).val / 2 = (σ ⟨2 * a.val + 1, by omega⟩).val / 2 := by
        intro a
        let k := (σ ⟨2 * a.val, by omega⟩).val / 2
        have hk : k < N := by have := (σ ⟨2 * a.val, by omega⟩).isLt; omega
        obtain ⟨a', ha'⟩ := hblocks k hk
        by_cases hmod : (σ ⟨2 * a.val, by omega⟩).val % 2 = 0
        · have heq0 : σ ⟨2 * a.val, by omega⟩ = ⟨2 * k, by omega⟩ := Fin.ext (by dsimp [k]; omega)
          rcases ha' with ⟨hg0, hg1⟩ | ⟨hg1, _⟩
          · have haa' : a = a' := by
              have hv := Fin.mk.inj (σ.injective (heq0.trans hg0.symm))
              exact Fin.ext (by omega)
            subst haa'
            rw [heq0, hg1]; dsimp; omega
          · exfalso
            have hv := Fin.mk.inj (σ.injective (heq0.trans hg1.symm))
            omega
        · have heq1 : σ ⟨2 * a.val, by omega⟩ = ⟨2 * k + 1, by omega⟩ :=
            Fin.ext (by dsimp [k]; omega)
          rcases ha' with ⟨_, hg1⟩ | ⟨hg1, hg0⟩
          · exfalso
            have hv := Fin.mk.inj (σ.injective (heq1.trans hg1.symm))
            omega
          · have haa' : a = a' := by
              have hv := Fin.mk.inj (σ.injective (heq1.trans hg0.symm))
              exact Fin.ext (by omega)
            subst haa'
            rw [heq1, hg1]; dsimp; omega
      let π_fun : Fin N → Fin N := fun a =>
        ⟨(σ ⟨2 * a.val, by omega⟩).val / 2, by have := (σ ⟨2 * a.val, by omega⟩).isLt; omega⟩
      have hπ_inj : Function.Injective π_fun := by
        intro a1 a2 heq
        have hdiv : (σ ⟨2 * a1.val, by omega⟩).val / 2 = (σ ⟨2 * a2.val, by omega⟩).val / 2 :=
          Fin.mk.inj heq
        by_cases hmod :
            (σ ⟨2 * a1.val, by omega⟩).val % 2 = (σ ⟨2 * a2.val, by omega⟩).val % 2
        · have hfeq : σ ⟨2 * a1.val, by omega⟩ = σ ⟨2 * a2.val, by omega⟩ := Fin.ext (by omega)
          have hv := Fin.mk.inj (σ.injective hfeq)
          exact Fin.ext (by omega)
        · have hdiv2 := hsame_div a2
          have hadj2 := hadj a2
          have hfeq : σ ⟨2 * a1.val, by omega⟩ = σ ⟨2 * a2.val + 1, by omega⟩ := Fin.ext (by omega)
          have hv := Fin.mk.inj (σ.injective hfeq)
          omega
      let π : Equiv.Perm (Fin N) := Equiv.ofBijective π_fun (Finite.injective_iff_bijective.mp hπ_inj)
      let flip : Fin N → Bool := fun a => decide ((σ ⟨2 * a.val, by omega⟩).val % 2 = 1)
      apply hnotW
      rw [Finset.mem_image]
      refine ⟨(π, flip), Finset.mem_univ _, ?_⟩
      apply Equiv.ext
      intro i
      obtain ⟨⟨a, bit⟩, rfl⟩ := (pairEquiv N).surjective i
      have hπa : (π a).val = (σ ⟨2 * a.val, by omega⟩).val / 2 := rfl
      have hsd := hsame_div a
      have hadja := hadj a
      cases bit
      · have hp0 : pairEquiv N (a, false) = ⟨2 * a.val, by omega⟩ := rfl
        rw [hp0, wreathPerm_even]
        by_cases hodd : (σ ⟨2 * a.val, by omega⟩).val % 2 = 1
        · simp only [flip, hodd, decide_true, ↓reduceIte]
          exact Fin.ext (by dsimp; omega)
        · simp only [flip, hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact Fin.ext (by dsimp; omega)
      · have hp1 : pairEquiv N (a, true) = ⟨2 * a.val + 1, by omega⟩ := rfl
        rw [hp1, wreathPerm_odd]
        by_cases hodd : (σ ⟨2 * a.val, by omega⟩).val % 2 = 1
        · simp only [flip, hodd, decide_true, ↓reduceIte]
          exact Fin.ext (by dsimp; omega)
        · simp only [flip, hodd, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact Fin.ext (by dsimp; omega)
  · apply Finset.sum_eq_zero
    intro σ _
    by_contra hnonzero
    have hall : ∀ a : Fin N,
        b (σ ⟨2 * a.val, by omega⟩) - b (σ ⟨2 * a.val + 1, by omega⟩) = 1 ∨
          b (σ ⟨2 * a.val, by omega⟩) - b (σ ⟨2 * a.val + 1, by omega⟩) = -1 := by
      intro a
      by_contra hna
      push Not at hna
      apply hnonzero
      have hza :
          (if b (σ ⟨2 * a.val, by omega⟩) - b (σ ⟨2 * a.val + 1, by omega⟩) = 1 then (1 : ℤ)
           else if b (σ ⟨2 * a.val, by omega⟩) - b (σ ⟨2 * a.val + 1, by omega⟩) = -1 then -1
           else 0) = 0 := by simp [hna.1, hna.2]
      rw [Finset.prod_eq_zero (Finset.mem_univ a) hza, mul_zero]
    have hadj : ∀ a : Fin N,
        (σ ⟨2 * a.val, by omega⟩).val + 1 = (σ ⟨2 * a.val + 1, by omega⟩).val ∨
          (σ ⟨2 * a.val + 1, by omega⟩).val + 1 = (σ ⟨2 * a.val, by omega⟩).val := by
      intro a
      rcases adjacent_of_abs_beta_diff_one nu (hall a) with ⟨h1, _⟩ | ⟨h2, _⟩
      · exact Or.inl h1
      · exact Or.inr h2
    have hblocks := adjacent_pairing_blocks σ hadj
    apply hmem
    rw [mem_Rc_set_iff_paired]
    refine ⟨hlen, fun k hk => ?_⟩
    obtain ⟨a, ha⟩ := hblocks k hk
    have hdiff1 : b ⟨2 * k, by omega⟩ - b ⟨2 * k + 1, by omega⟩ = 1 := by
      rcases ha with ⟨hg0, hg1⟩ | ⟨hg1, hg0⟩
      · rcases adjacent_of_abs_beta_diff_one nu (hall a) with ⟨_, hd⟩ | ⟨hbad, _⟩
        · simpa [hg0, hg1] using hd
        · rw [hg0, hg1] at hbad; dsimp at hbad; omega
      · rcases adjacent_of_abs_beta_diff_one nu (hall a) with ⟨hbad, _⟩ | ⟨_, hd⟩
        · rw [hg0, hg1] at hbad; dsimp at hbad; omega
        · simpa [hg0, hg1] using hd
    dsimp [b, betaExp] at hdiff1
    have h1 : 2 * N - 1 - 2 * k = (2 * N - 1 - (2 * k + 1)) + 1 := by omega
    rw [h1] at hdiff1
    omega

lemma two_pow_mul_map_prod {m : ℕ} (g : ℕ → LPoly m) :
    ∀ L : List ℕ,
      (2 : LPoly m) ^ L.length * (L.map g).prod = (L.map (fun k => 2 * g k)).prod
  | [] => by simp
  | k :: tl => by
    simp only [List.length_cons, pow_succ', List.map_cons, List.prod_cons]
    rw [← two_pow_mul_map_prod g tl]
    ring

/-- **Theorem 1A (Symplectic Weyl Constant-Term Formula)**:
For every `N ≥ 0` and every partition `λ ⊢ n`,
`(2^N · N!) · amdeberhanRHS N λ = ct [ Δ_{C_N}(v) · ∏_{k ∈ λ} (τ_k(v)^2 + τ_{2k}(v)) ]`. -/
theorem amdeberhanRHS_eq_symplectic_ct (N : ℕ) {n : ℕ} (lam : Partition n) :
    ((2 ^ N * N.factorial : ℕ) : ℤ) * amdeberhanRHS N lam =
      ct (symplecticKernel N * (lam.parts.map (symplecticFactor N)).prod) := by
  have hswap :
      amdeberhanRHS N lam =
        ∑ nu ∈ Rc_set (2 * N) n, ((Ev lam).map (fun tl => chi nu tl)).sum := by
    unfold amdeberhanRHS
    induction (Ev lam) using Multiset.induction_on with
    | empty => simp
    | cons tl s ih => simp [ih, Finset.sum_add_distrib]
  rw [hswap]
  set F : LPoly (2 * N) := (lam.parts.map (fun k => 2 * h2Power (2 * N) k)).prod
  have hF_eq : F = (2 : LPoly (2 * N)) ^ lam.parts.length * (lam.parts.map (h2Power (2 * N))).prod :=
    (two_pow_mul_map_prod (h2Power (2 * N)) lam.parts).symm
  have hF_sym : IsSymmPoly (2 * N) F := by
    dsimp [F]
    apply isSymmPoly_listProd
    intro P hP
    rw [List.mem_map] at hP
    rcases hP with ⟨k, _, rfl⟩
    intro σ
    rw [map_mul, map_ofNat, isSymmPoly_h2Power]
  have hF_hom : IsHomogNonneg (2 * N) (2 * n) F := by
    rw [← lam.sum_eq]
    dsimp [F]
    apply isHomogNonneg_map_prod
    intro k
    rw [two_mul (h2Power (2 * N) k)]
    exact isHomogNonneg_add (isHomogNonneg_h2Power (2 * N) k) (isHomogNonneg_h2Power (2 * N) k)
  have hweyl := vdmPoly_mul_symm_eq_sum_alternant F hF_sym hF_hom
  have heval := congrArg (fun P => ct (sympEval N P * ∏ a : Fin N, - torusSin a 1)) hweyl
  have hlhs_eval :
      ct (sympEval N (vdmPoly (2 * N) * F) * ∏ a : Fin N, - torusSin a 1) =
        ct (symplecticKernel N * (lam.parts.map (symplecticFactor N)).prod) := by
    rw [map_mul, mul_right_comm, sympEval_vdmPoly_mul_neg_torusSin]
    congr 2
    dsimp [F]
    have hmap_list : ∀ L : List ℕ,
        sympEval N ((L.map (fun k => 2 * h2Power (2 * N) k)).prod) =
          (L.map (symplecticFactor N)).prod := by
      intro L
      induction L with
      | nil => simp
      | cons k tl ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
          map_mul, sympEval_two_mul_h2Power, ih]
    exact hmap_list lam.parts
  rw [hlhs_eval] at heval
  rw [heval, map_sum, Finset.sum_mul, ct_sum]
  have hct_int : ∀ (c : ℤ) (P : LPoly N), ct ((c : LPoly N) * P) = c * ct P := by
    intro c P; rw [← zsmul_eq_mul]; rfl
  have hrhs_eval :
      (∑ nu ∈ (Finset.univ : Finset (Partition (2 * n))).filter
          (fun nu => nu.parts.length ≤ 2 * N),
        ct (sympEval N (ct (invPartMonom (2 * N) nu * vdmRatio (2 * N) * F) •
          alternant (2 * N) nu) * ∏ a : Fin N, - torusSin a 1)) =
        ∑ nu ∈ Rc_set (2 * N) n,
          ((2 ^ N * N.factorial : ℕ) : ℤ) * ((Ev lam).map (fun tl => chi nu tl)).sum := by
    have hsub : Rc_set (2 * N) n ⊆
        (Finset.univ : Finset (Partition (2 * n))).filter (fun nu => nu.parts.length ≤ 2 * N) := by
      intro nu hnu
      simp only [Rc_set, Finset.mem_filter] at hnu ⊢
      exact ⟨hnu.1, hnu.2.1⟩
    rw [← Finset.sum_subset hsub]
    · apply Finset.sum_congr rfl
      intro nu hnu
      have hlen : nu.parts.length ≤ 2 * N := (Finset.mem_filter.mp (hsub hnu)).2
      rw [zsmul_eq_mul, map_mul, map_intCast, mul_assoc, hct_int,
        ct_sympEval_alternant nu hlen]
      simp only [hnu, ↓reduceIte]
      have hpull :
          ct (invPartMonom (2 * N) nu * vdmRatio (2 * N) * F) =
            ((Ev lam).map (fun tl => chi nu tl)).sum := by
        rw [hF_eq, sum_Ev_unsigned_chi_eq_ct lam nu hlen]
        have h2 :
            invPartMonom (2 * N) nu * vdmRatio (2 * N) *
              ((2 : LPoly (2 * N)) ^ lam.parts.length *
                (lam.parts.map (h2Power (2 * N))).prod) =
            (2 ^ lam.parts.length : ℤ) •
              (invPartMonom (2 * N) nu * vdmRatio (2 * N) *
                (lam.parts.map (h2Power (2 * N))).prod) := by
          rw [zsmul_eq_mul]; push_cast; ring
        rw [h2]; rfl
      rw [hpull]
      push_cast
      ring
    · intro nu hnu hnotRc
      rw [Finset.mem_filter] at hnu
      rw [zsmul_eq_mul, map_mul, map_intCast, mul_assoc, hct_int,
        ct_sympEval_alternant nu hnu.2]
      simp only [hnotRc, ↓reduceIte, mul_zero]
  rw [hrhs_eval, ← Finset.mul_sum]

/-! ## 3. Orthogonal Specialization (`m = 2N + 1`, `O(2N + 1)`) and `amdeberhanLHS` -/

/-- Orthogonal exponent specialization `x₀ ↦ 1, x_{2a+1} ↦ u_a, x_{2a+2} ↦ u_a⁻¹`. -/
def orthExpHom (N : ℕ) : (Fin (2 * N + 1) → ℤ) →+ (Fin N → ℤ) where
  toFun e a := e ⟨2 * a.val + 1, by omega⟩ - e ⟨2 * a.val + 2, by omega⟩
  map_zero' := by ext a; simp
  map_add' e1 e2 := by ext a; simp; ring

/-- Positive orthogonal specialization `x₀ ↦ +1, x_{2a+1} ↦ u_a, x_{2a+2} ↦ u_a⁻¹`. -/
def orthEvalPos (N : ℕ) : LPoly (2 * N + 1) →+* LPoly N :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (orthExpHom N)

/-- Negative orthogonal specialization `x₀ ↦ -1, x_{2a+1} ↦ u_a, x_{2a+2} ↦ u_a⁻¹`. -/
def orthEvalNeg (N : ℕ) : LPoly (2 * N + 1) →+* LPoly N :=
  (orthEvalPos N).comp (twistPoly (fun i : Fin (2 * N + 1) => decide (i.val = 0)))

lemma orthEvalPos_lmonom {N : ℕ} (e : Fin (2 * N + 1) → ℤ) (c : ℤ) :
    orthEvalPos N (lmonom e c) = lmonom (orthExpHom N e) c := by
  unfold orthEvalPos lmonom
  simp

lemma orthEvalNeg_lmonom {N : ℕ} (e : Fin (2 * N + 1) → ℤ) (c : ℤ) :
    orthEvalNeg N (lmonom e c) =
      paritySign1 (e 0) • lmonom (orthExpHom N e) c := by
  have htw :
      twistPoly (fun i : Fin (2 * N + 1) => decide (i.val = 0)) (lmonom e c) =
        paritySign1 (e 0) • lmonom e c := by
    ext f
    rw [twistPoly_coeff]
    change twistSign (fun i : Fin (2 * N + 1) => decide (i.val = 0)) f *
        (Finsupp.single e c) f =
      paritySign1 (e 0) * (Finsupp.single e c) f
    simp only [Finsupp.single_apply]
    split_ifs with hf
    · rw [hf]
      congr 1
      unfold twistSign
      rw [Finset.prod_eq_single (0 : Fin (2 * N + 1))]
      · simp
      · intro i _ hi0
        have hne : i.val ≠ 0 := fun h => hi0 (Fin.ext h)
        simp [hne]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ 0))
    · rw [mul_zero, mul_zero]
  unfold orthEvalNeg
  rw [RingHom.comp_apply, htw, zsmul_eq_mul, map_mul, map_intCast,
    orthEvalPos_lmonom, ← zsmul_eq_mul]

lemma orthEvalPos_lvar_zero {N : ℕ} (d : ℤ) :
    orthEvalPos N (lvar (0 : Fin (2 * N + 1)) d) = 1 := by
  unfold lvar
  change orthEvalPos N (lmonom (Pi.single 0 d) 1) = 1
  rw [orthEvalPos_lmonom]
  have h0 : orthExpHom N (Pi.single 0 d) = 0 := by
    ext a
    simp only [orthExpHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have h1 : (⟨2 * a.val + 1, by omega⟩ : Fin (2 * N + 1)) ≠ 0 :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have h2 : (⟨2 * a.val + 2, by omega⟩ : Fin (2 * N + 1)) ≠ 0 :=
      Fin.ne_of_val_ne (by dsimp; omega)
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, sub_zero]
    rfl
  rw [h0]
  rfl

lemma orthEvalPos_lvar_odd {N : ℕ} (a : Fin N) (d : ℤ) :
    orthEvalPos N (lvar ⟨2 * a.val + 1, by omega⟩ d) = lvar a d := by
  unfold lvar
  change orthEvalPos N (lmonom (Pi.single ⟨2 * a.val + 1, by omega⟩ d) 1) =
    lmonom (Pi.single a d) 1
  rw [orthEvalPos_lmonom]
  congr 1
  ext b
  simp only [orthExpHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  by_cases hba : b = a
  · subst hba
    have hne : (⟨2 * b.val + 2, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * b.val + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp [hne]
  · have hb_ne_a : b.val ≠ a.val := fun h => hba (Fin.ext h)
    have h1 : (⟨2 * b.val + 1, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * a.val + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have h2 : (⟨2 * b.val + 2, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * a.val + 1, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne hba, sub_zero]

lemma orthEvalPos_lvar_even_succ {N : ℕ} (a : Fin N) (d : ℤ) :
    orthEvalPos N (lvar ⟨2 * a.val + 2, by omega⟩ d) = lvar a (-d) := by
  unfold lvar
  change orthEvalPos N (lmonom (Pi.single ⟨2 * a.val + 2, by omega⟩ d) 1) =
    lmonom (Pi.single a (-d)) 1
  rw [orthEvalPos_lmonom]
  congr 1
  ext b
  simp only [orthExpHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  by_cases hba : b = a
  · subst hba
    have hne : (⟨2 * b.val + 1, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * b.val + 2, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    simp [hne]
  · have hb_ne_a : b.val ≠ a.val := fun h => hba (Fin.ext h)
    have h1 : (⟨2 * b.val + 1, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * a.val + 2, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    have h2 : (⟨2 * b.val + 2, by omega⟩ : Fin (2 * N + 1)) ≠ ⟨2 * a.val + 2, by omega⟩ :=
      Fin.ne_of_val_ne (by dsimp; omega)
    rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, Pi.single_eq_of_ne hba, sub_zero]

lemma orthEvalPos_pSumSingle (N r : ℕ) :
    orthEvalPos N (pSumSingle (2 * N + 1) r) = 1 + tauPower N r := by
  unfold pSumSingle tauPower torusCos
  have hsplit :
      (∑ i : Fin (2 * N + 1), lvar i (r : ℤ)) =
        lvar 0 (r : ℤ) + ∑ j : Fin (2 * N), lvar j.succ (r : ℤ) :=
    Fin.sum_univ_succ _
  rw [hsplit, map_add, orthEvalPos_lvar_zero, map_sum, ← (pairEquiv N).sum_comp,
    Fintype.sum_prod_type]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_bool]
  have hs0 : (pairEquiv N (a, false)).succ = ⟨2 * a.val + 1, by omega⟩ := rfl
  have hs1 : (pairEquiv N (a, true)).succ = ⟨2 * a.val + 2, by omega⟩ := rfl
  rw [hs0, hs1, orthEvalPos_lvar_odd, orthEvalPos_lvar_even_succ, add_comm]

lemma orthEvalPos_two_mul_e2Power (N k : ℕ) :
    orthEvalPos N (2 * e2Power (2 * N + 1) k) = orthogonalFactor N k := by
  rw [← pSumSingle_sq_sub, map_sub, map_mul, orthEvalPos_pSumSingle, orthEvalPos_pSumSingle]
  unfold orthogonalFactor
  ring

lemma orthEvalPos_vdmPoly (N : ℕ) :
    orthEvalPos N (vdmPoly (2 * N + 1)) =
      (∏ a : Fin N, torusSin a 1) * orthogonalKernel N := by
  unfold vdmPoly orthogonalKernel
  rw [map_prod]
  let S := (Finset.univ : Finset (Fin (2 * N + 1) × Fin (2 * N + 1))).filter (fun p => p.1 < p.2)
  let S0 := S.filter (fun p => p.1 = 0)
  let S_pos := S.filter (fun p => p.1 ≠ 0)
  have hunion : S = S0 ∪ S_pos := by
    ext p
    simp only [S, S0, S_pos, Finset.mem_union, Finset.mem_filter]
    by_cases hp : p.1 = 0 <;> simp [hp]
  have hdisj : Disjoint S0 S_pos := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  change (∏ x ∈ S, orthEvalPos N (lvar x.1 1 - lvar x.2 1)) = _
  rw [hunion, Finset.prod_union hdisj]
  have hS0 :
      (∏ x ∈ S0, orthEvalPos N (lvar x.1 1 - lvar x.2 1)) =
        ∏ a : Fin N, ((2 : LPoly N) - torusCos a 1) := by
    have h1 :
        (∏ x ∈ S0, orthEvalPos N (lvar x.1 1 - lvar x.2 1)) =
          ∏ j : Fin (2 * N), orthEvalPos N (lvar 0 1 - lvar j.succ 1) := by
      symm
      refine Finset.prod_bij (fun j _ => (0, j.succ)) ?_ ?_ ?_ ?_
      · intro j _
        simp [S0, S, Fin.succ_pos]
      · intro j1 _ j2 _ h
        exact Fin.succ_inj.mp (Prod.mk.inj h).2
      · intro p hp
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp2_ne : p.2 ≠ 0 := by rw [← hp.2]; exact ne_of_gt hp.1
        refine ⟨p.2.pred hp2_ne, Finset.mem_univ _, ?_⟩
        exact Prod.ext hp.2.symm (Fin.succ_pred p.2 hp2_ne)
      · intro _ _; rfl
    rw [h1, ← (pairEquiv N).prod_comp, Fintype.prod_prod_type]
    apply Finset.prod_congr rfl
    intro a _
    rw [Fintype.prod_bool]
    have hs0 : (pairEquiv N (a, false)).succ = ⟨2 * a.val + 1, by omega⟩ := rfl
    have hs1 : (pairEquiv N (a, true)).succ = ⟨2 * a.val + 2, by omega⟩ := rfl
    rw [hs0, hs1]
    simp only [map_sub, orthEvalPos_lvar_zero, orthEvalPos_lvar_odd, orthEvalPos_lvar_even_succ]
    unfold torusCos
    have hinv : lvar a 1 * lvar a (-1) = 1 := lvar_mul_inv a 1
    calc
      (1 - lvar a (-1)) * (1 - lvar a 1)
        = 1 - (lvar a 1 + lvar a (-1)) + lvar a 1 * lvar a (-1) := by ring
      _ = 2 - (lvar a 1 + lvar a (-1)) := by rw [hinv]; ring
  have hS_pos :
      (∏ x ∈ S_pos, orthEvalPos N (lvar x.1 1 - lvar x.2 1)) =
        (∏ a : Fin N, torusSin a 1) * weylCrossKernel N := by
    have hbridge :
        (∏ x ∈ S_pos, orthEvalPos N (lvar x.1 1 - lvar x.2 1)) =
          sympEval N (vdmPoly (2 * N)) := by
      unfold vdmPoly
      rw [map_prod]
      symm
      refine Finset.prod_bij (fun q _ => (q.1.succ, q.2.succ)) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq
        simp only [S_pos, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.succ_lt_succ_iff.mpr hq.2, Fin.succ_ne_zero q.1⟩
      · intro q1 _ q2 _ h
        rcases q1 with ⟨a1, b1⟩
        rcases q2 with ⟨a2, b2⟩
        simp only [Prod.mk.injEq, Fin.succ_inj] at h
        exact Prod.ext h.1 h.2
      · intro p hp
        simp only [S_pos, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        rcases hp with ⟨hp_lt, hp1_ne⟩
        have hp2_ne : p.2 ≠ 0 := fun h => by
          rw [h] at hp_lt
          exact (Fin.not_lt_zero p.1) hp_lt
        refine ⟨(p.1.pred hp1_ne, p.2.pred hp2_ne), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          apply Fin.succ_lt_succ_iff.mp
          rw [Fin.succ_pred p.1 hp1_ne, Fin.succ_pred p.2 hp2_ne]
          exact hp_lt
        · exact Prod.ext (Fin.succ_pred p.1 hp1_ne) (Fin.succ_pred p.2 hp2_ne)
      · intro q _
        simp only [map_sub]
        have hvar : ∀ j : Fin (2 * N),
            sympEval N (lvar j 1) = orthEvalPos N (lvar j.succ 1) := by
          intro j
          obtain ⟨⟨a, bit⟩, rfl⟩ := (pairEquiv N).surjective j
          cases bit
          · have hp0 : pairEquiv N (a, false) = ⟨2 * a.val, by omega⟩ := rfl
            have hs0 : (pairEquiv N (a, false)).succ = ⟨2 * a.val + 1, by omega⟩ := rfl
            rw [hs0, hp0, orthEvalPos_lvar_odd, sympEval_lvar_even]
          · have hp1 : pairEquiv N (a, true) = ⟨2 * a.val + 1, by omega⟩ := rfl
            have hs1 : (pairEquiv N (a, true)).succ = ⟨2 * a.val + 2, by omega⟩ := rfl
            rw [hs1, hp1, orthEvalPos_lvar_even_succ, sympEval_lvar_odd]
        rw [hvar q.1, hvar q.2]
    rw [hbridge]
    apply prod_torusSin_mul_cancel
    have h1 := sympEval_vdmPoly_mul_neg_torusSin N
    unfold symplecticKernel at h1
    have hneg_prod :
        (∏ a : Fin N, - torusSin a 1) = (-1 : LPoly N) ^ N * ∏ a : Fin N, torusSin a 1 := by
      have hconst : (-1 : LPoly N) ^ N = ∏ _a : Fin N, (-1 : LPoly N) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hconst, ← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl; intro _ _; ring
    have hsq_prod :
        (∏ a : Fin N, ((2 : LPoly N) - torusCos a 2)) =
          (-1 : LPoly N) ^ N * (∏ a : Fin N, torusSin a 1) * (∏ a : Fin N, torusSin a 1) := by
      calc
        (∏ a : Fin N, ((2 : LPoly N) - torusCos a 2))
          = ∏ a : Fin N, (-1 : LPoly N) * torusSin a 1 * torusSin a 1 := by
              apply Finset.prod_congr rfl
              intro a _
              rw [two_sub_torusCos_two]
              ring
        _ = (-1 : LPoly N) ^ N * (∏ a : Fin N, torusSin a 1) * (∏ a : Fin N, torusSin a 1) := by
              rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
                Finset.card_univ, Fintype.card_fin]
    have hneg_inv : (-1 : LPoly N) ^ N * (-1 : LPoly N) ^ N = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (∏ a : Fin N, torusSin a 1) * sympEval N (vdmPoly (2 * N))
        = (-1 : LPoly N) ^ N * (sympEval N (vdmPoly (2 * N)) *
            ((-1 : LPoly N) ^ N * ∏ a : Fin N, torusSin a 1)) := by
            calc
              (∏ a : Fin N, torusSin a 1) * sympEval N (vdmPoly (2 * N))
                = ((-1 : LPoly N) ^ N * (-1 : LPoly N) ^ N) *
                    ((∏ a : Fin N, torusSin a 1) * sympEval N (vdmPoly (2 * N))) := by
                    rw [hneg_inv, one_mul]
              _ = (-1 : LPoly N) ^ N * (sympEval N (vdmPoly (2 * N)) *
                    ((-1 : LPoly N) ^ N * ∏ a : Fin N, torusSin a 1)) := by ring
      _ = (-1 : LPoly N) ^ N *
            ((∏ a : Fin N, ((2 : LPoly N) - torusCos a 2)) * weylCrossKernel N) := by
            rw [← hneg_prod, h1]
      _ = (∏ a : Fin N, torusSin a 1) * ((∏ a : Fin N, torusSin a 1) * weylCrossKernel N) := by
            rw [hsq_prod]
            calc
              (-1 : LPoly N) ^ N *
                  ((-1 : LPoly N) ^ N * (∏ a : Fin N, torusSin a 1) *
                    (∏ a : Fin N, torusSin a 1) * weylCrossKernel N)
                = ((-1 : LPoly N) ^ N * (-1 : LPoly N) ^ N) *
                    ((∏ a : Fin N, torusSin a 1) *
                      ((∏ a : Fin N, torusSin a 1) * weylCrossKernel N)) := by ring
              _ = (∏ a : Fin N, torusSin a 1) *
                    ((∏ a : Fin N, torusSin a 1) * weylCrossKernel N) := by rw [hneg_inv, one_mul]
  rw [hS0, hS_pos]
  ring

/-- Relation between `orthEvalNeg N` and `orthEvalPos N` via global sign twist on `LPoly N` and
`LPoly (2N+1)`. -/
lemma orthEvalNeg_eq_twist_orthEvalPos_twist {N : ℕ} (P : LPoly (2 * N + 1)) :
    orthEvalNeg N P =
      twistPoly (fun _ : Fin N => true)
        (orthEvalPos N (twistPoly (fun _ : Fin (2 * N + 1) => true) P)) := by
  have hP_sum : P = ∑ e ∈ P.coeff.support, (P.coeff e) • lmonom e 1 := by
    ext f
    rw [sum_coeff_apply]
    by_cases hf : f ∈ P.coeff.support
    · rw [Finset.sum_eq_single f]
      · change P.coeff f = P.coeff f * (Finsupp.single f (1 : ℤ)) f
        simp
      · intro e _ hef
        change P.coeff e * (Finsupp.single e (1 : ℤ)) f = 0
        simp only [Finsupp.single_apply, hef.symm, ↓reduceIte, mul_zero]
      · intro hnot; exact False.elim (hnot hf)
    · rw [Finsupp.notMem_support_iff.mp hf, Finset.sum_eq_zero]
      intro e he
      have hef : e ≠ f := fun h => hf (h ▸ he)
      change P.coeff e * (Finsupp.single e (1 : ℤ)) f = 0
      simp only [Finsupp.single_apply, hef.symm, ↓reduceIte, mul_zero]
  have hmon : ∀ e : Fin (2 * N + 1) → ℤ,
      orthEvalNeg N (lmonom e 1) =
        twistPoly (fun _ : Fin N => true)
          (orthEvalPos N (twistPoly (fun _ : Fin (2 * N + 1) => true) (lmonom e 1))) := by
    intro e
    have htw_all :
        ∀ {m : ℕ} (f : Fin m → ℤ),
          twistPoly (fun _ : Fin m => true) (lmonom f 1) =
            twistSign (fun _ : Fin m => true) f • lmonom f 1 := by
      intro m f
      ext g
      rw [twistPoly_coeff]
      change twistSign (fun _ : Fin m => true) g * (Finsupp.single f (1 : ℤ)) g =
        twistSign (fun _ : Fin m => true) f * (Finsupp.single f (1 : ℤ)) g
      simp only [Finsupp.single_apply]
      split_ifs with hfg
      · rw [hfg]
      · rw [mul_zero, mul_zero]
    rw [orthEvalNeg_lmonom, htw_all, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast,
      orthEvalPos_lmonom, map_mul, map_intCast, htw_all, zsmul_eq_mul,
      ← mul_assoc, ← Int.cast_mul]
    congr 1
    congr 1
    unfold twistSign
    simp only [↓reduceIte]
    have hsplit :
        (∏ i : Fin (2 * N + 1), paritySign1 (e i)) =
          paritySign1 (e 0) * ∏ j : Fin (2 * N), paritySign1 (e j.succ) :=
      Fin.prod_univ_succ _
    rw [hsplit, mul_assoc]
    suffices h1 :
        (∏ j : Fin (2 * N), paritySign1 (e j.succ)) *
          (∏ i : Fin N, paritySign1 (orthExpHom N e i)) = 1 by
      rw [h1, mul_one]
    rw [← (pairEquiv N).prod_comp, Fintype.prod_prod_type, ← Finset.prod_mul_distrib]
    apply Finset.prod_eq_one
    intro a _
    rw [Fintype.prod_bool]
    have hs0 : (pairEquiv N (a, false)).succ = ⟨2 * a.val + 1, by omega⟩ := rfl
    have hs1 : (pairEquiv N (a, true)).succ = ⟨2 * a.val + 2, by omega⟩ := rfl
    rw [hs0, hs1]
    change paritySign1 (e ⟨2 * a.val + 2, by omega⟩) *
        paritySign1 (e ⟨2 * a.val + 1, by omega⟩) *
        paritySign1 (e ⟨2 * a.val + 1, by omega⟩ - e ⟨2 * a.val + 2, by omega⟩) = 1
    unfold paritySign1
    by_cases h1 : e ⟨2 * a.val + 1, by omega⟩ % 2 = 0 <;>
      by_cases h2 : e ⟨2 * a.val + 2, by omega⟩ % 2 = 0
    · have hd : (e ⟨2 * a.val + 1, by omega⟩ - e ⟨2 * a.val + 2, by omega⟩) % 2 = 0 := by omega
      simp [h1, h2, hd]
    · have hd : (e ⟨2 * a.val + 1, by omega⟩ - e ⟨2 * a.val + 2, by omega⟩) % 2 ≠ 0 := by omega
      simp [h1, h2, hd]
    · have hd : (e ⟨2 * a.val + 1, by omega⟩ - e ⟨2 * a.val + 2, by omega⟩) % 2 ≠ 0 := by omega
      simp [h1, h2, hd]
    · have hd : (e ⟨2 * a.val + 1, by omega⟩ - e ⟨2 * a.val + 2, by omega⟩) % 2 = 0 := by omega
      simp [h1, h2, hd]
  conv_lhs => rw [hP_sum]
  conv_rhs => rw [hP_sum]
  rw [map_sum, map_sum, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [zsmul_eq_mul, map_mul, map_intCast, map_mul, map_intCast, map_mul, map_intCast,
    map_mul, map_intCast, hmon e]

lemma twist_all_homog {m deg : ℕ} {P : LPoly m} (hP : IsHomogNonneg m deg P) :
    twistPoly (fun _ : Fin m => true) P = paritySign1 (deg : ℤ) • P := by
  ext e
  rw [twistPoly_coeff]
  change twistSign (fun _ : Fin m => true) e * P.coeff e = paritySign1 (deg : ℤ) * P.coeff e
  by_cases he : e ∈ P.coeff.support
  · have hsum := (hP e he).2
    congr 1
    rw [← hsum]
    unfold twistSign
    simp only [↓reduceIte]
    have hprod_sum : ∀ (s : Finset (Fin m)),
        (∏ i ∈ s, paritySign1 (e i)) = paritySign1 (∑ i ∈ s, e i) := by
      intro s
      classical
      induction s using Finset.induction_on with
      | empty => simp [paritySign1_zero]
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, paritySign1_add, ih]
    exact hprod_sum Finset.univ
  · have hz : P.coeff e = 0 := Finsupp.notMem_support_iff.mp he
    rw [hz, mul_zero, mul_zero]

/-! ### Univariate Chebyshev Quotient `chebU1` in `LPoly 1` -/

def chebU1Nat : ℕ → LPoly 1
  | 0 => 0
  | m + 1 => ∑ j ∈ Finset.range (m + 1), lvar 0 ((m : ℤ) - 2 * (j : ℤ))

def chebU1 (d : ℤ) : LPoly 1 :=
  if 0 ≤ d then chebU1Nat d.toNat else - chebU1Nat (-d).toNat

lemma torusSin1_mul_chebU1Nat : ∀ m : ℕ,
    torusSin (0 : Fin 1) 1 * chebU1Nat m = lvar 0 (m : ℤ) - lvar 0 (-(m : ℤ))
  | 0 => by simp [chebU1Nat]
  | m + 1 => by
    simp only [chebU1Nat, torusSin]
    rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∀ j : ℕ, lvar (0 : Fin 1) 1 * lvar 0 ((m : ℤ) - 2 * (j : ℤ)) =
        lvar 0 ((m : ℤ) + 1 - 2 * (j : ℤ)) := by
      intro j; rw [lvar_mul_same]; congr 1; ring
    have h2 : ∀ j : ℕ, lvar (0 : Fin 1) (-1) * lvar 0 ((m : ℤ) - 2 * (j : ℤ)) =
        lvar 0 ((m : ℤ) - 1 - 2 * (j : ℤ)) := by
      intro j; rw [lvar_mul_same]; congr 1; ring
    simp_rw [h1, h2]
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    have hcancel :
        (∑ k ∈ Finset.range m, lvar (0 : Fin 1) ((m : ℤ) + 1 - 2 * ((k + 1 : ℕ) : ℤ))) =
          ∑ j ∈ Finset.range m, lvar (0 : Fin 1) ((m : ℤ) - 1 - 2 * (j : ℤ)) := by
      apply Finset.sum_congr rfl
      intro k _
      congr 1
      push_cast
      ring
    rw [hcancel]
    have hend1 : ((m : ℤ) + 1 - 2 * ((0 : ℕ) : ℤ)) = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hend2 : ((m : ℤ) - 1 - 2 * (m : ℤ)) = -((m + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hend1, hend2]
    abel

lemma torusSin1_mul_chebU1 (d : ℤ) :
    torusSin (0 : Fin 1) 1 * chebU1 d = lvar 0 d - lvar 0 (-d) := by
  unfold chebU1
  split_ifs with hd
  · rw [torusSin1_mul_chebU1Nat, Int.toNat_of_nonneg hd]
  · rw [mul_neg, torusSin1_mul_chebU1Nat]
    have hneg : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega)
    rw [hneg, neg_neg]
    ring

lemma ct_chebU1Nat (m : ℕ) :
    ct (chebU1Nat m) = if m % 2 = 1 then 1 else 0 := by
  cases m with
  | zero => simp [chebU1Nat]
  | succ m' =>
    simp only [chebU1Nat, ct_sum, ct_lvar1]
    split_ifs with hmod
    · let j0 : ℕ := m' / 2
      have hj0_mem : j0 ∈ Finset.range (m' + 1) := Finset.mem_range.mpr (by dsimp [j0]; omega)
      rw [Finset.sum_eq_single j0]
      · have hz0 : (m' : ℤ) - 2 * (j0 : ℤ) = 0 := by dsimp [j0]; omega
        simp [hz0]
      · intro j _ hne
        have hnz : (m' : ℤ) - 2 * (j : ℤ) ≠ 0 := by dsimp [j0] at hne; omega
        simp [hnz]
      · intro hnot; exact False.elim (hnot hj0_mem)
    · apply Finset.sum_eq_zero
      intro j _
      have hnz : (m' : ℤ) - 2 * (j : ℤ) ≠ 0 := by omega
      simp [hnz]

lemma ct_chebU1 (d : ℤ) :
    ct (chebU1 d) = if d % 2 ≠ 0 then (if 0 < d then 1 else -1) else 0 := by
  unfold chebU1
  split_ifs with hd hodd hpos hodd hpos
  · rw [ct_chebU1Nat]
    have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
    have hmod : d.toNat % 2 = 1 := by omega
    simp [hmod]
  · exfalso; omega
  · rw [ct_chebU1Nat]
    have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd
    have hmod : d.toNat % 2 ≠ 1 := by omega
    simp [hmod]
  · exfalso; omega
  · rw [ct_neg, ct_chebU1Nat]
    have hcast : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega)
    have hmod : (-d).toNat % 2 = 1 := by omega
    simp [hmod]
  · rw [ct_neg, ct_chebU1Nat]
    have hcast : ((-d).toNat : ℤ) = -d := Int.toNat_of_nonneg (by omega)
    have hmod : (-d).toNat % 2 ≠ 1 := by omega
    simp [hmod]

/-! ### Pfaffian Parity Combinatorics on `Fin (2 * N + 1)` -/

def pfaffianZeroFactor {m : ℕ} (p : Fin m → Bool) (x : Fin m) : ℤ :=
  if p x then 2 else 0

def pfaffianPairFactor {m : ℕ} (p : Fin m → Bool) (x y : Fin m) : ℤ :=
  if p x ≠ p y then (if x < y then 1 else -1) else 0

def pfaffianTerm (N : ℕ) (p : Fin (2 * N + 1) → Bool)
    (σ : Equiv.Perm (Fin (2 * N + 1))) : ℤ :=
  (Equiv.Perm.sign σ : ℤ) * pfaffianZeroFactor p (σ 0) *
    ∏ a : Fin N,
      pfaffianPairFactor p (σ ⟨2 * a.val + 1, by omega⟩) (σ ⟨2 * a.val + 2, by omega⟩)

def pfaffianParitySum (N : ℕ) (p : Fin (2 * N + 1) → Bool) : ℤ :=
  ∑ σ : Equiv.Perm (Fin (2 * N + 1)), pfaffianTerm N p σ

lemma pfaffianParitySum_eq_zero_of_adj {N : ℕ} (p : Fin (2 * N + 1) → Bool)
    {k : ℕ} (hk : k + 1 < 2 * N + 1) (hp : p ⟨k, by omega⟩ = p ⟨k + 1, hk⟩) :
    pfaffianParitySum N p = 0 := by
  let u : Fin (2 * N + 1) := ⟨k, by omega⟩
  let v : Fin (2 * N + 1) := ⟨k + 1, hk⟩
  have huv : u < v := Nat.lt_succ_self k
  let τ : Equiv.Perm (Fin (2 * N + 1)) := Equiv.swap u v
  have hp_τ : ∀ x : Fin (2 * N + 1), p (τ x) = p x := by
    intro x
    dsimp [τ]
    by_cases hxu : x = u
    · rw [hxu, Equiv.swap_apply_left]; exact hp.symm
    · by_cases hxv : x = v
      · rw [hxv, Equiv.swap_apply_right]; exact hp
      · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
  have hpz_τ : ∀ x : Fin (2 * N + 1), pfaffianZeroFactor p (τ x) = pfaffianZeroFactor p x := by
    intro x; unfold pfaffianZeroFactor; rw [hp_τ]
  have hfactor_τ : ∀ x y : Fin (2 * N + 1),
      pfaffianPairFactor p (τ x) (τ y) = pfaffianPairFactor p x y := by
    intro x y
    unfold pfaffianPairFactor
    rw [hp_τ, hp_τ]
    split_ifs with hpxy hlt1 hlt2 hlt2
    · rfl
    · exfalso
      apply hlt2
      dsimp [τ] at hlt1
      by_cases hxu : x = u
      · have hyv : y ≠ v := fun hy => hpxy (by rw [hxu, hy]; exact hp)
        have hyu : y ≠ u := fun hy => hpxy (by rw [hxu, hy])
        rw [hxu, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyu hyv] at hlt1
        have : k + 1 < y.val := hlt1
        rw [hxu]; change k < y.val
        omega
      · by_cases hxv : x = v
        · have hyu : y ≠ u := fun hy => hpxy (by rw [hxv, hy]; exact hp.symm)
          have hyv : y ≠ v := fun hy => hpxy (by rw [hxv, hy])
          rw [hxv, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyu hyv] at hlt1
          have : k < y.val := hlt1
          have hy_ne1 : y.val ≠ k + 1 := fun h => hyv (Fin.ext h)
          rw [hxv]; change k + 1 < y.val
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv] at hlt1
          have hx_ne0 : x.val ≠ k := fun h => hxu (Fin.ext h)
          have hx_ne1 : x.val ≠ k + 1 := fun h => hxv (Fin.ext h)
          by_cases hyu : y = u
          · rw [hyu, Equiv.swap_apply_left] at hlt1
            have : x.val < k + 1 := hlt1
            rw [hyu]; change x.val < k; omega
          · by_cases hyv : y = v
            · rw [hyv, Equiv.swap_apply_right] at hlt1
              have : x.val < k := hlt1
              rw [hyv]; change x.val < k + 1; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv] at hlt1
              exact hlt1
    · exfalso
      apply hlt1
      have hlt2_val : x.val < y.val := hlt2
      dsimp [τ]
      by_cases hxu : x = u
      · have hyv : y ≠ v := fun hy => hpxy (by rw [hxu, hy]; exact hp)
        have hyu : y ≠ u := fun hy => hpxy (by rw [hxu, hy])
        rw [hxu, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hyu hyv]
        rw [hxu] at hlt2_val; dsimp [u] at hlt2_val
        have hy_ne1 : y.val ≠ k + 1 := fun h => hyv (Fin.ext h)
        change k + 1 < y.val; omega
      · by_cases hxv : x = v
        · have hyu : y ≠ u := fun hy => hpxy (by rw [hxv, hy]; exact hp.symm)
          have hyv : y ≠ v := fun hy => hpxy (by rw [hxv, hy])
          rw [hxv, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyu hyv]
          rw [hxv] at hlt2_val; dsimp [v] at hlt2_val
          change k < y.val; omega
        · rw [Equiv.swap_apply_of_ne_of_ne hxu hxv]
          have hx_ne0 : x.val ≠ k := fun h => hxu (Fin.ext h)
          have hx_ne1 : x.val ≠ k + 1 := fun h => hxv (Fin.ext h)
          by_cases hyu : y = u
          · rw [hyu, Equiv.swap_apply_left]
            rw [hyu] at hlt2_val; dsimp [u] at hlt2_val
            change x.val < k + 1; omega
          · by_cases hyv : y = v
            · rw [hyv, Equiv.swap_apply_right]
              rw [hyv] at hlt2_val; dsimp [v] at hlt2_val
              change x.val < k; omega
            · rw [Equiv.swap_apply_of_ne_of_ne hyu hyv]; exact hlt2
    · rfl
    · rfl
  have hneg : ∀ σ : Equiv.Perm (Fin (2 * N + 1)),
      pfaffianTerm N p (τ * σ) = - pfaffianTerm N p σ := by
    intro σ
    unfold pfaffianTerm
    rw [Equiv.Perm.sign_mul, Units.val_mul, Equiv.Perm.sign_swap (ne_of_lt huv)]
    simp_rw [Equiv.Perm.mul_apply, hpz_τ, hfactor_τ]
    simp only [Units.val_neg, Units.val_one]
    ring
  have hsum_eq :
      pfaffianParitySum N p = ∑ σ : Equiv.Perm (Fin (2 * N + 1)), pfaffianTerm N p (τ * σ) := by
    unfold pfaffianParitySum
    exact (Fintype.sum_equiv (Equiv.mulLeft τ) _ _ (fun _ => rfl)).symm
  have hsum_neg :
      (∑ σ : Equiv.Perm (Fin (2 * N + 1)), pfaffianTerm N p (τ * σ)) =
        - pfaffianParitySum N p := by
    simp_rw [hneg]
    rw [Finset.sum_neg_distrib]
    rfl
  rw [hsum_neg] at hsum_eq
  omega

lemma pfaffianParitySum_eq_zero_of_not_alt {N : ℕ} (p : Fin (2 * N + 1) → Bool)
    (hnot : p ≠ fun i => decide (Even i.val)) :
    pfaffianParitySum N p = 0 := by
  by_cases hadj : ∃ k : ℕ, ∃ hk : k + 1 < 2 * N + 1, p ⟨k, by omega⟩ = p ⟨k + 1, hk⟩
  · rcases hadj with ⟨k, hk, hp⟩
    exact pfaffianParitySum_eq_zero_of_adj p hk hp
  · push Not at hadj
    have hp0 : p 0 = false := by
      cases h0 : p 0 with
      | false => rfl
      | true =>
        exfalso
        apply hnot
        ext i
        have hrec : ∀ k : ℕ, ∀ hk : k < 2 * N + 1, p ⟨k, hk⟩ = decide (Even k) := by
          intro k
          induction k with
          | zero =>
            intro _
            have hev0 : Even (0 : ℕ) := ⟨0, rfl⟩
            simp [hev0, h0]
          | succ k' ih =>
            intro hk'
            have hprev := ih (by omega)
            have hneq := hadj k' hk'
            have hev_iff : Even (k' + 1) ↔ ¬ Even k' := by
              constructor
              · rintro ⟨r, hr⟩ ⟨s, hs⟩; omega
              · intro hne
                by_cases hm : k' % 2 = 0
                · exfalso; exact hne ⟨k' / 2, by omega⟩
                · exact ⟨(k' + 1) / 2, by omega⟩
            cases hp_prev : p ⟨k', by omega⟩ <;> cases hp_curr : p ⟨k' + 1, hk'⟩
            · exact False.elim (hneq (hp_prev.trans hp_curr.symm))
            · rw [hp_prev] at hprev
              have hnot_ev : ¬ Even k' := by simpa using hprev.symm
              simp [hev_iff.mpr hnot_ev]
            · rw [hp_prev] at hprev
              have hev : Even k' := of_decide_eq_true hprev.symm
              have hnot_ev1 : ¬ Even (k' + 1) := fun h => (hev_iff.mp h) hev
              simp [hnot_ev1]
            · exact False.elim (hneq (hp_prev.trans hp_curr.symm))
        exact hrec i.val i.isLt
    have hp_odd : ∀ i : Fin (2 * N + 1), p i = decide (i.val % 2 = 1) := by
      have hrec : ∀ k : ℕ, ∀ hk : k < 2 * N + 1, p ⟨k, hk⟩ = decide (k % 2 = 1) := by
        intro k
        induction k with
        | zero => intro _; simpa using hp0
        | succ k' ih =>
          intro hk'
          have hprev := ih (by omega)
          have hneq := hadj k' hk'
          cases hp_prev : p ⟨k', by omega⟩ <;> cases hp_curr : p ⟨k' + 1, hk'⟩
          · exact False.elim (hneq (hp_prev.trans hp_curr.symm))
          · rw [hp_prev] at hprev
            have hm0 : k' % 2 ≠ 1 := by simpa using hprev.symm
            have hm1 : (k' + 1) % 2 = 1 := by omega
            simp [hm1]
          · rw [hp_prev] at hprev
            have hm1 : k' % 2 = 1 := of_decide_eq_true hprev.symm
            have hm0 : (k' + 1) % 2 ≠ 1 := by omega
            simp [hm0]
          · exact False.elim (hneq (hp_prev.trans hp_curr.symm))
      intro i; exact hrec i.val i.isLt
    unfold pfaffianParitySum
    apply Finset.sum_eq_zero
    intro σ _
    by_contra hnz
    unfold pfaffianTerm at hnz
    have hp_σ0 : p (σ 0) = true := by
      cases h : p (σ 0)
      · simp [pfaffianZeroFactor, h] at hnz
      · rfl
    have hpair_true : ∀ a : Fin N,
        ∃ i : Fin (2 * N + 1),
          (i = ⟨2 * a.val + 1, by omega⟩ ∨ i = ⟨2 * a.val + 2, by omega⟩) ∧ p (σ i) = true := by
      intro a
      have hneq : p (σ ⟨2 * a.val + 1, by omega⟩) ≠ p (σ ⟨2 * a.val + 2, by omega⟩) := by
        intro heq
        apply hnz
        have hza :
            pfaffianPairFactor p (σ ⟨2 * a.val + 1, by omega⟩) (σ ⟨2 * a.val + 2, by omega⟩) =
              0 := by
          unfold pfaffianPairFactor; simp [heq]
        rw [Finset.prod_eq_zero (Finset.mem_univ a) hza, mul_zero]
      cases h1 : p (σ ⟨2 * a.val + 1, by omega⟩)
      · refine ⟨⟨2 * a.val + 2, by omega⟩, Or.inr rfl, ?_⟩
        cases h2 : p (σ ⟨2 * a.val + 2, by omega⟩)
        · exact False.elim (hneq (h1.trans h2.symm))
        · rfl
      · exact ⟨⟨2 * a.val + 1, by omega⟩, Or.inl rfl, h1⟩
    choose idx hidx using hpair_true
    let T_dom : Finset (Fin (2 * N + 1)) := insert 0 (Finset.univ.image idx)
    have hT_dom_card : T_dom.card = N + 1 := by
      have h0_not : (0 : Fin (2 * N + 1)) ∉ Finset.univ.image idx := by
        rw [Finset.mem_image]
        rintro ⟨a, _, ha⟩
        rcases (hidx a).1 with h1 | h2
        · rw [ha] at h1
          have hval : (0 : ℕ) = 2 * a.val + 1 := by simpa using congrArg Fin.val h1
          omega
        · rw [ha] at h2
          have hval : (0 : ℕ) = 2 * a.val + 2 := by simpa using congrArg Fin.val h2
          omega
      have hidx_inj : Function.Injective idx := by
        intro a1 a2 heq
        rcases (hidx a1).1 with h1 | h1 <;> rcases (hidx a2).1 with h2 | h2
        · rw [heq, h2] at h1; have := Fin.mk.inj h1; exact Fin.ext (by omega)
        · rw [heq, h2] at h1; have := Fin.mk.inj h1; omega
        · rw [heq, h2] at h1; have := Fin.mk.inj h1; omega
        · rw [heq, h2] at h1; have := Fin.mk.inj h1; exact Fin.ext (by omega)
      dsimp [T_dom]
      rw [Finset.card_insert_of_notMem h0_not, Finset.card_image_of_injective _ hidx_inj,
        Finset.card_fin]
    let T_true := (Finset.univ : Finset (Fin (2 * N + 1))).filter (fun x => p x = true)
    have hsub_true : T_dom.image σ ⊆ T_true := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hmem
      · exact hp_σ0
      · rcases Finset.mem_image.mp hmem with ⟨a, _, rfl⟩
        exact (hidx a).2
    have hcard_le : N + 1 ≤ T_true.card := by
      rw [← hT_dom_card, ← Finset.card_image_of_injective T_dom σ.injective]
      exact Finset.card_le_card hsub_true
    have hT_true_card : T_true.card = N := by
      have hbij : T_true.card = (Finset.univ : Finset (Fin N)).card := by
        symm
        refine Finset.card_bij (fun (a : Fin N) _ => (⟨2 * a.val + 1, by omega⟩ : Fin (2 * N + 1)))
          ?_ ?_ ?_
        · intro a _
          simp only [T_true, Finset.mem_filter, Finset.mem_univ, true_and, hp_odd,
            decide_eq_true_eq]
          omega
        · intro a1 _ a2 _ h
          have := Fin.mk.inj h; exact Fin.ext (by omega)
        · intro x hx
          simp only [T_true, Finset.mem_filter, Finset.mem_univ, true_and, hp_odd,
            decide_eq_true_eq] at hx
          have ha_lt : x.val / 2 < N := by have := x.isLt; omega
          refine ⟨⟨x.val / 2, ha_lt⟩, Finset.mem_univ _, ?_⟩
          ext; dsimp; omega
      exact hbij.trans (Finset.card_fin N)
    omega

lemma sign_liftPermLast {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    Equiv.Perm.sign (liftPermLast τ) = Equiv.Perm.sign τ := by
  induction τ using Equiv.Perm.swap_induction_on with
  | one =>
    have hone : liftPermLast (1 : Equiv.Perm (Fin m)) = 1 := by
      apply Equiv.ext
      intro k
      refine Fin.lastCases ?_ ?_ k
      · exact liftPermLast_last 1
      · intro i; exact liftPermLast_castSucc 1 i
    rw [hone, map_one, map_one]
  | swap_mul ρ a b hab ih =>
    have hmul : liftPermLast (Equiv.swap a b * ρ) =
        Equiv.swap a.castSucc b.castSucc * liftPermLast ρ := by
      apply Equiv.ext
      intro k
      refine Fin.lastCases ?_ ?_ k
      · simp only [Equiv.Perm.coe_mul, Function.comp_apply, liftPermLast_last]
        rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt (Fin.castSucc_lt_last a))
          (ne_of_gt (Fin.castSucc_lt_last b))]
      · intro c
        simp only [Equiv.Perm.coe_mul, Function.comp_apply, liftPermLast_castSucc]
        by_cases hca : ρ c = a
        · rw [hca, Equiv.swap_apply_left, Equiv.swap_apply_left]
        · by_cases hcb : ρ c = b
          · rw [hcb, Equiv.swap_apply_right, Equiv.swap_apply_right]
          · have hca' : (ρ c).castSucc ≠ a.castSucc := fun h => hca (Fin.castSucc_inj.mp h)
            have hcb' : (ρ c).castSucc ≠ b.castSucc := fun h => hcb (Fin.castSucc_inj.mp h)
            rw [Equiv.swap_apply_of_ne_of_ne hca hcb, Equiv.swap_apply_of_ne_of_ne hca' hcb']
    have hab' : a.castSucc ≠ b.castSucc := fun h => hab (Fin.castSucc_inj.mp h)
    rw [hmul, Equiv.Perm.sign_mul, Equiv.Perm.sign_mul, ih,
      Equiv.Perm.sign_swap hab, Equiv.Perm.sign_swap hab']

lemma pfaffianParitySum_alt : ∀ N : ℕ,
    pfaffianParitySum N (fun i => decide (Even i.val)) =
      ((2 ^ (2 * N + 1) * N.factorial : ℕ) : ℤ)
  | 0 => by
    unfold pfaffianParitySum pfaffianTerm pfaffianZeroFactor
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by
      ext σ; simp [Subsingleton.elim σ 1]
    rw [huniv, Finset.sum_singleton]
    have h0 : Even (0 : ℕ) := ⟨0, rfl⟩
    simp [h0]
  | N + 1 => by
    let p_alt : Fin (2 * (N + 1) + 1) → Bool := fun i => decide (Even i.val)
    let p_prev : Fin (2 * N + 1) → Bool := fun i => decide (Even i.val)
    let u_odd : Fin (2 * (N + 1) + 1) := ⟨2 * N + 1, by omega⟩
    let w0 : Fin (2 * (N + 1) + 1) := ⟨2 * N, by omega⟩
    let w2 : Fin (2 * (N + 1) + 1) := ⟨2 * N + 2, by omega⟩
    have hp_uodd : p_alt u_odd = false := by
      dsimp [p_alt, u_odd]
      rw [decide_eq_false_iff_not]
      rintro ⟨r, hr⟩; omega
    have hp_w0 : p_alt w0 = true := by
      dsimp [p_alt, w0]; rw [decide_eq_true_eq]; exact ⟨N, by omega⟩
    have hp_w2 : p_alt w2 = true := by
      dsimp [p_alt, w2]; rw [decide_eq_true_eq]; exact ⟨N + 1, by omega⟩
    -- Partition Perm (Fin (2N+3)) by idx = σ.symm u_odd
    have hpart_idx :
        pfaffianParitySum (N + 1) p_alt =
          ∑ idx : Fin (2 * (N + 1) + 1),
            ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * (N + 1) + 1)) =>
                σ.symm u_odd = idx),
              pfaffianTerm (N + 1) p_alt σ := by
      unfold pfaffianParitySum
      rw [← Finset.sum_biUnion]
      · congr 1; ext σ; simp
      · intro i1 _ i2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    rw [hpart_idx, Fin.sum_univ_succ]
    have hidx0 :
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * (N + 1) + 1)) =>
            σ.symm u_odd = 0),
          pfaffianTerm (N + 1) p_alt σ) = 0 := by
      apply Finset.sum_eq_zero
      intro σ hσ
      have h0 : σ 0 = u_odd :=
        (Equiv.symm_apply_eq σ).mp (Finset.mem_filter.mp hσ).2 |>.symm
      unfold pfaffianTerm pfaffianZeroFactor
      rw [h0, hp_uodd]
      simp
    rw [hidx0, zero_add]
    let S_fixed := (Finset.univ : Finset (Equiv.Perm (Fin (2 * (N + 1) + 1)))).filter
      (fun σ => σ u_odd = u_odd)
    have hslot_eq :
        ∀ j : Fin (2 * (N + 1)),
          (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin (2 * (N + 1) + 1)) =>
              σ.symm u_odd = j.succ),
            pfaffianTerm (N + 1) p_alt σ) =
          ∑ σ ∈ S_fixed, pfaffianTerm (N + 1) p_alt σ := by
      intro j
      obtain ⟨⟨a, bit⟩, rfl⟩ := (pairEquiv (N + 1)).surjective j
      let a_last : Fin (N + 1) := ⟨N, Nat.lt_succ_self N⟩
      let pairSwap : Equiv.Perm (Fin (2 * (N + 1) + 1)) :=
        if a = a_last then 1
        else
          Equiv.swap ⟨2 * a.val + 1, by omega⟩ u_odd *
            Equiv.swap ⟨2 * a.val + 2, by omega⟩ w2
      let bitSwap : Equiv.Perm (Fin (2 * (N + 1) + 1)) :=
        if bit then Equiv.swap u_odd w2 else 1
      let ρ : Equiv.Perm (Fin (2 * (N + 1) + 1)) := pairSwap * bitSwap
      have huw2 : u_odd ≠ w2 := Fin.ne_of_val_ne (by dsimp [u_odd, w2]; omega)
      have hρ_uodd : ρ u_odd = (pairEquiv (N + 1) (a, bit)).succ := by
        change pairSwap (bitSwap u_odd) = _
        by_cases hal : a = a_last
        · subst hal
          have hp1 : pairSwap = 1 := by simp [pairSwap]
          rw [hp1]
          cases bit
          · rfl
          · dsimp [bitSwap]; rw [Equiv.swap_apply_left]; rfl
        · have ha_lt : a.val < N := by
            have := a.isLt
            have hne_val : a.val ≠ N := fun h => hal (Fin.ext h)
            omega
          have h12 : (⟨2 * a.val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠
              ⟨2 * a.val + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have h2u : (⟨2 * a.val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠ u_odd :=
            Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
          have hp_def :
              pairSwap =
                Equiv.swap ⟨2 * a.val + 1, by omega⟩ u_odd *
                  Equiv.swap ⟨2 * a.val + 2, by omega⟩ w2 := by
            simp [pairSwap, hal]
          cases bit
          · have hb : bitSwap u_odd = u_odd := rfl
            rw [hb, hp_def, Equiv.Perm.mul_apply,
              Equiv.swap_apply_of_ne_of_ne h2u.symm huw2, Equiv.swap_apply_right]
            rfl
          · have hb : bitSwap u_odd = w2 := by dsimp [bitSwap]; exact Equiv.swap_apply_left u_odd w2
            rw [hb, hp_def, Equiv.Perm.mul_apply, Equiv.swap_apply_right,
              Equiv.swap_apply_of_ne_of_ne h12 h2u]
            rfl
      have hpairSwap_sign : Equiv.Perm.sign pairSwap = 1 := by
        dsimp [pairSwap]
        split_ifs with hal
        · simp
        · have ha_lt : a.val < N := by
            have := a.isLt
            have hne_val : a.val ≠ N := fun h => hal (Fin.ext h)
            omega
          have h1 : (⟨2 * a.val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠ u_odd :=
            Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
          have h2 : (⟨2 * a.val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠ w2 :=
            Fin.ne_of_val_ne (by dsimp [w2]; omega)
          rw [Equiv.Perm.sign_mul, Equiv.Perm.sign_swap h1, Equiv.Perm.sign_swap h2]
          decide
      have hterm_inv : ∀ σ : Equiv.Perm (Fin (2 * (N + 1) + 1)),
          pfaffianTerm (N + 1) p_alt (σ * ρ) = pfaffianTerm (N + 1) p_alt σ := by
        intro σ
        have hstep_bit : ∀ τ : Equiv.Perm (Fin (2 * (N + 1) + 1)),
            pfaffianTerm (N + 1) p_alt (τ * bitSwap) = pfaffianTerm (N + 1) p_alt τ := by
          intro τ
          dsimp [bitSwap]
          cases bit
          · simp
          · simp only [↓reduceIte]
            unfold pfaffianTerm
            have h0_ne1 : (0 : Fin (2 * (N + 1) + 1)) ≠ u_odd :=
              Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
            have h0_ne2 : (0 : Fin (2 * (N + 1) + 1)) ≠ w2 :=
              Fin.ne_of_val_ne (by dsimp [w2]; omega)
            rw [Equiv.Perm.sign_mul, Units.val_mul, Equiv.Perm.sign_swap huw2]
            simp_rw [Equiv.Perm.mul_apply]
            rw [Equiv.swap_apply_of_ne_of_ne h0_ne1 h0_ne2,
              Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
            simp only [Units.val_neg, Units.val_one]
            have hinit :
                (∏ c : Fin N,
                  pfaffianPairFactor p_alt
                    (τ (Equiv.swap u_odd w2 ⟨2 * c.castSucc.val + 1, by omega⟩))
                    (τ (Equiv.swap u_odd w2 ⟨2 * c.castSucc.val + 2, by omega⟩))) =
                ∏ c : Fin N,
                  pfaffianPairFactor p_alt
                    (τ ⟨2 * c.castSucc.val + 1, by omega⟩)
                    (τ ⟨2 * c.castSucc.val + 2, by omega⟩) := by
              apply Finset.prod_congr rfl
              intro c _
              have hc_lt := c.isLt
              have h1u : (⟨2 * c.castSucc.val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠ u_odd :=
                Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
              have h1w : (⟨2 * c.castSucc.val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠ w2 :=
                Fin.ne_of_val_ne (by dsimp [w2]; omega)
              have h2u : (⟨2 * c.castSucc.val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠ u_odd :=
                Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
              have h2w : (⟨2 * c.castSucc.val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠ w2 :=
                Fin.ne_of_val_ne (by dsimp [w2]; omega)
              rw [Equiv.swap_apply_of_ne_of_ne h1u h1w, Equiv.swap_apply_of_ne_of_ne h2u h2w]
            rw [hinit]
            have hlast1 : (⟨2 * (Fin.last N).val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) = u_odd :=
              rfl
            have hlast2 : (⟨2 * (Fin.last N).val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) = w2 :=
              rfl
            rw [hlast1, hlast2, Equiv.swap_apply_left, Equiv.swap_apply_right]
            have hne_τ : τ u_odd ≠ τ w2 := τ.injective.ne huw2
            have hflip_pf :
                pfaffianPairFactor p_alt (τ w2) (τ u_odd) =
                  - pfaffianPairFactor p_alt (τ u_odd) (τ w2) := by
              unfold pfaffianPairFactor
              by_cases hp_neq : p_alt (τ u_odd) ≠ p_alt (τ w2)
              · have hp_neq' : p_alt (τ w2) ≠ p_alt (τ u_odd) := hp_neq.symm
                simp only [ne_eq, hp_neq', hp_neq, not_false_eq_true, ↓reduceIte]
                rcases lt_or_gt_of_ne hne_τ with hlt | hgt
                · have hn : ¬ (τ w2 < τ u_odd) := not_lt.mpr (le_of_lt hlt)
                  simp only [hlt, hn, ↓reduceIte]
                · have hn : ¬ (τ u_odd < τ w2) := not_lt.mpr (le_of_lt hgt)
                  simp only [hgt, hn, ↓reduceIte]; ring
              · push Not at hp_neq
                simp [hp_neq]
            rw [hflip_pf]
            ring
        have hstep_pair :
            pfaffianTerm (N + 1) p_alt (σ * pairSwap) = pfaffianTerm (N + 1) p_alt σ := by
          by_cases hal : a = a_last
          · have hp1 : pairSwap = 1 := by simp [pairSwap, hal]
            rw [hp1, mul_one]
          · have hp_def :
                pairSwap =
                  Equiv.swap ⟨2 * a.val + 1, by omega⟩ u_odd *
                    Equiv.swap ⟨2 * a.val + 2, by omega⟩ w2 := by
              simp [pairSwap, hal]
            have ha_lt : a.val < N := by
              have := a.isLt
              have hne_val : a.val ≠ N := fun h => hal (Fin.ext h)
              omega
            have hp0_fix : pairSwap 0 = 0 := by
              rw [hp_def]
              have h1 : (0 : Fin (2 * (N + 1) + 1)) ≠ u_odd :=
                Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
              have h2 : (0 : Fin (2 * (N + 1) + 1)) ≠ w2 :=
                Fin.ne_of_val_ne (by dsimp [w2]; omega)
              have h3 : (0 : Fin (2 * (N + 1) + 1)) ≠ ⟨2 * a.val + 1, by omega⟩ :=
                Fin.ne_of_val_ne (by dsimp; omega)
              have h4 : (0 : Fin (2 * (N + 1) + 1)) ≠ ⟨2 * a.val + 2, by omega⟩ :=
                Fin.ne_of_val_ne (by dsimp; omega)
              simp [Equiv.swap_apply_of_ne_of_ne, h1, h2, h3, h4]
            unfold pfaffianTerm
            rw [Equiv.Perm.sign_mul, Units.val_mul, hpairSwap_sign]
            simp_rw [Equiv.Perm.mul_apply]
            rw [hp0_fix]
            simp only [Units.val_one, mul_one]
            congr 1
            refine Fintype.prod_equiv (Equiv.swap a a_last) _ _ (fun c => ?_)
            simp only [hp_def, Equiv.Perm.mul_apply]
            by_cases hca : c = a
            · subst hca
              have hr1 :
                  (⟨2 * (Equiv.swap c a_last c).val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) =
                    u_odd := by
                apply Fin.ext; dsimp [u_odd, a_last]; rw [Equiv.swap_apply_left]
              have hr2 :
                  (⟨2 * (Equiv.swap c a_last c).val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) =
                    w2 := by
                apply Fin.ext; dsimp [w2, a_last]; rw [Equiv.swap_apply_left]
              have h12 : (⟨2 * c.val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠
                  ⟨2 * c.val + 2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
              have h1w : (⟨2 * c.val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠ w2 :=
                Fin.ne_of_val_ne (by dsimp [w2]; omega)
              have hl1 :
                  Equiv.swap ⟨2 * c.val + 1, by omega⟩ u_odd
                    (Equiv.swap ⟨2 * c.val + 2, by omega⟩ w2 ⟨2 * c.val + 1, by omega⟩) = u_odd := by
                rw [Equiv.swap_apply_of_ne_of_ne h12 h1w, Equiv.swap_apply_left]
              have hl2 :
                  Equiv.swap ⟨2 * c.val + 1, by omega⟩ u_odd
                    (Equiv.swap ⟨2 * c.val + 2, by omega⟩ w2 ⟨2 * c.val + 2, by omega⟩) = w2 := by
                rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1w.symm huw2.symm]
              rw [hr1, hr2, hl1, hl2]
            · by_cases hcl : c = a_last
              · rw [hcl]
                have hr1 :
                    (⟨2 * (Equiv.swap a a_last a_last).val + 1, by omega⟩ :
                      Fin (2 * (N + 1) + 1)) = ⟨2 * a.val + 1, by omega⟩ := by
                  apply Fin.ext; dsimp; rw [Equiv.swap_apply_right]
                have hr2 :
                    (⟨2 * (Equiv.swap a a_last a_last).val + 2, by omega⟩ :
                      Fin (2 * (N + 1) + 1)) = ⟨2 * a.val + 2, by omega⟩ := by
                  apply Fin.ext; dsimp; rw [Equiv.swap_apply_right]
                have h2a : u_odd ≠ ⟨2 * a.val + 2, by omega⟩ :=
                  Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
                have h1a : (⟨2 * a.val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠
                    ⟨2 * a.val + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                have hc1_eq : (⟨2 * a_last.val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) = u_odd := rfl
                have hc2_eq : (⟨2 * a_last.val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) = w2 := rfl
                rw [hr1, hr2, hc1_eq, hc2_eq, Equiv.swap_apply_of_ne_of_ne h2a huw2,
                  Equiv.swap_apply_right, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne h1a h2a.symm]
              · have hr1 :
                    (⟨2 * (Equiv.swap a a_last c).val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) =
                      ⟨2 * c.val + 1, by omega⟩ := by
                  apply Fin.ext; dsimp; rw [Equiv.swap_apply_of_ne_of_ne hca hcl]
                have hr2 :
                    (⟨2 * (Equiv.swap a a_last c).val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) =
                      ⟨2 * c.val + 2, by omega⟩ := by
                  apply Fin.ext; dsimp; rw [Equiv.swap_apply_of_ne_of_ne hca hcl]
                rw [hr1, hr2]
                have hc_lt : c.val < N := by
                  have := c.isLt
                  have hne_val : c.val ≠ N := fun h => hcl (Fin.ext h)
                  omega
                have hca_val : c.val ≠ a.val := fun h => hca (Fin.ext h)
                have h1a1 : (⟨2 * c.val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠
                    ⟨2 * a.val + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                have h1a2 : (⟨2 * c.val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠
                    ⟨2 * a.val + 2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                have h1u : (⟨2 * c.val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠ u_odd :=
                  Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
                have h1w : (⟨2 * c.val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠ w2 :=
                  Fin.ne_of_val_ne (by dsimp [w2]; omega)
                have h2a1 : (⟨2 * c.val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠
                    ⟨2 * a.val + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                have h2a2 : (⟨2 * c.val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠
                    ⟨2 * a.val + 2, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
                have h2u : (⟨2 * c.val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠ u_odd :=
                  Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
                have h2w : (⟨2 * c.val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) ≠ w2 :=
                  Fin.ne_of_val_ne (by dsimp [w2]; omega)
                rw [Equiv.swap_apply_of_ne_of_ne h1a2 h1w,
                  Equiv.swap_apply_of_ne_of_ne h1a1 h1u,
                  Equiv.swap_apply_of_ne_of_ne h2a2 h2w,
                  Equiv.swap_apply_of_ne_of_ne h2a1 h2u]
        dsimp [ρ]
        rw [← mul_assoc, hstep_bit (σ * pairSwap), hstep_pair]
      refine Finset.sum_bij (fun σ _ => σ * ρ) ?_ ?_ ?_ ?_
      · intro σ hσ
        have h1 : σ.symm u_odd = (pairEquiv (N + 1) (a, bit)).succ := (Finset.mem_filter.mp hσ).2
        have h2 : σ (pairEquiv (N + 1) (a, bit)).succ = u_odd :=
          (Equiv.symm_apply_eq σ).mp h1 |>.symm
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        simp [Equiv.Perm.coe_mul, hρ_uodd, h2]
      · intro σ1 _ σ2 _ heq
        exact mul_right_cancel heq
      · intro τ hτ
        have h1 : τ u_odd = u_odd := (Finset.mem_filter.mp hτ).2
        refine ⟨τ * ρ⁻¹, ?_, by simp⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        apply (Equiv.symm_apply_eq _).mpr
        symm
        simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        have hinv_app : ρ⁻¹ (pairEquiv (N + 1) (a, bit)).succ = u_odd := by
          rw [← hρ_uodd]
          exact Equiv.symm_apply_apply ρ u_odd
        rw [hinv_app, h1]
      · intro σ _
        exact (hterm_inv σ).symm
    simp_rw [hslot_eq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    -- Partition S_fixed by v = σ w2
    let T_v (v : Fin (2 * (N + 1) + 1)) := S_fixed.filter (fun σ => σ w2 = v)
    have hpart_v :
        (∑ σ ∈ S_fixed, pfaffianTerm (N + 1) p_alt σ) =
          ∑ v : Fin (2 * (N + 1) + 1),
            ∑ σ ∈ T_v v, pfaffianTerm (N + 1) p_alt σ := by
      rw [← Finset.sum_biUnion]
      · congr 1; ext σ; simp [T_v]
      · intro v1 _ v2 _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro σ h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    let sw : Equiv.Perm (Fin (2 * (N + 1) + 1)) := Equiv.swap w0 w2
    have hw02 : w0 < w2 := by change 2 * N < 2 * N + 2; omega
    have hsw_uodd : sw u_odd = u_odd := by
      dsimp [sw]
      have h1 : u_odd ≠ w0 := Fin.ne_of_val_ne (by dsimp [u_odd, w0]; omega)
      have h2 : u_odd ≠ w2 := Fin.ne_of_val_ne (by dsimp [u_odd, w2]; omega)
      exact Equiv.swap_apply_of_ne_of_ne h1 h2
    have hp_sw : ∀ x : Fin (2 * (N + 1) + 1), p_alt (sw x) = p_alt x := by
      intro x
      dsimp [sw]
      by_cases hx0 : x = w0
      · rw [hx0, Equiv.swap_apply_left, hp_w2, hp_w0]
      · by_cases hx2 : x = w2
        · rw [hx2, Equiv.swap_apply_right, hp_w0, hp_w2]
        · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx2]
    have hpz_sw : ∀ x : Fin (2 * (N + 1) + 1),
        pfaffianZeroFactor p_alt (sw x) = pfaffianZeroFactor p_alt x := by
      intro x; unfold pfaffianZeroFactor; rw [hp_sw]
    have hsw_factor_away : ∀ x y : Fin (2 * (N + 1) + 1),
        x ≠ u_odd → y ≠ u_odd →
          pfaffianPairFactor p_alt (sw x) (sw y) = pfaffianPairFactor p_alt x y := by
      intro x y hxu hyu
      unfold pfaffianPairFactor
      rw [hp_sw, hp_sw]
      have hxu_val : x.val ≠ 2 * N + 1 := fun h => hxu (Fin.ext h)
      have hyu_val : y.val ≠ 2 * N + 1 := fun h => hyu (Fin.ext h)
      split_ifs with hpxy hlt1 hlt2 hlt2
      · rfl
      · exfalso
        apply hlt2
        dsimp [sw] at hlt1
        by_cases hx0 : x = w0
        · have hy2 : y ≠ w2 := fun h => hpxy (by rw [hx0, h, hp_w0, hp_w2])
          have hy0 : y ≠ w0 := fun h => hpxy (by rw [hx0, h])
          rw [hx0, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hy0 hy2] at hlt1
          have : 2 * N + 2 < y.val := hlt1
          rw [hx0]; change 2 * N < y.val; omega
        · by_cases hx2 : x = w2
          · have hy0 : y ≠ w0 := fun h => hpxy (by rw [hx2, h, hp_w2, hp_w0])
            have hy2 : y ≠ w2 := fun h => hpxy (by rw [hx2, h])
            rw [hx2, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hy0 hy2] at hlt1
            have : 2 * N < y.val := hlt1
            have hy_lt : y.val < 2 * N := by
              have := y.isLt
              have hn0 : y.val ≠ 2 * N := fun h => hy0 (Fin.ext h)
              have hn2 : y.val ≠ 2 * N + 2 := fun h => hy2 (Fin.ext h)
              omega
            omega
          · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx2] at hlt1
            have hx_lt : x.val < 2 * N := by
              have := x.isLt
              have hn0 : x.val ≠ 2 * N := fun h => hx0 (Fin.ext h)
              have hn2 : x.val ≠ 2 * N + 2 := fun h => hx2 (Fin.ext h)
              omega
            by_cases hy0 : y = w0
            · rw [hy0]; change x.val < 2 * N; omega
            · by_cases hy2 : y = w2
              · rw [hy2]; change x.val < 2 * N + 2; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hy0 hy2] at hlt1; exact hlt1
      · exfalso
        apply hlt1
        have hlt2_val : x.val < y.val := hlt2
        dsimp [sw]
        by_cases hx0 : x = w0
        · have hy2 : y ≠ w2 := fun h => hpxy (by rw [hx0, h, hp_w0, hp_w2])
          have hy0 : y ≠ w0 := fun h => hpxy (by rw [hx0, h])
          rw [hx0] at hlt2_val; dsimp [w0] at hlt2_val
          have hy_lt : y.val < 2 * N := by
            have := y.isLt
            have hn0 : y.val ≠ 2 * N := fun h => hy0 (Fin.ext h)
            have hn2 : y.val ≠ 2 * N + 2 := fun h => hy2 (Fin.ext h)
            omega
          omega
        · by_cases hx2 : x = w2
          · have hy0 : y ≠ w0 := fun h => hpxy (by rw [hx2, h, hp_w2, hp_w0])
            have hy2 : y ≠ w2 := fun h => hpxy (by rw [hx2, h])
            rw [hx2] at hlt2_val; dsimp [w2] at hlt2_val
            have := y.isLt; omega
          · rw [Equiv.swap_apply_of_ne_of_ne hx0 hx2]
            have hx_lt : x.val < 2 * N := by
              have := x.isLt
              have hn0 : x.val ≠ 2 * N := fun h => hx0 (Fin.ext h)
              have hn2 : x.val ≠ 2 * N + 2 := fun h => hx2 (Fin.ext h)
              omega
            by_cases hy0 : y = w0
            · rw [hy0, Equiv.swap_apply_left]; change x.val < 2 * N + 2; omega
            · by_cases hy2 : y = w2
              · rw [hy2, Equiv.swap_apply_right]; change x.val < 2 * N; omega
              · rw [Equiv.swap_apply_of_ne_of_ne hy0 hy2]; exact hlt2
      · rfl
      · rfl
    have hv_zero : ∀ v : Fin (2 * (N + 1) + 1), v ≠ w0 → v ≠ w2 →
        (∑ σ ∈ T_v v, pfaffianTerm (N + 1) p_alt σ) = 0 := by
      intro v hvw0 hvw2
      by_cases hpv : p_alt v = false
      · apply Finset.sum_eq_zero
        intro σ hσ
        have h1 : σ u_odd = u_odd := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
        have h2 : σ w2 = v := (Finset.mem_filter.mp hσ).2
        unfold pfaffianTerm
        rw [Fin.prod_univ_castSucc]
        have hlast1 : (⟨2 * (Fin.last N).val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) = u_odd := rfl
        have hlast2 : (⟨2 * (Fin.last N).val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) = w2 := rfl
        rw [hlast1, hlast2, h1, h2]
        unfold pfaffianPairFactor
        rw [hp_uodd, hpv]
        simp
      · have hpv_true : p_alt v = true := by cases h : p_alt v <;> simp_all
        have hsw_v : sw v = v := Equiv.swap_apply_of_ne_of_ne hvw0 hvw2
        have hterm_neg : ∀ σ ∈ T_v v,
            pfaffianTerm (N + 1) p_alt (sw * σ) = - pfaffianTerm (N + 1) p_alt σ := by
          intro σ hσ
          have h1 : σ u_odd = u_odd := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
          have h2 : σ w2 = v := (Finset.mem_filter.mp hσ).2
          unfold pfaffianTerm
          rw [Equiv.Perm.sign_mul, Units.val_mul, Equiv.Perm.sign_swap (ne_of_lt hw02)]
          simp_rw [Equiv.Perm.mul_apply, hpz_sw]
          simp only [Units.val_neg, Units.val_one]
          have hprod_eq :
              (∏ c : Fin (N + 1),
                pfaffianPairFactor p_alt
                  (sw (σ ⟨2 * c.val + 1, by omega⟩))
                  (sw (σ ⟨2 * c.val + 2, by omega⟩))) =
              ∏ c : Fin (N + 1),
                pfaffianPairFactor p_alt
                  (σ ⟨2 * c.val + 1, by omega⟩)
                  (σ ⟨2 * c.val + 2, by omega⟩) := by
            rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
            congr 1
            · apply Finset.prod_congr rfl
              intro c _
              have hc_lt := c.isLt
              have hxu : σ ⟨2 * c.castSucc.val + 1, by omega⟩ ≠ u_odd := by
                rw [← h1]; apply σ.injective.ne
                exact Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
              have hyu : σ ⟨2 * c.castSucc.val + 2, by omega⟩ ≠ u_odd := by
                rw [← h1]; apply σ.injective.ne
                exact Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
              exact hsw_factor_away _ _ hxu hyu
            · have hlast1 : (⟨2 * (Fin.last N).val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) =
                  u_odd := rfl
              have hlast2 : (⟨2 * (Fin.last N).val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) =
                  w2 := rfl
              rw [hlast1, hlast2, h1, h2, hsw_uodd, hsw_v]
          rw [hprod_eq]
          ring
        have hsum_inv :
            (∑ σ ∈ T_v v, pfaffianTerm (N + 1) p_alt σ) =
              ∑ σ ∈ T_v v, pfaffianTerm (N + 1) p_alt (sw * σ) := by
          refine Finset.sum_bij (fun σ _ => sw * σ) ?_ ?_ ?_ ?_
          · intro σ hσ
            have h1 : σ u_odd = u_odd := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
            have h2 : σ w2 = v := (Finset.mem_filter.mp hσ).2
            simp only [T_v, S_fixed, Finset.mem_filter, Finset.mem_univ,
              Equiv.Perm.coe_mul, Function.comp_apply, h1, h2, hsw_uodd, hsw_v, and_self]
          · intro σ1 _ σ2 _ heq
            exact mul_left_cancel heq
          · intro τ hτ
            have h1 : τ u_odd = u_odd := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
            have h2 : τ w2 = v := (Finset.mem_filter.mp hτ).2
            have hsw_sq : sw * (sw * τ) = τ := by
              rw [← mul_assoc]; dsimp [sw]; simp
            refine ⟨sw * τ, ?_, hsw_sq⟩
            simp only [T_v, S_fixed, Finset.mem_filter, Finset.mem_univ,
              Equiv.Perm.coe_mul, Function.comp_apply, h1, h2, hsw_uodd, hsw_v, and_self]
          · intro σ _
            have hsw_sq : sw * (sw * σ) = σ := by
              rw [← mul_assoc]; dsimp [sw]; simp
            rw [hsw_sq]
        have hsum_neg :
            (∑ σ ∈ T_v v, pfaffianTerm (N + 1) p_alt (sw * σ)) =
              - ∑ σ ∈ T_v v, pfaffianTerm (N + 1) p_alt σ := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl hterm_neg
        rw [hsum_neg] at hsum_inv
        omega
    have hv_w0_eq_w2 :
        (∑ σ ∈ T_v w0, pfaffianTerm (N + 1) p_alt σ) =
          ∑ σ ∈ T_v w2, pfaffianTerm (N + 1) p_alt σ := by
      refine Finset.sum_bij (fun σ _ => sw * σ) ?_ ?_ ?_ ?_
      · intro σ hσ
        have h1 : σ u_odd = u_odd := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
        have h2 : σ w2 = w0 := (Finset.mem_filter.mp hσ).2
        have hsw0 : sw w0 = w2 := Equiv.swap_apply_left w0 w2
        simp only [T_v, S_fixed, Finset.mem_filter, Finset.mem_univ,
          Equiv.Perm.coe_mul, Function.comp_apply, h1, h2, hsw_uodd, hsw0, and_self]
      · intro σ1 _ σ2 _ heq
        exact mul_left_cancel heq
      · intro τ hτ
        have h1 : τ u_odd = u_odd := (Finset.mem_filter.mp (Finset.mem_filter.mp hτ).1).2
        have h2 : τ w2 = w2 := (Finset.mem_filter.mp hτ).2
        have hsw2 : sw w2 = w0 := Equiv.swap_apply_right w0 w2
        have hsw_sq : sw * (sw * τ) = τ := by
          rw [← mul_assoc]; dsimp [sw]; simp
        refine ⟨sw * τ, ?_, hsw_sq⟩
        simp only [T_v, S_fixed, Finset.mem_filter, Finset.mem_univ,
          Equiv.Perm.coe_mul, Function.comp_apply, h1, h2, hsw_uodd, hsw2, and_self]
      · intro σ hσ
        have h1 : σ u_odd = u_odd := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
        have h2 : σ w2 = w0 := (Finset.mem_filter.mp hσ).2
        have hsw0 : sw w0 = w2 := Equiv.swap_apply_left w0 w2
        unfold pfaffianTerm
        rw [Equiv.Perm.sign_mul, Units.val_mul, Equiv.Perm.sign_swap (ne_of_lt hw02)]
        simp_rw [Equiv.Perm.mul_apply, hpz_sw]
        simp only [Units.val_neg, Units.val_one]
        rw [Fin.prod_univ_castSucc, Fin.prod_univ_castSucc]
        have hinit :
            (∏ c : Fin N,
              pfaffianPairFactor p_alt
                (sw (σ ⟨2 * c.castSucc.val + 1, by omega⟩))
                (sw (σ ⟨2 * c.castSucc.val + 2, by omega⟩))) =
            ∏ c : Fin N,
              pfaffianPairFactor p_alt
                (σ ⟨2 * c.castSucc.val + 1, by omega⟩)
                (σ ⟨2 * c.castSucc.val + 2, by omega⟩) := by
          apply Finset.prod_congr rfl
          intro c _
          have hc_lt := c.isLt
          have hxu : σ ⟨2 * c.castSucc.val + 1, by omega⟩ ≠ u_odd := by
            rw [← h1]; apply σ.injective.ne
            exact Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
          have hyu : σ ⟨2 * c.castSucc.val + 2, by omega⟩ ≠ u_odd := by
            rw [← h1]; apply σ.injective.ne
            exact Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
          exact hsw_factor_away _ _ hxu hyu
        rw [hinit]
        have hlast1 : (⟨2 * (Fin.last N).val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) = u_odd := rfl
        have hlast2 : (⟨2 * (Fin.last N).val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) = w2 := rfl
        rw [hlast1, hlast2, h1, h2, hsw_uodd, hsw0]
        unfold pfaffianPairFactor
        rw [hp_uodd, hp_w0, hp_w2]
        have hnot_lt : ¬ (u_odd < w0) := by change ¬ (2 * N + 1 < 2 * N); omega
        have hlt2 : u_odd < w2 := by change 2 * N + 1 < 2 * N + 2; omega
        simp only [Bool.false_eq_true, ne_eq, not_false_eq_true, ↓reduceIte, hnot_lt, hlt2]
        ring
    have hv_w2_eq_prev :
        (∑ σ ∈ T_v w2, pfaffianTerm (N + 1) p_alt σ) = pfaffianParitySum N p_prev := by
      have hlift_u : ∀ τ : Equiv.Perm (Fin (2 * N + 1)),
          (liftPermLast (liftPermLast τ) : Equiv.Perm (Fin (2 * (N + 1) + 1))) u_odd = u_odd := by
        intro τ
        exact (liftPermLast_castSucc (liftPermLast τ) (Fin.last (2 * N + 1))).trans
          (congrArg Fin.castSucc (liftPermLast_last τ))
      have hlift_w : ∀ τ : Equiv.Perm (Fin (2 * N + 1)),
          (liftPermLast (liftPermLast τ) : Equiv.Perm (Fin (2 * (N + 1) + 1))) w2 = w2 := by
        intro τ
        exact liftPermLast_last (liftPermLast τ)
      symm
      unfold pfaffianParitySum
      refine Finset.sum_bij
        (fun (τ : Equiv.Perm (Fin (2 * N + 1))) _ =>
          liftPermLast (liftPermLast τ)) ?_ ?_ ?_ ?_
      · intro τ _
        simp only [T_v, S_fixed, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlift_u τ, hlift_w τ⟩
      · intro τ1 _ τ2 _ heq
        apply Equiv.ext
        intro i
        have := congrArg (fun σ => σ i.castSucc.castSucc) heq
        dsimp at this
        rw [liftPermLast_castSucc, liftPermLast_castSucc,
          liftPermLast_castSucc, liftPermLast_castSucc] at this
        exact Fin.castSucc_inj.mp (Fin.castSucc_inj.mp this)
      · intro σ hσ
        have h1 : σ u_odd = u_odd := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
        have h2 : σ w2 = w2 := (Finset.mem_filter.mp hσ).2
        have hmap_lt : ∀ i : Fin (2 * N + 1), (σ i.castSucc.castSucc).val < 2 * N + 1 := by
          intro i
          have his := (σ i.castSucc.castSucc).isLt
          have hne1 : σ i.castSucc.castSucc ≠ u_odd := by
            rw [← h1]; apply σ.injective.ne
            have := i.isLt
            exact Fin.ne_of_val_ne (by dsimp [u_odd]; omega)
          have hne2 : σ i.castSucc.castSucc ≠ w2 := by
            rw [← h2]; apply σ.injective.ne
            have := i.isLt
            exact Fin.ne_of_val_ne (by dsimp [w2]; omega)
          have hn1 : (σ i.castSucc.castSucc).val ≠ 2 * N + 1 := fun h => hne1 (Fin.ext h)
          have hn2 : (σ i.castSucc.castSucc).val ≠ 2 * N + 2 := fun h => hne2 (Fin.ext h)
          omega
        let τ_fun : Fin (2 * N + 1) → Fin (2 * N + 1) := fun i =>
          ⟨(σ i.castSucc.castSucc).val, hmap_lt i⟩
        have hτ_inj : Function.Injective τ_fun := by
          intro i1 i2 heq
          have hfeq : σ i1.castSucc.castSucc = σ i2.castSucc.castSucc :=
            Fin.ext (Fin.mk.inj heq)
          exact Fin.castSucc_inj.mp (Fin.castSucc_inj.mp (σ.injective hfeq))
        let τ : Equiv.Perm (Fin (2 * N + 1)) :=
          Equiv.ofBijective τ_fun (Finite.injective_iff_bijective.mp hτ_inj)
        refine ⟨τ, Finset.mem_univ _, ?_⟩
        apply Equiv.ext
        intro k
        refine Fin.lastCases ?_ ?_ k
        · rw [liftPermLast_last]; exact h2.symm
        · intro k'
          refine Fin.lastCases ?_ ?_ k'
          · rw [liftPermLast_castSucc, liftPermLast_last]; exact h1.symm
          · intro i
            rw [liftPermLast_castSucc, liftPermLast_castSucc]
            ext; rfl
      · intro τ _
        unfold pfaffianTerm
        rw [sign_liftPermLast, sign_liftPermLast]
        have h0_eq : (0 : Fin (2 * (N + 1) + 1)) = (0 : Fin (2 * N + 1)).castSucc.castSucc := rfl
        rw [h0_eq, liftPermLast_castSucc, liftPermLast_castSucc]
        have hpz0_eq :
            pfaffianZeroFactor p_alt ((τ 0).castSucc.castSucc) =
              pfaffianZeroFactor p_prev (τ 0) := rfl
        rw [hpz0_eq, Fin.prod_univ_castSucc]
        have hlast1 : (⟨2 * (Fin.last N).val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) = u_odd := rfl
        have hlast2 : (⟨2 * (Fin.last N).val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) = w2 := rfl
        have hpf_last :
            pfaffianPairFactor p_alt
              (liftPermLast (liftPermLast τ) ⟨2 * (Fin.last N).val + 1, by omega⟩)
              (liftPermLast (liftPermLast τ) ⟨2 * (Fin.last N).val + 2, by omega⟩) = 1 := by
          rw [hlast1, hlast2, hlift_u τ, hlift_w τ]
          unfold pfaffianPairFactor
          rw [hp_uodd, hp_w2]
          have hlt2 : u_odd < w2 := by change 2 * N + 1 < 2 * N + 2; omega
          simp [hlt2]
        rw [hpf_last, mul_one]
        congr 1
        apply Finset.prod_congr rfl
        intro c _
        have hc1 :
            (⟨2 * c.castSucc.val + 1, by omega⟩ : Fin (2 * (N + 1) + 1)) =
              (⟨2 * c.val + 1, by omega⟩ : Fin (2 * N + 1)).castSucc.castSucc := rfl
        have hc2 :
            (⟨2 * c.castSucc.val + 2, by omega⟩ : Fin (2 * (N + 1) + 1)) =
              (⟨2 * c.val + 2, by omega⟩ : Fin (2 * N + 1)).castSucc.castSucc := rfl
        rw [hc1, hc2, liftPermLast_castSucc, liftPermLast_castSucc,
          liftPermLast_castSucc, liftPermLast_castSucc]
        rfl
    have hw0_ne_w2 : w0 ≠ w2 := ne_of_lt hw02
    have hsum_v :
        (∑ v : Fin (2 * (N + 1) + 1), ∑ σ ∈ T_v v, pfaffianTerm (N + 1) p_alt σ) =
          2 * pfaffianParitySum N p_prev := by
      have hsub2 : ({w0, w2} : Finset (Fin (2 * (N + 1) + 1))) ⊆ Finset.univ :=
        Finset.subset_univ _
      rw [← Finset.sum_subset hsub2]
      · rw [Finset.sum_insert (Finset.notMem_singleton.mpr hw0_ne_w2),
          Finset.sum_singleton, hv_w0_eq_w2, hv_w2_eq_prev, two_mul]
      · intro v _ hnot
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hv_zero v hnot.1 hnot.2
    rw [hpart_v, hsum_v]
    dsimp [p_prev]
    rw [pfaffianParitySum_alt N, Nat.factorial_succ]
    have hpow : (2 : ℤ) ^ (2 * (N + 1) + 1) = 4 * (2 : ℤ) ^ (2 * N + 1) := by
      have he : 2 * (N + 1) + 1 = (2 * N + 1) + 2 := by omega
      rw [he, pow_add]
      ring
    push_cast
    rw [hpow]
    ring

/-! ### Orthogonal Alternant Evaluation and Theorem 1B -/

/-- Product of pair transpositions `∏_{a : mask a} swap (2a+1) (2a+2)` in `S_{2N+1}`. -/
def pairMaskPerm {N : ℕ} (mask : Fin N → Bool) : Equiv.Perm (Fin (2 * N + 1)) :=
  Equiv.Perm.extendDomain (wreathPerm 1 mask) (Fin.succAboveEmb 0).toEquivRange

lemma pairMaskPerm_zero {N : ℕ} (mask : Fin N → Bool) :
    pairMaskPerm mask 0 = 0 := by
  unfold pairMaskPerm
  apply Equiv.Perm.extendDomain_apply_not_subtype
  rintro ⟨j, hj⟩
  exact Fin.succ_ne_zero j hj

lemma pairMaskPerm_succ {N : ℕ} (mask : Fin N → Bool) (j : Fin (2 * N)) :
    pairMaskPerm mask j.succ = (wreathPerm 1 mask j).succ := by
  unfold pairMaskPerm
  exact Equiv.Perm.extendDomain_apply_image (wreathPerm 1 mask)
    (Fin.succAboveEmb 0).toEquivRange j

lemma sign_pairMaskPerm {N : ℕ} (mask : Fin N → Bool) :
    (Equiv.Perm.sign (pairMaskPerm mask) : ℤ) =
      ∏ a : Fin N, (if mask a then (-1 : ℤ) else 1) := by
  unfold pairMaskPerm
  rw [Equiv.Perm.sign_extendDomain, sign_wreathPerm]

def orthQp (N : ℕ) {n : ℕ} (mu : Partition (2 * n)) : LPoly N :=
  let b := betaExp (2 * N + 1) mu
  ∑ σ : Equiv.Perm (Fin (2 * N + 1)),
    (Equiv.Perm.sign σ : ℤ) •
      ∏ a : Fin N,
        embedAxis a (chebU1 (b (σ ⟨2 * a.val + 1, by omega⟩) - b (σ ⟨2 * a.val + 2, by omega⟩)))

def orthQn (N : ℕ) {n : ℕ} (mu : Partition (2 * n)) : LPoly N :=
  let b := betaExp (2 * N + 1) mu
  ∑ σ : Equiv.Perm (Fin (2 * N + 1)),
    ((Equiv.Perm.sign σ : ℤ) * paritySign1 (b (σ 0))) •
      ∏ a : Fin N,
        embedAxis a (chebU1 (b (σ ⟨2 * a.val + 1, by omega⟩) - b (σ ⟨2 * a.val + 2, by omega⟩)))

lemma two_pow_orthEval_alternant_sum {N n : ℕ} (mu : Partition (2 * n))
    (hlen : mu.parts.length ≤ 2 * N + 1) :
    ((2 ^ N : ℕ) : LPoly N) * orthEvalPos N (alternant (2 * N + 1) mu) =
      (∏ a : Fin N, torusSin a 1) * orthQp N mu ∧
    ((2 ^ N : ℕ) : LPoly N) * orthEvalNeg N (alternant (2 * N + 1) mu) =
      (∏ a : Fin N, torusSin a 1) * orthQn N mu ∧
    ct (orthQp N mu + orthQn N mu) =
      if mu ∈ R_set (2 * N + 1) n then ((2 ^ (2 * N + 1) * N.factorial : ℕ) : ℤ) else 0 := by
  set b := betaExp (2 * N + 1) mu
  have hexpand_prod_common :
      ∀ σ : Equiv.Perm (Fin (2 * N + 1)),
        (∏ a : Fin N,
          (lvar a (b (σ ⟨2 * a.val + 1, by omega⟩) - b (σ ⟨2 * a.val + 2, by omega⟩)) -
           lvar a (-(b (σ ⟨2 * a.val + 1, by omega⟩) - b (σ ⟨2 * a.val + 2, by omega⟩))))) =
          ∑ mask : Fin N → Bool,
            (∏ a : Fin N, if mask a then (-1 : ℤ) else 1) •
              lmonom (orthExpHom N (fun i => b ((σ * pairMaskPerm mask) i))) 1 := by
    intro σ
    have hfactor : ∀ a : Fin N,
        lvar a (b (σ ⟨2 * a.val + 1, by omega⟩) - b (σ ⟨2 * a.val + 2, by omega⟩)) -
          lvar a (-(b (σ ⟨2 * a.val + 1, by omega⟩) - b (σ ⟨2 * a.val + 2, by omega⟩))) =
        ∑ bit : Bool,
          (if bit then (-1 : LPoly N) else 1) *
            lvar a (if bit then
              -(b (σ ⟨2 * a.val + 1, by omega⟩) - b (σ ⟨2 * a.val + 2, by omega⟩))
            else
              (b (σ ⟨2 * a.val + 1, by omega⟩) - b (σ ⟨2 * a.val + 2, by omega⟩))) := by
      intro a
      rw [Fintype.sum_bool]
      simp [sub_eq_add_neg, add_comm]
    simp_rw [hfactor]
    rw [Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro mask _
    rw [Finset.prod_mul_distrib, zsmul_eq_mul]
    congr 1
    · push_cast
      apply Finset.prod_congr rfl
      intro a _; cases mask a <;> simp
    · have hlmon :
          lmonom (orthExpHom N (fun i => b ((σ * pairMaskPerm mask) i))) 1 =
            ∏ a : Fin N, lvar a (orthExpHom N (fun i => b ((σ * pairMaskPerm mask) i)) a) := by
        have hd : orthExpHom N (fun i => b ((σ * pairMaskPerm mask) i)) =
            ∑ a : Fin N, Pi.single a (orthExpHom N (fun i => b ((σ * pairMaskPerm mask) i)) a) := by
          ext c; simp
        conv_lhs => rw [hd]
        rw [lmonom_sum_one]
        rfl
      rw [hlmon]
      apply Finset.prod_congr rfl
      intro a _
      congr 1
      simp only [orthExpHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
        Equiv.Perm.coe_mul, Function.comp_apply]
      have hs1 : (⟨2 * a.val + 1, by omega⟩ : Fin (2 * N + 1)) =
          (⟨2 * a.val, by omega⟩ : Fin (2 * N)).succ := rfl
      have hs2 : (⟨2 * a.val + 2, by omega⟩ : Fin (2 * N + 1)) =
          (⟨2 * a.val + 1, by omega⟩ : Fin (2 * N)).succ := rfl
      rw [hs1, hs2, pairMaskPerm_succ, pairMaskPerm_succ, wreathPerm_even, wreathPerm_odd]
      cases mask a
      · simp
      · simp
  have hcheb_common :
      ∀ (σ : Equiv.Perm (Fin (2 * N + 1))) (c : ℤ),
        (∏ a : Fin N, torusSin a 1) *
          (c • ∏ a : Fin N, embedAxis a
            (chebU1 (b (σ ⟨2 * a.val + 1, by omega⟩) - b (σ ⟨2 * a.val + 2, by omega⟩)))) =
          c • ∏ a : Fin N,
            (lvar a (b (σ ⟨2 * a.val + 1, by omega⟩) - b (σ ⟨2 * a.val + 2, by omega⟩)) -
             lvar a (-(b (σ ⟨2 * a.val + 1, by omega⟩) - b (σ ⟨2 * a.val + 2, by omega⟩)))) := by
    intro σ c
    rw [mul_smul_comm, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro a _
    have hsin_emb : torusSin a 1 = embedAxis a (torusSin 0 1) := by
      unfold torusSin
      rw [map_sub, embedAxis_lvar, embedAxis_lvar]
    rw [hsin_emb, ← map_mul, torusSin1_mul_chebU1, map_sub, embedAxis_lvar, embedAxis_lvar]
  refine ⟨?_, ?_, ?_⟩
  · have hmask_sum :
        ((2 ^ N : ℕ) : LPoly N) * orthEvalPos N (alternant (2 * N + 1) mu) =
          ∑ mask : Fin N → Bool,
            ∑ σ : Equiv.Perm (Fin (2 * N + 1)),
              orthEvalPos N ((Equiv.Perm.sign (σ * pairMaskPerm mask) : ℤ) •
                lmonom (fun i => b ((σ * pairMaskPerm mask) i)) 1) := by
      have hcard : ((2 ^ N : ℕ) : LPoly N) * orthEvalPos N (alternant (2 * N + 1) mu) =
          ∑ _mask : Fin N → Bool, orthEvalPos N (alternant (2 * N + 1) mu) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
      rw [hcard]
      apply Finset.sum_congr rfl
      intro mask _
      unfold alternant
      rw [map_sum]
      exact (Fintype.sum_equiv (Equiv.mulRight (pairMaskPerm mask)) _ _ (fun _ => rfl)).symm
    rw [hmask_sum, Finset.sum_comm]
    unfold orthQp
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [hcheb_common, hexpand_prod_common, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro mask _
    rw [zsmul_eq_mul, map_mul, map_intCast, orthEvalPos_lmonom, ← zsmul_eq_mul,
      smul_smul, Equiv.Perm.sign_mul, Units.val_mul, sign_pairMaskPerm]
  · have hmask_sum :
        ((2 ^ N : ℕ) : LPoly N) * orthEvalNeg N (alternant (2 * N + 1) mu) =
          ∑ mask : Fin N → Bool,
            ∑ σ : Equiv.Perm (Fin (2 * N + 1)),
              orthEvalNeg N ((Equiv.Perm.sign (σ * pairMaskPerm mask) : ℤ) •
                lmonom (fun i => b ((σ * pairMaskPerm mask) i)) 1) := by
      have hcard : ((2 ^ N : ℕ) : LPoly N) * orthEvalNeg N (alternant (2 * N + 1) mu) =
          ∑ _mask : Fin N → Bool, orthEvalNeg N (alternant (2 * N + 1) mu) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul]
      rw [hcard]
      apply Finset.sum_congr rfl
      intro mask _
      unfold alternant
      rw [map_sum]
      exact (Fintype.sum_equiv (Equiv.mulRight (pairMaskPerm mask)) _ _ (fun _ => rfl)).symm
    rw [hmask_sum, Finset.sum_comm]
    unfold orthQn
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro σ _
    rw [hcheb_common, hexpand_prod_common, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro mask _
    rw [zsmul_eq_mul, map_mul, map_intCast, orthEvalNeg_lmonom, ← zsmul_eq_mul,
      smul_smul, smul_smul, Equiv.Perm.sign_mul, Units.val_mul, sign_pairMaskPerm]
    congr 1
    have h0_app : b ((σ * pairMaskPerm mask) 0) = betaExp (2 * N + 1) mu (σ 0) := by
      change b (σ (pairMaskPerm mask 0)) = b (σ 0)
      rw [pairMaskPerm_zero]
    rw [h0_app]
    ring
  · let p_mu : Fin (2 * N + 1) → Bool := fun i => decide (b i % 2 = 0)
    have hct_eq_pfaff : ct (orthQp N mu + orthQn N mu) = pfaffianParitySum N p_mu := by
      unfold orthQp orthQn
      dsimp only
      rw [← Finset.sum_add_distrib, ct_sum]
      unfold pfaffianParitySum
      apply Finset.sum_congr rfl
      intro σ _
      rw [← add_smul]
      have hct_smul : ∀ (c : ℤ) (P : LPoly N), ct (c • P) = c * ct P := fun _ _ => rfl
      rw [hct_smul, ct_prod_embedAxis]
      unfold pfaffianTerm pfaffianZeroFactor
      congr 1
      · dsimp [p_mu, paritySign1, b]
        by_cases h0 : betaExp (2 * N + 1) mu (σ 0) % 2 = 0
        · simp only [h0, decide_true, ↓reduceIte]; ring
        · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]; ring
      · apply Finset.prod_congr rfl
        intro a _
        rw [ct_chebU1]
        unfold pfaffianPairFactor
        set x := σ ⟨2 * a.val + 1, by omega⟩
        set y := σ ⟨2 * a.val + 2, by omega⟩
        have hxy : x ≠ y := σ.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
        have hanti := betaExp_strictAnti (2 * N + 1) mu
        have hlt_iff : (0 < b x - b y) ↔ (x < y) := by
          rcases lt_or_gt_of_ne hxy with hlt | hgt
          · have h1 : b y < b x := hanti hlt
            exact ⟨fun _ => hlt, fun _ => by omega⟩
          · have h1 : b x < b y := hanti hgt
            exact ⟨fun _ => by omega, fun h => False.elim (lt_asymm h hgt)⟩
        have hpar_iff : ((b x - b y) % 2 ≠ 0) ↔ (p_mu x ≠ p_mu y) := by
          dsimp [p_mu]
          by_cases hx : b x % 2 = 0 <;> by_cases hy : b y % 2 = 0
          · have hd : (b x - b y) % 2 = 0 := by omega
            simp [hx, hy, hd]
          · have hd : (b x - b y) % 2 ≠ 0 := by omega
            simp [hx, hy, hd]
          · have hd : (b x - b y) % 2 ≠ 0 := by omega
            simp [hx, hy, hd]
          · have hd : (b x - b y) % 2 = 0 := by omega
            simp [hx, hy, hd]
        dsimp [b] at hlt_iff hpar_iff
        by_cases hp : p_mu x ≠ p_mu y
        · have hp' : (betaExp (2 * N + 1) mu x - betaExp (2 * N + 1) mu y) % 2 ≠ 0 :=
            hpar_iff.mpr hp
          simp only [ne_eq, hp', hp, not_false_eq_true, ↓reduceIte]
          by_cases hlt : x < y
          · have hlt' : 0 < betaExp (2 * N + 1) mu x - betaExp (2 * N + 1) mu y :=
              hlt_iff.mpr hlt
            simp only [hlt, hlt', ↓reduceIte]
          · have hnlt : ¬ (0 < betaExp (2 * N + 1) mu x - betaExp (2 * N + 1) mu y) :=
              fun h => hlt (hlt_iff.mp h)
            simp only [hlt, hnlt, ↓reduceIte]
        · have hp' : ¬ ((betaExp (2 * N + 1) mu x - betaExp (2 * N + 1) mu y) % 2 ≠ 0) :=
            fun h => hp (hpar_iff.mp h)
          push Not at hp hp'
          simp only [ne_eq, hp, hp', not_true_eq_false, ↓reduceIte]
    rw [hct_eq_pfaff]
    have hmem_iff :
        mu ∈ R_set (2 * N + 1) n ↔ (p_mu = fun i => decide (Even i.val)) := by
      simp only [R_set, Finset.mem_filter, Finset.mem_univ, true_and]
      have hb_mod : ∀ i : Fin (2 * N + 1),
          (b i % 2 = 0) ↔ (Even (mu.get i.val) ↔ Even i.val) := by
        intro i
        dsimp [b, betaExp]
        have hi := i.isLt
        have hev_nat : ∀ m : ℕ, Even m ↔ m % 2 = 0 := by
          intro m
          constructor
          · rintro ⟨r, hr⟩; omega
          · intro hm; exact ⟨m / 2, by omega⟩
        rw [hev_nat, hev_nat]
        omega
      constructor
      · rintro ⟨_, hev_parts⟩
        ext i
        dsimp [p_mu]
        have hev_get : Even (mu.get i.val) := by
          by_cases hi_lt : i.val < mu.parts.length
          · have hg : mu.get i.val = mu.parts[i.val] := by simp [Partition.get, hi_lt]
            rw [hg]
            exact hev_parts _ (List.getElem_mem hi_lt)
          · rw [mu.get_eq_zero_of_le (Nat.not_lt.mp hi_lt)]
            exact ⟨0, rfl⟩
        simp only [decide_eq_decide]
        rw [hb_mod i]
        exact ⟨fun h => h.mp hev_get, fun h => ⟨fun _ => h, fun _ => hev_get⟩⟩
      · intro hp_eq
        refine ⟨hlen, fun x hx => ?_⟩
        obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hx
        have hi_fin : idx < 2 * N + 1 := lt_of_lt_of_le hidx_lt hlen
        have h1 := congrFun hp_eq ⟨idx, hi_fin⟩
        dsimp [p_mu] at h1
        simp only [decide_eq_decide] at h1
        have hget : mu.get idx = mu.parts[idx] := by simp [Partition.get, hidx_lt]
        rw [← hget]
        by_cases hev_idx : Even idx
        · exact ((hb_mod ⟨idx, hi_fin⟩).mp (h1.mpr hev_idx)).mpr hev_idx
        · have hnb : ¬ (b ⟨idx, hi_fin⟩ % 2 = 0) := fun hb0 => hev_idx (h1.mp hb0)
          by_contra hnot_get
          apply hnb
          exact (hb_mod ⟨idx, hi_fin⟩).mpr ⟨fun hg => False.elim (hnot_get hg),
            fun hi => False.elim (hev_idx hi)⟩
    split_ifs with hmem
    · rw [hmem_iff.mp hmem, pfaffianParitySum_alt]
    · exact pfaffianParitySum_eq_zero_of_not_alt p_mu (mt hmem_iff.mpr hmem)

/-- **Theorem 1B (Orthogonal Weyl Constant-Term Formula)**:
For every `N ≥ 0` and every partition `λ ⊢ n`,
`(2^N · N!) · amdeberhanLHS N λ = ct [ Δ_{B_N}(u) · ∏_{k ∈ λ} (τ_k(u)^2 + 2 τ_k(u) - τ_{2k}(u)) ]`. -/
theorem amdeberhanLHS_eq_orthogonal_ct (N : ℕ) {n : ℕ} (lam : Partition n) :
    ((2 ^ N * N.factorial : ℕ) : ℤ) * amdeberhanLHS N lam =
      ct (orthogonalKernel N * (lam.parts.map (orthogonalFactor N)).prod) := by
  have hswap :
      amdeberhanLHS N lam =
        ∑ mu ∈ R_set (2 * N + 1) n,
          ((Ev lam).map (fun tl => (-1 : ℤ) ^ tl.parts.length * chi mu tl)).sum := by
    unfold amdeberhanLHS
    induction (Ev lam) using Multiset.induction_on with
    | empty => simp
    | cons tl s ih => simp [ih, Finset.sum_add_distrib]
  rw [hswap]
  set m := 2 * N + 1
  set F : LPoly m := (lam.parts.map (fun k => 2 * e2Power m k)).prod
  have hF_eq : F = (2 : LPoly m) ^ lam.parts.length * (lam.parts.map (e2Power m)).prod :=
    (two_pow_mul_map_prod (e2Power m) lam.parts).symm
  have hF_sym : IsSymmPoly m F := by
    dsimp [F]
    apply isSymmPoly_listProd
    intro P hP
    rw [List.mem_map] at hP
    rcases hP with ⟨k, _, rfl⟩
    intro σ
    rw [map_mul, map_ofNat, isSymmPoly_e2Power]
  have hF_hom : IsHomogNonneg m (2 * n) F := by
    rw [← lam.sum_eq]
    dsimp [F]
    apply isHomogNonneg_map_prod
    intro k
    rw [two_mul (e2Power m k)]
    exact isHomogNonneg_add (isHomogNonneg_e2Power m k) (isHomogNonneg_e2Power m k)
  have hweyl := vdmPoly_mul_symm_eq_sum_alternant F hF_sym hF_hom
  have hmap_orth_list : ∀ L : List ℕ,
      orthEvalPos N ((L.map (fun k => 2 * e2Power m k)).prod) =
        (L.map (orthogonalFactor N)).prod := by
    intro L
    induction L with
    | nil => simp
    | cons k tl ih =>
      rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons,
        map_mul, orthEvalPos_two_mul_e2Power, ih]
  have hstair_parity : ∀ K : ℕ,
      paritySign1 (staircaseSum (2 * K + 1) : ℤ) = (-1 : ℤ) ^ K := by
    intro K
    have hstair_formula : ∀ M : ℕ, 2 * staircaseSum M = M * (M - 1) := by
      intro M
      induction M with
      | zero => simp [staircaseSum]
      | succ M' ih =>
        have hstep : staircaseSum (M' + 1) = M' + staircaseSum M' := by
          unfold staircaseSum
          rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
          congr 1
          apply Finset.sum_congr rfl
          intro i _; omega
        rw [hstep, Nat.mul_add, ih]
        cases M' with
        | zero => simp
        | succ M'' =>
          simp only [Nat.add_sub_cancel]
          ring
    have hval : staircaseSum (2 * K + 1) = K * (2 * K + 1) := by
      have h2 := hstair_formula (2 * K + 1)
      simp only [Nat.add_sub_cancel] at h2
      have h3 : (2 * K + 1) * (2 * K) = 2 * (K * (2 * K + 1)) := by ring
      omega
    rw [hval]
    unfold paritySign1
    by_cases hk : K % 2 = 0
    · obtain ⟨r, hr⟩ : ∃ r, K = 2 * r := ⟨K / 2, by omega⟩
      subst hr
      have hmod0 : ((2 * r * (2 * (2 * r) + 1) : ℕ) : ℤ) % 2 = 0 := by
        have : ((2 * r * (2 * (2 * r) + 1) : ℕ) : ℤ) = 2 * ((r * (4 * r + 1) : ℕ) : ℤ) := by
          push_cast; ring
        rw [this]; omega
      simp only [hmod0, ↓reduceIte]
      rw [pow_mul]
      norm_num
    · obtain ⟨r, hr⟩ : ∃ r, K = 2 * r + 1 := ⟨K / 2, by omega⟩
      subst hr
      have hmod1 : (((2 * r + 1) * (2 * (2 * r + 1) + 1) : ℕ) : ℤ) % 2 ≠ 0 := by
        have : (((2 * r + 1) * (2 * (2 * r + 1) + 1) : ℕ) : ℤ) =
            2 * ((4 * r * r + 5 * r + 1 : ℕ) : ℤ) + 1 := by
          push_cast; ring
        rw [this]; omega
      simp only [hmod1, ↓reduceIte]
      rw [pow_succ, pow_mul]
      norm_num
  have htwist_sin_prod :
      twistPoly (fun _ : Fin N => true) (∏ a : Fin N, torusSin a 1) =
        (-1 : LPoly N) ^ N * ∏ a : Fin N, torusSin a 1 := by
    have hconst : (-1 : LPoly N) ^ N = ∏ _a : Fin N, (-1 : LPoly N) := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [map_prod, hconst, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    unfold torusSin
    rw [map_sub, twistPoly_lvar, twistPoly_lvar]
    have hp1 : paritySign1 1 = -1 := rfl
    have hpm1 : paritySign1 (-1) = -1 := rfl
    simp only [↓reduceIte, hp1, hpm1]
    push_cast
    ring
  set P_orth : LPoly N := orthogonalKernel N * (lam.parts.map (orthogonalFactor N)).prod
  have hpos_lhs :
      orthEvalPos N (vdmPoly m * F) = (∏ a : Fin N, torusSin a 1) * P_orth := by
    rw [map_mul, orthEvalPos_vdmPoly, hmap_orth_list]
    dsimp [P_orth]
    ring
  have hneg_lhs :
      orthEvalNeg N (vdmPoly m * F) =
        (∏ a : Fin N, torusSin a 1) * twistPoly (fun _ : Fin N => true) P_orth := by
    rw [orthEvalNeg_eq_twist_orthEvalPos_twist, map_mul,
      twist_all_homog (isHomogNonneg_vdmPoly m), twist_all_homog hF_hom]
    have hpF : paritySign1 ((2 * n : ℕ) : ℤ) = 1 := by
      unfold paritySign1
      have h0 : ((2 * n : ℕ) : ℤ) % 2 = 0 := by omega
      simp only [h0, ↓reduceIte]
    rw [hpF, one_smul, hstair_parity N, zsmul_eq_mul, mul_assoc, map_mul, map_intCast,
      hpos_lhs, map_mul, map_intCast, map_mul, htwist_sin_prod]
    push_cast
    have hinv : (-1 : LPoly N) ^ N * (-1 : LPoly N) ^ N = 1 := by
      rw [← mul_pow]; norm_num
    calc
      (-1 : LPoly N) ^ N *
          (((-1 : LPoly N) ^ N * ∏ a : Fin N, torusSin a 1) *
            twistPoly (fun _ : Fin N => true) P_orth)
        = ((-1 : LPoly N) ^ N * (-1 : LPoly N) ^ N) *
            ((∏ a : Fin N, torusSin a 1) * twistPoly (fun _ : Fin N => true) P_orth) := by ring
      _ = (∏ a : Fin N, torusSin a 1) * twistPoly (fun _ : Fin N => true) P_orth := by
            rw [hinv, one_mul]
  let S_len := (Finset.univ : Finset (Partition (2 * n))).filter (fun mu => mu.parts.length ≤ m)
  have hQp_spec : ∀ mu ∈ S_len,
      ((2 ^ N : ℕ) : LPoly N) * orthEvalPos N (alternant m mu) =
        (∏ a : Fin N, torusSin a 1) * orthQp N mu := by
    intro mu hmu
    exact (two_pow_orthEval_alternant_sum mu (Finset.mem_filter.mp hmu).2).1
  have hQn_spec : ∀ mu ∈ S_len,
      ((2 ^ N : ℕ) : LPoly N) * orthEvalNeg N (alternant m mu) =
        (∏ a : Fin N, torusSin a 1) * orthQn N mu := by
    intro mu hmu
    exact (two_pow_orthEval_alternant_sum mu (Finset.mem_filter.mp hmu).2).2.1
  have hQct_spec : ∀ mu ∈ S_len,
      ct (orthQp N mu + orthQn N mu) =
        if mu ∈ R_set (2 * N + 1) n then ((2 ^ (2 * N + 1) * N.factorial : ℕ) : ℤ) else 0 := by
    intro mu hmu
    exact (two_pow_orthEval_alternant_sum mu (Finset.mem_filter.mp hmu).2).2.2
  have hpos_eq :
      ((2 ^ N : ℕ) : LPoly N) * P_orth =
        ∑ mu ∈ S_len, ct (invPartMonom m mu * vdmRatio m * F) • orthQp N mu := by
    apply prod_torusSin_mul_cancel
    calc
      (∏ a : Fin N, torusSin a 1) * (((2 ^ N : ℕ) : LPoly N) * P_orth)
        = ((2 ^ N : ℕ) : LPoly N) * ((∏ a : Fin N, torusSin a 1) * P_orth) := by ring
      _ = ((2 ^ N : ℕ) : LPoly N) * orthEvalPos N (vdmPoly m * F) := by rw [← hpos_lhs]
      _ = ∑ mu ∈ S_len,
            ct (invPartMonom m mu * vdmRatio m * F) •
              (((2 ^ N : ℕ) : LPoly N) * orthEvalPos N (alternant m mu)) := by
            rw [hweyl, map_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro mu _
            rw [zsmul_eq_mul, map_mul, map_intCast, ← zsmul_eq_mul, mul_smul_comm]
      _ = (∏ a : Fin N, torusSin a 1) *
            ∑ mu ∈ S_len, ct (invPartMonom m mu * vdmRatio m * F) • orthQp N mu := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro mu hmu
            rw [hQp_spec mu hmu, mul_smul_comm]
  have hneg_eq :
      ((2 ^ N : ℕ) : LPoly N) * twistPoly (fun _ : Fin N => true) P_orth =
        ∑ mu ∈ S_len, ct (invPartMonom m mu * vdmRatio m * F) • orthQn N mu := by
    apply prod_torusSin_mul_cancel
    calc
      (∏ a : Fin N, torusSin a 1) *
          (((2 ^ N : ℕ) : LPoly N) * twistPoly (fun _ : Fin N => true) P_orth)
        = ((2 ^ N : ℕ) : LPoly N) *
            ((∏ a : Fin N, torusSin a 1) * twistPoly (fun _ : Fin N => true) P_orth) := by ring
      _ = ((2 ^ N : ℕ) : LPoly N) * orthEvalNeg N (vdmPoly m * F) := by rw [← hneg_lhs]
      _ = ∑ mu ∈ S_len,
            ct (invPartMonom m mu * vdmRatio m * F) •
              (((2 ^ N : ℕ) : LPoly N) * orthEvalNeg N (alternant m mu)) := by
            rw [hweyl, map_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro mu _
            rw [zsmul_eq_mul, map_mul, map_intCast, ← zsmul_eq_mul, mul_smul_comm]
      _ = (∏ a : Fin N, torusSin a 1) *
            ∑ mu ∈ S_len, ct (invPartMonom m mu * vdmRatio m * F) • orthQn N mu := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro mu hmu
            rw [hQn_spec mu hmu, mul_smul_comm]
  have hct_nat : ∀ (k : ℕ) (Q : LPoly N), ct ((k : LPoly N) * Q) = (k : ℤ) * ct Q := by
    intro k Q
    have : ((k : LPoly N) * Q) = (k : ℤ) • Q := by rw [zsmul_eq_mul]; push_cast; rfl
    rw [this]; rfl
  have hct_smul : ∀ (c : ℤ) (Q : LPoly N), ct (c • Q) = c * ct Q := fun _ _ => rfl
  have hsum_ct :
      (2 ^ (N + 1) : ℤ) * ct P_orth =
        ((2 ^ (2 * N + 1) * N.factorial : ℕ) : ℤ) *
          ∑ mu ∈ R_set (2 * N + 1) n,
            ((Ev lam).map (fun tl => (-1 : ℤ) ^ tl.parts.length * chi mu tl)).sum := by
    have hadd := congrArg ct (congrArg₂ (· + ·) hpos_eq hneg_eq)
    rw [ct_add, hct_nat, hct_nat, ct_twistPoly] at hadd
    have hlhs_add : ((2 ^ N : ℕ) : ℤ) * ct P_orth + ((2 ^ N : ℕ) : ℤ) * ct P_orth =
        (2 ^ (N + 1) : ℤ) * ct P_orth := by
      push_cast; rw [pow_succ]; ring
    rw [hlhs_add, ← Finset.sum_add_distrib, ct_sum] at hadd
    rw [hadd]
    have hsub : R_set (2 * N + 1) n ⊆ S_len := by
      intro mu hmu
      simp only [R_set, S_len, Finset.mem_filter] at hmu ⊢
      exact ⟨hmu.1, hmu.2.1⟩
    have hrhs_collapse :
        (∑ x ∈ S_len,
          ct (ct (invPartMonom m x * vdmRatio m * F) • orthQp N x +
              ct (invPartMonom m x * vdmRatio m * F) • orthQn N x)) =
          ∑ mu ∈ R_set (2 * N + 1) n,
            ((2 ^ (2 * N + 1) * N.factorial : ℕ) : ℤ) *
              ((Ev lam).map (fun tl => (-1 : ℤ) ^ tl.parts.length * chi mu tl)).sum := by
      rw [← Finset.sum_subset hsub]
      · apply Finset.sum_congr rfl
        intro mu hmu
        have hlen : mu.parts.length ≤ m := (Finset.mem_filter.mp (hsub hmu)).2
        rw [← smul_add, hct_smul, hQct_spec mu (hsub hmu)]
        simp only [hmu, ↓reduceIte]
        have hpull :
            ct (invPartMonom m mu * vdmRatio m * F) =
              ((Ev lam).map (fun tl => (-1 : ℤ) ^ tl.parts.length * chi mu tl)).sum := by
          rw [hF_eq, sum_Ev_signed_chi_eq_ct lam mu hlen]
          have h2 :
              invPartMonom m mu * vdmRatio m *
                ((2 : LPoly m) ^ lam.parts.length * (lam.parts.map (e2Power m)).prod) =
              (2 ^ lam.parts.length : ℤ) •
                (invPartMonom m mu * vdmRatio m * (lam.parts.map (e2Power m)).prod) := by
            rw [zsmul_eq_mul]; push_cast; ring
          rw [h2]; rfl
        rw [hpull, mul_comm]
      · intro mu hmu hnotR
        rw [← smul_add, hct_smul, hQct_spec mu hmu]
        simp only [hnotR, ↓reduceIte, mul_zero]
    rw [hrhs_collapse, ← Finset.mul_sum]
  have hfactor :
      ((2 ^ (2 * N + 1) * N.factorial : ℕ) : ℤ) =
        (2 ^ (N + 1) : ℤ) * ((2 ^ N * N.factorial : ℕ) : ℤ) := by
    push_cast
    have hexp : 2 * N + 1 = (N + 1) + N := by omega
    rw [hexp, pow_add]
    ring
  rw [hfactor, mul_assoc] at hsum_ct
  have h2pos : (2 ^ (N + 1) : ℤ) ≠ 0 := by positivity
  exact (mul_left_cancel₀ h2pos hsum_ct).symm

end SymmetricRiordanEv
