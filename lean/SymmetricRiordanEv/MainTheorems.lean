module

public import SymmetricRiordanEv.WeylDuality

@[expose] public noncomputable section

/-!
# Main Partition-Wise Theorems: Resolutions of Conjecture 2.3 and Question 2.2

Building on the Orthogonal–Symplectic Weyl Constant-Term Duality (`WeylDuality.lean`), Character
Duality (`CharacterDuality.lean`), and First-Row Vanishing (`WestremEv.lean`), this module proves:

1. **Theorem 2 (`conjecture_2_3_all_partitions`, `conjecture_2_3_two_row_form`,
   `conjecture_2_3_closed_ct`, `conjecture_2_3_scale_invariance`)**:
   Complete proof of Conjecture 2.3 of Hemmer, Straub, and Westrem (*Electron. J. Combin.* 33(1),
   2026, Paper P1.57) for **all** partitions `λ ⊢ n`, together with the explicit univariate constant-term
   formula `2^{ℓ(λ)} ct[(1 - u) ∏_{k ∈ λ} (u^{-k} + 1 + u^k)]` and universal scale invariance
   `amdeberhanLHS 1 (c • η) = 2^{ℓ(η)} ct[∏_{k ∈ η} (u^{-k} + 1 + u^k)]` for all `c ≥ 2` and all
   partitions `η`.
2. **Theorem 3 (`question_2_2_N2_all_partitions`, `question_2_1_N2_all_n`)**:
   Complete affirmative proof of Question 2.2 and Question 2.1 at `N = 2` for **all** partitions
   `λ ⊢ n` via the injective `B_2 ≅ C_2` (`𝔰𝔬₅ ≅ 𝔰𝔭₄`) root-lattice transformation
   `(e₀, e₁) ↦ (e₀ + e₁, e₀ - e₁)`.
3. **Theorem 4 (`amdeberhan_eq_below_threshold`, `counterexample_N_ge_3`,
   `universal_partition_dichotomy`)**:
   Sharp universal threshold `n ≤ 2N + 1` for all `N ≥ 0` and `λ ⊢ n`, exact universal
   discrepancy `LHS(λ_N, N) - RHS(λ_N, N) = +8` (`LHS = 0`, `RHS = -8`) on
   `λ_N = (2N - 1, 2, 1) ⊢ 2N + 2` for all `N ≥ 3`, and the complete classification dichotomy:
   for `N ≥ 1`, universal partition-wise equality holds if and only if `N = 1 ∨ N = 2`.
-/

namespace SymmetricRiordanEv

/-! ## 1. Injective Lattice Homomorphisms Preserve Constant Terms -/

/-- Ring endomorphism of `LPoly N` induced by an additive lattice endomorphism of `Fin N → ℤ`. -/
def mapLattice {N : ℕ} (A : (Fin N → ℤ) →+ (Fin N → ℤ)) : LPoly N →+* LPoly N :=
  AddMonoidAlgebra.mapDomainRingHom ℤ A

lemma mapLattice_lmonom {N : ℕ} (A : (Fin N → ℤ) →+ (Fin N → ℤ))
    (e : Fin N → ℤ) (c : ℤ) :
    mapLattice A (lmonom e c) = lmonom (A e) c := by
  unfold mapLattice lmonom
  simp

lemma mapLattice_lvar {N : ℕ} (A : (Fin N → ℤ) →+ (Fin N → ℤ))
    (a : Fin N) (d : ℤ) :
    mapLattice A (lvar a d) = lmonom (A (Pi.single a d)) 1 := by
  unfold lvar
  exact mapLattice_lmonom A (Pi.single a d) 1

/-- Any injective lattice homomorphism `A : ℤ^N →+ ℤ^N` preserves constant terms on `LPoly N`. -/
theorem ct_mapLattice_of_injective {N : ℕ} (A : (Fin N → ℤ) →+ (Fin N → ℤ))
    (hA : Function.Injective A) (P : LPoly N) :
    ct (mapLattice A P) = ct P := by
  unfold ct mapLattice
  have h0 : (0 : Fin N → ℤ) = A 0 := (map_zero A).symm
  conv_lhs => rw [h0]
  exact mapDomain_apply_of_injective hA P.coeff 0

lemma map_listProd {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S) :
    ∀ (L : List R), f L.prod = (L.map f).prod
  | [] => map_one f
  | x :: tl => by
    simp only [List.prod_cons, List.map_cons, map_mul, map_listProd f tl]

/-! ## 2. Theorem 2: Complete Proof of Conjecture 2.3 (`N = 1`) and Scale Invariance -/

/-- Univariate trinomial factor `u^{-k} + 1 + u^k` in `LPoly 1`. -/
def trinomFactor1 (k : ℕ) : LPoly 1 :=
  lvar 0 (-(k : ℤ)) + 1 + lvar 0 (k : ℤ)

/-- Lattice doubling homomorphism `e ↦ 2e` on `Fin 1 → ℤ`. -/
def doubleLattice1 : (Fin 1 → ℤ) →+ (Fin 1 → ℤ) where
  toFun e i := 2 * e i
  map_zero' := by ext i; simp
  map_add' e1 e2 := by ext i; simp [mul_add]

lemma doubleLattice1_injective : Function.Injective doubleLattice1 := by
  intro e1 e2 h
  ext i
  have h0 := congrFun h i
  dsimp [doubleLattice1] at h0
  omega

lemma mapLattice_doubleLattice1_lvar (d : ℤ) :
    mapLattice doubleLattice1 (lvar 0 d) = lvar 0 (2 * d) := by
  rw [mapLattice_lvar]
  unfold lvar lmonom
  congr 1
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [doubleLattice1]

lemma weylCrossKernel_one : weylCrossKernel 1 = 1 := by
  unfold weylCrossKernel
  apply Finset.prod_eq_one
  intro p hp
  exfalso
  rw [Finset.mem_filter] at hp
  have heq : p.1 = p.2 := Subsingleton.elim p.1 p.2
  exact (lt_irrefl p.1) (heq ▸ hp.2)

lemma tauPower_one (r : ℕ) :
    tauPower 1 r = lvar 0 (r : ℤ) + lvar 0 (-(r : ℤ)) := by
  unfold tauPower torusCos
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i; simp [Subsingleton.elim i 0]
  rw [huniv, Finset.sum_singleton]

lemma orthogonalKernel_one :
    orthogonalKernel 1 = 2 - lvar 0 1 - lvar 0 (-1) := by
  unfold orthogonalKernel torusCos
  rw [weylCrossKernel_one, mul_one]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i; simp [Subsingleton.elim i 0]
  rw [huniv, Finset.prod_singleton]
  ring

lemma symplecticKernel_one :
    symplecticKernel 1 = 2 - lvar 0 2 - lvar 0 (-2) := by
  unfold symplecticKernel torusCos
  rw [weylCrossKernel_one, mul_one]
  have huniv : (Finset.univ : Finset (Fin 1)) = {0} := by
    ext i; simp [Subsingleton.elim i 0]
  rw [huniv, Finset.prod_singleton]
  ring

lemma orthogonalFactor_one (k : ℕ) :
    orthogonalFactor 1 k = 2 * trinomFactor1 k := by
  unfold orthogonalFactor trinomFactor1
  rw [tauPower_one, tauPower_one]
  have hpos : lvar (0 : Fin 1) (k : ℤ) * lvar 0 (k : ℤ) = lvar 0 (((2 * k : ℕ) : ℤ)) := by
    rw [lvar_mul_same]; congr 1; push_cast; ring
  have hneg : lvar (0 : Fin 1) (-(k : ℤ)) * lvar 0 (-(k : ℤ)) = lvar 0 (-((2 * k : ℕ) : ℤ)) := by
    rw [lvar_mul_same]; congr 1; push_cast; ring
  have hinv : lvar (0 : Fin 1) (k : ℤ) * lvar 0 (-(k : ℤ)) = 1 := lvar_mul_inv 0 (k : ℤ)
  calc
    (lvar 0 (k : ℤ) + lvar 0 (-(k : ℤ))) ^ 2 +
        2 * (lvar 0 (k : ℤ) + lvar 0 (-(k : ℤ))) -
        (lvar 0 (((2 * k : ℕ) : ℤ)) + lvar 0 (-((2 * k : ℕ) : ℤ)))
      = lvar 0 (k : ℤ) * lvar 0 (k : ℤ) +
          2 * (lvar 0 (k : ℤ) * lvar 0 (-(k : ℤ))) +
          lvar 0 (-(k : ℤ)) * lvar 0 (-(k : ℤ)) +
          2 * (lvar 0 (k : ℤ) + lvar 0 (-(k : ℤ))) -
          (lvar 0 (((2 * k : ℕ) : ℤ)) + lvar 0 (-((2 * k : ℕ) : ℤ))) := by ring
    _ = 2 * (lvar 0 (-(k : ℤ)) + 1 + lvar 0 (k : ℤ)) := by
          rw [hpos, hneg, hinv]; ring

lemma symplecticFactor_one (k : ℕ) :
    symplecticFactor 1 k = 2 * trinomFactor1 (2 * k) := by
  unfold symplecticFactor trinomFactor1
  rw [tauPower_one, tauPower_one]
  have hpos : lvar (0 : Fin 1) (k : ℤ) * lvar 0 (k : ℤ) = lvar 0 (((2 * k : ℕ) : ℤ)) := by
    rw [lvar_mul_same]; congr 1; push_cast; ring
  have hneg : lvar (0 : Fin 1) (-(k : ℤ)) * lvar 0 (-(k : ℤ)) = lvar 0 (-((2 * k : ℕ) : ℤ)) := by
    rw [lvar_mul_same]; congr 1; push_cast; ring
  have hinv : lvar (0 : Fin 1) (k : ℤ) * lvar 0 (-(k : ℤ)) = 1 := lvar_mul_inv 0 (k : ℤ)
  calc
    (lvar 0 (k : ℤ) + lvar 0 (-(k : ℤ))) ^ 2 +
        (lvar 0 (((2 * k : ℕ) : ℤ)) + lvar 0 (-((2 * k : ℕ) : ℤ)))
      = lvar 0 (k : ℤ) * lvar 0 (k : ℤ) +
          2 * (lvar 0 (k : ℤ) * lvar 0 (-(k : ℤ))) +
          lvar 0 (-(k : ℤ)) * lvar 0 (-(k : ℤ)) +
          (lvar 0 (((2 * k : ℕ) : ℤ)) + lvar 0 (-((2 * k : ℕ) : ℤ))) := by ring
    _ = 2 * (lvar 0 (-((2 * k : ℕ) : ℤ)) + 1 + lvar 0 (((2 * k : ℕ) : ℤ))) := by
          rw [hpos, hneg, hinv]; ring

lemma mapLattice_doubleLattice1_orthogonalKernel :
    mapLattice doubleLattice1 (orthogonalKernel 1) = symplecticKernel 1 := by
  rw [orthogonalKernel_one, symplecticKernel_one]
  simp only [map_sub, map_ofNat, mapLattice_doubleLattice1_lvar]
  norm_num

lemma mapLattice_doubleLattice1_orthogonalFactor (k : ℕ) :
    mapLattice doubleLattice1 (orthogonalFactor 1 k) = symplecticFactor 1 k := by
  rw [orthogonalFactor_one, symplecticFactor_one]
  unfold trinomFactor1
  simp only [map_mul, map_ofNat, map_add, map_one, mapLattice_doubleLattice1_lvar]
  have hp : (2 * (k : ℤ)) = ((2 * k : ℕ) : ℤ) := by push_cast; ring
  have hn : (2 * -(k : ℤ)) = -((2 * k : ℕ) : ℤ) := by push_cast; ring
  rw [hp, hn]

/-- **Theorem 2A (Complete Proof of Hemmer–Straub–Westrem Conjecture 2.3)**:
For **every** partition `λ ⊢ n` (`n ≥ 0`),
`amdeberhanLHS 1 λ = amdeberhanRHS 1 λ`. -/
theorem conjecture_2_3_all_partitions {n : ℕ} (lam : Partition n) :
    amdeberhanLHS 1 lam = amdeberhanRHS 1 lam := by
  have hlhs := amdeberhanLHS_eq_orthogonal_ct 1 lam
  have hrhs := amdeberhanRHS_eq_symplectic_ct 1 lam
  have hfac : ((2 ^ 1 * (1 : ℕ).factorial : ℕ) : ℤ) = 2 := by norm_num
  rw [hfac] at hlhs hrhs
  have hmap :
      mapLattice doubleLattice1
        (orthogonalKernel 1 * (lam.parts.map (orthogonalFactor 1)).prod) =
      symplecticKernel 1 * (lam.parts.map (symplecticFactor 1)).prod := by
    rw [map_mul, mapLattice_doubleLattice1_orthogonalKernel, map_listProd, List.map_map]
    congr 2
    apply List.map_congr_left
    intro k _
    exact mapLattice_doubleLattice1_orthogonalFactor k
  have hct_eq :
      ct (orthogonalKernel 1 * (lam.parts.map (orthogonalFactor 1)).prod) =
        ct (symplecticKernel 1 * (lam.parts.map (symplecticFactor 1)).prod) := by
    rw [← hmap]
    exact (ct_mapLattice_of_injective doubleLattice1 doubleLattice1_injective _).symm
  omega

/-- Two-row partition `(n, n) ⊢ 2n` for `n > 0`. -/
def twoRowPart (n : ℕ) (hn : 0 < n) : Partition (2 * n) where
  parts := [n, n]
  pos := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> exact hn
  sorted := by simp
  sum_eq := by simp; omega

/-- Two-column partition `(2^n) ⊢ 2n` for `n ≥ 0`. -/
def twoColPart (n : ℕ) : Partition (2 * n) where
  parts := List.replicate n 2
  pos := by
    intro x hx
    rw [List.mem_replicate] at hx
    omega
  sorted := by
    induction n with
    | zero => simp
    | succ m ih =>
      rw [List.replicate_succ, List.pairwise_cons]
      refine ⟨?_, ih⟩
      intro y hy
      rw [List.mem_replicate] at hy
      omega
  sum_eq := by simp [Nat.mul_comm]

lemma R_bounded_head_two_eq_singleton (n : ℕ) :
    R_bounded_head 2 n = {twoColPart n} := by
  ext mu
  simp only [R_bounded_head, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hhead, hev⟩
    have hall2 : ∀ x ∈ mu.parts, x = 2 := by
      intro x hx
      have hpos := mu.pos x hx
      obtain ⟨r, hr⟩ := hev x hx
      have hle : x ≤ 2 := le_trans (mu.le_head_of_mem hx) hhead
      omega
    have hrep : ∀ (L : List ℕ), (∀ x ∈ L, x = 2) → L = List.replicate L.length 2 := by
      intro L
      induction L with
      | nil => simp
      | cons a tl ih =>
        intro h
        have ha : a = 2 := h a List.mem_cons_self
        have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
        simp only [List.length_cons, List.replicate_succ, ha, ← htl]
    have hparts := hrep mu.parts hall2
    have hsum := mu.sum_eq
    rw [hparts, List.sum_replicate, smul_eq_mul] at hsum
    have hlen : mu.parts.length = n := by omega
    rw [hlen] at hparts
    exact Partition.ext hparts
  · rintro rfl
    refine ⟨?_, ?_⟩
    · cases n with
      | zero => simp [twoColPart, Partition.head]
      | succ m => simp [twoColPart, Partition.head, List.replicate_succ]
    · intro x hx
      simp only [twoColPart, List.mem_replicate] at hx
      rw [hx.2]
      exact ⟨1, rfl⟩

lemma Rc_set_two_eq_singleton {n : ℕ} (hn : 0 < n) :
    Rc_set 2 n = {twoRowPart n hn} := by
  ext nu
  rw [mem_Rc_set_iff_paired 1 n nu]
  simp only [Nat.mul_one, Finset.mem_singleton]
  constructor
  · rintro ⟨hlen, hpair⟩
    have h01 : nu.get 0 = nu.get 1 := by simpa using hpair 0 (by omega)
    rcases hparts : nu.parts with _ | ⟨a, _ | ⟨b, _ | ⟨c, tl⟩⟩⟩
    · have hsum := nu.sum_eq
      rw [hparts] at hsum; simp at hsum; omega
    · have h1 : nu.get 0 = a := by simp [Partition.get, hparts]
      have h2 : nu.get 1 = 0 := by simp [Partition.get, hparts]
      have ha : a > 0 := nu.pos a (by rw [hparts]; simp)
      omega
    · have h1 : nu.get 0 = a := by simp [Partition.get, hparts]
      have h2 : nu.get 1 = b := by simp [Partition.get, hparts]
      have hab : a = b := by omega
      have hsum := nu.sum_eq
      rw [hparts] at hsum
      simp only [List.sum_cons, List.sum_nil] at hsum
      have han : a = n := by omega
      have hbn : b = n := by omega
      apply Partition.ext
      simp [twoRowPart, hparts, han, hbn]
    · rw [hparts] at hlen
      simp at hlen
  · rintro rfl
    refine ⟨by simp [twoRowPart], ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [twoRowPart, Partition.get]

/-- **Conjecture 2.3 in Explicit `(n, n)` Form (Hemmer–Straub–Westrem, Eq. (2.3))**:
For every `n ≥ 1` and every partition `λ ⊢ n`,
`∑_{λ̃ ∈ Ev(λ)} ∑_{μ ∈ ℛ_3(2n)} (-1)^{ℓ(λ̃)} χ^μ_{λ̃} = ∑_{λ̃ ∈ Ev(λ)} χ^{(n,n)}_{λ̃}`. -/
theorem conjecture_2_3_two_row_form {n : ℕ} (hn : 0 < n) (lam : Partition n) :
    ((Ev lam).map fun tl =>
      ∑ mu ∈ R_set 3 n, (-1 : ℤ) ^ tl.parts.length * chi mu tl).sum =
    ((Ev lam).map fun tl => chi (twoRowPart n hn) tl).sum := by
  have h1 := conjecture_2_3_all_partitions lam
  unfold amdeberhanLHS amdeberhanRHS at h1
  simpa [Rc_set_two_eq_singleton hn] using h1

/-- Lattice inversion `e ↦ -e` on `Fin 1 → ℤ`. -/
def negLattice1 : (Fin 1 → ℤ) →+ (Fin 1 → ℤ) where
  toFun e i := - e i
  map_zero' := by ext i; simp
  map_add' e1 e2 := by ext i; simp; ring

lemma negLattice1_injective : Function.Injective negLattice1 := by
  intro e1 e2 h
  ext i
  have h0 := congrFun h i
  dsimp [negLattice1] at h0
  omega

lemma mapLattice_negLattice1_lvar (d : ℤ) :
    mapLattice negLattice1 (lvar 0 d) = lvar 0 (-d) := by
  rw [mapLattice_lvar]
  unfold lvar lmonom
  congr 1
  ext i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [negLattice1]

lemma mapLattice_negLattice1_trinomFactor1 (k : ℕ) :
    mapLattice negLattice1 (trinomFactor1 k) = trinomFactor1 k := by
  unfold trinomFactor1
  simp only [map_add, map_one, mapLattice_negLattice1_lvar, neg_neg]
  ring

/-- **Theorem 2B (Explicit Univariate Constant-Term Formula for `N = 1`)**:
For every partition `λ ⊢ n`,
`amdeberhanLHS 1 λ = 2^{ℓ(λ)} · ct [ (1 - u) · ∏_{k ∈ λ} (u^{-k} + 1 + u^k) ]`. -/
theorem conjecture_2_3_closed_ct {n : ℕ} (lam : Partition n) :
    amdeberhanLHS 1 lam =
      (2 ^ lam.parts.length : ℤ) *
        ct ((1 - lvar 0 1) * (lam.parts.map trinomFactor1).prod) := by
  have hlhs := amdeberhanLHS_eq_orthogonal_ct 1 lam
  have hfac : ((2 ^ 1 * (1 : ℕ).factorial : ℕ) : ℤ) = 2 := by norm_num
  rw [hfac, orthogonalKernel_one] at hlhs
  have hprod :
      (lam.parts.map (orthogonalFactor 1)).prod =
        (2 : LPoly 1) ^ lam.parts.length * (lam.parts.map trinomFactor1).prod := by
    have h1 : lam.parts.map (orthogonalFactor 1) =
        lam.parts.map (fun k => 2 * trinomFactor1 k) := by
      ext k; simp [orthogonalFactor_one]
    rw [h1, ← two_pow_mul_map_prod trinomFactor1 lam.parts]
  set P : LPoly 1 := (lam.parts.map trinomFactor1).prod
  have hP_pal : mapLattice negLattice1 P = P := by
    dsimp [P]
    rw [map_listProd, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact mapLattice_negLattice1_trinomFactor1 k
  have hct_inv : ct (lvar 0 (-1) * P) = ct (lvar 0 1 * P) := by
    have hm : mapLattice negLattice1 (lvar 0 (-1) * P) = lvar 0 1 * P := by
      rw [map_mul, mapLattice_negLattice1_lvar, neg_neg, hP_pal]
    rw [← hm]
    exact (ct_mapLattice_of_injective negLattice1 negLattice1_injective _).symm
  have hker_ct :
      ct ((2 - lvar 0 1 - lvar 0 (-1)) * P) = 2 * ct ((1 - lvar 0 1) * P) := by
    have hexp :
        (2 - lvar 0 1 - lvar 0 (-1)) * P =
          ((1 - lvar 0 1) * P) + ((1 - lvar 0 1) * P) + (lvar 0 1 * P - lvar 0 (-1) * P) := by
      ring
    rw [hexp, ct_add, ct_add, ct_sub, hct_inv, sub_self, add_zero, two_mul]
  rw [hprod] at hlhs
  have hpull :
      (2 - lvar 0 1 - lvar 0 (-1)) * ((2 : LPoly 1) ^ lam.parts.length * P) =
        (2 ^ lam.parts.length : ℤ) • ((2 - lvar 0 1 - lvar 0 (-1)) * P) := by
    rw [zsmul_eq_mul]; push_cast; ring
  have hct_smul : ∀ (c : ℤ) (Q : LPoly 1), ct (c • Q) = c * ct Q := fun _ _ => rfl
  rw [hpull, hct_smul, hker_ct] at hlhs
  linarith

/-- Scaled partition `c • η ⊢ c · m` obtained by multiplying every part of `η ⊢ m` by `c > 0`. -/
def Partition.scale {m : ℕ} (eta : Partition m) (c : ℕ) (hc : 0 < c) : Partition (c * m) where
  parts := eta.parts.map (fun k => c * k)
  pos := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨k, hk, rfl⟩
    exact Nat.mul_pos hc (eta.pos k hk)
  sorted := by
    rw [List.pairwise_map]
    exact eta.sorted.imp (fun h => Nat.mul_le_mul_left c h)
  sum_eq := by
    have hsum : ∀ L : List ℕ, (L.map (fun k => c * k)).sum = c * L.sum := by
      intro L
      induction L with
      | nil => simp
      | cons a tl ih => simp [ih, Nat.mul_add]
    rw [hsum, eta.sum_eq]

/-- Lattice scaling `e ↦ c · e` on `Fin 1 → ℤ`. -/
def scaleLattice1 (c : ℕ) : (Fin 1 → ℤ) →+ (Fin 1 → ℤ) where
  toFun e i := (c : ℤ) * e i
  map_zero' := by ext i; simp
  map_add' e1 e2 := by ext i; simp [mul_add]

lemma scaleLattice1_injective {c : ℕ} (hc : 0 < c) :
    Function.Injective (scaleLattice1 c) := by
  intro e1 e2 h
  ext i
  have h0 := congrFun h i
  dsimp [scaleLattice1] at h0
  exact mul_left_cancel₀ (by positivity : (c : ℤ) ≠ 0) h0

lemma mapLattice_scaleLattice1_trinomFactor1 (c k : ℕ) :
    mapLattice (scaleLattice1 c) (trinomFactor1 k) = trinomFactor1 (c * k) := by
  have hlvar : ∀ d : ℤ,
      mapLattice (scaleLattice1 c) (lvar 0 d) = lvar 0 ((c : ℤ) * d) := by
    intro d
    rw [mapLattice_lvar]
    unfold lvar lmonom
    congr 1
    ext i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    simp [scaleLattice1]
  unfold trinomFactor1
  simp only [map_add, map_one, hlvar]
  have hp : ((c : ℤ) * (k : ℤ)) = ((c * k : ℕ) : ℤ) := by push_cast; ring
  have hn : ((c : ℤ) * -(k : ℤ)) = -((c * k : ℕ) : ℤ) := by push_cast; ring
  rw [hp, hn]

/-- **Theorem 2C (Universal Scale Invariance for `N = 1`)**:
For **every** partition `η ⊢ m` and every integer scale factor `c ≥ 2`,
`amdeberhanLHS 1 (c • η) = 2^{ℓ(η)} · ct [ ∏_{k ∈ η} (u^{-k} + 1 + u^k) ]`,
which is completely independent of `c ≥ 2`. -/
theorem conjecture_2_3_scale_invariance {m : ℕ} (eta : Partition m)
    (c : ℕ) (hc : 2 ≤ c) :
    amdeberhanLHS 1 (eta.scale c (by omega)) =
      (2 ^ eta.parts.length : ℤ) * ct ((eta.parts.map trinomFactor1).prod) := by
  rw [conjecture_2_3_closed_ct]
  have hlen : (eta.scale c (by omega)).parts.length = eta.parts.length := by
    simp [Partition.scale]
  rw [hlen]
  congr 1
  set P : LPoly 1 := (eta.parts.map trinomFactor1).prod
  have hprod :
      ((eta.scale c (by omega)).parts.map trinomFactor1).prod =
        mapLattice (scaleLattice1 c) P := by
    dsimp [Partition.scale, P]
    rw [map_listProd, List.map_map, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact (mapLattice_scaleLattice1_trinomFactor1 c k).symm
  rw [hprod, sub_mul, one_mul, ct_sub,
    ct_mapLattice_of_injective (scaleLattice1 c) (scaleLattice1_injective (by omega)) P]
  suffices hzero : ct (lvar 0 1 * mapLattice (scaleLattice1 c) P) = 0 by
    rw [hzero, sub_zero]
  unfold ct
  rw [coeff_lvar_mul]
  have hnot : ((0 : Fin 1 → ℤ) - Pi.single 0 (1 : ℤ)) ∉ Set.range (scaleLattice1 c) := by
    rintro ⟨f, hf⟩
    have h0 := congrFun hf 0
    simp only [scaleLattice1, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      Pi.sub_apply, Pi.zero_apply, Pi.single_eq_same] at h0
    have hc2 : (2 : ℤ) ≤ (c : ℤ) := by exact_mod_cast hc
    by_cases hfz : f 0 ≤ -1
    · have : (c : ℤ) * f 0 ≤ -2 := by nlinarith
      omega
    · by_cases hfz0 : f 0 = 0
      · rw [hfz0, mul_zero] at h0; omega
      · have : 1 ≤ f 0 := by omega
        have : 2 ≤ (c : ℤ) * f 0 := by nlinarith
        omega
  exact Finsupp.mapDomain_of_notMem_range P.coeff _ hnot

/-! ## 3. Theorem 3: Complete Proof of Question 2.2 and Question 2.1 at `N = 2` -/

/-- Root-lattice isomorphism `B_2 → C_2` (`(e₀, e₁) ↦ (e₀ + e₁, e₀ - e₁)`), injective of index 2. -/
def b2ToC2Lattice : (Fin 2 → ℤ) →+ (Fin 2 → ℤ) where
  toFun e i := if i = 0 then e 0 + e 1 else e 0 - e 1
  map_zero' := by ext i; by_cases hi : i = 0 <;> simp [hi]
  map_add' e1 e2 := by ext i; by_cases hi : i = 0 <;> simp [hi] <;> ring

lemma b2ToC2Lattice_injective : Function.Injective b2ToC2Lattice := by
  intro e1 e2 h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [b2ToC2Lattice, AddMonoidHom.coe_mk, ZeroHom.coe_mk, ↓reduceIte, h10] at h0 h1
  ext ⟨i, hi⟩
  match i with
  | 0 => change e1 0 = e2 0; omega
  | 1 => change e1 1 = e2 1; omega

lemma mapLattice_b2ToC2_lvar0 (d : ℤ) :
    mapLattice b2ToC2Lattice (lvar 0 d) = lvar 0 d * lvar 1 d := by
  rw [mapLattice_lvar]
  have hmul : lvar (0 : Fin 2) d * lvar 1 d =
      lmonom ((Pi.single (0 : Fin 2) d : Fin 2 → ℤ) + (Pi.single (1 : Fin 2) d : Fin 2 → ℤ)) 1 := by
    unfold lvar lmonom
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hmul]
  congr 1
  ext ⟨i, hi⟩
  match i with
  | 0 =>
    change b2ToC2Lattice (Pi.single 0 d) 0 =
      ((Pi.single (0 : Fin 2) d : Fin 2 → ℤ) + (Pi.single (1 : Fin 2) d : Fin 2 → ℤ)) 0
    simp [b2ToC2Lattice]
  | 1 =>
    change b2ToC2Lattice (Pi.single 0 d) 1 =
      ((Pi.single (0 : Fin 2) d : Fin 2 → ℤ) + (Pi.single (1 : Fin 2) d : Fin 2 → ℤ)) 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [b2ToC2Lattice, h10]

lemma mapLattice_b2ToC2_lvar1 (d : ℤ) :
    mapLattice b2ToC2Lattice (lvar 1 d) = lvar 0 d * lvar 1 (-d) := by
  rw [mapLattice_lvar]
  have hmul : lvar (0 : Fin 2) d * lvar 1 (-d) =
      lmonom ((Pi.single (0 : Fin 2) d : Fin 2 → ℤ) +
        (Pi.single (1 : Fin 2) (-d) : Fin 2 → ℤ)) 1 := by
    unfold lvar lmonom
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hmul]
  congr 1
  ext ⟨i, hi⟩
  match i with
  | 0 =>
    change b2ToC2Lattice (Pi.single 1 d) 0 =
      ((Pi.single (0 : Fin 2) d : Fin 2 → ℤ) + (Pi.single (1 : Fin 2) (-d) : Fin 2 → ℤ)) 0
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [b2ToC2Lattice, h01]
  | 1 =>
    change b2ToC2Lattice (Pi.single 1 d) 1 =
      ((Pi.single (0 : Fin 2) d : Fin 2 → ℤ) + (Pi.single (1 : Fin 2) (-d) : Fin 2 → ℤ)) 1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [b2ToC2Lattice, h10]

lemma weylCrossKernel_two :
    weylCrossKernel 2 = (torusCos 0 1 - torusCos 1 1) ^ 2 := by
  unfold weylCrossKernel
  have hset :
      (Finset.univ : Finset (Fin 2 × Fin 2)).filter (fun p => p.1 < p.2) = {(0, 1)} := by
    ext ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Prod.mk.injEq, Fin.ext_iff]
    change i < j ↔ i = 0 ∧ j = 1
    omega
  rw [hset, Finset.prod_singleton]

lemma mapLattice_b2ToC2_orthogonalKernel :
    mapLattice b2ToC2Lattice (orthogonalKernel 2) = symplecticKernel 2 := by
  unfold orthogonalKernel symplecticKernel
  rw [weylCrossKernel_two, Fin.prod_univ_two, Fin.prod_univ_two]
  unfold torusCos
  simp only [map_mul, map_pow, map_sub, map_add, map_ofNat,
    mapLattice_b2ToC2_lvar0, mapLattice_b2ToC2_lvar1, neg_neg]
  set v0 : LPoly 2 := lvar 0 1
  set v0i : LPoly 2 := lvar 0 (-1)
  set v1 : LPoly 2 := lvar 1 1
  set v1i : LPoly 2 := lvar 1 (-1)
  have hv0_sq : lvar (0 : Fin 2) 2 = v0 * v0 := by
    dsimp [v0]; rw [lvar_mul_same]; norm_num
  have hv0i_sq : lvar (0 : Fin 2) (-2) = v0i * v0i := by
    dsimp [v0i]; rw [lvar_mul_same]; norm_num
  have hv1_sq : lvar (1 : Fin 2) 2 = v1 * v1 := by
    dsimp [v1]; rw [lvar_mul_same]; norm_num
  have hv1i_sq : lvar (1 : Fin 2) (-2) = v1i * v1i := by
    dsimp [v1i]; rw [lvar_mul_same]; norm_num
  have h0 : v0 * v0i = 1 := lvar_mul_inv 0 1
  have h1 : v1 * v1i = 1 := lvar_mul_inv 1 1
  rw [hv0_sq, hv0i_sq, hv1_sq, hv1i_sq]
  have hshort :
      (2 - (v0 * v1 + v0i * v1i)) * (2 - (v0 * v1i + v0i * v1)) =
        ((v0 + v0i) - (v1 + v1i)) ^ 2 := by
    calc
      (2 - (v0 * v1 + v0i * v1i)) * (2 - (v0 * v1i + v0i * v1))
        = 4 - 2 * (v0 * v1 + v0 * v1i + v0i * v1 + v0i * v1i) +
            v0 ^ 2 * (v1 * v1i) + (v0 * v0i) * v1 ^ 2 +
            (v0 * v0i) * v1i ^ 2 + v0i ^ 2 * (v1 * v1i) := by ring
      _ = 4 - 2 * (v0 * v1 + v0 * v1i + v0i * v1 + v0i * v1i) +
            v0 ^ 2 + v1 ^ 2 + v1i ^ 2 + v0i ^ 2 := by rw [h0, h1]; ring
      _ = (2 * (v0 * v0i) + 2 * (v1 * v1i)) -
            2 * (v0 * v1 + v0 * v1i + v0i * v1 + v0i * v1i) +
            v0 ^ 2 + v1 ^ 2 + v1i ^ 2 + v0i ^ 2 := by rw [h0, h1]; ring
      _ = ((v0 + v0i) - (v1 + v1i)) ^ 2 := by ring
  have hlong :
      ((v0 * v1 + v0i * v1i) - (v0 * v1i + v0i * v1)) ^ 2 =
        (2 - (v0 * v0 + v0i * v0i)) * (2 - (v1 * v1 + v1i * v1i)) := by
    calc
      ((v0 * v1 + v0i * v1i) - (v0 * v1i + v0i * v1)) ^ 2
        = (v0 * v0 - 2 * (v0 * v0i) + v0i * v0i) *
            (v1 * v1 - 2 * (v1 * v1i) + v1i * v1i) := by ring
      _ = (v0 * v0 - 2 + v0i * v0i) * (v1 * v1 - 2 + v1i * v1i) := by rw [h0, h1]; ring
      _ = (2 - (v0 * v0 + v0i * v0i)) * (2 - (v1 * v1 + v1i * v1i)) := by ring
  rw [hshort, hlong, mul_comm]

lemma mapLattice_b2ToC2_orthogonalFactor (k : ℕ) :
    mapLattice b2ToC2Lattice (orthogonalFactor 2 k) = symplecticFactor 2 k := by
  unfold orthogonalFactor symplecticFactor tauPower
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  unfold torusCos
  simp only [map_sub, map_add, map_mul, map_pow, map_ofNat,
    mapLattice_b2ToC2_lvar0, mapLattice_b2ToC2_lvar1, neg_neg]
  set w0 : LPoly 2 := lvar 0 (k : ℤ)
  set w0i : LPoly 2 := lvar 0 (-(k : ℤ))
  set w1 : LPoly 2 := lvar 1 (k : ℤ)
  set w1i : LPoly 2 := lvar 1 (-(k : ℤ))
  have hw0_sq : lvar (0 : Fin 2) (((2 * k : ℕ) : ℤ)) = w0 * w0 := by
    dsimp [w0]; rw [lvar_mul_same]; congr 1; ring
  have hw0i_sq : lvar (0 : Fin 2) (-((2 * k : ℕ) : ℤ)) = w0i * w0i := by
    dsimp [w0i]; rw [lvar_mul_same]; congr 1; ring
  have hw1_sq : lvar (1 : Fin 2) (((2 * k : ℕ) : ℤ)) = w1 * w1 := by
    dsimp [w1]; rw [lvar_mul_same]; congr 1; ring
  have hw1i_sq : lvar (1 : Fin 2) (-((2 * k : ℕ) : ℤ)) = w1i * w1i := by
    dsimp [w1i]; rw [lvar_mul_same]; congr 1; ring
  have h0 : w0 * w0i = 1 := lvar_mul_inv 0 (k : ℤ)
  have h1 : w1 * w1i = 1 := lvar_mul_inv 1 (k : ℤ)
  rw [hw0_sq, hw0i_sq, hw1_sq, hw1i_sq]
  calc
    ((w0 * w1 + w0i * w1i) + (w0 * w1i + w0i * w1)) ^ 2 +
        2 * ((w0 * w1 + w0i * w1i) + (w0 * w1i + w0i * w1)) -
        ((w0 * w0 * (w1 * w1) + w0i * w0i * (w1i * w1i)) +
          (w0 * w0 * (w1i * w1i) + w0i * w0i * (w1 * w1)))
      = 2 * (w0 * w0i) * (w1 * w1 + w1i * w1i) +
          2 * (w1 * w1i) * (w0 * w0 + w0i * w0i) +
          4 * (w0 * w0i) * (w1 * w1i) +
          2 * (w0 + w0i) * (w1 + w1i) := by ring
    _ = 2 * (w1 * w1 + w1i * w1i) + 2 * (w0 * w0 + w0i * w0i) +
          (2 * (w0 * w0i) + 2 * (w1 * w1i)) + 2 * (w0 + w0i) * (w1 + w1i) := by
          rw [h0, h1]; ring
    _ = ((w0 + w0i) + (w1 + w1i)) ^ 2 + ((w0 * w0 + w0i * w0i) + (w1 * w1 + w1i * w1i)) := by
          ring

/-- **Theorem 3A (Complete Affirmative Resolution of Question 2.2 at `N = 2`)**:
For **every** partition `λ ⊢ n` (`n ≥ 0`),
`amdeberhanLHS 2 λ = amdeberhanRHS 2 λ`. -/
theorem question_2_2_N2_all_partitions {n : ℕ} (lam : Partition n) :
    amdeberhanLHS 2 lam = amdeberhanRHS 2 lam := by
  have hlhs := amdeberhanLHS_eq_orthogonal_ct 2 lam
  have hrhs := amdeberhanRHS_eq_symplectic_ct 2 lam
  have hfac : ((2 ^ 2 * (2 : ℕ).factorial : ℕ) : ℤ) = 8 := by norm_num
  rw [hfac] at hlhs hrhs
  have hmap :
      mapLattice b2ToC2Lattice
        (orthogonalKernel 2 * (lam.parts.map (orthogonalFactor 2)).prod) =
      symplecticKernel 2 * (lam.parts.map (symplecticFactor 2)).prod := by
    rw [map_mul, mapLattice_b2ToC2_orthogonalKernel, map_listProd, List.map_map]
    congr 2
    apply List.map_congr_left
    intro k _
    exact mapLattice_b2ToC2_orthogonalFactor k
  have hct_eq :
      ct (orthogonalKernel 2 * (lam.parts.map (orthogonalFactor 2)).prod) =
        ct (symplecticKernel 2 * (lam.parts.map (symplecticFactor 2)).prod) := by
    rw [← hmap]
    exact (ct_mapLattice_of_injective b2ToC2Lattice b2ToC2Lattice_injective _).symm
  omega

/-- **Theorem 3B (Complete Affirmative Resolution of Amdeberhan's Question 2.1 at `N = 2`)**:
For every `n ≥ 0`,
`∑_{λ ⊢ n} z_λ⁻¹ · amdeberhanLHS 2 λ = ∑_{λ ⊢ n} z_λ⁻¹ · amdeberhanRHS 2 λ`. -/
theorem question_2_1_N2_all_n (n : ℕ) :
    (∑ lam : Partition n, (amdeberhanLHS 2 lam : ℚ) / (zLambda lam : ℚ)) =
      ∑ lam : Partition n, (amdeberhanRHS 2 lam : ℚ) / (zLambda lam : ℚ) := by
  apply Finset.sum_congr rfl
  intro lam _
  rw [question_2_2_N2_all_partitions lam]

/-! ## 4. Theorem 4: Universal Sharp Threshold `n ≤ 2N + 1` and Universal Discrepancy `+8` -/

/-- Signed `Ev(λ)` character sum for a single irreducible character `χ^μ` (`μ ⊢ 2n`). -/
def signedEvSum {n : ℕ} (lam : Partition n) (mu : Partition (2 * n)) : ℤ :=
  ((Ev lam).map fun tl => (-1 : ℤ) ^ tl.parts.length * chi mu tl).sum

lemma amdeberhanLHS_eq_sum_signedEvSum (N : ℕ) {n : ℕ} (lam : Partition n) :
    amdeberhanLHS N lam = ∑ mu ∈ R_set (2 * N + 1) n, signedEvSum lam mu := by
  unfold amdeberhanLHS signedEvSum
  induction (Ev lam) using Multiset.induction_on with
  | empty => simp
  | cons tl s ih => simp [ih, Finset.sum_add_distrib]

lemma amdeberhanRHS_eq_sum_signedEvSum (N : ℕ) {n : ℕ} (lam : Partition n) :
    amdeberhanRHS N lam = ∑ mu ∈ R_bounded_head (2 * N) n, signedEvSum lam mu := by
  rw [amdeberhanRHS_eq_sum_R_bounded_head]
  unfold signedEvSum
  induction (Ev lam) using Multiset.induction_on with
  | empty => simp
  | cons tl s ih => simp [ih, Finset.sum_add_distrib]

/-- **Conjugate-Shape Discrepancy Decomposition** (Lemma 5.1):
Canceling the shared intersection `ℛ_{2N+1}(2n) ∩ {μ ∈ ℰ(2n) : μ₁ ≤ 2N}` expresses
`amdeberhanLHS N λ - amdeberhanRHS N λ` as the difference of `signedEvSum λ μ` over the two
complementary boundary families `{μ ∈ ℛ_{2N+1}(2n) : 2N < μ₁}` and
`{μ ∈ ℰ(2n) : μ₁ ≤ 2N ∧ 2N + 1 < ℓ(μ)}`. -/
theorem amdeberhan_sub_eq_boundary_signedEvSum (N : ℕ) {n : ℕ} (lam : Partition n) :
    amdeberhanLHS N lam - amdeberhanRHS N lam =
      (∑ mu ∈ (R_set (2 * N + 1) n).filter (fun mu => 2 * N < mu.head), signedEvSum lam mu) -
      (∑ mu ∈ (R_bounded_head (2 * N) n).filter (fun mu => 2 * N + 1 < mu.parts.length),
        signedEvSum lam mu) := by
  rw [amdeberhanLHS_eq_sum_signedEvSum, amdeberhanRHS_eq_sum_signedEvSum]
  set A := R_set (2 * N + 1) n
  set B := R_bounded_head (2 * N) n
  have hA : (∑ mu ∈ A, signedEvSum lam mu) =
      (∑ mu ∈ A \ B, signedEvSum lam mu) + ∑ mu ∈ A ∩ B, signedEvSum lam mu := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : (∑ mu ∈ B, signedEvSum lam mu) =
      (∑ mu ∈ B \ A, signedEvSum lam mu) + ∑ mu ∈ A ∩ B, signedEvSum lam mu := by
    rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hAB : A \ B = A.filter (fun mu => 2 * N < mu.head) := by
    ext mu
    simp only [A, B, R_set, R_bounded_head, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hlen, hev⟩, hnot⟩
      refine ⟨⟨hlen, hev⟩, ?_⟩
      by_contra hle
      exact hnot ⟨not_lt.mp hle, hev⟩
    · rintro ⟨⟨hlen, hev⟩, hgt⟩
      exact ⟨⟨hlen, hev⟩, fun h => (not_le_of_gt hgt) h.1⟩
  have hBA : B \ A = B.filter (fun mu => 2 * N + 1 < mu.parts.length) := by
    ext mu
    simp only [A, B, R_set, R_bounded_head, Finset.mem_sdiff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨hhead, hev⟩, hnot⟩
      refine ⟨⟨hhead, hev⟩, ?_⟩
      by_contra hle
      exact hnot ⟨not_lt.mp hle, hev⟩
    · rintro ⟨⟨hhead, hev⟩, hgt⟩
      exact ⟨⟨hhead, hev⟩, fun h => (not_le_of_gt hgt) h.1⟩
  rw [hA, hB, ← hAB, ← hBA]
  ring

lemma even_partition_length_le {n : ℕ} (mu : Partition (2 * n))
    (hev : ∀ x ∈ mu.parts, Even x) :
    mu.parts.length ≤ n := by
  have hlist : ∀ L : List ℕ, (∀ x ∈ L, 0 < x) → (∀ x ∈ L, Even x) → 2 * L.length ≤ L.sum := by
    intro L
    induction L with
    | nil => simp
    | cons a tl ih =>
      intro hpos hevL
      have ha_pos : 0 < a := hpos a List.mem_cons_self
      obtain ⟨r, hr⟩ := hevL a List.mem_cons_self
      have ha2 : 2 ≤ a := by omega
      have htl := ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))
        (fun x hx => hevL x (List.mem_cons_of_mem a hx))
      simp only [List.length_cons, List.sum_cons]
      omega
  have h2 := hlist mu.parts mu.pos hev
  rw [mu.sum_eq] at h2
  omega

/-- **Theorem 4A (Universal Sharp Threshold `n ≤ 2N + 1`)**:
For every `N ≥ 0`, every `n ≤ 2N + 1`, and every partition `λ ⊢ n`,
`amdeberhanLHS N λ = amdeberhanRHS N λ`. -/
theorem amdeberhan_eq_below_threshold (N : ℕ) {n : ℕ} (hn : n ≤ 2 * N + 1)
    (lam : Partition n) :
    amdeberhanLHS N lam = amdeberhanRHS N lam := by
  rw [amdeberhanLHS_eq_sum_signedEvSum, amdeberhanRHS_eq_sum_signedEvSum]
  have hsub : R_bounded_head (2 * N) n ⊆ R_set (2 * N + 1) n := by
    intro mu hmu
    simp only [R_bounded_head, R_set, Finset.mem_filter, Finset.mem_univ, true_and] at hmu ⊢
    exact ⟨le_trans (even_partition_length_le mu hmu.2) hn, hmu.2⟩
  rw [← Finset.sum_subset hsub]
  intro mu hmu hnot
  simp only [R_set, R_bounded_head, Finset.mem_filter, Finset.mem_univ, true_and] at hmu hnot
  have hgt_2N : 2 * N < mu.head := by
    by_contra hle
    exact hnot ⟨not_lt.mp hle, hmu.2⟩
  have hev_head : Even mu.head := by
    cases hparts : mu.parts with
    | nil => simp [Partition.head, hparts] at hgt_2N
    | cons a tl =>
      have hh : mu.head = a := by simp [Partition.head, hparts]
      rw [hh]
      exact hmu.2 a (by rw [hparts]; simp)
  obtain ⟨r, hr⟩ := hev_head
  have hgt_n : n < mu.head := by omega
  exact sum_Ev_signed_chi_eq_zero_of_head_gt lam mu hgt_n

/-- Corollary of Theorem 4A for Amdeberhan's Question 2.1: equality holds for all `n ≤ 2N + 1`. -/
theorem question_2_1_eq_below_threshold (N : ℕ) {n : ℕ} (hn : n ≤ 2 * N + 1) :
    (∑ lam : Partition n, (amdeberhanLHS N lam : ℚ) / (zLambda lam : ℚ)) =
      ∑ lam : Partition n, (amdeberhanRHS N lam : ℚ) / (zLambda lam : ℚ) := by
  apply Finset.sum_congr rfl
  intro lam _
  rw [amdeberhan_eq_below_threshold N hn lam]

/-! ### Top-`x₀`-Degree Projection and Top-Row Character Reduction -/

/-- Embedding `LPoly m →+* LPoly (m + 1)` shifting variables `0, ..., m - 1` to `1, ..., m`. -/
def shiftVarsHom (m : ℕ) : (Fin m → ℤ) →+ (Fin (m + 1) → ℤ) where
  toFun f := Fin.cons 0 f
  map_zero' := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  map_add' f1 f2 := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp

def shiftVars (m : ℕ) : LPoly m →+* LPoly (m + 1) :=
  AddMonoidAlgebra.mapDomainRingHom ℤ (shiftVarsHom m)

lemma shiftVarsHom_injective (m : ℕ) : Function.Injective (shiftVarsHom m) := by
  intro f1 f2 h
  ext j
  have := congrFun h j.succ
  simpa [shiftVarsHom] using this

lemma shiftVars_lvar {m : ℕ} (j : Fin m) (d : ℤ) :
    shiftVars m (lvar j d) = lvar j.succ d := by
  unfold shiftVars lvar
  change AddMonoidAlgebra.mapDomainRingHom ℤ (shiftVarsHom m) (lmonom (Pi.single j d) 1) =
    lmonom (Pi.single j.succ d) 1
  unfold lmonom
  simp only [AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  congr 1
  ext i
  refine Fin.cases ?_ ?_ i
  · simp [shiftVarsHom]
  · intro k
    simp only [shiftVarsHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Fin.cons_succ]
    by_cases hkj : k = j
    · subst hkj; simp
    · have hsk : k.succ ≠ j.succ := fun h => hkj (Fin.succ_inj.mp h)
      rw [Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hsk]

lemma degZeroLe_shiftVars {m : ℕ} (R : LPoly m) : DegZeroLe (shiftVars m R) 0 := by
  intro e he
  have hsub := Finsupp.mapDomain_support he
  rw [Finset.mem_image] at hsub
  rcases hsub with ⟨f, _, rfl⟩
  simp [shiftVarsHom]

/-- Project `P ∈ LPoly (m + 1)` onto the coefficient of `x₀^d`, returning an element of `LPoly m`. -/
def projTopZero {m : ℕ} (d : ℤ) (P : LPoly (m + 1)) : LPoly m :=
  AddMonoidAlgebra.ofCoeff <|
    Finsupp.onFinset
      (P.coeff.support.image (fun e : Fin (m + 1) → ℤ => fun j : Fin m => e j.succ))
      (fun f => P.coeff (Fin.cons d f))
      (fun f hf => by
        refine Finset.mem_image.mpr ⟨Fin.cons d f, Finsupp.mem_support_iff.mpr hf, ?_⟩
        ext j; simp)

@[simp]
lemma projTopZero_coeff {m : ℕ} (d : ℤ) (P : LPoly (m + 1)) (f : Fin m → ℤ) :
    (projTopZero d P).coeff f = P.coeff (Fin.cons d f) := rfl

lemma ct_eq_ct_projTopZero {m : ℕ} (P : LPoly (m + 1)) :
    ct P = ct (projTopZero 0 P) := by
  unfold ct
  rw [projTopZero_coeff]
  congr 1
  ext i
  refine Fin.cases ?_ ?_ i <;> simp

lemma projTopZero_add {m : ℕ} (d : ℤ) (P Q : LPoly (m + 1)) :
    projTopZero d (P + Q) = projTopZero d P + projTopZero d Q := by
  ext f
  rfl

lemma projTopZero_zero_shiftVars {m : ℕ} (R : LPoly m) :
    projTopZero 0 (shiftVars m R) = R := by
  ext f
  rw [projTopZero_coeff]
  change (Finsupp.mapDomain (shiftVarsHom m) R.coeff) (shiftVarsHom m f) = R.coeff f
  exact mapDomain_apply_of_injective (shiftVarsHom_injective m) R.coeff f

lemma projTopZero_of_gt_zero {m : ℕ} {d : ℤ} (hd : 0 < d) (R : LPoly m) :
    projTopZero d (shiftVars m R) = 0 := by
  ext f
  rw [projTopZero_coeff]
  change (shiftVars m R).coeff (Fin.cons d f) = 0
  by_contra hne
  have hle := degZeroLe_shiftVars R (Fin.cons d f) (Finsupp.mem_support_iff.mpr hne)
  simp only [Fin.cons_zero] at hle
  omega

/-- Multiplicativity of top-`x₀`-degree projection under `DegZeroLe` upper bounds. -/
lemma projTopZero_mul {m : ℕ} {P Q : LPoly (m + 1)} {A B : ℤ}
    (hP : DegZeroLe P A) (hQ : DegZeroLe Q B) :
    projTopZero (A + B) (P * Q) = projTopZero A P * projTopZero B Q := by
  ext f
  rw [projTopZero_coeff, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul,
    Finsupp.sum, Finsupp.sum]
  trans ∑ a ∈ P.coeff.support.filter (fun a => a 0 = A),
      ∑ b ∈ Q.coeff.support.filter (fun b => b 0 = B),
        if a + b = Fin.cons (A + B) f then P.coeff a * Q.coeff b else 0
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases haA : a 0 = A
    · simp only [haA, ↓reduceIte]
      rw [Finsupp.sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b hb
      by_cases hbB : b 0 = B
      · simp only [hbB, ↓reduceIte]
      · simp only [hbB, ↓reduceIte]
        split_ifs with hab
        · exfalso
          have h2 := hQ b hb
          have h0 := congrFun hab 0
          simp only [Pi.add_apply, Fin.cons_zero] at h0
          omega
        · rfl
    · simp only [haA, ↓reduceIte]
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b hb
      split_ifs with hab
      · exfalso
        have h1 := hP a ha
        have h2 := hQ b hb
        have h0 := congrFun hab 0
        simp only [Pi.add_apply, Fin.cons_zero] at h0
        omega
      · rfl
  · symm
    have hcons_inj :
        ∀ (c : ℤ), Function.Injective (fun g : Fin m → ℤ => @Fin.cons m (fun _ => ℤ) c g) := by
      intro c g1 g2 h
      ext j
      have := congrFun h j.succ
      simpa using this
    have hsuppP : ∀ a', a' ∈ (projTopZero A P).coeff.support ↔
        Fin.cons A a' ∈ P.coeff.support.filter (fun a => a 0 = A) := by
      intro a'
      simp [Finsupp.mem_support_iff]
    have hsuppQ : ∀ b', b' ∈ (projTopZero B Q).coeff.support ↔
        Fin.cons B b' ∈ Q.coeff.support.filter (fun b => b 0 = B) := by
      intro b'
      simp [Finsupp.mem_support_iff]
    refine Finset.sum_bij (fun a' _ => Fin.cons A a') ?_ ?_ ?_ ?_
    · intro a' ha'; exact (hsuppP a').mp ha'
    · intro a1 _ a2 _ h; exact hcons_inj A h
    · intro a ha
      rw [Finset.mem_filter] at ha
      have heq : Fin.cons A (fun j : Fin m => a j.succ) = a := by
        ext i
        refine Fin.cases ?_ ?_ i
        · simpa using ha.2.symm
        · intro j; simp
      refine ⟨fun j => a j.succ, ?_, heq⟩
      rw [hsuppP, Finset.mem_filter, heq]
      exact ha
    · intro a' _
      rw [Finsupp.sum]
      refine Finset.sum_bij (fun b' _ => Fin.cons B b') ?_ ?_ ?_ ?_
      · intro b' hb'; exact (hsuppQ b').mp hb'
      · intro b1 _ b2 _ h; exact hcons_inj B h
      · intro b hb
        rw [Finset.mem_filter] at hb
        have heq : Fin.cons B (fun j : Fin m => b j.succ) = b := by
          ext i
          refine Fin.cases ?_ ?_ i
          · simpa using hb.2.symm
          · intro j; simp
        refine ⟨fun j => b j.succ, ?_, heq⟩
        rw [hsuppQ, Finset.mem_filter, heq]
        exact hb
      · intro b' _
        simp only [projTopZero_coeff]
        have hadd_cons :
            @Fin.cons m (fun _ => ℤ) A a' + @Fin.cons m (fun _ => ℤ) B b' =
              @Fin.cons m (fun _ => ℤ) (A + B) (a' + b') := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        have hcond : (a' + b' = f) ↔
            (@Fin.cons m (fun _ => ℤ) A a' + @Fin.cons m (fun _ => ℤ) B b' =
              @Fin.cons m (fun _ => ℤ) (A + B) f) := by
          rw [hadd_cons]
          exact (hcons_inj (A + B)).eq_iff.symm
        simp only [hcond]

lemma projTopZero_vdmRatio (m : ℕ) :
    projTopZero 0 (vdmRatio (m + 1)) = vdmRatio m := by
  have hvdm_split :
      vdmRatio (m + 1) =
        (∏ j : Fin m, (1 - lvar j.succ 1 * lvar 0 (-1))) * shiftVars m (vdmRatio m) := by
    unfold vdmRatio
    rw [map_prod]
    let S := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p => p.1 < p.2)
    let S0 := S.filter (fun p => p.1 = 0)
    let S1 := S.filter (fun p => p.1 ≠ 0)
    have hunion : S = S0 ∪ S1 := by
      ext p
      simp only [S, S0, S1, Finset.mem_union, Finset.mem_filter]
      by_cases hp : p.1 = 0 <;> simp [hp]
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    change (∏ p ∈ S, (1 - lvar p.2 1 * lvar p.1 (-1))) = _
    rw [hunion, Finset.prod_union hdisj]
    congr 1
    · symm
      refine Finset.prod_bij (fun j _ => (0, j.succ)) ?_ ?_ ?_ ?_
      · intro j _; simp [S0, S, Fin.succ_pos]
      · intro j1 _ j2 _ h; exact Fin.succ_inj.mp (Prod.mk.inj h).2
      · intro p hp
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp2 : p.2 ≠ 0 := by rw [← hp.2]; exact ne_of_gt hp.1
        exact ⟨p.2.pred hp2, Finset.mem_univ _, Prod.ext hp.2.symm (Fin.succ_pred p.2 hp2)⟩
      · intro _ _; rfl
    · symm
      refine Finset.prod_bij (fun q _ => (q.1.succ, q.2.succ)) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.succ_lt_succ_iff.mpr hq.2, Fin.succ_ne_zero q.1⟩
      · intro q1 _ q2 _ h
        rcases q1 with ⟨a1, b1⟩
        rcases q2 with ⟨a2, b2⟩
        simp only [Prod.mk.injEq, Fin.succ_inj] at h
        exact Prod.ext h.1 h.2
      · intro p hp
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp2 : p.2 ≠ 0 := fun h => by rw [h] at hp; exact (Fin.not_lt_zero p.1) hp.1
        refine ⟨(p.1.pred hp.2, p.2.pred hp2), ?_,
          Prod.ext (Fin.succ_pred p.1 hp.2) (Fin.succ_pred p.2 hp2)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Fin.succ_lt_succ_iff.mp
        rw [Fin.succ_pred p.1 hp.2, Fin.succ_pred p.2 hp2]
        exact hp.1
      · intro q _
        simp [map_sub, map_one, map_mul, shiftVars_lvar]
  have hfac_deg : ∀ j : Fin m, DegZeroLe (1 - lvar j.succ 1 * lvar (0 : Fin (m + 1)) (-1)) 0 := by
    intro j
    apply degZeroLe_sub degZeroLe_one
    rw [← zero_add (0 : ℤ)]
    apply degZeroLe_mul
    · intro e he
      have he' : e ∈ (Finsupp.single (Pi.single j.succ (1 : ℤ)) (1 : ℤ)).support := he
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
      subst this
      rw [Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm]
    · intro e he
      have he' : e ∈ (Finsupp.single (Pi.single (0 : Fin (m + 1)) (-1 : ℤ)) (1 : ℤ)).support := he
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
      subst this
      simp
  have hfac_proj : ∀ (s : Finset (Fin m)),
      projTopZero 0 (∏ j ∈ s, (1 - lvar j.succ 1 * lvar (0 : Fin (m + 1)) (-1))) = 1 := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      ext f
      rw [Finset.prod_empty, projTopZero_coeff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def]
      change (Finsupp.single (0 : Fin (m + 1) → ℤ) (1 : ℤ)) (Fin.cons 0 f) =
        (Finsupp.single (0 : Fin m → ℤ) (1 : ℤ)) f
      simp only [Finsupp.single_apply]
      have hcond : (@Fin.cons m (fun _ => ℤ) 0 f = 0) ↔ (f = 0) := by
        constructor
        · intro h; ext j; have := congrFun h j.succ; simpa using this
        · rintro rfl; ext i; refine Fin.cases ?_ ?_ i <;> simp
      simp only [hcond]
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, ← zero_add (0 : ℤ),
        projTopZero_mul (hfac_deg a) (degZeroLe_prod s _ (fun i _ => hfac_deg i)), ih, mul_one]
      ext f
      rw [projTopZero_coeff]
      change (1 : LPoly (m + 1)).coeff (Fin.cons 0 f) -
          (lvar a.succ 1 * lvar 0 (-1)).coeff (Fin.cons 0 f) =
        (1 : LPoly m).coeff f
      have hzero_term : (lvar a.succ 1 * lvar (0 : Fin (m + 1)) (-1)).coeff (Fin.cons 0 f) = 0 := by
        rw [mul_comm, coeff_lvar_mul]
        unfold lvar
        change (Finsupp.single (Pi.single a.succ (1 : ℤ)) (1 : ℤ))
          (@Fin.cons m (fun _ => ℤ) 0 f -
            (Pi.single (0 : Fin (m + 1)) (-1 : ℤ) : Fin (m + 1) → ℤ)) = 0
        rw [Finsupp.single_apply]
        have hne :
            @Fin.cons m (fun _ => ℤ) 0 f -
              (Pi.single (0 : Fin (m + 1)) (-1 : ℤ) : Fin (m + 1) → ℤ) ≠
                Pi.single a.succ 1 := by
          intro h
          have h0 := congrFun h 0
          simp at h0
        simp [hne]
      rw [hzero_term, sub_zero]
      change (Finsupp.single (0 : Fin (m + 1) → ℤ) (1 : ℤ)) (Fin.cons 0 f) =
        (Finsupp.single (0 : Fin m → ℤ) (1 : ℤ)) f
      simp only [Finsupp.single_apply]
      have hcond : (@Fin.cons m (fun _ => ℤ) 0 f = 0) ↔ (f = 0) := by
        constructor
        · intro h; ext j; have := congrFun h j.succ; simpa using this
        · rintro rfl; ext i; refine Fin.cases ?_ ?_ i <;> simp
      simp only [hcond]
  rw [hvdm_split, ← zero_add (0 : ℤ),
    projTopZero_mul (degZeroLe_prod Finset.univ _ (fun j _ => hfac_deg j))
      (degZeroLe_shiftVars (vdmRatio m)),
    hfac_proj Finset.univ, one_mul, projTopZero_zero_shiftVars]

lemma projTopZero_e2Power (m : ℕ) {k : ℕ} (hk : 0 < k) :
    projTopZero (k : ℤ) (e2Power (m + 1) k) = pSumSingle m k := by
  have he2_split :
      e2Power (m + 1) k =
        lvar 0 (k : ℤ) * shiftVars m (pSumSingle m k) + shiftVars m (e2Power m k) := by
    unfold e2Power pSumSingle
    rw [map_sum, map_sum, Finset.mul_sum]
    let S := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p => p.1 < p.2)
    let S0 := S.filter (fun p => p.1 = 0)
    let S1 := S.filter (fun p => p.1 ≠ 0)
    have hunion : S = S0 ∪ S1 := by
      ext p
      simp only [S, S0, S1, Finset.mem_union, Finset.mem_filter]
      by_cases hp : p.1 = 0 <;> simp [hp]
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    change (∑ p ∈ S, lvar p.1 (k : ℤ) * lvar p.2 (k : ℤ)) = _
    rw [hunion, Finset.sum_union hdisj]
    congr 1
    · symm
      refine Finset.sum_bij (fun j _ => (0, j.succ)) ?_ ?_ ?_ ?_
      · intro j _; simp [S0, S, Fin.succ_pos]
      · intro j1 _ j2 _ h; exact Fin.succ_inj.mp (Prod.mk.inj h).2
      · intro p hp
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp2 : p.2 ≠ 0 := by rw [← hp.2]; exact ne_of_gt hp.1
        exact ⟨p.2.pred hp2, Finset.mem_univ _, Prod.ext hp.2.symm (Fin.succ_pred p.2 hp2)⟩
      · intro j _; simp [shiftVars_lvar]
    · symm
      refine Finset.sum_bij (fun q _ => (q.1.succ, q.2.succ)) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.succ_lt_succ_iff.mpr hq.2, Fin.succ_ne_zero q.1⟩
      · intro q1 _ q2 _ h
        rcases q1 with ⟨a1, b1⟩
        rcases q2 with ⟨a2, b2⟩
        simp only [Prod.mk.injEq, Fin.succ_inj] at h
        exact Prod.ext h.1 h.2
      · intro p hp
        simp only [S1, S, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        have hp2 : p.2 ≠ 0 := fun h => by rw [h] at hp; exact (Fin.not_lt_zero p.1) hp.1
        refine ⟨(p.1.pred hp.2, p.2.pred hp2), ?_,
          Prod.ext (Fin.succ_pred p.1 hp.2) (Fin.succ_pred p.2 hp2)⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        apply Fin.succ_lt_succ_iff.mp
        rw [Fin.succ_pred p.1 hp.2, Fin.succ_pred p.2 hp2]
        exact hp.1
      · intro q _; simp [map_mul, shiftVars_lvar]
  rw [he2_split, projTopZero_add,
    projTopZero_of_gt_zero (by exact_mod_cast hk) (e2Power m k), add_zero]
  ext f
  rw [projTopZero_coeff, coeff_lvar_mul]
  have hsub :
      @Fin.cons m (fun _ => ℤ) (k : ℤ) f -
        (Pi.single (0 : Fin (m + 1)) (k : ℤ) : Fin (m + 1) → ℤ) =
          @Fin.cons m (fun _ => ℤ) 0 f := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  rw [hsub, ← projTopZero_coeff, projTopZero_zero_shiftVars]

lemma projTopZero_e2Power_list (m : ℕ) :
    ∀ (L : List ℕ), (∀ k ∈ L, 0 < k) →
      projTopZero (L.sum : ℤ) ((L.map (e2Power (m + 1))).prod) = pSumList m L
  | [], _ => by
    unfold pSumList
    simp only [List.sum_nil, Nat.cast_zero, List.map_nil, List.prod_nil]
    simpa using projTopZero_zero_shiftVars (1 : LPoly m)
  | k :: tl, hpos => by
    have hk : 0 < k := hpos k List.mem_cons_self
    have htl : ∀ x ∈ tl, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem k hx)
    simp only [List.sum_cons, Nat.cast_add, List.map_cons, List.prod_cons, pSumList]
    rw [projTopZero_mul (degZeroLe_e2Power m k) (degZeroLe_e2Power_list m tl),
      projTopZero_e2Power m hk, projTopZero_e2Power_list m tl htl]
    rfl

/-- Prepend a top part `n` to any partition `ν ⊢ n` (note `ν₁ ≤ n` automatically). -/
def prependTop {n : ℕ} (hn : 0 < n) (nu : Partition n) : Partition (2 * n) where
  parts := n :: nu.parts
  pos := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hn
    · exact nu.pos x hmem
  sorted := by
    rw [List.pairwise_cons]
    refine ⟨?_, nu.sorted⟩
    intro x hx
    have hle : x ≤ nu.parts.sum := List.le_sum_of_mem hx
    rw [nu.sum_eq] at hle
    exact hle
  sum_eq := by
    simp only [List.sum_cons, nu.sum_eq]
    omega

/-- **Top-Row Character Reduction Theorem**:
For any `n > 0` and any `λ, ν ⊢ n`, the signed `Ev(λ)` character sum at `μ = (n, ν) ⊢ 2n`
collapses to `2^{ℓ(λ)} χ^ν_λ`. -/
theorem signedEvSum_prependTop {n : ℕ} (hn : 0 < n) (lam nu : Partition n) :
    signedEvSum lam (prependTop hn nu) = (2 ^ lam.parts.length : ℤ) * chi nu lam := by
  let m := nu.parts.length
  unfold signedEvSum
  rw [sum_Ev_signed_chi_eq_ct lam (prependTop hn nu) (m := m + 1)
    (by simp [prependTop, m])]
  congr 1
  have hdeg_inv : DegZeroLe (invPartMonom (m + 1) (prependTop hn nu)) (-(n : ℤ)) := by
    intro e he
    have he' :
        e ∈ (Finsupp.single (fun i : Fin (m + 1) => -((prependTop hn nu).get i.val : ℤ))
          (1 : ℤ)).support := he
    have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
    subst this
    simp [prependTop, Partition.get]
  have hproj_inv :
      projTopZero (-(n : ℤ)) (invPartMonom (m + 1) (prependTop hn nu)) = invPartMonom m nu := by
    ext f
    rw [projTopZero_coeff]
    change (Finsupp.single (fun i : Fin (m + 1) => -((prependTop hn nu).get i.val : ℤ)) (1 : ℤ))
        (Fin.cons (-(n : ℤ)) f) =
      (Finsupp.single (fun j : Fin m => -(nu.get j.val : ℤ)) (1 : ℤ)) f
    simp only [Finsupp.single_apply]
    have hcond :
        (Fin.cons (-(n : ℤ)) f =
          fun i : Fin (m + 1) => -((prependTop hn nu).get i.val : ℤ)) ↔
        (f = fun j : Fin m => -(nu.get j.val : ℤ)) := by
      constructor
      · intro h; ext j
        have := congrFun h j.succ
        simpa [prependTop, Partition.get] using this
      · rintro rfl
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [prependTop, Partition.get]
        · intro j; simp [prependTop, Partition.get]
    simp only [hcond]
  have hsum_lam : (lam.parts.sum : ℤ) = (n : ℤ) := by exact_mod_cast lam.sum_eq
  rw [ct_eq_ct_projTopZero]
  have hzero_sum : (0 : ℤ) = (-(n : ℤ) + 0) + (lam.parts.sum : ℤ) := by
    rw [hsum_lam]; ring
  conv_lhs => rw [hzero_sum]
  rw [projTopZero_mul (degZeroLe_mul hdeg_inv (degZeroLe_vdmRatio m))
    (degZeroLe_e2Power_list m lam.parts),
    projTopZero_mul hdeg_inv (degZeroLe_vdmRatio m),
    hproj_inv, projTopZero_vdmRatio m, projTopZero_e2Power_list m lam.parts lam.pos,
    chi_eq_frobeniusEval nu lam (le_refl m)]
  rfl

/-! ### Universal Counterexample Family `λ_N = (2N - 1, 2, 1) ⊢ 2N + 2` for `N ≥ 3` -/

/-- Universal threshold counterexample partition `λ_N = (2N - 1, 2, 1) ⊢ 2N + 2` for `N ≥ 3`. -/
def counterPart (N : ℕ) (hN : 3 ≤ N) : Partition (2 * N + 2) where
  parts := [2 * N - 1, 2, 1]
  pos := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  sorted := by simp; omega
  sum_eq := by simp; omega

lemma counterPart_RHS_extra_eq_neg_eight (N : ℕ) (hN : 3 ≤ N) :
    signedEvSum (counterPart N hN) (twoColPart (2 * N + 2)) = -8 := by
  have h1 : signedEvSum (counterPart N hN) (twoColPart (2 * N + 2)) =
      amdeberhanLHS 1 (counterPart N hN) := by
    rw [conjecture_2_3_all_partitions, amdeberhanRHS_eq_sum_signedEvSum,
      R_bounded_head_two_eq_singleton, Finset.sum_singleton]
  rw [h1, conjecture_2_3_closed_ct]
  simp only [counterPart, List.length_cons, List.length_nil, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  set K : LPoly 1 := (1 - lvar 0 1) * (trinomFactor1 2 * trinomFactor1 1)
  have hcomm :
      (1 - lvar 0 1) * (trinomFactor1 (2 * N - 1) * (trinomFactor1 2 * trinomFactor1 1)) =
        trinomFactor1 (2 * N - 1) * K := by
    dsimp [K]; ring
  rw [hcomm]
  have hK_deg : ∀ e ∈ K.coeff.support, -4 ≤ e 0 ∧ e 0 ≤ 4 := by
    have hbd : ∀ {P Q : LPoly 1} {a1 b1 a2 b2 : ℤ},
        (∀ e ∈ P.coeff.support, a1 ≤ e 0 ∧ e 0 ≤ b1) →
        (∀ e ∈ Q.coeff.support, a2 ≤ e 0 ∧ e 0 ≤ b2) →
        ∀ e ∈ (P * Q).coeff.support, a1 + a2 ≤ e 0 ∧ e 0 ≤ b1 + b2 := by
      intro P Q a1 b1 a2 b2 hP hQ e he
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul, Finsupp.sum] at he
      obtain ⟨x, hx, hsum⟩ := Finset.exists_ne_zero_of_sum_ne_zero he
      rw [Finsupp.sum] at hsum
      obtain ⟨y, hy, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
      split_ifs at hterm with hxy
      · subst hxy
        have hx0 := hP x hx
        have hy0 := hQ y hy
        simp only [Pi.add_apply]
        omega
      · exact False.elim (hterm rfl)
    have hbd_add : ∀ {P Q : LPoly 1} {a b : ℤ},
        (∀ e ∈ P.coeff.support, a ≤ e 0 ∧ e 0 ≤ b) →
        (∀ e ∈ Q.coeff.support, a ≤ e 0 ∧ e 0 ≤ b) →
        ∀ e ∈ (P + Q).coeff.support, a ≤ e 0 ∧ e 0 ≤ b := by
      intro P Q a b hP hQ e he
      have he' : e ∈ (P.coeff + Q.coeff).support := he
      rcases Finset.mem_union.mp (Finsupp.support_add he') with h | h
      · exact hP e h
      · exact hQ e h
    have hlvar_bd : ∀ (d a b : ℤ), a ≤ d → d ≤ b →
        ∀ e ∈ (lvar (0 : Fin 1) d).coeff.support, a ≤ e 0 ∧ e 0 ≤ b := by
      intro d a b ha hb e he
      have he' : e ∈ (Finsupp.single (Pi.single (0 : Fin 1) d) (1 : ℤ)).support := he
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
      subst this
      simp; omega
    have hone_bd : ∀ (a b : ℤ), a ≤ 0 → 0 ≤ b →
        ∀ e ∈ (1 : LPoly 1).coeff.support, a ≤ e 0 ∧ e 0 ≤ b := by
      intro a b ha hb e he
      have he' : e ∈ (Finsupp.single (0 : Fin 1 → ℤ) (1 : ℤ)).support := he
      have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
      subst this
      simp; omega
    have h1_bd : ∀ e ∈ (1 - lvar (0 : Fin 1) 1).coeff.support, -1 ≤ e 0 ∧ e 0 ≤ 1 := by
      rw [sub_eq_add_neg]
      apply hbd_add (hone_bd (-1) 1 (by omega) (by omega))
      intro e he
      have he' : e ∈ (-(lvar (0 : Fin 1) 1).coeff).support := he
      rw [Finsupp.support_neg] at he'
      exact hlvar_bd 1 (-1) 1 (by omega) (by omega) e he'
    have ht2_bd : ∀ e ∈ (trinomFactor1 2).coeff.support, -2 ≤ e 0 ∧ e 0 ≤ 2 := by
      unfold trinomFactor1
      exact hbd_add
        (hbd_add (hlvar_bd (-2) (-2) 2 (by omega) (by omega))
          (hone_bd (-2) 2 (by omega) (by omega)))
        (hlvar_bd 2 (-2) 2 (by omega) (by omega))
    have ht1_bd : ∀ e ∈ (trinomFactor1 1).coeff.support, -1 ≤ e 0 ∧ e 0 ≤ 1 := by
      unfold trinomFactor1
      exact hbd_add
        (hbd_add (hlvar_bd (-1) (-1) 1 (by omega) (by omega))
          (hone_bd (-1) 1 (by omega) (by omega)))
        (hlvar_bd 1 (-1) 1 (by omega) (by omega))
    have hprod_bd := hbd h1_bd (hbd ht2_bd ht1_bd)
    intro e he
    have := hprod_bd e he
    omega
  have hct_shift_zero : ∀ d : ℤ, (d < -4 ∨ 4 < d) → ct (lvar 0 d * K) = 0 := by
    intro d hd
    unfold ct
    rw [coeff_lvar_mul]
    by_contra hne
    have hbd := hK_deg (0 - Pi.single 0 d) (Finsupp.mem_support_iff.mpr hne)
    simp only [Pi.sub_apply, Pi.zero_apply, Pi.single_eq_same] at hbd
    omega
  have hd_gt : 4 < ((2 * N - 1 : ℕ) : ℤ) := by omega
  have hct_reduce : ct (trinomFactor1 (2 * N - 1) * K) = ct K := by
    unfold trinomFactor1
    rw [add_mul, add_mul, one_mul, ct_add, ct_add,
      hct_shift_zero (-((2 * N - 1 : ℕ) : ℤ)) (Or.inl (by omega)),
      hct_shift_zero ((2 * N - 1 : ℕ) : ℤ) (Or.inr hd_gt)]
    ring
  rw [hct_reduce]
  have hK_expand :
      K = lvar 0 (-3) + lvar 0 (-1) - lvar 0 0 + lvar 0 1 - lvar 0 2 - lvar 0 4 := by
    dsimp [K, trinomFactor1]
    have h_calc :
        (1 - lvar (0 : Fin 1) 1) *
          ((lvar 0 (-(2 : ℤ)) + 1 + lvar 0 (2 : ℤ)) *
            (lvar 0 (-(1 : ℤ)) + 1 + lvar 0 (1 : ℤ))) =
        lvar 0 (-2) * lvar 0 (-1) + lvar 0 (-2) + lvar 0 (-2) * lvar 0 1 +
          lvar 0 (-1) + 1 + lvar 0 1 +
          lvar 0 2 * lvar 0 (-1) + lvar 0 2 + lvar 0 2 * lvar 0 1 -
        (lvar 0 1 * (lvar 0 (-2) * lvar 0 (-1)) + lvar 0 1 * lvar 0 (-2) +
          lvar 0 1 * (lvar 0 (-2) * lvar 0 1) +
          lvar 0 1 * lvar 0 (-1) + lvar 0 1 + lvar 0 1 * lvar 0 1 +
          lvar 0 1 * (lvar 0 2 * lvar 0 (-1)) + lvar 0 1 * lvar 0 2 +
          lvar 0 1 * (lvar 0 2 * lvar 0 1)) := by ring
    rw [h_calc]
    repeat rw [lvar_mul_same]
    norm_num
    rw [lvar_zero_eq_one]
    ring
  rw [hK_expand]
  simp only [ct_add, ct_sub, ct_lvar1]
  norm_num

/-- Set of all even-row partitions of `M`. -/
def R_even (M : ℕ) : Finset (Partition M) :=
  (Finset.univ : Finset (Partition M)).filter (fun nu => ∀ x ∈ nu.parts, Even x)

private def nu1Counter (N : ℕ) (hN : 3 ≤ N) : Partition (2 * N + 2) where
  parts := [2 * N + 2]
  pos := by intro x hx; simp at hx; subst hx; omega
  sorted := by simp
  sum_eq := by simp

private def nu2Counter (N : ℕ) (hN : 3 ≤ N) : Partition (2 * N + 2) where
  parts := [2 * N - 2, 4]
  pos := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  sorted := by simp; omega
  sum_eq := by simp; omega

private def nu3Counter (N : ℕ) (hN : 3 ≤ N) : Partition (2 * N + 2) where
  parts := [2 * N - 2, 2, 2]
  pos := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  sorted := by simp; omega
  sum_eq := by simp; omega

private def nu4Counter (N : ℕ) (hN : 3 ≤ N) : Partition (2 * N + 2) where
  parts := [2 * N - 4, 2, 2, 2]
  pos := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  sorted := by simp; omega
  sum_eq := by simp; omega

private def rowThree : Partition 3 where
  parts := [3]
  pos := by intro x hx; simp at hx; omega
  sorted := by simp
  sum_eq := by simp

private def colThree : Partition 3 where
  parts := [1, 1, 1]
  pos := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  sorted := by simp
  sum_eq := by simp

lemma even_list_sum_ge_two_mul_length :
    ∀ (L : List ℕ), (∀ x ∈ L, 0 < x) → (∀ x ∈ L, Even x) → 2 * L.length ≤ L.sum
  | [], _, _ => by simp
  | a :: tl, hpos, hev => by
    have ha_pos : 0 < a := hpos a List.mem_cons_self
    obtain ⟨r, hr⟩ := hev a List.mem_cons_self
    have htl := even_list_sum_ge_two_mul_length tl
      (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      (fun x hx => hev x (List.mem_cons_of_mem a hx))
    simp only [List.length_cons, List.sum_cons]
    omega

lemma even_partition_2N2_length_le {N : ℕ} (nu : Partition (2 * N + 2))
    (hev : ∀ x ∈ nu.parts, Even x) :
    nu.parts.length ≤ N + 1 := by
  have h2 := even_list_sum_ge_two_mul_length nu.parts nu.pos hev
  rw [nu.sum_eq] at h2
  omega

lemma even_list_eq_replicate_two :
    ∀ (L : List ℕ), (∀ x ∈ L, 0 < x) → (∀ x ∈ L, Even x) → L.sum = 2 * L.length →
      L = List.replicate L.length 2
  | [], _, _, _ => by simp
  | a :: tl, hpos, hev, hsum => by
    have ha_pos : 0 < a := hpos a List.mem_cons_self
    obtain ⟨r, hr⟩ := hev a List.mem_cons_self
    have htl_pos : ∀ x ∈ tl, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
    have htl_ev : ∀ x ∈ tl, Even x := fun x hx => hev x (List.mem_cons_of_mem a hx)
    have htl_ge := even_list_sum_ge_two_mul_length tl htl_pos htl_ev
    simp only [List.length_cons, List.sum_cons] at hsum ⊢
    have ha2 : a = 2 := by omega
    have htl_sum : tl.sum = 2 * tl.length := by omega
    have hih := even_list_eq_replicate_two tl htl_pos htl_ev htl_sum
    rw [List.replicate_succ, ha2, ← hih]

lemma sum_chi_R_even_counterPart_eq_zero (N : ℕ) (hN : 3 ≤ N) :
    (∑ nu ∈ R_even (2 * N + 2), chi nu (counterPart N hN)) = 0 := by
  let m := N + 1
  let k := 2 * N - 1
  have hk_pos : 0 < k := by dsimp [k]; omega
  have htl_pos : ∀ x ∈ ([2, 1] : List ℕ), 0 < x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl <;> omega
  have htl_sum : ([2, 1] : List ℕ).sum = 3 := rfl
  have hk_add : k + 3 = 2 * N + 2 := by dsimp [k]; omega
  -- Zero-padding membership in `mayaSet (N + 1) nu`
  have hzero_pad_maya :
      ∀ (nu : Partition (2 * N + 2)) (s : ℕ),
        nu.parts.length ≤ m → s < m - nu.parts.length → s ∈ mayaSet m nu := by
    intro nu s hlen hs
    have hi_lt : N - s < m := by dsimp [m] at hs ⊢; omega
    have hi_ge : nu.parts.length ≤ N - s := by dsimp [m] at hs; omega
    have hb : betaNat m nu ⟨N - s, hi_lt⟩ = s := by
      dsimp [betaNat, m]
      rw [nu.get_eq_zero_of_le hi_ge]
      omega
    rw [← hb]
    exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
  -- Any `nu ∈ R_even (2N+2)` outside `{nu1, nu2, nu3, nu4}` has `chi nu (counterPart N hN) = 0`
  -- and any `j ≠ 0` has no valid `(2N-1)`-rim hook.
  have h_no_j_pos :
      ∀ (nu : Partition (2 * N + 2)), nu ∈ R_even (2 * N + 2) →
        ∀ j : Fin m, j ≠ 0 →
          ¬ (k ≤ betaNat m nu j ∧ betaNat m nu j - k ∉ mayaSet m nu) := by
    intro nu hnu j hj0 ⟨hkx, hnotin⟩
    rw [R_even, Finset.mem_filter] at hnu
    have hlen : nu.parts.length ≤ m := even_partition_2N2_length_le nu hnu.2
    have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj0 (Fin.ext h))
    by_cases hj_lt_len : j.val < nu.parts.length
    · have hnot_pad : m - nu.parts.length ≤ betaNat m nu j - k := by
        by_contra hlt
        exact hnotin (hzero_pad_maya nu _ hlen (not_le.mp hlt))
      dsimp [betaNat, m, k] at hkx hnot_pad
      have hgj_ge : 2 * N - nu.parts.length + j.val ≤ nu.get j.val := by omega
      have hg0_ge : nu.get j.val ≤ nu.get 0 := by
        rcases hparts : nu.parts with _ | ⟨a, tl⟩
        · simp [hparts] at hj_lt_len
        · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hj_pos)
          have h0 : nu.get 0 = a := by simp [Partition.get, hparts]
          have hj_mem : nu.get j.val ∈ tl := by
            have hlt_tl : j' < tl.length := by rw [hparts] at hj_lt_len; simp at hj_lt_len; omega
            have hget : nu.get j.val = tl[j'] := by simp [Partition.get, hparts, hj', hlt_tl]
            rw [hget]; exact List.getElem_mem hlt_tl
          have hpw := (List.pairwise_cons.mp (hparts ▸ nu.sorted)).1
          rw [h0]; exact hpw _ hj_mem
      -- Sum of `nu.parts` is at least `nu.get 0 + nu.get j + 2 * (ℓ - 2)`
      have hsum_bound : nu.get 0 + nu.get j.val + 2 * (nu.parts.length - 2) ≤ 2 * N + 2 := by
        rcases hparts : nu.parts with _ | ⟨a, tl⟩
        · simp [hparts] at hj_lt_len
        · obtain ⟨j', hj'⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hj_pos)
          have hlt_tl : j' < tl.length := by rw [hparts] at hj_lt_len; simp at hj_lt_len; omega
          have h0 : nu.get 0 = a := by simp [Partition.get, hparts]
          have hgj : nu.get j.val = tl[j'] := by simp [Partition.get, hparts, hj', hlt_tl]
          have hsplit : tl = (tl.take j') ++ (tl[j'] :: tl.drop (j' + 1)) := by
            rw [List.cons_getElem_drop_succ (h := hlt_tl), List.take_append_drop]
          have hrest_ev : ∀ x ∈ (tl.take j' ++ tl.drop (j' + 1)), Even x := by
            intro x hx
            apply hnu.2 x
            rw [hparts, List.mem_cons]; right
            rcases List.mem_append.mp hx with h1 | h2
            · exact List.mem_of_mem_take h1
            · exact List.mem_of_mem_drop h2
          have hrest_pos : ∀ x ∈ (tl.take j' ++ tl.drop (j' + 1)), 0 < x := by
            intro x hx
            apply nu.pos x
            rw [hparts, List.mem_cons]; right
            rcases List.mem_append.mp hx with h1 | h2
            · exact List.mem_of_mem_take h1
            · exact List.mem_of_mem_drop h2
          have hge2 := even_list_sum_ge_two_mul_length _ hrest_pos hrest_ev
          have hlen_rest : (tl.take j' ++ tl.drop (j' + 1)).length = tl.length - 1 := by
            have := congrArg List.length hsplit
            simp only [List.length_append, List.length_cons] at this ⊢
            omega
          have hsum_tl : tl.sum = tl[j'] + (tl.take j' ++ tl.drop (j' + 1)).sum := by
            conv_lhs => rw [hsplit]
            rw [List.sum_append, List.sum_cons, List.sum_append]
            omega
          have htot := nu.sum_eq
          rw [hparts, List.sum_cons, hsum_tl] at htot
          rw [h0, hgj]
          simp only [List.length_cons]
          omega
      omega
    · have hget0 : nu.get j.val = 0 := nu.get_eq_zero_of_le (not_lt.mp hj_lt_len)
      dsimp [betaNat, m, k] at hkx
      rw [hget0] at hkx
      omega
  let S4 : Finset (Partition (2 * N + 2)) :=
    {nu1Counter N hN, nu2Counter N hN, nu3Counter N hN, nu4Counter N hN}
  have hS4_sub : S4 ⊆ R_even (2 * N + 2) := by
    intro nu hnu
    simp only [S4, Finset.mem_insert, Finset.mem_singleton] at hnu
    rw [R_even, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rcases hnu with rfl | rfl | rfl | rfl
    · intro x hx; simp [nu1Counter] at hx; subst hx; exact ⟨N + 1, by omega⟩
    · intro x hx; simp [nu2Counter] at hx
      rcases hx with rfl | rfl
      · exact ⟨N - 1, by omega⟩
      · exact ⟨2, rfl⟩
    · intro x hx; simp only [nu3Counter, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact ⟨N - 1, by omega⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
    · intro x hx; simp only [nu4Counter, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact ⟨N - 2, by omega⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
  -- Step evaluation helper using `charList_cons_step` at `m = N + 1`
  have hstep_gen :
      ∀ (M : ℕ) (hM : k + 3 = M) (p : Partition M), p.parts.length ≤ m →
        charList p (k :: [2, 1]) =
          ∑ j ∈ (Finset.univ : Finset (Fin m)).filter
              (fun j => k ≤ betaNat m p j ∧ betaNat m p j - k ∉ mayaSet m p),
            ∑ rho ∈ (Finset.univ : Finset (Partition 3)).filter
                (fun rho => rho.parts.length ≤ m ∧
                  mayaSet m rho =
                    insert (betaNat m p j - k) ((mayaSet m p).erase (betaNat m p j))),
              (-1 : ℤ) ^ ((mayaSet m p).filter
                (fun t => betaNat m p j - k < t ∧ t < betaNat m p j)).card *
                charList rho [2, 1] := by
    intro M hM p hp
    subst hM
    exact charList_cons_step k hk_pos [2, 1] htl_pos htl_sum p hp
  have hchi_step :
      ∀ nu ∈ R_even (2 * N + 2),
        chi nu (counterPart N hN) =
          if k ≤ betaNat m nu 0 ∧ betaNat m nu 0 - k ∉ mayaSet m nu then
            ∑ rho ∈ (Finset.univ : Finset (Partition 3)).filter
                (fun rho => rho.parts.length ≤ m ∧
                  mayaSet m rho =
                    insert (betaNat m nu 0 - k) ((mayaSet m nu).erase (betaNat m nu 0))),
              (-1 : ℤ) ^ ((mayaSet m nu).filter
                (fun t => betaNat m nu 0 - k < t ∧ t < betaNat m nu 0)).card *
                charList rho [2, 1]
          else 0 := by
    intro nu hnu
    rw [chi_eq_charList]
    have hparts_c : (counterPart N hN).parts = k :: [2, 1] := rfl
    rw [hparts_c]
    have hlen : nu.parts.length ≤ m :=
      even_partition_2N2_length_le nu (Finset.mem_filter.mp hnu).2
    rw [hstep_gen (2 * N + 2) hk_add nu hlen]
    have hnu'_eq :
        (Finset.univ : Finset (Fin m)).filter
          (fun j => k ≤ betaNat m nu j ∧ betaNat m nu j - k ∉ mayaSet m nu) =
        if k ≤ betaNat m nu 0 ∧ betaNat m nu 0 - k ∉ mayaSet m nu then {0} else ∅ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hj0 : j = 0
      · subst hj0
        split_ifs with h0
        · simp [h0]
        · simp [h0]
      · have hno := h_no_j_pos nu hnu j hj0
        split_ifs with h0
        · simp [hno, hj0]
        · simp [hno]
    rw [hnu'_eq]
    split_ifs with h0
    · rw [Finset.sum_singleton]
    · simp
  rw [← Finset.sum_subset hS4_sub]
  · -- Pairwise distinctness of `nu1, nu2, nu3, nu4` via lengths 1, 2, 3, 4
    have hne12 : nu1Counter N hN ≠ nu2Counter N hN := fun h => by
      have := congrArg (fun p => p.parts.length) h; simp [nu1Counter, nu2Counter] at this
    have hne13 : nu1Counter N hN ≠ nu3Counter N hN := fun h => by
      have := congrArg (fun p => p.parts.length) h; simp [nu1Counter, nu3Counter] at this
    have hne14 : nu1Counter N hN ≠ nu4Counter N hN := fun h => by
      have := congrArg (fun p => p.parts.length) h; simp [nu1Counter, nu4Counter] at this
    have hne23 : nu2Counter N hN ≠ nu3Counter N hN := fun h => by
      have := congrArg (fun p => p.parts.length) h; simp [nu2Counter, nu3Counter] at this
    have hne24 : nu2Counter N hN ≠ nu4Counter N hN := fun h => by
      have := congrArg (fun p => p.parts.length) h; simp [nu2Counter, nu4Counter] at this
    have hne34 : nu3Counter N hN ≠ nu4Counter N hN := fun h => by
      have := congrArg (fun p => p.parts.length) h; simp [nu3Counter, nu4Counter] at this
    dsimp [S4]
    rw [Finset.sum_insert (by simp [hne12, hne13, hne14]),
      Finset.sum_insert (by simp [hne23, hne24]),
      Finset.sum_insert (by simp [hne34]),
      Finset.sum_singleton]
    -- Uniqueness of `rho` from `mayaSet m rho`
    have hmaya_unique :
        ∀ (rho0 : Partition 3), rho0.parts.length ≤ m →
          (Finset.univ : Finset (Partition 3)).filter
            (fun rho => rho.parts.length ≤ m ∧ mayaSet m rho = mayaSet m rho0) = {rho0} := by
      intro rho0 hlen0
      ext rho
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨hlen, hmeq⟩
        exact mu_eq_of_mayaSet_eq hlen hlen0 hmeq
      · rintro rfl
        exact ⟨hlen0, rfl⟩
    -- Exact Maya sets of `rowThree`, `colThree`, `nu1`, `nu2`, `nu3`, `nu4`
    have hmaya_rowThree : mayaSet m rowThree = insert (N + 3) (Finset.range N) := by
      ext t
      simp only [mayaSet, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi0 : i.val = 0
        · left; simp [betaNat, rowThree, Partition.get, hi0, m]; omega
        · right
          have hge1 : 1 ≤ i.val := Nat.pos_of_ne_zero hi0
          have hget : rowThree.get i.val = 0 := rowThree.get_eq_zero_of_le (by simp [rowThree]; omega)
          have his := i.isLt
          dsimp [betaNat, m] at his ⊢
          rw [hget]; omega
      · rintro (rfl | hlt)
        · refine ⟨0, ?_⟩
          simp [betaNat, rowThree, Partition.get, m]; omega
        · refine ⟨⟨N - t, by dsimp [m]; omega⟩, ?_⟩
          have hge1 : rowThree.parts.length ≤ N - t := by simp [rowThree]; omega
          dsimp [betaNat, m]
          rw [rowThree.get_eq_zero_of_le hge1]; omega
    have hmaya_colThree :
        mayaSet m colThree =
          insert (N + 1) (insert N (insert (N - 1) (Finset.range (N - 2)))) := by
      ext t
      simp only [mayaSet, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        have his := i.isLt
        by_cases hi0 : i.val = 0
        · left; simp [betaNat, colThree, Partition.get, hi0, m]; omega
        · by_cases hi1 : i.val = 1
          · right; left; simp [betaNat, colThree, Partition.get, hi1, m]; omega
          · by_cases hi2 : i.val = 2
            · right; right; left; simp [betaNat, colThree, Partition.get, hi2, m]; omega
            · right; right; right
              have hge3 : colThree.parts.length ≤ i.val := by simp [colThree]; omega
              dsimp [betaNat, m] at his ⊢
              rw [colThree.get_eq_zero_of_le hge3]; omega
      · rintro (rfl | rfl | rfl | hlt)
        · refine ⟨0, ?_⟩; simp [betaNat, colThree, Partition.get, m]; omega
        · refine ⟨⟨1, by dsimp [m]; omega⟩, ?_⟩; simp [betaNat, colThree, Partition.get, m]; omega
        · refine ⟨⟨2, by dsimp [m]; omega⟩, ?_⟩; simp [betaNat, colThree, Partition.get, m]; omega
        · refine ⟨⟨N - t, by dsimp [m]; omega⟩, ?_⟩
          have hge3 : colThree.parts.length ≤ N - t := by simp [colThree]; omega
          dsimp [betaNat, m]
          rw [colThree.get_eq_zero_of_le hge3]; omega
    have hmaya_nu1 : mayaSet m (nu1Counter N hN) = insert (3 * N + 2) (Finset.range N) := by
      ext t
      simp only [mayaSet, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi0 : i.val = 0
        · left; simp [betaNat, nu1Counter, Partition.get, hi0, m]; omega
        · right
          have hge1 : (nu1Counter N hN).parts.length ≤ i.val := by simp [nu1Counter]; omega
          have his := i.isLt
          dsimp [betaNat, m] at his ⊢
          rw [(nu1Counter N hN).get_eq_zero_of_le hge1]; omega
      · rintro (rfl | hlt)
        · refine ⟨0, ?_⟩; simp [betaNat, nu1Counter, Partition.get, m]; omega
        · refine ⟨⟨N - t, by dsimp [m]; omega⟩, ?_⟩
          have hge1 : (nu1Counter N hN).parts.length ≤ N - t := by simp [nu1Counter]; omega
          dsimp [betaNat, m]
          rw [(nu1Counter N hN).get_eq_zero_of_le hge1]; omega
    have hmaya_nu2 :
        mayaSet m (nu2Counter N hN) =
          insert (3 * N - 2) (insert (N + 3) (Finset.range (N - 1))) := by
      ext t
      simp only [mayaSet, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        have his := i.isLt
        by_cases hi0 : i.val = 0
        · left; simp [betaNat, nu2Counter, Partition.get, hi0, m]; omega
        · by_cases hi1 : i.val = 1
          · right; left; simp [betaNat, nu2Counter, Partition.get, hi1, m]; omega
          · right; right
            have hge2 : (nu2Counter N hN).parts.length ≤ i.val := by simp [nu2Counter]; omega
            dsimp [betaNat, m] at his ⊢
            rw [(nu2Counter N hN).get_eq_zero_of_le hge2]; omega
      · rintro (rfl | rfl | hlt)
        · refine ⟨0, ?_⟩; simp [betaNat, nu2Counter, Partition.get, m]; omega
        · refine ⟨⟨1, by dsimp [m]; omega⟩, ?_⟩; simp [betaNat, nu2Counter, Partition.get, m]; omega
        · refine ⟨⟨N - t, by dsimp [m]; omega⟩, ?_⟩
          have hge2 : (nu2Counter N hN).parts.length ≤ N - t := by simp [nu2Counter]; omega
          dsimp [betaNat, m]
          rw [(nu2Counter N hN).get_eq_zero_of_le hge2]; omega
    have hmaya_nu3 :
        mayaSet m (nu3Counter N hN) =
          insert (3 * N - 2) (insert (N + 1) (insert N (Finset.range (N - 2)))) := by
      ext t
      simp only [mayaSet, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        have his := i.isLt
        by_cases hi0 : i.val = 0
        · left; simp [betaNat, nu3Counter, Partition.get, hi0, m]; omega
        · by_cases hi1 : i.val = 1
          · right; left; simp [betaNat, nu3Counter, Partition.get, hi1, m]; omega
          · by_cases hi2 : i.val = 2
            · right; right; left; simp [betaNat, nu3Counter, Partition.get, hi2, m]; omega
            · right; right; right
              have hge3 : (nu3Counter N hN).parts.length ≤ i.val := by simp [nu3Counter]; omega
              dsimp [betaNat, m] at his ⊢
              rw [(nu3Counter N hN).get_eq_zero_of_le hge3]; omega
      · rintro (rfl | rfl | rfl | hlt)
        · refine ⟨0, ?_⟩; simp [betaNat, nu3Counter, Partition.get, m]; omega
        · refine ⟨⟨1, by dsimp [m]; omega⟩, ?_⟩; simp [betaNat, nu3Counter, Partition.get, m]; omega
        · refine ⟨⟨2, by dsimp [m]; omega⟩, ?_⟩; simp [betaNat, nu3Counter, Partition.get, m]; omega
        · refine ⟨⟨N - t, by dsimp [m]; omega⟩, ?_⟩
          have hge3 : (nu3Counter N hN).parts.length ≤ N - t := by simp [nu3Counter]; omega
          dsimp [betaNat, m]
          rw [(nu3Counter N hN).get_eq_zero_of_le hge3]; omega
    have hmaya_nu4 :
        mayaSet m (nu4Counter N hN) =
          insert (3 * N - 4)
            (insert (N + 1) (insert N (insert (N - 1) (Finset.range (N - 3))))) := by
      ext t
      simp only [mayaSet, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_range]
      constructor
      · rintro ⟨i, rfl⟩
        have his := i.isLt
        by_cases hi0 : i.val = 0
        · left; simp [betaNat, nu4Counter, Partition.get, hi0, m]; omega
        · by_cases hi1 : i.val = 1
          · right; left; simp [betaNat, nu4Counter, Partition.get, hi1, m]; omega
          · by_cases hi2 : i.val = 2
            · right; right; left; simp [betaNat, nu4Counter, Partition.get, hi2, m]; omega
            · by_cases hi3 : i.val = 3
              · right; right; right; left
                simp [betaNat, nu4Counter, Partition.get, hi3, m]; omega
              · right; right; right; right
                have hge4 : (nu4Counter N hN).parts.length ≤ i.val := by simp [nu4Counter]; omega
                dsimp [betaNat, m] at his ⊢
                rw [(nu4Counter N hN).get_eq_zero_of_le hge4]; omega
      · rintro (rfl | rfl | rfl | rfl | hlt)
        · refine ⟨0, ?_⟩; simp [betaNat, nu4Counter, Partition.get, m]; omega
        · refine ⟨⟨1, by dsimp [m]; omega⟩, ?_⟩; simp [betaNat, nu4Counter, Partition.get, m]; omega
        · refine ⟨⟨2, by dsimp [m]; omega⟩, ?_⟩; simp [betaNat, nu4Counter, Partition.get, m]; omega
        · refine ⟨⟨3, by dsimp [m]; omega⟩, ?_⟩; simp [betaNat, nu4Counter, Partition.get, m]; omega
        · refine ⟨⟨N - t, by dsimp [m]; omega⟩, ?_⟩
          have hge4 : (nu4Counter N hN).parts.length ≤ N - t := by simp [nu4Counter]; omega
          dsimp [betaNat, m]
          rw [(nu4Counter N hN).get_eq_zero_of_le hge4]; omega
    -- Evaluate each of the 4 terms
    have hval1 : chi (nu1Counter N hN) (counterPart N hN) = charList rowThree [2, 1] := by
      rw [hchi_step (nu1Counter N hN) (hS4_sub (by simp [S4]))]
      have hb0 : betaNat m (nu1Counter N hN) 0 = 3 * N + 2 := by
        simp [betaNat, nu1Counter, Partition.get, m]; omega
      have hsub0 : betaNat m (nu1Counter N hN) 0 - k = N + 3 := by rw [hb0]; dsimp [k]; omega
      have hcond : k ≤ betaNat m (nu1Counter N hN) 0 ∧
          betaNat m (nu1Counter N hN) 0 - k ∉ mayaSet m (nu1Counter N hN) := by
        rw [hsub0, hb0, hmaya_nu1]
        simp only [Finset.mem_insert, Finset.mem_range, not_or]
        dsimp [k]; omega
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcond)), hsub0, hb0]
      have hset_eq :
          insert (N + 3) ((mayaSet m (nu1Counter N hN)).erase (3 * N + 2)) =
            mayaSet m rowThree := by
        rw [hmaya_nu1, hmaya_rowThree]
        ext t
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
        omega
      have hfilt_eq :
          ((mayaSet m (nu1Counter N hN)).filter (fun t => N + 3 < t ∧ t < 3 * N + 2)) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro t ht
        rw [Finset.mem_filter, hmaya_nu1, Finset.mem_insert, Finset.mem_range] at ht
        omega
      simp_rw [hset_eq]
      rw [hmaya_unique rowThree (by simp [rowThree, m]), Finset.sum_singleton, hfilt_eq]
      simp
    have hval2 : chi (nu2Counter N hN) (counterPart N hN) = - charList rowThree [2, 1] := by
      rw [hchi_step (nu2Counter N hN) (hS4_sub (by simp [S4]))]
      have hb0 : betaNat m (nu2Counter N hN) 0 = 3 * N - 2 := by
        simp [betaNat, nu2Counter, Partition.get, m]; omega
      have hsub0 : betaNat m (nu2Counter N hN) 0 - k = N - 1 := by rw [hb0]; dsimp [k]; omega
      have hcond : k ≤ betaNat m (nu2Counter N hN) 0 ∧
          betaNat m (nu2Counter N hN) 0 - k ∉ mayaSet m (nu2Counter N hN) := by
        rw [hsub0, hb0, hmaya_nu2]
        simp only [Finset.mem_insert, Finset.mem_range, not_or]
        dsimp [k]; omega
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcond)), hsub0, hb0]
      have hset_eq :
          insert (N - 1) ((mayaSet m (nu2Counter N hN)).erase (3 * N - 2)) =
            mayaSet m rowThree := by
        rw [hmaya_nu2, hmaya_rowThree]
        ext t
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
        omega
      have hfilt_eq :
          ((mayaSet m (nu2Counter N hN)).filter (fun t => N - 1 < t ∧ t < 3 * N - 2)) =
            {N + 3} := by
        ext t
        rw [Finset.mem_filter, hmaya_nu2]
        simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_singleton]
        omega
      simp_rw [hset_eq]
      rw [hmaya_unique rowThree (by simp [rowThree, m]), Finset.sum_singleton, hfilt_eq]
      simp
    have hval3 : chi (nu3Counter N hN) (counterPart N hN) = charList colThree [2, 1] := by
      rw [hchi_step (nu3Counter N hN) (hS4_sub (by simp [S4]))]
      have hb0 : betaNat m (nu3Counter N hN) 0 = 3 * N - 2 := by
        simp [betaNat, nu3Counter, Partition.get, m]; omega
      have hsub0 : betaNat m (nu3Counter N hN) 0 - k = N - 1 := by rw [hb0]; dsimp [k]; omega
      have hcond : k ≤ betaNat m (nu3Counter N hN) 0 ∧
          betaNat m (nu3Counter N hN) 0 - k ∉ mayaSet m (nu3Counter N hN) := by
        rw [hsub0, hb0, hmaya_nu3]
        simp only [Finset.mem_insert, Finset.mem_range, not_or]
        dsimp [k]; omega
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcond)), hsub0, hb0]
      have hset_eq :
          insert (N - 1) ((mayaSet m (nu3Counter N hN)).erase (3 * N - 2)) =
            mayaSet m colThree := by
        rw [hmaya_nu3, hmaya_colThree]
        ext t
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
        omega
      have hfilt_eq :
          ((mayaSet m (nu3Counter N hN)).filter (fun t => N - 1 < t ∧ t < 3 * N - 2)) =
            {N + 1, N} := by
        ext t
        rw [Finset.mem_filter, hmaya_nu3]
        simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_singleton]
        omega
      simp_rw [hset_eq]
      rw [hmaya_unique colThree (by simp [colThree, m]; omega), Finset.sum_singleton, hfilt_eq]
      rw [Finset.card_insert_of_notMem (by simp), Finset.card_singleton]
      norm_num
    have hval4 : chi (nu4Counter N hN) (counterPart N hN) = - charList colThree [2, 1] := by
      rw [hchi_step (nu4Counter N hN) (hS4_sub (by simp [S4]))]
      have hb0 : betaNat m (nu4Counter N hN) 0 = 3 * N - 4 := by
        simp [betaNat, nu4Counter, Partition.get, m]; omega
      have hsub0 : betaNat m (nu4Counter N hN) 0 - k = N - 3 := by rw [hb0]; dsimp [k]; omega
      have hcond : k ≤ betaNat m (nu4Counter N hN) 0 ∧
          betaNat m (nu4Counter N hN) 0 - k ∉ mayaSet m (nu4Counter N hN) := by
        rw [hsub0, hb0, hmaya_nu4]
        simp only [Finset.mem_insert, Finset.mem_range, not_or]
        dsimp [k]; omega
      rw [ite_eq_left_iff.mpr (fun h => False.elim (h hcond)), hsub0, hb0]
      have hset_eq :
          insert (N - 3) ((mayaSet m (nu4Counter N hN)).erase (3 * N - 4)) =
            mayaSet m colThree := by
        rw [hmaya_nu4, hmaya_colThree]
        ext t
        simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_range]
        omega
      have hfilt_eq :
          ((mayaSet m (nu4Counter N hN)).filter (fun t => N - 3 < t ∧ t < 3 * N - 4)) =
            {N + 1, N, N - 1} := by
        ext t
        rw [Finset.mem_filter, hmaya_nu4]
        simp only [Finset.mem_insert, Finset.mem_range, Finset.mem_singleton]
        omega
      simp_rw [hset_eq]
      rw [hmaya_unique colThree (by simp [colThree, m]; omega), Finset.sum_singleton, hfilt_eq]
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      norm_num
    rw [hval1, hval2, hval3, hval4]
    ring
  · -- Any `nu ∈ R_even (2N+2) \ S4` fails `k ≤ betaNat m nu 0 ∧ betaNat m nu 0 - k ∉ mayaSet m nu`
    intro nu hnu hnotS4
    rw [hchi_step nu hnu]
    split_ifs with h0
    · exfalso
      rcases h0 with ⟨hkx, hnotin⟩
      rw [R_even, Finset.mem_filter] at hnu
      have hlen : nu.parts.length ≤ m := even_partition_2N2_length_le nu hnu.2
      have hnot_pad : m - nu.parts.length ≤ betaNat m nu 0 - k := by
        by_contra hlt
        exact hnotin (hzero_pad_maya nu _ hlen (not_le.mp hlt))
      dsimp [betaNat, m, k] at hkx hnot_pad
      have hg0_ge : 2 * N - nu.parts.length ≤ nu.get 0 := by omega
      rcases hparts : nu.parts with _ | ⟨a, tl⟩
      · have := nu.sum_eq; rw [hparts] at this; simp at this
      · have hg0 : nu.get 0 = a := by simp [Partition.get, hparts]
        have htl_pos : ∀ x ∈ tl, 0 < x := fun x hx => nu.pos x (by rw [hparts]; exact List.mem_cons_of_mem a hx)
        have htl_ev : ∀ x ∈ tl, Even x := fun x hx => hnu.2 x (by rw [hparts]; exact List.mem_cons_of_mem a hx)
        have htl_ge := even_list_sum_ge_two_mul_length tl htl_pos htl_ev
        have hsum := nu.sum_eq
        rw [hparts, List.sum_cons] at hsum
        have hlen_cons : nu.parts.length = tl.length + 1 := by simp [hparts]
        rw [hg0, hlen_cons] at hg0_ge
        have htl_len_le : tl.length ≤ 3 := by omega
        obtain ⟨ra, hra⟩ := hnu.2 a (by rw [hparts]; exact List.mem_cons_self)
        match htl_l : tl.length with
        | 0 =>
          have hnil : tl = [] := List.eq_nil_of_length_eq_zero htl_l
          subst hnil
          simp at hsum
          have heq : nu = nu1Counter N hN := Partition.ext (by simp [nu1Counter, hparts, hsum])
          exact hnotS4 (by simp [S4, heq])
        | 1 =>
          rcases tl with _ | ⟨b, _ | _⟩
          · simp at htl_l
          · simp only [List.length_singleton] at hg0_ge htl_ge
            simp only [List.sum_cons, List.sum_nil] at hsum htl_ge
            have ha_cases : a = 2 * N ∨ a = 2 * N - 2 := by omega
            rcases ha_cases with ha1 | ha2
            · -- `nu = [2N, 2]`: `betaNat 0 - k = N + 1 = betaNat 1`!
              have hb2 : b = 2 := by omega
              have hmem1 : betaNat m nu ⟨1, by dsimp [m]; omega⟩ ∈ mayaSet m nu :=
                Finset.mem_image_of_mem _ (Finset.mem_univ _)
              have heq_b : betaNat m nu 0 - k = betaNat m nu ⟨1, by dsimp [m]; omega⟩ := by
                dsimp [betaNat, m, k]
                simp [Partition.get, hparts, ha1, hb2]
                omega
              exact hnotin (heq_b ▸ hmem1)
            · have hb4 : b = 4 := by omega
              have heq : nu = nu2Counter N hN :=
                Partition.ext (by simp [nu2Counter, hparts, ha2, hb4])
              exact hnotS4 (by simp [S4, heq])
          · simp at htl_l
        | 2 =>
          rw [htl_l] at hg0_ge htl_ge
          have ha_eq : a = 2 * N - 2 := by omega
          have htl_rep := even_list_eq_replicate_two tl htl_pos htl_ev (by omega)
          rw [htl_l] at htl_rep
          have heq : nu = nu3Counter N hN :=
            Partition.ext (by simp [nu3Counter, hparts, ha_eq, htl_rep, List.replicate])
          exact hnotS4 (by simp [S4, heq])
        | 3 =>
          rw [htl_l] at hg0_ge htl_ge
          have ha_eq : a = 2 * N - 4 := by omega
          have htl_rep := even_list_eq_replicate_two tl htl_pos htl_ev (by omega)
          rw [htl_l] at htl_rep
          have heq : nu = nu4Counter N hN :=
            Partition.ext (by simp [nu4Counter, hparts, ha_eq, htl_rep, List.replicate])
          exact hnotS4 (by simp [S4, heq])
        | r + 4 => omega
    · rfl

/-- **Theorem 4B (Universal Counterexample Family and Constant Discrepancy `+8` for `N ≥ 3`)**:
For every `N ≥ 3`, on the threshold partition `λ_N = (2N - 1, 2, 1) ⊢ 2N + 2`,
`amdeberhanLHS N λ_N - amdeberhanRHS N λ_N = 8`. -/
theorem counterexample_N_ge_3 (N : ℕ) (hN : 3 ≤ N) :
    amdeberhanLHS N (counterPart N hN) - amdeberhanRHS N (counterPart N hN) = 8 := by
  set lam := counterPart N hN
  rw [amdeberhanLHS_eq_sum_signedEvSum, amdeberhanRHS_eq_sum_signedEvSum]
  let S_common := (R_set (2 * N + 1) (2 * N + 2)) ∩ (R_bounded_head (2 * N) (2 * N + 2))
  -- 1. Evaluate `RHS - common`: the unique partition in `R_bounded_head (2N) (2N+2) \ S_common`
  --    is `(2^{2N+2}) = twoColPart (2N+2)`, contributing `-8`.
  have hrhs_split :
      (∑ mu ∈ R_bounded_head (2 * N) (2 * N + 2), signedEvSum lam mu) =
        (∑ mu ∈ S_common, signedEvSum lam mu) + (-8) := by
    have hnot_mem_col : twoColPart (2 * N + 2) ∉ S_common := by
      intro hmem
      rw [Finset.mem_inter, R_set, Finset.mem_filter] at hmem
      have hlen := hmem.1.2.1
      simp [twoColPart] at hlen
    have hunion_rhs :
        R_bounded_head (2 * N) (2 * N + 2) = insert (twoColPart (2 * N + 2)) S_common := by
      ext mu
      simp only [S_common, Finset.mem_insert, Finset.mem_inter, R_set, R_bounded_head,
        Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hhead, hev⟩
        by_cases hlen : mu.parts.length ≤ 2 * N + 1
        · exact Or.inr ⟨⟨hlen, hev⟩, ⟨hhead, hev⟩⟩
        · left
          have hle_max : mu.parts.length ≤ 2 * N + 2 := even_partition_length_le mu hev
          have hlen_eq : mu.parts.length = 2 * N + 2 := by omega
          have hsum_eq : mu.parts.sum = 2 * mu.parts.length := by
            rw [mu.sum_eq, hlen_eq]
          have hrep := even_list_eq_replicate_two mu.parts mu.pos hev hsum_eq
          rw [hlen_eq] at hrep
          exact Partition.ext hrep
      · rintro (rfl | ⟨_, h2⟩)
        · have hh2 : (twoColPart (2 * N + 2)).head = 2 := by
            change (List.replicate ((2 * N + 1) + 1) 2).headD 0 = 2
            rw [List.replicate_succ]; rfl
          refine ⟨by rw [hh2]; omega, ?_⟩
          intro x hx
          simp only [twoColPart, List.mem_replicate] at hx
          rw [hx.2]; exact ⟨1, rfl⟩
        · exact h2
    rw [hunion_rhs, Finset.sum_insert hnot_mem_col, add_comm]
    congr 1
    exact counterPart_RHS_extra_eq_neg_eight N hN
  -- 2. Evaluate `LHS - common`: non-vanishing extra shapes have `mu.head = 2N + 2`,
  --    biject with `R_even (2N + 2)` via `prependTop`, and sum to `8 * 0 = 0`.
  have hlhs_split :
      (∑ mu ∈ R_set (2 * N + 1) (2 * N + 2), signedEvSum lam mu) =
        ∑ mu ∈ S_common, signedEvSum lam mu := by
    let S_top := (R_set (2 * N + 1) (2 * N + 2)).filter (fun mu => mu.head = 2 * N + 2)
    have hdisj : Disjoint S_common S_top := by
      rw [Finset.disjoint_left]
      intro mu h1 h2
      simp only [S_common, S_top, Finset.mem_inter, R_bounded_head, Finset.mem_filter] at h1 h2
      omega
    have hsub_lhs : S_common ∪ S_top ⊆ R_set (2 * N + 1) (2 * N + 2) := by
      intro mu hmu
      rcases Finset.mem_union.mp hmu with h1 | h2
      · exact (Finset.mem_inter.mp h1).1
      · exact (Finset.mem_filter.mp h2).1
    rw [← Finset.sum_subset hsub_lhs]
    · rw [Finset.sum_union hdisj]
      suffices htop_zero : (∑ mu ∈ S_top, signedEvSum lam mu) = 0 by
        rw [htop_zero, add_zero]
      have hn_pos : 0 < 2 * N + 2 := by omega
      have hbij :
          (∑ mu ∈ S_top, signedEvSum lam mu) =
            ∑ nu ∈ R_even (2 * N + 2), signedEvSum lam (prependTop hn_pos nu) := by
        symm
        refine Finset.sum_bij (fun nu _ => prependTop hn_pos nu) ?_ ?_ ?_ ?_
        · intro nu hnu
          rw [R_even, Finset.mem_filter] at hnu
          have hlen_nu : nu.parts.length ≤ N + 1 := even_partition_2N2_length_le nu hnu.2
          simp only [S_top, R_set, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨by simp [prependTop]; omega, ?_⟩, by simp [prependTop, Partition.head]⟩
          intro x hx
          simp only [prependTop, List.mem_cons] at hx
          rcases hx with rfl | hmem
          · exact ⟨N + 1, by omega⟩
          · exact hnu.2 x hmem
        · intro nu1 _ nu2 _ heq
          have := congrArg Partition.parts heq
          simp only [prependTop, List.cons.injEq] at this
          exact Partition.ext this.2
        · intro mu hmu
          simp only [S_top, R_set, Finset.mem_filter, Finset.mem_univ, true_and] at hmu
          rcases hmu with ⟨⟨_, hev⟩, hhead⟩
          rcases hparts : mu.parts with _ | ⟨a, tl⟩
          · simp [Partition.head, hparts] at hhead
          · have ha : a = 2 * N + 2 := by simpa [Partition.head, hparts] using hhead
            have hsum_mu := mu.sum_eq
            rw [hparts, List.sum_cons, ha] at hsum_mu
            let nu : Partition (2 * N + 2) :=
              { parts := tl
                pos := fun x hx => mu.pos x (by rw [hparts]; exact List.mem_cons_of_mem a hx)
                sorted := (List.pairwise_cons.mp (hparts ▸ mu.sorted)).2
                sum_eq := by omega }
            refine ⟨nu, ?_, Partition.ext (by simp [prependTop, nu, hparts, ha])⟩
            rw [R_even, Finset.mem_filter]
            refine ⟨Finset.mem_univ _, ?_⟩
            intro x hx
            exact hev x (by rw [hparts]; exact List.mem_cons_of_mem a hx)
        · intro _ _; rfl
      rw [hbij]
      simp_rw [signedEvSum_prependTop hn_pos lam]
      rw [← Finset.mul_sum, sum_chi_R_even_counterPart_eq_zero N hN, mul_zero]
    · intro mu hmu hnot
      simp only [Finset.mem_union, S_common, S_top, Finset.mem_inter, R_set, R_bounded_head,
        Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hmu hnot
      have hgt_2N : 2 * N < mu.head := by
        by_contra hle
        exact hnot.1 ⟨hmu, not_lt.mp hle, hmu.2⟩
      have hne_2N2 : mu.head ≠ 2 * N + 2 := fun h => hnot.2 ⟨hmu, h⟩
      have hev_head : Even mu.head := by
        cases hparts : mu.parts with
        | nil => simp [Partition.head, hparts] at hgt_2N
        | cons a tl =>
          have hh : mu.head = a := by simp [Partition.head, hparts]
          rw [hh]; exact hmu.2 a (by rw [hparts]; simp)
      obtain ⟨r, hr⟩ := hev_head
      have hgt_n : 2 * N + 2 < mu.head := by omega
      exact sum_Ev_signed_chi_eq_zero_of_head_gt lam mu hgt_n
  rw [hlhs_split, hrhs_split]
  omega

/-- **Theorem 4C (Complete Dichotomy for Question 2.2 of Hemmer–Straub–Westrem)**:
For every integer `N ≥ 1`, universal partition-wise equality
`∀ n, ∀ λ ⊢ n, amdeberhanLHS N λ = amdeberhanRHS N λ`
holds **if and only if `N = 1 ∨ N = 2`**. -/
theorem universal_partition_dichotomy {N : ℕ} (hN : 1 ≤ N) :
    (∀ (n : ℕ) (lam : Partition n), amdeberhanLHS N lam = amdeberhanRHS N lam) ↔
      (N = 1 ∨ N = 2) := by
  constructor
  · intro hall
    by_contra hnot
    have hge3 : 3 ≤ N := by omega
    have hdiff := counterexample_N_ge_3 N hge3
    rw [hall (2 * N + 2) (counterPart N hge3)] at hdiff
    omega
  · rintro (rfl | rfl)
    · intro n lam; exact conjecture_2_3_all_partitions lam
    · intro n lam; exact question_2_2_N2_all_partitions lam

end SymmetricRiordanEv
