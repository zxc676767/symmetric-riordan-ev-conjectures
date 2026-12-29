module

public import SymmetricRiordanEv.Alternant

@[expose] public noncomputable section

/-!
# Conjugate Partitions, Maya Diagrams, Murnaghan–Nakayama Rim Hooks, and Sign-Conjugate Character Duality

This module proves:
1. Basic involutive and Ferrers properties of partition conjugation `Partition.conj`:
   - `conj_parts_length`: `ℓ(μ') = μ₁`,
   - `conj_head_eq_length`: `(μ')₁ = ℓ(μ)`,
   - `ferrers_iff`: `i + 1 ≤ (μ')_{j+1} ↔ j + 1 ≤ μ_{i+1}`,
   - `conj_conj`: `(μ')' = μ`;
2. Paired-row characterization of even-column partitions `Rc_set (2 * N) n`
   (`mem_Rc_set_iff_paired`) and involutive conjugation duality between `Rc_set K n` and
   even-row partitions of bounded head;
3. Macdonald's Maya diagram complement-reversal identity (`mem_mayaSet_iff_notMem_conj`);
4. The Murnaghan–Nakayama rim-hook recurrence (`charList_cons_eq_sum_maya`) and
   **Sign-Conjugate Symmetric Group Character Duality**:
   - `chi_conj`: `χ^{μ'}_λ = (-1)^{M - ℓ(λ)} χ^μ_λ` for all `μ, λ ⊢ M`,
   - `even_chi_conj`: `(-1)^{ℓ(λ̃)} χ^μ_{λ̃} = χ^{μ'}_{λ̃}` for all `μ, λ̃ ⊢ 2n`.
-/

namespace SymmetricRiordanEv

/-! ## 1. Ferrers Involution and Paired-Row Characterization of `ℛ_{2N}^c(2n)` -/

lemma head_eq_get_zero {M : ℕ} (p : Partition M) : p.head = p.get 0 := by
  cases h : p.parts with
  | nil => simp [Partition.head, Partition.get, h]
  | cons a tl => simp [Partition.head, Partition.get, h]

lemma get_le_head {M : ℕ} (p : Partition M) (i : ℕ) : p.get i ≤ p.head := by
  by_cases hi : i < p.parts.length
  · have hget : p.get i = p.parts[i] := by simp [Partition.get, hi]
    rw [hget]
    exact p.le_head_of_mem (List.getElem_mem hi)
  · rw [p.get_eq_zero_of_le (Nat.not_lt.mp hi)]
    exact Nat.zero_le _

lemma parts_length_le_sum {M : ℕ} (p : Partition M) : p.parts.length ≤ M := by
  have h1 : ∀ (L : List ℕ), (∀ x ∈ L, 0 < x) → L.length ≤ L.sum := by
    intro L
    induction L with
    | nil => intro _; simp
    | cons a tl ih =>
      intro hpos
      have ha : 0 < a := hpos a List.mem_cons_self
      have htl := ih (fun x hx => hpos x (List.mem_cons_of_mem a hx))
      simp only [List.length_cons, List.sum_cons]
      omega
  calc p.parts.length ≤ p.parts.sum := h1 p.parts p.pos
    _ = M := p.sum_eq

lemma eq_of_get_eq {M : ℕ} {p q : Partition M} (h : ∀ i : ℕ, p.get i = q.get i) : p = q := by
  have hlist :
      ∀ (L1 L2 : List ℕ), (∀ x ∈ L1, 0 < x) → (∀ x ∈ L2, 0 < x) →
        (∀ i : ℕ, (L1[i]?).getD 0 = (L2[i]?).getD 0) → L1 = L2 := by
    intro L1
    induction L1 with
    | nil =>
      intro L2 _ hpos2 hget
      cases L2 with
      | nil => rfl
      | cons b _ =>
        have hb : 0 < b := hpos2 b List.mem_cons_self
        have h0 := hget 0
        simp at h0
        omega
    | cons a t1 ih =>
      intro L2 hpos1 hpos2 hget
      cases L2 with
      | nil =>
        have ha : 0 < a := hpos1 a List.mem_cons_self
        have h0 := hget 0
        simp at h0
        omega
      | cons b t2 =>
        have h0 : a = b := by simpa using hget 0
        subst h0
        congr 1
        exact ih t2 (fun x hx => hpos1 x (List.mem_cons_of_mem a hx))
          (fun x hx => hpos2 x (List.mem_cons_of_mem a hx))
          (fun i => by simpa using hget (i + 1))
  ext1
  exact hlist p.parts q.parts p.pos q.pos h

lemma conj_parts_length {M : ℕ} (p : Partition M) : p.conj.parts.length = p.head := by
  simp [Partition.conj, conjParts]

lemma conj_get_eq_countP {M : ℕ} (p : Partition M) (j : ℕ) :
    p.conj.get j = p.parts.countP (fun x => decide (j + 1 ≤ x)) := by
  by_cases hj : j < p.head
  · have hlen : j < p.conj.parts.length := by rw [conj_parts_length]; exact hj
    simp [Partition.get, Partition.conj, conjParts, hj]
  · rw [p.conj.get_eq_zero_of_le (by rw [conj_parts_length]; omega)]
    symm
    rw [List.countP_eq_zero]
    intro x hx
    have hle := p.le_head_of_mem hx
    simp only [decide_eq_true_eq]
    omega

lemma conj_head_eq_length {M : ℕ} (p : Partition M) : p.conj.head = p.parts.length := by
  rw [head_eq_get_zero, conj_get_eq_countP]
  apply List.countP_eq_length.mpr
  intro x hx
  have hpos := p.pos x hx
  simp only [decide_eq_true_eq]
  omega

lemma le_countP_iff_le_get : ∀ (L : List ℕ), L.Pairwise (· ≥ ·) →
    ∀ (i v : ℕ), 0 < v →
      (i + 1 ≤ L.countP (fun x => decide (v ≤ x)) ↔ v ≤ (L[i]?).getD 0)
  | [], _, i, v, hv => by
    simp only [List.countP_nil, List.getElem?_nil, Option.getD_none]
    omega
  | a :: tl, hpw, i, v, hv => by
    rw [List.pairwise_cons] at hpw
    by_cases hva : v ≤ a
    · simp only [List.countP_cons, decide_eq_true hva, ↓reduceIte]
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.getD_some]
        omega
      | succ i' =>
        have hih := le_countP_iff_le_get tl hpw.2 i' v hv
        simp only [List.getElem?_cons_succ]
        omega
    · have hzero : (a :: tl).countP (fun x => decide (v ≤ x)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · simp [hva]
        · have hxa := hpw.1 x hmem
          simp only [decide_eq_true_eq]
          omega
      rw [hzero]
      constructor
      · intro h; omega
      · intro hle
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.getD_some] at hle
          exact False.elim (hva hle)
        | succ i' =>
          simp only [List.getElem?_cons_succ] at hle
          cases hget : tl[i']? with
          | none =>
            rw [hget] at hle
            simp at hle
            omega
          | some x =>
            rw [hget] at hle
            simp only [Option.getD_some] at hle
            have hxa := hpw.1 x (List.mem_of_getElem? hget)
            omega

/-- Ferrers Young-diagram duality: row `i` has length `≥ j + 1` iff column `j` has length `≥ i + 1`. -/
lemma ferrers_iff {M : ℕ} (p : Partition M) (i j : ℕ) :
    i + 1 ≤ p.conj.get j ↔ j + 1 ≤ p.get i := by
  rw [conj_get_eq_countP]
  exact le_countP_iff_le_get p.parts p.sorted i (j + 1) (by omega)

lemma countP_range_le : ∀ (N k : ℕ), k ≤ N →
    (List.range N).countP (fun j => decide (j + 1 ≤ k)) = k
  | 0, k, hk => by
    have hk0 : k = 0 := by omega
    subst hk0; simp
  | N + 1, k, hk => by
    rw [List.range_succ, List.countP_append, List.countP_singleton]
    by_cases hkn : k ≤ N
    · rw [countP_range_le N k hkn]
      have hfalse : ¬ (N + 1 ≤ k) := by omega
      simp [hfalse]
    · have hkeq : k = N + 1 := by omega
      subst hkeq
      have hih : (List.range N).countP (fun j => decide (j + 1 ≤ N + 1)) =
          (List.range N).countP (fun j => decide (j + 1 ≤ N)) := by
        rw [List.countP_congr]
        intro j hj
        rw [List.mem_range] at hj
        simp only [decide_eq_true_eq]
        omega
      rw [hih, countP_range_le N N le_rfl]
      simp

/-- Partition conjugation is an involution: `(μ')' = μ`. -/
theorem conj_conj {M : ℕ} (p : Partition M) : p.conj.conj = p := by
  apply eq_of_get_eq
  intro i
  rw [conj_get_eq_countP]
  have hparts : p.conj.parts = (List.range p.head).map (fun j => p.conj.get j) := by
    change conjParts p.parts p.head = _
    unfold conjParts
    apply List.map_congr_left
    intro j _
    exact (conj_get_eq_countP p j).symm
  rw [hparts, List.countP_map]
  have hcongr :
      (List.range p.head).countP ((fun y => decide (i + 1 ≤ y)) ∘ fun j => p.conj.get j) =
        (List.range p.head).countP (fun j => decide (j + 1 ≤ p.get i)) := by
    apply List.countP_congr
    intro j _
    simp only [Function.comp_apply, decide_eq_true_eq]
    exact ferrers_iff p i j
  rw [hcongr]
  exact countP_range_le p.head (p.get i) (get_le_head p i)

lemma even_countP_sorted_iff_paired : ∀ (n : ℕ) (L : List ℕ),
    L.length = n → (∀ x ∈ L, 0 < x) → L.Pairwise (· ≥ ·) →
      ((∀ v : ℕ, 0 < v → Even (L.countP (fun x => decide (v ≤ x)))) ↔
        (∀ k : ℕ, (L[2 * k]?).getD 0 = (L[2 * k + 1]?).getD 0)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro L hlen hpos hpw
    cases L with
    | nil =>
      simp
    | cons a rest =>
      cases rest with
      | nil =>
        constructor
        · intro hev
          have h1 := hev a (hpos a List.mem_cons_self)
          simp only [List.countP_cons, le_rfl, decide_true, ↓reduceIte, List.countP_nil] at h1
          rcases h1 with ⟨r, hr⟩
          omega
        · intro hpair
          have ha := hpos a List.mem_cons_self
          have h0 := hpair 0
          simp at h0
          omega
      | cons b tl =>
        rw [List.pairwise_cons] at hpw
        have hpw_b := List.pairwise_cons.mp hpw.2
        have ha_pos : 0 < a := hpos a List.mem_cons_self
        have htl_pos : ∀ x ∈ tl, 0 < x :=
          fun x hx => hpos x (List.mem_cons_of_mem a (List.mem_cons_of_mem b hx))
        have htl_lt : tl.length < n := by simp at hlen; omega
        have hih := ih tl.length htl_lt tl rfl htl_pos hpw_b.2
        constructor
        · intro hev
          have hab : a = b := by
            have hge : b ≤ a := hpw.1 b List.mem_cons_self
            by_contra hne
            have hlt : b < a := Nat.lt_of_le_of_ne hge (Ne.symm hne)
            have htl_zero : tl.countP (fun x => decide (a ≤ x)) = 0 := by
              rw [List.countP_eq_zero]
              intro x hx
              have hxb := hpw_b.1 x hx
              simp only [decide_eq_true_eq]
              omega
            have h1 := hev a ha_pos
            have hb_not : ¬ (a ≤ b) := by omega
            simp [hb_not, htl_zero] at h1
          subst hab
          have hev_tl : ∀ v : ℕ, 0 < v → Even (tl.countP (fun x => decide (v ≤ x))) := by
            intro v hv
            have h1 := hev v hv
            by_cases hva : v ≤ a
            · simp [hva] at h1
              rcases h1 with ⟨r, hr⟩
              exact ⟨r - 1, by omega⟩
            · simp [hva] at h1
              exact h1
          have hpair_tl := hih.mp hev_tl
          intro k
          cases k with
          | zero => simp
          | succ k' =>
            have h1 : 2 * (k' + 1) = 2 * k' + 2 := by omega
            rw [h1]
            simpa using hpair_tl k'
        · intro hpair
          have hab : a = b := by simpa using hpair 0
          subst hab
          have hpair_tl : ∀ k : ℕ, (tl[2 * k]?).getD 0 = (tl[2 * k + 1]?).getD 0 := by
            intro k
            have := hpair (k + 1)
            have h1 : 2 * (k + 1) = 2 * k + 2 := by omega
            rw [h1] at this
            simpa using this
          have hev_tl := hih.mpr hpair_tl
          intro v hv
          rcases hev_tl v hv with ⟨r, hr⟩
          by_cases hva : v ≤ a
          · simp [hva, hr]
          · simp [hva, hr]

lemma evenCols_iff_paired {M : ℕ} (mu : Partition M) :
    (∀ y ∈ mu.conj.parts, Even y) ↔ ∀ k : ℕ, mu.get (2 * k) = mu.get (2 * k + 1) := by
  simp only [Partition.get]
  rw [← even_countP_sorted_iff_paired mu.parts.length mu.parts rfl mu.pos mu.sorted]
  constructor
  · intro h v hv
    by_cases hvh : v ≤ mu.head
    · have hmem : mu.parts.countP (fun x => decide (v ≤ x)) ∈ mu.conj.parts := by
        change _ ∈ conjParts mu.parts mu.head
        unfold conjParts
        rw [List.mem_map]
        refine ⟨v - 1, List.mem_range.mpr (by omega), ?_⟩
        congr 1
        ext x
        simp only [decide_eq_decide]
        omega
      exact h _ hmem
    · have hzero : mu.parts.countP (fun x => decide (v ≤ x)) = 0 := by
        rw [List.countP_eq_zero]
        intro x hx
        have hle := mu.le_head_of_mem hx
        simp only [decide_eq_true_eq]
        omega
      rw [hzero]
      exact ⟨0, rfl⟩
  · intro h y hy
    change y ∈ conjParts mu.parts mu.head at hy
    unfold conjParts at hy
    rw [List.mem_map] at hy
    rcases hy with ⟨j, _, rfl⟩
    exact h (j + 1) (by omega)

/-- **Paired-Row Characterization of `ℛ_{2N}^c(2n)`**:
A partition `μ ⊢ 2n` lies in `ℛ_{2N}^c(2n)` if and only if `ℓ(μ) ≤ 2N` and adjacent rows come in
equal pairs `μ_{2k} = μ_{2k+1}` for all `0 ≤ k < N`. -/
theorem mem_Rc_set_iff_paired (N n : ℕ) (mu : Partition (2 * n)) :
    mu ∈ Rc_set (2 * N) n ↔
      mu.parts.length ≤ 2 * N ∧ ∀ k < N, mu.get (2 * k) = mu.get (2 * k + 1) := by
  simp only [Rc_set, Finset.mem_filter, Finset.mem_univ, true_and, evenCols_iff_paired]
  constructor
  · rintro ⟨hlen, hpair⟩
    exact ⟨hlen, fun k _ => hpair k⟩
  · rintro ⟨hlen, hpair⟩
    refine ⟨hlen, fun k => ?_⟩
    by_cases hk : k < N
    · exact hpair k hk
    · rw [mu.get_eq_zero_of_le (by omega), mu.get_eq_zero_of_le (by omega)]

/-- Even-row partitions of `2n` with largest part `μ₁ ≤ H`. -/
def R_bounded_head (H n : ℕ) : Finset (Partition (2 * n)) :=
  Finset.univ.filter fun mu => mu.head ≤ H ∧ ∀ x ∈ mu.parts, Even x

lemma mem_Rc_set_iff_conj_mem_R_bounded_head (H n : ℕ) (nu : Partition (2 * n)) :
    nu ∈ Rc_set H n ↔ nu.conj ∈ R_bounded_head H n := by
  simp only [Rc_set, R_bounded_head, Finset.mem_filter, Finset.mem_univ, true_and,
    conj_head_eq_length]

/-! ## 2. Maya Diagrams and Macdonald's Complement-Reversal Identity -/

/-- Natural-number shifted partition coordinates `β_ℕ(m, μ)_i = μ_i + (m - 1 - i)`. -/
def betaNat {M : ℕ} (m : ℕ) (mu : Partition M) (i : Fin m) : ℕ :=
  mu.get i.val + (m - 1 - i.val)

lemma betaNat_cast {M : ℕ} (m : ℕ) (mu : Partition M) (i : Fin m) :
    ((betaNat m mu i : ℕ) : ℤ) = betaExp m mu i := by
  simp [betaNat, betaExp]

lemma betaNat_strictAnti {M : ℕ} (m : ℕ) (mu : Partition M) :
    StrictAnti (betaNat m mu) := by
  intro i j hij
  have h := betaExp_strictAnti m mu hij
  rw [← betaNat_cast, ← betaNat_cast] at h
  exact Int.ofNat_lt.mp h

lemma betaNat_injective {M : ℕ} (m : ℕ) (mu : Partition M) :
    Function.Injective (betaNat m mu) :=
  (betaNat_strictAnti m mu).injective

/-- Finite `m`-element Maya diagram `B_m(μ) = {μ_i + m - 1 - i ∣ 0 ≤ i < m}`. -/
def mayaSet {M : ℕ} (m : ℕ) (mu : Partition M) : Finset ℕ :=
  Finset.univ.image (betaNat m mu)

lemma card_mayaSet {M : ℕ} (m : ℕ) (mu : Partition M) :
    (mayaSet m mu).card = m := by
  unfold mayaSet
  rw [Finset.card_image_of_injective _ (betaNat_injective m mu), Finset.card_fin]

lemma mayaSet_subset_range {M : ℕ} (m c : ℕ) (mu : Partition M) (hc : mu.head ≤ c) :
    mayaSet m mu ⊆ Finset.range (m + c) := by
  intro t ht
  unfold mayaSet at ht
  rw [Finset.mem_image] at ht
  rcases ht with ⟨i, _, rfl⟩
  rw [Finset.mem_range]
  have hle := le_trans (get_le_head mu i.val) hc
  have hi := i.isLt
  unfold betaNat
  omega

lemma mu_eq_of_mayaSet_eq {M m : ℕ} {mu1 mu2 : Partition M}
    (hm1 : mu1.parts.length ≤ m) (hm2 : mu2.parts.length ≤ m)
    (h : mayaSet m mu1 = mayaSet m mu2) :
    mu1 = mu2 := by
  have hex : ∀ i : Fin m, ∃ j : Fin m, betaNat m mu2 j = betaNat m mu1 i := by
    intro i
    have hmem : betaNat m mu1 i ∈ mayaSet m mu2 := by
      rw [← h]
      exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  choose g hg using hex
  have hginj : Function.Injective g := by
    intro i1 i2 heq
    apply betaNat_injective m mu1
    rw [← hg i1, ← hg i2, heq]
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj)
  have hcomp : ∀ i : Fin m, betaExp m mu1 i = betaExp m mu2 (σ i) := by
    intro i
    rw [← betaNat_cast, ← betaNat_cast]
    exact congrArg (Nat.cast : ℕ → ℤ) (hg i).symm
  have hbeta := (strictAnti_eq_of_comp_perm (betaExp_strictAnti m mu1)
    (betaExp_strictAnti m mu2) σ hcomp).1
  exact mu_eq_of_betaExp_eq hm1 hm2 hbeta

/-- **Macdonald's Maya Diagram Complement-Reversal Identity (Macdonald I.1.7)**:
If `ℓ(μ) ≤ m` and `μ₁ ≤ c`, then inside `{0, 1, …, m + c - 1}` the Maya set `B_c(μ')` is the
exact reversed complement of `B_m(μ)`:
`t ∈ B_m(μ) ↔ (m + c - 1 - t) ∉ B_c(μ')`. -/
theorem mem_mayaSet_iff_notMem_conj {M : ℕ} (m c : ℕ) (mu : Partition M)
    (hm : mu.parts.length ≤ m) (hc : mu.head ≤ c) {t : ℕ} (ht : t < m + c) :
    t ∈ mayaSet m mu ↔ (m + c - 1 - t) ∉ mayaSet c mu.conj := by
  let rev : ℕ → ℕ := fun s => m + c - 1 - s
  let S1 : Finset ℕ := mayaSet m mu
  let S2 : Finset ℕ := (mayaSet c mu.conj).image rev
  have hsub1 : S1 ⊆ Finset.range (m + c) := mayaSet_subset_range m c mu hc
  have hconj_head : mu.conj.head ≤ m := by rw [conj_head_eq_length]; exact hm
  have hsub_conj : mayaSet c mu.conj ⊆ Finset.range (c + m) :=
    mayaSet_subset_range c m mu.conj hconj_head
  have hsub2 : S2 ⊆ Finset.range (m + c) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨s, hs, rfl⟩
    have hslt : s < c + m := Finset.mem_range.mp (hsub_conj hs)
    rw [Finset.mem_range]
    dsimp [rev]
    omega
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨s, hs, heq⟩
    have hslt : s < c + m := Finset.mem_range.mp (hsub_conj hs)
    rcases Finset.mem_image.mp hs with ⟨j, _, rfl⟩
    dsimp [rev, betaNat] at hslt heq
    have hi := i.isLt
    have hj := j.isLt
    have hsum_ij : mu.get i.val + mu.conj.get j.val = i.val + j.val + 1 := by omega
    by_cases hcmp : j.val + 1 ≤ mu.get i.val
    · have hcmp2 : i.val + 1 ≤ mu.conj.get j.val := (ferrers_iff mu i.val j.val).mpr hcmp
      omega
    · have hcmp2 : ¬ (i.val + 1 ≤ mu.conj.get j.val) :=
        fun h => hcmp ((ferrers_iff mu i.val j.val).mp h)
      omega
  have hcard2 : S2.card = c := by
    dsimp [S2]
    rw [Finset.card_image_of_injOn]
    · exact card_mayaSet c mu.conj
    · intro s1 hs1 s2 hs2 heq
      have h1 : s1 < c + m := Finset.mem_range.mp (hsub_conj hs1)
      have h2 : s2 < c + m := Finset.mem_range.mp (hsub_conj hs2)
      dsimp [rev] at heq
      omega
  have hunion : S1 ∪ S2 = Finset.range (m + c) := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hsub1 hsub2)
    rw [Finset.card_union_of_disjoint hdisj, card_mayaSet, hcard2, Finset.card_range]
  have hmem_union : t ∈ S1 ∪ S2 := by rw [hunion, Finset.mem_range]; exact ht
  have ht_notin_S2_iff : t ∉ S2 ↔ rev t ∉ mayaSet c mu.conj := by
    constructor
    · intro hnot hmem
      apply hnot
      rw [Finset.mem_image]
      refine ⟨rev t, hmem, ?_⟩
      dsimp [rev]
      omega
    · intro hnot hmem
      rcases Finset.mem_image.mp hmem with ⟨s, hs, heq⟩
      have hslt : s < c + m := Finset.mem_range.mp (hsub_conj hs)
      have hseq : s = rev t := by dsimp [rev] at heq ⊢; omega
      exact hnot (hseq ▸ hs)
  rw [← ht_notin_S2_iff]
  constructor
  · intro ht1 ht2
    exact (Finset.disjoint_left.mp hdisj) ht1 ht2
  · intro hnot2
    rcases Finset.mem_union.mp hmem_union with ht1 | ht2
    · exact ht1
    · exact False.elim (hnot2 ht2)

/-! ## 3. Bubble-Down Sorting and the Murnaghan–Nakayama Rim-Hook Recurrence -/

/-- General Frobenius evaluation of a partition `μ ⊢ M` against an arbitrary list of positive
cycle lengths `L`. -/
def charList {M : ℕ} (mu : Partition M) (L : List ℕ) : ℤ :=
  ct (invPartMonom mu.parts.length mu * vdmRatio mu.parts.length * pSumList mu.parts.length L)

lemma chi_eq_charList {M : ℕ} (mu lam : Partition M) :
    chi mu lam = charList mu lam.parts := rfl

lemma charList_eq_coeff {M : ℕ} (mu : Partition M) (L : List ℕ) (hpos : ∀ k ∈ L, 0 < k)
    {m : ℕ} (hm : mu.parts.length ≤ m) :
    charList mu L = (vdmPoly m * pSumList m L).coeff (betaExp m mu) := by
  rw [← ct_invPartMonom_vdmRatio_eq_coeff]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hstep : ∀ d : ℕ,
      ct (invPartMonom (mu.parts.length + d) mu * vdmRatio (mu.parts.length + d) *
        pSumList (mu.parts.length + d) L) = charList mu L := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
      rw [Nat.add_succ, ← ct_dropLastZero]
      have hlen : mu.parts.length ≤ mu.parts.length + d := Nat.le_add_right _ _
      rw [dropLastZero_mul
        (nonnegLast_mul (nonnegLast_invPartMonom mu hlen) (nonnegLast_vdmRatio _))
        (nonnegLast_pSumList _ L hpos)]
      rw [dropLastZero_mul (nonnegLast_invPartMonom mu hlen) (nonnegLast_vdmRatio _)]
      rw [dropLastZero_invPartMonom mu hlen, dropLastZero_vdmRatio,
        dropLastZero_pSumList _ L hpos, ih]
  exact (hstep d).symm

lemma isSymmPoly_pSumList (m : ℕ) (L : List ℕ) : IsSymmPoly m (pSumList m L) := by
  unfold pSumList
  apply isSymmPoly_listProd
  intro P hP
  rw [List.mem_map] at hP
  rcases hP with ⟨k, _, rfl⟩
  exact isSymmPoly_pSumSingle m k

lemma isHomogNonneg_pSumSingle (m k : ℕ) : IsHomogNonneg m k (pSumSingle m k) := by
  unfold pSumSingle
  exact isHomogNonneg_sum Finset.univ _ (fun i _ => isHomogNonneg_lvar m i k)

lemma isHomogNonneg_pSumList (m : ℕ) : ∀ L : List ℕ, IsHomogNonneg m L.sum (pSumList m L)
  | [] => by simpa [pSumList] using isHomogNonneg_one m
  | k :: tl => by
    simp only [pSumList, List.map_cons, List.prod_cons, List.sum_cons]
    exact isHomogNonneg_mul (isHomogNonneg_pSumSingle m k) (isHomogNonneg_pSumList m tl)

lemma coeff_lvar_mul {m : ℕ} (j : Fin m) (k : ℤ) (Q : LPoly m) (b : Fin m → ℤ) :
    (lvar j k * Q).coeff b = Q.coeff (b - Pi.single j k) := by
  rw [← coeff_eq_ct_mul_neg, ← coeff_eq_ct_mul_neg]
  congr 1
  rw [← mul_assoc]
  congr 1
  unfold lmonom lvar
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  congr 1
  ext i
  simp [sub_eq_add_neg, add_comm]

/-- Bubble-down sorting lemma: if `v : Fin m → ℤ` is injective and strictly decreasing everywhere
except that `v p` may be smaller than `r` elements to the right of `p`, then `v` can be sorted into
strictly decreasing order by a permutation `τ` of sign `(-1)^r`. -/
lemma bubble_down_sort {m : ℕ} :
    ∀ (r : ℕ) (v : Fin m → ℤ) (p : Fin m),
      Function.Injective v →
      (∀ a b : Fin m, a < b → a ≠ p → b ≠ p → v b < v a) →
      (∀ a : Fin m, a < p → v p < v a) →
      ((Finset.univ : Finset (Fin m)).filter (fun q => p < q ∧ v p < v q)).card = r →
      ∃ τ : Equiv.Perm (Fin m),
        StrictAnti (fun i => v (τ i)) ∧ (Equiv.Perm.sign τ : ℤ) = (-1 : ℤ) ^ r
  | 0, v, p, hinj, hoff, hleft, hcard => by
    have hempty := Finset.card_eq_zero.mp hcard
    refine ⟨1, ?_, by simp⟩
    intro a b hab
    dsimp
    by_cases hap : a = p
    · rw [hap] at hab ⊢
      have hnot : b ∉ (Finset.univ : Finset (Fin m)).filter (fun q => p < q ∧ v p < v q) := by
        rw [hempty]; simp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      have hle : v b ≤ v p := not_lt.mp fun hlt => hnot ⟨hab, hlt⟩
      exact lt_of_le_of_ne hle fun heq => (ne_of_lt hab) (hinj heq.symm)
    · by_cases hbp : b = p
      · rw [hbp] at hab ⊢
        exact hleft a hab
      · exact hoff a b hab hap hbp
  | r + 1, v, p, hinj, hoff, hleft, hcard => by
    have hnonempty :
        ((Finset.univ : Finset (Fin m)).filter (fun q => p < q ∧ v p < v q)).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hnonempty with ⟨q0, hq0⟩
    rw [Finset.mem_filter] at hq0
    have hp1_lt : p.val + 1 < m := by
      have h1 : p.val < q0.val := hq0.2.1
      have h2 := q0.isLt
      omega
    let p1 : Fin m := ⟨p.val + 1, hp1_lt⟩
    have hpp1 : p < p1 := Nat.lt_succ_self p.val
    have hvp1 : v p < v p1 := by
      by_cases hq0p1 : q0 = p1
      · subst hq0p1; exact hq0.2.2
      · have hp1q0 : p1 < q0 := by
          have h1 : p.val < q0.val := hq0.2.1
          have h2 : q0.val ≠ p.val + 1 := fun h => hq0p1 (Fin.ext h)
          change p.val + 1 < q0.val
          omega
        exact lt_trans hq0.2.2 (hoff p1 q0 hp1q0 (ne_of_gt hpp1) (ne_of_gt (lt_trans hpp1 hp1q0)))
    let σ0 : Equiv.Perm (Fin m) := Equiv.swap p p1
    let v' : Fin m → ℤ := fun i => v (σ0 i)
    have hinj' : Function.Injective v' := hinj.comp σ0.injective
    have hoff' : ∀ a b : Fin m, a < b → a ≠ p1 → b ≠ p1 → v' b < v' a := by
      intro a b hab hap1 hbp1
      dsimp [v', σ0]
      by_cases hap : a = p
      · rw [hap, Equiv.swap_apply_left]
        have hbp : b ≠ p := by rw [← hap]; exact ne_of_gt hab
        rw [Equiv.swap_apply_of_ne_of_ne hbp hbp1]
        have hp1b : p1 < b := by
          have h1 : p.val < b.val := by rw [← hap]; exact hab
          have h2 : b.val ≠ p.val + 1 := fun h => hbp1 (Fin.ext h)
          change p.val + 1 < b.val
          omega
        exact hoff p1 b hp1b (ne_of_gt hpp1) hbp
      · by_cases hbp : b = p
        · rw [hbp, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hap hap1]
          have hap_p1 : a < p1 := lt_trans (hbp ▸ hab) hpp1
          exact hoff a p1 hap_p1 hap (ne_of_gt hpp1)
        · rw [Equiv.swap_apply_of_ne_of_ne hap hap1, Equiv.swap_apply_of_ne_of_ne hbp hbp1]
          exact hoff a b hab hap hbp
    have hleft' : ∀ a : Fin m, a < p1 → v' p1 < v' a := by
      intro a hap1
      dsimp [v', σ0]
      rw [Equiv.swap_apply_right]
      by_cases hap : a = p
      · rw [hap, Equiv.swap_apply_left]
        exact hvp1
      · have hap_lt : a < p := by
          have h1 : a.val < p.val + 1 := hap1
          have h2 : a.val ≠ p.val := fun h => hap (Fin.ext h)
          change a.val < p.val
          omega
        rw [Equiv.swap_apply_of_ne_of_ne hap (ne_of_lt hap1)]
        exact hleft a hap_lt
    have hset :
        (Finset.univ : Finset (Fin m)).filter (fun q => p < q ∧ v p < v q) =
          insert p1 ((Finset.univ : Finset (Fin m)).filter (fun q => p1 < q ∧ v' p1 < v' q)) := by
      ext q
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, v', σ0]
      rw [Equiv.swap_apply_right]
      constructor
      · rintro ⟨hpq, hvq⟩
        by_cases hqp1 : q = p1
        · exact Or.inl hqp1
        · right
          have hp1q : p1 < q := by
            have h1 : p.val < q.val := hpq
            have h2 : q.val ≠ p.val + 1 := fun h => hqp1 (Fin.ext h)
            change p.val + 1 < q.val
            omega
          rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt hpq) hqp1]
          exact ⟨hp1q, hvq⟩
      · rintro (rfl | ⟨hp1q, hvq⟩)
        · exact ⟨hpp1, hvp1⟩
        · have hpq : p < q := lt_trans hpp1 hp1q
          rw [Equiv.swap_apply_of_ne_of_ne (ne_of_gt hpq) (ne_of_gt hp1q)] at hvq
          exact ⟨hpq, hvq⟩
    have hnotmem :
        p1 ∉ (Finset.univ : Finset (Fin m)).filter (fun q => p1 < q ∧ v' p1 < v' q) := by
      simp
    rw [hset, Finset.card_insert_of_notMem hnotmem] at hcard
    obtain ⟨τ', hanti', hsign'⟩ :=
      bubble_down_sort r v' p1 hinj' hoff' hleft' (by omega)
    refine ⟨σ0 * τ', hanti', ?_⟩
    rw [Equiv.Perm.sign_mul, Units.val_mul, hsign',
      Equiv.Perm.sign_swap (ne_of_lt hpp1)]
    push_cast
    ring

/-- **Murnaghan–Nakayama Rim-Hook Step (Maya Form)**:
For `k > 0`, `tl.sum = M'`, `μ ⊢ k + M'`, and `m ≥ ℓ(μ)`, every rim-hook removal of size `k` from
`μ` corresponds to an element `x ∈ B_m(μ)` with `k ≤ x` and `x - k ∉ B_m(μ)`. -/
lemma charList_cons_step {M' : ℕ} (k : ℕ) (hk : 0 < k) (tl : List ℕ)
    (htl_pos : ∀ x ∈ tl, 0 < x) (htl_sum : tl.sum = M')
    (mu : Partition (k + M')) {m : ℕ} (hm : mu.parts.length ≤ m) :
    charList mu (k :: tl) =
      ∑ j ∈ (Finset.univ : Finset (Fin m)).filter
          (fun j => k ≤ betaNat m mu j ∧ betaNat m mu j - k ∉ mayaSet m mu),
        ∑ nu ∈ (Finset.univ : Finset (Partition M')).filter
            (fun nu => nu.parts.length ≤ m ∧
              mayaSet m nu = insert (betaNat m mu j - k) ((mayaSet m mu).erase (betaNat m mu j))),
          (-1 : ℤ) ^ ((mayaSet m mu).filter
            (fun t => betaNat m mu j - k < t ∧ t < betaNat m mu j)).card *
            charList nu tl := by
  have hcons_pos : ∀ x ∈ k :: tl, 0 < x := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact hk
    · exact htl_pos x hmem
  rw [charList_eq_coeff mu (k :: tl) hcons_pos hm]
  set Q : LPoly m := vdmPoly m * pSumList m tl
  have hQ_decomp :
      Q = ∑ nu ∈ (Finset.univ : Finset (Partition M')).filter (fun nu => nu.parts.length ≤ m),
        charList nu tl • alternant m nu := by
    dsimp [Q]
    have hhom : IsHomogNonneg m M' (pSumList m tl) := htl_sum ▸ isHomogNonneg_pSumList m tl
    rw [vdmPoly_mul_symm_eq_sum_alternant (pSumList m tl) (isSymmPoly_pSumList m tl) hhom]
    apply Finset.sum_congr rfl
    intro nu hnu
    rw [Finset.mem_filter] at hnu
    rw [charList_eq_coeff nu tl htl_pos hnu.2, ct_invPartMonom_vdmRatio_eq_coeff]
  have hexpand :
      (vdmPoly m * pSumList m (k :: tl)).coeff (betaExp m mu) =
        ∑ j : Fin m, Q.coeff (betaExp m mu - Pi.single j (k : ℤ)) := by
    have hmul : vdmPoly m * pSumList m (k :: tl) = ∑ j : Fin m, lvar j (k : ℤ) * Q := by
      have hpcons : pSumList m (k :: tl) = (∑ j : Fin m, lvar j (k : ℤ)) * pSumList m tl := rfl
      rw [hpcons]
      dsimp [Q]
      rw [← mul_assoc, mul_comm (vdmPoly m) (∑ i : Fin m, lvar i (k : ℤ)),
        Finset.sum_mul, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hmul, sum_coeff_apply]
    apply Finset.sum_congr rfl
    intro j _
    exact coeff_lvar_mul j (k : ℤ) Q (betaExp m mu)
  rw [hexpand, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  set x := betaNat m mu j
  let e : Fin m → ℤ := betaExp m mu - Pi.single j (k : ℤ)
  have hQ_coeff :
      Q.coeff e =
        ∑ nu ∈ (Finset.univ : Finset (Partition M')).filter (fun nu => nu.parts.length ≤ m),
          charList nu tl *
            ∑ σ : Equiv.Perm (Fin m),
              (Equiv.Perm.sign σ : ℤ) * (if (fun i => betaExp m nu (σ i)) = e then 1 else 0) := by
    rw [hQ_decomp, sum_coeff_apply]
    apply Finset.sum_congr rfl
    intro nu _
    change charList nu tl * (alternant m nu).coeff e = _
    congr 1
    unfold alternant
    rw [sum_coeff_apply]
    apply Finset.sum_congr rfl
    intro σ _
    change (Equiv.Perm.sign σ : ℤ) * (Finsupp.single (fun i => betaExp m nu (σ i)) (1 : ℤ)) e = _
    simp only [Finsupp.single_apply]
    by_cases h : (fun i => betaExp m nu (σ i)) = e
    · simp [h]
    · simp [h, Ne.symm h]
  by_cases hvalid : k ≤ x ∧ x - k ∉ mayaSet m mu
  · simp only [hvalid]
    rcases hvalid with ⟨hkx, hnotin⟩
    have he_apply : ∀ i : Fin m, e i = if i = j then ((x - k : ℕ) : ℤ) else (betaNat m mu i : ℤ) := by
      intro i
      dsimp [e, x]
      rw [← betaNat_cast]
      by_cases hij : i = j
      · subst hij
        simp only [Pi.single_eq_same, ↓reduceIte]
        omega
      · simp only [Pi.single_eq_of_ne hij, sub_zero, hij, ↓reduceIte]
    have he_nonneg : ∀ i : Fin m, 0 ≤ e i := by
      intro i
      rw [he_apply]
      split_ifs <;> exact Nat.cast_nonneg _
    have he_inj : Function.Injective e := by
      intro i1 i2 heq
      rw [he_apply i1, he_apply i2] at heq
      by_cases h1 : i1 = j <;> by_cases h2 : i2 = j
      · rw [h1, h2]
      · subst h1
        simp only [↓reduceIte, h2] at heq
        have hnat : x - k = betaNat m mu i2 := Int.ofNat.inj heq
        exact False.elim (hnotin (hnat ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i2)))
      · subst h2
        simp only [h1, ↓reduceIte] at heq
        have hnat : betaNat m mu i1 = x - k := Int.ofNat.inj heq
        exact False.elim (hnotin (hnat.symm ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i1)))
      · simp only [h1, h2, ↓reduceIte] at heq
        exact betaNat_injective m mu (Int.ofNat.inj heq)
    have hoff : ∀ a b : Fin m, a < b → a ≠ j → b ≠ j → e b < e a := by
      intro a b hab haj hbj
      rw [he_apply a, he_apply b]
      simp only [haj, hbj, ↓reduceIte]
      exact_mod_cast betaNat_strictAnti m mu hab
    have hleft : ∀ a : Fin m, a < j → e j < e a := by
      intro a haj
      rw [he_apply j, he_apply a]
      simp only [ne_of_lt haj, ↓reduceIte]
      have hlt : x < betaNat m mu a := betaNat_strictAnti m mu haj
      exact_mod_cast (by omega : x - k < betaNat m mu a)
    let r := ((mayaSet m mu).filter (fun t => x - k < t ∧ t < x)).card
    have hcard_r :
        ((Finset.univ : Finset (Fin m)).filter (fun q => j < q ∧ e j < e q)).card = r := by
      dsimp [r]
      refine Finset.card_bij (fun q _ => betaNat m mu q) ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq
        have hqj : q ≠ j := ne_of_gt hq.2.1
        have hej := he_apply j
        have heq_q := he_apply q
        simp only [↓reduceIte, hqj] at hej heq_q
        rw [hej, heq_q] at hq
        have h1 : x - k < betaNat m mu q := Int.ofNat_lt.mp hq.2.2
        have h2 : betaNat m mu q < x := betaNat_strictAnti m mu hq.2.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ q), h1, h2⟩
      · intro q1 _ q2 _ heq
        exact betaNat_injective m mu heq
      · intro t ht
        rw [Finset.mem_filter] at ht
        rcases Finset.mem_image.mp ht.1 with ⟨q, _, rfl⟩
        have hjq : j < q := by
          by_contra hnot
          have hle : q ≤ j := not_lt.mp hnot
          have hge : x ≤ betaNat m mu q := (betaNat_strictAnti m mu).antitone hle
          omega
        have hqj : q ≠ j := ne_of_gt hjq
        refine ⟨q, ?_, rfl⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hjq, ?_⟩
        rw [he_apply j, he_apply q]
        simp only [↓reduceIte, hqj]
        exact_mod_cast ht.2.1
    obtain ⟨τ, hanti_τ, hsign_τ⟩ := bubble_down_sort r e j he_inj hoff hleft hcard_r
    have he_sum : (∑ i : Fin m, e (τ i)) = ((M' + staircaseSum m : ℕ) : ℤ) := by
      have h1 : (∑ i : Fin m, e (τ i)) = ∑ i : Fin m, e i :=
        Fintype.sum_equiv τ (fun i => e (τ i)) e (fun _ => rfl)
      rw [h1]
      dsimp [e]
      have hps : (∑ i : Fin m, (Pi.single j (k : ℤ) : Fin m → ℤ) i) = (k : ℤ) := by simp
      rw [Finset.sum_sub_distrib, sum_betaExp m mu hm, hps]
      push_cast
      omega
    obtain ⟨nu0, hnu0_len, hnu0_beta⟩ :=
      partitionOfStrictAnti (M := M') (fun i => e (τ i)) (fun i => he_nonneg (τ i)) hanti_τ he_sum
    have hnu0_maya :
        mayaSet m nu0 = insert (x - k) ((mayaSet m mu).erase x) := by
      ext t
      simp only [mayaSet, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_erase]
      constructor
      · rintro ⟨i, rfl⟩
        have hcast : ((betaNat m nu0 i : ℕ) : ℤ) = e (τ i) := by
          rw [betaNat_cast, hnu0_beta]
        rw [he_apply (τ i)] at hcast
        by_cases hτ : τ i = j
        · simp only [hτ, ↓reduceIte] at hcast
          exact Or.inl (Int.ofNat.inj hcast)
        · simp only [hτ, ↓reduceIte] at hcast
          have hnat := Int.ofNat.inj hcast
          right
          refine ⟨?_, τ i, hnat.symm⟩
          rw [hnat]
          exact fun h => hτ (betaNat_injective m mu h)
      · rintro (rfl | ⟨hne, a, rfl⟩)
        · refine ⟨τ.symm j, ?_⟩
          have h1 : ((betaNat m nu0 (τ.symm j) : ℕ) : ℤ) = ((x - k : ℕ) : ℤ) := by
            rw [betaNat_cast, hnu0_beta]
            simp [he_apply]
          exact Int.ofNat.inj h1
        · have haj : a ≠ j := fun h => hne (h ▸ rfl)
          refine ⟨τ.symm a, ?_⟩
          have h1 : ((betaNat m nu0 (τ.symm a) : ℕ) : ℤ) = (betaNat m mu a : ℤ) := by
            rw [betaNat_cast, hnu0_beta]
            simp [he_apply, haj]
          exact Int.ofNat.inj h1
    rw [hQ_coeff]
    have hnu0_mem1 :
        nu0 ∈ (Finset.univ : Finset (Partition M')).filter (fun nu => nu.parts.length ≤ m) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnu0_len⟩
    have hnu0_mem2 :
        nu0 ∈ (Finset.univ : Finset (Partition M')).filter
          (fun nu => nu.parts.length ≤ m ∧
            mayaSet m nu = insert (x - k) ((mayaSet m mu).erase x)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnu0_len, hnu0_maya⟩
    rw [Finset.sum_eq_single nu0, Finset.sum_eq_single nu0]
    · rw [Finset.sum_eq_single τ.symm]
      · have hit : (fun i => betaExp m nu0 (τ.symm i)) = e := by
          ext i
          rw [hnu0_beta]
          simp
        simp only [hit, not_false_eq_true, and_self, ↓reduceIte, mul_one,
          Equiv.Perm.sign_symm, hsign_τ]
        dsimp [r]
        ring
      · intro σ _ hσ
        have hne_eq : (fun i => betaExp m nu0 (σ i)) ≠ e := by
          intro heq
          apply hσ
          apply Equiv.ext
          intro i
          have := congrFun heq i
          rw [hnu0_beta] at this
          have h1 : e (τ (σ i)) = e i := this
          have h2 : τ (σ i) = i := he_inj h1
          exact (Equiv.symm_apply_eq τ).mpr h2.symm |>.symm
        simp only [hne_eq, ↓reduceIte, mul_zero]
      · intro hnot; exact False.elim (hnot (Finset.mem_univ _))
    · intro nu hnu hne
      rw [Finset.mem_filter] at hnu
      exact False.elim (hne (mu_eq_of_mayaSet_eq hnu.2.1 hnu0_len (hnu.2.2.trans hnu0_maya.symm)))
    · intro hnot; exact False.elim (hnot hnu0_mem2)
    · intro nu hnu hne
      rw [Finset.mem_filter] at hnu
      suffices hzero :
          (∑ σ : Equiv.Perm (Fin m),
            (Equiv.Perm.sign σ : ℤ) * (if (fun i => betaExp m nu (σ i)) = e then 1 else 0)) = 0 by
        rw [hzero, mul_zero]
      apply Finset.sum_eq_zero
      intro σ _
      have hne_eq : (fun i => betaExp m nu (σ i)) ≠ e := by
        intro heq
        apply hne
        have hcomp : ∀ i : Fin m, e (τ i) = betaExp m nu ((σ * τ) i) := by
          intro i
          have := congrFun heq (τ i)
          simpa using this.symm
        have hbeq := (strictAnti_eq_of_comp_perm hanti_τ (betaExp_strictAnti m nu)
          (σ * τ) hcomp).1
        rw [← hnu0_beta] at hbeq
        exact (mu_eq_of_betaExp_eq hnu0_len hnu.2 hbeq).symm
      simp only [hne_eq, ↓reduceIte, mul_zero]
    · intro hnot; exact False.elim (hnot hnu0_mem1)
  · simp only [hvalid, ↓reduceIte]
    rw [hQ_coeff]
    apply Finset.sum_eq_zero
    intro nu _
    suffices hzero :
        (∑ σ : Equiv.Perm (Fin m),
          (Equiv.Perm.sign σ : ℤ) * (if (fun i => betaExp m nu (σ i)) = e then 1 else 0)) = 0 by
      rw [hzero, mul_zero]
    apply Finset.sum_eq_zero
    intro σ _
    have hne_eq : (fun i => betaExp m nu (σ i)) ≠ e := by
      intro heq
      apply hvalid
      by_cases hkx : k ≤ x
      · refine ⟨hkx, ?_⟩
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        have hij : i ≠ j := by
          intro h
          subst h
          dsimp [x] at hi
          omega
        have he_i : e i = (betaNat m mu i : ℤ) := by
          change betaExp m mu i - (Pi.single j (k : ℤ) : Fin m → ℤ) i = _
          rw [Pi.single_eq_of_ne hij, sub_zero, betaNat_cast]
        have he_j : e j = ((x - k : ℕ) : ℤ) := by
          change betaExp m mu j - (Pi.single j (k : ℤ) : Fin m → ℤ) j = _
          rw [Pi.single_eq_same, ← betaNat_cast]
          omega
        have hsame : betaExp m nu (σ i) = betaExp m nu (σ j) := by
          have h1 := congrFun heq i
          have h2 := congrFun heq j
          rw [h1, h2, he_i, he_j, hi]
        exact hij (σ.injective (betaExp_injective m nu hsame))
      · have he_j : e j < 0 := by
          change betaExp m mu j - (Pi.single j (k : ℤ) : Fin m → ℤ) j < 0
          rw [Pi.single_eq_same, ← betaNat_cast]
          omega
        have h1 := congrFun heq j
        have hpos := betaExp_nonneg m nu (σ j)
        omega
    simp only [hne_eq, ↓reduceIte, mul_zero]

/-- **Murnaghan–Nakayama Rim-Hook Recurrence (Maya Form)**:
Public theorem interface matching Section 9 of the manuscript, proving that Frobenius's constant-term
character `chi` / `charList` satisfies the rim-hook removal recurrence over Maya sets `B_m(μ)`. -/
theorem charList_cons_eq_sum_maya {M' : ℕ} (k : ℕ) (hk : 0 < k) (tl : List ℕ)
    (htl_pos : ∀ x ∈ tl, 0 < x) (htl_sum : tl.sum = M')
    (mu : Partition (k + M')) {m : ℕ} (hm : mu.parts.length ≤ m) :
    charList mu (k :: tl) =
      ∑ j ∈ (Finset.univ : Finset (Fin m)).filter
          (fun j => k ≤ betaNat m mu j ∧ betaNat m mu j - k ∉ mayaSet m mu),
        ∑ nu ∈ (Finset.univ : Finset (Partition M')).filter
            (fun nu => nu.parts.length ≤ m ∧
              mayaSet m nu = insert (betaNat m mu j - k) ((mayaSet m mu).erase (betaNat m mu j))),
          (-1 : ℤ) ^ ((mayaSet m mu).filter
            (fun t => betaNat m mu j - k < t ∧ t < betaNat m mu j)).card *
            charList nu tl :=
  charList_cons_step k hk tl htl_pos htl_sum mu hm

/-! ## 4. Sign-Conjugate Symmetric Group Character Duality -/

private lemma maya_swap_logic {A B P Q : Prop} (hneq : ¬ (A ∧ B)) (hQP : Q ↔ ¬ P) :
    (¬ (A ∨ (¬ B ∧ P))) ↔ (B ∨ (¬ A ∧ Q)) := by
  tauto

theorem charList_conj :
    ∀ (L : List ℕ) (_ : ∀ x ∈ L, 0 < x) {M : ℕ} (_ : L.sum = M) (mu : Partition M),
      charList mu.conj L = (-1 : ℤ) ^ (M - L.length) * charList mu L
  | [], _, M, hsum, mu => by
    subst hsum
    have hsub : ∀ p q : Partition 0, p = q := by
      intro p q
      apply eq_of_get_eq
      intro i
      have hp0 : p.parts.length ≤ 0 := parts_length_le_sum p
      have hq0 : q.parts.length ≤ 0 := parts_length_le_sum q
      rw [p.get_eq_zero_of_le (by omega), q.get_eq_zero_of_le (by omega)]
    rw [hsub mu.conj mu]
    simp
  | k :: tl, hpos, M, hsum, mu => by
    have hk : 0 < k := hpos k List.mem_cons_self
    have htl_pos : ∀ x ∈ tl, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem k hx)
    set M' := tl.sum
    have hM_eq : k + M' = M := by simpa [M'] using hsum
    subst hM_eq
    have htl_len_le : tl.length ≤ M' := by
      have h1 : ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → l.length ≤ l.sum := by
        intro l
        induction l with
        | nil => intro _; simp
        | cons a rest ih =>
          intro hp
          have ha := hp a List.mem_cons_self
          have hr := ih (fun x hx => hp x (List.mem_cons_of_mem a hx))
          simp only [List.length_cons, List.sum_cons]
          omega
      exact h1 tl htl_pos
    let m := mu.parts.length
    let c := mu.head
    have hm : mu.parts.length ≤ m := le_rfl
    have hc : mu.head ≤ c := le_rfl
    have hcm : mu.conj.parts.length ≤ c := by rw [conj_parts_length]
    have hmc : mu.conj.head ≤ m := by rw [conj_head_eq_length]
    rw [charList_cons_step k hk tl htl_pos rfl mu hm,
      charList_cons_step k hk tl htl_pos rfl mu.conj hcm,
      Finset.mul_sum]
    symm
    let S_mu := (Finset.univ : Finset (Fin m)).filter
      (fun j => k ≤ betaNat m mu j ∧ betaNat m mu j - k ∉ mayaSet m mu)
    let S_conj := (Finset.univ : Finset (Fin c)).filter
      (fun j' => k ≤ betaNat c mu.conj j' ∧ betaNat c mu.conj j' - k ∉ mayaSet c mu.conj)
    have hbij_idx :
        ∀ j ∈ S_mu,
          ∃! j' : Fin c,
            j' ∈ S_conj ∧ betaNat c mu.conj j' = (m + c - 1) - (betaNat m mu j - k) := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rcases hj with ⟨_, hkx, hnotin⟩
      have hx_lt : betaNat m mu j < m + c :=
        Finset.mem_range.mp (mayaSet_subset_range m c mu hc
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      let y := (m + c - 1) - (betaNat m mu j - k)
      have hxk_lt : betaNat m mu j - k < m + c := by omega
      have hy_mem : y ∈ mayaSet c mu.conj := by
        have hiff := mem_mayaSet_iff_notMem_conj m c mu hm hc hxk_lt
        by_contra hnot_y
        exact hnotin (hiff.mpr hnot_y)
      rcases Finset.mem_image.mp hy_mem with ⟨j', _, hj'⟩
      refine ⟨j', ⟨?_, hj'⟩, ?_⟩
      · rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [hj']
          dsimp [y]
          omega
        · rw [hj']
          have hyk_eq : y - k = (m + c - 1) - betaNat m mu j := by dsimp [y]; omega
          rw [hyk_eq]
          exact (mem_mayaSet_iff_notMem_conj m c mu hm hc hx_lt).mp
            (Finset.mem_image_of_mem _ (Finset.mem_univ j))
      · intro j'' ⟨_, hj''⟩
        exact betaNat_injective c mu.conj (hj''.trans hj'.symm)
    choose f hf hf_uniq using hbij_idx
    refine Finset.sum_bij (fun j hj => f j hj) ?_ ?_ ?_ ?_
    · intro j hj
      exact (hf j hj).1
    · intro j1 hj1 j2 hj2 heq
      have h1 := (hf j1 hj1).2
      have h2 := (hf j2 hj2).2
      rw [heq] at h1
      have hx1_lt : betaNat m mu j1 < m + c :=
        Finset.mem_range.mp (mayaSet_subset_range m c mu hc
          (Finset.mem_image_of_mem _ (Finset.mem_univ j1)))
      have hx2_lt : betaNat m mu j2 < m + c :=
        Finset.mem_range.mp (mayaSet_subset_range m c mu hc
          (Finset.mem_image_of_mem _ (Finset.mem_univ j2)))
      have hkx1 := (Finset.mem_filter.mp hj1).2.1
      have hkx2 := (Finset.mem_filter.mp hj2).2.1
      have hbeq : betaNat m mu j1 = betaNat m mu j2 := by omega
      exact betaNat_injective m mu hbeq
    · intro j' hj'
      rw [Finset.mem_filter] at hj'
      rcases hj' with ⟨_, hky, hnotin_y⟩
      have hy_lt : betaNat c mu.conj j' < c + m :=
        Finset.mem_range.mp (mayaSet_subset_range c m mu.conj hmc
          (Finset.mem_image_of_mem _ (Finset.mem_univ j')))
      let x := (m + c - 1) - (betaNat c mu.conj j' - k)
      have hx_lt : x < m + c := by dsimp [x]; omega
      have hx_mem : x ∈ mayaSet m mu := by
        have hrev : m + c - 1 - x = betaNat c mu.conj j' - k := by dsimp [x]; omega
        rw [mem_mayaSet_iff_notMem_conj m c mu hm hc hx_lt, hrev]
        exact hnotin_y
      rcases Finset.mem_image.mp hx_mem with ⟨j, _, hj⟩
      have hj_S : j ∈ S_mu := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · rw [hj]; dsimp [x]; omega
        · rw [hj]
          have hxk_lt : x - k < m + c := by dsimp [x]; omega
          rw [mem_mayaSet_iff_notMem_conj m c mu hm hc hxk_lt]
          intro hnot
          have hrev2 : m + c - 1 - (x - k) = betaNat c mu.conj j' := by dsimp [x]; omega
          rw [hrev2] at hnot
          exact hnot (Finset.mem_image_of_mem _ (Finset.mem_univ j'))
      refine ⟨j, hj_S, ?_⟩
      symm
      apply hf_uniq j hj_S j'
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hky, hnotin_y⟩, ?_⟩
      rw [hj]
      dsimp [x]
      omega
    · intro j hj
      rw [Finset.mul_sum]
      have hkx := (Finset.mem_filter.mp hj).2.1
      have hnotin_x := (Finset.mem_filter.mp hj).2.2
      have hx_lt : betaNat m mu j < m + c :=
        Finset.mem_range.mp (mayaSet_subset_range m c mu hc
          (Finset.mem_image_of_mem _ (Finset.mem_univ j)))
      have hy_eq := (hf j hj).2
      set x := betaNat m mu j
      set y := betaNat c mu.conj (f j hj)
      have hy_val : y = (m + c - 1) - (x - k) := hy_eq
      -- Sign complementarity: r_mu + r_conj = k - 1
      let r_mu := ((mayaSet m mu).filter (fun t => x - k < t ∧ t < x)).card
      let r_conj := ((mayaSet c mu.conj).filter (fun s => y - k < s ∧ s < y)).card
      have hr_sum : r_mu + r_conj = k - 1 := by
        let I_open := (Finset.range (m + c)).filter (fun t => x - k < t ∧ t < x)
        have hI_card : I_open.card = k - 1 := by
          have hI_eq : I_open = (Finset.range (k - 1)).map
              ⟨fun d => x - k + 1 + d, fun d1 d2 h => by dsimp at h; omega⟩ := by
            ext t
            simp only [I_open, Finset.mem_filter, Finset.mem_range, Finset.mem_map]
            constructor
            · rintro ⟨_, h1, h2⟩
              refine ⟨t - (x - k + 1), by omega, ?_⟩
              change x - k + 1 + (t - (x - k + 1)) = t
              omega
            · rintro ⟨d, hd, rfl⟩
              change (x - k + 1 + d < m + c ∧ x - k < x - k + 1 + d ∧ x - k + 1 + d < x)
              omega
          rw [hI_eq, Finset.card_map, Finset.card_range]
        have hpart1 :
            (mayaSet m mu).filter (fun t => x - k < t ∧ t < x) =
              I_open.filter (fun t => t ∈ mayaSet m mu) := by
          ext t
          simp only [I_open, Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hmem, h1, h2⟩
            exact ⟨⟨by omega, h1, h2⟩, hmem⟩
          · rintro ⟨⟨_, h1, h2⟩, hmem⟩
            exact ⟨hmem, h1, h2⟩
        have hpart2 :
            r_conj = (I_open.filter (fun t => t ∉ mayaSet m mu)).card := by
          dsimp [r_conj]
          symm
          refine Finset.card_bij (fun t _ => (m + c - 1) - t) ?_ ?_ ?_
          · intro t ht
            simp only [I_open, Finset.mem_filter, Finset.mem_range] at ht
            rcases ht with ⟨⟨ht_lt, h1, h2⟩, hnot⟩
            have hs_mem : (m + c - 1) - t ∈ mayaSet c mu.conj := by
              by_contra hns
              exact hnot ((mem_mayaSet_iff_notMem_conj m c mu hm hc ht_lt).mpr hns)
            exact Finset.mem_filter.mpr ⟨hs_mem, by omega, by omega⟩
          · intro t1 ht1 t2 ht2 heq
            simp only [I_open, Finset.mem_filter, Finset.mem_range] at ht1 ht2
            omega
          · intro s hs
            rw [Finset.mem_filter] at hs
            have hs_lt : s < c + m :=
              Finset.mem_range.mp (mayaSet_subset_range c m mu.conj hmc hs.1)
            let t := (m + c - 1) - s
            have ht_lt : t < m + c := by dsimp [t]; omega
            have ht_not : t ∉ mayaSet m mu := by
              intro htm
              have := (mem_mayaSet_iff_notMem_conj m c mu hm hc ht_lt).mp htm
              have hrev : m + c - 1 - t = s := by dsimp [t]; omega
              rw [hrev] at this
              exact this hs.1
            refine ⟨t, ?_, by dsimp [t]; omega⟩
            simp only [I_open, Finset.mem_filter, Finset.mem_range]
            exact ⟨⟨ht_lt, by dsimp [t]; omega, by dsimp [t]; omega⟩, ht_not⟩
        have hsplit_card :
            (I_open.filter (fun t => t ∈ mayaSet m mu)).card +
              (I_open.filter (fun t => t ∉ mayaSet m mu)).card = I_open.card := by
          have hdisj_f :
              Disjoint (I_open.filter (fun t => t ∈ mayaSet m mu))
                (I_open.filter (fun t => t ∉ mayaSet m mu)) := by
            rw [Finset.disjoint_left]
            intro t h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hunion_f :
              I_open.filter (fun t => t ∈ mayaSet m mu) ∪
                I_open.filter (fun t => t ∉ mayaSet m mu) = I_open := by
            ext t
            simp only [Finset.mem_union, Finset.mem_filter]
            by_cases htm : t ∈ mayaSet m mu <;> simp [htm]
          rw [← Finset.card_union_of_disjoint hdisj_f, hunion_f]
        dsimp [r_mu]
        rw [hpart1, hpart2, hsplit_card, hI_card]
      -- Match nu ↦ nu.conj on the inner singleton-or-empty filter sums
      refine Finset.sum_bij (fun nu _ => nu.conj) ?_ ?_ ?_ ?_
      · intro nu hnu
        rw [Finset.mem_filter] at hnu
        rcases hnu with ⟨_, hnu_len, hnu_maya⟩
        have hnu_head : nu.head ≤ c := by
          by_cases hm0 : m = 0
          · have h0 : nu.parts = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [Partition.head, h0]
          · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            have hmem0 : betaNat m nu ⟨0, hm_pos⟩ ∈ mayaSet m nu :=
              Finset.mem_image_of_mem _ (Finset.mem_univ _)
            rw [hnu_maya] at hmem0
            have hlt : betaNat m nu ⟨0, hm_pos⟩ < m + c := by
              rcases Finset.mem_insert.mp hmem0 with heq | hmem_er
              · omega
              · exact Finset.mem_range.mp
                  (mayaSet_subset_range m c mu hc (Finset.mem_of_mem_erase hmem_er))
            rw [head_eq_get_zero]
            dsimp [betaNat] at hlt
            omega
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, by rw [conj_parts_length]; exact hnu_head, ?_⟩
        ext s
        by_cases hs : s < m + c
        · let t := (m + c - 1) - s
          have ht : t < m + c := by dsimp [t]; omega
          have hrev_t : m + c - 1 - t = s := by dsimp [t]; omega
          have h1 := mem_mayaSet_iff_notMem_conj m c nu hnu_len hnu_head ht
          have h2 := mem_mayaSet_iff_notMem_conj m c mu hm hc ht
          rw [hrev_t] at h1 h2
          have hnu_iff : s ∈ mayaSet c nu.conj ↔ t ∉ mayaSet m nu :=
            ⟨fun h ht_in => (h1.mp ht_in) h, fun hnt => by
              by_contra hns
              exact hnt (h1.mpr hns)⟩
          have hmu_iff : s ∈ mayaSet c mu.conj ↔ t ∉ mayaSet m mu :=
            ⟨fun h ht_in => (h2.mp ht_in) h, fun hnt => by
              by_contra hns
              exact hnt (h2.mpr hns)⟩
          rw [hnu_iff, hnu_maya, Finset.mem_insert, Finset.mem_erase,
            Finset.mem_insert, Finset.mem_erase, hmu_iff]
          have htxk : (t = x - k) ↔ (s = y) := by dsimp [t]; omega
          have htx : (t = x) ↔ (s = y - k) := by dsimp [t]; omega
          simp only [ne_eq, htxk, htx]
          have hy_neq : y - k ≠ y := by omega
          exact maya_swap_logic (fun ⟨hA, hB⟩ => hy_neq (hB.symm.trans hA)) Iff.rfl
        · constructor
          · intro hsm
            have hslt := Finset.mem_range.mp (mayaSet_subset_range c m nu.conj
              (by rw [conj_head_eq_length]; exact hnu_len) hsm)
            omega
          · intro hsm
            rcases Finset.mem_insert.mp hsm with rfl | her
            · omega
            · have hslt := Finset.mem_range.mp
                (mayaSet_subset_range c m mu.conj hmc (Finset.mem_of_mem_erase her))
              omega
      · intro nu1 _ nu2 _ heq
        have := congrArg Partition.conj heq
        simpa [conj_conj] using this
      · intro lam_c hlam_c
        rw [Finset.mem_filter] at hlam_c
        rcases hlam_c with ⟨_, hlc_len, hlc_maya⟩
        let nu := lam_c.conj
        have hnu_conj : nu.conj = lam_c := conj_conj lam_c
        have hlc_head : lam_c.head ≤ m := by
          by_cases hc0 : c = 0
          · have h0 : lam_c.parts = [] := List.eq_nil_of_length_eq_zero (by omega)
            simp [Partition.head, h0]
          · have hc_pos : 0 < c := Nat.pos_of_ne_zero hc0
            have hmem0 : betaNat c lam_c ⟨0, hc_pos⟩ ∈ mayaSet c lam_c :=
              Finset.mem_image_of_mem _ (Finset.mem_univ _)
            rw [hlc_maya] at hmem0
            have hlt : betaNat c lam_c ⟨0, hc_pos⟩ < c + m := by
              rcases Finset.mem_insert.mp hmem0 with heq | hmem_er
              · omega
              · exact Finset.mem_range.mp
                  (mayaSet_subset_range c m mu.conj hmc (Finset.mem_of_mem_erase hmem_er))
            rw [head_eq_get_zero]
            dsimp [betaNat] at hlt
            omega
        have hnu_len : nu.parts.length ≤ m := by
          dsimp [nu]; rw [conj_parts_length]; exact hlc_head
        have hnu_head : nu.head ≤ c := by
          dsimp [nu]; rw [conj_head_eq_length]; exact hlc_len
        refine ⟨nu, ?_, hnu_conj⟩
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hnu_len, ?_⟩
        ext t
        by_cases ht : t < m + c
        · let s := (m + c - 1) - t
          have h1 := mem_mayaSet_iff_notMem_conj m c nu hnu_len hnu_head ht
          have h2 := mem_mayaSet_iff_notMem_conj m c mu hm hc ht
          rw [hnu_conj] at h1
          change t ∈ mayaSet m nu ↔ s ∉ mayaSet c lam_c at h1
          change t ∈ mayaSet m mu ↔ s ∉ mayaSet c mu.conj at h2
          rw [h1, hlc_maya, Finset.mem_insert, Finset.mem_erase,
            Finset.mem_insert, Finset.mem_erase]
          have hs_mu : (t ∈ mayaSet m mu) ↔ ¬ (s ∈ mayaSet c mu.conj) := h2
          have hsy : (s = y) ↔ (t = x - k) := by dsimp [s]; omega
          have hsyk : (s = y - k) ↔ (t = x) := by dsimp [s]; omega
          simp only [ne_eq, hsy, hsyk]
          have hx_neq : x - k ≠ x := by omega
          exact maya_swap_logic (fun ⟨hA, hB⟩ => hx_neq (hB.symm.trans hA)) hs_mu
        · constructor
          · intro htm
            have htlt := Finset.mem_range.mp (mayaSet_subset_range m c nu hnu_head htm)
            omega
          · intro htm
            rcases Finset.mem_insert.mp htm with rfl | her
            · omega
            · have htlt := Finset.mem_range.mp
                (mayaSet_subset_range m c mu hc (Finset.mem_of_mem_erase her))
              omega
      · intro nu _
        rw [charList_conj tl htl_pos rfl nu]
        change (-1 : ℤ) ^ ((k + M') - (k :: tl).length) *
            ((-1 : ℤ) ^ r_mu * charList nu tl) =
          (-1 : ℤ) ^ r_conj * ((-1 : ℤ) ^ (M' - tl.length) * charList nu tl)
        have hexp1 : (k + M') - (k :: tl).length = (k - 1) + (M' - tl.length) := by
          simp only [List.length_cons]
          omega
        rw [hexp1, ← hr_sum, pow_add, pow_add]
        have hsq : (-1 : ℤ) ^ r_mu * (-1 : ℤ) ^ r_mu = 1 := by
          rw [← mul_pow]
          norm_num
        calc
          ((-1 : ℤ) ^ r_mu * (-1 : ℤ) ^ r_conj) * (-1 : ℤ) ^ (M' - tl.length) *
              ((-1 : ℤ) ^ r_mu * charList nu tl)
            = ((-1 : ℤ) ^ r_mu * (-1 : ℤ) ^ r_mu) *
                ((-1 : ℤ) ^ r_conj * ((-1 : ℤ) ^ (M' - tl.length) * charList nu tl)) := by ring
          _ = (-1 : ℤ) ^ r_conj * ((-1 : ℤ) ^ (M' - tl.length) * charList nu tl) := by
                rw [hsq, one_mul]

/-- **Sign-Conjugate Symmetric Group Character Duality**:
For all `μ, λ ⊢ M`, `χ^{μ'}_λ = (-1)^{M - ℓ(λ)} χ^μ_λ`. -/
theorem chi_conj {M : ℕ} (mu lam : Partition M) :
    chi mu.conj lam = (-1 : ℤ) ^ (M - lam.parts.length) * chi mu lam := by
  rw [chi_eq_charList, chi_eq_charList]
  exact charList_conj lam.parts lam.pos lam.sum_eq mu

/-- For partitions of an even integer `2n`, `(-1)^{ℓ(λ̃)} χ^μ_{λ̃} = χ^{μ'}_{λ̃}`. -/
theorem even_chi_conj {n : ℕ} (mu tl : Partition (2 * n)) :
    (-1 : ℤ) ^ tl.parts.length * chi mu tl = chi mu.conj tl := by
  rw [chi_conj]
  congr 1
  have hle : tl.parts.length ≤ 2 * n := parts_length_le_sum tl
  have hsum : (2 * n - tl.parts.length) + tl.parts.length = 2 * n := by omega
  have h1 : (-1 : ℤ) ^ (2 * n - tl.parts.length) * (-1 : ℤ) ^ tl.parts.length = 1 := by
    rw [← pow_add, hsum, pow_mul]
    norm_num
  have h2 : (-1 : ℤ) ^ tl.parts.length * (-1 : ℤ) ^ tl.parts.length = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (-1 : ℤ) ^ tl.parts.length
      = (-1 : ℤ) ^ tl.parts.length *
          ((-1 : ℤ) ^ (2 * n - tl.parts.length) * (-1 : ℤ) ^ tl.parts.length) := by
          rw [h1, mul_one]
    _ = ((-1 : ℤ) ^ tl.parts.length * (-1 : ℤ) ^ tl.parts.length) *
          (-1 : ℤ) ^ (2 * n - tl.parts.length) := by ring
    _ = (-1 : ℤ) ^ (2 * n - tl.parts.length) := by rw [h2, one_mul]

/-- Rewrite `amdeberhanRHS N lam` over even-row partitions `μ ⊢ 2n` with bounded first part
`μ₁ ≤ 2N`. -/
theorem amdeberhanRHS_eq_sum_R_bounded_head (N : ℕ) {n : ℕ} (lam : Partition n) :
    amdeberhanRHS N lam =
      ((Ev lam).map fun tl =>
        ∑ mu ∈ R_bounded_head (2 * N) n, (-1 : ℤ) ^ tl.parts.length * chi mu tl).sum := by
  unfold amdeberhanRHS
  congr 1
  apply Multiset.map_congr rfl
  intro tl _
  refine Finset.sum_bij (fun nu _ => nu.conj) ?_ ?_ ?_ ?_
  · intro nu hnu
    exact (mem_Rc_set_iff_conj_mem_R_bounded_head (2 * N) n nu).mp hnu
  · intro nu1 _ nu2 _ heq
    have := congrArg Partition.conj heq
    simpa [conj_conj] using this
  · intro mu hmu
    refine ⟨mu.conj, ?_, conj_conj mu⟩
    rw [mem_Rc_set_iff_conj_mem_R_bounded_head, conj_conj]
    exact hmu
  · intro nu _
    rw [even_chi_conj nu.conj tl, conj_conj]

end SymmetricRiordanEv
