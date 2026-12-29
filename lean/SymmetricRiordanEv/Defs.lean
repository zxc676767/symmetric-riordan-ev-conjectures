module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Int.Basic
public import Mathlib.Data.List.Pairwise
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic

@[expose] public section

/-!
# Integer Partitions, Amdeberhan's `Ev(λ)` Multiset, and Frobenius Symmetric Group Characters

This module sets up the foundational definitions matching Hemmer, Straub, and Westrem,
*New Identities in the Character Table of Symmetric Groups involving Riordan Numbers*,
Electron. J. Combin. **33**(1) (2026), Paper P1.57, 17 pp., `doi:10.37236/14401` (`arXiv:2509.02796`):

- `Partition n`: integer partitions `λ = (λ₁ ≥ λ₂ ≥ ⋯ ≥ λᵣ > 0)` of `n`, equipped with a
  constructive `Fintype` and `DecidableEq` instance;
- `Partition.conj`: the conjugate partition `λ'`;
- `R_set K n` (`ℛ_K(2n)`) and `Rc_set K n` (`ℛ_K^c(2n)`): even-row and even-column bounded-length
  partition sets of `2n`;
- `Ev lam` (`Ev(λ)`): Amdeberhan's multiset of `2^ℓ(λ)` partitions of `2n`;
- `zLambda lam` (`z_λ`): centralizer size of a permutation of cycle type `λ`;
- `LPoly m`: the `m`-variable Laurent polynomial ring `ℤ[x₀^{±1}, …, x_{m-1}^{±1}]` with constant
  term functional `ct`;
- `chi mu lam` (`χ^μ_λ`): the irreducible character value of the symmetric group `Σ_M` via
  Frobenius's character formula, together with zero-padding invariance `chi_eq_frobeniusEval`;
- `amdeberhanLHS N lam` and `amdeberhanRHS N lam`: the two character table sums of Question 2.2
  and Conjecture 2.3.
-/

namespace SymmetricRiordanEv

/-! ## 1. Integer Partitions and Constructive Enumeration -/

/-- An integer partition of `n : ℕ` represented as a nonincreasing list of positive integers
summing to `n`. -/
@[ext]
structure Partition (n : ℕ) where
  parts : List ℕ
  pos : ∀ x ∈ parts, 0 < x
  sorted : parts.Pairwise (· ≥ ·)
  sum_eq : parts.sum = n
  deriving DecidableEq

/-- Recursive enumerator of all nonincreasing positive-integer lists of sum `rem` with all parts
at most `maxPart`. -/
def enumPartLists : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | rem + 1, maxPart =>
    (List.range (min (rem + 1) maxPart)).flatMap fun idx =>
      let p := idx + 1
      (enumPartLists (rem + 1 - p) p).map (fun rest => p :: rest)
termination_by rem => rem
decreasing_by
  simp_wf

lemma enumPartLists_zero (maxPart : ℕ) : enumPartLists 0 maxPart = [[]] := by
  rw [enumPartLists]

lemma enumPartLists_succ (r maxPart : ℕ) :
    enumPartLists (r + 1) maxPart =
      (List.range (min (r + 1) maxPart)).flatMap fun idx =>
        let p := idx + 1
        (enumPartLists (r + 1 - p) p).map (fun rest => p :: rest) := by
  rw [enumPartLists]

lemma mem_enumPartLists {rem maxPart : ℕ} {L : List ℕ} :
    L ∈ enumPartLists rem maxPart ↔
      (∀ x ∈ L, 0 < x) ∧ L.Pairwise (· ≥ ·) ∧ L.sum = rem ∧ (∀ x ∈ L, x ≤ maxPart) := by
  induction rem using Nat.strong_induction_on generalizing maxPart L with
  | ind rem ih =>
    cases rem with
    | zero =>
      simp only [enumPartLists_zero, List.mem_singleton]
      constructor
      · rintro rfl
        simp
      · rintro ⟨hpos, _, hsum, _⟩
        cases L with
        | nil => rfl
        | cons a tl =>
          have ha : 0 < a := hpos a List.mem_cons_self
          simp only [List.sum_cons] at hsum
          omega
    | succ r =>
      rw [enumPartLists_succ, List.mem_flatMap]
      constructor
      · rintro ⟨idx, hidx, hmem⟩
        rw [List.mem_range] at hidx
        rw [List.mem_map] at hmem
        rcases hmem with ⟨rest, hrest, rfl⟩
        have hlt : r + 1 - (idx + 1) < r + 1 := by omega
        rw [ih _ hlt] at hrest
        rcases hrest with ⟨hpos, hsort, hsum, hle⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact hpos x hx'
        · exact List.pairwise_cons.mpr ⟨hle, hsort⟩
        · simp only [List.sum_cons, hsum]
          omega
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | hx'
          · omega
          · exact le_trans (hle x hx') (by omega)
      · rintro ⟨hpos, hsort, hsum, hle⟩
        cases L with
        | nil =>
          simp at hsum
        | cons p rest =>
          have hp_pos : 0 < p := hpos p List.mem_cons_self
          have hp_le_max : p ≤ maxPart := hle p List.mem_cons_self
          simp only [List.sum_cons] at hsum
          rw [List.pairwise_cons] at hsort
          refine ⟨p - 1, ?_, ?_⟩
          · rw [List.mem_range]
            omega
          · rw [List.mem_map]
            refine ⟨rest, ?_, ?_⟩
            · have hlt : r + 1 - (p - 1 + 1) < r + 1 := by omega
              rw [ih _ hlt]
              refine ⟨?_, hsort.2, ?_, ?_⟩
              · intro x hx
                exact hpos x (List.mem_cons_of_mem p hx)
              · omega
              · intro x hx
                have := hsort.1 x hx
                omega
            · congr 1
              omega

lemma nodup_enumPartLists : ∀ (rem maxPart : ℕ), (enumPartLists rem maxPart).Nodup
  | 0, maxPart => by simp [enumPartLists_zero]
  | rem + 1, maxPart => by
    rw [enumPartLists_succ, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro idx _
      apply List.Nodup.map
      · intro a b hab
        exact (List.cons.inj hab).2
      · exact nodup_enumPartLists (rem + 1 - (idx + 1)) (idx + 1)
    · apply List.Pairwise.imp _ List.nodup_range
      intro i j hij x hx1 hx2
      rw [List.mem_map] at hx1 hx2
      rcases hx1 with ⟨_, _, rfl⟩
      rcases hx2 with ⟨_, _, heq⟩
      have := (List.cons.inj heq).1
      omega

/-- Constructive list of all partitions of `n`. -/
def allPartitionsList (n : ℕ) : List (Partition n) :=
  (enumPartLists n n).attach.map fun ⟨L, hL⟩ =>
    have hm := mem_enumPartLists.mp hL
    ⟨L, hm.1, hm.2.1, hm.2.2.1⟩

lemma nodup_allPartitionsList (n : ℕ) : (allPartitionsList n).Nodup := by
  unfold allPartitionsList
  apply List.Nodup.map
  · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
    have : a = b := congrArg Partition.parts hab
    exact Subtype.ext this
  · exact (nodup_enumPartLists n n).attach

lemma mem_allPartitionsList {n : ℕ} (p : Partition n) : p ∈ allPartitionsList n := by
  unfold allPartitionsList
  rw [List.mem_map]
  have hp_mem : p.parts ∈ enumPartLists n n := by
    rw [mem_enumPartLists]
    refine ⟨p.pos, p.sorted, p.sum_eq, ?_⟩
    intro x hx
    have hle := List.le_sum_of_mem hx
    have hsum := p.sum_eq
    omega
  refine ⟨⟨p.parts, hp_mem⟩, List.mem_attach _ _, ?_⟩
  ext
  rfl

instance instFintypePartition (n : ℕ) : Fintype (Partition n) where
  elems := ⟨↑(allPartitionsList n), nodup_allPartitionsList n⟩
  complete := fun p => Multiset.mem_coe.mpr (mem_allPartitionsList p)

/-- Number of parts `ℓ(λ)` of a partition `λ`. -/
def Partition.length {n : ℕ} (p : Partition n) : ℕ := p.parts.length

/-- Largest part `λ₁` of a partition `λ` (or `0` if empty). -/
def Partition.head {n : ℕ} (p : Partition n) : ℕ := p.parts.headD 0

/-- `i`-th part of `λ` (0-indexed), padded with `0` for `i ≥ ℓ(λ)`. -/
def Partition.get {n : ℕ} (p : Partition n) (i : ℕ) : ℕ :=
  (p.parts[i]?).getD 0

lemma Partition.get_eq_zero_of_le {n : ℕ} (p : Partition n) {i : ℕ} (hi : p.parts.length ≤ i) :
    p.get i = 0 := by
  simp [Partition.get, List.getElem?_eq_none hi]

lemma Partition.le_head_of_mem {n : ℕ} (p : Partition n) {x : ℕ} (hx : x ∈ p.parts) :
    x ≤ p.head := by
  rcases p with ⟨L, _, hsort, _⟩
  cases L with
  | nil => simp at hx
  | cons a tl =>
    simp only [Partition.head, List.headD_cons]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact le_rfl
    · exact (List.pairwise_cons.mp hsort).1 x hmem

/-! ## 2. Conjugate Partitions and the Sets `ℛ_K(2n)` and `ℛ_K^c(2n)` -/

/-- Parts of the conjugate partition `λ'`: for `j = 0, …, λ₁ - 1`, the `(j+1)`-st column has
length `#{x ∈ λ : j + 1 ≤ x}`. -/
def conjParts (L : List ℕ) (hmax : ℕ) : List ℕ :=
  (List.range hmax).map fun j => L.countP (fun x => decide (j + 1 ≤ x))

lemma sum_conjParts (L : List ℕ) (hmax : ℕ) (hle : ∀ x ∈ L, x ≤ hmax) :
    (conjParts L hmax).sum = L.sum := by
  induction L with
  | nil =>
    unfold conjParts
    induction hmax with
    | zero => simp
    | succ k _ => simp [List.range_succ]
  | cons a tl ih =>
    have ha : a ≤ hmax := hle a List.mem_cons_self
    have htl : ∀ x ∈ tl, x ≤ hmax := fun x hx => hle x (List.mem_cons_of_mem a hx)
    simp only [List.sum_cons, ← ih htl]
    unfold conjParts
    have hsplit :
        ∀ k ≤ hmax,
          ((List.range k).map fun j => (a :: tl).countP (fun x => decide (j + 1 ≤ x))).sum =
            min a k + ((List.range k).map fun j => tl.countP (fun x => decide (j + 1 ≤ x))).sum := by
      intro k _
      induction k with
      | zero => simp
      | succ m ihm =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append]
        rw [ihm (by omega)]
        simp only [List.map_singleton, List.sum_singleton, List.countP_cons]
        by_cases hma : m + 1 ≤ a
        · simp [hma]
          omega
        · simp [hma]
          omega
    rw [hsplit hmax le_rfl]
    omega

/-- The conjugate partition `λ'` of `λ ⊢ n`. -/
def Partition.conj {n : ℕ} (p : Partition n) : Partition n where
  parts := conjParts p.parts p.head
  pos := by
    intro y hy
    unfold conjParts at hy
    rw [List.mem_map] at hy
    rcases hy with ⟨j, hj, rfl⟩
    rw [List.mem_range] at hj
    cases hL : p.parts with
    | nil =>
      simp [Partition.head, hL] at hj
    | cons a tl =>
      simp only [Partition.head, hL, List.headD_cons] at hj
      rw [List.countP_pos_iff]
      exact ⟨a, List.mem_cons_self, by simp; omega⟩
  sorted := by
    unfold conjParts
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.pairwise_lt_range
    intro j1 j2 hj
    exact List.countP_mono_left fun x hx => by
      simp only [decide_eq_true_eq] at hx ⊢
      omega
  sum_eq := by
    rw [sum_conjParts p.parts p.head (fun x hx => p.le_head_of_mem hx), p.sum_eq]

/-- `ℛ_K(2n) = { μ ⊢ 2n ∣ ℓ(μ) ≤ K, μᵢ is even for all i }`. -/
def R_set (K n : ℕ) : Finset (Partition (2 * n)) :=
  Finset.univ.filter fun mu => mu.parts.length ≤ K ∧ ∀ x ∈ mu.parts, Even x

/-- `ℛ_K^c(2n) = { μ ⊢ 2n ∣ ℓ(μ) ≤ K, μ'ᵢ is even for all i }`. -/
def Rc_set (K n : ℕ) : Finset (Partition (2 * n)) :=
  Finset.univ.filter fun mu => mu.parts.length ≤ K ∧ ∀ x ∈ mu.conj.parts, Even x

/-! ## 3. Amdeberhan's Multiset `Ev(λ)` and Centralizer Size `z_λ` -/

/-- Expand parts of `λ` according to a Boolean mask `b`: `true` doubles `λᵢ` to `[2λᵢ]`,
`false` duplicates `λᵢ` into `[λᵢ, λᵢ]`. -/
def expandEvRaw : (L : List ℕ) → (Fin L.length → Bool) → List ℕ
  | [], _ => []
  | a :: tl, b =>
    let tail := expandEvRaw tl (fun i => b i.succ)
    if b ⟨0, Nat.zero_lt_succ _⟩ then (2 * a) :: tail else a :: a :: tail

lemma sum_expandEvRaw : ∀ (L : List ℕ) (b : Fin L.length → Bool),
    (expandEvRaw L b).sum = 2 * L.sum
  | [], _ => by simp [expandEvRaw]
  | a :: tl, b => by
    simp only [expandEvRaw]
    split_ifs <;> simp [sum_expandEvRaw tl] <;> omega

lemma pos_expandEvRaw : ∀ (L : List ℕ) (_ : ∀ x ∈ L, 0 < x) (b : Fin L.length → Bool),
    ∀ y ∈ expandEvRaw L b, 0 < y
  | [], _, _, y, hy => by simp [expandEvRaw] at hy
  | a :: tl, hpos, b, y, hy => by
    simp only [expandEvRaw] at hy
    have ha : 0 < a := hpos a List.mem_cons_self
    have htl : ∀ x ∈ tl, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem a hx)
    split_ifs at hy
    · rcases List.mem_cons.mp hy with rfl | hmem
      · omega
      · exact pos_expandEvRaw tl htl _ y hmem
    · rcases List.mem_cons.mp hy with rfl | hmem
      · exact ha
      · rcases List.mem_cons.mp hmem with rfl | hmem2
        · exact ha
        · exact pos_expandEvRaw tl htl _ y hmem2

/-- Partition of `2n` in `Ev(λ)` corresponding to Boolean choice vector `b`. -/
def evPart {n : ℕ} (lam : Partition n) (b : Fin lam.parts.length → Bool) :
    Partition (2 * n) where
  parts := (expandEvRaw lam.parts b).mergeSort (fun x y => decide (y ≤ x))
  pos := fun y hy =>
    pos_expandEvRaw lam.parts lam.pos b y ((List.Perm.mem_iff (List.mergeSort_perm _ _)).mp hy)
  sorted := by
    have hms := List.pairwise_mergeSort (le := fun x y : ℕ => decide (y ≤ x))
      (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (expandEvRaw lam.parts b)
    exact hms.imp (fun h => of_decide_eq_true h)
  sum_eq := by
    rw [(List.mergeSort_perm _ _).sum_eq, sum_expandEvRaw, lam.sum_eq]

/-- Amdeberhan's multiset `Ev(λ)` containing `2^{ℓ(λ)}` partitions of `2n`. -/
def Ev {n : ℕ} (lam : Partition n) : Multiset (Partition (2 * n)) :=
  (Finset.univ : Finset (Fin lam.parts.length → Bool)).val.map (evPart lam)

lemma card_Ev {n : ℕ} (lam : Partition n) : (Ev lam).card = 2 ^ lam.parts.length := by
  simp [Ev]

/-- Centralizer size `z_λ = ∏_j j^{m_j} m_j!` of a permutation of cycle type `λ`. -/
def zLambda {n : ℕ} (lam : Partition n) : ℕ :=
  ∏ k ∈ lam.parts.toFinset, k ^ (lam.parts.count k) * (lam.parts.count k).factorial

lemma zLambda_pos {n : ℕ} (lam : Partition n) : 0 < zLambda lam := by
  unfold zLambda
  apply Finset.prod_pos
  intro k hk
  rw [List.mem_toFinset] at hk
  have hk_pos : 0 < k := lam.pos k hk
  exact Nat.mul_pos (Nat.pow_pos hk_pos) (Nat.factorial_pos _)

/-! ## 4. Multivariate Laurent Polynomials and Frobenius's Character Formula -/

noncomputable section

/-- The `m`-variable Laurent polynomial ring `ℤ[x₀^{±1}, …, x_{m-1}^{±1}]`. -/
abbrev LPoly (m : ℕ) := AddMonoidAlgebra ℤ (Fin m → ℤ)

/-- Constant term `[x₀⁰ ⋯ x_{m-1}⁰] P` of a Laurent polynomial `P`. -/
def ct {m : ℕ} (P : LPoly m) : ℤ := P.coeff 0

@[simp] lemma ct_zero {m : ℕ} : ct (0 : LPoly m) = 0 := by
  simp [ct]

@[simp] lemma ct_add {m : ℕ} (P Q : LPoly m) : ct (P + Q) = ct P + ct Q := by
  simp [ct]

@[simp] lemma ct_sub {m : ℕ} (P Q : LPoly m) : ct (P - Q) = ct P - ct Q := by
  simp [ct]

@[simp] lemma ct_neg {m : ℕ} (P : LPoly m) : ct (-P) = - ct P := by
  simp [ct]

lemma ct_sum {m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → LPoly m) :
    ct (∑ i ∈ s, f i) = ∑ i ∈ s, ct (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Monomial `c · x^e` in `LPoly m`. -/
def lmonom {m : ℕ} (e : Fin m → ℤ) (c : ℤ) : LPoly m :=
  AddMonoidAlgebra.single e c

/-- Single variable power `xᵢ^d` in `LPoly m`. -/
def lvar {m : ℕ} (i : Fin m) (d : ℤ) : LPoly m :=
  AddMonoidAlgebra.single (Pi.single i d) 1

/-- Vandermonde ratio `∏_{0 ≤ i < j < m} (1 - xⱼ / xᵢ)` from Frobenius's character formula
(Equation (5.1) of Hemmer–Straub–Westrem). -/
def vdmRatio (m : ℕ) : LPoly m :=
  ∏ p ∈ (Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2),
    (1 - lvar p.2 1 * lvar p.1 (-1))

/-- Power sum `p_k(x₀, …, x_{m-1}) = ∑_{i=0}^{m-1} xᵢ^k`. -/
def pSumSingle (m : ℕ) (k : ℕ) : LPoly m :=
  ∑ i : Fin m, lvar i (k : ℤ)

/-- Power sum product `p_λ(x₀, …, x_{m-1}) = ∏_{k ∈ λ} p_k(x)`. -/
def pSumList (m : ℕ) (L : List ℕ) : LPoly m :=
  (L.map (pSumSingle m)).prod

/-- Reciprocal monomial `∏_{i=0}^{m-1} xᵢ^{-μᵢ}` for `μ` padded to `m` parts. -/
def invPartMonom {n : ℕ} (m : ℕ) (mu : Partition n) : LPoly m :=
  lmonom (fun i : Fin m => - (mu.get i.val : ℤ)) 1

/-- Frobenius evaluation in `m` variables:
`ct [ (∏_{i<j} (1 - xⱼ/xᵢ)) · p_λ(x) / ∏_i xᵢ^{μᵢ} ]`. -/
def frobeniusEval {M : ℕ} (m : ℕ) (mu lam : Partition M) : ℤ :=
  ct (invPartMonom m mu * vdmRatio m * pSumList m lam.parts)

/-- Irreducible character value `χ^μ_λ` of the symmetric group `Σ_M` defined via Frobenius's
character formula (using `m = ℓ(μ)` variables). -/
def chi {M : ℕ} (mu lam : Partition M) : ℤ :=
  frobeniusEval mu.parts.length mu lam

/-! ## 5. Padding Invariance of Frobenius's Character Formula -/

/-- Support predicate for Laurent polynomials having only nonnegative exponents in the last
variable `Fin.last m`. -/
def NonnegLast {m : ℕ} (P : LPoly (m + 1)) : Prop :=
  ∀ e ∈ P.coeff.support, 0 ≤ e (Fin.last m)

/-- Non-dependent `Fin.snoc f 0` extending `f : Fin m → ℤ` by `0` at `Fin.last m`. -/
def snocZero {m : ℕ} (f : Fin m → ℤ) : Fin (m + 1) → ℤ :=
  Fin.snoc (α := fun _ => ℤ) f 0

@[simp] lemma snocZero_last {m : ℕ} (f : Fin m → ℤ) :
    snocZero f (Fin.last m) = 0 := by
  simp [snocZero]

@[simp] lemma snocZero_castSucc {m : ℕ} (f : Fin m → ℤ) (j : Fin m) :
    snocZero f j.castSucc = f j := by
  simp [snocZero]

lemma snocZero_zero {m : ℕ} : snocZero (0 : Fin m → ℤ) = 0 := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp

lemma snocZero_add {m : ℕ} (a b : Fin m → ℤ) :
    snocZero (a + b) = snocZero a + snocZero b := by
  ext i
  refine Fin.lastCases ?_ ?_ i <;> simp

lemma snoc_zero_injective (m : ℕ) :
    Function.Injective (snocZero (m := m)) := by
  intro f1 f2 h
  ext j
  have := congrFun h j.castSucc
  simpa using this

/-- Projection `ℤ[x₀^{±1}, …, x_m^{±1}] → ℤ[x₀^{±1}, …, x_{m-1}^{±1}]` keeping terms with
`x_m^0` (setting `x_m = 0` on polynomials nonnegative in `x_m`). -/
def dropLastZero (m : ℕ) (P : LPoly (m + 1)) : LPoly m :=
  AddMonoidAlgebra.ofCoeff <|
    Finsupp.comapDomain snocZero P.coeff
      ((snoc_zero_injective m).injOn)

@[simp] lemma dropLastZero_coeff {m : ℕ} (P : LPoly (m + 1)) (f : Fin m → ℤ) :
    (dropLastZero m P).coeff f = P.coeff (snocZero f) := by
  simp [dropLastZero, Finsupp.comapDomain_apply]

lemma ct_dropLastZero {m : ℕ} (P : LPoly (m + 1)) :
    ct (dropLastZero m P) = ct P := by
  unfold ct
  rw [dropLastZero_coeff, snocZero_zero]

lemma nonnegLast_zero {m : ℕ} : NonnegLast (0 : LPoly (m + 1)) := by
  intro e he
  simp at he

lemma nonnegLast_one {m : ℕ} : NonnegLast (1 : LPoly (m + 1)) := by
  intro e he
  rw [AddMonoidAlgebra.one_def] at he
  have he' : e ∈ (Finsupp.single (0 : Fin (m + 1) → ℤ) (1 : ℤ)).support := he
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
  subst this
  simp

lemma nonnegLast_add {m : ℕ} {P Q : LPoly (m + 1)} (hP : NonnegLast P) (hQ : NonnegLast Q) :
    NonnegLast (P + Q) := by
  intro e he
  have he' : e ∈ (P.coeff + Q.coeff).support := he
  rcases Finset.mem_union.mp (Finsupp.support_add he') with h | h
  · exact hP e h
  · exact hQ e h

lemma nonnegLast_neg {m : ℕ} {P : LPoly (m + 1)} (hP : NonnegLast P) :
    NonnegLast (-P) := by
  intro e he
  have he' : e ∈ (-P.coeff).support := he
  rw [Finsupp.support_neg] at he'
  exact hP e he'

lemma nonnegLast_sub {m : ℕ} {P Q : LPoly (m + 1)} (hP : NonnegLast P) (hQ : NonnegLast Q) :
    NonnegLast (P - Q) := by
  rw [sub_eq_add_neg]
  exact nonnegLast_add hP (nonnegLast_neg hQ)

lemma nonnegLast_mul {m : ℕ} {P Q : LPoly (m + 1)} (hP : NonnegLast P) (hQ : NonnegLast Q) :
    NonnegLast (P * Q) := by
  intro e he
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at he
  rw [Finsupp.sum] at he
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

lemma dropLastZero_zero {m : ℕ} : dropLastZero m (0 : LPoly (m + 1)) = 0 := by
  ext f
  simp

lemma dropLastZero_add {m : ℕ} (P Q : LPoly (m + 1)) :
    dropLastZero m (P + Q) = dropLastZero m P + dropLastZero m Q := by
  ext f
  simp

lemma dropLastZero_sub {m : ℕ} (P Q : LPoly (m + 1)) :
    dropLastZero m (P - Q) = dropLastZero m P - dropLastZero m Q := by
  ext f
  simp

lemma dropLastZero_one {m : ℕ} : dropLastZero m (1 : LPoly (m + 1)) = 1 := by
  ext f
  rw [dropLastZero_coeff, AddMonoidAlgebra.one_def, AddMonoidAlgebra.one_def]
  change (Finsupp.single (0 : Fin (m + 1) → ℤ) (1 : ℤ)) (snocZero f) =
    (Finsupp.single (0 : Fin m → ℤ) (1 : ℤ)) f
  simp only [Finsupp.single_apply]
  by_cases hf : f = 0
  · subst hf
    simp [snocZero_zero]
  · have hsnoc : (0 : Fin (m + 1) → ℤ) ≠ snocZero f := by
      intro h
      apply hf
      exact snoc_zero_injective m (snocZero_zero.trans h).symm
    simp [hf, Ne.symm hsnoc]

lemma dropLastZero_mul {m : ℕ} {P Q : LPoly (m + 1)} (hP : NonnegLast P) (hQ : NonnegLast Q) :
    dropLastZero m (P * Q) = dropLastZero m P * dropLastZero m Q := by
  ext f
  rw [dropLastZero_coeff, AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
  rw [Finsupp.sum, Finsupp.sum]
  trans ∑ a ∈ P.coeff.support.filter (fun a => a (Fin.last m) = 0),
      ∑ b ∈ Q.coeff.support.filter (fun b => b (Fin.last m) = 0),
        if a + b = snocZero f then P.coeff a * Q.coeff b else 0
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases ha0 : a (Fin.last m) = 0
    · simp only [ha0, ↓reduceIte]
      rw [Finsupp.sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro b _
      by_cases hb0 : b (Fin.last m) = 0
      · simp only [hb0, ↓reduceIte]
      · simp only [hb0, ↓reduceIte]
        split_ifs with hab
        · exfalso
          have := congrFun hab (Fin.last m)
          simp only [Pi.add_apply, snocZero_last] at this
          omega
        · rfl
    · simp only [ha0, ↓reduceIte]
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b hb
      split_ifs with hab
      · exfalso
        have h1 := hP a ha
        have h2 := hQ b hb
        have := congrFun hab (Fin.last m)
        simp only [Pi.add_apply, snocZero_last] at this
        omega
      · rfl
  · symm
    have hsuppP : ∀ a', a' ∈ (dropLastZero m P).coeff.support ↔
        snocZero a' ∈ P.coeff.support.filter (fun a => a (Fin.last m) = 0) := by
      intro a'
      simp [Finsupp.mem_support_iff]
    have hsuppQ : ∀ b', b' ∈ (dropLastZero m Q).coeff.support ↔
        snocZero b' ∈ Q.coeff.support.filter (fun b => b (Fin.last m) = 0) := by
      intro b'
      simp [Finsupp.mem_support_iff]
    refine Finset.sum_bij (fun a' _ => snocZero a') ?_ ?_ ?_ ?_
    · intro a' ha'
      exact (hsuppP a').mp ha'
    · intro a1 _ a2 _ h
      exact snoc_zero_injective m h
    · intro a ha
      rw [Finset.mem_filter] at ha
      have heq : snocZero (fun j : Fin m => a j.castSucc) = a := by
        ext i
        refine Fin.lastCases ?_ ?_ i
        · simpa using ha.2.symm
        · intro j; simp
      refine ⟨fun j => a j.castSucc, ?_, heq⟩
      rw [hsuppP, Finset.mem_filter, heq]
      exact ha
    · intro a' _
      rw [Finsupp.sum]
      refine Finset.sum_bij (fun b' _ => snocZero b') ?_ ?_ ?_ ?_
      · intro b' hb'
        exact (hsuppQ b').mp hb'
      · intro b1 _ b2 _ h
        exact snoc_zero_injective m h
      · intro b hb
        rw [Finset.mem_filter] at hb
        have heq : snocZero (fun j : Fin m => b j.castSucc) = b := by
          ext i
          refine Fin.lastCases ?_ ?_ i
          · simpa using hb.2.symm
          · intro j; simp
        refine ⟨fun j => b j.castSucc, ?_, heq⟩
        rw [hsuppQ, Finset.mem_filter, heq]
        exact hb
      · intro b' _
        simp only [dropLastZero_coeff]
        have hcond : (a' + b' = f) ↔ (snocZero a' + snocZero b' = snocZero f) := by
          rw [← snocZero_add]
          exact (snoc_zero_injective m).eq_iff.symm
        by_cases h : a' + b' = f
        · simp only [h, hcond.mp h, ↓reduceIte]
        · simp only [h, mt hcond.mpr h, ↓reduceIte]

lemma nonnegLast_prod {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → LPoly (m + 1))
    (hg : ∀ i ∈ s, NonnegLast (g i)) :
    NonnegLast (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using nonnegLast_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact nonnegLast_mul (hg a (Finset.mem_insert_self a s))
      (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

lemma dropLastZero_prod {m : ℕ} {ι : Type*} (s : Finset ι) (g : ι → LPoly (m + 1))
    (hg : ∀ i ∈ s, NonnegLast (g i)) :
    dropLastZero m (∏ i ∈ s, g i) = ∏ i ∈ s, dropLastZero m (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using dropLastZero_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [dropLastZero_mul (hg a (Finset.mem_insert_self a s))
      (nonnegLast_prod s g fun i hi => hg i (Finset.mem_insert_of_mem hi))]
    rw [ih fun i hi => hg i (Finset.mem_insert_of_mem hi)]

lemma nonnegLast_listProd {m : ℕ} (L : List (LPoly (m + 1))) (hL : ∀ P ∈ L, NonnegLast P) :
    NonnegLast L.prod := by
  induction L with
  | nil => simpa using nonnegLast_one
  | cons P tl ih =>
    rw [List.prod_cons]
    exact nonnegLast_mul (hL P List.mem_cons_self)
      (ih fun Q hQ => hL Q (List.mem_cons_of_mem P hQ))

lemma dropLastZero_listProd {m : ℕ} (L : List (LPoly (m + 1))) (hL : ∀ P ∈ L, NonnegLast P) :
    dropLastZero m L.prod = (L.map (dropLastZero m)).prod := by
  induction L with
  | nil => simpa using dropLastZero_one
  | cons P tl ih =>
    rw [List.prod_cons, List.map_cons, List.prod_cons]
    rw [dropLastZero_mul (hL P List.mem_cons_self)
      (nonnegLast_listProd tl fun Q hQ => hL Q (List.mem_cons_of_mem P hQ))]
    rw [ih fun Q hQ => hL Q (List.mem_cons_of_mem P hQ)]

lemma nonnegLast_lvar_castSucc {m : ℕ} (i : Fin m) (d : ℤ) :
    NonnegLast (lvar i.castSucc d) := by
  intro e he
  have he' : e ∈ (Finsupp.single (Pi.single i.castSucc d) (1 : ℤ)).support := he
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
  subst this
  have hne : Fin.last m ≠ i.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last i)
  rw [Pi.single_eq_of_ne hne]

lemma dropLastZero_lvar_castSucc {m : ℕ} (i : Fin m) (d : ℤ) :
    dropLastZero m (lvar i.castSucc d) = lvar i d := by
  ext f
  rw [dropLastZero_coeff]
  change (Finsupp.single (Pi.single i.castSucc d) (1 : ℤ)) (snocZero f) =
    (Finsupp.single (Pi.single i d) (1 : ℤ)) f
  simp only [Finsupp.single_apply]
  have hsingle : ∀ j : Fin m,
      (Pi.single i.castSucc d : Fin (m + 1) → ℤ) j.castSucc =
        (Pi.single i d : Fin m → ℤ) j := by
    intro j
    by_cases hji : j = i
    · subst hji; simp
    · have hne : j.castSucc ≠ i.castSucc := fun h => hji (Fin.castSucc_inj.mp h)
      rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hji]
  have hcond : (Pi.single i.castSucc d = snocZero f) ↔ (Pi.single i d = f) := by
    constructor
    · intro h
      ext j
      have := congrFun h j.castSucc
      rw [snocZero_castSucc, hsingle j] at this
      exact this
    · rintro rfl
      ext k
      refine Fin.lastCases ?_ ?_ k
      · have hne : Fin.last m ≠ i.castSucc := Fin.ne_of_gt (Fin.castSucc_lt_last i)
        rw [Pi.single_eq_of_ne hne, snocZero_last]
      · intro j
        rw [snocZero_castSucc, hsingle j]
  by_cases h : Pi.single i d = f
  · simp [h, hcond.mpr h]
  · have h2 : ¬ (Pi.single i.castSucc d = snocZero f) := mt hcond.mp h
    simp [Ne.symm h, Ne.symm h2]

lemma nonnegLast_lvar_last {m : ℕ} {d : ℤ} (hd : 0 ≤ d) :
    NonnegLast (lvar (Fin.last m) d) := by
  intro e he
  have he' : e ∈ (Finsupp.single (Pi.single (Fin.last m) d) (1 : ℤ)).support := he
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
  subst this
  simpa using hd

lemma dropLastZero_lvar_last_pos {m : ℕ} {d : ℤ} (hd : 0 < d) :
    dropLastZero m (lvar (Fin.last m) d) = 0 := by
  ext f
  rw [dropLastZero_coeff]
  change (Finsupp.single (Pi.single (Fin.last m) d) (1 : ℤ)) (snocZero f) = 0
  simp only [Finsupp.single_apply]
  have hne : Pi.single (Fin.last m) d ≠ snocZero f := by
    intro h
    have := congrFun h (Fin.last m)
    simp at this
    omega
  simp [Ne.symm hne]

lemma nonnegLast_vdmRatio (m : ℕ) : NonnegLast (vdmRatio (m + 1)) := by
  unfold vdmRatio
  apply nonnegLast_prod
  intro p hp
  rw [Finset.mem_filter] at hp
  apply nonnegLast_sub nonnegLast_one
  apply nonnegLast_mul
  · refine Fin.lastCases ?_ ?_ p.2
    · exact nonnegLast_lvar_last (by omega)
    · intro j; exact nonnegLast_lvar_castSucc j 1
  · have hlt : p.1 < Fin.last m := lt_of_lt_of_le hp.2 (Fin.le_last p.2)
    rcases Fin.exists_castSucc_eq.mpr (ne_of_lt hlt) with ⟨i, hi⟩
    rw [← hi]
    exact nonnegLast_lvar_castSucc i (-1)

lemma dropLastZero_vdmRatio (m : ℕ) :
    dropLastZero m (vdmRatio (m + 1)) = vdmRatio m := by
  unfold vdmRatio
  rw [dropLastZero_prod]
  · let S := (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).filter (fun p => p.1 < p.2)
    let S0 := S.filter (fun p => p.2 ≠ Fin.last m)
    have hsub : S0 ⊆ S := Finset.filter_subset _ _
    rw [← Finset.prod_subset hsub]
    · symm
      refine Finset.prod_bij (fun q _ => (q.1.castSucc, q.2.castSucc)) ?_ ?_ ?_ ?_
      · intro q hq
        rw [Finset.mem_filter] at hq
        simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨Fin.castSucc_lt_castSucc_iff.mpr hq.2, ne_of_lt (Fin.castSucc_lt_last q.2)⟩
      · intro q1 _ q2 _ heq
        rcases q1 with ⟨a1, b1⟩
        rcases q2 with ⟨a2, b2⟩
        simp only [Prod.mk.injEq, Fin.castSucc_inj] at heq
        exact Prod.ext heq.1 heq.2
      · intro p hp
        have hp1 : p.1 ≠ Fin.last m :=
          ne_of_lt (lt_of_lt_of_le (Finset.mem_filter.mp (hsub hp)).2 (Fin.le_last _))
        have hp2 : p.2 ≠ Fin.last m := (Finset.mem_filter.mp hp).2
        refine ⟨(p.1.castPred hp1, p.2.castPred hp2), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact Fin.castPred_lt_castPred_iff.mpr (Finset.mem_filter.mp (hsub hp)).2
        · exact Prod.ext (Fin.castSucc_castPred p.1 hp1) (Fin.castSucc_castPred p.2 hp2)
      · intro q _
        simp only [dropLastZero_sub, dropLastZero_one]
        rw [dropLastZero_mul (nonnegLast_lvar_castSucc q.2 1) (nonnegLast_lvar_castSucc q.1 (-1))]
        rw [dropLastZero_lvar_castSucc, dropLastZero_lvar_castSucc]
    · intro p hpS hpS0
      have hp2 : p.2 = Fin.last m := by
        by_contra hne
        exact hpS0 (Finset.mem_filter.mpr ⟨hpS, hne⟩)
      have hp1 : p.1 ≠ Fin.last m := by
        have hlt := (Finset.mem_filter.mp hpS).2
        rw [hp2] at hlt
        exact ne_of_lt hlt
      set i1 := p.1.castPred hp1
      have he1 : p.1 = i1.castSucc := (Fin.castSucc_castPred p.1 hp1).symm
      rw [he1, hp2, dropLastZero_sub, dropLastZero_one]
      rw [dropLastZero_mul (nonnegLast_lvar_last (by omega)) (nonnegLast_lvar_castSucc i1 (-1))]
      rw [dropLastZero_lvar_last_pos (by omega), zero_mul, sub_zero]
  · intro p hp
    rw [Finset.mem_filter] at hp
    apply nonnegLast_sub nonnegLast_one
    apply nonnegLast_mul
    · refine Fin.lastCases ?_ ?_ p.2
      · exact nonnegLast_lvar_last (by omega)
      · intro j; exact nonnegLast_lvar_castSucc j 1
    · have hlt : p.1 < Fin.last m := lt_of_lt_of_le hp.2 (Fin.le_last p.2)
      rcases Fin.exists_castSucc_eq.mpr (ne_of_lt hlt) with ⟨i, hi⟩
      rw [← hi]
      exact nonnegLast_lvar_castSucc i (-1)

lemma nonnegLast_pSumSingle (m : ℕ) {k : ℕ} (hk : 0 < k) :
    NonnegLast (pSumSingle (m + 1) k) := by
  unfold pSumSingle
  rw [Fin.sum_univ_castSucc]
  apply nonnegLast_add
  · classical
    induction (Finset.univ : Finset (Fin m)) using Finset.induction_on with
    | empty => simpa using nonnegLast_zero
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact nonnegLast_add (nonnegLast_lvar_castSucc a k) ih
  · exact nonnegLast_lvar_last (by omega)

lemma dropLastZero_pSumSingle (m : ℕ) {k : ℕ} (hk : 0 < k) :
    dropLastZero m (pSumSingle (m + 1) k) = pSumSingle m k := by
  unfold pSumSingle
  rw [Fin.sum_univ_castSucc, dropLastZero_add, dropLastZero_lvar_last_pos (by omega), add_zero]
  classical
  have hsum : ∀ s : Finset (Fin m),
      dropLastZero m (∑ i ∈ s, lvar i.castSucc (k : ℤ)) = ∑ i ∈ s, lvar i (k : ℤ) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [dropLastZero_zero]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dropLastZero_add,
        dropLastZero_lvar_castSucc, ih]
  exact hsum Finset.univ

lemma nonnegLast_pSumList (m : ℕ) (L : List ℕ) (hpos : ∀ k ∈ L, 0 < k) :
    NonnegLast (pSumList (m + 1) L) := by
  unfold pSumList
  apply nonnegLast_listProd
  intro P hP
  rw [List.mem_map] at hP
  rcases hP with ⟨k, hk, rfl⟩
  exact nonnegLast_pSumSingle m (hpos k hk)

lemma dropLastZero_pSumList (m : ℕ) (L : List ℕ) (hpos : ∀ k ∈ L, 0 < k) :
    dropLastZero m (pSumList (m + 1) L) = pSumList m L := by
  unfold pSumList
  rw [dropLastZero_listProd _ (fun P hP => by
    rw [List.mem_map] at hP
    rcases hP with ⟨k, hk, rfl⟩
    exact nonnegLast_pSumSingle m (hpos k hk))]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro k hk
  exact dropLastZero_pSumSingle m (hpos k hk)

lemma nonnegLast_invPartMonom {M m : ℕ} (mu : Partition M) (hm : mu.parts.length ≤ m) :
    NonnegLast (invPartMonom (m + 1) mu) := by
  intro e he
  have he' : e ∈ (Finsupp.single (fun i : Fin (m + 1) => -(mu.get i.val : ℤ)) (1 : ℤ)).support := he
  have := Finset.mem_singleton.mp (Finsupp.support_single_subset he')
  subst this
  simp [mu.get_eq_zero_of_le hm]

lemma dropLastZero_invPartMonom {M m : ℕ} (mu : Partition M) (hm : mu.parts.length ≤ m) :
    dropLastZero m (invPartMonom (m + 1) mu) = invPartMonom m mu := by
  have hget : mu.get m = 0 := mu.get_eq_zero_of_le hm
  ext f
  rw [dropLastZero_coeff]
  change (Finsupp.single (fun i : Fin (m + 1) => -(mu.get i.val : ℤ)) (1 : ℤ)) (snocZero f) =
    (Finsupp.single (fun i : Fin m => -(mu.get i.val : ℤ)) (1 : ℤ)) f
  simp only [Finsupp.single_apply]
  have hcond : ((fun i : Fin (m + 1) => -(mu.get i.val : ℤ)) = snocZero f) ↔
      ((fun i : Fin m => -(mu.get i.val : ℤ)) = f) := by
    constructor
    · intro h
      ext j
      have := congrFun h j.castSucc
      simpa using this
    · rintro rfl
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp [hget]
      · intro j; simp
  by_cases h : (fun i : Fin m => -(mu.get i.val : ℤ)) = f
  · simp [h, hcond.mpr h]
  · have h2 : ¬ ((fun i : Fin (m + 1) => -(mu.get i.val : ℤ)) = snocZero f) := mt hcond.mp h
    simp [Ne.symm h, Ne.symm h2]

lemma frobeniusEval_succ {M m : ℕ} (mu lam : Partition M) (hm : mu.parts.length ≤ m) :
    frobeniusEval (m + 1) mu lam = frobeniusEval m mu lam := by
  unfold frobeniusEval
  rw [← ct_dropLastZero]
  rw [dropLastZero_mul (nonnegLast_mul (nonnegLast_invPartMonom mu hm) (nonnegLast_vdmRatio m))
    (nonnegLast_pSumList m lam.parts lam.pos)]
  rw [dropLastZero_mul (nonnegLast_invPartMonom mu hm) (nonnegLast_vdmRatio m)]
  rw [dropLastZero_invPartMonom mu hm, dropLastZero_vdmRatio m,
    dropLastZero_pSumList m lam.parts lam.pos]

/-- **Zero-Padding Invariance of Frobenius's Character Formula**: evaluating Frobenius's constant
term in any `m ≥ ℓ(μ)` variables produces `χ^μ_λ`. -/
theorem chi_eq_frobeniusEval {M : ℕ} (mu lam : Partition M) {m : ℕ} (hm : mu.parts.length ≤ m) :
    chi mu lam = frobeniusEval m mu lam := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp [chi]
  | succ k ih =>
    rw [Nat.add_succ, frobeniusEval_succ mu lam (by omega), ih (by omega)]

/-! ## 6. Amdeberhan's and Hemmer–Straub–Westrem's Character Sums -/

/-- Left-hand side of Question 2.2 / Conjecture 2.3 (Hemmer–Straub–Westrem, Eq. (2.2)–(2.3)):
`∑_{λ̃ ∈ Ev(λ)} ∑_{μ ∈ ℛ_{2N+1}(2n)} (-1)^{ℓ(λ̃)} χ^μ_{λ̃}`. -/
def amdeberhanLHS (N : ℕ) {n : ℕ} (lam : Partition n) : ℤ :=
  ((Ev lam).map fun tl =>
    ∑ mu ∈ R_set (2 * N + 1) n, (-1 : ℤ) ^ tl.parts.length * chi mu tl).sum

/-- Right-hand side of Question 2.2 / Conjecture 2.3 (Hemmer–Straub–Westrem, Eq. (2.2)–(2.3)):
`∑_{λ̃ ∈ Ev(λ)} ∑_{μ ∈ ℛ_{2N}^c(2n)} χ^μ_{λ̃}`. -/
def amdeberhanRHS (N : ℕ) {n : ℕ} (lam : Partition n) : ℤ :=
  ((Ev lam).map fun tl =>
    ∑ mu ∈ Rc_set (2 * N) n, chi mu tl).sum

end

end SymmetricRiordanEv
