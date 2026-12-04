module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Tactic.IntervalCases

/-!
# Covering Systems of Real Arithmetic Progressions and Sun's Theorem

This module formalizes Z.-W. Sun's covering theorem for finite families of real arithmetic
progressions (Acta Arith. 72 (1995), Theorem 1).

For real parameters `α, β : ℝ`, the real arithmetic progression `Real.arithProgression α β` is
`{α + β q | q ∈ ℤ}`. Given a finite family `{(α i) + (β i) ℤ}_{i ∈ ι}` with nonzero steps
`β i ≠ 0`, consider the finite set `Real.recipSubsetFractSet β` of fractional parts
`{Int.fract (∑ i ∈ I, 1 / β i) | I ⊆ ι}` and its cardinality `m := (recipSubsetFractSet β).ncard`.
Sun's theorem asserts that if the family covers `m` consecutive integers
`n₀, n₀ + 1, ..., n₀ + m - 1`, then it covers every integer `z ∈ ℤ`.

The proof evaluates the trigonometric product `∏ i, (exp (2πi (x - α i) / β i) - 1)` at integers
`x ∈ ℤ`, expands it over subsets `I ⊆ ι`, groups terms by the fractional part
`Int.fract (∑ i ∈ I, 1 / β i) ∈ [0, 1)`, and applies Vandermonde nonsingularity to conclude that all
grouped coefficients vanish.

## Main declarations

- `Real.arithProgression`: real arithmetic progression `{α + β q | q ∈ ℤ}`, with
  `Real.arithProgression_def`, `Real.mem_arithProgression_iff`, `Real.self_mem_arithProgression`,
  `Real.arithProgression_neg_step`, and `Real.mem_arithProgression_iff_exists_int_div`.
- `Real.CoversIntSet`, `Real.CoversConsecutiveInts`, `Real.CoversAllInts`: integer-covering
  predicates for families of real arithmetic progressions, with `_def`, `_iff`, `_congr`, and
  implication bridges.
- `Real.recipSubsetFractSet`, `Real.recipSubsetFractSetOn`: finite sets of fractional parts of
  subset sums of reciprocals `1 / β i`, with membership, finiteness, zero-membership, `[0, 1)`
  containment, and subtype transfer lemmas.
- `Real.coversAllInts_of_coversConsecutiveInts_of_ne_zero`,
  `Real.coversAllInts_of_coversConsecutiveInts`: Sun's covering theorem for `Fintype`-indexed
  families with nonzero and positive steps respectively.
- `Real.coversAllInts_on_of_coversConsecutiveInts_of_ne_zero`,
  `Real.coversAllInts_on_of_coversConsecutiveInts`: `Finset`-indexed form of Sun's covering theorem.
- `Real.lt_ncard_recipSubsetFractSetOn_of_coversConsecutive_of_not_mem`: contrapositive lower bound
  on the number of distinct fractional parts of reciprocal subset sums.
- `Real.coversAllInts_evenOdd`, `Real.ncard_recipSubsetFractSet_evenOdd`,
  `Real.coversConsecutiveInts_even`, `Real.ncard_recipSubsetFractSet_even`,
  `Real.not_coversAllInts_even`: positive non-vacuity and sharpness witnesses.
-/

@[expose] public section

namespace Real

/-! ### Real arithmetic progressions -/

/-- The real arithmetic progression `{α + β q | q ∈ ℤ}` with base point `α` and step `β`. -/
def arithProgression (α β : ℝ) : Set ℝ :=
  {x : ℝ | ∃ q : ℤ, x = α + β * (q : ℝ)}

lemma arithProgression_def (α β : ℝ) :
    arithProgression α β = {x : ℝ | ∃ q : ℤ, x = α + β * (q : ℝ)} :=
  rfl

@[simp, grind =]
lemma mem_arithProgression_iff {α β x : ℝ} :
    x ∈ arithProgression α β ↔ ∃ q : ℤ, x = α + β * (q : ℝ) :=
  Iff.rfl

/-- The base point `α` always lies in the real arithmetic progression `arithProgression α β`. -/
lemma self_mem_arithProgression (α β : ℝ) : α ∈ arithProgression α β :=
  ⟨0, by simp⟩

/-- Negating the step `β` leaves the real arithmetic progression `{α + β q | q ∈ ℤ}` unchanged. -/
lemma arithProgression_neg_step (α β : ℝ) :
    arithProgression α (-β) = arithProgression α β := by
  ext x
  simp only [mem_arithProgression_iff]
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨-q, by push_cast; ring⟩
  · rintro ⟨q, rfl⟩
    exact ⟨-q, by push_cast; ring⟩

/-- For a nonzero step `β ≠ 0`, a real number `x` lies in `arithProgression α β` if and only if
`(x - α) / β` is an integer. -/
lemma mem_arithProgression_iff_exists_int_div {α β x : ℝ} (hβ : β ≠ 0) :
    x ∈ arithProgression α β ↔ ∃ q : ℤ, (x - α) / β = (q : ℝ) := by
  simp only [mem_arithProgression_iff]
  refine exists_congr fun q ↦ ?_
  rw [div_eq_iff hβ]
  constructor <;> intro h <;> linarith

/-! ### Integer covering predicates -/

section CoveringPredicates

variable {ι ι' : Type*}

/-- A family of real arithmetic progressions `{(α i) + (β i) ℤ}_{i ∈ ι}` covers a set of integers
`S : Set ℤ` if every `z ∈ S` lies in `⋃ i, arithProgression (α i) (β i)`. -/
def CoversIntSet (α β : ι → ℝ) (S : Set ℤ) : Prop :=
  ∀ z ∈ S, (z : ℝ) ∈ ⋃ i, arithProgression (α i) (β i)

lemma coversIntSet_def (α β : ι → ℝ) (S : Set ℤ) :
    CoversIntSet α β S ↔ ∀ z ∈ S, (z : ℝ) ∈ ⋃ i, arithProgression (α i) (β i) :=
  Iff.rfl

@[simp, grind =]
lemma coversIntSet_iff {α β : ι → ℝ} {S : Set ℤ} :
    CoversIntSet α β S ↔ ∀ z ∈ S, ∃ i, ∃ q : ℤ, (z : ℝ) = α i + β i * (q : ℝ) := by
  simp [CoversIntSet]

lemma coversIntSet_congr {α β : ι → ℝ} {S : Set ℤ} (e : ι' ≃ ι) :
    CoversIntSet (α ∘ e) (β ∘ e) S ↔ CoversIntSet α β S := by
  simp only [coversIntSet_iff, Function.comp_apply]
  exact forall₂_congr fun _ _ ↦ Equiv.exists_congr e fun _ ↦ Iff.rfl

/-- A family of real arithmetic progressions `{(α i) + (β i) ℤ}_{i ∈ ι}` covers `m` consecutive
integers starting at `n₀` if `(n₀ + j : ℝ)` lies in `⋃ i, arithProgression (α i) (β i)` for all
`0 ≤ j < m`. -/
def CoversConsecutiveInts (α β : ι → ℝ) (n₀ : ℤ) (m : ℕ) : Prop :=
  ∀ j : ℕ, j < m → ((n₀ + j : ℤ) : ℝ) ∈ ⋃ i, arithProgression (α i) (β i)

lemma coversConsecutiveInts_def (α β : ι → ℝ) (n₀ : ℤ) (m : ℕ) :
    CoversConsecutiveInts α β n₀ m ↔
      ∀ j : ℕ, j < m → ((n₀ + j : ℤ) : ℝ) ∈ ⋃ i, arithProgression (α i) (β i) :=
  Iff.rfl

@[simp, grind =]
lemma coversConsecutiveInts_iff {α β : ι → ℝ} {n₀ : ℤ} {m : ℕ} :
    CoversConsecutiveInts α β n₀ m ↔
      ∀ j : ℕ, j < m → ∃ i, ∃ q : ℤ, (n₀ : ℝ) + (j : ℝ) = α i + β i * (q : ℝ) := by
  simp [CoversConsecutiveInts]

lemma coversConsecutiveInts_congr {α β : ι → ℝ} {n₀ : ℤ} {m : ℕ} (e : ι' ≃ ι) :
    CoversConsecutiveInts (α ∘ e) (β ∘ e) n₀ m ↔ CoversConsecutiveInts α β n₀ m := by
  simp only [coversConsecutiveInts_iff, Function.comp_apply]
  exact forall₂_congr fun _ _ ↦ Equiv.exists_congr e fun _ ↦ Iff.rfl

/-- A family of real arithmetic progressions `{(α i) + (β i) ℤ}_{i ∈ ι}` covers all integers if
every `z : ℤ` lies in `⋃ i, arithProgression (α i) (β i)`. -/
def CoversAllInts (α β : ι → ℝ) : Prop :=
  ∀ z : ℤ, (z : ℝ) ∈ ⋃ i, arithProgression (α i) (β i)

lemma coversAllInts_def (α β : ι → ℝ) :
    CoversAllInts α β ↔ ∀ z : ℤ, (z : ℝ) ∈ ⋃ i, arithProgression (α i) (β i) :=
  Iff.rfl

@[simp, grind =]
lemma coversAllInts_iff {α β : ι → ℝ} :
    CoversAllInts α β ↔ ∀ z : ℤ, ∃ i, ∃ q : ℤ, (z : ℝ) = α i + β i * (q : ℝ) := by
  simp [CoversAllInts]

lemma coversAllInts_iff_coversIntSet_univ {α β : ι → ℝ} :
    CoversAllInts α β ↔ CoversIntSet α β Set.univ := by
  simp [CoversAllInts, CoversIntSet]

lemma coversConsecutiveInts_of_coversAllInts {α β : ι → ℝ} (h : CoversAllInts α β)
    (n₀ : ℤ) (m : ℕ) : CoversConsecutiveInts α β n₀ m :=
  fun j _ ↦ h (n₀ + j)

lemma coversAllInts_congr {α β : ι → ℝ} (e : ι' ≃ ι) :
    CoversAllInts (α ∘ e) (β ∘ e) ↔ CoversAllInts α β := by
  simp only [coversAllInts_iff, Function.comp_apply]
  exact forall_congr' fun _ ↦ Equiv.exists_congr e fun _ ↦ Iff.rfl

end CoveringPredicates

/-! ### Fractional parts of reciprocal subset sums -/

/-- The set of fractional parts `{Int.fract (∑ i ∈ I, 1 / β i) | I ⊆ s}` over subsets `I` of a
finset `s : Finset ι`. -/
noncomputable def recipSubsetFractSetOn {ι : Type*} (s : Finset ι) (β : ι → ℝ) : Set ℝ :=
  (fun I : Finset ι ↦ Int.fract (∑ i ∈ I, (1 : ℝ) / β i)) '' (s.powerset : Set (Finset ι))

lemma recipSubsetFractSetOn_def {ι : Type*} (s : Finset ι) (β : ι → ℝ) :
    recipSubsetFractSetOn s β =
      (fun I : Finset ι ↦ Int.fract (∑ i ∈ I, (1 : ℝ) / β i)) '' (s.powerset : Set (Finset ι)) :=
  rfl

@[simp, grind =]
lemma mem_recipSubsetFractSetOn {ι : Type*} {s : Finset ι} {β : ι → ℝ} {x : ℝ} :
    x ∈ recipSubsetFractSetOn s β ↔ ∃ I ⊆ s, Int.fract (∑ i ∈ I, (β i)⁻¹) = x := by
  simp [recipSubsetFractSetOn]

/-- For every finset `s : Finset ι`, `recipSubsetFractSetOn s β` is finite. -/
lemma finite_recipSubsetFractSetOn {ι : Type*} (s : Finset ι) (β : ι → ℝ) :
    (recipSubsetFractSetOn s β).Finite :=
  s.powerset.finite_toSet.image _

/-- Zero always belongs to `recipSubsetFractSetOn s β`, attained by the empty subset `I = ∅`. -/
lemma zero_mem_recipSubsetFractSetOn {ι : Type*} (s : Finset ι) (β : ι → ℝ) :
    (0 : ℝ) ∈ recipSubsetFractSetOn s β :=
  mem_recipSubsetFractSetOn.mpr ⟨∅, Finset.empty_subset s, by simp⟩

/-- Every element of `recipSubsetFractSetOn s β` lies in `[0, 1)`. -/
lemma recipSubsetFractSetOn_subset_Ico {ι : Type*} (s : Finset ι) (β : ι → ℝ) :
    recipSubsetFractSetOn s β ⊆ Set.Ico (0 : ℝ) 1 := by
  rintro x hx
  obtain ⟨I, _, rfl⟩ := mem_recipSubsetFractSetOn.mp hx
  exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩

/-- The set of fractional parts `{Int.fract (∑ i ∈ I, 1 / β i) | I : Finset ι}` for a `Fintype`
index set `ι`. -/
noncomputable def recipSubsetFractSet {ι : Type*} [Fintype ι] (β : ι → ℝ) : Set ℝ :=
  recipSubsetFractSetOn Finset.univ β

lemma recipSubsetFractSet_def {ι : Type*} [Fintype ι] (β : ι → ℝ) :
    recipSubsetFractSet β =
      (fun I : Finset ι ↦ Int.fract (∑ i ∈ I, (1 : ℝ) / β i)) '' Set.univ := by
  simp [recipSubsetFractSet, recipSubsetFractSetOn]

@[simp, grind =]
lemma mem_recipSubsetFractSet {ι : Type*} [Fintype ι] {β : ι → ℝ} {x : ℝ} :
    x ∈ recipSubsetFractSet β ↔ ∃ I : Finset ι, Int.fract (∑ i ∈ I, (β i)⁻¹) = x := by
  simp [recipSubsetFractSet]

/-- For every `Fintype ι`, `recipSubsetFractSet β` is finite. -/
lemma finite_recipSubsetFractSet {ι : Type*} [Fintype ι] (β : ι → ℝ) :
    (recipSubsetFractSet β).Finite :=
  finite_recipSubsetFractSetOn Finset.univ β

/-- Zero always belongs to `recipSubsetFractSet β`, attained by the empty subset `I = ∅`. -/
lemma zero_mem_recipSubsetFractSet {ι : Type*} [Fintype ι] (β : ι → ℝ) :
    (0 : ℝ) ∈ recipSubsetFractSet β :=
  zero_mem_recipSubsetFractSetOn Finset.univ β

/-- Every element of `recipSubsetFractSet β` lies in `[0, 1)`. -/
lemma recipSubsetFractSet_subset_Ico {ι : Type*} [Fintype ι] (β : ι → ℝ) :
    recipSubsetFractSet β ⊆ Set.Ico (0 : ℝ) 1 :=
  recipSubsetFractSetOn_subset_Ico Finset.univ β

/-- Restricting `β` to the subtype `s` recovers `recipSubsetFractSetOn s β`. -/
lemma recipSubsetFractSetOn_eq_recipSubsetFractSet_subtype {ι : Type*}
    (s : Finset ι) (β : ι → ℝ) :
    recipSubsetFractSetOn s β = recipSubsetFractSet (fun i : s ↦ β i) := by
  ext x
  simp only [mem_recipSubsetFractSetOn, mem_recipSubsetFractSet]
  constructor
  · rintro ⟨I, hIs, rfl⟩
    refine ⟨I.attach.map
      ⟨fun i ↦ ⟨i.1, hIs i.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩, ?_⟩
    congr 1
    rw [Finset.sum_map]
    exact Finset.sum_attach I (fun i ↦ (β i)⁻¹)
  · rintro ⟨J, rfl⟩
    refine ⟨J.map ⟨Subtype.val, Subtype.val_injective⟩, ?_, by simp⟩
    intro i hi
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.mp hi
    exact j.2

/-! ### Exponential product and Vandermonde argument -/

private noncomputable def unitExp (θ : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * θ)

private lemma unitExp_ne_zero (θ : ℝ) : unitExp θ ≠ 0 :=
  Complex.exp_ne_zero _

private lemma unitExp_add (θ₁ θ₂ : ℝ) : unitExp (θ₁ + θ₂) = unitExp θ₁ * unitExp θ₂ := by
  simp only [unitExp, Complex.ofReal_add, mul_add, Complex.exp_add]

private lemma prod_unitExp {ι : Type*} (I : Finset ι) (g : ι → ℝ) :
    ∏ i ∈ I, unitExp (g i) = unitExp (∑ i ∈ I, g i) := by
  simp only [unitExp, ← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]

private lemma unitExp_add_int (θ : ℝ) (k : ℤ) : unitExp (θ + k) = unitExp θ := by
  simp only [unitExp]
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨k, by push_cast; ring⟩

private lemma unitExp_fract (x : ℝ) : unitExp (Int.fract x) = unitExp x := by
  conv_rhs => rw [← Int.fract_add_floor x]
  exact (unitExp_add_int (Int.fract x) ⌊x⌋).symm

private lemma unitExp_mul_int (x : ℝ) (z : ℤ) :
    unitExp (x * z) = (unitExp (Int.fract x)) ^ z := by
  rw [unitExp_fract x]
  simp only [unitExp]
  rw [← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma unitExp_eq_one_iff (θ : ℝ) : unitExp θ = 1 ↔ ∃ q : ℤ, θ = q := by
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  simp only [unitExp]
  rw [← Complex.exp_zero, Complex.exp_eq_exp_iff_exists_int]
  refine exists_congr fun q ↦ ?_
  rw [zero_add, mul_comm (q : ℂ), mul_right_inj' hpi]
  exact_mod_cast Iff.rfl

private lemma injOn_unitExp_Ico : Set.InjOn unitExp (Set.Ico (0 : ℝ) 1) := by
  have hpi : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  intro θ₁ hθ₁ θ₂ hθ₂ h
  simp only [unitExp] at h
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  have hmul : (2 : ℂ) * Real.pi * Complex.I * θ₁ =
      (2 : ℂ) * Real.pi * Complex.I * (θ₂ + k) := by
    rw [hk]
    ring
  have hθc : (θ₁ : ℂ) = (θ₂ : ℂ) + (k : ℂ) := mul_left_cancel₀ hpi hmul
  have hθ : θ₁ = θ₂ + k := by exact_mod_cast hθc
  have hk_gt : (-1 : ℝ) < (k : ℝ) := by linarith [hθ₁.1, hθ₂.2]
  have hk_lt : (k : ℝ) < (1 : ℝ) := by linarith [hθ₁.2, hθ₂.1]
  have hk0 : k = 0 := by
    have h1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have h2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  subst hk0
  simpa using hθ

private lemma coeff_eq_zero_of_vandermonde_vanish {m : ℕ} {ζ c : Fin m → ℂ}
    (hζ : Function.Injective ζ)
    (hsum : ∀ j : Fin m, ∑ k : Fin m, c k * (ζ k) ^ (j : ℕ) = 0) :
    ∀ k : Fin m, c k = 0 := by
  have hc : c = 0 := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hζ hsum
  intro k
  exact congrFun hc k

private noncomputable def coverExpProd {ι : Type*} [Fintype ι] (α β : ι → ℝ) (x : ℝ) : ℂ :=
  ∏ i : ι, (unitExp ((x - α i) / β i) - 1)

private lemma coverExpProd_eq_zero_iff {ι : Type*} [Fintype ι] {α β : ι → ℝ}
    (hβ : ∀ i, β i ≠ 0) (x : ℝ) :
    coverExpProd α β x = 0 ↔ x ∈ ⋃ i, arithProgression (α i) (β i) := by
  simp only [coverExpProd, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and, sub_eq_zero,
    unitExp_eq_one_iff, Set.mem_iUnion]
  exact exists_congr fun i ↦ (mem_arithProgression_iff_exists_int_div (hβ i)).symm

private lemma coverExpProd_int_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α β : ι → ℝ) (z : ℤ) :
    coverExpProd α β (z : ℝ) =
      ∑ I : Finset ι,
        (unitExp (∑ i ∈ I, -(α i / β i)) * (-1 : ℂ) ^ (Finset.univ \ I).card) *
          (unitExp (Int.fract (∑ i ∈ I, (1 : ℝ) / β i))) ^ z := by
  have hsub : ∀ i : ι,
      unitExp (((z : ℝ) - α i) / β i) - 1 = unitExp (((z : ℝ) - α i) / β i) + (-1 : ℂ) :=
    fun _ ↦ sub_eq_add_neg _ _
  simp only [coverExpProd, hsub, Finset.prod_add, Finset.powerset_univ]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [Finset.prod_const, prod_unitExp]
  have hsum :
      ∑ i ∈ I, ((z : ℝ) - α i) / β i =
        (∑ i ∈ I, -(α i / β i)) + (∑ i ∈ I, (1 : ℝ) / β i) * (z : ℝ) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, unitExp_add, unitExp_mul_int]
  ring

/-! ### Sun's covering theorem -/

/-- Z.-W. Sun's covering theorem for finite families of real arithmetic progressions with nonzero
steps: if `{(α i) + (β i) ℤ}_{i ∈ ι}` covers `(recipSubsetFractSet β).ncard` consecutive integers,
then it covers every integer. -/
theorem coversAllInts_of_coversConsecutiveInts_of_ne_zero {ι : Type*} [Fintype ι]
    {α β : ι → ℝ} {n₀ : ℤ} (hβ : ∀ i, β i ≠ 0)
    (hcov : CoversConsecutiveInts α β n₀ (recipSubsetFractSet β).ncard) :
    CoversAllInts α β := by
  classical
  let φ : Finset ι → ℝ := fun I ↦ Int.fract (∑ i ∈ I, (1 : ℝ) / β i)
  let T : Finset ℝ := Finset.univ.image φ
  have hT_coe : (T : Set ℝ) = recipSubsetFractSet β := by
    ext x
    simp [T, φ, recipSubsetFractSet_def]
  have hm : (recipSubsetFractSet β).ncard = T.card := by
    rw [← hT_coe, Set.ncard_coe_finset]
  let e : Fin T.card ≃ T := T.equivFin.symm
  let θ : Fin T.card → ℝ := fun k ↦ (e k : ℝ)
  let ζ : Fin T.card → ℂ := fun k ↦ unitExp (θ k)
  let w : Finset ι → ℂ := fun I ↦
    unitExp (∑ i ∈ I, -(α i / β i)) * (-1 : ℂ) ^ (Finset.univ \ I).card
  let c : Fin T.card → ℂ := fun k ↦
    ∑ I ∈ Finset.univ.filter (fun I ↦ φ I = θ k), w I
  have hζ_inj : Function.Injective ζ := by
    intro k₁ k₂ hk
    have hθ₁ : θ k₁ ∈ Set.Ico (0 : ℝ) 1 :=
      recipSubsetFractSet_subset_Ico β (hT_coe ▸ (e k₁).2)
    have hθ₂ : θ k₂ ∈ Set.Ico (0 : ℝ) 1 :=
      recipSubsetFractSet_subset_Ico β (hT_coe ▸ (e k₂).2)
    exact e.injective (Subtype.ext (injOn_unitExp_Ico hθ₁ hθ₂ hk))
  have hexp : ∀ z : ℤ, coverExpProd α β (z : ℝ) = ∑ k : Fin T.card, c k * (ζ k) ^ z := by
    intro z
    rw [coverExpProd_int_eq_sum]
    change ∑ I ∈ Finset.univ, w I * (unitExp (φ I)) ^ z = _
    rw [← Finset.sum_fiberwise_of_maps_to (g := φ) (t := T)
      (fun I _ ↦ Finset.mem_image_of_mem φ (Finset.mem_univ I))]
    have hfib : ∀ t ∈ T,
        ∑ I ∈ Finset.univ.filter (fun I ↦ φ I = t), w I * (unitExp (φ I)) ^ z =
          (∑ I ∈ Finset.univ.filter (fun I ↦ φ I = t), w I) * (unitExp t) ^ z := by
      intro t _
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun I hI ↦ ?_
      rw [(Finset.mem_filter.mp hI).2]
    rw [Finset.sum_congr rfl hfib, ← Finset.sum_coe_sort T]
    exact (Fintype.sum_equiv e _ _ fun k ↦ rfl).symm
  have hv_sum : ∀ j : Fin T.card,
      ∑ k : Fin T.card, (c k * (ζ k) ^ n₀) * (ζ k) ^ (j : ℕ) = 0 := by
    intro j
    have hj : ((n₀ + (j : ℕ) : ℤ) : ℝ) ∈ ⋃ i, arithProgression (α i) (β i) :=
      hcov j.val (hm.symm ▸ j.isLt)
    have hzero : coverExpProd α β ((n₀ + (j : ℕ) : ℤ) : ℝ) = 0 :=
      (coverExpProd_eq_zero_iff hβ _).mpr hj
    rw [hexp] at hzero
    rw [← hzero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, ← zpow_natCast (ζ k) (j : ℕ), ← zpow_add₀ (unitExp_ne_zero (θ k))]
  have hv_zero := coeff_eq_zero_of_vandermonde_vanish hζ_inj hv_sum
  have hc_zero : ∀ k : Fin T.card, c k = 0 := by
    intro k
    have hmul : c k * (ζ k) ^ n₀ = 0 := hv_zero k
    exact (mul_eq_zero.mp hmul).resolve_right (zpow_ne_zero n₀ (unitExp_ne_zero (θ k)))
  intro z
  rw [← coverExpProd_eq_zero_iff hβ, hexp z]
  simp [hc_zero]

/-- Z.-W. Sun's covering theorem for finite families of real arithmetic progressions with positive
steps: if `{(α i) + (β i) ℤ}_{i ∈ ι}` covers `(recipSubsetFractSet β).ncard` consecutive integers,
then it covers every integer. -/
theorem coversAllInts_of_coversConsecutiveInts {ι : Type*} [Fintype ι]
    {α β : ι → ℝ} {n₀ : ℤ} (hβ : ∀ i, 0 < β i)
    (hcov : CoversConsecutiveInts α β n₀ (recipSubsetFractSet β).ncard) :
    CoversAllInts α β :=
  coversAllInts_of_coversConsecutiveInts_of_ne_zero (fun i ↦ (hβ i).ne') hcov

/-- `Finset`-indexed form of Sun's covering theorem for nonzero steps: if the progressions indexed
by `s : Finset ι` with `β i ≠ 0` cover `(recipSubsetFractSetOn s β).ncard` consecutive integers,
then they cover every integer. -/
theorem coversAllInts_on_of_coversConsecutiveInts_of_ne_zero {ι : Type*} {s : Finset ι}
    {α β : ι → ℝ} {n₀ : ℤ} (hβ : ∀ i ∈ s, β i ≠ 0)
    (hcov : ∀ j : ℕ, j < (recipSubsetFractSetOn s β).ncard →
      ((n₀ + j : ℤ) : ℝ) ∈ ⋃ i ∈ s, arithProgression (α i) (β i)) :
    ∀ z : ℤ, (z : ℝ) ∈ ⋃ i ∈ s, arithProgression (α i) (β i) := by
  have hcov' : CoversConsecutiveInts (fun i : s ↦ α i) (fun i : s ↦ β i) n₀
      (recipSubsetFractSet (fun i : s ↦ β i)).ncard := by
    rw [← recipSubsetFractSetOn_eq_recipSubsetFractSet_subtype s β]
    intro j hj
    simpa only [Set.mem_iUnion, Subtype.exists] using hcov j hj
  have hall := coversAllInts_of_coversConsecutiveInts_of_ne_zero
    (fun i : s ↦ hβ i.1 i.2) hcov'
  intro z
  simpa only [Set.mem_iUnion, Subtype.exists] using hall z

/-- `Finset`-indexed form of Sun's covering theorem for positive steps: if the progressions indexed
by `s : Finset ι` with `0 < β i` cover `(recipSubsetFractSetOn s β).ncard` consecutive integers,
then they cover every integer. -/
theorem coversAllInts_on_of_coversConsecutiveInts {ι : Type*} {s : Finset ι}
    {α β : ι → ℝ} {n₀ : ℤ} (hβ : ∀ i ∈ s, 0 < β i)
    (hcov : ∀ j : ℕ, j < (recipSubsetFractSetOn s β).ncard →
      ((n₀ + j : ℤ) : ℝ) ∈ ⋃ i ∈ s, arithProgression (α i) (β i)) :
    ∀ z : ℤ, (z : ℝ) ∈ ⋃ i ∈ s, arithProgression (α i) (β i) :=
  coversAllInts_on_of_coversConsecutiveInts_of_ne_zero (fun i hi ↦ (hβ i hi).ne') hcov

/-- Contrapositive lower bound from Sun's covering theorem: if a finite family of real arithmetic
progressions with positive steps covers `m` consecutive integers starting at `n₀` while omitting
some integer `z₀`, then the set of fractional parts of reciprocal subset sums has cardinality
strictly greater than `m`. -/
theorem lt_ncard_recipSubsetFractSetOn_of_coversConsecutive_of_not_mem {ι : Type*} {s : Finset ι}
    {α β : ι → ℝ} {n₀ z₀ : ℤ} {m : ℕ} (hβ : ∀ i ∈ s, 0 < β i)
    (hcov : ∀ j : ℕ, j < m → ((n₀ + j : ℤ) : ℝ) ∈ ⋃ i ∈ s, arithProgression (α i) (β i))
    (hnot : (z₀ : ℝ) ∉ ⋃ i ∈ s, arithProgression (α i) (β i)) :
    m < (recipSubsetFractSetOn s β).ncard := by
  by_contra hle
  push Not at hle
  exact hnot (coversAllInts_on_of_coversConsecutiveInts hβ
    (fun j hj ↦ hcov j (lt_of_lt_of_le hj hle)) z₀)

/-! ### Non-vacuity and sharpness witnesses -/

private lemma ncard_recipSubsetFractSet_of_eq_two {ι : Type*} [Fintype ι] [Nonempty ι]
    {β : ι → ℝ} (hβ : ∀ i, β i = 2) (hcard : Fintype.card ι ≤ 2) :
    (recipSubsetFractSet β).ncard = 2 := by
  have hset : recipSubsetFractSet β = {0, (1 / 2 : ℝ)} := by
    ext x
    simp only [mem_recipSubsetFractSet, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨I, rfl⟩
      have hI : I.card ≤ 2 := (Finset.card_le_univ I).trans hcard
      have hsum : ∑ i ∈ I, (β i)⁻¹ = (I.card : ℝ) * (2 : ℝ)⁻¹ := by
        have hconst : ∀ i ∈ I, (β i)⁻¹ = (2 : ℝ)⁻¹ := fun i _ ↦ by rw [hβ i]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
      rw [hsum]
      interval_cases h : I.card
      · left; simp
      · right
        rw [Nat.cast_one, one_mul, ← one_div]
        exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
      · left
        have h1 : ((2 : ℕ) : ℝ) * (2 : ℝ)⁻¹ = 1 := by norm_num
        rw [h1]
        exact Int.fract_one
    · rintro (rfl | rfl)
      · exact ⟨∅, by simp⟩
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        refine ⟨{i₀}, ?_⟩
        simp only [Finset.sum_singleton, hβ i₀, ← one_div]
        exact Int.fract_eq_self.mpr ⟨by norm_num, by norm_num⟩
  rw [hset, Set.ncard_pair (by norm_num)]

/-- Non-vacuity witness: the two-progression family `{2ℤ, 1 + 2ℤ}` covers all integers. -/
theorem coversAllInts_evenOdd :
    CoversAllInts (![0, 1] : Fin 2 → ℝ) (![2, 2] : Fin 2 → ℝ) := by
  rw [coversAllInts_iff]
  intro z
  rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨0, k, by push_cast; ring⟩
  · exact ⟨1, k, by push_cast; ring⟩

/-- For the two-progression family with steps `![2, 2]`, the reciprocal subset fractional-part set
is `{0, 1 / 2}` and has cardinality `2`. -/
theorem ncard_recipSubsetFractSet_evenOdd :
    (recipSubsetFractSet (![2, 2] : Fin 2 → ℝ)).ncard = 2 :=
  ncard_recipSubsetFractSet_of_eq_two (fun i ↦ by fin_cases i <;> rfl) (by simp)

/-- Sharpness witness (covered prefix): the single progression `{2ℤ}` covers `1` consecutive integer
starting at `0`. -/
theorem coversConsecutiveInts_even :
    CoversConsecutiveInts (![0] : Fin 1 → ℝ) (![2] : Fin 1 → ℝ) 0 1 := by
  rw [coversConsecutiveInts_iff]
  intro j hj
  interval_cases j
  exact ⟨0, 0, by simp⟩

/-- Sharpness witness (threshold cardinality): for step `![2]`, the reciprocal subset
fractional-part set is `{0, 1 / 2}` and has cardinality `2`. -/
theorem ncard_recipSubsetFractSet_even :
    (recipSubsetFractSet (![2] : Fin 1 → ℝ)).ncard = 2 :=
  ncard_recipSubsetFractSet_of_eq_two (fun i ↦ by obtain rfl := Fin.eq_zero i; rfl) (by simp)

/-- Sharpness negative witness: the single progression `{2ℤ}` does not cover all integers (omitting
`1`), showing that covering `(recipSubsetFractSet β).ncard - 1 = 1` consecutive integer is
insufficient in Sun's covering theorem. -/
theorem not_coversAllInts_even :
    ¬ CoversAllInts (![0] : Fin 1 → ℝ) (![2] : Fin 1 → ℝ) := by
  rw [coversAllInts_iff]
  push Not
  refine ⟨1, fun i q h ↦ ?_⟩
  obtain rfl := Fin.eq_zero i
  simp only [Matrix.cons_val_zero, zero_add] at h
  have hq : (1 : ℤ) = 2 * q := by exact_mod_cast h
  omega

end Real
