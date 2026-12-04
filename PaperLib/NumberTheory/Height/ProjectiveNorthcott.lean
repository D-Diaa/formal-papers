/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.Height.Northcott

/-!
# Coordinate Ratio Bounds, Northcott Finiteness, and Unit-Tuple Projective Heights

This module develops explicit coordinate-ratio height bounds, normalized affine representatives,
Northcott finiteness theorems, and number-field place and unit reductions for the projective
multiplicative and logarithmic heights `Projectivization.mulHeight` and
`Projectivization.logHeight` on finite-dimensional coordinate projective spaces
`Projectivization K (ι → K)`.

Over any field `K` equipped with admissible absolute values (`Height.AdmissibleAbsValues K`) and
any finite coordinate index type `ι`, dividing one homogeneous coordinate of a nonzero tuple by
another yields an affine ratio whose scalar height `Height.mulHeight₁` (respectively
`Height.logHeight₁`) is bounded above by the projective height of the corresponding point. Choosing
a nonzero coordinate normalizes any projective point to a representative tuple with unit entry `1`
whose remaining coordinates all have scalar height bounded by the projective height. Together with
the `Northcott` instances on `Projectivization.mulHeight` and `Projectivization.logHeight`, this
yields explicit sublevel-set finiteness and minimum-attainment theorems on projective spaces, as
well as specialized number-field place decompositions and a purely archimedean product formula for
projective points represented by tuples of algebraic units `(𝓞 K)ˣ`.

## Main declarations

* `Projectivization.mulHeight₁_div_le_mulHeight`, `Projectivization.logHeight₁_div_le_logHeight`,
  `Projectivization.mulHeight₁_rep_div_le_mulHeight`,
  `Projectivization.logHeight₁_rep_div_le_logHeight`: coordinate-ratio scalar height bounds in
  terms of projective multiplicative and logarithmic heights.
* `Projectivization.exists_rep_apply_eq_one_and_mulHeight₁_le`,
  `Projectivization.exists_rep_apply_eq_one_and_logHeight₁_le`: existence of a representative
  normalized to `1` at a coordinate with all coordinate heights bounded by the projective height.
* `Projectivization.finite_setOf_mulHeight_le`, `Projectivization.finite_setOf_logHeight_le`,
  `Projectivization.exists_min_mulHeight`, `Projectivization.exists_min_logHeight`: Northcott
  sublevel-set finiteness and minimal-height point existence on `Projectivization K (ι → K)`.
* `NumberField.finite_projectivization_mulHeight_le`,
  `NumberField.finite_projectivization_logHeight_le`,
  `NumberField.finite_projectivization_fin_mulHeight_le`,
  `NumberField.finite_projectivization_fin_logHeight_le`: unconditional Northcott finiteness for
  projective spaces over number fields.
* `NumberField.projectivization_mulHeight_eq`, `NumberField.projectivization_logHeight_eq`,
  `NumberField.FinitePlace.apply_unit_eq_one`, `NumberField.units_coe_tuple_ne_zero`,
  `NumberField.mulHeight_units_eq_prod_infinitePlace`,
  `NumberField.projectivization_mulHeight_units_eq_prod_infinitePlace`,
  `NumberField.projectivization_logHeight_units_eq_sum_infinitePlace`: place expansion of
  projective height over number fields and reduction to archimedean places for unit coordinates.
* `Projectivization.mulHeight_mk_one_one_rat`,
  `Projectivization.setOf_mulHeight_lt_one_eq_empty_rat`,
  `Projectivization.nonempty_and_finite_setOf_mulHeight_le_two_rat`: concrete witnesses and
  lower-bound sharpness on `Projectivization ℚ (Fin 2 → ℚ)`.
-/

public section

/-! ### Part 1: Coordinate ratio height bounds and normalized representatives -/

namespace Projectivization

open Height

section AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]

/-- The scalar multiplicative height of the ratio `x i / x j` of any two homogeneous coordinates of
a nonzero tuple `x : ι → K` is bounded above by the projective multiplicative height of
`Projectivization.mk K x hx`. When `x j = 0`, field division evaluates to `0` and the left-hand
side equals `1 ≤ mulHeight (mk K x hx)`. -/
theorem mulHeight₁_div_le_mulHeight {x : ι → K} (hx : x ≠ 0) (i j : ι) :
    Height.mulHeight₁ (x i / x j) ≤ mulHeight (mk K x hx) := by
  rw [mulHeight_mk]
  exact Height.mulHeight₁_div_le_mulHeight x i j

/-- The scalar logarithmic height of the ratio `x i / x j` of any two homogeneous coordinates of a
nonzero tuple `x : ι → K` is bounded above by the projective logarithmic height of
`Projectivization.mk K x hx`. -/
theorem logHeight₁_div_le_logHeight {x : ι → K} (hx : x ≠ 0) (i j : ι) :
    Height.logHeight₁ (x i / x j) ≤ logHeight (mk K x hx) := by
  rw [logHeight_mk]
  exact Height.logHeight₁_div_le_logHeight x i j

/-- For any projective point `P : Projectivization K (ι → K)` and indices `i j : ι`, the scalar
multiplicative height of `P.rep i / P.rep j` is at most `P.mulHeight`. -/
theorem mulHeight₁_rep_div_le_mulHeight (P : Projectivization K (ι → K)) (i j : ι) :
    Height.mulHeight₁ (P.rep i / P.rep j) ≤ P.mulHeight := by
  simpa only [P.mk_rep] using mulHeight₁_div_le_mulHeight P.rep_ne_zero i j

/-- For any projective point `P : Projectivization K (ι → K)` and indices `i j : ι`, the scalar
logarithmic height of `P.rep i / P.rep j` is at most `P.logHeight`. -/
theorem logHeight₁_rep_div_le_logHeight (P : Projectivization K (ι → K)) (i j : ι) :
    Height.logHeight₁ (P.rep i / P.rep j) ≤ P.logHeight := by
  simpa only [P.mk_rep] using logHeight₁_div_le_logHeight P.rep_ne_zero i j

/-- Every point `P : Projectivization K (ι → K)` admits a nonzero representative tuple `y : ι → K`
normalized to `y i₀ = 1` at some coordinate `i₀ : ι` such that `mk K y hy = P` and every coordinate
satisfies `Height.mulHeight₁ (y i) ≤ P.mulHeight`. -/
theorem exists_rep_apply_eq_one_and_mulHeight₁_le (P : Projectivization K (ι → K)) :
    ∃ (i₀ : ι) (y : ι → K) (hy : y ≠ 0),
      y i₀ = 1 ∧ mk K y hy = P ∧ ∀ i : ι, Height.mulHeight₁ (y i) ≤ P.mulHeight := by
  obtain ⟨y, hy, i₀, hy₁, hratio, hmk⟩ := exists_rep_apply_eq_one P
  refine ⟨i₀, y, hy, hy₁, hmk, fun i ↦ ?_⟩
  rw [hratio i]
  exact mulHeight₁_rep_div_le_mulHeight P i i₀

/-- Every point `P : Projectivization K (ι → K)` admits a nonzero representative tuple `y : ι → K`
normalized to `y i₀ = 1` at some coordinate `i₀ : ι` such that `mk K y hy = P` and every coordinate
satisfies `Height.logHeight₁ (y i) ≤ P.logHeight`. -/
theorem exists_rep_apply_eq_one_and_logHeight₁_le (P : Projectivization K (ι → K)) :
    ∃ (i₀ : ι) (y : ι → K) (hy : y ≠ 0),
      y i₀ = 1 ∧ mk K y hy = P ∧ ∀ i : ι, Height.logHeight₁ (y i) ≤ P.logHeight := by
  obtain ⟨y, hy, i₀, hy₁, hratio, hmk⟩ := exists_rep_apply_eq_one P
  refine ⟨i₀, y, hy, hy₁, hmk, fun i ↦ ?_⟩
  rw [hratio i]
  exact logHeight₁_rep_div_le_logHeight P i i₀

end AdmissibleAbsValues

/-! ### Part 2: Northcott finiteness and minimal-height points on projective space -/

section Northcott

variable {K : Type*} [Field K] [AdmissibleAbsValues K] [Northcott (Height.mulHeight₁ (K := K))]
  {ι : Type*} [Finite ι]

/-- Over any field whose scalar multiplicative height satisfies the Northcott property, the set of
points in `Projectivization K (ι → K)` of multiplicative height at most `B` is finite for every
bound `B : ℝ`. -/
theorem finite_setOf_mulHeight_le (B : ℝ) :
    {P : Projectivization K (ι → K) | P.mulHeight ≤ B}.Finite :=
  Northcott.finite_le B

/-- Over any field whose scalar multiplicative height satisfies the Northcott property, the set of
points in `Projectivization K (ι → K)` of logarithmic height at most `B` is finite for every
bound `B : ℝ`. -/
theorem finite_setOf_logHeight_le (B : ℝ) :
    {P : Projectivization K (ι → K) | P.logHeight ≤ B}.Finite :=
  Northcott.finite_le B

/-- Every nonempty subset of `Projectivization K (ι → K)` contains a point attaining the minimum
multiplicative height on that subset whenever `Height.mulHeight₁` on `K` is Northcott. -/
theorem exists_min_mulHeight {s : Set (Projectivization K (ι → K))} (hs : s.Nonempty) :
    ∃ P ∈ s, ∀ Q ∈ s, P.mulHeight ≤ Q.mulHeight :=
  Northcott.exists_min_image mulHeight s hs

/-- Every nonempty subset of `Projectivization K (ι → K)` contains a point attaining the minimum
logarithmic height on that subset whenever `Height.mulHeight₁` on `K` is Northcott. -/
theorem exists_min_logHeight {s : Set (Projectivization K (ι → K))} (hs : s.Nonempty) :
    ∃ P ∈ s, ∀ Q ∈ s, P.logHeight ≤ Q.logHeight :=
  Northcott.exists_min_image logHeight s hs

end Northcott

end Projectivization

/-! ### Part 3: Number field specializations and unit-coordinate archimedean height formula -/

namespace NumberField

open Height

section ProjectiveNorthcott

variable (K : Type*) [Field K] [NumberField K]

/-- Over any number field `K` and finite index type `ι`, the set of projective points in
`Projectivization K (ι → K)` of multiplicative height at most `C` is finite. -/
theorem finite_projectivization_mulHeight_le {ι : Type*} [Finite ι] (C : ℝ) :
    {P : Projectivization K (ι → K) | Projectivization.mulHeight P ≤ C}.Finite :=
  Projectivization.finite_setOf_mulHeight_le C

/-- Over any number field `K` and finite index type `ι`, the set of projective points in
`Projectivization K (ι → K)` of logarithmic height at most `C` is finite. -/
theorem finite_projectivization_logHeight_le {ι : Type*} [Finite ι] (C : ℝ) :
    {P : Projectivization K (ι → K) | Projectivization.logHeight P ≤ C}.Finite :=
  Projectivization.finite_setOf_logHeight_le C

/-- Over any number field `K` and dimension `n : ℕ`, the set of points in `ℙⁿ(K)`
(`Projectivization K (Fin (n + 1) → K)`) of multiplicative height at most `C` is finite. -/
theorem finite_projectivization_fin_mulHeight_le (n : ℕ) (C : ℝ) :
    {P : Projectivization K (Fin (n + 1) → K) | Projectivization.mulHeight P ≤ C}.Finite :=
  finite_projectivization_mulHeight_le K C

/-- Over any number field `K` and dimension `n : ℕ`, the set of points in `ℙⁿ(K)`
(`Projectivization K (Fin (n + 1) → K)`) of logarithmic height at most `C` is finite. -/
theorem finite_projectivization_fin_logHeight_le (n : ℕ) (C : ℝ) :
    {P : Projectivization K (Fin (n + 1) → K) | Projectivization.logHeight P ≤ C}.Finite :=
  finite_projectivization_logHeight_le K C

/-- Explicit decomposition of the projective multiplicative height of `Projectivization.mk K x hx`
over a number field `K` into the product over infinite places and the finprod over finite places. -/
theorem projectivization_mulHeight_eq {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    Projectivization.mulHeight (Projectivization.mk K x hx) =
      (∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) * ∏ᶠ v : FinitePlace K, ⨆ i, v (x i) := by
  rw [Projectivization.mulHeight_mk, NumberField.mulHeight_eq hx]

/-- Explicit expression for the projective logarithmic height of `Projectivization.mk K x hx` over
a number field `K` as the logarithm of its place product. -/
theorem projectivization_logHeight_eq {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    Projectivization.logHeight (Projectivization.mk K x hx) =
      Real.log ((∏ v : InfinitePlace K, (⨆ i, v (x i)) ^ v.mult) *
        ∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) := by
  rw [Projectivization.logHeight_eq_log_mulHeight, projectivization_mulHeight_eq K hx]

end ProjectiveNorthcott

section UnitCoordinates

/-- Over a nonempty index type `ι`, any tuple of algebraic units `u : ι → (𝓞 K)ˣ` in a field `K`
coerces to a nonzero tuple `ι → K`. -/
theorem units_coe_tuple_ne_zero {K : Type*} [Field K] {ι : Type*} [Nonempty ι] (u : ι → (𝓞 K)ˣ) :
    (fun i ↦ ((u i : 𝓞 K) : K)) ≠ 0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine Function.ne_iff.mpr ⟨i₀, ?_⟩
  rw [Pi.zero_apply]
  exact_mod_cast (u i₀).ne_zero

variable {K : Type*} [Field K] [NumberField K]

/-- Every unit `u : (𝓞 K)ˣ` of the ring of integers of a number field `K` has normalized absolute
value `1` at every finite place `v : FinitePlace K`. -/
theorem FinitePlace.apply_unit_eq_one (v : FinitePlace K) (u : (𝓞 K)ˣ) :
    v ((u : 𝓞 K) : K) = 1 := by
  have hle : v ((u : 𝓞 K) : K) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal (u : 𝓞 K)
  have hinv_le : v (((↑u⁻¹ : 𝓞 K) : K)) ≤ 1 := by
    rw [← FinitePlace.norm_embedding_eq]
    exact FinitePlace.norm_le_one K v.maximalIdeal (↑u⁻¹ : 𝓞 K)
  have hprod : v ((u : 𝓞 K) : K) * v (((↑u⁻¹ : 𝓞 K) : K)) = 1 := by
    rw [← map_mul]
    have hmul : ((u : 𝓞 K) : K) * ((↑u⁻¹ : 𝓞 K) : K) = 1 := by
      exact_mod_cast u.mul_inv
    rw [hmul, map_one]
  have hge : 1 ≤ v ((u : 𝓞 K) : K) := by
    nlinarith [apply_nonneg v ((u : 𝓞 K) : K)]
  exact le_antisymm hle hge

/-- For a tuple of algebraic units `u : ι → (𝓞 K)ˣ` over a nonempty index type `ι`, all
finite-place local factors equal `1`, so `Height.mulHeight` reduces purely to the archimedean
product over `InfinitePlace K`. -/
theorem mulHeight_units_eq_prod_infinitePlace {ι : Type*} [Nonempty ι] (u : ι → (𝓞 K)ˣ) :
    Height.mulHeight (fun i ↦ ((u i : 𝓞 K) : K)) =
      ∏ v : InfinitePlace K, (⨆ i, v ((u i : 𝓞 K) : K)) ^ v.mult := by
  rw [NumberField.mulHeight_eq (units_coe_tuple_ne_zero u)]
  have hfin : (∏ᶠ v : FinitePlace K, ⨆ i, v ((u i : 𝓞 K) : K)) = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun v ↦ ?_
    simp [FinitePlace.apply_unit_eq_one]
  rw [hfin, mul_one]

/-- **Unit-coordinate archimedean height formula**: the projective multiplicative height of a point
in `Projectivization K (ι → K)` represented by a tuple of algebraic units `u : ι → (𝓞 K)ˣ` over a
nonempty finite index type `ι` equals the archimedean product
`∏ v : InfinitePlace K, (⨆ i, v (u i)) ^ v.mult`. -/
theorem projectivization_mulHeight_units_eq_prod_infinitePlace {ι : Type*} [Finite ι] [Nonempty ι]
    (u : ι → (𝓞 K)ˣ) (hu : (fun i ↦ ((u i : 𝓞 K) : K)) ≠ 0) :
    Projectivization.mulHeight (Projectivization.mk K (fun i ↦ ((u i : 𝓞 K) : K)) hu) =
      ∏ v : InfinitePlace K, (⨆ i, v ((u i : 𝓞 K) : K)) ^ v.mult := by
  rw [Projectivization.mulHeight_mk, mulHeight_units_eq_prod_infinitePlace]

/-- Logarithmic counterpart of `projectivization_mulHeight_units_eq_prod_infinitePlace`: the
projective logarithmic height of a unit-coordinate point equals
`∑ v : InfinitePlace K, v.mult * Real.log (⨆ i, v (u i))`. -/
theorem projectivization_logHeight_units_eq_sum_infinitePlace {ι : Type*} [Finite ι] [Nonempty ι]
    (u : ι → (𝓞 K)ˣ) (hu : (fun i ↦ ((u i : 𝓞 K) : K)) ≠ 0) :
    Projectivization.logHeight (Projectivization.mk K (fun i ↦ ((u i : 𝓞 K) : K)) hu) =
      ∑ v : InfinitePlace K, v.mult * Real.log (⨆ i, v ((u i : 𝓞 K) : K)) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [Projectivization.logHeight_eq_log_mulHeight,
    projectivization_mulHeight_units_eq_prod_infinitePlace u hu]
  have hpos (v : InfinitePlace K) : 0 < ⨆ i, v ((u i : 𝓞 K) : K) := by
    have hu₀ : ((u i₀ : 𝓞 K) : K) ≠ 0 := by exact_mod_cast (u i₀).ne_zero
    have hv₀ : 0 < v ((u i₀ : 𝓞 K) : K) := v.pos_iff.mpr hu₀
    exact hv₀.trans_le (Finite.le_ciSup_of_le i₀ le_rfl)
  rw [Real.log_prod fun v _ ↦ pow_ne_zero _ (hpos v).ne']
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Real.log_pow]

end UnitCoordinates

end NumberField

/-! ### Part 4: Concrete non-vacuity and sharpness witnesses over `ℚ` -/

namespace Projectivization

/-- On `Projectivization ℚ (Fin 2 → ℚ)`, the diagonal point `[1 : 1]` attains the minimal
multiplicative height `1`. -/
theorem mulHeight_mk_one_one_rat (h : (![1, 1] : Fin 2 → ℚ) ≠ 0 := by simp) :
    mulHeight (mk ℚ (![1, 1] : Fin 2 → ℚ) h) = 1 := by
  rw [mulHeight_mk]
  have h1 : (![1, 1] : Fin 2 → ℚ) = 1 := by
    ext i
    fin_cases i <;> rfl
  rw [h1, Height.mulHeight_one]

/-- Sharpness of the universal lower bound `1 ≤ P.mulHeight` on `Projectivization ℚ (Fin 2 → ℚ)`:
the strict sublevel set `{P | P.mulHeight < 1}` is empty. -/
theorem setOf_mulHeight_lt_one_eq_empty_rat :
    {P : Projectivization ℚ (Fin 2 → ℚ) | P.mulHeight < 1} = ∅ := by
  ext P
  simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
  exact one_le_mulHeight P

/-- Non-vacuity of Northcott finiteness on `Projectivization ℚ (Fin 2 → ℚ)`: the sublevel set
`{P | P.mulHeight ≤ 2}` is both nonempty (containing `[1 : 1]` and `[1 : 2]`) and finite, with at
least two distinct projective points. -/
theorem nonempty_and_finite_setOf_mulHeight_le_two_rat :
    {P : Projectivization ℚ (Fin 2 → ℚ) | P.mulHeight ≤ 2}.Nonempty ∧
      {P : Projectivization ℚ (Fin 2 → ℚ) | P.mulHeight ≤ 2}.Finite ∧
      ∃ P Q : Projectivization ℚ (Fin 2 → ℚ),
        P ≠ Q ∧ P.mulHeight ≤ 2 ∧ Q.mulHeight ≤ 2 := by
  let P : Projectivization ℚ (Fin 2 → ℚ) := mk ℚ (![1, 1] : Fin 2 → ℚ) (by simp)
  let Q : Projectivization ℚ (Fin 2 → ℚ) := mk ℚ (![1, 2] : Fin 2 → ℚ) (by simp)
  have hP : P.mulHeight ≤ 2 := by
    rw [mulHeight_mk_one_one_rat]
    norm_num
  have hQ : Q.mulHeight ≤ 2 := by
    rw [mulHeight_mk]
    have hdiv : Height.mulHeight (![1, 2] : Fin 2 → ℚ) = Height.mulHeight₁ ((1 : ℚ) / 2) :=
      (Height.mulHeight₁_div_eq_mulHeight (1 : ℚ) 2).symm
    rw [hdiv, Rat.mulHeight₁_eq_max]
    norm_num
  have hPQ : P ≠ Q := by
    intro h
    rw [mk_eq_mk_iff'] at h
    obtain ⟨c, hc⟩ := h
    have hc0 : c = 1 := by simpa using congrFun hc 0
    have hc1 : c * 2 = 1 := by simpa using congrFun hc 1
    linarith
  exact ⟨⟨P, hP⟩, finite_setOf_mulHeight_le 2, P, Q, hPQ, hP, hQ⟩

end Projectivization
