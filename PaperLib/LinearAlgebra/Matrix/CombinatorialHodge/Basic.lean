module

public import PaperLib.Analysis.CalculusOfVariations.RankOneConvex
public import PaperLib.LinearAlgebra.Matrix.RealCayley
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Data.Matrix.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Combinatorial Hodge Decomposition for Skew-Symmetric Matrices

Algebraic and Frobenius inner-product theory of the combinatorial gradient, divergence, and
rotation (curl-average) operators on real matrices indexed by a finite vertex set `V`. All
results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Matrix.combGrad`, `PaperLib.Matrix.combDiv`, `PaperLib.Matrix.combRot`: the
  combinatorial gradient `(combGrad v) i j = v i - v j`, row-mean divergence
  `(combDiv A) i = (∑ j, A i j) / card V`, and curl-average rotation
  `(combRot A) i j = (∑ k, (A i j + A j k + A k i)) / card V`.
- `PaperLib.Matrix.combGradLinear`, `PaperLib.Matrix.combDivLinear`,
  `PaperLib.Matrix.combRotLinear`: `ℝ`-linear map versions.
- `PaperLib.Matrix.IsSTACM`, `PaperLib.Matrix.IsCyclic`: strongly transitive additive comparison
  matrices (`A ∈ Set.range PaperLib.Matrix.combGrad`) and cyclic matrices
  (`IsSkewSymm C ∧ PaperLib.Matrix.combDiv C = 0`, using `IsSkewSymm` from
  `PaperLib.LinearAlgebra.Matrix.RealCayley`).

## Main results

- `PaperLib.Matrix.frobInner_combGrad_eq`,
  `PaperLib.Matrix.frobInner_combGrad_eq_zero_of_combDiv_eq_zero`: Frobenius adjointness
  `frobInner (combGrad v) A = 2 * card V * ∑ i, v i * combDiv A i` for skew-symmetric `A`
  (using `frobInner` from `PaperLib.Analysis.CalculusOfVariations.RankOneConvex`).
- `PaperLib.Matrix.combRot_eq_sub_combGrad_combDiv`: exact rotation identity
  `combRot A = A - combGrad (combDiv A)` for skew-symmetric `A`.
- `PaperLib.Matrix.isSTACM_iff_triangle_sum`,
  `PaperLib.Matrix.isSTACM_iff_isSkewSymm_and_combRot_eq_zero`: cocycle characterization of STACMs.
- `PaperLib.Matrix.hodge_decomp_existsUnique`, `PaperLib.Matrix.frobInner_hodge_eq_zero`,
  `PaperLib.Matrix.frobNorm_sq_hodge`: unique orthogonal combinatorial Hodge decomposition
  `A = combGrad (combDiv A) + combRot A` and Frobenius Pythagorean identity.

## References

- X. Jiang, L.-H. Lim, Y. Yao, and Y. Ye, *Statistical ranking and combinatorial Hodge theory*,
  *Mathematical Programming* 127 (2011), `DOI:10.1007/s10107-010-0419-x`.
- L.-H. Lim, *Hodge Laplacians on Graphs*, *SIAM Review* 62(3) (2020), `DOI:10.1137/18m1223101`.
-/

public section

namespace PaperLib.Matrix

open _root_.Matrix
open scoped BigOperators _root_.Matrix.Norms.Frobenius

section Operators

variable {V : Type*}

/-- The combinatorial gradient of a rating vector `v : V → ℝ`, defined by
`(combGrad v) i j = v i - v j`. -/
def combGrad (v : V → ℝ) : Matrix V V ℝ :=
  _root_.Matrix.of fun i j ↦ v i - v j

lemma combGrad_def (v : V → ℝ) : combGrad v = _root_.Matrix.of fun i j ↦ v i - v j := by rfl

@[simp, grind =]
lemma combGrad_apply (v : V → ℝ) (i j : V) : combGrad v i j = v i - v j := by rfl

@[simp]
lemma combGrad_zero : combGrad (0 : V → ℝ) = 0 := by
  ext i j; simp

@[simp]
lemma combGrad_add (u v : V → ℝ) : combGrad (u + v) = combGrad u + combGrad v := by
  ext i j; simp [combGrad_apply]; ring

@[simp]
lemma combGrad_smul (c : ℝ) (v : V → ℝ) : combGrad (c • v) = c • combGrad v := by
  ext i j; simp [combGrad_apply]; ring

@[simp]
lemma combGrad_sub (u v : V → ℝ) : combGrad (u - v) = combGrad u - combGrad v := by
  ext i j; simp [combGrad_apply]; ring

@[simp]
lemma combGrad_neg (v : V → ℝ) : combGrad (-v) = -combGrad v := by
  ext i j; simp [combGrad_apply]; ring

/-- The combinatorial gradient as an `ℝ`-linear map `(V → ℝ) →ₗ[ℝ] Matrix V V ℝ`. -/
def combGradLinear (V : Type*) : (V → ℝ) →ₗ[ℝ] Matrix V V ℝ where
  toFun := combGrad
  map_add' := combGrad_add
  map_smul' := combGrad_smul

@[simp, grind =]
lemma combGradLinear_apply (v : V → ℝ) : combGradLinear V v = combGrad v := by rfl

/-- A matrix `A : Matrix V V ℝ` is a strongly transitive additive comparison matrix (STACM) if it
lies in the image of `combGrad`. -/
def IsSTACM (A : Matrix V V ℝ) : Prop :=
  ∃ v : V → ℝ, combGrad v = A

lemma isSTACM_def (A : Matrix V V ℝ) : IsSTACM A ↔ ∃ v : V → ℝ, combGrad v = A := Iff.rfl

@[simp, grind =]
lemma isSTACM_iff_mem_range_combGrad (A : Matrix V V ℝ) :
    IsSTACM A ↔ A ∈ Set.range (combGrad (V := V)) := Iff.rfl

lemma isSkewSymm_combGrad (v : V → ℝ) : IsSkewSymm (combGrad v) := by
  rw [_root_.Matrix.IsSkewSymm.ext_iff]
  intro i j
  simp [combGrad_apply]

lemma IsSTACM.isSkewSymm {A : Matrix V V ℝ} (hA : IsSTACM A) : IsSkewSymm A := by
  rcases hA with ⟨v, rfl⟩
  exact isSkewSymm_combGrad v

lemma combGrad_eq_zero_iff (v : V → ℝ) : combGrad v = 0 ↔ ∀ i j, v i = v j := by
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    simp [combGrad_apply] at hij
    linarith
  · intro h
    ext i j
    simp [combGrad_apply, h i j]

lemma combGrad_add_const (v : V → ℝ) (c : ℝ) :
    combGrad (fun i ↦ v i + c) = combGrad v := by
  ext i j; simp [combGrad_apply]

lemma combGrad_sub_const (v : V → ℝ) (c : ℝ) :
    combGrad (fun i ↦ v i - c) = combGrad v := by
  ext i j; simp [combGrad_apply]

/-- Cocycle characterization of STACMs: over a nonempty index set, a matrix `A` is in the range
of `combGrad` if and only if `A i j + A j k + A k i = 0` for all `i, j, k`. -/
theorem isSTACM_iff_triangle_sum [Nonempty V] (A : Matrix V V ℝ) :
    IsSTACM A ↔ ∀ i j k : V, A i j + A j k + A k i = 0 := by
  constructor
  · rintro ⟨v, rfl⟩ i j k
    simp [combGrad_apply]
  · intro h
    obtain ⟨k₀⟩ := ‹Nonempty V›
    refine ⟨fun i ↦ A i k₀, ?_⟩
    ext i j
    have hdiag : A k₀ k₀ = 0 := by
      have := h k₀ k₀ k₀; linarith
    have hskew : A k₀ i = -A i k₀ := by
      have := h i k₀ k₀; linarith
    have htri := h i j k₀
    simp only [combGrad_apply]
    linarith

end Operators

section FiniteOperators

variable {V : Type*} [Fintype V]

/-- The combinatorial divergence (row arithmetic mean) of a matrix `A : Matrix V V ℝ`, defined by
`(combDiv A) i = (∑ j, A i j) / Fintype.card V`. -/
noncomputable def combDiv (A : Matrix V V ℝ) : V → ℝ :=
  fun i ↦ (∑ j : V, A i j) / (Fintype.card V : ℝ)

lemma combDiv_def (A : Matrix V V ℝ) :
    combDiv A = fun i ↦ (∑ j : V, A i j) / (Fintype.card V : ℝ) := by rfl

@[simp, grind =]
lemma combDiv_apply (A : Matrix V V ℝ) (i : V) :
    combDiv A i = (∑ j : V, A i j) / (Fintype.card V : ℝ) := by rfl

@[simp]
lemma combDiv_zero : combDiv (0 : Matrix V V ℝ) = 0 := by
  ext i; simp [combDiv_apply]

@[simp]
lemma combDiv_add (A B : Matrix V V ℝ) : combDiv (A + B) = combDiv A + combDiv B := by
  ext i; simp [combDiv_apply, Finset.sum_add_distrib, add_div]

@[simp]
lemma combDiv_smul (c : ℝ) (A : Matrix V V ℝ) : combDiv (c • A) = c • combDiv A := by
  ext i; simp [combDiv_apply, ← Finset.mul_sum, mul_div_assoc]

@[simp]
lemma combDiv_sub (A B : Matrix V V ℝ) : combDiv (A - B) = combDiv A - combDiv B := by
  ext i; simp [combDiv_apply, Finset.sum_sub_distrib, sub_div]

@[simp]
lemma combDiv_neg (A : Matrix V V ℝ) : combDiv (-A) = -combDiv A := by
  ext i; simp [combDiv_apply, neg_div]

end FiniteOperators

section FiniteLinearMaps

/-- The combinatorial divergence as an `ℝ`-linear map `Matrix V V ℝ →ₗ[ℝ] (V → ℝ)`. -/
noncomputable def combDivLinear (V : Type*) [Fintype V] : Matrix V V ℝ →ₗ[ℝ] (V → ℝ) where
  toFun := combDiv
  map_add' := combDiv_add
  map_smul' := combDiv_smul

@[simp, grind =]
lemma combDivLinear_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    combDivLinear V A = combDiv A := by rfl

end FiniteLinearMaps

section FiniteOperators

variable {V : Type*} [Fintype V]

/-- The combinatorial rotation (curl-average) operator on `Matrix V V ℝ`, defined by
`(combRot A) i j = (∑ k, (A i j + A j k + A k i)) / Fintype.card V`. -/
noncomputable def combRot (A : Matrix V V ℝ) : Matrix V V ℝ :=
  _root_.Matrix.of fun i j ↦ (∑ k : V, (A i j + A j k + A k i)) / (Fintype.card V : ℝ)

lemma combRot_def (A : Matrix V V ℝ) :
    combRot A =
      _root_.Matrix.of fun i j ↦ (∑ k : V, (A i j + A j k + A k i)) / (Fintype.card V : ℝ) := by
  rfl

@[simp, grind =]
lemma combRot_apply (A : Matrix V V ℝ) (i j : V) :
    combRot A i j = (∑ k : V, (A i j + A j k + A k i)) / (Fintype.card V : ℝ) := by rfl

@[simp]
lemma combRot_zero : combRot (0 : Matrix V V ℝ) = 0 := by
  ext i j; simp [combRot_apply]

@[simp]
lemma combRot_add (A B : Matrix V V ℝ) : combRot (A + B) = combRot A + combRot B := by
  ext i j
  change (∑ k : V, ((A i j + B i j) + (A j k + B j k) + (A k i + B k i))) / (Fintype.card V : ℝ) =
    (∑ k : V, (A i j + A j k + A k i)) / (Fintype.card V : ℝ) +
    (∑ k : V, (B i j + B j k + B k i)) / (Fintype.card V : ℝ)
  rw [← add_div, ← Finset.sum_add_distrib]
  congr 1; apply Finset.sum_congr rfl; intro k _; ring

@[simp]
lemma combRot_smul (c : ℝ) (A : Matrix V V ℝ) : combRot (c • A) = c • combRot A := by
  ext i j
  simp only [combRot_apply, _root_.Matrix.smul_apply, smul_eq_mul, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end FiniteOperators

section FiniteRotLinearMap

/-- The combinatorial rotation as an `ℝ`-linear endomorphism of `Matrix V V ℝ`. -/
noncomputable def combRotLinear (V : Type*) [Fintype V] : Matrix V V ℝ →ₗ[ℝ] Matrix V V ℝ where
  toFun := combRot
  map_add' := combRot_add
  map_smul' := combRot_smul

@[simp, grind =]
lemma combRotLinear_apply {V : Type*} [Fintype V] (A : Matrix V V ℝ) :
    combRotLinear V A = combRot A := by rfl

end FiniteRotLinearMap

section FiniteOperators

variable {V : Type*} [Fintype V]

/-- A matrix is cyclic if it is skew-symmetric and divergence-free. -/
def IsCyclic (C : Matrix V V ℝ) : Prop :=
  IsSkewSymm C ∧ combDiv C = 0

lemma isCyclic_def (C : Matrix V V ℝ) : IsCyclic C ↔ IsSkewSymm C ∧ combDiv C = 0 := Iff.rfl

lemma IsSkewSymm.combRot {A : Matrix V V ℝ} (hA : IsSkewSymm A) : IsSkewSymm (combRot A) := by
  rw [_root_.Matrix.IsSkewSymm.ext_iff]
  intro i j
  simp only [combRot_apply]
  rw [← neg_div, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 := hA.apply i j
  have h2 := hA.apply j k
  have h3 := hA.apply k i
  linarith

/-- Frobenius adjointness: `frobInner (combGrad v) A = 2 * |V| * ∑ i, v i * combDiv A i` for
every skew-symmetric matrix `A`. -/
theorem frobInner_combGrad_eq [Nonempty V] (v : V → ℝ) {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    frobInner (combGrad v) A = 2 * (Fintype.card V : ℝ) * ∑ i : V, v i * combDiv A i := by
  have hm : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h1 : frobInner (combGrad v) A =
      (∑ i : V, ∑ j : V, v i * A i j) - ∑ i : V, ∑ j : V, v j * A i j := by
    simp only [frobInner_eq_sum, combGrad_apply, sub_mul, Finset.sum_sub_distrib]
  have h2 : (∑ i : V, ∑ j : V, v j * A i j) = -(∑ i : V, ∑ j : V, v i * A i j) := by
    rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hA.apply i j]; ring
  rw [h1, h2, sub_neg_eq_add, ← two_mul]
  have h3 : (∑ i : V, ∑ j : V, v i * A i j) =
      (Fintype.card V : ℝ) * ∑ i : V, v i * combDiv A i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.mul_sum, combDiv_apply]
    field_simp [hm]
  rw [h3]; ring

/-- Every gradient matrix is Frobenius-orthogonal to every divergence-free skew-symmetric matrix. -/
theorem frobInner_combGrad_eq_zero_of_combDiv_eq_zero [Nonempty V] (v : V → ℝ)
    {C : Matrix V V ℝ} (hC : IsSkewSymm C) (hdiv : combDiv C = 0) :
    frobInner (combGrad v) C = 0 := by
  rw [frobInner_combGrad_eq v hC, hdiv]
  simp

/-- The divergence of a gradient recovers the mean-centered rating vector. -/
theorem combDiv_combGrad [Nonempty V] (v : V → ℝ) (i : V) :
    combDiv (combGrad v) i = v i - (∑ j : V, v j) / (Fintype.card V : ℝ) := by
  have hm : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [combDiv_apply, combGrad_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, sub_div]
  rw [mul_div_cancel_left₀ _ hm]

/-- On zero-sum rating vectors, `combDiv` is a left inverse to `combGrad`. -/
theorem combDiv_combGrad_of_sum_eq_zero [Nonempty V] {v : V → ℝ} (hv : ∑ i : V, v i = 0) :
    combDiv (combGrad v) = v := by
  ext i
  rw [combDiv_combGrad, hv, zero_div, sub_zero]

/-- `combGrad ∘ combDiv` is the identity on the image of `combGrad`. -/
@[simp]
theorem combGrad_combDiv_combGrad [Nonempty V] (v : V → ℝ) :
    combGrad (combDiv (combGrad v)) = combGrad v := by
  ext i j
  simp only [combGrad_apply, combDiv_combGrad]
  ring

/-- The divergence of any skew-symmetric matrix has zero sum. -/
theorem IsSkewSymm.sum_combDiv {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    ∑ i : V, combDiv A i = 0 := by
  simp only [combDiv_apply, ← Finset.sum_div]
  have hsum : ∑ i : V, ∑ j : V, A i j = 0 := by
    have hswap : (∑ i : V, ∑ j : V, A i j) = -(∑ i : V, ∑ j : V, A i j) :=
      calc (∑ i : V, ∑ j : V, A i j)
        _ = ∑ j : V, ∑ i : V, A i j := Finset.sum_comm
        _ = ∑ j : V, ∑ i : V, -A j i :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ hA.apply j i
        _ = -(∑ i : V, ∑ j : V, A i j) := by simp only [Finset.sum_neg_distrib]
    linarith
  rw [hsum, zero_div]

/-- Exact rotation identity: for any skew-symmetric matrix `A` on a nonempty finite set `V`,
`combRot A = A - combGrad (combDiv A)`. -/
theorem combRot_eq_sub_combGrad_combDiv [Nonempty V] {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    combRot A = A - combGrad (combDiv A) := by
  have hm : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  ext i j
  change (∑ k : V, (A i j + A j k + A k i)) / (Fintype.card V : ℝ) =
    A i j - ((∑ k : V, A i k) / (Fintype.card V : ℝ) - (∑ k : V, A j k) / (Fintype.card V : ℝ))
  have hrew : ∀ k : V, A i j + A j k + A k i = A i j + A j k - A i k := fun k ↦ by
    rw [hA.apply i k]; ring
  simp_rw [hrew, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  field_simp [hm]
  ring

/-- The rotation of any skew-symmetric matrix is divergence-free. -/
@[simp]
theorem combDiv_combRot [Nonempty V] {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    combDiv (combRot A) = 0 := by
  rw [combRot_eq_sub_combGrad_combDiv hA, combDiv_sub,
    combDiv_combGrad_of_sum_eq_zero (IsSkewSymm.sum_combDiv hA), sub_self]

/-- The rotation of any gradient matrix vanishes. -/
@[simp]
theorem combRot_combGrad [Nonempty V] (v : V → ℝ) : combRot (combGrad v) = 0 := by
  rw [combRot_eq_sub_combGrad_combDiv (isSkewSymm_combGrad v), combGrad_combDiv_combGrad, sub_self]

/-- On skew-symmetric matrices, `combRot` is idempotent. -/
@[simp]
theorem combRot_combRot [Nonempty V] {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    combRot (combRot A) = combRot A := by
  rw [combRot_eq_sub_combGrad_combDiv (IsSkewSymm.combRot hA), combDiv_combRot hA,
    combGrad_zero, sub_zero]

/-- A skew-symmetric matrix is cyclic if and only if it lies in the image of `combRot` restricted to
skew-symmetric matrices. -/
theorem isCyclic_iff_exists_combRot [Nonempty V] (C : Matrix V V ℝ) :
    IsCyclic C ↔ ∃ A : Matrix V V ℝ, IsSkewSymm A ∧ combRot A = C := by
  constructor
  · rintro ⟨hC, hdiv⟩
    refine ⟨C, hC, ?_⟩
    rw [combRot_eq_sub_combGrad_combDiv hC, hdiv, combGrad_zero, sub_zero]
  · rintro ⟨A, hA, rfl⟩
    exact ⟨IsSkewSymm.combRot hA, combDiv_combRot hA⟩

/-- A matrix is a STACM if and only if it is skew-symmetric and has vanishing rotation. -/
theorem isSTACM_iff_isSkewSymm_and_combRot_eq_zero [Nonempty V] (A : Matrix V V ℝ) :
    IsSTACM A ↔ IsSkewSymm A ∧ combRot A = 0 := by
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨isSkewSymm_combGrad v, combRot_combGrad v⟩
  · rintro ⟨hA, hrot⟩
    refine ⟨combDiv A, ?_⟩
    have h := combRot_eq_sub_combGrad_combDiv hA
    rw [hrot] at h
    exact (sub_eq_zero.mp h.symm).symm

/-- **Combinatorial Hodge Decomposition**: every skew-symmetric matrix `A` decomposes uniquely as
`A = S + C` with `IsSTACM S` and `IsCyclic C`, namely `S = combGrad (combDiv A)` and
`C = combRot A`. -/
theorem hodge_decomp_existsUnique [Nonempty V] {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    ∃! p : Matrix V V ℝ × Matrix V V ℝ, IsSTACM p.1 ∧ IsCyclic p.2 ∧ A = p.1 + p.2 := by
  refine ⟨(combGrad (combDiv A), combRot A), ?_, ?_⟩
  · refine ⟨⟨combDiv A, rfl⟩, ⟨IsSkewSymm.combRot hA, combDiv_combRot hA⟩, ?_⟩
    rw [combRot_eq_sub_combGrad_combDiv hA, add_sub_cancel]
  · rintro ⟨S, C⟩ ⟨⟨v, rfl⟩, ⟨_, hCdiv⟩, hEq⟩
    have hdiv : combDiv A = combDiv (combGrad v) := by
      rw [hEq, combDiv_add, hCdiv, add_zero]
    have hS : combGrad v = combGrad (combDiv A) := by
      rw [hdiv, combGrad_combDiv_combGrad]
    have hC : C = combRot A := by
      rw [combRot_eq_sub_combGrad_combDiv hA, ← hS, hEq, add_sub_cancel_left]
    exact Prod.ext hS hC

/-- The transitive and cyclic Hodge components of a skew-symmetric matrix are
Frobenius-orthogonal. -/
theorem frobInner_hodge_eq_zero [Nonempty V] {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    frobInner (combGrad (combDiv A)) (combRot A) = 0 :=
  frobInner_combGrad_eq_zero_of_combDiv_eq_zero (combDiv A) (IsSkewSymm.combRot hA)
    (combDiv_combRot hA)

/-- Frobenius Pythagorean identity for the combinatorial Hodge decomposition:
`‖A‖^2 = ‖combGrad (combDiv A)‖^2 + ‖combRot A‖^2`. -/
theorem frobNorm_sq_hodge [Nonempty V] {A : Matrix V V ℝ} (hA : IsSkewSymm A) :
    ‖A‖ ^ 2 = ‖combGrad (combDiv A)‖ ^ 2 + ‖combRot A‖ ^ 2 := by
  have hdecomp : A = combGrad (combDiv A) + combRot A := by
    rw [combRot_eq_sub_combGrad_combDiv hA, add_sub_cancel]
  rw [← frobInner_self_eq_norm_sq, ← frobInner_self_eq_norm_sq, ← frobInner_self_eq_norm_sq]
  conv_lhs => rw [hdecomp]
  rw [frobInner_add_left, frobInner_add_right, frobInner_add_right,
    frobInner_hodge_eq_zero hA, frobInner_comm (combRot A), frobInner_hodge_eq_zero hA]
  ring

end FiniteOperators

end PaperLib.Matrix
