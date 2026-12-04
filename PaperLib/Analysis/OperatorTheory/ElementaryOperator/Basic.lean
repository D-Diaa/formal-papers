/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.RingTheory.Nilpotent.Defs

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Elementary Operators, Generalized Derivations, and Nilpotency Criteria

This module develops the foundational theory of bounded elementary operators on spaces of
continuous linear maps over a nontrivially normed field `𝕜`. Given continuous linear operators
`A : F₁ →L[𝕜] F₂` and `B : E₁ →L[𝕜] E₂`, the elementary multiplication operator
`PaperLib.ContinuousLinearMap.elementaryMul A B` sends `X : E₂ →L[𝕜] F₁` to `A ∘L X ∘L B`.
Finite sums give `PaperLib.ContinuousLinearMap.elementarySum`, while the generalized derivation
`PaperLib.ContinuousLinearMap.genDerivation S T` (`X ↦ S ∘L X - X ∘L T`), the inner derivation
`PaperLib.ContinuousLinearMap.innerDerivation A`, and the commutator-like length-2 elementary
operator `PaperLib.ContinuousLinearMap.commElem A B` (`X ↦ A * X * B - B * X * A`) are fundamental
special cases.

We establish algebraic, bilinearity, operator-norm, composition, power, and commutation APIs,
derive the binomial power expansion and rank-one eigenvector/co-eigenvector formulas for
generalized derivations, and prove nilpotency criteria for elementary multiplication operators
(including the Hahn–Banach equivalence over `RCLike 𝕜`), commuting finite-sum elementary
operators, generalized and inner derivations, and commutator-like elementary operators, together
with non-vacuity witnesses on `ℂ × ℂ`.

## Main definitions

* `PaperLib.ContinuousLinearMap.elementaryMul`: the elementary multiplication operator
  `X ↦ A ∘L X ∘L B`.
* `PaperLib.ContinuousLinearMap.elementarySum`: the finite-sum elementary operator
  `∑ i ∈ s, M_{A i, B i}`.
* `PaperLib.ContinuousLinearMap.genDerivation`, `PaperLib.ContinuousLinearMap.innerDerivation`:
  generalized derivations `δ_{S, T}(X) = S ∘L X - X ∘L T` and inner derivations
  `δ_A = δ_{A, A}`.
* `PaperLib.ContinuousLinearMap.commElem`: the commutator-like length-2 elementary operator
  `V_{A, B}(X) = A * X * B - B * X * A`.

## Main results

* Algebraic, norm (`PaperLib.ContinuousLinearMap.norm_elementaryMul_le`,
  `PaperLib.ContinuousLinearMap.norm_elementarySum_le`,
  `PaperLib.ContinuousLinearMap.norm_genDerivation_le`,
  `PaperLib.ContinuousLinearMap.norm_commElem_le`), composition
  (`PaperLib.ContinuousLinearMap.elementaryMul_comp_elementaryMul`), power
  (`PaperLib.ContinuousLinearMap.elementaryMul_pow`), and commutation
  (`PaperLib.ContinuousLinearMap.commute_elementaryMul`,
  `PaperLib.ContinuousLinearMap.commute_elementarySum`,
  `PaperLib.ContinuousLinearMap.commute_genDerivation`,
  `PaperLib.ContinuousLinearMap.commute_commElem_sub_smul_id_innerDerivation`) APIs.
* Shift identities (`PaperLib.ContinuousLinearMap.genDerivation_sub_smul_id`,
  `PaperLib.ContinuousLinearMap.commElem_sub_smul_id`,
  `PaperLib.ContinuousLinearMap.commElem_eq_sub_smul_id_add`), binomial power expansion
  (`PaperLib.ContinuousLinearMap.genDerivation_pow_apply`), and rank-one action formulas
  (`PaperLib.ContinuousLinearMap.genDerivation_pow_smulRight_apply`,
  `PaperLib.ContinuousLinearMap.genDerivation_pow_smulRight_of_apply_eq_smul`,
  `PaperLib.ContinuousLinearMap.genDerivation_pow_smulRight_of_comp_eq_smul`).
* Nilpotency criteria (`PaperLib.ContinuousLinearMap.genDerivation_pow_add_eq_zero`,
  `PaperLib.ContinuousLinearMap.isNilpotent_genDerivation_of_isNilpotent_sub_smul`,
  `PaperLib.ContinuousLinearMap.isNilpotent_innerDerivation_of_isNilpotent_sub_smul`,
  `PaperLib.ContinuousLinearMap.isNilpotent_elementaryMul_of_left`,
  `PaperLib.ContinuousLinearMap.isNilpotent_elementaryMul_of_right`,
  `PaperLib.ContinuousLinearMap.isNilpotent_elementaryMul_iff`,
  `PaperLib.ContinuousLinearMap.isNilpotent_elementarySum`,
  `PaperLib.ContinuousLinearMap.isNilpotent_commElem_of_left`,
  `PaperLib.ContinuousLinearMap.isNilpotent_commElem_of_right`,
  `PaperLib.ContinuousLinearMap.isNilpotent_commElem_of_isNilpotent_sub_smul`).
* Non-vacuity witnesses on `ℂ × ℂ`
  (`PaperLib.ContinuousLinearMap.exists_isNilpotent_elementaryMul`,
  `PaperLib.ContinuousLinearMap.exists_not_isNilpotent_elementaryMul`,
  `PaperLib.ContinuousLinearMap.exists_isNilpotent_genDerivation`,
  `PaperLib.ContinuousLinearMap.exists_not_isNilpotent_genDerivation`).

## References

* J. B. Conway, *A Course in Functional Analysis*, Springer-Verlag, 1990.
* C. Apostol and L. Fialkow, *Structural properties of elementary operators*,
  Canadian Journal of Mathematics 38 (1986), no. 6, 1485–1524, DOI: 10.4153/CJM-1986-072-6.
* M. Mathieu, *Elementary operators on prime C*-algebras. I*,
  Mathematische Annalen 284 (1989), no. 2, 223–244, DOI: 10.1007/BF01442873.
-/

public section

open ContinuousLinearMap

namespace PaperLib.ContinuousLinearMap

/-! ## Elementary multiplication operators -/

section ElementaryMul

variable {𝕜 E₁ E₂ E₃ F₁ F₂ F₃ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [SeminormedAddCommGroup E₃] [NormedSpace 𝕜 E₃]
  [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]
  [SeminormedAddCommGroup F₃] [NormedSpace 𝕜 F₃]

/-- The elementary multiplication operator `X ↦ A ∘L X ∘L B` acting on continuous linear maps
between seminormed spaces over a nontrivially normed field `𝕜`. -/
noncomputable def elementaryMul (A : F₁ →L[𝕜] F₂) (B : E₁ →L[𝕜] E₂) :
    (E₂ →L[𝕜] F₁) →L[𝕜] (E₁ →L[𝕜] F₂) :=
  (compL 𝕜 E₁ F₁ F₂ A).comp ((compL 𝕜 E₁ E₂ F₁).flip B)

theorem elementaryMul_def (A : F₁ →L[𝕜] F₂) (B : E₁ →L[𝕜] E₂) :
    elementaryMul A B = (compL 𝕜 E₁ F₁ F₂ A).comp ((compL 𝕜 E₁ E₂ F₁).flip B) := by rfl

theorem elementaryMul_apply (A : F₁ →L[𝕜] F₂) (B : E₁ →L[𝕜] E₂) (X : E₂ →L[𝕜] F₁) :
    elementaryMul A B X = A.comp (X.comp B) := by rfl

@[simp, grind =]
theorem elementaryMul_apply_apply (A : F₁ →L[𝕜] F₂) (B : E₁ →L[𝕜] E₂) (X : E₂ →L[𝕜] F₁) (x : E₁) :
    elementaryMul A B X x = A (X (B x)) := by rfl

/-- On endomorphisms `E₁ →L[𝕜] E₁`, `elementaryMul A B` acts by two-sided multiplication
`X ↦ A * X * B`. -/
theorem elementaryMul_apply_eq_mul (A B X : E₁ →L[𝕜] E₁) :
    elementaryMul A B X = A * X * B := by ext x; rfl

/-- Action of `elementaryMul A B` on a rank-one operator `f.smulRight x`. -/
theorem elementaryMul_smulRight (A : F₁ →L[𝕜] F₂) (B : E₁ →L[𝕜] E₂) (f : E₂ →L[𝕜] 𝕜) (x : F₁) :
    elementaryMul A B (f.smulRight x) = (f.comp B).smulRight (A x) := by
  ext z; simp [smulRight_apply]

@[simp, grind =]
theorem elementaryMul_zero_left (B : E₁ →L[𝕜] E₂) :
    elementaryMul (0 : F₁ →L[𝕜] F₂) B = 0 := by ext X x; simp

@[simp, grind =]
theorem elementaryMul_zero_right (A : F₁ →L[𝕜] F₂) :
    elementaryMul A (0 : E₁ →L[𝕜] E₂) = 0 := by ext X x; simp

theorem elementaryMul_add_left (A₁ A₂ : F₁ →L[𝕜] F₂) (B : E₁ →L[𝕜] E₂) :
    elementaryMul (A₁ + A₂) B = elementaryMul A₁ B + elementaryMul A₂ B := by ext X x; simp

theorem elementaryMul_add_right (A : F₁ →L[𝕜] F₂) (B₁ B₂ : E₁ →L[𝕜] E₂) :
    elementaryMul A (B₁ + B₂) = elementaryMul A B₁ + elementaryMul A B₂ := by ext X x; simp

theorem elementaryMul_sub_left (A₁ A₂ : F₁ →L[𝕜] F₂) (B : E₁ →L[𝕜] E₂) :
    elementaryMul (A₁ - A₂) B = elementaryMul A₁ B - elementaryMul A₂ B := by ext X x; simp

theorem elementaryMul_sub_right (A : F₁ →L[𝕜] F₂) (B₁ B₂ : E₁ →L[𝕜] E₂) :
    elementaryMul A (B₁ - B₂) = elementaryMul A B₁ - elementaryMul A B₂ := by ext X x; simp

theorem elementaryMul_neg_left (A : F₁ →L[𝕜] F₂) (B : E₁ →L[𝕜] E₂) :
    elementaryMul (-A) B = -elementaryMul A B := by ext X x; simp

theorem elementaryMul_neg_right (A : F₁ →L[𝕜] F₂) (B : E₁ →L[𝕜] E₂) :
    elementaryMul A (-B) = -elementaryMul A B := by ext X x; simp

theorem elementaryMul_smul_left (c : 𝕜) (A : F₁ →L[𝕜] F₂) (B : E₁ →L[𝕜] E₂) :
    elementaryMul (c • A) B = c • elementaryMul A B := by ext X x; simp

theorem elementaryMul_smul_right (c : 𝕜) (A : F₁ →L[𝕜] F₂) (B : E₁ →L[𝕜] E₂) :
    elementaryMul A (c • B) = c • elementaryMul A B := by ext X x; simp

/-- Operator-norm upper bound `‖elementaryMul A B‖ ≤ ‖A‖ * ‖B‖`. -/
theorem norm_elementaryMul_le (A : F₁ →L[𝕜] F₂) (B : E₁ →L[𝕜] E₂) :
    ‖elementaryMul A B‖ ≤ ‖A‖ * ‖B‖ := by
  refine opNorm_le_bound _ (by positivity) fun X ↦ ?_
  calc
    ‖elementaryMul A B X‖ = ‖A.comp (X.comp B)‖ := rfl
    _ ≤ ‖A‖ * ‖X.comp B‖ := opNorm_comp_le A (X.comp B)
    _ ≤ ‖A‖ * (‖X‖ * ‖B‖) := mul_le_mul_of_nonneg_left (opNorm_comp_le X B) (norm_nonneg A)
    _ = ‖A‖ * ‖B‖ * ‖X‖ := by ring

/-- Composition law for elementary multiplication operators: left factors compose covariantly and
right factors compose contravariantly. -/
theorem elementaryMul_comp_elementaryMul (A₂ : F₂ →L[𝕜] F₃) (B₂ : E₁ →L[𝕜] E₂)
    (A₁ : F₁ →L[𝕜] F₂) (B₁ : E₂ →L[𝕜] E₃) :
    (elementaryMul A₂ B₂).comp (elementaryMul A₁ B₁) =
      elementaryMul (A₂.comp A₁) (B₁.comp B₂) := by ext X x; rfl

/-- Powers of an elementary multiplication operator satisfy `(M_{A, B})^n = M_{A^n, B^n}`. -/
theorem elementaryMul_pow (A : F₁ →L[𝕜] F₁) (B : E₁ →L[𝕜] E₁) (n : ℕ) :
    elementaryMul A B ^ n = elementaryMul (A ^ n) (B ^ n) := by
  induction n with
  | zero => ext X x; rfl
  | succ n ih =>
    rw [pow_succ, ih, mul_def, elementaryMul_comp_elementaryMul, ← mul_def, ← mul_def,
      ← pow_succ, ← pow_succ']

/-- Commuting left factors and commuting right factors yield commuting elementary multiplication
operators. -/
theorem commute_elementaryMul {A₁ A₂ : F₁ →L[𝕜] F₁} {B₁ B₂ : E₁ →L[𝕜] E₁}
    (hA : Commute A₁ A₂) (hB : Commute B₁ B₂) :
    Commute (elementaryMul A₁ B₁) (elementaryMul A₂ B₂) := by
  rw [commute_iff_eq, mul_def, mul_def, elementaryMul_comp_elementaryMul,
    elementaryMul_comp_elementaryMul, ← mul_def, ← mul_def, ← mul_def, ← mul_def, hA.eq, hB.eq]

end ElementaryMul

/-! ## Finite-sum elementary operators -/

section ElementarySum

variable {𝕜 E₁ E₂ F₁ F₂ : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E₁] [NormedSpace 𝕜 E₁]
  [SeminormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
  [SeminormedAddCommGroup F₁] [NormedSpace 𝕜 F₁]
  [SeminormedAddCommGroup F₂] [NormedSpace 𝕜 F₂]

/-- The finite-sum elementary operator `X ↦ ∑ i ∈ s, (A i) ∘L X ∘L (B i)`. -/
noncomputable def elementarySum {ι : Type*} (s : Finset ι)
    (A : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) :
    (E₂ →L[𝕜] F₁) →L[𝕜] (E₁ →L[𝕜] F₂) :=
  ∑ i ∈ s, elementaryMul (A i) (B i)

theorem elementarySum_def {ι : Type*} (s : Finset ι)
    (A : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) :
    elementarySum s A B = ∑ i ∈ s, elementaryMul (A i) (B i) := by rfl

theorem elementarySum_apply {ι : Type*} (s : Finset ι)
    (A : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) (X : E₂ →L[𝕜] F₁) :
    elementarySum s A B X = ∑ i ∈ s, (A i).comp (X.comp (B i)) := by
  simp only [elementarySum_def, sum_apply, elementaryMul_apply]

@[simp, grind =]
theorem elementarySum_apply_apply {ι : Type*} (s : Finset ι)
    (A : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) (X : E₂ →L[𝕜] F₁) (x : E₁) :
    elementarySum s A B X x = ∑ i ∈ s, A i (X (B i x)) := by
  simp only [elementarySum_def, sum_apply, elementaryMul_apply_apply]

@[simp, grind =]
theorem elementarySum_empty {ι : Type*} (A : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) :
    elementarySum (∅ : Finset ι) A B = 0 := by simp [elementarySum_def]

@[simp, grind =]
theorem elementarySum_singleton {ι : Type*} (i : ι)
    (A : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) :
    elementarySum {i} A B = elementaryMul (A i) (B i) := by simp [elementarySum_def]

theorem elementarySum_insert {ι : Type*} [DecidableEq ι] {i : ι} {s : Finset ι} (hi : i ∉ s)
    (A : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) :
    elementarySum (insert i s) A B = elementaryMul (A i) (B i) + elementarySum s A B := by
  simp [elementarySum_def, Finset.sum_insert hi]

@[simp, grind =]
theorem elementarySum_zero_left {ι : Type*} (s : Finset ι) (B : ι → E₁ →L[𝕜] E₂) :
    elementarySum s (0 : ι → F₁ →L[𝕜] F₂) B = 0 := by simp [elementarySum_def]

@[simp, grind =]
theorem elementarySum_zero_right {ι : Type*} (s : Finset ι) (A : ι → F₁ →L[𝕜] F₂) :
    elementarySum s A (0 : ι → E₁ →L[𝕜] E₂) = 0 := by simp [elementarySum_def]

theorem elementarySum_add_left {ι : Type*} (s : Finset ι)
    (A₁ A₂ : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) :
    elementarySum s (A₁ + A₂) B = elementarySum s A₁ B + elementarySum s A₂ B := by
  simp only [elementarySum_def, Pi.add_apply, elementaryMul_add_left, Finset.sum_add_distrib]

theorem elementarySum_add_right {ι : Type*} (s : Finset ι)
    (A : ι → F₁ →L[𝕜] F₂) (B₁ B₂ : ι → E₁ →L[𝕜] E₂) :
    elementarySum s A (B₁ + B₂) = elementarySum s A B₁ + elementarySum s A B₂ := by
  simp only [elementarySum_def, Pi.add_apply, elementaryMul_add_right, Finset.sum_add_distrib]

theorem elementarySum_sub_left {ι : Type*} (s : Finset ι)
    (A₁ A₂ : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) :
    elementarySum s (A₁ - A₂) B = elementarySum s A₁ B - elementarySum s A₂ B := by
  simp only [elementarySum_def, Pi.sub_apply, elementaryMul_sub_left, Finset.sum_sub_distrib]

theorem elementarySum_sub_right {ι : Type*} (s : Finset ι)
    (A : ι → F₁ →L[𝕜] F₂) (B₁ B₂ : ι → E₁ →L[𝕜] E₂) :
    elementarySum s A (B₁ - B₂) = elementarySum s A B₁ - elementarySum s A B₂ := by
  simp only [elementarySum_def, Pi.sub_apply, elementaryMul_sub_right, Finset.sum_sub_distrib]

theorem elementarySum_neg_left {ι : Type*} (s : Finset ι)
    (A : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) :
    elementarySum s (-A) B = -elementarySum s A B := by
  simp only [elementarySum_def, Pi.neg_apply, elementaryMul_neg_left, Finset.sum_neg_distrib]

theorem elementarySum_neg_right {ι : Type*} (s : Finset ι)
    (A : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) :
    elementarySum s A (-B) = -elementarySum s A B := by
  simp only [elementarySum_def, Pi.neg_apply, elementaryMul_neg_right, Finset.sum_neg_distrib]

theorem elementarySum_smul_left {ι : Type*} (s : Finset ι) (c : 𝕜)
    (A : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) :
    elementarySum s (c • A) B = c • elementarySum s A B := by
  simp only [elementarySum_def, Pi.smul_apply, elementaryMul_smul_left, Finset.smul_sum]

theorem elementarySum_smul_right {ι : Type*} (s : Finset ι) (c : 𝕜)
    (A : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) :
    elementarySum s A (c • B) = c • elementarySum s A B := by
  simp only [elementarySum_def, Pi.smul_apply, elementaryMul_smul_right, Finset.smul_sum]

/-- Operator-norm upper bound for a finite-sum elementary operator. -/
theorem norm_elementarySum_le {ι : Type*} (s : Finset ι)
    (A : ι → F₁ →L[𝕜] F₂) (B : ι → E₁ →L[𝕜] E₂) :
    ‖elementarySum s A B‖ ≤ ∑ i ∈ s, ‖A i‖ * ‖B i‖ :=
  (norm_sum_le s _).trans (Finset.sum_le_sum fun i _ ↦ norm_elementaryMul_le (A i) (B i))

/-- A length-1 elementary sum reduces to a single elementary multiplication operator. -/
theorem elementarySum_fin_one (A : Fin 1 → F₁ →L[𝕜] F₂) (B : Fin 1 → E₁ →L[𝕜] E₂) :
    elementarySum Finset.univ A B = elementaryMul (A 0) (B 0) := by simp [elementarySum_def]

/-- A length-2 elementary sum expands as the sum of its two elementary multiplication terms. -/
theorem elementarySum_fin_two (A : Fin 2 → F₁ →L[𝕜] F₂) (B : Fin 2 → E₁ →L[𝕜] E₂) :
    elementarySum Finset.univ A B = elementaryMul (A 0) (B 0) + elementaryMul (A 1) (B 1) := by
  simp [elementarySum_def, Fin.sum_univ_two]

/-- Inductive splitting of a `Fin (n + 1)`-indexed elementary sum at index `0`. -/
theorem elementarySum_fin_succ {n : ℕ}
    (A : Fin (n + 1) → F₁ →L[𝕜] F₂) (B : Fin (n + 1) → E₁ →L[𝕜] E₂) :
    elementarySum Finset.univ A B =
      elementaryMul (A 0) (B 0) +
        elementarySum Finset.univ (fun i : Fin n ↦ A i.succ) (fun i : Fin n ↦ B i.succ) := by
  simp [elementarySum_def, Fin.sum_univ_succ]

/-- Two finite-sum elementary operators commute whenever every left factor of the first commutes
with every left factor of the second, and similarly for the right factors. -/
theorem commute_elementarySum {ι κ : Type*} {s : Finset ι} {t : Finset κ}
    {A₁ : ι → F₁ →L[𝕜] F₁} {B₁ : ι → E₁ →L[𝕜] E₁}
    {A₂ : κ → F₁ →L[𝕜] F₁} {B₂ : κ → E₁ →L[𝕜] E₁}
    (hA : ∀ i ∈ s, ∀ j ∈ t, Commute (A₁ i) (A₂ j))
    (hB : ∀ i ∈ s, ∀ j ∈ t, Commute (B₁ i) (B₂ j)) :
    Commute (elementarySum s A₁ B₁) (elementarySum t A₂ B₂) := by
  rw [elementarySum_def, elementarySum_def]
  exact Commute.sum_left s _ _ fun i hi ↦
    Commute.sum_right t _ _ fun j hj ↦ commute_elementaryMul (hA i hi j hj) (hB i hi j hj)

end ElementarySum

/-! ## Generalized and inner derivations -/

section Derivation

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The generalized derivation `X ↦ S ∘L X - X ∘L T` associated to endomorphisms `S : F →L[𝕜] F`
and `T : E →L[𝕜] E`. -/
noncomputable def genDerivation (S : F →L[𝕜] F) (T : E →L[𝕜] E) :
    (E →L[𝕜] F) →L[𝕜] (E →L[𝕜] F) :=
  elementaryMul S (ContinuousLinearMap.id 𝕜 E) - elementaryMul (ContinuousLinearMap.id 𝕜 F) T

/-- The inner derivation `X ↦ A * X - X * A` associated to an endomorphism `A : E →L[𝕜] E`. -/
noncomputable def innerDerivation (A : E →L[𝕜] E) :
    (E →L[𝕜] E) →L[𝕜] (E →L[𝕜] E) :=
  genDerivation A A

theorem genDerivation_def (S : F →L[𝕜] F) (T : E →L[𝕜] E) :
    genDerivation S T =
      elementaryMul S (ContinuousLinearMap.id 𝕜 E) -
        elementaryMul (ContinuousLinearMap.id 𝕜 F) T := by rfl

theorem innerDerivation_def (A : E →L[𝕜] E) : innerDerivation A = genDerivation A A := by rfl

theorem genDerivation_apply (S : F →L[𝕜] F) (T : E →L[𝕜] E) (X : E →L[𝕜] F) :
    genDerivation S T X = S.comp X - X.comp T := by ext x; rfl

theorem innerDerivation_apply (A X : E →L[𝕜] E) :
    innerDerivation A X = A.comp X - X.comp A := genDerivation_apply A A X

@[simp, grind =]
theorem genDerivation_apply_apply (S : F →L[𝕜] F) (T : E →L[𝕜] E) (X : E →L[𝕜] F) (x : E) :
    genDerivation S T X x = S (X x) - X (T x) := by rfl

@[simp, grind =]
theorem innerDerivation_apply_apply (A X : E →L[𝕜] E) (x : E) :
    innerDerivation A X x = A (X x) - X (A x) := by rfl

/-- On endomorphisms `E →L[𝕜] E`, `genDerivation S T` acts by `X ↦ S * X - X * T`. -/
theorem genDerivation_apply_eq_mul_sub (S T X : E →L[𝕜] E) :
    genDerivation S T X = S * X - X * T := by ext x; rfl

/-- On endomorphisms `E →L[𝕜] E`, `innerDerivation A` acts by `X ↦ A * X - X * A`. -/
theorem innerDerivation_apply_eq_mul_sub (A X : E →L[𝕜] E) :
    innerDerivation A X = A * X - X * A := genDerivation_apply_eq_mul_sub A A X

/-- Representation of `genDerivation S T` as a length-2 elementary sum. -/
theorem genDerivation_eq_elementarySum_fin_two (S : F →L[𝕜] F) (T : E →L[𝕜] E) :
    genDerivation S T =
      elementarySum Finset.univ ![S, -ContinuousLinearMap.id 𝕜 F]
        ![ContinuousLinearMap.id 𝕜 E, T] := by
  rw [elementarySum_fin_two]
  simp [genDerivation_def, elementaryMul_neg_left, sub_eq_add_neg]

/-- Representation of `innerDerivation A` as a length-2 elementary sum. -/
theorem innerDerivation_eq_elementarySum_fin_two (A : E →L[𝕜] E) :
    innerDerivation A =
      elementarySum Finset.univ ![A, -ContinuousLinearMap.id 𝕜 E]
        ![ContinuousLinearMap.id 𝕜 E, A] :=
  genDerivation_eq_elementarySum_fin_two A A

/-- Shifting both operators in a generalized derivation by the same scalar multiple of the identity
leaves the generalized derivation unchanged. -/
theorem genDerivation_sub_smul_id (S : F →L[𝕜] F) (T : E →L[𝕜] E) (c : 𝕜) :
    genDerivation (S - c • ContinuousLinearMap.id 𝕜 F) (T - c • ContinuousLinearMap.id 𝕜 E) =
      genDerivation S T := by
  ext X x
  simp [map_sub, map_smul]

/-- Shifting an endomorphism by a scalar multiple of the identity leaves its inner derivation
unchanged. -/
theorem innerDerivation_sub_smul_id (A : E →L[𝕜] E) (c : 𝕜) :
    innerDerivation (A - c • ContinuousLinearMap.id 𝕜 E) = innerDerivation A :=
  genDerivation_sub_smul_id A A c

/-- Operator-norm upper bound `‖genDerivation S T‖ ≤ ‖S‖ + ‖T‖`. -/
theorem norm_genDerivation_le (S : F →L[𝕜] F) (T : E →L[𝕜] E) :
    ‖genDerivation S T‖ ≤ ‖S‖ + ‖T‖ := by
  have hS : ‖elementaryMul S (ContinuousLinearMap.id 𝕜 E)‖ ≤ ‖S‖ :=
    (norm_elementaryMul_le S (ContinuousLinearMap.id 𝕜 E)).trans <|
      (mul_le_mul_of_nonneg_left norm_id_le (norm_nonneg S)).trans_eq (mul_one _)
  have hT : ‖elementaryMul (ContinuousLinearMap.id 𝕜 F) T‖ ≤ ‖T‖ :=
    (norm_elementaryMul_le (ContinuousLinearMap.id 𝕜 F) T).trans <|
      (mul_le_mul_of_nonneg_right norm_id_le (norm_nonneg T)).trans_eq (one_mul _)
  exact (norm_sub_le _ _).trans (add_le_add hS hT)

/-- Commuting pairs of endomorphisms induce commuting generalized derivations. -/
theorem commute_genDerivation {S₁ S₂ : F →L[𝕜] F} {T₁ T₂ : E →L[𝕜] E}
    (hS : Commute S₁ S₂) (hT : Commute T₁ T₂) :
    Commute (genDerivation S₁ T₁) (genDerivation S₂ T₂) := by
  rw [genDerivation_def, genDerivation_def]
  exact Commute.sub_left
    (Commute.sub_right (commute_elementaryMul hS (Commute.refl _))
      (commute_elementaryMul (Commute.one_right S₁) (Commute.one_left T₂)))
    (Commute.sub_right (commute_elementaryMul (Commute.one_left S₂) (Commute.one_right T₁))
      (commute_elementaryMul (Commute.refl _) hT))

/-- Commuting endomorphisms induce commuting inner derivations. -/
theorem commute_innerDerivation {A B : E →L[𝕜] E} (hAB : Commute A B) :
    Commute (innerDerivation A) (innerDerivation B) :=
  commute_genDerivation hAB hAB

/-- If `C` commutes with both `A` and `B`, then `elementaryMul A B` commutes with
`innerDerivation C`. -/
theorem commute_elementaryMul_innerDerivation {A B C : E →L[𝕜] E}
    (hAC : Commute A C) (hBC : Commute B C) :
    Commute (elementaryMul A B) (innerDerivation C) := by
  rw [innerDerivation_def, genDerivation_def]
  exact Commute.sub_right
    (commute_elementaryMul hAC (Commute.one_right B))
    (commute_elementaryMul (Commute.one_right A) hBC)

/-- Binomial expansion of the `n`-th power of a generalized derivation:
`(δ_{S, T})^n(X) = ∑_{k=0}^n (-1)^k C(n, k) S^{n-k} ∘L X ∘L T^k`. -/
theorem genDerivation_pow_apply (S : F →L[𝕜] F) (T : E →L[𝕜] E) (n : ℕ) (X : E →L[𝕜] F) :
    (genDerivation S T ^ n) X =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : 𝕜) ^ k * (n.choose k : 𝕜)) • ((S ^ (n - k)).comp (X.comp (T ^ k))) := by
  have hcomm : Commute (-elementaryMul (ContinuousLinearMap.id 𝕜 F) T)
      (elementaryMul S (ContinuousLinearMap.id 𝕜 E)) :=
    (commute_elementaryMul (Commute.one_left S) (Commute.one_right T)).neg_left
  have hgen : genDerivation S T =
      -elementaryMul (ContinuousLinearMap.id 𝕜 F) T +
        elementaryMul S (ContinuousLinearMap.id 𝕜 E) := by
    rw [genDerivation_def, sub_eq_add_neg, add_comm]
  rw [hgen, hcomm.add_pow n, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hneg : (-elementaryMul (ContinuousLinearMap.id 𝕜 F) T) ^ k =
      (-1 : 𝕜) ^ k • elementaryMul (ContinuousLinearMap.id 𝕜 F) (T ^ k) := by
    rw [← neg_one_smul 𝕜 (elementaryMul (ContinuousLinearMap.id 𝕜 F) T), smul_pow,
      elementaryMul_pow]
    change (-1 : 𝕜) ^ k • elementaryMul ((1 : F →L[𝕜] F) ^ k) (T ^ k) = _
    rw [one_pow]
    rfl
  have hpos : elementaryMul S (ContinuousLinearMap.id 𝕜 E) ^ (n - k) =
      elementaryMul (S ^ (n - k)) (ContinuousLinearMap.id 𝕜 E) := by
    rw [elementaryMul_pow]
    change elementaryMul (S ^ (n - k)) ((1 : E →L[𝕜] E) ^ (n - k)) = _
    rw [one_pow]
    rfl
  rw [hneg, hpos, smul_mul_assoc, ← nsmul_eq_mul', ← Nat.cast_smul_eq_nsmul 𝕜, mul_def,
    elementaryMul_comp_elementaryMul, id_comp, id_comp, smul_smul, mul_comm]
  rfl

/-- Pointwise binomial expansion of the `n`-th power of a generalized derivation. -/
theorem genDerivation_pow_apply_apply (S : F →L[𝕜] F) (T : E →L[𝕜] E)
    (n : ℕ) (X : E →L[𝕜] F) (z : E) :
    (genDerivation S T ^ n) X z =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : 𝕜) ^ k * (n.choose k : 𝕜)) • (S ^ (n - k)) (X ((T ^ k) z)) := by
  rw [genDerivation_pow_apply]
  simp [sum_apply]

/-- Action of the `n`-th power of a generalized derivation on a rank-one operator
`f.smulRight x`. -/
theorem genDerivation_pow_smulRight_apply (S : F →L[𝕜] F) (T : E →L[𝕜] E)
    (n : ℕ) (f : E →L[𝕜] 𝕜) (x : F) (z : E) :
    (genDerivation S T ^ n) (f.smulRight x) z =
      ∑ k ∈ Finset.range (n + 1),
        ((-1 : 𝕜) ^ k * (n.choose k : 𝕜) * f ((T ^ k) z)) • (S ^ (n - k)) x := by
  rw [genDerivation_pow_apply_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [smulRight_apply, map_smul, smul_smul]

private lemma genDerivation_pow_smulRight_of_apply_eq_smul_aux {S : F →L[𝕜] F} (T : E →L[𝕜] E)
    {x : F} {c : 𝕜} (hS : S x = c • x) (n : ℕ) (f : E →L[𝕜] 𝕜) :
    (genDerivation S T ^ n) (f.smulRight x) =
      (f.comp ((c • ContinuousLinearMap.id 𝕜 E - T) ^ n)).smulRight x := by
  induction n with
  | zero => ext z; rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext z
    simp only [genDerivation_apply_apply, smulRight_apply, comp_apply, map_smul, hS,
      pow_succ, mul_apply_eq_comp, sub_apply, smul_apply, id_apply, map_sub,
      sub_smul, smul_smul, smul_eq_mul, mul_comm _ c]

/-- If `x` is an eigenvector of `S` with eigenvalue `c`, then `(δ_{S, T})^n` acts on the
rank-one operator `f.smulRight x` via `f ∘L (c I - T)^n`. -/
theorem genDerivation_pow_smulRight_of_apply_eq_smul {S : F →L[𝕜] F} (T : E →L[𝕜] E)
    {x : F} {c : 𝕜} (hS : S x = c • x) (n : ℕ) (f : E →L[𝕜] 𝕜) (z : E) :
    (genDerivation S T ^ n) (f.smulRight x) z =
      f (((c • ContinuousLinearMap.id 𝕜 E - T) ^ n) z) • x := by
  rw [genDerivation_pow_smulRight_of_apply_eq_smul_aux T hS n f]
  rfl

private lemma genDerivation_pow_smulRight_of_comp_eq_smul_aux (S : F →L[𝕜] F) {T : E →L[𝕜] E}
    {f : E →L[𝕜] 𝕜} {c : 𝕜} (hT : f.comp T = c • f) (n : ℕ) (x : F) :
    (genDerivation S T ^ n) (f.smulRight x) =
      f.smulRight (((S - c • ContinuousLinearMap.id 𝕜 F) ^ n) x) := by
  induction n with
  | zero => ext z; rfl
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, ih]
    ext z
    have hfz : f (T z) = c * f z := DFunLike.congr_fun hT z
    simp only [genDerivation_apply_apply, smulRight_apply, map_smul, hfz, pow_succ',
      mul_apply_eq_comp, sub_apply, smul_apply, id_apply, smul_sub, smul_smul, mul_comm c]

/-- If `f` is a co-eigenvector of `T` with eigenvalue `c` (meaning `f ∘L T = c • f`), then
`(δ_{S, T})^n` acts on `f.smulRight x` via `(S - c I)^n`. -/
theorem genDerivation_pow_smulRight_of_comp_eq_smul (S : F →L[𝕜] F) {T : E →L[𝕜] E}
    {f : E →L[𝕜] 𝕜} {c : 𝕜} (hT : f.comp T = c • f) (n : ℕ) (x : F) (z : E) :
    (genDerivation S T ^ n) (f.smulRight x) z =
      f z • ((S - c • ContinuousLinearMap.id 𝕜 F) ^ n) x := by
  rw [genDerivation_pow_smulRight_of_comp_eq_smul_aux S hT n x]
  rfl

/-- If `(S - c I)^p = 0` and `(T - c I)^q = 0` for a common scalar `c`, then
`(δ_{S, T})^{p + q} = 0`. -/
theorem genDerivation_pow_add_eq_zero {S : F →L[𝕜] F} {T : E →L[𝕜] E} {c : 𝕜} {p q : ℕ}
    (hS : (S - c • ContinuousLinearMap.id 𝕜 F) ^ p = 0)
    (hT : (T - c • ContinuousLinearMap.id 𝕜 E) ^ q = 0) :
    genDerivation S T ^ (p + q) = 0 := by
  rw [← genDerivation_sub_smul_id S T c, genDerivation_def, sub_eq_add_neg]
  have hcomm : Commute (elementaryMul (S - c • ContinuousLinearMap.id 𝕜 F)
      (ContinuousLinearMap.id 𝕜 E))
      (-elementaryMul (ContinuousLinearMap.id 𝕜 F) (T - c • ContinuousLinearMap.id 𝕜 E)) :=
    (commute_elementaryMul (Commute.one_right _) (Commute.one_left _)).neg_right
  have hp : elementaryMul (S - c • ContinuousLinearMap.id 𝕜 F)
      (ContinuousLinearMap.id 𝕜 E) ^ p = 0 := by
    rw [elementaryMul_pow, hS, elementaryMul_zero_left]
  have hq : (-elementaryMul (ContinuousLinearMap.id 𝕜 F)
      (T - c • ContinuousLinearMap.id 𝕜 E)) ^ q = 0 := by
    rw [← neg_one_smul 𝕜 (elementaryMul (ContinuousLinearMap.id 𝕜 F) _), smul_pow,
      elementaryMul_pow, hT, elementaryMul_zero_right, smul_zero]
  exact hcomm.add_pow_eq_zero_of_add_le_succ_of_pow_eq_zero hp hq (Nat.le_succ (p + q))

/-- If `S - c I` and `T - c I` are both nilpotent for a common scalar `c`, then the generalized
derivation `genDerivation S T` is nilpotent. -/
theorem isNilpotent_genDerivation_of_isNilpotent_sub_smul {S : F →L[𝕜] F} {T : E →L[𝕜] E} {c : 𝕜}
    (hS : IsNilpotent (S - c • ContinuousLinearMap.id 𝕜 F))
    (hT : IsNilpotent (T - c • ContinuousLinearMap.id 𝕜 E)) :
    IsNilpotent (genDerivation S T) := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨q, hq⟩ := hT
  exact ⟨p + q, genDerivation_pow_add_eq_zero hp hq⟩

/-- If `A - c I` is nilpotent for some scalar `c`, then the inner derivation `innerDerivation A`
is nilpotent. -/
theorem isNilpotent_innerDerivation_of_isNilpotent_sub_smul {A : E →L[𝕜] E} {c : 𝕜}
    (hA : IsNilpotent (A - c • ContinuousLinearMap.id 𝕜 E)) :
    IsNilpotent (innerDerivation A) :=
  isNilpotent_genDerivation_of_isNilpotent_sub_smul hA hA

end Derivation

/-! ## Commutator-like length-2 elementary operators -/

section CommElem

variable {𝕜 E : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- The commutator-like length-2 elementary operator `X ↦ A * X * B - B * X * A` on
endomorphisms `E →L[𝕜] E`. -/
noncomputable def commElem (A B : E →L[𝕜] E) : (E →L[𝕜] E) →L[𝕜] (E →L[𝕜] E) :=
  elementaryMul A B - elementaryMul B A

theorem commElem_def (A B : E →L[𝕜] E) :
    commElem A B = elementaryMul A B - elementaryMul B A := by rfl

@[simp, grind =]
theorem commElem_apply (A B X : E →L[𝕜] E) :
    commElem A B X = A * X * B - B * X * A := by ext x; rfl

theorem commElem_apply_apply (A B X : E →L[𝕜] E) (x : E) :
    commElem A B X x = A (X (B x)) - B (X (A x)) := by rfl

@[simp, grind =]
theorem commElem_zero_left (B : E →L[𝕜] E) : commElem (0 : E →L[𝕜] E) B = 0 := by
  simp [commElem_def]

@[simp, grind =]
theorem commElem_zero_right (A : E →L[𝕜] E) : commElem A (0 : E →L[𝕜] E) = 0 := by
  simp [commElem_def]

@[simp, grind =]
theorem commElem_self (A : E →L[𝕜] E) : commElem A A = 0 := by simp [commElem_def]

/-- Antisymmetry of `commElem`: swapping `A` and `B` negates the operator. -/
theorem commElem_swap (A B : E →L[𝕜] E) : commElem B A = -commElem A B := by
  simp [commElem_def, neg_sub]

theorem commElem_sub_left (A₁ A₂ B : E →L[𝕜] E) :
    commElem (A₁ - A₂) B = commElem A₁ B - commElem A₂ B := by
  simp only [commElem_def, elementaryMul_sub_left, elementaryMul_sub_right]
  abel

/-- Operator-norm upper bound `‖commElem A B‖ ≤ 2 * ‖A‖ * ‖B‖`. -/
theorem norm_commElem_le (A B : E →L[𝕜] E) : ‖commElem A B‖ ≤ 2 * ‖A‖ * ‖B‖ := by
  calc
    ‖commElem A B‖ ≤ ‖elementaryMul A B‖ + ‖elementaryMul B A‖ := norm_sub_le _ _
    _ ≤ ‖A‖ * ‖B‖ + ‖B‖ * ‖A‖ :=
      add_le_add (norm_elementaryMul_le A B) (norm_elementaryMul_le B A)
    _ = 2 * ‖A‖ * ‖B‖ := by ring

/-- Representation of `commElem A B` as a length-2 elementary sum. -/
theorem commElem_eq_elementarySum_fin_two (A B : E →L[𝕜] E) :
    commElem A B = elementarySum Finset.univ ![A, -B] ![B, A] := by
  rw [elementarySum_fin_two]
  simp [commElem_def, elementaryMul_neg_left, sub_eq_add_neg]

/-- Scalar-shift identity `V_{A - c₁ I, B - c₂ I} = V_{A, B} + c₁ δ_B - c₂ δ_A`. -/
theorem commElem_sub_smul_id (A B : E →L[𝕜] E) (c₁ c₂ : 𝕜) :
    commElem (A - c₁ • ContinuousLinearMap.id 𝕜 E) (B - c₂ • ContinuousLinearMap.id 𝕜 E) =
      commElem A B + c₁ • innerDerivation B - c₂ • innerDerivation A := by
  ext X x
  simp only [commElem_apply, sub_apply, add_apply, smul_apply, innerDerivation_apply_apply,
    mul_apply_eq_comp, id_apply, map_sub, map_smul, smul_sub, smul_smul]
  rw [mul_comm c₂ c₁]
  abel

/-- Decomposition of `commElem A B` in terms of shifted operators and inner derivations:
`V_{A, B} = V_{A - c₁ I, B - c₂ I} - c₁ δ_B + c₂ δ_A`. -/
theorem commElem_eq_sub_smul_id_add (A B : E →L[𝕜] E) (c₁ c₂ : 𝕜) :
    commElem A B =
      commElem (A - c₁ • ContinuousLinearMap.id 𝕜 E) (B - c₂ • ContinuousLinearMap.id 𝕜 E) -
        c₁ • innerDerivation B + c₂ • innerDerivation A := by
  rw [commElem_sub_smul_id A B c₁ c₂]
  abel

/-- If `C` commutes with both `A` and `B`, then the shifted commutator-like operator
`commElem (A - c₁ • id 𝕜 E) (B - c₂ • id 𝕜 E)` commutes with `innerDerivation C`. -/
theorem commute_commElem_sub_smul_id_innerDerivation {A B C : E →L[𝕜] E}
    (hAC : Commute A C) (hBC : Commute B C) (c₁ c₂ : 𝕜) :
    Commute (commElem (A - c₁ • ContinuousLinearMap.id 𝕜 E)
      (B - c₂ • ContinuousLinearMap.id 𝕜 E)) (innerDerivation C) := by
  have hA' : Commute (A - c₁ • ContinuousLinearMap.id 𝕜 E) C :=
    hAC.sub_left ((Commute.one_left C).smul_left c₁)
  have hB' : Commute (B - c₂ • ContinuousLinearMap.id 𝕜 E) C :=
    hBC.sub_left ((Commute.one_left C).smul_left c₂)
  rw [commElem_def]
  exact Commute.sub_left
    (commute_elementaryMul_innerDerivation hA' hB')
    (commute_elementaryMul_innerDerivation hB' hA')

end CommElem

/-! ## Nilpotency criteria for elementary operators -/

section Nilpotency

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If `A` is nilpotent, then `elementaryMul A B` is nilpotent. -/
theorem isNilpotent_elementaryMul_of_left {A : F →L[𝕜] F} {B : E →L[𝕜] E}
    (hA : IsNilpotent A) : IsNilpotent (elementaryMul A B) := by
  obtain ⟨n, hn⟩ := hA
  exact ⟨n, by rw [elementaryMul_pow, hn, elementaryMul_zero_left]⟩

/-- If `B` is nilpotent, then `elementaryMul A B` is nilpotent. -/
theorem isNilpotent_elementaryMul_of_right {A : F →L[𝕜] F} {B : E →L[𝕜] E}
    (hB : IsNilpotent B) : IsNilpotent (elementaryMul A B) := by
  obtain ⟨n, hn⟩ := hB
  exact ⟨n, by rw [elementaryMul_pow, hn, elementaryMul_zero_right]⟩

/-- A finite-sum elementary operator with pairwise commuting left factors and pairwise commuting
right factors is nilpotent whenever each summand has a nilpotent left or right factor. -/
theorem isNilpotent_elementarySum {ι : Type*} {s : Finset ι}
    {A : ι → F →L[𝕜] F} {B : ι → E →L[𝕜] E}
    (hA : ∀ i ∈ s, ∀ j ∈ s, Commute (A i) (A j))
    (hB : ∀ i ∈ s, ∀ j ∈ s, Commute (B i) (B j))
    (h : ∀ i ∈ s, IsNilpotent (A i) ∨ IsNilpotent (B i)) :
    IsNilpotent (elementarySum s A B) := by
  rw [elementarySum_def]
  exact Commute.isNilpotent_sum
    (fun i hi ↦ (h i hi).elim isNilpotent_elementaryMul_of_left isNilpotent_elementaryMul_of_right)
    (fun i j hi hj ↦ commute_elementaryMul (hA i hi j hj) (hB i hi j hj))

/-- If `A` and `B` commute and `A` is nilpotent, then `commElem A B` is nilpotent. -/
theorem isNilpotent_commElem_of_left {A B : E →L[𝕜] E}
    (hAB : Commute A B) (hA : IsNilpotent A) : IsNilpotent (commElem A B) := by
  rw [commElem_def]
  exact (commute_elementaryMul hAB hAB.symm).isNilpotent_sub
    (isNilpotent_elementaryMul_of_left hA) (isNilpotent_elementaryMul_of_right hA)

/-- If `A` and `B` commute and `B` is nilpotent, then `commElem A B` is nilpotent. -/
theorem isNilpotent_commElem_of_right {A B : E →L[𝕜] E}
    (hAB : Commute A B) (hB : IsNilpotent B) : IsNilpotent (commElem A B) := by
  rw [← neg_neg (commElem A B), ← commElem_swap, isNilpotent_neg_iff]
  exact isNilpotent_commElem_of_left hAB.symm hB

/-- If `A` and `B` commute and `A - c₁ I`, `B - c₂ I` are nilpotent for some scalars `c₁, c₂`,
then `commElem A B` is nilpotent. -/
theorem isNilpotent_commElem_of_isNilpotent_sub_smul {A B : E →L[𝕜] E} {c₁ c₂ : 𝕜}
    (hAB : Commute A B)
    (hA : IsNilpotent (A - c₁ • ContinuousLinearMap.id 𝕜 E))
    (hB : IsNilpotent (B - c₂ • ContinuousLinearMap.id 𝕜 E)) :
    IsNilpotent (commElem A B) := by
  rw [commElem_eq_sub_smul_id_add A B c₁ c₂]
  have hAB' : Commute (A - c₁ • ContinuousLinearMap.id 𝕜 E)
      (B - c₂ • ContinuousLinearMap.id 𝕜 E) :=
    (hAB.sub_left ((Commute.one_left B).smul_left c₁)).sub_right
      ((Commute.one_right _).smul_right c₂)
  have hV : IsNilpotent (commElem (A - c₁ • ContinuousLinearMap.id 𝕜 E)
      (B - c₂ • ContinuousLinearMap.id 𝕜 E)) :=
    isNilpotent_commElem_of_left hAB' hA
  have hδB : IsNilpotent (c₁ • innerDerivation B) :=
    (isNilpotent_innerDerivation_of_isNilpotent_sub_smul hB).smul c₁
  have hδA : IsNilpotent (c₂ • innerDerivation A) :=
    (isNilpotent_innerDerivation_of_isNilpotent_sub_smul hA).smul c₂
  have hVδB : Commute (commElem (A - c₁ • ContinuousLinearMap.id 𝕜 E)
      (B - c₂ • ContinuousLinearMap.id 𝕜 E)) (c₁ • innerDerivation B) :=
    (commute_commElem_sub_smul_id_innerDerivation hAB (Commute.refl B) c₁ c₂).smul_right c₁
  have hVδA : Commute (commElem (A - c₁ • ContinuousLinearMap.id 𝕜 E)
      (B - c₂ • ContinuousLinearMap.id 𝕜 E)) (c₂ • innerDerivation A) :=
    (commute_commElem_sub_smul_id_innerDerivation (Commute.refl A) hAB.symm c₁ c₂).smul_right c₂
  have hδBδA : Commute (c₁ • innerDerivation B) (c₂ • innerDerivation A) :=
    ((commute_innerDerivation hAB.symm).smul_left c₁).smul_right c₂
  exact (hVδA.sub_left hδBδA).isNilpotent_add (hVδB.isNilpotent_sub hV hδB) hδA

end Nilpotency

section HahnBanachNilpotency

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Over an `RCLike` scalar field `𝕜` with a normed domain `E`, the elementary multiplication
operator `elementaryMul A B` is nilpotent if and only if at least one of `A` or `B` is
nilpotent. -/
theorem isNilpotent_elementaryMul_iff {A : F →L[𝕜] F} {B : E →L[𝕜] E} :
    IsNilpotent (elementaryMul A B) ↔ IsNilpotent A ∨ IsNilpotent B := by
  refine ⟨fun h ↦ ?_, fun h ↦
    h.elim isNilpotent_elementaryMul_of_left isNilpotent_elementaryMul_of_right⟩
  obtain ⟨n, hn⟩ := h
  by_contra hAB
  push Not at hAB
  have hAn : A ^ n ≠ 0 := fun h0 ↦ hAB.1 ⟨n, h0⟩
  have hBn : B ^ n ≠ 0 := fun h0 ↦ hAB.2 ⟨n, h0⟩
  have hy : ∃ y : F, (A ^ n) y ≠ 0 := by
    by_contra hy; push Not at hy; exact hAn (by ext y; exact hy y)
  have hz : ∃ z : E, (B ^ n) z ≠ 0 := by
    by_contra hz; push Not at hz; exact hBn (by ext z; exact hz z)
  obtain ⟨y, hy⟩ := hy
  obtain ⟨z, hz⟩ := hz
  have hnorm : ‖(B ^ n) z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  obtain ⟨f, _, hf⟩ := exists_dual_vector 𝕜 ((B ^ n) z) hnorm
  have hzero : (elementaryMul A B ^ n) (f.smulRight y) z = 0 := by rw [hn]; rfl
  rw [elementaryMul_pow, elementaryMul_apply_apply, smulRight_apply, map_smul, hf] at hzero
  exact smul_ne_zero (RCLike.ofReal_ne_zero.mpr hnorm) hy hzero

end HahnBanachNilpotency

/-! ## Non-vacuity witnesses -/

section Witnesses

/-- Non-vacuity witness: there exist nonzero endomorphisms `A, B` on `ℂ × ℂ` whose elementary
multiplication operator `elementaryMul A B` is nonzero and nilpotent. -/
theorem exists_isNilpotent_elementaryMul :
    ∃ (A B : ℂ × ℂ →L[ℂ] ℂ × ℂ),
      A ≠ 0 ∧ B ≠ 0 ∧ elementaryMul A B ≠ 0 ∧ IsNilpotent (elementaryMul A B) := by
  let N : ℂ × ℂ →L[ℂ] ℂ × ℂ := (fst ℂ ℂ ℂ).smulRight ((0 : ℂ), (1 : ℂ))
  have hN_ne : N ≠ 0 := by
    intro h0
    have hval : N ((1 : ℂ), (0 : ℂ)) = 0 := by rw [h0]; rfl
    have h1 : (1 : ℂ) = 0 := by simpa [N, smulRight_apply] using congrArg Prod.snd hval
    exact one_ne_zero h1
  have hN2 : N ^ 2 = 0 := by
    ext <;> simp [N, pow_two, smulRight_apply]
  refine ⟨N, ContinuousLinearMap.id ℂ (ℂ × ℂ), hN_ne, ?_, ?_,
    isNilpotent_elementaryMul_of_left ⟨2, hN2⟩⟩
  · intro h0
    have hval : ContinuousLinearMap.id ℂ (ℂ × ℂ) ((1 : ℂ), (0 : ℂ)) = 0 := by rw [h0]; rfl
    exact one_ne_zero (congrArg Prod.fst hval)
  · intro h0
    have hval : elementaryMul N (ContinuousLinearMap.id ℂ (ℂ × ℂ))
        (ContinuousLinearMap.id ℂ (ℂ × ℂ)) ((1 : ℂ), (0 : ℂ)) = 0 := by rw [h0]; rfl
    have h1 : (1 : ℂ) = 0 := by simpa [N, smulRight_apply] using congrArg Prod.snd hval
    exact one_ne_zero h1

/-- Non-vacuity witness: there exist endomorphisms `A, B` on `ℂ × ℂ` whose elementary
multiplication operator `elementaryMul A B` is not nilpotent. -/
theorem exists_not_isNilpotent_elementaryMul :
    ∃ (A B : ℂ × ℂ →L[ℂ] ℂ × ℂ), ¬ IsNilpotent (elementaryMul A B) := by
  refine ⟨ContinuousLinearMap.id ℂ (ℂ × ℂ), ContinuousLinearMap.id ℂ (ℂ × ℂ), ?_⟩
  have hid : elementaryMul (ContinuousLinearMap.id ℂ (ℂ × ℂ))
      (ContinuousLinearMap.id ℂ (ℂ × ℂ)) = 1 :=
    ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
  rw [hid]
  exact not_isNilpotent_one

/-- Non-vacuity witness: there exist endomorphisms `S, T` on `ℂ × ℂ` whose generalized derivation
`genDerivation S T` is nonzero and nilpotent. -/
theorem exists_isNilpotent_genDerivation :
    ∃ (S T : ℂ × ℂ →L[ℂ] ℂ × ℂ),
      genDerivation S T ≠ 0 ∧ IsNilpotent (genDerivation S T) := by
  let N : ℂ × ℂ →L[ℂ] ℂ × ℂ := (fst ℂ ℂ ℂ).smulRight ((0 : ℂ), (1 : ℂ))
  have hN2 : N ^ 2 = 0 := by
    ext <;> simp [N, pow_two, smulRight_apply]
  refine ⟨N, 0, ?_, ?_⟩
  · intro h0
    have hval : genDerivation N 0 (ContinuousLinearMap.id ℂ (ℂ × ℂ)) ((1 : ℂ), (0 : ℂ)) = 0 := by
      rw [h0]; rfl
    have h1 : (1 : ℂ) = 0 := by simpa [N, smulRight_apply] using congrArg Prod.snd hval
    exact one_ne_zero h1
  · exact isNilpotent_genDerivation_of_isNilpotent_sub_smul (c := (0 : ℂ))
      (by rw [zero_smul, sub_zero]; exact ⟨2, hN2⟩)
      (by simp)

/-- Non-vacuity witness: there exist endomorphisms `S, T` on `ℂ × ℂ` whose generalized derivation
`genDerivation S T` is not nilpotent. -/
theorem exists_not_isNilpotent_genDerivation :
    ∃ (S T : ℂ × ℂ →L[ℂ] ℂ × ℂ), ¬ IsNilpotent (genDerivation S T) := by
  refine ⟨ContinuousLinearMap.id ℂ (ℂ × ℂ), 0, ?_⟩
  have hid : genDerivation (ContinuousLinearMap.id ℂ (ℂ × ℂ)) (0 : ℂ × ℂ →L[ℂ] ℂ × ℂ) = 1 :=
    ContinuousLinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun _ ↦ by simp
  rw [hid]
  exact not_isNilpotent_one

end Witnesses

end PaperLib.ContinuousLinearMap
