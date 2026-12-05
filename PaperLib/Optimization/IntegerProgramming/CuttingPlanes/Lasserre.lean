/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.IntegerProgramming.CuttingPlanes.LClosure
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real

/-!
# Lasserre Hierarchy, Moment/Localizing Matrices, and Face Hereditariness

This module develops the 0–1 Lasserre semidefinite hierarchy on finite coordinate spaces `ι → ℝ`
in `namespace PaperLib.Optimization.CuttingPlanes`, together with its intersection-cut (`L`-closure)
interpretation and convex-face hereditary theorem:

1. **Subset index type, moment/localizing matrices, and Laurent's Lemma 5**: `LasserreSubset ι k`,
   `momentMatrix`, `locShift`, `localizingMatrix`, principal submatrix nesting, and Laurent's
   Lemma 5 (`laurent_lemma5_xi`, `laurent_lemma5_one_sub_xi`).
2. **Squarefree linearization and Lasserre relaxations**: `lasserreLinearize`, `laFactor`,
   `lasserreExactLift`, quadratic-form identities for `momentMatrix` and `localizingMatrix`, and
   relaxations `hatLa`, `tildeLa`, and `laSet` containing `integerHull (A.halfspacePolyhedron b)`.
3. **Intersection-cut interpretation, face redundancy, and hereditary theorem**: PSD cones
   `lasserreTmom` and `lasserreTloc`, `tildeLa_eq_lClosure`, `localizingMatrix_eq_zero_of_valid`,
   and hereditary theorems `laSet_convexFace` and `exists_faceMatrix_laSet_eq_inter`.
4. **Non-vacuity witness on `Fin 2 → ℝ`**: `exists_laSet_tighten_and_convexFace_fin_two`.

## Main declarations

- `LasserreSubset`, `momentMatrix`, `isSymm_momentMatrix`, `posSemidef_momentMatrix_le`
- `locShift`, `localizingMatrix`, `isSymm_localizingMatrix`, `localizingMatrix_neg_eq_zero_iff`
- `laurent_lemma5_xi`, `laurent_lemma5_one_sub_xi`
- `lasserreLinearize`, `laFactor`, `lasserreLinearize_laFactor_sq_eq`,
  `lasserreLinearize_laFactor_eq_dotProduct_momentMatrix`,
  `lasserreLinearize_laFactor_mul_affine_eq_dotProduct_localizingMatrix`, `lasserreExactLift`
- `hatLa`, `hatLa_empty_of_empty_polyhedron`, `lasserreLinearize_nonneg_of_valid_affine`,
  `tildeLa`, `tildeLa_subset_hatLa`, `projLa`, `laSet`, `laSet_subset_halfspacePolyhedron`,
  `laSet_subset_unitCube`, `integerHull_subset_laSet`
- `lasserreTmom`, `lasserreTloc`, `lasserreFamily`, `tildeLa_eq_lClosure`,
  `posSemidef_localizingMatrix_of_valid`, `localizingMatrix_eq_zero_of_valid`, `faceMatrix`,
  `faceRhs`, `halfspacePolyhedron_faceMatrix`, `laSet_convexFace`,
  `exists_faceMatrix_laSet_eq_inter`, `exists_laSet_tighten_and_convexFace_fin_two`
-/

public section

open Set
open scoped Matrix

namespace PaperLib.Optimization.CuttingPlanes

/-! ### 1. Subset Index Type, Moment & Localizing Matrices, and Laurent's Lemma 5 -/

/-- Subsets of `ι` of cardinality at most `k`, indexing the order-`k` Lasserre basis. -/
abbrev LasserreSubset (ι : Type*) (k : ℕ) : Type _ := {J : Finset ι // J.card ≤ k}

/-- `LasserreSubset ι k` is always nonempty via `∅`. -/
local instance instNonemptyLasserreSubset (ι : Type*) (k : ℕ) :
    Nonempty (LasserreSubset ι k) := ⟨⟨∅, Nat.zero_le k⟩⟩

private lemma continuous_quadForm {α β : Type*} [Fintype β] [TopologicalSpace α]
    {f : α → Matrix β β ℝ} (hf : Continuous f) (v : β → ℝ) :
    Continuous fun x ↦ v ⬝ᵥ (f x *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec]
  exact continuous_finsetSum Finset.univ fun i _ ↦ continuous_const.mul
    (continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hf)).mul continuous_const)
section MomentMatrix
variable {ι : Type*} [DecidableEq ι]
/-- The order-`s` moment matrix `M_s(y)` for `s ≤ t + 1`, with `(J, J')` entry `y (J ∪ J')`. -/
def momentMatrix (s t : ℕ) (hs : s ≤ t + 1) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    Matrix (LasserreSubset ι s) (LasserreSubset ι s) ℝ := Matrix.of fun J J' ↦ y ⟨J.1 ∪ J'.1,
  (Finset.card_union_le J.1 J'.1).trans (by have := J.2; have := J'.2; omega)⟩

/-- Entrywise evaluation of `momentMatrix`. -/
theorem momentMatrix_apply (s t : ℕ) (hs : s ≤ t + 1)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) (J J' : LasserreSubset ι s) :
    momentMatrix s t hs y J J' = y ⟨J.1 ∪ J'.1,
      (Finset.card_union_le J.1 J'.1).trans (by have := J.2; have := J'.2; omega)⟩ := by rfl

/-- Every moment matrix `momentMatrix s t hs y` is symmetric. -/
theorem isSymm_momentMatrix (s t : ℕ) (hs : s ≤ t + 1) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    (momentMatrix s t hs y).IsSymm :=
  Matrix.ext fun J J' ↦ congrArg y (Subtype.ext (Finset.union_comm J'.1 J.1))

/-- `momentMatrix s t hs` preserves addition. -/
theorem momentMatrix_add (s t : ℕ) (hs : s ≤ t + 1) (y₁ y₂ : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    momentMatrix s t hs (y₁ + y₂) = momentMatrix s t hs y₁ + momentMatrix s t hs y₂ := by
  ext; simp [momentMatrix_apply]

/-- `momentMatrix s t hs` preserves scalar multiplication. -/
theorem momentMatrix_smul (s t : ℕ) (hs : s ≤ t + 1) (c : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    momentMatrix s t hs (c • y) = c • momentMatrix s t hs y := by
  ext; simp [momentMatrix_apply]

/-- `momentMatrix s t hs` maps `0` to `0`. -/
@[simp] theorem momentMatrix_zero (s t : ℕ) (hs : s ≤ t + 1) :
    momentMatrix (ι := ι) s t hs 0 = 0 := by ext; simp [momentMatrix_apply]

/-- `momentMatrix s t hs` is continuous. -/
@[fun_prop] theorem continuous_momentMatrix (s t : ℕ) (hs : s ≤ t + 1) :
    Continuous (momentMatrix (ι := ι) s t hs) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _

/-- Principal submatrix nesting for `momentMatrix` (`s₁ ≤ s₂ ≤ t + 1`). -/
theorem momentMatrix_submatrix_le {s₁ s₂ t : ℕ} (hs₁₂ : s₁ ≤ s₂) (hs₂ : s₂ ≤ t + 1)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    (momentMatrix s₂ t hs₂ y).submatrix (fun J : LasserreSubset ι s₁ ↦ ⟨J.1, J.2.trans hs₁₂⟩)
      (fun J : LasserreSubset ι s₁ ↦ ⟨J.1, J.2.trans hs₁₂⟩) =
      momentMatrix s₁ t (hs₁₂.trans hs₂) y := by ext; rfl

/-- Principal submatrix monotonicity of positive semidefiniteness for `momentMatrix`. -/
theorem posSemidef_momentMatrix_le {s₁ s₂ t : ℕ} (hs₁₂ : s₁ ≤ s₂) {hs₂ : s₂ ≤ t + 1}
    {y : LasserreSubset ι (2 * (t + 1)) → ℝ} (hy : (momentMatrix s₂ t hs₂ y).PosSemidef) :
    (momentMatrix s₁ t (hs₁₂.trans hs₂) y).PosSemidef :=
  momentMatrix_submatrix_le hs₁₂ hs₂ y ▸ hy.submatrix _
end MomentMatrix
section LocalizingMatrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- The shifted pseudo-moment sequence `(b - a · x) * y` on `LasserreSubset ι (2 * t + 1)`. -/
def locShift {t : ℕ} (a : ι → ℝ) (b : ℝ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    LasserreSubset ι (2 * t + 1) → ℝ := fun K ↦ b * y ⟨K.1, K.2.trans (by omega)⟩ -
  ∑ i : ι, a i * y ⟨insert i K.1, (Finset.card_insert_le i K.1).trans (by have := K.2; omega)⟩

/-- Coordinatewise evaluation of `locShift`. -/
theorem locShift_apply {t : ℕ} (a : ι → ℝ) (b : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) (K : LasserreSubset ι (2 * t + 1)) :
    locShift a b y K = b * y ⟨K.1, K.2.trans (by omega)⟩ - ∑ i : ι, a i *
      y ⟨insert i K.1, (Finset.card_insert_le i K.1).trans (by have := K.2; omega)⟩ := by rfl

/-- `locShift` is additive in `(a, b)`. -/
theorem locShift_add_affine {t : ℕ} (a₁ a₂ : ι → ℝ) (b₁ b₂ : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    locShift (a₁ + a₂) (b₁ + b₂) y = locShift a₁ b₁ y + locShift a₂ b₂ y := by
  ext; simp only [locShift_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring

/-- `locShift` is homogeneous in `(a, b)`. -/
theorem locShift_smul_affine {t : ℕ} (c : ℝ) (a : ι → ℝ) (b : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    locShift (c • a) (c * b) y = c • locShift a b y := by
  ext; simp only [locShift_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]; ring

/-- `locShift` negates when `(a, b)` is negated. -/
theorem locShift_neg {t : ℕ} (a : ι → ℝ) (b : ℝ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    locShift (-a) (-b) y = -locShift a b y := by
  ext; simp only [locShift_apply, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]; ring

/-- `locShift a b` is additive in `y`. -/
theorem locShift_add {t : ℕ} (a : ι → ℝ) (b : ℝ) (y₁ y₂ : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    locShift a b (y₁ + y₂) = locShift a b y₁ + locShift a b y₂ := by
  ext; simp only [locShift_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring

/-- `locShift a b` is homogeneous in `y`. -/
theorem locShift_smul {t : ℕ} (a : ι → ℝ) (b : ℝ) (c : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) : locShift a b (c • y) = c • locShift a b y := by
  ext K; simp only [locShift_apply, Pi.smul_apply, smul_eq_mul]
  rw [show (∑ i : ι, a i * (c * y ⟨insert i K.1,
      (Finset.card_insert_le i K.1).trans (by have := K.2; omega)⟩)) =
      c * ∑ i : ι, a i * y ⟨insert i K.1,
        (Finset.card_insert_le i K.1).trans (by have := K.2; omega)⟩ by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

/-- Evaluating `locShift 0 1 y` recovers `y`. -/
theorem locShift_const_one {t : ℕ} (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (K : LasserreSubset ι (2 * t + 1)) :
    locShift 0 1 y K = y ⟨K.1, K.2.trans (by omega)⟩ := by simp [locShift_apply]

/-- `locShift a b` is continuous in `y`. -/
@[fun_prop] theorem continuous_locShift {t : ℕ} (a : ι → ℝ) (b : ℝ) :
    Continuous (locShift (ι := ι) (t := t) a b) :=
  continuous_pi fun _ ↦ (continuous_const.mul (continuous_apply _)).sub
    (continuous_finsetSum Finset.univ fun _ _ ↦ continuous_const.mul (continuous_apply _))

/-- The order-`t` localizing matrix `M_t((b - a · x) * y)`. -/
def localizingMatrix (t : ℕ) (a : ι → ℝ) (b : ℝ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    Matrix (LasserreSubset ι t) (LasserreSubset ι t) ℝ :=
  Matrix.of fun J J' ↦ locShift a b y ⟨J.1 ∪ J'.1,
    (Finset.card_union_le J.1 J'.1).trans (by have := J.2; have := J'.2; omega)⟩

/-- Entrywise evaluation of `localizingMatrix`. -/
theorem localizingMatrix_apply (t : ℕ) (a : ι → ℝ) (b : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) (J J' : LasserreSubset ι t) :
    localizingMatrix t a b y J J' = locShift a b y ⟨J.1 ∪ J'.1,
      (Finset.card_union_le J.1 J'.1).trans (by have := J.2; have := J'.2; omega)⟩ := by rfl

/-- Every localizing matrix `localizingMatrix t a b y` is symmetric. -/
theorem isSymm_localizingMatrix (t : ℕ) (a : ι → ℝ) (b : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) : (localizingMatrix t a b y).IsSymm :=
  Matrix.ext fun J J' ↦ congrArg (locShift a b y) (Subtype.ext (Finset.union_comm J'.1 J.1))

/-- `localizingMatrix t a b` is continuous in `y`. -/
@[fun_prop] theorem continuous_localizingMatrix (t : ℕ) (a : ι → ℝ) (b : ℝ) :
    Continuous (localizingMatrix (ι := ι) t a b) :=
  continuous_pi fun J ↦ continuous_pi fun J' ↦ (continuous_apply ⟨J.1 ∪ J'.1,
    (Finset.card_union_le J.1 J'.1).trans (by have := J.2; have := J'.2; omega)⟩).comp
    (continuous_locShift a b)

/-- `localizingMatrix t a b` preserves addition in `y`. -/
theorem localizingMatrix_add (t : ℕ) (a : ι → ℝ) (b : ℝ)
    (y₁ y₂ : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    localizingMatrix t a b (y₁ + y₂) = localizingMatrix t a b y₁ + localizingMatrix t a b y₂ := by
  ext; rw [localizingMatrix_apply, Matrix.add_apply, locShift_add]; rfl

/-- `localizingMatrix t a b` preserves scalar multiplication in `y`. -/
theorem localizingMatrix_smul (t : ℕ) (a : ι → ℝ) (b : ℝ) (c : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    localizingMatrix t a b (c • y) = c • localizingMatrix t a b y := by
  ext; rw [localizingMatrix_apply, Matrix.smul_apply, locShift_smul]; rfl

/-- `localizingMatrix t a b` maps `0` to `0`. -/
@[simp] theorem localizingMatrix_zero (t : ℕ) (a : ι → ℝ) (b : ℝ) :
    localizingMatrix (ι := ι) t a b 0 = 0 := by ext; simp [localizingMatrix_apply, locShift_apply]

/-- `localizingMatrix t` is additive in `(a, b)`. -/
theorem localizingMatrix_add_affine (t : ℕ) (a₁ a₂ : ι → ℝ) (b₁ b₂ : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) : localizingMatrix t (a₁ + a₂) (b₁ + b₂) y =
      localizingMatrix t a₁ b₁ y + localizingMatrix t a₂ b₂ y := by
  ext; rw [localizingMatrix_apply, Matrix.add_apply, locShift_add_affine]; rfl

/-- `localizingMatrix t` is homogeneous in `(a, b)`. -/
theorem localizingMatrix_smul_affine (t : ℕ) (c : ℝ) (a : ι → ℝ) (b : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    localizingMatrix t (c • a) (c * b) y = c • localizingMatrix t a b y := by
  ext; rw [localizingMatrix_apply, Matrix.smul_apply, locShift_smul_affine]; rfl

/-- `localizingMatrix t` negates when `(a, b)` is negated. -/
theorem localizingMatrix_neg_affine (t : ℕ) (a : ι → ℝ) (b : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    localizingMatrix t (-a) (-b) y = -localizingMatrix t a b y := by
  ext; rw [localizingMatrix_apply, Matrix.neg_apply, locShift_neg]; rfl

/-- For a constant `c`, `localizingMatrix t 0 c y = c • momentMatrix t t _ y`. -/
theorem localizingMatrix_const_mul (t : ℕ) (c : ℝ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    localizingMatrix t 0 c y = c • momentMatrix t t (Nat.le_succ t) y := by
  ext; simp [localizingMatrix_apply, locShift_apply, momentMatrix_apply]

/-- Both `M_t(g * y)` and `M_t((-g) * y)` are positive semidefinite iff `M_t(g * y) = 0`. -/
theorem localizingMatrix_neg_eq_zero_iff (t : ℕ) (a : ι → ℝ) (b : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    ((localizingMatrix t a b y).PosSemidef ∧ (localizingMatrix t (-a) (-b) y).PosSemidef) ↔
      localizingMatrix t a b y = 0 := by
  refine ⟨fun ⟨hpos, hneg⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [localizingMatrix_neg_affine] at hneg; have h := hneg.trace_nonneg
    rw [Matrix.trace_neg] at h
    exact hpos.trace_eq_zero_iff.mp (le_antisymm (by linarith) hpos.trace_nonneg)
  · rw [localizingMatrix_neg_affine, h0, neg_zero]; exact ⟨.zero, .zero⟩

/-- The `(J, J)` diagonal entry of `localizingMatrix t a b y` equals `locShift a b y J`. -/
theorem localizingMatrix_diag_apply (t : ℕ) (a : ι → ℝ) (b : ℝ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) (J : LasserreSubset ι t) :
    localizingMatrix t a b y J J = locShift a b y ⟨J.1, J.2.trans (by omega)⟩ :=
  congrArg (locShift a b y) (Subtype.ext (Finset.union_self J.1))

private lemma insert_sum_dotProduct {t : ℕ} (v : LasserreSubset ι t → ℝ)
    (φ : LasserreSubset ι t → LasserreSubset ι (t + 1)) (f : LasserreSubset ι (t + 1) → ℝ) :
    (fun K ↦ ∑ J : LasserreSubset ι t, if φ J = K then v J else 0) ⬝ᵥ f =
      ∑ J : LasserreSubset ι t, v J * f (φ J) := by
  simp only [dotProduct, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

private lemma quadForm_momentMatrix_lift {t : ℕ} (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (v : LasserreSubset ι t → ℝ) (ψ₁ ψ₂ : LasserreSubset ι t → LasserreSubset ι (t + 1)) :
    (fun K ↦ ∑ J : LasserreSubset ι t, if ψ₁ J = K then v J else 0) ⬝ᵥ
        (momentMatrix (t + 1) t le_rfl y *ᵥ
          fun K ↦ ∑ J : LasserreSubset ι t, if ψ₂ J = K then v J else 0) =
      ∑ J : LasserreSubset ι t, ∑ J' : LasserreSubset ι t,
        v J * v J' * momentMatrix (t + 1) t le_rfl y (ψ₁ J) (ψ₂ J') := by
  rw [insert_sum_dotProduct v ψ₁]
  have hmul (J : LasserreSubset ι t) : (momentMatrix (t + 1) t le_rfl y *ᵥ
        fun K ↦ ∑ J' : LasserreSubset ι t, if ψ₂ J' = K then v J' else 0) (ψ₁ J) =
      ∑ J' : LasserreSubset ι t, v J' * momentMatrix (t + 1) t le_rfl y (ψ₁ J) (ψ₂ J') := by
    change (momentMatrix (t + 1) t le_rfl y (ψ₁ J)) ⬝ᵥ _ = _
    rw [dotProduct_comm, insert_sum_dotProduct v ψ₂]
  simp_rw [hmul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_single_locShift {t : ℕ} (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (i : ι) (S : Finset ι) (hS : S.card ≤ 2 * t) :
    (∑ k : ι, (Pi.single i (1 : ℝ) : ι → ℝ) k * y ⟨insert k S,
        (Finset.card_insert_le k S).trans (by omega)⟩) =
      y ⟨insert i S, (Finset.card_insert_le i S).trans (by omega)⟩ := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun k _ hki ↦ by
    simp [Pi.single_eq_of_ne hki]]; simp

/-- **Laurent's Lemma 5 (variable part)**: if `M_{t+1}(y)` is positive semidefinite, then
`M_t(x_i * y)` is positive semidefinite for every `i : ι`. -/
theorem laurent_lemma5_xi {t : ℕ} {y : LasserreSubset ι (2 * (t + 1)) → ℝ}
    (hy : (momentMatrix (t + 1) t le_rfl y).PosSemidef) (i : ι) :
    (localizingMatrix t (-Pi.single i (1 : ℝ)) 0 y).PosSemidef := by
  have hsymm := isSymm_localizingMatrix t (-Pi.single i (1 : ℝ)) 0 y
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  let φ : LasserreSubset ι t → LasserreSubset ι (t + 1) :=
    fun J ↦ ⟨insert i J.1, (Finset.card_insert_le i J.1).trans (Nat.add_le_add_right J.2 1)⟩
  let w : LasserreSubset ι (t + 1) → ℝ :=
    fun K ↦ ∑ J : LasserreSubset ι t, if φ J = K then v J else 0
  have hquad : v ⬝ᵥ (localizingMatrix t (-Pi.single i (1 : ℝ)) 0 y *ᵥ v) =
      w ⬝ᵥ (momentMatrix (t + 1) t le_rfl y *ᵥ w) := by
    rw [quadForm_momentMatrix_lift y v φ φ]
    simp only [dotProduct, Matrix.mulVec, localizingMatrix_apply, locShift_apply, Pi.neg_apply,
      zero_mul, zero_sub, neg_mul, Finset.sum_neg_distrib, neg_neg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun J' _ ↦ ?_
    rw [sum_single_locShift y i (J.1 ∪ J'.1)
        ((Finset.card_union_le J.1 J'.1).trans (by have := J.2; have := J'.2; omega)),
      momentMatrix_apply, show y ⟨insert i (J.1 ∪ J'.1), (Finset.card_insert_le i _).trans
        (by have := J.2; have := J'.2; have := Finset.card_union_le J.1 J'.1; omega)⟩ =
        y ⟨(φ J).1 ∪ (φ J').1,
          (Finset.card_union_le _ _).trans (by have := (φ J).2; have := (φ J').2; omega)⟩ from
        congrArg y (Subtype.ext (by ext k; simp [φ, Finset.mem_insert, Finset.mem_union]))]; ring
  rw [star_trivial, hquad]; simpa only [star_trivial] using hy.dotProduct_mulVec_nonneg w

/-- **Laurent's Lemma 5 (`1 - x_i` part)**: if `M_{t+1}(y)` is positive semidefinite, then
`M_t((1 - x_i) * y)` is positive semidefinite for every `i : ι`. -/
theorem laurent_lemma5_one_sub_xi {t : ℕ} {y : LasserreSubset ι (2 * (t + 1)) → ℝ}
    (hy : (momentMatrix (t + 1) t le_rfl y).PosSemidef) (i : ι) :
    (localizingMatrix t (Pi.single i (1 : ℝ)) 1 y).PosSemidef := by
  have hsymm := isSymm_localizingMatrix t (Pi.single i (1 : ℝ)) 1 y
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr hsymm) fun v ↦ ?_
  let ιSub : LasserreSubset ι t → LasserreSubset ι (t + 1) :=
    fun J ↦ ⟨J.1, J.2.trans (Nat.le_succ t)⟩
  let φ : LasserreSubset ι t → LasserreSubset ι (t + 1) :=
    fun J ↦ ⟨insert i J.1, (Finset.card_insert_le i J.1).trans (Nat.add_le_add_right J.2 1)⟩
  let vExt : LasserreSubset ι (t + 1) → ℝ :=
    fun K ↦ ∑ J : LasserreSubset ι t, if ιSub J = K then v J else 0
  let w : LasserreSubset ι (t + 1) → ℝ :=
    fun K ↦ ∑ J : LasserreSubset ι t, if φ J = K then v J else 0
  have hquad : v ⬝ᵥ (localizingMatrix t (Pi.single i (1 : ℝ)) 1 y *ᵥ v) =
      (vExt - w) ⬝ᵥ (momentMatrix (t + 1) t le_rfl y *ᵥ (vExt - w)) := by
    rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
      quadForm_momentMatrix_lift y v ιSub ιSub, quadForm_momentMatrix_lift y v ιSub φ,
      quadForm_momentMatrix_lift y v φ ιSub, quadForm_momentMatrix_lift y v φ φ]
    simp only [dotProduct, Matrix.mulVec, localizingMatrix_apply, locShift_apply, one_mul,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ Finset.sum_congr rfl fun J' _ ↦ ?_
    rw [sum_single_locShift y i (J.1 ∪ J'.1)
        ((Finset.card_union_le J.1 J'.1).trans (by have := J.2; have := J'.2; omega))]
    have h00 : momentMatrix (t + 1) t le_rfl y (ιSub J) (ιSub J') = y ⟨J.1 ∪ J'.1,
        (Finset.card_union_le _ _).trans (by have := J.2; have := J'.2; omega)⟩ := rfl
    rw [h00, show momentMatrix (t + 1) t le_rfl y (ιSub J) (φ J') =
        y ⟨insert i (J.1 ∪ J'.1), (Finset.card_insert_le i _).trans
          (by have := J.2; have := J'.2; have := Finset.card_union_le J.1 J'.1; omega)⟩ from
        congrArg y (Subtype.ext (by ext k; simp [ιSub, φ, Finset.mem_insert])),
      show momentMatrix (t + 1) t le_rfl y (φ J) (ιSub J') =
        y ⟨insert i (J.1 ∪ J'.1), (Finset.card_insert_le i _).trans
          (by have := J.2; have := J'.2; have := Finset.card_union_le J.1 J'.1; omega)⟩ from
        congrArg y (Subtype.ext (by ext k; simp [ιSub, φ, Finset.mem_insert])),
      show momentMatrix (t + 1) t le_rfl y (φ J) (φ J') =
        y ⟨insert i (J.1 ∪ J'.1), (Finset.card_insert_le i _).trans
          (by have := J.2; have := J'.2; have := Finset.card_union_le J.1 J'.1; omega)⟩ from
        congrArg y (Subtype.ext (by ext k; simp [φ, Finset.mem_insert]))]; ring
  rw [star_trivial, hquad]; simpa only [star_trivial] using hy.dotProduct_mulVec_nonneg (vExt - w)
end LocalizingMatrix

/-! ### 2. Polynomial Squarefree Linearization and Lasserre Relaxations -/

section SquarefreeLinearization
variable {ι : Type*}

/-- Squarefree pseudo-moment linearization of `p : MvPolynomial ι ℝ`, mapping `c * x^d` with
`|supp(d)| ≤ 2 * (t + 1)` to `c * y_{supp(d)}` and truncating higher-support terms to `0`. -/
noncomputable def lasserreLinearize (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (p : MvPolynomial ι ℝ) : ℝ :=
  p.coeff.sum fun d c ↦ if h : d.support.card ≤ 2 * (t + 1) then c * y ⟨d.support, h⟩ else 0

/-- Definitional equality for `lasserreLinearize`. -/
theorem lasserreLinearize_def (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (p : MvPolynomial ι ℝ) : lasserreLinearize t y p = p.coeff.sum fun d c ↦
      if h : d.support.card ≤ 2 * (t + 1) then c * y ⟨d.support, h⟩ else 0 := by rfl

private lemma lasserreLinearize_term_zero (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (d : ι →₀ ℕ) :
    (if h : d.support.card ≤ 2 * (t + 1) then (0 : ℝ) * y ⟨d.support, h⟩ else 0) = 0 := by
  split_ifs <;> simp

/-- `lasserreLinearize` vanishes at `0`. -/
@[simp] theorem lasserreLinearize_zero (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    lasserreLinearize t y 0 = 0 := by simp [lasserreLinearize_def]

/-- `lasserreLinearize` is additive in `p`. -/
theorem lasserreLinearize_add (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (p q : MvPolynomial ι ℝ) :
    lasserreLinearize t y (p + q) = lasserreLinearize t y p + lasserreLinearize t y q := by
  classical
  rw [lasserreLinearize_def, lasserreLinearize_def, lasserreLinearize_def]
  change (p.coeff + q.coeff).sum _ = _
  exact Finsupp.sum_add_index (fun d _ ↦ lasserreLinearize_term_zero t y d)
    fun _ _ _ _ ↦ by split_ifs <;> ring

/-- `lasserreLinearize` preserves negation in `p`. -/
theorem lasserreLinearize_neg (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (p : MvPolynomial ι ℝ) : lasserreLinearize t y (-p) = -lasserreLinearize t y p := by
  have h := lasserreLinearize_add t y p (-p)
  rw [add_neg_cancel, lasserreLinearize_zero] at h; linarith

/-- `lasserreLinearize` preserves subtraction in `p`. -/
theorem lasserreLinearize_sub (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (p q : MvPolynomial ι ℝ) :
    lasserreLinearize t y (p - q) = lasserreLinearize t y p - lasserreLinearize t y q := by
  rw [sub_eq_add_neg, lasserreLinearize_add, lasserreLinearize_neg, sub_eq_add_neg]

/-- `lasserreLinearize` is homogeneous in `p`. -/
theorem lasserreLinearize_smul (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) (r : ℝ)
    (p : MvPolynomial ι ℝ) : lasserreLinearize t y (r • p) = r * lasserreLinearize t y p := by
  rw [lasserreLinearize_def, lasserreLinearize_def, Finsupp.mul_sum]; change (r • p.coeff).sum _ = _
  rw [Finsupp.sum_smul_index' (fun d ↦ lasserreLinearize_term_zero t y d)]
  exact Finset.sum_congr rfl fun d _ ↦ by
    by_cases h : d.support.card ≤ 2 * (t + 1) <;> simp [h, smul_eq_mul, mul_assoc]

/-- `lasserreLinearize` distributes over finite sums of polynomials. -/
theorem lasserreLinearize_sum {α : Type*} (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (s : Finset α) (f : α → MvPolynomial ι ℝ) :
    lasserreLinearize t y (∑ a ∈ s, f a) = ∑ a ∈ s, lasserreLinearize t y (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lasserreLinearize_add, ih]

/-- Value of `lasserreLinearize` on a monomial. -/
theorem lasserreLinearize_monomial (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (d : ι →₀ ℕ) (c : ℝ) : lasserreLinearize t y (MvPolynomial.monomial d c) =
      if h : d.support.card ≤ 2 * (t + 1) then c * y ⟨d.support, h⟩ else 0 :=
  MvPolynomial.sum_monomial_eq (lasserreLinearize_term_zero t y d)

/-- Value of `lasserreLinearize` on a constant polynomial `C c`. -/
@[simp] theorem lasserreLinearize_C (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) (c : ℝ) :
    lasserreLinearize t y (MvPolynomial.C c) = c * y ⟨∅, Nat.zero_le _⟩ := by
  rw [MvPolynomial.C_apply, lasserreLinearize_monomial, dite_eq_left (by simp)]
  exact congrArg (c * ·) (congrArg y (Subtype.ext (Finsupp.support_zero (α := ι) (M := ℕ))))

/-- Value of `lasserreLinearize` on `1`. -/
@[simp] theorem lasserreLinearize_one (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    lasserreLinearize t y 1 = y ⟨∅, Nat.zero_le _⟩ := by
  rw [← MvPolynomial.C_1, lasserreLinearize_C, one_mul]

/-- Value of `lasserreLinearize` on a variable `X i`. -/
@[simp] theorem lasserreLinearize_X (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) (i : ι) :
    lasserreLinearize t y (MvPolynomial.X i) = y ⟨{i}, by simp; omega⟩ := by
  rw [MvPolynomial.X, lasserreLinearize_monomial]
  have hsupp : (Finsupp.single i 1 : ι →₀ ℕ).support = {i} := Finsupp.support_single i one_ne_zero
  have hcard : (Finsupp.single i 1 : ι →₀ ℕ).support.card ≤ 2 * (t + 1) := by
    rw [hsupp, Finset.card_singleton]; omega
  rw [dite_eq_left hcard, one_mul]; exact congrArg y (Subtype.ext hsupp)

/-- `lasserreLinearize` is additive in `y`. -/
theorem lasserreLinearize_add_y (t : ℕ) (y₁ y₂ : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (p : MvPolynomial ι ℝ) :
    lasserreLinearize t (y₁ + y₂) p = lasserreLinearize t y₁ p + lasserreLinearize t y₂ p := by
  simp only [lasserreLinearize_def, Finsupp.sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [mul_add]

/-- `lasserreLinearize` is homogeneous in `y`. -/
theorem lasserreLinearize_smul_y (t : ℕ) (c : ℝ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (p : MvPolynomial ι ℝ) :
    lasserreLinearize t (c • y) p = c * lasserreLinearize t y p := by
  simp only [lasserreLinearize_def, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp [Pi.smul_apply, smul_eq_mul]; ring

/-- `lasserreLinearize t · p` is continuous in `y`. -/
@[fun_prop] theorem continuous_lasserreLinearize (t : ℕ) (p : MvPolynomial ι ℝ) :
    Continuous fun y : LasserreSubset ι (2 * (t + 1)) → ℝ ↦ lasserreLinearize t y p := by
  simp only [lasserreLinearize_def, Finsupp.sum]; refine continuous_finsetSum p.support fun _ _ ↦ ?_
  split_ifs <;> [exact continuous_const.mul (continuous_apply _); exact continuous_const]

/-- Squarefree product polynomial `∏_{i ∈ J₁} X_i * ∏_{j ∈ J₂} (1 - X_j)`. -/
noncomputable def laFactor (J₁ J₂ : Finset ι) : MvPolynomial ι ℝ :=
  (∏ i ∈ J₁, MvPolynomial.X i) * ∏ j ∈ J₂, (1 - MvPolynomial.X j)

/-- Definitional equality for `laFactor`. -/
theorem laFactor_def (J₁ J₂ : Finset ι) :
    laFactor J₁ J₂ = (∏ i ∈ J₁, MvPolynomial.X i) * ∏ j ∈ J₂, (1 - MvPolynomial.X j) := by rfl

/-- `laFactor ∅ ∅ = 1`. -/
@[simp] theorem laFactor_empty_empty : laFactor (∅ : Finset ι) ∅ = 1 := by simp [laFactor_def]

private lemma lasserreLinearize_X_mul_X_mul (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (i : ι) (r : MvPolynomial ι ℝ) :
    lasserreLinearize t y (MvPolynomial.X i * MvPolynomial.X i * r) =
      lasserreLinearize t y (MvPolynomial.X i * r) := by
  classical
  conv_lhs => rw [r.as_sum, Finset.mul_sum]
  conv_rhs => rw [r.as_sum, Finset.mul_sum]
  rw [lasserreLinearize_sum, lasserreLinearize_sum]; refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [show MvPolynomial.X i * MvPolynomial.X i * MvPolynomial.monomial d (r.coeff d) =
      MvPolynomial.monomial (Finsupp.single i 1 + (Finsupp.single i 1 + d)) (r.coeff d) by
        rw [mul_assoc, ← pow_one (MvPolynomial.X i), MvPolynomial.monomial_single_add,
          MvPolynomial.monomial_single_add],
    show MvPolynomial.X i * MvPolynomial.monomial d (r.coeff d) =
      MvPolynomial.monomial (Finsupp.single i 1 + d) (r.coeff d) by
        rw [← pow_one (MvPolynomial.X i), MvPolynomial.monomial_single_add],
    lasserreLinearize_monomial, lasserreLinearize_monomial]
  have hsupp : (Finsupp.single i 1 + (Finsupp.single i 1 + d)).support =
      (Finsupp.single i 1 + d).support := by
    ext k; simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply]
    by_cases hk : i = k <;> simp [hk]
  split_ifs with h₁ h₂ h₂
  · exact congrArg (r.coeff d * ·) (congrArg y (Subtype.ext hsupp))
  · exact False.elim (h₂ (hsupp ▸ h₁))
  · exact False.elim (h₁ (hsupp.symm ▸ h₂))
  · rfl

/-- Squarefree reduction identity for `lasserreLinearize`: squaring `laFactor J₁ J₂` inside any
product leaves `lasserreLinearize` unchanged. -/
theorem lasserreLinearize_laFactor_sq_eq (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    (J₁ J₂ : Finset ι) (r : MvPolynomial ι ℝ) :
    lasserreLinearize t y (laFactor J₁ J₂ * laFactor J₁ J₂ * r) =
      lasserreLinearize t y (laFactor J₁ J₂ * r) := by
  classical
  have h1sq (j : ι) (q : MvPolynomial ι ℝ) :
      lasserreLinearize t y ((1 - MvPolynomial.X j) * (1 - MvPolynomial.X j) * q) =
        lasserreLinearize t y ((1 - MvPolynomial.X j) * q) := by
    rw [show (1 - MvPolynomial.X j) * (1 - MvPolynomial.X j) * q =
        q - (MvPolynomial.X j * q + MvPolynomial.X j * q) +
          MvPolynomial.X j * MvPolynomial.X j * q by ring,
      show (1 - MvPolynomial.X j) * q = q - MvPolynomial.X j * q by ring,
      lasserreLinearize_add, lasserreLinearize_sub, lasserreLinearize_add, lasserreLinearize_sub,
      lasserreLinearize_X_mul_X_mul]; ring
  have hprod (f : ι → MvPolynomial ι ℝ) (hf : ∀ i q,
      lasserreLinearize t y (f i * f i * q) = lasserreLinearize t y (f i * q))
      (S : Finset ι) (q : MvPolynomial ι ℝ) :
      lasserreLinearize t y ((∏ i ∈ S, f i) * (∏ i ∈ S, f i) * q) =
        lasserreLinearize t y ((∏ i ∈ S, f i) * q) := by
    induction S using Finset.induction generalizing q with
    | empty => simp
    | @insert i S hi ih =>
      rw [Finset.prod_insert hi, show (f i * ∏ k ∈ S, f k) * (f i * ∏ k ∈ S, f k) * q =
          f i * f i * ((∏ k ∈ S, f k) * (∏ k ∈ S, f k) * q) by ring, hf,
        show f i * ((∏ k ∈ S, f k) * (∏ k ∈ S, f k) * q) =
          (∏ k ∈ S, f k) * (∏ k ∈ S, f k) * (f i * q) by ring, ih (f i * q)]; congr 1; ring
  rw [laFactor_def, show ((∏ i ∈ J₁, MvPolynomial.X i) * ∏ j ∈ J₂, (1 - MvPolynomial.X j)) *
      ((∏ i ∈ J₁, MvPolynomial.X i) * ∏ j ∈ J₂, (1 - MvPolynomial.X j)) * r =
      (∏ i ∈ J₁, MvPolynomial.X i) * (∏ i ∈ J₁, MvPolynomial.X i) *
        ((∏ j ∈ J₂, (1 - MvPolynomial.X j)) * (∏ j ∈ J₂, (1 - MvPolynomial.X j)) * r) by ring,
    hprod _ (lasserreLinearize_X_mul_X_mul t y), show (∏ i ∈ J₁, MvPolynomial.X i) *
      ((∏ j ∈ J₂, (1 - MvPolynomial.X j)) * (∏ j ∈ J₂, (1 - MvPolynomial.X j)) * r) =
      (∏ j ∈ J₂, (1 - MvPolynomial.X j)) * (∏ j ∈ J₂, (1 - MvPolynomial.X j)) *
        ((∏ i ∈ J₁, MvPolynomial.X i) * r) by ring, hprod _ h1sq]; congr 1; ring

/-- Coefficient vector on `LasserreSubset ι s` encoding `laFactor J₁ J₂` when `Disjoint J₁ J₂`
and `J₁.card + J₂.card ≤ s`. -/
def laFactorVec [DecidableEq ι] (s : ℕ) (J₁ J₂ : Finset ι) : LasserreSubset ι s → ℝ :=
  fun K ↦ if J₁ ⊆ K.1 ∧ K.1 ⊆ J₁ ∪ J₂ then (-1 : ℝ) ^ (K.1 \ J₁).card else 0

private noncomputable def squarefreePoly [Fintype ι] (s : ℕ) (v : LasserreSubset ι s → ℝ) :
    MvPolynomial ι ℝ := ∑ K : LasserreSubset ι s, MvPolynomial.C (v K) * ∏ i ∈ K.1, MvPolynomial.X i

private lemma laFactor_eq_squarefreePoly [Fintype ι] [DecidableEq ι] {s : ℕ} {J₁ J₂ : Finset ι}
    (hcard : J₁.card + J₂.card ≤ s) (hdisj : Disjoint J₁ J₂) :
    laFactor J₁ J₂ = squarefreePoly s (laFactorVec s J₁ J₂) := by
  rw [laFactor_def, Finset.prod_sub]
  simp only [Finset.prod_const_one, mul_one, Finset.mul_sum, squarefreePoly]
  have hfilt : (∑ K : LasserreSubset ι s,
      MvPolynomial.C (laFactorVec s J₁ J₂ K) * ∏ i ∈ K.1, MvPolynomial.X i) =
      ∑ K ∈ (Finset.univ : Finset (LasserreSubset ι s)).filter (fun K ↦ J₁ ⊆ K.1 ∧ K.1 ⊆ J₁ ∪ J₂),
        MvPolynomial.C ((-1 : ℝ) ^ (K.1 \ J₁).card) * ∏ i ∈ K.1, MvPolynomial.X i := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun K _ ↦ by
      by_cases hK : J₁ ⊆ K.1 ∧ K.1 ⊆ J₁ ∪ J₂ <;> simp [laFactorVec, hK]
  rw [hfilt]; refine Finset.sum_bij (fun S hS ↦ ⟨J₁ ∪ S, (Finset.card_union_le J₁ S).trans
      ((Nat.add_le_add_left (Finset.card_le_card (Finset.mem_powerset.mp hS)) _).trans hcard)⟩)
    (fun S hS ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.subset_union_left,
      Finset.union_subset_union_right (Finset.mem_powerset.mp hS)⟩) (fun S₁ hS₁ S₂ hS₂ heq ↦ by
      have hval : J₁ ∪ S₁ = J₁ ∪ S₂ := congrArg Subtype.val heq
      calc S₁ = (J₁ ∪ S₁) \ J₁ :=
            (Finset.union_sdiff_cancel_left (hdisj.mono_right (Finset.mem_powerset.mp hS₁))).symm
        _ = (J₁ ∪ S₂) \ J₁ := by rw [hval]
        _ = S₂ := Finset.union_sdiff_cancel_left (hdisj.mono_right (Finset.mem_powerset.mp hS₂)))
    (fun K hK ↦ ⟨K.1 \ J₁, Finset.mem_powerset.mpr fun x hx ↦
      (Finset.mem_union.mp ((Finset.mem_filter.mp hK).2.2 (Finset.mem_sdiff.mp hx).1)).resolve_left
        (Finset.mem_sdiff.mp hx).2, Subtype.ext (Finset.union_sdiff_of_subset
        (Finset.mem_filter.mp hK).2.1)⟩) fun S hS ↦ by
      have hd := hdisj.mono_right (Finset.mem_powerset.mp hS); dsimp only
      rw [Finset.union_sdiff_cancel_left hd, Finset.prod_union hd, map_pow, map_neg, map_one]; ring

private lemma prod_X_mul_prod_X (A B : Finset ι) : (∏ i ∈ A, MvPolynomial.X i) *
    (∏ i ∈ B, MvPolynomial.X i) = MvPolynomial.monomial
      (Finsupp.indicator A (fun _ _ ↦ 1) + Finsupp.indicator B (fun _ _ ↦ 1)) (1 : ℝ) := by
  rw [show (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial ι ℝ)) =
      MvPolynomial.monomial (Finsupp.indicator A (fun _ _ ↦ 1)) 1 by
        simpa only [pow_one] using MvPolynomial.prod_X_pow (R := ℝ) (fun _ ↦ 1) A,
    show (∏ i ∈ B, (MvPolynomial.X i : MvPolynomial ι ℝ)) =
      MvPolynomial.monomial (Finsupp.indicator B (fun _ _ ↦ 1)) 1 by
        simpa only [pow_one] using MvPolynomial.prod_X_pow (R := ℝ) (fun _ ↦ 1) B,
    MvPolynomial.monomial_mul_monomial, one_mul]

private lemma support_indicator_add [DecidableEq ι] (A B : Finset ι) :
    (Finsupp.indicator A (fun _ _ ↦ 1) + Finsupp.indicator B (fun _ _ ↦ 1) : ι →₀ ℕ).support =
      A ∪ B := by
  ext k; simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply, Finsupp.indicator_apply,
    Finset.mem_union]; by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB]

/-- For disjoint `J₁, J₂` with `|J₁| + |J₂| ≤ t + 1`, `lasserreLinearize t y (laFactor J₁ J₂)`
equals the quadratic form of `momentMatrix (t + 1) t le_rfl y` at `laFactorVec (t + 1) J₁ J₂`. -/
theorem lasserreLinearize_laFactor_eq_dotProduct_momentMatrix [Fintype ι] [DecidableEq ι] (t : ℕ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) {J₁ J₂ : Finset ι}
    (hcard : J₁.card + J₂.card ≤ t + 1) (hdisj : Disjoint J₁ J₂) :
    lasserreLinearize t y (laFactor J₁ J₂) = laFactorVec (t + 1) J₁ J₂ ⬝ᵥ
      (momentMatrix (t + 1) t le_rfl y *ᵥ laFactorVec (t + 1) J₁ J₂) := by
  have hsq := lasserreLinearize_laFactor_sq_eq t y J₁ J₂ 1; rw [mul_one, mul_one] at hsq
  rw [← hsq, laFactor_eq_squarefreePoly hcard hdisj, squarefreePoly, Finset.sum_mul]
  simp_rw [Finset.mul_sum, lasserreLinearize_sum]
  simp only [dotProduct, Matrix.mulVec, momentMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun K' _ ↦ ?_
  have hcard' : (Finsupp.indicator K.1 (fun _ _ ↦ 1) +
      Finsupp.indicator K'.1 (fun _ _ ↦ 1) : ι →₀ ℕ).support.card ≤ 2 * (t + 1) := by
    rw [support_indicator_add]
    exact (Finset.card_union_le K.1 K'.1).trans (by have := K.2; have := K'.2; omega)
  rw [show (MvPolynomial.C (laFactorVec (t + 1) J₁ J₂ K) * ∏ i ∈ K.1, MvPolynomial.X i) *
      (MvPolynomial.C (laFactorVec (t + 1) J₁ J₂ K') * ∏ i ∈ K'.1, MvPolynomial.X i) =
      (laFactorVec (t + 1) J₁ J₂ K * laFactorVec (t + 1) J₁ J₂ K') •
        ((∏ i ∈ K.1, MvPolynomial.X i) * ∏ i ∈ K'.1, MvPolynomial.X i) by
        rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul]; ring,
    lasserreLinearize_smul, prod_X_mul_prod_X, lasserreLinearize_monomial, dite_eq_left hcard',
    one_mul, show y ⟨_, hcard'⟩ = y ⟨K.1 ∪ K'.1,
      (Finset.card_union_le K.1 K'.1).trans (by have := K.2; have := K'.2; omega)⟩ from
      congrArg y (Subtype.ext (support_indicator_add K.1 K'.1))]; ring

/-- For disjoint `J₁, J₂` with `|J₁| + |J₂| ≤ t`,
`lasserreLinearize t y (laFactor J₁ J₂ * (b - a · x))` equals the quadratic form of
`localizingMatrix t a b y` at `laFactorVec t J₁ J₂`. -/
theorem lasserreLinearize_laFactor_mul_affine_eq_dotProduct_localizingMatrix [Fintype ι]
    [DecidableEq ι] (t : ℕ) (a : ι → ℝ) (b : ℝ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ)
    {J₁ J₂ : Finset ι} (hcard : J₁.card + J₂.card ≤ t) (hdisj : Disjoint J₁ J₂) :
    lasserreLinearize t y
        (laFactor J₁ J₂ * (MvPolynomial.C b - ∑ j : ι, MvPolynomial.C (a j) * MvPolynomial.X j)) =
      laFactorVec t J₁ J₂ ⬝ᵥ (localizingMatrix t a b y *ᵥ laFactorVec t J₁ J₂) := by
  let v := laFactorVec t J₁ J₂
  rw [← lasserreLinearize_laFactor_sq_eq t y J₁ J₂ _, laFactor_eq_squarefreePoly hcard hdisj,
    squarefreePoly, Finset.sum_mul]; simp_rw [Finset.mul_sum, Finset.sum_mul, lasserreLinearize_sum]
  simp only [dotProduct, Matrix.mulVec, localizingMatrix_apply, locShift_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ ↦ Finset.sum_congr rfl fun K' _ ↦ ?_
  have hprod : (MvPolynomial.C (v K) * ∏ i ∈ K.1, MvPolynomial.X i) *
      (MvPolynomial.C (v K') * ∏ i ∈ K'.1, MvPolynomial.X i) *
      (MvPolynomial.C b - ∑ j : ι, MvPolynomial.C (a j) * MvPolynomial.X j) =
      (v K * v K') • (b • ((∏ i ∈ K.1, MvPolynomial.X i) * ∏ i ∈ K'.1, MvPolynomial.X i) -
        ∑ j : ι, a j • (((∏ i ∈ K.1, MvPolynomial.X i) * ∏ i ∈ K'.1, MvPolynomial.X i) *
          MvPolynomial.X j)) := by
    simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.C_mul, mul_sub, Finset.mul_sum]
    exact congrArg₂ Sub.sub (by ring) (Finset.sum_congr rfl fun _ _ ↦ by ring)
  have hK : (K.1 ∪ K'.1).card ≤ 2 * t + 1 :=
    (Finset.card_union_le K.1 K'.1).trans (by have := K.2; have := K'.2; omega)
  have hcard' : (Finsupp.indicator K.1 (fun _ _ ↦ 1) +
      Finsupp.indicator K'.1 (fun _ _ ↦ 1) : ι →₀ ℕ).support.card ≤ 2 * (t + 1) := by
    rw [support_indicator_add]; omega
  rw [hprod, lasserreLinearize_smul, lasserreLinearize_sub, lasserreLinearize_smul,
    lasserreLinearize_sum, prod_X_mul_prod_X, lasserreLinearize_monomial, dite_eq_left hcard',
    one_mul, show y ⟨_, hcard'⟩ = y ⟨K.1 ∪ K'.1, hK.trans (by omega)⟩ from
      congrArg y (Subtype.ext (support_indicator_add K.1 K'.1))]
  have hsum_j : (∑ j : ι, lasserreLinearize t y (a j • (MvPolynomial.monomial
        (Finsupp.indicator K.1 (fun _ _ ↦ 1) + Finsupp.indicator K'.1 (fun _ _ ↦ 1)) (1 : ℝ) *
          MvPolynomial.X j))) = ∑ j : ι, a j * y ⟨insert j (K.1 ∪ K'.1),
        (Finset.card_insert_le j _).trans (by omega)⟩ := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsupp_j : (Finsupp.indicator K.1 (fun _ _ ↦ 1) + Finsupp.indicator K'.1 (fun _ _ ↦ 1) +
        Finsupp.single j 1 : ι →₀ ℕ).support = insert j (K.1 ∪ K'.1) := by
      ext k; simp only [Finsupp.mem_support_iff, Finsupp.coe_add, Pi.add_apply,
        Finsupp.indicator_apply, Finsupp.single_apply, Finset.mem_insert, Finset.mem_union]
      by_cases hA : k ∈ K.1 <;> by_cases hB : k ∈ K'.1 <;> by_cases hj : j = k <;>
        simp [hA, hB, hj, eq_comm]
    have hcard_j : (Finsupp.indicator K.1 (fun _ _ ↦ 1) + Finsupp.indicator K'.1 (fun _ _ ↦ 1) +
        Finsupp.single j 1 : ι →₀ ℕ).support.card ≤ 2 * (t + 1) := by
      rw [hsupp_j]; exact (Finset.card_insert_le j _).trans (by omega)
    rw [lasserreLinearize_smul, ← pow_one (MvPolynomial.X j), ← MvPolynomial.monomial_add_single,
      lasserreLinearize_monomial, dite_eq_left hcard_j, one_mul]
    congr 2; exact Subtype.ext hsupp_j
  rw [hsum_j]; ring

/-- The exact rank-one lift `x ↦ (J ↦ ∏ i ∈ J, x_i)` to `LasserreSubset ι (2 * (t + 1)) → ℝ`. -/
def lasserreExactLift (t : ℕ) (x : ι → ℝ) : LasserreSubset ι (2 * (t + 1)) → ℝ :=
  fun J ↦ ∏ i ∈ J.1, x i

/-- Coordinatewise evaluation of `lasserreExactLift`. -/
theorem lasserreExactLift_apply (t : ℕ) (x : ι → ℝ) (J : LasserreSubset ι (2 * (t + 1))) :
    lasserreExactLift t x J = ∏ i ∈ J.1, x i := by rfl

/-- `lasserreExactLift t x` evaluates to `1` at `∅`. -/
theorem lasserreExactLift_empty (t : ℕ) (x : ι → ℝ) :
    lasserreExactLift t x ⟨∅, Nat.zero_le _⟩ = 1 := by simp [lasserreExactLift_apply]

/-- `lasserreExactLift t x` evaluates to `x i` at `{i}`. -/
theorem lasserreExactLift_singleton (t : ℕ) (x : ι → ℝ) (i : ι) :
    lasserreExactLift t x ⟨{i}, by simp; omega⟩ = x i := by simp [lasserreExactLift_apply]

private lemma prod_union_eq_mul_of_binary [DecidableEq ι] {x : ι → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1)
    (A B : Finset ι) : (∏ i ∈ A ∪ B, x i) = (∏ i ∈ A, x i) * ∏ i ∈ B, x i := by
  rw [← Finset.prod_union_inter]
  have hidem (S T : Finset ι) (hST : S ⊆ T) : (∏ i ∈ T, x i) * (∏ i ∈ S, x i) = ∏ i ∈ T, x i := by
    induction S using Finset.induction with
    | empty => simp
    | @insert a S ha ih =>
      have haT : a ∈ T := hST (Finset.mem_insert_self a S)
      have hsq : x a * x a = x a := by rcases hx a with h0 | h1 <;> [simp [h0]; simp [h1]]
      have hT : (∏ i ∈ T, x i) = x a * ∏ i ∈ T.erase a, x i := (Finset.mul_prod_erase T x haT).symm
      rw [Finset.prod_insert ha, hT, show (x a * ∏ i ∈ T.erase a, x i) * (x a * ∏ i ∈ S, x i) =
          (x a * x a * ∏ i ∈ T.erase a, x i) * ∏ i ∈ S, x i by ring, hsq, ← hT]
      exact ih (Finset.Subset.trans (Finset.subset_insert a S) hST)
  exact (hidem (A ∩ B) (A ∪ B) Finset.inter_subset_union).symm

/-- For binary `x : ι → ℝ`, `momentMatrix (t + 1) t le_rfl (lasserreExactLift t x)` is PSD. -/
theorem posSemidef_momentMatrix_lasserreExactLift [Finite ι] [DecidableEq ι] (t : ℕ) {x : ι → ℝ}
    (hx : ∀ i, x i = 0 ∨ x i = 1) :
    (momentMatrix (t + 1) t le_rfl (lasserreExactLift t x)).PosSemidef := by
  have := Fintype.ofFinite ι; let u : LasserreSubset ι (t + 1) → ℝ := fun J ↦ ∏ i ∈ J.1, x i
  have heq : momentMatrix (t + 1) t le_rfl (lasserreExactLift t x) =
      Matrix.vecMulVec u (star u) := Matrix.ext fun J J' ↦ by
    simp only [momentMatrix_apply, lasserreExactLift_apply, Matrix.vecMulVec_apply, star_trivial]
    exact prod_union_eq_mul_of_binary hx J.1 J'.1
  rw [heq]; exact Matrix.posSemidef_vecMulVec_self_star u

/-- For binary `x : ι → ℝ` with `a ⬝ᵥ x ≤ b`, `localizingMatrix t a b (lasserreExactLift t x)`
is PSD. -/
theorem posSemidef_localizingMatrix_lasserreExactLift [Fintype ι] [DecidableEq ι] (t : ℕ)
    {a : ι → ℝ} {b : ℝ} {x : ι → ℝ} (hx : ∀ i, x i = 0 ∨ x i = 1) (hle : a ⬝ᵥ x ≤ b) :
    (localizingMatrix t a b (lasserreExactLift t x)).PosSemidef := by
  let u : LasserreSubset ι t → ℝ := fun J ↦ ∏ i ∈ J.1, x i
  have heq : localizingMatrix t a b (lasserreExactLift t x) =
      (b - a ⬝ᵥ x) • Matrix.vecMulVec u (star u) := Matrix.ext fun J J' ↦ by
    simp only [localizingMatrix_apply, locShift_apply, lasserreExactLift_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, star_trivial, smul_eq_mul, dotProduct]
    have hsum : (∑ i : ι, a i * ∏ j ∈ insert i (J.1 ∪ J'.1), x j) =
        (∑ i : ι, a i * x i) * ∏ j ∈ J.1 ∪ J'.1, x j := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.singleton_union, prod_union_eq_mul_of_binary hx, Finset.prod_singleton]; ring
    rw [hsum, prod_union_eq_mul_of_binary hx J.1 J'.1]; ring
  rw [heq]; exact (Matrix.posSemidef_vecMulVec_self_star u).smul (sub_nonneg.mpr hle)
end SquarefreeLinearization

section Relaxations

/-- Linear Lasserre relaxation `hatLa t A b`. -/
def hatLa {m ι : Type*} [Fintype ι] (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    Set (LasserreSubset ι (2 * (t + 1)) → ℝ) := {y | y ⟨∅, Nat.zero_le _⟩ = 1 ∧
  (∀ J₁ J₂ : Finset ι, J₁.card + J₂.card ≤ t + 1 → Disjoint J₁ J₂ →
    0 ≤ lasserreLinearize t y (laFactor J₁ J₂)) ∧ ∀ J₁ J₂ : Finset ι, J₁.card + J₂.card ≤ t →
    Disjoint J₁ J₂ → ∀ ℓ : m, 0 ≤ lasserreLinearize t y (laFactor J₁ J₂ *
      (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j))}

/-- Membership characterization for `hatLa`. -/
@[grind =] theorem mem_hatLa_iff {m ι : Type*} [Fintype ι] {t : ℕ}
    {A : Matrix m ι ℝ} {b : m → ℝ} {y : LasserreSubset ι (2 * (t + 1)) → ℝ} :
    y ∈ hatLa t A b ↔ y ⟨∅, Nat.zero_le _⟩ = 1 ∧
      (∀ J₁ J₂ : Finset ι, J₁.card + J₂.card ≤ t + 1 → Disjoint J₁ J₂ →
        0 ≤ lasserreLinearize t y (laFactor J₁ J₂)) ∧
      ∀ J₁ J₂ : Finset ι, J₁.card + J₂.card ≤ t → Disjoint J₁ J₂ → ∀ ℓ : m,
        0 ≤ lasserreLinearize t y (laFactor J₁ J₂ *
          (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j)) := by
            exact Iff.rfl

/-- `hatLa t A b` is convex. -/
theorem convex_hatLa {m ι : Type*} [Fintype ι] (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    Convex ℝ (hatLa t A b) := fun y₁ ⟨h1₀, h1f, h1m⟩ y₂ ⟨h2₀, h2f, h2m⟩ c₁ c₂ hc₁ hc₂ hsum ↦ by
  refine ⟨by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1₀, h2₀]; linarith,
    fun J₁ J₂ hcard hdisj ↦ ?_, fun J₁ J₂ hcard hdisj ℓ ↦ ?_⟩
  · rw [lasserreLinearize_add_y, lasserreLinearize_smul_y, lasserreLinearize_smul_y]
    exact add_nonneg (mul_nonneg hc₁ (h1f J₁ J₂ hcard hdisj))
      (mul_nonneg hc₂ (h2f J₁ J₂ hcard hdisj))
  · rw [lasserreLinearize_add_y, lasserreLinearize_smul_y, lasserreLinearize_smul_y]
    exact add_nonneg (mul_nonneg hc₁ (h1m J₁ J₂ hcard hdisj ℓ))
      (mul_nonneg hc₂ (h2m J₁ J₂ hcard hdisj ℓ))

/-- `hatLa t A b` is closed. -/
theorem isClosed_hatLa {m ι : Type*} [Fintype ι] (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    IsClosed (hatLa t A b) := by
  have heq : hatLa t A b = {y | y ⟨∅, Nat.zero_le _⟩ = 1} ∩
      (⋂ (J₁ : Finset ι) (J₂ : Finset ι) (_ : J₁.card + J₂.card ≤ t + 1)
        (_ : Disjoint J₁ J₂), {y | 0 ≤ lasserreLinearize t y (laFactor J₁ J₂)}) ∩
      (⋂ (J₁ : Finset ι) (J₂ : Finset ι) (_ : J₁.card + J₂.card ≤ t) (_ : Disjoint J₁ J₂)
        (ℓ : m), {y | 0 ≤ lasserreLinearize t y (laFactor J₁ J₂ *
          (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j))}) := by
    ext y; simp only [mem_hatLa_iff, mem_inter_iff, mem_ofPred_eq, mem_iInter]; tauto
  have h1 : IsClosed (⋂ (J₁ : Finset ι) (J₂ : Finset ι) (_ : J₁.card + J₂.card ≤ t + 1)
      (_ : Disjoint J₁ J₂), {y | 0 ≤ lasserreLinearize t y (laFactor J₁ J₂)}) :=
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_le continuous_const (continuous_lasserreLinearize t _)
  have h2 : IsClosed (⋂ (J₁ : Finset ι) (J₂ : Finset ι) (_ : J₁.card + J₂.card ≤ t)
      (_ : Disjoint J₁ J₂) (ℓ : m), {y | 0 ≤ lasserreLinearize t y (laFactor J₁ J₂ *
        (MvPolynomial.C (b ℓ) - ∑ j, MvPolynomial.C (A ℓ j) * MvPolynomial.X j))}) :=
    isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
        isClosed_le continuous_const (continuous_lasserreLinearize t _)
  rw [heq]; exact ((isClosed_eq (continuous_apply _) continuous_const).inter h1).inter h2

private lemma affine_poly_sum {m ι : Type*} [Fintype m] [Fintype ι] (A : Matrix m ι ℝ)
    (b : m → ℝ) (u : m → ℝ) : (∑ ℓ : m, MvPolynomial.C (u ℓ) *
        (MvPolynomial.C (b ℓ) - ∑ j : ι, MvPolynomial.C (A ℓ j) * MvPolynomial.X j)) =
      MvPolynomial.C (u ⬝ᵥ b) - ∑ j : ι, MvPolynomial.C ((Aᵀ *ᵥ u) j) * MvPolynomial.X j := by
  simp only [mul_sub, Finset.sum_sub_distrib, ← MvPolynomial.C_mul, ← map_sum, dotProduct]
  congr 1; simp only [Finset.mul_sum, Matrix.mulVec, dotProduct, Matrix.transpose_apply, map_sum,
    Finset.sum_mul, MvPolynomial.C_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- When `A.halfspacePolyhedron b = ∅`, the linear Lasserre relaxation `hatLa t A b` is empty. -/
theorem hatLa_empty_of_empty_polyhedron {m ι : Type*} [Finite m] [Fintype ι] {t : ℕ}
    {A : Matrix m ι ℝ} {b : m → ℝ} (hempty : A.halfspacePolyhedron b = ∅) : hatLa t A b = ∅ := by
  have := Fintype.ofFinite m; rw [Set.eq_empty_iff_forall_notMem]; intro y hy
  have hno : ¬ ∃ x : ι → ℝ, A *ᵥ x ≤ b := fun ⟨x, hx⟩ ↦ by
    have hxP : x ∈ A.halfspacePolyhedron b := Matrix.mem_halfspacePolyhedron_iff.mpr hx
    rw [hempty] at hxP; exact hxP
  obtain ⟨w, hw0, hAw, hwb⟩ : ∃ w : m → ℝ, 0 ≤ w ∧ Aᵀ *ᵥ w = 0 ∧ w ⬝ᵥ b < 0 := by
    by_contra hdual; exact hno ((A.exists_mulVec_le_iff_not_exists_dual b).mpr hdual)
  rw [mem_hatLa_iff] at hy; have hsum : 0 ≤ lasserreLinearize t y (∑ ℓ : m, MvPolynomial.C (w ℓ) *
      (MvPolynomial.C (b ℓ) - ∑ j : ι, MvPolynomial.C (A ℓ j) * MvPolynomial.X j)) := by
    rw [lasserreLinearize_sum]; refine Finset.sum_nonneg fun ℓ _ ↦ ?_
    rw [← MvPolynomial.smul_eq_C_mul, lasserreLinearize_smul]
    have hℓ := hy.2.2 ∅ ∅ (by simp) (Finset.disjoint_empty_left ∅) ℓ
    rw [laFactor_empty_empty, one_mul] at hℓ; exact mul_nonneg (hw0 ℓ) hℓ
  rw [affine_poly_sum, hAw] at hsum
  simp only [Pi.zero_apply, map_zero, zero_mul, Finset.sum_const_zero, sub_zero,
    lasserreLinearize_C, hy.1, mul_one] at hsum; linarith

/-- By Farkas duality, for any `y ∈ hatLa t A b` and any valid inequality `c ⬝ᵥ x ≤ δ` on
`A.halfspacePolyhedron b`, `lasserreLinearize t y (laFactor J₁ J₂ * (δ - c · x)) ≥ 0` whenever
`J₁, J₂` are disjoint with `|J₁| + |J₂| ≤ t`. -/
theorem lasserreLinearize_nonneg_of_valid_affine {m ι : Type*} [Finite m] [Fintype ι] {t : ℕ}
    {A : Matrix m ι ℝ} {b : m → ℝ} {y : LasserreSubset ι (2 * (t + 1)) → ℝ} (hy : y ∈ hatLa t A b)
    {c : ι → ℝ} {δ : ℝ} (hvalid : ∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ) {J₁ J₂ : Finset ι}
    (hcard : J₁.card + J₂.card ≤ t) (hdisj : Disjoint J₁ J₂) : 0 ≤ lasserreLinearize t y
      (laFactor J₁ J₂ * (MvPolynomial.C δ - ∑ j, MvPolynomial.C (c j) * MvPolynomial.X j)) := by
  have := Fintype.ofFinite m; have hne : ∃ x : ι → ℝ, A *ᵥ x ≤ b := by
    by_contra hno; have hemp : A.halfspacePolyhedron b = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hno ⟨x, Matrix.mem_halfspacePolyhedron_iff.mp hx⟩
    exact (by rwa [← hatLa_empty_of_empty_polyhedron hemp] : y ∈ (∅ : Set _))
  obtain ⟨u, hu0, hAu, hub⟩ := (Matrix.farkas_affine hne c δ).mp fun x hx ↦
    hvalid x (Matrix.mem_halfspacePolyhedron_iff.mpr hx)
  rw [show MvPolynomial.C δ - ∑ j : ι, MvPolynomial.C (c j) * MvPolynomial.X j =
      MvPolynomial.C (δ - u ⬝ᵥ b) + ∑ ℓ : m, MvPolynomial.C (u ℓ) *
        (MvPolynomial.C (b ℓ) - ∑ j : ι, MvPolynomial.C (A ℓ j) * MvPolynomial.X j) by
        rw [affine_poly_sum A b u, hAu, map_sub]; ring,
    mul_add, Finset.mul_sum, lasserreLinearize_add, lasserreLinearize_sum]
  rw [mem_hatLa_iff] at hy; refine add_nonneg ?_ (Finset.sum_nonneg fun ℓ _ ↦ ?_)
  · rw [mul_comm (laFactor J₁ J₂), ← MvPolynomial.smul_eq_C_mul, lasserreLinearize_smul]
    exact mul_nonneg (sub_nonneg.mpr hub) (hy.2.1 J₁ J₂ (by omega) hdisj)
  · rw [show laFactor J₁ J₂ * (MvPolynomial.C (u ℓ) *
        (MvPolynomial.C (b ℓ) - ∑ j : ι, MvPolynomial.C (A ℓ j) * MvPolynomial.X j)) =
        u ℓ • (laFactor J₁ J₂ *
          (MvPolynomial.C (b ℓ) - ∑ j : ι, MvPolynomial.C (A ℓ j) * MvPolynomial.X j)) by
      rw [MvPolynomial.smul_eq_C_mul]; ring, lasserreLinearize_smul]
    exact mul_nonneg (hu0 ℓ) (hy.2.2 J₁ J₂ hcard hdisj ℓ)

/-- Semidefinite Lasserre relaxation `tildeLa t A b`. -/
def tildeLa {m ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    Set (LasserreSubset ι (2 * (t + 1)) → ℝ) :=
  {y | y ⟨∅, Nat.zero_le _⟩ = 1 ∧ (momentMatrix (t + 1) t le_rfl y).PosSemidef ∧
    ∀ ℓ : m, (localizingMatrix t (A ℓ) (b ℓ) y).PosSemidef}

/-- Membership characterization for `tildeLa`. -/
@[grind =] theorem mem_tildeLa_iff {m ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {A : Matrix m ι ℝ} {b : m → ℝ} {y : LasserreSubset ι (2 * (t + 1)) → ℝ} :
    y ∈ tildeLa t A b ↔ y ⟨∅, Nat.zero_le _⟩ = 1 ∧ (momentMatrix (t + 1) t le_rfl y).PosSemidef ∧
      ∀ ℓ : m, (localizingMatrix t (A ℓ) (b ℓ) y).PosSemidef := by exact Iff.rfl

/-- `tildeLa t A b` is convex. -/
theorem convex_tildeLa {m ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ) (A : Matrix m ι ℝ)
    (b : m → ℝ) : Convex ℝ (tildeLa t A b) := by
  rintro y₁ ⟨h1₀, h1m, h1l⟩ y₂ ⟨h2₀, h2m, h2l⟩ c₁ c₂ hc₁ hc₂ hsum
  refine ⟨by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1₀, h2₀]; linarith, ?_,
    fun ℓ ↦ ?_⟩
  · rw [momentMatrix_add, momentMatrix_smul, momentMatrix_smul]
    exact (h1m.smul hc₁).add (h2m.smul hc₂)
  · rw [localizingMatrix_add, localizingMatrix_smul, localizingMatrix_smul]
    exact ((h1l ℓ).smul hc₁).add ((h2l ℓ).smul hc₂)

/-- `tildeLa t A b` is closed. -/
theorem isClosed_tildeLa {m ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ) (A : Matrix m ι ℝ)
    (b : m → ℝ) : IsClosed (tildeLa t A b) := by
  have heq : tildeLa t A b = {y | y ⟨∅, Nat.zero_le _⟩ = 1} ∩ (⋂ v : LasserreSubset ι (t + 1) → ℝ,
      {y | 0 ≤ v ⬝ᵥ (momentMatrix (t + 1) t le_rfl y *ᵥ v)}) ∩ (⋂ (ℓ : m)
      (v : LasserreSubset ι t → ℝ), {y | 0 ≤ v ⬝ᵥ (localizingMatrix t (A ℓ) (b ℓ) y *ᵥ v)}) := by
    ext y; simp only [mem_tildeLa_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
      Matrix.isHermitian_iff_isSymm, isSymm_momentMatrix, isSymm_localizingMatrix, true_and,
      star_trivial, mem_inter_iff, mem_ofPred_eq, mem_iInter]; tauto
  rw [heq]; exact ((isClosed_eq (continuous_apply _) continuous_const).inter
    (isClosed_iInter fun v ↦ isClosed_le continuous_const
      (continuous_quadForm (continuous_momentMatrix (t + 1) t le_rfl) v))).inter
    (isClosed_iInter fun ℓ ↦ isClosed_iInter fun v ↦ isClosed_le continuous_const
      (continuous_quadForm (continuous_localizingMatrix t (A ℓ) (b ℓ)) v))

/-- The semidefinite relaxation `tildeLa t A b` is contained in `hatLa t A b`. -/
theorem tildeLa_subset_hatLa {m ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ) (A : Matrix m ι ℝ)
    (b : m → ℝ) : tildeLa t A b ⊆ hatLa t A b := by
  rintro y ⟨hy₀, hymom, hyloc⟩
  refine mem_hatLa_iff.mpr ⟨hy₀, fun J₁ J₂ hcard hdisj ↦ ?_, fun J₁ J₂ hcard hdisj ℓ ↦ ?_⟩
  · rw [lasserreLinearize_laFactor_eq_dotProduct_momentMatrix t y hcard hdisj]
    simpa only [star_trivial] using hymom.dotProduct_mulVec_nonneg (laFactorVec (t + 1) J₁ J₂)
  · rw [lasserreLinearize_laFactor_mul_affine_eq_dotProduct_localizingMatrix t (A ℓ) (b ℓ) y
      hcard hdisj]
    simpa only [star_trivial] using (hyloc ℓ).dotProduct_mulVec_nonneg (laFactorVec t J₁ J₂)

/-- Coordinate projection `y ↦ (i ↦ y {i})`. -/
def projLa {ι : Type*} (t : ℕ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) : ι → ℝ :=
  fun i ↦ y ⟨{i}, by simp; omega⟩

/-- Coordinatewise evaluation of `projLa`. -/
@[grind =] theorem projLa_apply {ι : Type*} (t : ℕ)
    (y : LasserreSubset ι (2 * (t + 1)) → ℝ) (i : ι) :
    projLa t y i = y ⟨{i}, by simp; omega⟩ := by rfl

/-- `projLa t` preserves addition. -/
theorem projLa_add {ι : Type*} (t : ℕ) (y₁ y₂ : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    projLa t (y₁ + y₂) = projLa t y₁ + projLa t y₂ := by rfl

/-- `projLa t` preserves scalar multiplication. -/
theorem projLa_smul {ι : Type*} (t : ℕ) (c : ℝ) (y : LasserreSubset ι (2 * (t + 1)) → ℝ) :
    projLa t (c • y) = c • projLa t y := by rfl

/-- `projLa t` is a left inverse to `lasserreExactLift t`. -/
@[simp] theorem projLa_lasserreExactLift {ι : Type*} (t : ℕ) (x : ι → ℝ) :
    projLa t (lasserreExactLift t x) = x := by ext i; simp [projLa_apply, lasserreExactLift_apply]

/-- The order-`t` Lasserre relaxation `La_t(A, b) ⊆ ℝ^ι`, defined as the projection of
`tildeLa t A b`. -/
def laSet {m ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    Set (ι → ℝ) := {x | ∃ y ∈ tildeLa t A b, projLa t y = x}

/-- Membership characterization for `laSet`. -/
@[grind =] theorem mem_laSet_iff {m ι : Type*} [Fintype ι] [DecidableEq ι] {t : ℕ}
    {A : Matrix m ι ℝ} {b : m → ℝ} {x : ι → ℝ} :
    x ∈ laSet t A b ↔ ∃ y ∈ tildeLa t A b, projLa t y = x := by exact Iff.rfl

/-- `laSet t A b` is convex. -/
theorem convex_laSet {m ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ) (A : Matrix m ι ℝ)
    (b : m → ℝ) : Convex ℝ (laSet t A b) := by
  rintro x₁ ⟨y₁, hy₁, rfl⟩ x₂ ⟨y₂, hy₂, rfl⟩ c₁ c₂ hc₁ hc₂ h
  exact ⟨c₁ • y₁ + c₂ • y₂, convex_tildeLa t A b hy₁ hy₂ hc₁ hc₂ h, rfl⟩

/-- Every point of `laSet t A b` lies in `A.halfspacePolyhedron b`. -/
theorem laSet_subset_halfspacePolyhedron {m ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ)
    (A : Matrix m ι ℝ) (b : m → ℝ) : laSet t A b ⊆ A.halfspacePolyhedron b := by
  rintro x ⟨y, hy, rfl⟩; rw [Matrix.mem_halfspacePolyhedron_iff]; intro ℓ
  have hdiag := (hy.2.2 ℓ).diag_nonneg (i := ⟨∅, Nat.zero_le _⟩)
  rw [localizingMatrix_diag_apply, locShift_apply, hy.1, mul_one] at hdiag
  change A ℓ ⬝ᵥ projLa t y ≤ b ℓ
  have hdot : A ℓ ⬝ᵥ projLa t y = ∑ i : ι, A ℓ i * y ⟨insert i ∅, by simp; omega⟩ := rfl
  rw [hdot]; linarith

/-- Every point of `laSet t A b` lies in `[0, 1]^ι`. -/
theorem laSet_subset_unitCube {m ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ)
    (A : Matrix m ι ℝ) (b : m → ℝ) : ∀ x ∈ laSet t A b, ∀ i : ι, 0 ≤ x i ∧ x i ≤ 1 := by
  rintro x ⟨y, hy, rfl⟩ i
  have h1 := (laurent_lemma5_xi hy.2.1 i).diag_nonneg (i := ⟨∅, Nat.zero_le _⟩)
  have h2 := (laurent_lemma5_one_sub_xi hy.2.1 i).diag_nonneg (i := ⟨∅, Nat.zero_le _⟩)
  rw [localizingMatrix_diag_apply, locShift_apply] at h1 h2
  have hs (c : ℝ) : (∑ j : ι, (c • Pi.single i (1 : ℝ) : ι → ℝ) j *
      y ⟨insert j ∅, by simp; omega⟩) = c * projLa t y i := by
    rw [Finset.sum_eq_single i]
    · simp only [Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one, projLa_apply]; rfl
    · intro j _ hji; simp [Pi.single_eq_of_ne hji]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have h1' := hs (-1); simp only [neg_one_smul, neg_one_mul] at h1'
  have h2' := hs 1; simp only [one_smul, one_mul] at h2'
  rw [h1', zero_mul, zero_sub, neg_neg] at h1; rw [h2', hy.1, one_mul] at h2
  exact ⟨h1, by linarith⟩

/-- When `A.halfspacePolyhedron b ⊆ [0, 1]^ι`, `integerHull (A.halfspacePolyhedron b)` is
contained in `laSet t A b`. -/
theorem integerHull_subset_laSet {m ι : Type*} [Fintype ι] [DecidableEq ι] (t : ℕ)
    {A : Matrix m ι ℝ} {b : m → ℝ}
    (h01 : ∀ x ∈ A.halfspacePolyhedron b, ∀ i : ι, 0 ≤ x i ∧ x i ≤ 1) :
    integerHull (A.halfspacePolyhedron b) ⊆ laSet t A b := by
  rw [integerHull_def]; refine convexHull_min (fun x ⟨hxP, hxint⟩ ↦ ?_) (convex_laSet t A b)
  have hxbin : ∀ i : ι, x i = 0 ∨ x i = 1 := fun i ↦ by
    obtain ⟨z, hz⟩ := mem_intPoints_iff.mp hxint i; obtain ⟨h0, h1⟩ := h01 x hxP i
    have hz0 : (0 : ℤ) ≤ z := by exact_mod_cast hz ▸ h0
    have hz1 : z ≤ (1 : ℤ) := by exact_mod_cast hz ▸ h1
    rcases show z = 0 ∨ z = 1 by omega with rfl | rfl <;>
      [exact Or.inl (by simpa using hz.symm); exact Or.inr (by simpa using hz.symm)]
  exact ⟨lasserreExactLift t x, ⟨lasserreExactLift_empty t x,
    posSemidef_momentMatrix_lasserreExactLift t hxbin, fun ℓ ↦
      posSemidef_localizingMatrix_lasserreExactLift t hxbin
        ((Matrix.mem_halfspacePolyhedron_iff.mp hxP) ℓ)⟩, projLa_lasserreExactLift t x⟩
end Relaxations

/-! ### 3. Intersection-Cut Interpretation, Face Redundancy, and Hereditary Property -/

section Tmom

/-- Closed convex cone of pseudo-moments `y` with `momentMatrix (t + 1) t le_rfl y ⪰ 0`. -/
def lasserreTmom (ι : Type*) [DecidableEq ι] (t : ℕ) :
    Set (LasserreSubset ι (2 * (t + 1)) → ℝ) := {y | (momentMatrix (t + 1) t le_rfl y).PosSemidef}

variable {ι : Type*} [DecidableEq ι]
/-- Membership characterization for `lasserreTmom`. -/
@[simp, grind =] theorem mem_lasserreTmom_iff {t : ℕ} {y : LasserreSubset ι (2 * (t + 1)) → ℝ} :
    y ∈ lasserreTmom ι t ↔ (momentMatrix (t + 1) t le_rfl y).PosSemidef := by exact Iff.rfl

/-- `lasserreTmom ι t` is convex. -/
theorem convex_lasserreTmom (t : ℕ) : Convex ℝ (lasserreTmom ι t) := fun _ h₁ _ h₂ _ _ c₁ c₂ _ ↦ by
  rw [mem_lasserreTmom_iff, momentMatrix_add, momentMatrix_smul, momentMatrix_smul]
  exact (h₁.smul c₁).add (h₂.smul c₂)

/-- `0 ∈ lasserreTmom ι t`. -/
theorem zero_mem_lasserreTmom (t : ℕ) :
    (0 : LasserreSubset ι (2 * (t + 1)) → ℝ) ∈ lasserreTmom ι t := by
  rw [mem_lasserreTmom_iff, momentMatrix_zero]; exact Matrix.PosSemidef.zero

/-- `lasserreTmom ι t` is closed. -/
theorem isClosed_lasserreTmom [Finite ι] (t : ℕ) : IsClosed (lasserreTmom ι t) := by
  have := Fintype.ofFinite ι; have heq : lasserreTmom ι t = ⋂ v : LasserreSubset ι (t + 1) → ℝ,
      {y | 0 ≤ v ⬝ᵥ (momentMatrix (t + 1) t le_rfl y *ᵥ v)} := by
    ext y; simp only [mem_lasserreTmom_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
      Matrix.isHermitian_iff_isSymm, isSymm_momentMatrix, true_and, star_trivial, mem_iInter,
      mem_ofPred_eq]
  rw [heq]; exact isClosed_iInter fun v ↦
    isClosed_le continuous_const (continuous_quadForm (continuous_momentMatrix (t + 1) t le_rfl) v)

/-- For convex `C`, the `L`-closure over `halfspaceDisjointFamily (lasserreTmom ι t)` is
`C ∩ lasserreTmom ι t`. -/
theorem lClosure_halfspaceDisjointFamily_lasserreTmom [Finite ι] (t : ℕ)
    {C : Set (LasserreSubset ι (2 * (t + 1)) → ℝ)} (hC : Convex ℝ C) :
    lClosure (halfspaceDisjointFamily (lasserreTmom ι t)) C = C ∩ lasserreTmom ι t := by
  have := Fintype.ofFinite ι
  exact lClosure_halfspaceDisjointFamily_eq_of_nonempty (convex_lasserreTmom t)
    (isClosed_lasserreTmom t) ⟨0, zero_mem_lasserreTmom t⟩ hC
end Tmom

section IntersectionCutAndHereditary
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Closed convex cone of pseudo-moments `y` with `localizingMatrix t a b y ⪰ 0`. -/
def lasserreTloc (t : ℕ) (a : ι → ℝ) (b : ℝ) : Set (LasserreSubset ι (2 * (t + 1)) → ℝ) :=
  {y | (localizingMatrix t a b y).PosSemidef}

/-- Membership characterization for `lasserreTloc`. -/
@[simp, grind =] theorem mem_lasserreTloc_iff {t : ℕ} {a : ι → ℝ} {b : ℝ}
    {y : LasserreSubset ι (2 * (t + 1)) → ℝ} :
    y ∈ lasserreTloc t a b ↔ (localizingMatrix t a b y).PosSemidef := by exact Iff.rfl

/-- `lasserreTloc t a b` is convex. -/
theorem convex_lasserreTloc (t : ℕ) (a : ι → ℝ) (b : ℝ) : Convex ℝ (lasserreTloc t a b) := fun
    _ h₁ _ h₂ _ _ c₁ c₂ _ ↦ by
  rw [mem_lasserreTloc_iff, localizingMatrix_add, localizingMatrix_smul, localizingMatrix_smul]
  exact (h₁.smul c₁).add (h₂.smul c₂)

/-- `lasserreTloc t a b` is closed. -/
theorem isClosed_lasserreTloc (t : ℕ) (a : ι → ℝ) (b : ℝ) : IsClosed (lasserreTloc t a b) := by
  have heq : lasserreTloc t a b = ⋂ v : LasserreSubset ι t → ℝ,
      {y | 0 ≤ v ⬝ᵥ (localizingMatrix t a b y *ᵥ v)} := by
    ext y; simp only [mem_lasserreTloc_iff, Matrix.posSemidef_iff_dotProduct_mulVec,
      Matrix.isHermitian_iff_isSymm, isSymm_localizingMatrix, true_and, star_trivial, mem_iInter,
      mem_ofPred_eq]
  rw [heq]; exact isClosed_iInter fun v ↦
    isClosed_le continuous_const (continuous_quadForm (continuous_localizingMatrix t a b) v)

/-- `0 ∈ lasserreTloc t a b`. -/
theorem zero_mem_lasserreTloc (t : ℕ) (a : ι → ℝ) (b : ℝ) :
    (0 : LasserreSubset ι (2 * (t + 1)) → ℝ) ∈ lasserreTloc t a b := by
  rw [mem_lasserreTloc_iff, localizingMatrix_zero]; exact Matrix.PosSemidef.zero

/-- For convex `C`, the `L`-closure over `halfspaceDisjointFamily (lasserreTloc t a b)` is
`C ∩ lasserreTloc t a b`. -/
theorem lClosure_halfspaceDisjointFamily_lasserreTloc (t : ℕ) (a : ι → ℝ) (b : ℝ)
    {C : Set (LasserreSubset ι (2 * (t + 1)) → ℝ)} (hC : Convex ℝ C) :
    lClosure (halfspaceDisjointFamily (lasserreTloc t a b)) C = C ∩ lasserreTloc t a b :=
  lClosure_halfspaceDisjointFamily_eq_of_nonempty (convex_lasserreTloc t a b)
    (isClosed_lasserreTloc t a b) ⟨0, zero_mem_lasserreTloc t a b⟩ hC

/-- Combined intersection-cut family enforcing `M_{t+1}(y) ⪰ 0` and
`M_t((b_ℓ - A_ℓ x) * y) ⪰ 0`. -/
def lasserreFamily {m : Type*} (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    Set (Set (LasserreSubset ι (2 * (t + 1)) → ℝ)) := halfspaceDisjointFamily (lasserreTmom ι t) ∪
  ⋃ ℓ : m, halfspaceDisjointFamily (lasserreTloc t (A ℓ) (b ℓ))

/-- Membership characterization for `lasserreFamily`. -/
@[grind =] theorem mem_lasserreFamily_iff {m : Type*} {t : ℕ}
    {A : Matrix m ι ℝ} {b : m → ℝ} {L : Set (LasserreSubset ι (2 * (t + 1)) → ℝ)} :
    L ∈ lasserreFamily t A b ↔ L ∈ halfspaceDisjointFamily (lasserreTmom ι t) ∨
      ∃ ℓ : m, L ∈ halfspaceDisjointFamily (lasserreTloc t (A ℓ) (b ℓ)) := by
  simp [lasserreFamily]

/-- **PSD strengthening characterization**: `lClosure (lasserreFamily t A b) (hatLa t A b) =
tildeLa t A b`. -/
theorem tildeLa_eq_lClosure {m : Type*} (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ) :
    lClosure (lasserreFamily t A b) (hatLa t A b) = tildeLa t A b := by
  rw [lasserreFamily, lClosure_union,
    lClosure_halfspaceDisjointFamily_lasserreTmom t (convex_hatLa t A b)]
  refine Subset.antisymm (fun y ⟨hy1, hy2⟩ ↦ ?_) (fun y hy ↦ ?_)
  · refine ⟨(mem_hatLa_iff.mp hy1.1).1, mem_lasserreTmom_iff.mp hy1.2, fun ℓ ↦ ?_⟩
    have hℓ :
        y ∈ lClosure (halfspaceDisjointFamily (lasserreTloc t (A ℓ) (b ℓ))) (hatLa t A b) := by
      rw [mem_lClosure_iff] at hy2 ⊢; exact ⟨hy2.1, fun L hL ↦ hy2.2 L (mem_iUnion.mpr ⟨ℓ, hL⟩)⟩
    rw [lClosure_halfspaceDisjointFamily_lasserreTloc t (A ℓ) (b ℓ) (convex_hatLa t A b)] at hℓ
    exact mem_lasserreTloc_iff.mp hℓ.2
  · have hyhat : y ∈ hatLa t A b := tildeLa_subset_hatLa t A b hy
    refine ⟨⟨hyhat, mem_lasserreTmom_iff.mpr hy.2.1⟩, mem_lClosure_iff.mpr ⟨hyhat, ?_⟩⟩
    intro L hL; obtain ⟨ℓ, hLℓ⟩ := mem_iUnion.mp hL
    have hmem : y ∈ hatLa t A b ∩ lasserreTloc t (A ℓ) (b ℓ) :=
      ⟨hyhat, mem_lasserreTloc_iff.mpr (hy.2.2 ℓ)⟩
    rw [← lClosure_halfspaceDisjointFamily_lasserreTloc t (A ℓ) (b ℓ) (convex_hatLa t A b),
      mem_lClosure_iff] at hmem; exact hmem.2 L hLℓ

/-- For `y ∈ tildeLa t A b` and `c ⬝ᵥ x ≤ δ` valid on `A.halfspacePolyhedron b`,
`localizingMatrix t c δ y` is positive semidefinite. -/
theorem posSemidef_localizingMatrix_of_valid {m : Type*} [Finite m] {t : ℕ}
    {A : Matrix m ι ℝ} {b : m → ℝ} {y : LasserreSubset ι (2 * (t + 1)) → ℝ}
    (hy : y ∈ tildeLa t A b) {c : ι → ℝ} {δ : ℝ}
    (hvalid : ∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ) :
    (localizingMatrix t c δ y).PosSemidef := by
  have := Fintype.ofFinite m; have hne : ∃ x : ι → ℝ, A *ᵥ x ≤ b := by
    by_contra hno
    have hemp : A.halfspacePolyhedron b = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      hno ⟨x, Matrix.mem_halfspacePolyhedron_iff.mp hx⟩
    exact (by rw [← hatLa_empty_of_empty_polyhedron hemp]; exact tildeLa_subset_hatLa t A b hy :
      y ∈ (∅ : Set _))
  obtain ⟨u, hu0, hAu, hub⟩ := (Matrix.farkas_affine hne c δ).mp fun x hx ↦
    hvalid x (Matrix.mem_halfspacePolyhedron_iff.mpr hx)
  have hdecom : localizingMatrix t c δ y = (δ - u ⬝ᵥ b) • momentMatrix t t (Nat.le_succ t) y +
      ∑ ℓ : m, u ℓ • localizingMatrix t (A ℓ) (b ℓ) y := Matrix.ext fun J J' ↦ by
    have hK : (J.1 ∪ J'.1).card ≤ 2 * t + 1 :=
      (Finset.card_union_le J.1 J'.1).trans (by have := J.2; have := J'.2; omega)
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      localizingMatrix_apply, momentMatrix_apply, locShift_apply]
    have hmul_b : (δ - u ⬝ᵥ b) * y ⟨J.1 ∪ J'.1, hK.trans (by omega)⟩ +
        ∑ ℓ : m, u ℓ * (b ℓ * y ⟨J.1 ∪ J'.1, hK.trans (by omega)⟩) =
        δ * y ⟨J.1 ∪ J'.1, hK.trans (by omega)⟩ := by
      rw [show (∑ ℓ : m, u ℓ * (b ℓ * y ⟨J.1 ∪ J'.1, hK.trans (by omega)⟩)) =
        (u ⬝ᵥ b) * y ⟨J.1 ∪ J'.1, hK.trans (by omega)⟩ by
          simp only [dotProduct, Finset.sum_mul, mul_assoc]]; ring
    have hmul_A : ∑ ℓ : m, u ℓ * ∑ j : ι, A ℓ j *
          y ⟨insert j (J.1 ∪ J'.1), (Finset.card_insert_le j _).trans (by omega)⟩ = ∑ j : ι, c j *
          y ⟨insert j (J.1 ∪ J'.1), (Finset.card_insert_le j _).trans (by omega)⟩ := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hcj : c j = ∑ ℓ : m, u ℓ * A ℓ j := by
        rw [← hAu, Matrix.mulVec, dotProduct]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
      rw [hcj, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [mul_sub, Finset.sum_sub_distrib]; linarith
  rw [hdecom]; exact ((posSemidef_momentMatrix_le (Nat.le_succ t) hy.2.1).smul
    (sub_nonneg.mpr hub)).add (Matrix.posSemidef_sum Finset.univ fun ℓ _ ↦ (hy.2.2 ℓ).smul (hu0 ℓ))

/-- **Face-redundancy lemma**: if `y ∈ tildeLa t A b`, `c ⬝ᵥ x ≤ δ` is valid on
`A.halfspacePolyhedron b`, and `locShift c δ y J = 0` for all `J : LasserreSubset ι t`, then
`localizingMatrix t c δ y = 0`. -/
theorem localizingMatrix_eq_zero_of_valid {m : Type*} [Finite m] {t : ℕ}
    {A : Matrix m ι ℝ} {b : m → ℝ} {y : LasserreSubset ι (2 * (t + 1)) → ℝ}
    (hy : y ∈ tildeLa t A b) {c : ι → ℝ} {δ : ℝ}
    (hvalid : ∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ)
    (hdiag : ∀ J : LasserreSubset ι t, locShift c δ y ⟨J.1, J.2.trans (by omega)⟩ = 0) :
    localizingMatrix t c δ y = 0 :=
  (posSemidef_localizingMatrix_of_valid hy hvalid).trace_eq_zero_iff.mp <|
    Finset.sum_eq_zero fun J _ ↦ by simpa [localizingMatrix_diag_apply] using hdiag J

omit [Fintype ι] [DecidableEq ι] in
/-- Adjoin an equality `c ⬝ᵥ x = δ` (as `c ⬝ᵥ x ≤ δ` and `(-c) ⬝ᵥ x ≤ -δ`) to `A`. -/
def faceMatrix {m : Type*} (A : Matrix m ι ℝ) (c : ι → ℝ) : Matrix (m ⊕ Bool) ι ℝ :=
  Matrix.of (Sum.elim A fun flag ↦ if flag then c else -c)

omit [Fintype ι] [DecidableEq ι] in
/-- Row `Sum.inl ℓ` of `faceMatrix A c` is `A ℓ`. -/
@[simp] theorem faceMatrix_inl {m : Type*} (A : Matrix m ι ℝ) (c : ι → ℝ) (ℓ : m) :
    faceMatrix A c (Sum.inl ℓ) = A ℓ := by rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Row `Sum.inr true` of `faceMatrix A c` is `c`. -/
@[simp] theorem faceMatrix_inr_true {m : Type*} (A : Matrix m ι ℝ) (c : ι → ℝ) :
    faceMatrix A c (Sum.inr true) = c := by rfl

omit [Fintype ι] [DecidableEq ι] in
/-- Row `Sum.inr false` of `faceMatrix A c` is `-c`. -/
@[simp] theorem faceMatrix_inr_false {m : Type*} (A : Matrix m ι ℝ) (c : ι → ℝ) :
    faceMatrix A c (Sum.inr false) = -c := by rfl

/-- Adjoin `δ` and `-δ` corresponding to `faceMatrix A c`. -/
def faceRhs {m : Type*} (b : m → ℝ) (δ : ℝ) : m ⊕ Bool → ℝ :=
  Sum.elim b fun flag ↦ if flag then δ else -δ

/-- Entry `Sum.inl ℓ` of `faceRhs b δ` is `b ℓ`. -/
@[simp] theorem faceRhs_inl {m : Type*} (b : m → ℝ) (δ : ℝ) (ℓ : m) :
    faceRhs b δ (Sum.inl ℓ) = b ℓ := by rfl

/-- Entry `Sum.inr true` of `faceRhs b δ` is `δ`. -/
@[simp] theorem faceRhs_inr_true {m : Type*} (b : m → ℝ) (δ : ℝ) :
    faceRhs b δ (Sum.inr true) = δ := by rfl

/-- Entry `Sum.inr false` of `faceRhs b δ` is `-δ`. -/
@[simp] theorem faceRhs_inr_false {m : Type*} (b : m → ℝ) (δ : ℝ) :
    faceRhs b δ (Sum.inr false) = -δ := by rfl

omit [DecidableEq ι] in
/-- The halfspace polyhedron of `(faceMatrix A c, faceRhs b δ)` is
`A.halfspacePolyhedron b ∩ {x | c ⬝ᵥ x = δ}`. -/
theorem halfspacePolyhedron_faceMatrix {m : Type*} (A : Matrix m ι ℝ) (b : m → ℝ)
    (c : ι → ℝ) (δ : ℝ) : (faceMatrix A c).halfspacePolyhedron (faceRhs b δ) =
      A.halfspacePolyhedron b ∩ {x | c ⬝ᵥ x = δ} := by
  ext x; simp only [Matrix.mem_halfspacePolyhedron_iff, Pi.le_def, Sum.forall, Bool.forall_bool,
    Matrix.mulVec, faceMatrix_inl, faceMatrix_inr_true, faceMatrix_inr_false, faceRhs_inl,
    faceRhs_inr_true, faceRhs_inr_false, mem_inter_iff, mem_ofPred_eq]
  change (∀ ℓ, A ℓ ⬝ᵥ x ≤ b ℓ) ∧ (-c) ⬝ᵥ x ≤ -δ ∧ c ⬝ᵥ x ≤ δ ↔ (∀ ℓ, A ℓ ⬝ᵥ x ≤ b ℓ) ∧ c ⬝ᵥ x = δ
  rw [neg_dotProduct, neg_le_neg_iff]
  exact ⟨fun ⟨hA, hge, hle⟩ ↦ ⟨hA, le_antisymm hle hge⟩, fun ⟨hA, heq⟩ ↦ ⟨hA, heq.ge, heq.le⟩⟩

private lemma locShift_eq_zero_of_valid_and_root {m : Type*} [Finite m] {t : ℕ}
    {A : Matrix m ι ℝ} {b : m → ℝ} {y : LasserreSubset ι (2 * (t + 1)) → ℝ}
    (hy : y ∈ tildeLa t A b) {c : ι → ℝ} {δ : ℝ}
    (hvalid : ∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ) (hroot : c ⬝ᵥ projLa t y = δ) :
    ∀ J : LasserreSubset ι t, locShift c δ y ⟨J.1, J.2.trans (by omega)⟩ = 0 := by
  have hpsd := posSemidef_localizingMatrix_of_valid hy hvalid
  have hfin (S : Finset ι) (hS : S.card ≤ t) : locShift c δ y ⟨S, hS.trans (by omega)⟩ = 0 := by
    induction S using Finset.induction with
    | empty =>
      rw [locShift_apply, hy.1, mul_one]
      have hdot : c ⬝ᵥ projLa t y = ∑ j : ι, c j * y ⟨insert j ∅, by simp; omega⟩ := rfl
      rw [← hdot, hroot, sub_self]
    | @insert i S _hi ih =>
      have hS0 : S.card ≤ t := (Finset.card_le_card (Finset.subset_insert i S)).trans hS
      let J₀ : LasserreSubset ι t := ⟨S, hS0⟩; let J₁ : LasserreSubset ι t := ⟨insert i S, hS⟩
      have hv : star (Pi.single J₀ (1 : ℝ)) ⬝ᵥ
          (localizingMatrix t c δ y *ᵥ Pi.single J₀ (1 : ℝ)) = 0 := by
        simpa [star_trivial, dotProduct_single, localizingMatrix_diag_apply] using ih hS0
      have hcol : localizingMatrix t c δ y J₁ J₀ = 0 := by
        simpa using congrFun (hpsd.dotProduct_mulVec_zero_iff.mp hv) J₁
      rw [localizingMatrix_apply] at hcol
      rw [show locShift c δ y ⟨insert i S, hS.trans (by omega)⟩ =
          locShift c δ y ⟨J₁.1 ∪ J₀.1,
            (Finset.card_union_le J₁.1 J₀.1).trans (by have := J₁.2; have := J₀.2; omega)⟩ from
          congrArg (locShift c δ y) (Subtype.ext (by ext k; simp [J₀, J₁])), hcol]
  exact fun J ↦ hfin J.1 J.2

/-- **Lasserre hereditary theorem**: if `(c, δ)` exposes a face `F` of
`A.halfspacePolyhedron b`, then `laSet t (faceMatrix A c) (faceRhs b δ) = laSet t A b ∩ F`. -/
theorem laSet_convexFace {m : Type*} [Finite m] (t : ℕ) (A : Matrix m ι ℝ) (b : m → ℝ)
    {F : Set (ι → ℝ)} {c : ι → ℝ} {δ : ℝ} (hvalid : ∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ)
    (hF : F = A.halfspacePolyhedron b ∩ {x | c ⬝ᵥ x = δ}) :
    laSet t (faceMatrix A c) (faceRhs b δ) = laSet t A b ∩ F := by
  refine Subset.antisymm (fun x hx ↦ ?_) (fun x ⟨hxla, hxF⟩ ↦ ?_)
  · have hxP := laSet_subset_halfspacePolyhedron t (faceMatrix A c) (faceRhs b δ) hx
    rw [halfspacePolyhedron_faceMatrix, ← hF] at hxP; obtain ⟨y, hy, rfl⟩ := hx
    exact ⟨⟨y, ⟨hy.1, hy.2.1, fun ℓ ↦ hy.2.2 (Sum.inl ℓ)⟩, rfl⟩, hxP⟩
  · rw [hF] at hxF; obtain ⟨_, hcx⟩ := hxF; obtain ⟨y, hy, rfl⟩ := hxla
    have hzero := localizingMatrix_eq_zero_of_valid hy hvalid
      (locShift_eq_zero_of_valid_and_root hy hvalid hcx)
    refine ⟨y, ⟨hy.1, hy.2.1, fun r ↦ ?_⟩, rfl⟩
    rcases r with ℓ | flag
    · exact hy.2.2 ℓ
    · cases flag
      · rw [faceMatrix_inr_false, faceRhs_inr_false, localizingMatrix_neg_affine, hzero, neg_zero]
        exact .zero
      · rw [faceMatrix_inr_true, faceRhs_inr_true, hzero]; exact .zero

/-- **Existential hereditary theorem**: for every convex face `F` of `A.halfspacePolyhedron b`,
there exists an exposing inequality `(c, δ)` such that
`laSet t (faceMatrix A c) (faceRhs b δ) = laSet t A b ∩ F`. -/
theorem exists_faceMatrix_laSet_eq_inter {m : Type*} [Finite m] (t : ℕ)
    (A : Matrix m ι ℝ) (b : m → ℝ) {F : Set (ι → ℝ)}
    (hF : Set.IsConvexFace (A.halfspacePolyhedron b) F) :
    ∃ (c : ι → ℝ) (δ : ℝ), (∀ x ∈ A.halfspacePolyhedron b, c ⬝ᵥ x ≤ δ) ∧
      F = A.halfspacePolyhedron b ∩ {x | c ⬝ᵥ x = δ} ∧
      laSet t (faceMatrix A c) (faceRhs b δ) = laSet t A b ∩ F := by
  rcases F.eq_empty_or_nonempty with rfl | hFne
  · exact ⟨0, 1, fun _ _ ↦ by simp, by ext x; simp,
      laSet_convexFace t A b (fun _ _ ↦ by simp) (by ext x; simp)⟩
  · obtain ⟨c, δ, hvalid, hF_eq⟩ :=
      exists_exposing_hyperplane_of_isConvexFace_halfspacePolyhedron A b hF hFne
    exact ⟨c, δ, hvalid, hF_eq, laSet_convexFace t A b hvalid hF_eq⟩
end IntersectionCutAndHereditary

/-! ### 4. Non-Vacuity Witnesses on `Fin 2 → ℝ` -/

section Witnesses

private noncomputable def lasserreWitnessA : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of ![![-1, 0], ![1, 0], ![0, -1], ![0, 1], ![1, 1]]

private noncomputable def lasserreWitnessB : Fin 5 → ℝ | 0 | 2 => 0 | 1 | 3 => 1 | 4 => 3 / 2

private lemma lasserreWitnessA_halfspacePolyhedron :
    lasserreWitnessA.halfspacePolyhedron lasserreWitnessB =
      {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 + x 1 ≤ 3 / 2} := by
  ext x; rw [Matrix.mem_halfspacePolyhedron_iff]
  refine ⟨fun h ↦ ?_, fun ⟨hx0, hx01, hx1, hx11, hsum⟩ i ↦ ?_⟩
  · have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3; have h4 := h 4
    norm_num [lasserreWitnessA, lasserreWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      at h0 h1 h2 h3 h4; exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  · fin_cases i <;>
      norm_num [lasserreWitnessA, lasserreWitnessB, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;>
      linarith

private lemma three_quarters_mem_laSet_zero :
    (![3 / 4, 3 / 4] : Fin 2 → ℝ) ∈ laSet 0 lasserreWitnessA lasserreWitnessB := by
  let x : Fin 2 → ℝ := ![3 / 4, 3 / 4]; let y := lasserreExactLift 0 x
  refine ⟨y, ⟨lasserreExactLift_empty 0 x, ?_, fun ℓ ↦ ?_⟩, projLa_lasserreExactLift 0 x⟩
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.isHermitian_iff_isSymm.mpr (isSymm_momentMatrix 1 0 le_rfl y)) fun v ↦ ?_
    let J₀ : LasserreSubset (Fin 2) 1 := ⟨∅, by simp⟩
    let J₁ : LasserreSubset (Fin 2) 1 := ⟨{0}, by simp⟩
    let J₂ : LasserreSubset (Fin 2) 1 := ⟨{1}, by simp⟩
    have huniv : (Finset.univ : Finset (LasserreSubset (Fin 2) 1)) = {J₀, J₁, J₂} := by
      ext ⟨S, hS⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
      · exfalso; have hsub : ({0, 1} : Finset (Fin 2)) ⊆ S := fun a ha ↦ by
          fin_cases a <;> simp [h0, h1] at ha ⊢
        have := Finset.card_le_card hsub; rw [Finset.card_pair (by decide)] at this; omega
      · exact Or.inr (Or.inl (Subtype.ext (by ext a; fin_cases a <;> simp [J₁, h0, h1])))
      · exact Or.inr (Or.inr (Subtype.ext (by ext a; fin_cases a <;> simp [J₂, h0, h1])))
      · exact Or.inl (Subtype.ext (by ext a; fin_cases a <;> simp [J₀, h0, h1]))
    have hJ01 : J₀ ≠ J₁ := fun h ↦ by simpa [J₀, J₁] using congrArg Subtype.val h
    have hJ02 : J₀ ≠ J₂ := fun h ↦ by simpa [J₀, J₂] using congrArg Subtype.val h
    have hJ12 : J₁ ≠ J₂ := fun h ↦ by
      have : (0 : Fin 2) ∈ J₂.1 := (congrArg Subtype.val h) ▸ Finset.mem_singleton_self 0
      simp [J₂] at this
    have hsum3 (f : LasserreSubset (Fin 2) 1 → ℝ) : (∑ J, f J) = f J₀ + f J₁ + f J₂ := by
      rw [huniv, Finset.sum_insert (by simp [hJ01, hJ02]), Finset.sum_pair hJ12, add_assoc]
    have hrow (J : LasserreSubset (Fin 2) 1) : (momentMatrix 1 0 le_rfl y *ᵥ v) J =
        momentMatrix 1 0 le_rfl y J J₀ * v J₀ + momentMatrix 1 0 le_rfl y J J₁ * v J₁ +
          momentMatrix 1 0 le_rfl y J J₂ * v J₂ :=
      hsum3 fun J' ↦ momentMatrix 1 0 le_rfl y J J' * v J'
    have hquad : star v ⬝ᵥ (momentMatrix 1 0 le_rfl y *ᵥ v) =
        (v J₀ + (3 / 4 : ℝ) * v J₁ + (3 / 4 : ℝ) * v J₂) ^ 2 +
          (3 / 16 : ℝ) * (v J₁) ^ 2 + (3 / 16 : ℝ) * (v J₂) ^ 2 := by
      rw [star_trivial, dotProduct, hsum3, hrow J₀, hrow J₁, hrow J₂]
      simp only [momentMatrix_apply, y, lasserreExactLift_apply]
      have h12 : ∏ i ∈ J₁.1 ∪ J₂.1, x i = 9 / 16 := by
        rw [show J₁.1 ∪ J₂.1 = ({0, 1} : Finset (Fin 2)) by rfl,
          Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]; norm_num [x]
      rw [show ∏ i ∈ J₀.1 ∪ J₀.1, x i = 1 by simp [J₀],
        show ∏ i ∈ J₀.1 ∪ J₁.1, x i = 3 / 4 by simp [J₀, J₁, x],
        show ∏ i ∈ J₀.1 ∪ J₂.1, x i = 3 / 4 by simp [J₀, J₂, x],
        Finset.union_comm J₁.1 J₀.1, show ∏ i ∈ J₀.1 ∪ J₁.1, x i = 3 / 4 by simp [J₀, J₁, x],
        show ∏ i ∈ J₁.1 ∪ J₁.1, x i = 3 / 4 by simp [J₁, x], h12,
        Finset.union_comm J₂.1 J₀.1, show ∏ i ∈ J₀.1 ∪ J₂.1, x i = 3 / 4 by simp [J₀, J₂, x],
        Finset.union_comm J₂.1 J₁.1, h12,
        show ∏ i ∈ J₂.1 ∪ J₂.1, x i = 3 / 4 by simp [J₂, x]]; ring
    rw [hquad]; positivity
  · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_iff_isSymm.mpr
      (isSymm_localizingMatrix 0 (lasserreWitnessA ℓ) (lasserreWitnessB ℓ) y)) fun v ↦ ?_
    let J₀ : LasserreSubset (Fin 2) 0 := ⟨∅, le_rfl⟩
    have huniv : (Finset.univ : Finset (LasserreSubset (Fin 2) 0)) = {J₀} := by
      ext J; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subtype.ext (Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero J.2))
    simp only [star_trivial, dotProduct, Matrix.mulVec, huniv, Finset.sum_singleton,
      localizingMatrix_diag_apply, locShift_apply, y]
    have hdot : (∑ i : Fin 2, lasserreWitnessA ℓ i * lasserreExactLift 0 x
        ⟨insert i J₀.1, by simp [J₀]⟩) = (lasserreWitnessA *ᵥ x) ℓ :=
      Finset.sum_congr rfl fun i _ ↦ congrArg (lasserreWitnessA ℓ i * ·)
        (by change (∏ j ∈ insert i J₀.1, x j) = x i; simp [J₀])
    rw [show lasserreExactLift 0 x ⟨J₀.1, by simp [J₀]⟩ = 1 by
      simp [lasserreExactLift_apply, J₀], mul_one, hdot]
    have hxP : x ∈ lasserreWitnessA.halfspacePolyhedron lasserreWitnessB := by
      rw [lasserreWitnessA_halfspacePolyhedron]; simp [x]; norm_num
    nlinarith [sq_nonneg (v J₀), sub_nonneg.mpr ((Matrix.mem_halfspacePolyhedron_iff.mp hxP) ℓ)]

private lemma three_quarters_notMem_laSet_one :
    (![3 / 4, 3 / 4] : Fin 2 → ℝ) ∉ laSet 1 lasserreWitnessA lasserreWitnessB := by
  rintro ⟨y, hy, hproj⟩; have hy0 : y ⟨∅, Nat.zero_le _⟩ = 1 := hy.1
  have hy_x0 : y ⟨{0}, by simp⟩ = 3 / 4 := by simpa [projLa_apply] using congrFun hproj 0
  have hy_x1 : y ⟨{1}, by simp⟩ = 3 / 4 := by simpa [projLa_apply] using congrFun hproj 1
  let J₀ : LasserreSubset (Fin 2) 1 := ⟨∅, by simp⟩
  let J₁ : LasserreSubset (Fin 2) 1 := ⟨{0}, by simp⟩
  let J₂ : LasserreSubset (Fin 2) 1 := ⟨{1}, by simp⟩
  have hdiag0 : localizingMatrix 1 (lasserreWitnessA 4) (lasserreWitnessB 4) y J₀ J₀ = 0 := by
    rw [localizingMatrix_diag_apply, locShift_apply, hy0, mul_one, Fin.sum_univ_two,
      show y ⟨insert 0 J₀.1, by simp [J₀]⟩ = 3 / 4 from hy_x0,
      show y ⟨insert 1 J₀.1, by simp [J₀]⟩ = 3 / 4 from hy_x1]
    norm_num [lasserreWitnessA, lasserreWitnessB]
  have hv0 : star (Pi.single J₀ (1 : ℝ)) ⬝ᵥ
      (localizingMatrix 1 (lasserreWitnessA 4) (lasserreWitnessB 4) y *ᵥ Pi.single J₀ (1 : ℝ)) =
      0 := by simpa [star_trivial, dotProduct_single] using hdiag0
  have hcol0 : localizingMatrix 1 (lasserreWitnessA 4) (lasserreWitnessB 4) y J₁ J₀ = 0 := by
    simpa using congrFun ((hy.2.2 4).dotProduct_mulVec_zero_iff.mp hv0) J₁
  rw [localizingMatrix_apply, locShift_apply, Fin.sum_univ_two] at hcol0
  have hJ10 : J₁.1 ∪ J₀.1 = {0} := by simp [J₀, J₁]
  have h01_eq : insert 1 (J₁.1 ∪ J₀.1) = ({0, 1} : Finset (Fin 2)) := by
    rw [hJ10]; ext a; fin_cases a <;> simp
  have hy_01 : y ⟨({0, 1} : Finset (Fin 2)), by simp⟩ = 3 / 8 := by
    rw [(congrArg y (Subtype.ext hJ10)).trans hy_x0,
      (congrArg y (Subtype.ext (by simp [hJ10]))).trans hy_x0,
      show y ⟨insert 1 (J₁.1 ∪ J₀.1), by rw [h01_eq]; simp⟩ =
        y ⟨({0, 1} : Finset (Fin 2)), by simp⟩ from congrArg y (Subtype.ext h01_eq)] at hcol0
    norm_num [lasserreWitnessA, lasserreWitnessB] at hcol0; linarith
  let a₀ : Fin 2 → ℝ := Pi.single 0 1
  have hpsd0 : (localizingMatrix 1 a₀ 1 y).PosSemidef := laurent_lemma5_one_sub_xi hy.2.1 0
  let v : LasserreSubset (Fin 2) 1 → ℝ := fun J ↦ if J = J₀ then 3 else if J = J₂ then -2 else 0
  have hquad_nn := hpsd0.dotProduct_mulVec_nonneg v
  have hJ02 : J₀ ≠ J₂ := fun h ↦ by simpa [J₀, J₂] using congrArg Subtype.val h
  have hsum_v (f : LasserreSubset (Fin 2) 1 → ℝ) : v ⬝ᵥ f = 3 * f J₀ - 2 * f J₂ := by
    rw [dotProduct, ← Finset.sum_subset (Finset.subset_univ {J₀, J₂}) fun J _ hJ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hJ
      simp [v, hJ.1, hJ.2], Finset.sum_pair hJ02]; simp [v, hJ02.symm]; ring
  have hrow (J : LasserreSubset (Fin 2) 1) : (localizingMatrix 1 a₀ 1 y *ᵥ v) J =
      3 * localizingMatrix 1 a₀ 1 y J J₀ - 2 * localizingMatrix 1 a₀ 1 y J J₂ := by
    change (localizingMatrix 1 a₀ 1 y J) ⬝ᵥ v = _; rw [dotProduct_comm, hsum_v]
  rw [star_trivial, hsum_v, hrow J₀, hrow J₂,
    (isSymm_localizingMatrix 1 a₀ 1 y).apply J₀ J₂] at hquad_nn
  have h00_loc : localizingMatrix 1 a₀ 1 y J₀ J₀ = 1 / 4 := by
    rw [localizingMatrix_diag_apply, locShift_apply, hy0, one_mul, Fin.sum_univ_two]
    have h0' : y ⟨insert 0 J₀.1, by simp [J₀]⟩ = 3 / 4 := hy_x0; simp [a₀, h0']; norm_num
  have h02_loc : localizingMatrix 1 a₀ 1 y J₀ J₂ = 3 / 8 := by
    rw [localizingMatrix_apply, locShift_apply, one_mul, Fin.sum_univ_two]
    have h1' : y ⟨J₀.1 ∪ J₂.1, by simp [J₀, J₂]⟩ = 3 / 4 :=
      (congrArg y (Subtype.ext (by simp [J₀, J₂]))).trans hy_x1
    have h2' : y ⟨insert 0 (J₀.1 ∪ J₂.1), by simp [J₀, J₂]⟩ = 3 / 8 :=
      (congrArg y (Subtype.ext (by ext a; fin_cases a <;> simp [J₀, J₂]))).trans hy_01
    simp only [a₀, Pi.single_eq_same, one_mul, h1', h2',
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_mul, add_zero]; norm_num
  have h22_loc : localizingMatrix 1 a₀ 1 y J₂ J₂ = 3 / 8 := by
    rw [localizingMatrix_diag_apply, locShift_apply, one_mul, Fin.sum_univ_two]
    have h1' : y ⟨J₂.1, by simp [J₂]⟩ = 3 / 4 := hy_x1
    have h2' : y ⟨insert 0 J₂.1, by simp [J₂]⟩ = 3 / 8 :=
      (congrArg y (Subtype.ext (by ext a; fin_cases a <;> simp [J₂]))).trans hy_01
    simp only [a₀, Pi.single_eq_same, one_mul, h1', h2',
      Pi.single_eq_of_ne (by decide : (1 : Fin 2) ≠ 0), zero_mul, add_zero]; norm_num
  rw [h00_loc, h02_loc, h22_loc] at hquad_nn; norm_num at hquad_nn

/-- Concrete non-vacuity witness on `Fin 2 → ℝ`: on the clipped unit square
`P = {x ∈ [0, 1]^2 | x 0 + x 1 ≤ 3 / 2}`, `laSet 1 A b` strictly tightens `laSet 0 A b` (removing
`![3 / 4, 3 / 4]`), retains `integerHull P`, and commutes with the 1-dimensional convex face
`F = {x ∈ P | x 1 = 0}`. -/
theorem exists_laSet_tighten_and_convexFace_fin_two :
    ∃ (A : Matrix (Fin 5) (Fin 2) ℝ) (b : Fin 5 → ℝ) (F : Set (Fin 2 → ℝ)),
      (∀ x ∈ A.halfspacePolyhedron b, ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1) ∧
      Set.IsConvexFace (A.halfspacePolyhedron b) F ∧
      (![3 / 4, 3 / 4] : Fin 2 → ℝ) ∈ A.halfspacePolyhedron b ∧
      (![3 / 4, 3 / 4] : Fin 2 → ℝ) ∈ laSet 0 A b ∧
      (![3 / 4, 3 / 4] : Fin 2 → ℝ) ∉ laSet 1 A b ∧ laSet 1 A b ≠ laSet 0 A b ∧
      integerHull (A.halfspacePolyhedron b) ⊆ laSet 1 A b ∧
      laSet 1 (faceMatrix A ![0, -1]) (faceRhs b 0) = laSet 1 A b ∩ F ∧
      laSet 1 (faceMatrix A ![0, -1]) (faceRhs b 0) = F := by
  let P := lasserreWitnessA.halfspacePolyhedron lasserreWitnessB
  let F : Set (Fin 2 → ℝ) := {x ∈ P | x 1 = 0}
  have h01 : ∀ x ∈ P, ∀ i : Fin 2, 0 ≤ x i ∧ x i ≤ 1 := fun x hx i ↦ by
    rw [show P = {x : Fin 2 → ℝ | 0 ≤ x 0 ∧ x 0 ≤ 1 ∧ 0 ≤ x 1 ∧ x 1 ≤ 1 ∧ x 0 + x 1 ≤ 3 / 2}
      from lasserreWitnessA_halfspacePolyhedron] at hx
    fin_cases i <;> [exact ⟨hx.1, hx.2.1⟩; exact ⟨hx.2.2.1, hx.2.2.2.1⟩]
  have hFface : Set.IsConvexFace P F := by
    rw [Set.isConvexFace_iff]; refine ⟨fun x hx y hy a b ha hb hab ↦
      ⟨lasserreWitnessA.convex_halfspacePolyhedron lasserreWitnessB hx.1 hy.1 ha hb hab, ?_⟩,
      fun _ h ↦ h.1, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hx.2, hy.2, mul_zero, add_zero]
    · rintro x hx y hy z ⟨_, hz1⟩ ⟨a, b, ha, hb, _, hmix⟩
      have hmix1 : a * x 1 + b * y 1 = 0 := by simpa [hz1] using congrFun hmix 1
      exact ⟨hx, by nlinarith [(h01 x hx 1).1, (h01 y hy 1).1]⟩
  have hvalid : ∀ x ∈ P, (![0, -1] : Fin 2 → ℝ) ⬝ᵥ x ≤ 0 := fun x hx ↦ by
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul,
      neg_mul, one_mul, zero_add]; linarith [(h01 x hx 1).1]
  have hF_eq : F = P ∩ {x | (![0, -1] : Fin 2 → ℝ) ⬝ᵥ x = 0} := by
    ext x; simp only [F, mem_ofPred_eq, mem_inter_iff, dotProduct, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, neg_mul, one_mul, zero_add, neg_eq_zero]
  have hhered := laSet_convexFace 1 lasserreWitnessA lasserreWitnessB hvalid hF_eq
  have hF_exact : laSet 1 (faceMatrix lasserreWitnessA ![0, -1]) (faceRhs lasserreWitnessB 0) =
      F := by
    rw [hhered]; refine Subset.antisymm inter_subset_right fun x ⟨hxP, hx1⟩ ↦ ⟨?_, hxP, hx1⟩
    have hx0 := h01 x hxP 0; have h0F : (![0, 0] : Fin 2 → ℝ) ∈ P ∩ intPoints (Fin 2) := ⟨by
      change (![0, 0] : Fin 2 → ℝ) ∈ lasserreWitnessA.halfspacePolyhedron lasserreWitnessB
      rw [lasserreWitnessA_halfspacePolyhedron]; simp; norm_num,
      mem_intPoints_iff.mpr fun i ↦ ⟨0, by fin_cases i <;> simp⟩⟩
    have h1F : (![1, 0] : Fin 2 → ℝ) ∈ P ∩ intPoints (Fin 2) := ⟨by
      change (![1, 0] : Fin 2 → ℝ) ∈ lasserreWitnessA.halfspacePolyhedron lasserreWitnessB
      rw [lasserreWitnessA_halfspacePolyhedron]; simp; norm_num,
      mem_intPoints_iff.mpr fun i ↦ by fin_cases i <;> [exact ⟨1, by simp⟩; exact ⟨0, by simp⟩]⟩
    rw [show x = (1 - x 0) • (![0, 0] : Fin 2 → ℝ) + x 0 • (![1, 0] : Fin 2 → ℝ) by
      ext i; fin_cases i <;> simp [hx1]]
    exact integerHull_subset_laSet 1 h01 ((convex_integerHull P)
      (inter_intPoints_subset_integerHull P h0F) (inter_intPoints_subset_integerHull P h1F)
      (sub_nonneg.mpr hx0.2) hx0.1 (sub_add_cancel 1 (x 0)))
  have h34_mem : (![3 / 4, 3 / 4] : Fin 2 → ℝ) ∈ P := by
    change (![3 / 4, 3 / 4] : Fin 2 → ℝ) ∈ lasserreWitnessA.halfspacePolyhedron lasserreWitnessB
    rw [lasserreWitnessA_halfspacePolyhedron]; simp; norm_num
  exact ⟨lasserreWitnessA, lasserreWitnessB, F, h01, hFface, h34_mem,
    three_quarters_mem_laSet_zero, three_quarters_notMem_laSet_one,
    fun heq ↦ three_quarters_notMem_laSet_one (heq ▸ three_quarters_mem_laSet_zero),
    integerHull_subset_laSet 1 h01, hhered, hF_exact⟩
end Witnesses

end PaperLib.Optimization.CuttingPlanes
