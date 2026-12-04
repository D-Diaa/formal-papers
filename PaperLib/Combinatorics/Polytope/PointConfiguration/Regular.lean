module

public import PaperLib.Combinatorics.Polytope.PointConfiguration.Basic
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.Basis
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Regular Triangulations, Folding Forms, and Local Wall-Folding Criteria

Regular triangulations of finite point configurations $A : J \to \mathbb{R}^\iota$, unique
affine hyperplane lifting, the De Loera–Rambau–Santos folding form (Definition 5.2.4), and the
local wall-folding criterion (Theorem 2.3.20). Secondary-polytope theory and Gel'fand–Kapranov–
Zelevinsky (GKZ) vectors live in
`PaperLib.Combinatorics.Polytope.PointConfiguration.SecondaryPolytope` (built on top of this file).

## Main definitions

- `PaperLib.PointConfiguration.liftedHomogenizedMatrix`,
  `PaperLib.PointConfiguration.foldingForm`: lifted homogenized
  $(|\iota|+2) \times (|\iota|+2)$ matrix and the De Loera–Rambau–Santos folding form
  (Definition 5.2.4).
- `PaperLib.PointConfiguration.liftedHyperplaneEval`: unique affine lifting interpolation on a
  full-dimensional simplex.
- `PaperLib.PointConfiguration.IsRegularTriangulationWith`,
  `PaperLib.PointConfiguration.IsRegularTriangulation`,
  `PaperLib.PointConfiguration.SatisfiesLocalFolding`, `PaperLib.PointConfiguration.plLift`:
  regular triangulations, local wall-folding condition, and piecewise-affine lifting function.

## Main results

- `PaperLib.PointConfiguration.foldingForm_eq_normalizedSimplexVolume_mul_sub`,
  `PaperLib.PointConfiguration.foldingForm_eq`, `PaperLib.PointConfiguration.foldingForm_pos_iff`:
  volume–height identity, indexing invariance, and positivity criterion for `foldingForm`.
- `PaperLib.PointConfiguration.exists_affineMap_apply_eq`,
  `PaperLib.PointConfiguration.liftedHyperplaneEval_apply_mem`,
  `PaperLib.PointConfiguration.liftedHyperplaneEval_sum_smul`,
  `PaperLib.PointConfiguration.continuous_liftedHyperplaneEval`,
  `PaperLib.PointConfiguration.eq_liftedHyperplaneEval_of_forall_mem`: existence, continuity,
  linearity, and uniqueness of affine lifting interpolation on a full-dimensional simplex.
- Local wall-folding characterization of regular triangulations (Theorem 2.3.20):
  `PaperLib.PointConfiguration.satisfiesLocalFolding_iff_foldingForm_pos`,
  `PaperLib.PointConfiguration.isRegularTriangulationWith_iff_satisfiesLocalFolding`, and
`PaperLib.PointConfiguration.isRegularTriangulationWith_iff_satisfiesLocalFolding_of_extremePoints`
  (extreme-point specialization).
- `PaperLib.PointConfiguration.isRegularTriangulation_unitSquareTriangDiag`,
  `PaperLib.PointConfiguration.isRegularTriangulation_unitSquareTriangAntiDiag`: regularity of the
  two triangulations of the unit square.

## References

- J. A. De Loera, J. Rambau, and F. Santos, *Triangulations: Structures for Algorithms and
  Applications*, Springer, 2010 (`DOI 10.1007/978-3-642-12971-1`).
- I. M. Gelfand, M. M. Kapranov, and A. V. Zelevinsky, *Discriminants, Resultants, and
  Multidimensional Determinants*, Birkhäuser, 1994 (`DOI 10.1007/978-0-8176-4771-1`).
- L. J. Billera, P. Filliman, and B. Sturmfels, *Constructions and complexity of secondary
  polytopes*, Adv. Math. 83 (1990), 155–179 (`DOI 10.1016/0001-8708(90)90077-z`).
- H. Edelsbrunner and N. R. Shah, *Incremental topological flipping works for regular
  triangulations*, Algorithmica 15 (1996), 223–241 (`DOI 10.1007/bf01975867`).
-/

public section

open scoped Matrix Pointwise
open Function MeasureTheory Set

namespace PaperLib.PointConfiguration

/-! ### 1. Unique Affine Lifting Interpolation & Folding Form -/

section LiftingMatrix
variable {J ι : Type*}

/-- Lifted homogenized $(|\iota|+2) \times (|\iota|+2)$ matrix extending `homogenizedMatrix A s e`
with bottom height row `ω` on `s` and rightmost column `(1, A j, ω j)` indexed by `Sum.inr ()`. -/
def liftedHomogenizedMatrix (A : J → (ι → ℝ)) (ω : J → ℝ) (s : Finset J) (e : Option ι ≃ s)
    (j : J) : Matrix (Option ι ⊕ Unit) (Option ι ⊕ Unit) ℝ :=
  Matrix.fromBlocks (homogenizedMatrix A s e)
    (Matrix.of fun r (_ : Unit) ↦ match r with | none => 1 | some i => A j i)
    (Matrix.of fun (_ : Unit) c ↦ ω (e c).1) (Matrix.of fun (_ : Unit) (_ : Unit) ↦ ω j)

/-- Definitional unfolding of `PaperLib.PointConfiguration.liftedHomogenizedMatrix`. -/
theorem liftedHomogenizedMatrix_def (A : J → (ι → ℝ)) (ω : J → ℝ) (s : Finset J)
    (e : Option ι ≃ s) (j : J) :
    liftedHomogenizedMatrix A ω s e j = Matrix.fromBlocks (homogenizedMatrix A s e)
      (Matrix.of fun r (_ : Unit) ↦ match r with | none => 1 | some i => A j i)
      (Matrix.of fun (_ : Unit) c ↦ ω (e c).1) (Matrix.of fun (_ : Unit) (_ : Unit) ↦ ω j) := by
  rfl

@[simp, grind =]
lemma liftedHomogenizedMatrix_inl_inl (A : J → (ι → ℝ)) (ω : J → ℝ) (s : Finset J)
    (e : Option ι ≃ s) (j : J) (r c : Option ι) :
    liftedHomogenizedMatrix A ω s e j (Sum.inl r) (Sum.inl c) = homogenizedMatrix A s e r c := by
  rfl

@[simp, grind =]
lemma liftedHomogenizedMatrix_inl_none_inr (A : J → (ι → ℝ)) (ω : J → ℝ) (s : Finset J)
    (e : Option ι ≃ s) (j : J) (u : Unit) :
    liftedHomogenizedMatrix A ω s e j (Sum.inl none) (Sum.inr u) = 1 := by rfl

@[simp, grind =]
lemma liftedHomogenizedMatrix_inl_some_inr (A : J → (ι → ℝ)) (ω : J → ℝ) (s : Finset J)
    (e : Option ι ≃ s) (j : J) (i : ι) (u : Unit) :
    liftedHomogenizedMatrix A ω s e j (Sum.inl (some i)) (Sum.inr u) = A j i := by rfl

@[simp, grind =]
lemma liftedHomogenizedMatrix_inr_inl (A : J → (ι → ℝ)) (ω : J → ℝ) (s : Finset J)
    (e : Option ι ≃ s) (j : J) (u : Unit) (c : Option ι) :
    liftedHomogenizedMatrix A ω s e j (Sum.inr u) (Sum.inl c) = ω (e c).1 := by rfl

@[simp, grind =]
lemma liftedHomogenizedMatrix_inr_inr (A : J → (ι → ℝ)) (ω : J → ℝ) (s : Finset J)
    (e : Option ι ≃ s) (j : J) (u₁ u₂ : Unit) :
    liftedHomogenizedMatrix A ω s e j (Sum.inr u₁) (Sum.inr u₂) = ω j := by rfl
end LiftingMatrix

section LiftingAndFolding
variable {J ι : Type*} [Fintype ι]

private noncomputable def fullSimplexAffineBasis {A : J → (ι → ℝ)} {s : Finset J}
    (hs : IsFullSimplex A s) : AffineBasis s ℝ (ι → ℝ) where
  toFun j := A j.1
  ind' := hs.affineIndependent
  tot' := by
    have hrange : Set.range (fun j : s ↦ A j.1) = A '' (s : Set J) := by ext; simp
    rw [hrange, hs.affineSpan_eq_top]

private noncomputable def liftedAffineMap {A : J → (ι → ℝ)} (ω : J → ℝ) {s : Finset J}
    (hs : IsFullSimplex A s) : (ι → ℝ) →ᵃ[ℝ] ℝ :=
  ({ toFun := fun c : s → ℝ ↦ ∑ j : s, c j * ω j.1
     map_add' := fun c₁ c₂ ↦ by simp [add_mul, Finset.sum_add_distrib]
     map_smul' := fun r c ↦ by simp [mul_assoc, ← Finset.mul_sum] } :
    (s → ℝ) →ₗ[ℝ] ℝ).toAffineMap.comp (fullSimplexAffineBasis hs).coords

/-- Existence of an affine functional on `ι → ℝ` interpolating `ω` on the vertices of any
full-dimensional simplex `s`. -/
theorem exists_affineMap_apply_eq {A : J → (ι → ℝ)} (ω : J → ℝ) {s : Finset J}
    (hs : IsFullSimplex A s) : ∃ f : (ι → ℝ) →ᵃ[ℝ] ℝ, ∀ j ∈ s, f (A j) = ω j := by
  refine ⟨liftedAffineMap ω hs, fun j hj ↦ ?_⟩
  classical
  change ∑ k : s,
    (fullSimplexAffineBasis hs).coord k (fullSimplexAffineBasis hs ⟨j, hj⟩) * ω k.1 = ω j
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro k _ hk; rw [(fullSimplexAffineBasis hs).coord_apply_ne hk, zero_mul]
  · simp

/-- Unique affine functional on `ι → ℝ` interpolating the height function `ω : J → ℝ` at the
vertices of a full-dimensional simplex `s : Finset J` (and `0` when `¬ IsFullSimplex A s`). -/
noncomputable def liftedHyperplaneEval (A : J → (ι → ℝ)) (ω : J → ℝ) (s : Finset J)
    (x : ι → ℝ) : ℝ := by
  classical
  exact if hs : IsFullSimplex A s then liftedAffineMap ω hs x else 0

private lemma liftedHyperplaneEval_eq_liftedAffineMap {A : J → (ι → ℝ)} (ω : J → ℝ)
    {s : Finset J} (hs : IsFullSimplex A s) (x : ι → ℝ) :
    liftedHyperplaneEval A ω s x = liftedAffineMap ω hs x := by
  unfold liftedHyperplaneEval; exact dite_eq_left hs

/-- Unfolding of `PaperLib.PointConfiguration.liftedHyperplaneEval` on a full-dimensional simplex
as the unique affine functional taking value `ω j` at `A j` for each `j ∈ s`. -/
theorem liftedHyperplaneEval_def (A : J → (ι → ℝ)) [DecidablePred (IsFullSimplex A)]
    (ω : J → ℝ) (s : Finset J) (x : ι → ℝ) :
    liftedHyperplaneEval A ω s x =
      if hs : IsFullSimplex A s then (exists_affineMap_apply_eq ω hs).choose x else 0 := by
  by_cases hs : IsFullSimplex A s
  · rw [dite_eq_left hs, liftedHyperplaneEval_eq_liftedAffineMap ω hs]
    have hf := (exists_affineMap_apply_eq ω hs).choose_spec
    let b := fullSimplexAffineBasis hs
    have hsum : ∑ k : s, b.coord k x = 1 := b.sum_coord_apply_eq_one x
    have hx : ∑ k : s, b.coord k x • A k.1 = x := b.linear_combination_coord_eq_self x
    have hmap := (Finset.univ : Finset s).map_affineCombination (fun k : s ↦ A k.1)
      (fun k ↦ b.coord k x) hsum (exists_affineMap_apply_eq ω hs).choose
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
      Finset.affineCombination_eq_linear_combination _ _ _ hsum, hx] at hmap
    symm; rw [hmap]
    change ∑ i : s, b.coord i x * (exists_affineMap_apply_eq ω hs).choose (A i.1) =
      ∑ j : s, (fullSimplexAffineBasis hs).coords x j * ω j.1
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k.1 k.2]; rfl
  · rw [dite_eq_right hs]; unfold liftedHyperplaneEval; exact dite_eq_right hs

/-- At every vertex `j ∈ s` of a full-dimensional simplex `s`, `liftedHyperplaneEval A ω s (A j)`
evaluates to `ω j`. -/
@[simp]
theorem liftedHyperplaneEval_apply_mem {A : J → (ι → ℝ)} (ω : J → ℝ) {s : Finset J}
    (hs : IsFullSimplex A s) {j : J} (hj : j ∈ s) :
    liftedHyperplaneEval A ω s (A j) = ω j := by
  classical
  rw [liftedHyperplaneEval_eq_liftedAffineMap ω hs]
  change ∑ k : s, (fullSimplexAffineBasis hs).coord k (fullSimplexAffineBasis hs ⟨j, hj⟩) * ω k.1 =
    ω j
  rw [Finset.sum_eq_single ⟨j, hj⟩]
  · simp
  · intro k _ hk; rw [(fullSimplexAffineBasis hs).coord_apply_ne hk, zero_mul]
  · simp

/-- `liftedHyperplaneEval A ω s` preserves affine combinations (`∑ k ∈ t, c k = 1`). -/
theorem liftedHyperplaneEval_sum_smul {A : J → (ι → ℝ)} (ω : J → ℝ) {s : Finset J}
    (hs : IsFullSimplex A s) {κ : Type*} (t : Finset κ) (c : κ → ℝ) (y : κ → (ι → ℝ))
    (hc : ∑ k ∈ t, c k = 1) :
    liftedHyperplaneEval A ω s (∑ k ∈ t, c k • y k) =
      ∑ k ∈ t, c k * liftedHyperplaneEval A ω s (y k) := by
  have h1 := t.map_affineCombination y c hc (liftedAffineMap ω hs)
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hc,
    Finset.affineCombination_eq_linear_combination _ _ _ hc] at h1
  simp_rw [liftedHyperplaneEval_eq_liftedAffineMap ω hs]
  simpa [smul_eq_mul] using h1

/-- `liftedHyperplaneEval A ω s` is continuous on `ι → ℝ`. -/
theorem continuous_liftedHyperplaneEval (A : J → (ι → ℝ)) (ω : J → ℝ) (s : Finset J) :
    Continuous (liftedHyperplaneEval A ω s) := by
  by_cases hs : IsFullSimplex A s
  · have heq : liftedHyperplaneEval A ω s =
        fun x ↦ (liftedAffineMap ω hs).linear x + liftedAffineMap ω hs 0 := by
      ext x; rw [liftedHyperplaneEval_eq_liftedAffineMap ω hs]
      simpa [vadd_eq_add, add_zero] using (liftedAffineMap ω hs).map_vadd 0 x
    rw [heq]
    exact (liftedAffineMap ω hs).linear.continuous_of_finiteDimensional.add continuous_const
  · have heq : liftedHyperplaneEval A ω s = fun _ ↦ 0 := by
      ext x; unfold liftedHyperplaneEval; exact dite_eq_right hs
    rw [heq]; exact continuous_const

/-- Uniqueness of affine interpolation on a full-dimensional simplex: any affine map
`f : (ι → ℝ) →ᵃ[ℝ] ℝ` agreeing with `ω` on `s` equals `liftedHyperplaneEval A ω s`. -/
theorem eq_liftedHyperplaneEval_of_forall_mem {A : J → (ι → ℝ)} {ω : J → ℝ} {s : Finset J}
    (hs : IsFullSimplex A s) {f : (ι → ℝ) →ᵃ[ℝ] ℝ} (hf : ∀ j ∈ s, f (A j) = ω j) (x : ι → ℝ) :
    f x = liftedHyperplaneEval A ω s x := by
  let b := fullSimplexAffineBasis hs
  have hsum : ∑ k : s, b.coord k x = 1 := b.sum_coord_apply_eq_one x
  have hx : ∑ k : s, b.coord k x • A k.1 = x := b.linear_combination_coord_eq_self x
  have hmap := (Finset.univ : Finset s).map_affineCombination (fun k : s ↦ A k.1)
    (fun k ↦ b.coord k x) hsum f
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hsum,
    Finset.affineCombination_eq_linear_combination _ _ _ hsum, hx] at hmap
  rw [hmap, liftedHyperplaneEval_eq_liftedAffineMap ω hs]
  change ∑ i : s, b.coord i x * f (A i.1) = ∑ j : s, (fullSimplexAffineBasis hs).coords x j * ω j.1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hf k.1 k.2]; rfl

/-- **De Loera–Rambau–Santos Folding Form** (Definition 5.2.4): oriented lifted determinant
measuring the vertical height excess of `(A j, ω j)` above the lifted hyperplane of `s`. -/
noncomputable def foldingForm (A : J → (ι → ℝ)) (ω : J → ℝ) (s : Finset J) (e : Option ι ≃ s)
    (j : J) : ℝ := by
  classical
  exact Real.sign (homogenizedMatrix A s e).det * (liftedHomogenizedMatrix A ω s e j).det

/-- Definitional unfolding of `PaperLib.PointConfiguration.foldingForm`. -/
theorem foldingForm_def [DecidableEq ι] (A : J → (ι → ℝ)) (ω : J → ℝ) (s : Finset J)
    (e : Option ι ≃ s) (j : J) :
    foldingForm A ω s e j =
      Real.sign (homogenizedMatrix A s e).det * (liftedHomogenizedMatrix A ω s e j).det := by
  unfold foldingForm
  have h1 : ∀ (i₁ i₂ : DecidableEq (Option ι)),
      @Matrix.det (Option ι) i₁ _ ℝ _ (homogenizedMatrix A s e) =
        @Matrix.det (Option ι) i₂ _ ℝ _ (homogenizedMatrix A s e) := fun i₁ i₂ ↦ by
    cases Subsingleton.elim i₁ i₂; rfl
  have h2 : ∀ (i₁ i₂ : DecidableEq (Option ι ⊕ Unit)),
      @Matrix.det (Option ι ⊕ Unit) i₁ _ ℝ _ (liftedHomogenizedMatrix A ω s e j) =
        @Matrix.det (Option ι ⊕ Unit) i₂ _ ℝ _ (liftedHomogenizedMatrix A ω s e j) := fun i₁ i₂ ↦ by
    cases Subsingleton.elim i₁ i₂; rfl
  rw [h1 _ inferInstance, h2 _ inferInstance]

/-- **Folding Form Volume–Height Identity**: for a full-dimensional simplex `s` and any indexing
`e : Option ι ≃ s`, `foldingForm A ω s e j` equals `normalizedSimplexVolume A s` times the vertical
excess `ω j - liftedHyperplaneEval A ω s (A j)`. -/
theorem foldingForm_eq_normalizedSimplexVolume_mul_sub {A : J → (ι → ℝ)} (ω : J → ℝ)
    {s : Finset J} (hs : IsFullSimplex A s) (e : Option ι ≃ s) (j : J) :
    foldingForm A ω s e j =
      normalizedSimplexVolume A s * (ω j - liftedHyperplaneEval A ω s (A j)) := by
  classical
  rw [foldingForm_def]
  let M := homogenizedMatrix A s e
  let B : Matrix (Option ι) Unit ℝ :=
    Matrix.of fun r _ ↦ match r with | none => 1 | some i => A j i
  let C : Matrix Unit (Option ι) ℝ := Matrix.of fun _ c ↦ ω (e c).1
  let D : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ ω j
  have hvol : normalizedSimplexVolume A s = |M.det| := normalizedSimplexVolume_eq_abs_det A s e
  have hdet_ne : M.det ≠ 0 := abs_pos.mp (hvol ▸ hs.normalizedSimplexVolume_pos)
  obtain ⟨invM⟩ := ((Matrix.isUnit_iff_isUnit_det M).mpr
    (isUnit_iff_ne_zero.mpr hdet_ne)).nonempty_invertible
  have hdet_lift : (liftedHomogenizedMatrix A ω s e j).det = M.det * (D - C * ⅟M * B).det := by
    rw [liftedHomogenizedMatrix_def]; exact Matrix.det_fromBlocks₁₁ M B C D
  let v : Option ι → ℝ := fun c ↦ (⅟M * B) c ()
  have hMv : M *ᵥ v = fun r ↦ B r () := by
    ext r; change (M * (⅟M * B)) r () = B r ()
    rw [← Matrix.mul_assoc, mul_invOf_self, Matrix.one_mul]
  have hv_sum : ∑ c : Option ι, v c = 1 := by
    simpa [M, B, Matrix.mulVec, dotProduct] using congrFun hMv none
  have hv_vec : ∑ c : Option ι, v c • A (e c).1 = A j := by
    ext i
    simpa [M, B, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using congrFun hMv (some i)
  have hCMB : (C * ⅟M * B) () () = liftedHyperplaneEval A ω s (A j) := by
    rw [← hv_vec, liftedHyperplaneEval_sum_smul ω hs Finset.univ v (fun c ↦ A (e c).1) hv_sum,
      Matrix.mul_assoc]
    simp only [C, Matrix.mul_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun c _ ↦ by
      rw [liftedHyperplaneEval_apply_mem ω hs (e c).2, mul_comm]; rfl
  have hschur : (D - C * ⅟M * B).det = ω j - liftedHyperplaneEval A ω s (A j) := by
    rw [Matrix.det_unique, Matrix.sub_apply, hCMB]; rfl
  have hsign_mul : Real.sign M.det * M.det = |M.det| := by
    rcases lt_or_gt_of_ne hdet_ne with hneg | hpos
    · rw [Real.sign_of_neg hneg, abs_of_neg hneg]; ring
    · rw [Real.sign_of_pos hpos, abs_of_pos hpos]; ring
  rw [hdet_lift, hschur, ← mul_assoc, hsign_mul, ← hvol]

/-- Independence of `foldingForm` from the vertex indexing `e : Option ι ≃ s` on a full-dimensional
simplex. -/
theorem foldingForm_eq {A : J → (ι → ℝ)} (ω : J → ℝ) {s : Finset J} (hs : IsFullSimplex A s)
    (e₁ e₂ : Option ι ≃ s) (j : J) : foldingForm A ω s e₁ j = foldingForm A ω s e₂ j := by
  rw [foldingForm_eq_normalizedSimplexVolume_mul_sub ω hs e₁ j,
    foldingForm_eq_normalizedSimplexVolume_mul_sub ω hs e₂ j]

/-- Positivity criterion for `foldingForm`: on a full-dimensional simplex `s`, `foldingForm` is
strictly positive at `j` if and only if `(A j, ω j)` lies strictly above the lifted hyperplane of
`s`. -/
theorem foldingForm_pos_iff {A : J → (ι → ℝ)} {ω : J → ℝ} {s : Finset J} (hs : IsFullSimplex A s)
    (e : Option ι ≃ s) {j : J} :
    0 < foldingForm A ω s e j ↔ liftedHyperplaneEval A ω s (A j) < ω j := by
  rw [foldingForm_eq_normalizedSimplexVolume_mul_sub ω hs e j,
    mul_pos_iff_of_pos_left hs.normalizedSimplexVolume_pos, sub_pos]
end LiftingAndFolding

/-! ### 2. Regular Triangulations & Local Wall-Folding Criterion (DRS Theorem 2.3.20) -/

section RegularTriangulation
variable {J ι : Type*} [DecidableEq J] [Fintype ι]

/-- A triangulation `T` of `A` is **regular with respect to `ω : J → ℝ`** if for every facet
`s ∈ T` and every configuration index `j ∉ s`, the lifted point `(A j, ω j)` lies strictly above
the affine hyperplane interpolating `ω` on `s`. -/
def IsRegularTriangulationWith (A : J → (ι → ℝ)) (ω : J → ℝ) (T : Finset (Finset J)) : Prop :=
  IsTriangulation A T ∧ ∀ s ∈ T, ∀ j : J, j ∉ s → liftedHyperplaneEval A ω s (A j) < ω j

/-- Definitional unfolding of `PaperLib.PointConfiguration.IsRegularTriangulationWith`. -/
theorem isRegularTriangulationWith_def (A : J → (ι → ℝ)) (ω : J → ℝ) (T : Finset (Finset J)) :
    IsRegularTriangulationWith A ω T =
      (IsTriangulation A T ∧
        ∀ s ∈ T, ∀ j : J, j ∉ s → liftedHyperplaneEval A ω s (A j) < ω j) := by rfl

lemma isRegularTriangulationWith_iff {A : J → (ι → ℝ)} {ω : J → ℝ} {T : Finset (Finset J)} :
    IsRegularTriangulationWith A ω T ↔
      IsTriangulation A T ∧
        ∀ s ∈ T, ∀ j : J, j ∉ s → liftedHyperplaneEval A ω s (A j) < ω j := Iff.rfl

/-- Every triangulation regular with respect to `ω` is a geometric triangulation. -/
theorem IsRegularTriangulationWith.isTriangulation {A : J → (ι → ℝ)} {ω : J → ℝ}
    {T : Finset (Finset J)} (h : IsRegularTriangulationWith A ω T) : IsTriangulation A T := h.1

/-- Strict upper-height inequality outside each facet of a regular triangulation. -/
theorem IsRegularTriangulationWith.liftedHyperplaneEval_lt {A : J → (ι → ℝ)} {ω : J → ℝ}
    {T : Finset (Finset J)} (h : IsRegularTriangulationWith A ω T) {s : Finset J} (hs : s ∈ T)
    {j : J} (hj : j ∉ s) : liftedHyperplaneEval A ω s (A j) < ω j := h.2 s hs j hj

/-- Non-strict lower-support inequality at every point `j : J` for each facet of a regular
triangulation. -/
theorem IsRegularTriangulationWith.liftedHyperplaneEval_le {A : J → (ι → ℝ)} {ω : J → ℝ}
    {T : Finset (Finset J)} (h : IsRegularTriangulationWith A ω T) {s : Finset J} (hs : s ∈ T)
    (j : J) : liftedHyperplaneEval A ω s (A j) ≤ ω j := by
  by_cases hj : j ∈ s
  · rw [liftedHyperplaneEval_apply_mem ω (h.1.isFullSimplex hs) hj]
  · exact (h.2 s hs j hj).le

/-- A triangulation `T` of `A` is **regular** if `IsRegularTriangulationWith A ω T` holds for some
height vector `ω : J → ℝ`. -/
def IsRegularTriangulation (A : J → (ι → ℝ)) (T : Finset (Finset J)) : Prop :=
  ∃ ω : J → ℝ, IsRegularTriangulationWith A ω T

/-- Definitional unfolding of `PaperLib.PointConfiguration.IsRegularTriangulation`. -/
theorem isRegularTriangulation_def (A : J → (ι → ℝ)) (T : Finset (Finset J)) :
    IsRegularTriangulation A T = ∃ ω : J → ℝ, IsRegularTriangulationWith A ω T := by rfl

lemma isRegularTriangulation_iff {A : J → (ι → ℝ)} {T : Finset (Finset J)} :
    IsRegularTriangulation A T ↔ ∃ ω : J → ℝ, IsRegularTriangulationWith A ω T := Iff.rfl

/-- `IsRegularTriangulationWith A ω T` witnesses `IsRegularTriangulation A T`. -/
theorem IsRegularTriangulationWith.isRegularTriangulation {A : J → (ι → ℝ)} {ω : J → ℝ}
    {T : Finset (Finset J)} (h : IsRegularTriangulationWith A ω T) : IsRegularTriangulation A T :=
  ⟨ω, h⟩

/-- Every regular triangulation is a geometric triangulation. -/
theorem IsRegularTriangulation.isTriangulation {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    (h : IsRegularTriangulation A T) : IsTriangulation A T :=
  let ⟨_, hω⟩ := h; hω.isTriangulation

/-- **Local Wall-Folding Condition**: across every interior ridge shared by two distinct simplices
`σ₁, σ₂ ∈ T` with `(σ₁ ∩ σ₂).card = Fintype.card ι`, every vertex `v ∈ σ₁ \ σ₂` lifts strictly
above the hyperplane of `σ₂`. -/
def SatisfiesLocalFolding (A : J → (ι → ℝ)) (ω : J → ℝ) (T : Finset (Finset J)) : Prop :=
  ∀ σ₁ ∈ T, ∀ σ₂ ∈ T, σ₁ ≠ σ₂ → (σ₁ ∩ σ₂).card = Fintype.card ι →
    ∀ v ∈ σ₁ \ σ₂, liftedHyperplaneEval A ω σ₂ (A v) < ω v

/-- Definitional unfolding of `PaperLib.PointConfiguration.SatisfiesLocalFolding`. -/
theorem satisfiesLocalFolding_def (A : J → (ι → ℝ)) (ω : J → ℝ) (T : Finset (Finset J)) :
    SatisfiesLocalFolding A ω T =
      (∀ σ₁ ∈ T, ∀ σ₂ ∈ T, σ₁ ≠ σ₂ → (σ₁ ∩ σ₂).card = Fintype.card ι →
        ∀ v ∈ σ₁ \ σ₂, liftedHyperplaneEval A ω σ₂ (A v) < ω v) := by rfl

lemma satisfiesLocalFolding_iff {A : J → (ι → ℝ)} {ω : J → ℝ} {T : Finset (Finset J)} :
    SatisfiesLocalFolding A ω T ↔
      ∀ σ₁ ∈ T, ∀ σ₂ ∈ T, σ₁ ≠ σ₂ → (σ₁ ∩ σ₂).card = Fintype.card ι →
        ∀ v ∈ σ₁ \ σ₂, liftedHyperplaneEval A ω σ₂ (A v) < ω v := Iff.rfl

/-- Every triangulation regular with respect to `ω` satisfies the local wall-folding condition. -/
theorem IsRegularTriangulationWith.satisfiesLocalFolding {A : J → (ι → ℝ)} {ω : J → ℝ}
    {T : Finset (Finset J)} (h : IsRegularTriangulationWith A ω T) :
    SatisfiesLocalFolding A ω T :=
  fun _ _ σ₂ hσ₂ _ _ v hv ↦ h.2 σ₂ hσ₂ v (Finset.mem_sdiff.mp hv).2

/-- Reformulation of `SatisfiesLocalFolding` via positivity of the De Loera–Rambau–Santos
`foldingForm` across every shared ridge of a triangulation `T`. -/
theorem satisfiesLocalFolding_iff_foldingForm_pos {A : J → (ι → ℝ)} {ω : J → ℝ}
    {T : Finset (Finset J)} (hT : IsTriangulation A T) :
    SatisfiesLocalFolding A ω T ↔
      ∀ σ₁ ∈ T, ∀ σ₂ ∈ T, σ₁ ≠ σ₂ → (σ₁ ∩ σ₂).card = Fintype.card ι →
        ∀ (e : Option ι ≃ σ₂), ∀ v ∈ σ₁ \ σ₂, 0 < foldingForm A ω σ₂ e v := by
  classical
  rw [satisfiesLocalFolding_iff]
  refine ⟨fun h σ₁ hσ₁ σ₂ hσ₂ hne hcard e v hv ↦
    (foldingForm_pos_iff (hT.isFullSimplex hσ₂) e).mpr (h σ₁ hσ₁ σ₂ hσ₂ hne hcard v hv),
    fun h σ₁ hσ₁ σ₂ hσ₂ hne hcard v hv ↦ ?_⟩
  have hfull₂ := hT.isFullSimplex hσ₂
  exact (foldingForm_pos_iff hfull₂ (Fintype.equivOfCardEq (by simp [hfull₂.card_eq]))).mp
    (h σ₁ hσ₁ σ₂ hσ₂ hne hcard _ v hv)

/-- Piecewise-affine lifting function on `configHull A` induced by `(T, ω)`. -/
noncomputable def plLift (A : J → (ι → ℝ)) (ω : J → ℝ) (T : Finset (Finset J))
    (x : ι → ℝ) : ℝ := by
  classical
  exact if hx : ∃ s ∈ T, x ∈ simplexHull A s then liftedHyperplaneEval A ω hx.choose x else 0

omit [DecidableEq J] in
/-- Definitional unfolding of `PaperLib.PointConfiguration.plLift`. -/
theorem plLift_def (A : J → (ι → ℝ)) (ω : J → ℝ) (T : Finset (Finset J)) (x : ι → ℝ)
    [d : Decidable (∃ s ∈ T, x ∈ simplexHull A s)] :
    plLift A ω T x =
      if hx : ∃ s ∈ T, x ∈ simplexHull A s then liftedHyperplaneEval A ω hx.choose x else 0 := by
  unfold plLift
  have h1 : ∀ (d₁ d₂ : Decidable (∃ s ∈ T, x ∈ simplexHull A s)),
      @dite ℝ (∃ s ∈ T, x ∈ simplexHull A s) d₁ (fun h ↦ liftedHyperplaneEval A ω h.choose x)
        (fun _ ↦ 0) =
      @dite ℝ (∃ s ∈ T, x ∈ simplexHull A s) d₂ (fun h ↦ liftedHyperplaneEval A ω h.choose x)
        (fun _ ↦ 0) := by
    intro d₁ d₂; cases Subsingleton.elim d₁ d₂; rfl
  exact h1 _ d

/-- On any simplex `s ∈ T` of a triangulation `T`, `plLift A ω T` agrees with
`liftedHyperplaneEval A ω s`. -/
lemma plLift_eq_liftedHyperplaneEval {A : J → (ι → ℝ)} (ω : J → ℝ) {T : Finset (Finset J)}
    (hT : IsTriangulation A T) {s : Finset J} (hs : s ∈ T) {x : ι → ℝ}
    (hx : x ∈ simplexHull A s) : plLift A ω T x = liftedHyperplaneEval A ω s x := by
  have hex : ∃ t ∈ T, x ∈ simplexHull A t := ⟨s, hs, hx⟩
  unfold plLift; rw [dite_eq_left hex]
  have ht : hex.choose ∈ T := hex.choose_spec.1
  have hx_inter : x ∈ simplexHull A (hex.choose ∩ s) := by
    rw [← hT.simplexHull_inter ht hs]; exact ⟨hex.choose_spec.2, hx⟩
  generalize hex.choose = t at ht hx_inter ⊢
  rcases mem_simplexHull_iff.mp hx_inter with ⟨w, _, hw1, rfl⟩
  rw [liftedHyperplaneEval_sum_smul ω (hT.isFullSimplex ht) (t ∩ s) w A hw1,
    liftedHyperplaneEval_sum_smul ω (hT.isFullSimplex hs) (t ∩ s) w A hw1]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rcases Finset.mem_inter.mp hk with ⟨hkt, hks⟩
  rw [liftedHyperplaneEval_apply_mem ω (hT.isFullSimplex ht) hkt,
    liftedHyperplaneEval_apply_mem ω (hT.isFullSimplex hs) hks]

/-- `plLift A ω T` is continuous on `configHull A` for any triangulation `T`. -/
lemma continuousOn_plLift {A : J → (ι → ℝ)} (ω : J → ℝ) {T : Finset (Finset J)}
    (hT : IsTriangulation A T) : ContinuousOn (plLift A ω T) (configHull A) := by
  rw [← hT.biUnion_simplexHull]
  suffices ∀ U : Finset (Finset J), U ⊆ T →
      ContinuousOn (plLift A ω T) (⋃ s ∈ U, simplexHull A s) from this T Finset.Subset.rfl
  intro U
  induction U using Finset.induction_on with
  | empty => intro _; simp
  | insert s U _ ih =>
    intro hsub
    have hsT : s ∈ T := hsub (Finset.mem_insert_self s U)
    have hcU : IsClosed (⋃ t ∈ U, simplexHull A t) := by
      simpa using (U.finite_toSet.isClosed_biUnion fun t _ ↦ (isCompact_simplexHull A t).isClosed)
    rw [Finset.set_biUnion_insert,
      continuousOn_union_iff_of_isClosed (isCompact_simplexHull A s).isClosed hcU]
    exact ⟨(continuous_liftedHyperplaneEval A ω s).continuousOn.congr fun _ hx ↦
      plLift_eq_liftedHyperplaneEval ω hT hsT hx, ih ((Finset.subset_insert s U).trans hsub)⟩

omit [DecidableEq J] in
/-- The affine span of at most `Fintype.card ι` points in `ι → ℝ` is a proper affine subspace. -/
lemma affineSpan_ne_top_of_card_le (A : J → (ι → ℝ)) {S : Finset J}
    (hS : S.card ≤ Fintype.card ι) : affineSpan ℝ (A '' (S : Set J)) ≠ ⊤ := by
  classical
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hc_pos := hne.card_pos
    have hfr := finrank_vectorSpan_image_finset_le ℝ A S (Nat.sub_add_cancel hc_pos).symm
    rw [Finset.coe_image] at hfr
    have hlt : Module.finrank ℝ (vectorSpan ℝ (A '' (S : Set J))) < Module.finrank ℝ (ι → ℝ) := by
      rw [Module.finrank_pi]; omega
    intro htop
    have hdir := congrArg AffineSubspace.direction htop
    rw [direction_affineSpan, AffineSubspace.direction_top] at hdir
    rw [hdir, finrank_top] at hlt; exact lt_irrefl _ hlt

/-- Distinct full-dimensional simplices intersect in at most `Fintype.card ι` vertices. -/
lemma card_inter_le_of_isFullSimplex_of_ne {A : J → (ι → ℝ)} {s₁ s₂ : Finset J}
    (hs₁ : IsFullSimplex A s₁) (hs₂ : IsFullSimplex A s₂) (hne : s₁ ≠ s₂) :
    (s₁ ∩ s₂).card ≤ Fintype.card ι := by
  have hc₁ := hs₁.card_eq; have hc₂ := hs₂.card_eq
  by_contra hgt
  have heq : s₁ ∩ s₂ = s₁ := Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
  exact hne (Finset.eq_of_subset_of_card_le (heq ▸ Finset.inter_subset_right) (by omega))

omit [DecidableEq J] in
private lemma liftedHyperplaneEval_affine_step {A : J → (ι → ℝ)} (ω : J → ℝ) {s : Finset J}
    (hs : IsFullSimplex A s) (p₀ q : ι → ℝ) {t₁ t₂ : ℝ} (ht₁ : t₁ ≠ 1) :
    liftedHyperplaneEval A ω s ((1 - t₂) • p₀ + t₂ • q) =
      ((1 - t₂) / (1 - t₁)) * liftedHyperplaneEval A ω s ((1 - t₁) • p₀ + t₁ • q) +
        ((t₂ - t₁) / (1 - t₁)) * liftedHyperplaneEval A ω s q := by
  have hne : 1 - t₁ ≠ 0 := sub_ne_zero.mpr ht₁.symm
  let c : Bool → ℝ := fun b ↦ if b then (1 - t₂) / (1 - t₁) else (t₂ - t₁) / (1 - t₁)
  let y : Bool → (ι → ℝ) := fun b ↦ if b then (1 - t₁) • p₀ + t₁ • q else q
  have hc : ∑ b ∈ (Finset.univ : Finset Bool), c b = 1 := by
    simp only [Fintype.sum_bool, c, ↓reduceIte, Bool.false_eq_true]; field_simp [hne]; ring
  have hy : ∑ b ∈ (Finset.univ : Finset Bool), c b • y b = (1 - t₂) • p₀ + t₂ • q := by
    ext i; simp only [Fintype.sum_bool, c, y, ↓reduceIte, Bool.false_eq_true, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]; field_simp [hne]; ring
  rw [← hy, liftedHyperplaneEval_sum_smul ω hs Finset.univ c y hc]; simp [c, y]

private lemma apply_notMem_simplexHull_of_notMem {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    (hT : IsTriangulation A T) {s₀ sStar : Finset J} (hs₀ : s₀ ∈ T) (hsStar : sStar ∈ T)
    {j : J} (hj_not_s₀ : j ∉ s₀) (hjStar : j ∈ sStar) : A j ∉ simplexHull A s₀ := by
  intro hq_mem
  have hq_inter : A j ∈ simplexHull A (s₀ ∩ sStar) := by
    rw [← hT.simplexHull_inter hs₀ hsStar]; exact ⟨hq_mem, apply_mem_simplexHull A hjStar⟩
  rcases mem_simplexHull_iff.mp hq_inter with ⟨w, _, hw1, hw_eq⟩
  let δ : J → ℝ := fun k ↦ if k = j then 1 else 0
  have h1 : liftedHyperplaneEval A δ sStar (A j) = 1 := by
    rw [liftedHyperplaneEval_apply_mem δ (hT.isFullSimplex hsStar) hjStar]; simp [δ]
  have h0 : liftedHyperplaneEval A δ sStar (A j) = 0 := by
    rw [← hw_eq, liftedHyperplaneEval_sum_smul δ (hT.isFullSimplex hsStar) (s₀ ∩ sStar) w A hw1]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rcases Finset.mem_inter.mp hk with ⟨hks₀, hksStar⟩
    rw [liftedHyperplaneEval_apply_mem δ (hT.isFullSimplex hsStar) hksStar]
    simp [δ, show k ≠ j from fun h ↦ hj_not_s₀ (h ▸ hks₀)]
  linarith

private lemma exists_generic_ray_start {A : J → (ι → ℝ)} {T : Finset (Finset J)}
    (hT : IsTriangulation A T) {s₀ : Finset J} (hs₀ : s₀ ∈ T) (j : J) :
    ∃ p₀ ∈ simplexHull A s₀, (∀ s ∈ T, p₀ ∈ simplexHull A s → s = s₀) ∧
      (∀ S ⊆ insert j (T.biUnion id), S.card ≤ Fintype.card ι → ∀ t₁ t₂ : ℝ, t₁ ≠ t₂ →
        (1 - t₁) • p₀ + t₁ • A j ∈ affineSpan ℝ (A '' (S : Set J)) →
        (1 - t₂) • p₀ + t₂ • A j ∈ affineSpan ℝ (A '' (S : Set J)) → False) ∧
      (∀ s₁ ∈ T, ∀ s₂ ∈ T, s₁ ≠ s₂ → ∀ t : ℝ, t < 1 →
        (1 - t) • p₀ + t • A j ∈ simplexHull A s₁ ∩ simplexHull A s₂ →
          (s₁ ∩ s₂).card = Fintype.card ι) := by
  let V : Finset J := insert j (T.biUnion id)
  let Small : Finset (Finset J) := V.powerset.filter fun S ↦ S.card ≤ Fintype.card ι
  let Bad : Set (ι → ℝ) := ⋃ S ∈ Small, (affineSpan ℝ (A '' (S : Set J)) : Set (ι → ℝ))
  have hBad_null : volume Bad = 0 := (measure_biUnion_null_iff Small.countable_toSet).mpr fun S hS ↦
    Measure.addHaar_affineSubspace volume _ (affineSpan_ne_top_of_card_le A
      (Finset.mem_filter.mp hS).2)
  have hs₀_vol_ne : volume (simplexHull A s₀) ≠ 0 := fun h0 ↦ by
    have hpos := (hT.isFullSimplex hs₀).normalizedSimplexVolume_pos
    rw [normalizedSimplexVolume_def, Measure.real, h0] at hpos; simp at hpos
  have hex_p₀ : ∃ p₀ ∈ simplexHull A s₀, p₀ ∉ Bad := by
    by_contra hall; push Not at hall; exact hs₀_vol_ne (measure_mono_null hall hBad_null)
  rcases hex_p₀ with ⟨p₀, hp₀_s₀, hp₀_good⟩
  have hsub_V : ∀ {s : Finset J}, s ∈ T → s ⊆ V := fun {s} hs x hx ↦
    Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨s, hs, hx⟩)
  have hG2 : ∀ S ⊆ V, S.card ≤ Fintype.card ι → ∀ t₁ t₂ : ℝ, t₁ ≠ t₂ →
      (1 - t₁) • p₀ + t₁ • A j ∈ affineSpan ℝ (A '' (S : Set J)) →
      (1 - t₂) • p₀ + t₂ • A j ∈ affineSpan ℝ (A '' (S : Set J)) → False := by
    intro S hSV hSc t₁ t₂ hne ht₁ ht₂
    have hsub_ne : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr hne.symm
    let β : ℝ := -t₁ / (t₂ - t₁)
    have hline : AffineMap.lineMap ((1 - t₁) • p₀ + t₁ • A j)
        ((1 - t₂) • p₀ + t₂ • A j) β = p₀ := by
      ext i; simp only [AffineMap.lineMap_apply_module, β, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hsub_ne]; ring
    exact hp₀_good (Set.mem_iUnion₂.mpr
      ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSV, hSc⟩,
        hline ▸ AffineMap.lineMap_mem β ht₁ ht₂⟩)
  refine ⟨p₀, hp₀_s₀, fun s hs hp₀_s ↦ ?_, hG2, fun s₁ hs₁ s₂ hs₂ hne t ht1 hγt ↦ ?_⟩
  · by_contra hne
    have hcard := card_inter_le_of_isFullSimplex_of_ne (hT.isFullSimplex hs₀)
      (hT.isFullSimplex hs) (Ne.symm hne)
    have hp₀_inter : p₀ ∈ simplexHull A (s₀ ∩ s) := by
      rw [← hT.simplexHull_inter hs₀ hs]; exact ⟨hp₀_s₀, hp₀_s⟩
    have hsub : simplexHull A (s₀ ∩ s) ⊆
        affineSpan ℝ (A '' ((s₀ ∩ s : Finset J) : Set J)) := by
      rw [simplexHull_def]; exact convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
    exact hp₀_good (Set.mem_iUnion₂.mpr ⟨s₀ ∩ s, Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.inter_subset_left.trans (hsub_V hs₀)), hcard⟩,
      hsub hp₀_inter⟩)
  · have hle := card_inter_le_of_isFullSimplex_of_ne (hT.isFullSimplex hs₁)
      (hT.isFullSimplex hs₂) hne
    by_contra hne_d
    have hlt_d : (s₁ ∩ s₂).card < Fintype.card ι := lt_of_le_of_ne hle hne_d
    have hSc : (insert j (s₁ ∩ s₂)).card ≤ Fintype.card ι := by
      have hc := Finset.card_insert_le j (s₁ ∩ s₂); omega
    have hSV : insert j (s₁ ∩ s₂) ⊆ V := Finset.insert_subset (Finset.mem_insert_self j _)
      (Finset.inter_subset_left.trans (hsub_V hs₁))
    have hγt_inter : (1 - t) • p₀ + t • A j ∈ simplexHull A (s₁ ∩ s₂) := by
      rw [← hT.simplexHull_inter hs₁ hs₂]; exact hγt
    have hsub : simplexHull A (s₁ ∩ s₂) ⊆
        affineSpan ℝ (A '' ((insert j (s₁ ∩ s₂) : Finset J) : Set J)) := by
      rw [simplexHull_def]; exact convexHull_min
        ((Set.image_mono (Finset.subset_insert j _)).trans (subset_affineSpan ℝ _))
        (affineSpan ℝ _).convex
    have hγ1 : (1 - (1 : ℝ)) • p₀ + (1 : ℝ) • A j ∈
        affineSpan ℝ (A '' ((insert j (s₁ ∩ s₂) : Finset J) : Set J)) := by
      have hmem : A j ∈ affineSpan ℝ (A '' ((insert j (s₁ ∩ s₂) : Finset J) : Set J)) :=
        subset_affineSpan ℝ _ ⟨j, Finset.mem_insert_self j _, rfl⟩
      simpa using hmem
    exact hG2 (insert j (s₁ ∩ s₂)) hSV hSc t 1 ht1.ne (hsub hγt_inter) hγ1

private lemma ray_adjacent_step {A : J → (ι → ℝ)} {ω : J → ℝ} {T : Finset (Finset J)}
    (hT : IsTriangulation A T) (hloc : SatisfiesLocalFolding A ω T) {j : J} {p₀ : ι → ℝ}
    (hG2 : ∀ S ⊆ insert j (T.biUnion id), S.card ≤ Fintype.card ι → ∀ t₁ t₂ : ℝ, t₁ ≠ t₂ →
      (1 - t₁) • p₀ + t₁ • A j ∈ affineSpan ℝ (A '' (S : Set J)) →
      (1 - t₂) • p₀ + t₂ • A j ∈ affineSpan ℝ (A '' (S : Set J)) → False)
    (hG3 : ∀ s₁ ∈ T, ∀ s₂ ∈ T, s₁ ≠ s₂ → ∀ t : ℝ, t < 1 →
      (1 - t) • p₀ + t • A j ∈ simplexHull A s₁ ∩ simplexHull A s₂ →
        (s₁ ∩ s₂).card = Fintype.card ι)
    {s₁ s₂ : Finset J} (hs₁_T : s₁ ∈ T) (hs₂_T : s₂ ∈ T) (hs₁₂_ne : s₁ ≠ s₂)
    {a₁ b₁ a₂ b₂ : ℝ} (hab₁ : a₁ < b₁) (hbs₁_lt_bs₂ : b₁ < b₂) (has₂_le : a₂ ≤ b₁)
    (hsub₁ : ∀ t ∈ Set.Icc a₁ b₁,
      t ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - t) • p₀ + t • A j ∈ simplexHull A s₁)
    (hsub₂ : ∀ t ∈ Set.Icc a₂ b₂,
      t ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - t) • p₀ + t • A j ∈ simplexHull A s₂)
    (hI_sub : ∀ {t₁ t₂ : ℝ}, t₁ ∈ Set.Icc a₁ b₁ → t₁ ∈ Set.Icc a₂ b₂ →
      t₂ ∈ Set.Icc a₁ b₁ → t₂ ∈ Set.Icc a₂ b₂ → t₁ = t₂) :
    liftedHyperplaneEval A ω s₁ (A j) < liftedHyperplaneEval A ω s₂ (A j) := by
  let γ : ℝ → (ι → ℝ) := fun t ↦ (1 - t) • p₀ + t • A j
  have hbs₁_mem := hsub₁ b₁ ⟨hab₁.le, le_rfl⟩
  have _has₂_eq : a₂ = b₁ := le_antisymm has₂_le <| by
    by_contra hlt
    let m : ℝ := max a₁ a₂
    have hm_lt : m < b₁ := max_lt hab₁ (not_le.mp hlt)
    exact hm_lt.ne (hI_sub ⟨le_max_left _ _, hm_lt.le⟩
      ⟨le_max_right _ _, hm_lt.le.trans hbs₁_lt_bs₂.le⟩ ⟨hab₁.le, le_rfl⟩
      ⟨has₂_le, hbs₁_lt_bs₂.le⟩)
  have ht₁_s₂ := hsub₂ b₁ ⟨has₂_le, hbs₁_lt_bs₂.le⟩
  have ht₂_s₂ := hsub₂ b₂ ⟨has₂_le.trans hbs₁_lt_bs₂.le, le_rfl⟩
  have hcard_inter : (s₁ ∩ s₂).card = Fintype.card ι :=
    hG3 s₁ hs₁_T s₂ hs₂_T hs₁₂_ne b₁ (lt_of_lt_of_le hbs₁_lt_bs₂ ht₂_s₂.1.2)
      ⟨hbs₁_mem.2, ht₁_s₂.2⟩
  have hf_eq_t₁ : liftedHyperplaneEval A ω s₁ (γ b₁) = liftedHyperplaneEval A ω s₂ (γ b₁) := by
    rw [← plLift_eq_liftedHyperplaneEval ω hT hs₁_T hbs₁_mem.2,
      ← plLift_eq_liftedHyperplaneEval ω hT hs₂_T ht₁_s₂.2]
  rcases mem_simplexHull_iff.mp ht₂_s₂.2 with ⟨c, hc0, hc1, hc_eq⟩
  have hex_v : ∃ v ∈ s₂ \ s₁, 0 < c v := by
    by_contra hall_zero; push Not at hall_zero
    have hczero : ∀ u ∈ s₂, u ∉ s₁ → c u = 0 := fun u hus₂ hus₁ ↦
      le_antisymm (hall_zero u (Finset.mem_sdiff.mpr ⟨hus₂, hus₁⟩)) (hc0 u hus₂)
    have hγt₂_inter : (1 - b₂) • p₀ + b₂ • A j ∈ simplexHull A (s₁ ∩ s₂) :=
      mem_simplexHull_iff.mpr ⟨c, fun u hu ↦ hc0 u (Finset.mem_inter.mp hu).2,
        hc1 ▸ (Finset.sum_subset Finset.inter_subset_right fun u hus₂ hu_not ↦
          hczero u hus₂ fun hus₁ ↦ hu_not (Finset.mem_inter.mpr ⟨hus₁, hus₂⟩)),
        hc_eq ▸ (Finset.sum_subset Finset.inter_subset_right fun u hus₂ hu_not ↦ by
          simp [hczero u hus₂ fun hus₁ ↦ hu_not (Finset.mem_inter.mpr ⟨hus₁, hus₂⟩)])⟩
    have hb₂_inter : (1 - b₂) • p₀ + b₂ • A j ∈ simplexHull A s₁ ∩ simplexHull A s₂ :=
      ⟨simplexHull_mono A Finset.inter_subset_left hγt₂_inter, ht₂_s₂.2⟩
    have hSV : s₁ ∩ s₂ ⊆ insert j (T.biUnion id) := fun x hx ↦
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨s₁, hs₁_T, (Finset.mem_inter.mp hx).1⟩)
    have hsub : simplexHull A (s₁ ∩ s₂) ⊆
        affineSpan ℝ (A '' ((s₁ ∩ s₂ : Finset J) : Set J)) := by
      rw [simplexHull_def]; exact convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
    exact hG2 (s₁ ∩ s₂) hSV
      (card_inter_le_of_isFullSimplex_of_ne (hT.isFullSimplex hs₁_T) (hT.isFullSimplex hs₂_T)
        hs₁₂_ne)
      b₁ b₂ hbs₁_lt_bs₂.ne
      (hsub ((hT.simplexHull_inter hs₁_T hs₂_T) ▸ ⟨hbs₁_mem.2, ht₁_s₂.2⟩))
      (hsub ((hT.simplexHull_inter hs₁_T hs₂_T) ▸ hb₂_inter))
  rcases hex_v with ⟨v, hv_sdiff, hcv_pos⟩
  rcases Finset.mem_sdiff.mp hv_sdiff with ⟨hv_s₂, _⟩
  have hdiff_t₂ : 0 < liftedHyperplaneEval A ω s₂ (γ b₂) -
      liftedHyperplaneEval A ω s₁ (γ b₂) := by
    dsimp only [γ]
    rw [← hc_eq, liftedHyperplaneEval_sum_smul ω (hT.isFullSimplex hs₂_T) s₂ c A hc1,
      liftedHyperplaneEval_sum_smul ω (hT.isFullSimplex hs₁_T) s₂ c A hc1,
      ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]; rw [← Finset.add_sum_erase _ _ hv_s₂]
    refine add_pos_of_pos_of_nonneg ?_ (Finset.sum_nonneg fun u hu ↦ ?_)
    · rw [liftedHyperplaneEval_apply_mem ω (hT.isFullSimplex hs₂_T) hv_s₂]
      exact mul_pos hcv_pos (sub_pos.mpr (hloc s₂ hs₂_T s₁ hs₁_T hs₁₂_ne.symm
        (by rw [Finset.inter_comm]; exact hcard_inter) v hv_sdiff))
    · have hus₂ := Finset.mem_of_mem_erase hu
      rw [liftedHyperplaneEval_apply_mem ω (hT.isFullSimplex hs₂_T) hus₂]
      by_cases hus₁ : u ∈ s₁
      · rw [liftedHyperplaneEval_apply_mem ω (hT.isFullSimplex hs₁_T) hus₁, sub_self, mul_zero]
      · exact mul_nonneg (hc0 u hus₂) (sub_nonneg.mpr (hloc s₂ hs₂_T s₁ hs₁_T hs₁₂_ne.symm
          (by rw [Finset.inter_comm]; exact hcard_inter) u
          (Finset.mem_sdiff.mpr ⟨hus₂, hus₁⟩)).le)
  have hbs₁_lt : b₁ < 1 := lt_of_lt_of_le hbs₁_lt_bs₂ ht₂_s₂.1.2
  have hstep₁ := liftedHyperplaneEval_affine_step ω (hT.isFullSimplex hs₁_T) p₀ (A j)
    hbs₁_lt.ne (t₂ := b₂)
  have hstep₂ := liftedHyperplaneEval_affine_step ω (hT.isFullSimplex hs₂_T) p₀ (A j)
    hbs₁_lt.ne (t₂ := b₂)
  change liftedHyperplaneEval A ω s₁ (γ b₂) = _ at hstep₁
  change liftedHyperplaneEval A ω s₂ (γ b₂) = _ at hstep₂
  rw [hstep₂, hstep₁, hf_eq_t₁] at hdiff_t₂
  have hmul_pos : 0 < ((b₂ - b₁) / (1 - b₁)) *
      (liftedHyperplaneEval A ω s₂ (A j) - liftedHyperplaneEval A ω s₁ (A j)) := by linarith
  exact sub_pos.mp (pos_of_mul_pos_right hmul_pos
    (div_pos (sub_pos.mpr hbs₁_lt_bs₂) (sub_pos.mpr hbs₁_lt)).le)

/-- **De Loera–Rambau–Santos Theorem 2.3.20 (Local Wall-Folding Criterion)**: for a triangulation
`T` of a point configuration `A` covering every vertex index `j : J`, `T` is regular with respect
to `ω` if and only if `T` satisfies the local wall-folding condition across interior ridges. -/
theorem isRegularTriangulationWith_iff_satisfiesLocalFolding {A : J → (ι → ℝ)} {ω : J → ℝ}
    {T : Finset (Finset J)} (hT : IsTriangulation A T) (hcov : ∀ j : J, ∃ s ∈ T, j ∈ s) :
    IsRegularTriangulationWith A ω T ↔ SatisfiesLocalFolding A ω T := by
  refine ⟨IsRegularTriangulationWith.satisfiesLocalFolding, fun hloc ↦ ⟨hT, ?_⟩⟩
  intro s₀ hs₀ j hj_not_s₀
  obtain ⟨sStar, hsStar, hjStar⟩ := hcov j
  have hq_not_s₀ := apply_notMem_simplexHull_of_notMem hT hs₀ hsStar hj_not_s₀ hjStar
  obtain ⟨p₀, hp₀_s₀, hG1, hG2, hG3⟩ := exists_generic_ray_start hT hs₀ j
  let γ : ℝ → (ι → ℝ) := fun t ↦ (1 - t) • p₀ + t • A j
  have hγ_mem_hull : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ configHull A := fun t ht ↦
    (convex_configHull A) (simplexHull_subset_configHull A s₀ hp₀_s₀) (apply_mem_configHull A j)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  let I : Finset J → Set ℝ := fun s ↦ {t ∈ Set.Icc (0 : ℝ) 1 | γ t ∈ simplexHull A s}
  have hI_closed : ∀ s, IsClosed (I s) := fun s ↦
    isClosed_Icc.inter ((isCompact_simplexHull A s).isClosed.preimage (by fun_prop))
  have hI_bddBelow : ∀ s, BddBelow (I s) := fun _ ↦ ⟨0, fun _ ht ↦ ht.1.1⟩
  have hI_bddAbove : ∀ s, BddAbove (I s) := fun _ ↦ ⟨1, fun _ ht ↦ ht.1.2⟩
  have hI_convex : ∀ s, Convex ℝ (I s) := fun s t₁ ht₁ t₂ ht₂ u v hu hv huv ↦ by
    refine ⟨(convex_Icc (0 : ℝ) 1) ht₁.1 ht₂.1 hu hv huv, ?_⟩
    have hγ_comb : γ (u * t₁ + v * t₂) = u • γ t₁ + v • γ t₂ := by
      ext i; simp only [γ, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      calc (1 - (u * t₁ + v * t₂)) * p₀ i + (u * t₁ + v * t₂) * A j i
        _ = ((u + v) - (u * t₁ + v * t₂)) * p₀ i + (u * t₁ + v * t₂) * A j i := by rw [huv]
        _ = u * ((1 - t₁) * p₀ i + t₁ * A j i) + v * ((1 - t₂) * p₀ i + t₂ * A j i) := by ring
    simp only [smul_eq_mul, hγ_comb]; exact (convex_simplexHull A s) ht₁.2 ht₂.2 hu hv huv
  let a : Finset J → ℝ := fun s ↦ sInf (I s)
  let b : Finset J → ℝ := fun s ↦ sSup (I s)
  have ha_mem : ∀ {s}, (I s).Nonempty → a s ∈ I s :=
    fun {s} hne ↦ (hI_closed s).csInf_mem hne (hI_bddBelow s)
  have hb_mem : ∀ {s}, (I s).Nonempty → b s ∈ I s :=
    fun {s} hne ↦ (hI_closed s).csSup_mem hne (hI_bddAbove s)
  have hI_eq_Icc : ∀ {s}, (I s).Nonempty → I s = Set.Icc (a s) (b s) := fun {s} hne ↦
    Set.ext fun t ↦ ⟨fun ht ↦ ⟨csInf_le (hI_bddBelow s) ht, le_csSup (hI_bddAbove s) ht⟩,
      fun ht ↦ ((Icc_subset_segment (x := a s) (y := b s)).trans
        ((hI_convex s).segment_subset (ha_mem hne) (hb_mem hne))) ht⟩
  have hI_subsingleton : ∀ s₁ ∈ T, ∀ s₂ ∈ T, s₁ ≠ s₂ → (I s₁ ∩ I s₂).Subsingleton := by
    intro s₁ hs₁ s₂ hs₂ hne t₁ ht₁ t₂ ht₂; by_contra hne_t
    have hSV : s₁ ∩ s₂ ⊆ insert j (T.biUnion id) := fun x hx ↦
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨s₁, hs₁, (Finset.mem_inter.mp hx).1⟩)
    have hsub : simplexHull A (s₁ ∩ s₂) ⊆ affineSpan ℝ (A '' ((s₁ ∩ s₂ : Finset J) : Set J)) := by
      rw [simplexHull_def]; exact convexHull_min (subset_affineSpan ℝ _) (affineSpan ℝ _).convex
    have hm₁ : γ t₁ ∈ simplexHull A (s₁ ∩ s₂) := by
      rw [← hT.simplexHull_inter hs₁ hs₂]; exact ⟨ht₁.1.2, ht₁.2.2⟩
    have hm₂ : γ t₂ ∈ simplexHull A (s₁ ∩ s₂) := by
      rw [← hT.simplexHull_inter hs₁ hs₂]; exact ⟨ht₂.1.2, ht₂.2.2⟩
    exact hG2 (s₁ ∩ s₂) hSV
      (card_inter_le_of_isFullSimplex_of_ne (hT.isFullSimplex hs₁) (hT.isFullSimplex hs₂) hne)
      t₁ t₂ hne_t (hsub hm₁) (hsub hm₂)
  let Tpos : Finset (Finset J) := by classical exact T.filter fun s ↦ (I s).Nonempty ∧ a s < b s
  have hright_step : ∀ t : ℝ, 0 ≤ t → t < 1 → ∃ s ∈ Tpos, a s ≤ t ∧ t < b s := by
    classical
    intro t ht0 ht1
    let Tne : Finset (Finset J) := T.filter fun s ↦ (I s).Nonempty
    let Fgt : Finset ℝ := (insert 1 (Tne.biUnion fun s ↦ {a s, b s})).filter (t < ·)
    have h1_mem : (1 : ℝ) ∈ Fgt := Finset.mem_filter.mpr ⟨Finset.mem_insert_self 1 _, ht1⟩
    let r : ℝ := Fgt.min' ⟨1, h1_mem⟩
    have htr : t < r := (Finset.mem_filter.mp (Finset.min'_mem Fgt ⟨1, h1_mem⟩)).2
    have hr1 : r ≤ 1 := Finset.min'_le Fgt 1 h1_mem
    have hu_Icc : (t + r) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    rcases Set.mem_iUnion₂.mp (hT.biUnion_simplexHull.symm ▸ hγ_mem_hull ((t + r) / 2) hu_Icc)
      with ⟨s, hsT, hγu_s⟩
    have hu_Is : (t + r) / 2 ∈ I s := ⟨hu_Icc, hγu_s⟩
    have hs_ne : (I s).Nonempty := ⟨(t + r) / 2, hu_Is⟩
    have ha_F : a s ∈ insert 1 (Tne.biUnion fun s ↦ {a s, b s}) :=
      Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr
        ⟨s, Finset.mem_filter.mpr ⟨hsT, hs_ne⟩, by simp⟩)
    have hu_ab : (t + r) / 2 ∈ Set.Icc (a s) (b s) := by rw [← hI_eq_Icc hs_ne]; exact hu_Is
    rcases hu_ab with ⟨has_u, hub_s⟩
    have has_le_t : a s ≤ t := by
      by_contra hgt
      linarith [Finset.min'_le Fgt (a s) (Finset.mem_filter.mpr ⟨ha_F, not_le.mp hgt⟩)]
    exact ⟨s, Finset.mem_filter.mpr ⟨hsT, hs_ne, by linarith⟩, has_le_t, by linarith⟩
  obtain ⟨sStart, hsStart_pos, ha_start, _⟩ := hright_step 0 le_rfl zero_lt_one
  have hsStart_T : sStart ∈ T := by classical exact (Finset.mem_filter.mp hsStart_pos).1
  have hsStart_ne : (I sStart).Nonempty := by
    classical exact (Finset.mem_filter.mp hsStart_pos).2.1
  have h0_mem_start : (0 : ℝ) ∈ I sStart :=
    le_antisymm ha_start (ha_mem hsStart_ne).1.1 ▸ ha_mem hsStart_ne
  have hsStart_eq_s₀ : sStart = s₀ := hG1 sStart hsStart_T (by simpa [γ] using h0_mem_start.2)
  have hs₀_pos : s₀ ∈ Tpos := hsStart_eq_s₀ ▸ hsStart_pos
  have hs₀_ne : (I s₀).Nonempty := hsStart_eq_s₀ ▸ hsStart_ne
  have hbs₀_lt_one : b s₀ < 1 := lt_of_le_of_ne (hb_mem hs₀_ne).1.2 fun hb1 ↦
    hq_not_s₀ (by simpa [γ] using (hb1 ▸ hb_mem hs₀_ne : (1 : ℝ) ∈ I s₀).2)
  suffices hclaim : ∀ (n : ℕ) (s₁ : Finset J), s₁ ∈ Tpos →
      (by classical exact (Tpos.filter fun s ↦ b s₁ < b s).card) = n →
      (b s₁ = 1 → liftedHyperplaneEval A ω s₁ (A j) = ω j) ∧
        (b s₁ < 1 → liftedHyperplaneEval A ω s₁ (A j) < ω j) from
    (hclaim _ s₀ hs₀_pos rfl).2 hbs₀_lt_one
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    classical
    intro s₁ hs₁_pos hcard_n
    rcases Finset.mem_filter.mp hs₁_pos with ⟨hs₁_T, hs₁_ne, hab₁⟩
    refine ⟨fun hb1 ↦ ?_, fun hblt ↦ ?_⟩
    · have h1_mem : (1 : ℝ) ∈ I s₁ := hb1 ▸ hb_mem hs₁_ne
      have h1 := plLift_eq_liftedHyperplaneEval ω hT hs₁_T (by simpa [γ] using h1_mem.2)
      have h2 := plLift_eq_liftedHyperplaneEval ω hT hsStar (apply_mem_simplexHull A hjStar)
      rw [liftedHyperplaneEval_apply_mem ω (hT.isFullSimplex hsStar) hjStar] at h2
      exact h1.symm.trans h2
    · obtain ⟨s₂, hs₂_pos, has₂_le, hbs₁_lt_bs₂⟩ := hright_step (b s₁) (hb_mem hs₁_ne).1.1 hblt
      rcases Finset.mem_filter.mp hs₂_pos with ⟨hs₂_T, hs₂_ne, _⟩
      have hs₁₂_ne : s₁ ≠ s₂ := fun heq ↦ (lt_irrefl (b s₁)) (heq ▸ hbs₁_lt_bs₂)
      have hfq_lt : liftedHyperplaneEval A ω s₁ (A j) < liftedHyperplaneEval A ω s₂ (A j) :=
        ray_adjacent_step hT hloc hG2 hG3 hs₁_T hs₂_T hs₁₂_ne hab₁ hbs₁_lt_bs₂ has₂_le
          (fun _ ht ↦ show _ ∈ I s₁ from (hI_eq_Icc hs₁_ne).symm ▸ ht)
          (fun _ ht ↦ show _ ∈ I s₂ from (hI_eq_Icc hs₂_ne).symm ▸ ht)
          fun ht₁ ht₂ ht₃ ht₄ ↦ hI_subsingleton s₁ hs₁_T s₂ hs₂_T hs₁₂_ne
            ⟨(hI_eq_Icc hs₁_ne).symm ▸ ht₁, (hI_eq_Icc hs₂_ne).symm ▸ ht₂⟩
            ⟨(hI_eq_Icc hs₁_ne).symm ▸ ht₃, (hI_eq_Icc hs₂_ne).symm ▸ ht₄⟩
      have hsub_ssub : Tpos.filter (fun s ↦ b s₂ < b s) ⊂ Tpos.filter (fun s ↦ b s₁ < b s) :=
        Finset.ssubset_iff_of_subset
          (fun s hs ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1,
            hbs₁_lt_bs₂.trans (Finset.mem_filter.mp hs).2⟩) |>.mpr
          ⟨s₂, Finset.mem_filter.mpr ⟨hs₂_pos, hbs₁_lt_bs₂⟩, by simp⟩
      obtain ⟨h_eq, h_lt⟩ := ih _ (hcard_n ▸ Finset.card_lt_card hsub_ssub) s₂ hs₂_pos rfl
      rcases eq_or_lt_of_le (hb_mem hs₂_ne).1.2 with hb2_eq | hb2_lt
      · exact hfq_lt.trans_eq (h_eq hb2_eq)
      · exact hfq_lt.trans (h_lt hb2_lt)

/-- Specialization of `isRegularTriangulationWith_iff_satisfiesLocalFolding` when `A` is injective
and every point `A j` is an extreme point of `configHull A`. -/
theorem isRegularTriangulationWith_iff_satisfiesLocalFolding_of_extremePoints
    {A : J → (ι → ℝ)} {ω : J → ℝ} {T : Finset (Finset J)} (hinj : Function.Injective A)
    (hext : ∀ j, A j ∈ (configHull A).extremePoints ℝ) (hT : IsTriangulation A T) :
    IsRegularTriangulationWith A ω T ↔ SatisfiesLocalFolding A ω T :=
  isRegularTriangulationWith_iff_satisfiesLocalFolding hT
    (hT.exists_mem_of_extremePoints hinj hext)
end RegularTriangulation

/-! ### 3. Concrete Regularity Witnesses on the Unit Square -/

section UnitSquareRegular

private def planeAffineMap (c₀ c₁ c : ℝ) : (Fin 2 → ℝ) →ᵃ[ℝ] ℝ :=
  ({ toFun := fun x ↦ c₀ * x 0 + c₁ * x 1
     map_add' := fun x y ↦ by simp; ring
     map_smul' := fun r x ↦ by simp; ring } : (Fin 2 → ℝ) →ₗ[ℝ] ℝ).toAffineMap +
    AffineMap.const ℝ (Fin 2 → ℝ) c

/-- `unitSquareTriangDiag` is a regular triangulation of `unitSquareConfig`. -/
theorem isRegularTriangulation_unitSquareTriangDiag :
    IsRegularTriangulation unitSquareConfig unitSquareTriangDiag := by
  let ω : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then 0 else 1
  have hT := isUnimodularTriangulation_unitSquareTriangDiag.isTriangulation
  refine ⟨ω, hT, fun s hs p hp_not ↦ ?_⟩
  rw [unitSquareTriangDiag_def] at hs
  rcases Finset.mem_insert.mp hs with rfl | hs'
  · rw [← eq_liftedHyperplaneEval_of_forall_mem (f := planeAffineMap 1 (-1) 0)
      (hT.isFullSimplex (by simp [unitSquareTriangDiag_def]))
      (by rintro ⟨b₁, b₂⟩ hq; cases b₁ <;> cases b₂ <;> simp [planeAffineMap, ω] at hq ⊢)]
    rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [planeAffineMap, ω] at hp_not ⊢
  · have hs_eq := Finset.mem_singleton.mp hs'; subst hs_eq
    rw [← eq_liftedHyperplaneEval_of_forall_mem (f := planeAffineMap (-1) 1 0)
      (hT.isFullSimplex (by simp [unitSquareTriangDiag_def]))
      (by rintro ⟨b₁, b₂⟩ hq; cases b₁ <;> cases b₂ <;> simp [planeAffineMap, ω] at hq ⊢)]
    rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [planeAffineMap, ω] at hp_not ⊢

/-- `unitSquareTriangAntiDiag` is a regular triangulation of `unitSquareConfig`. -/
theorem isRegularTriangulation_unitSquareTriangAntiDiag :
    IsRegularTriangulation unitSquareConfig unitSquareTriangAntiDiag := by
  let ω : Bool × Bool → ℝ := fun p ↦ if p.1 = p.2 then 1 else 0
  have hT := isUnimodularTriangulation_unitSquareTriangAntiDiag.isTriangulation
  refine ⟨ω, hT, fun s hs p hp_not ↦ ?_⟩
  rw [unitSquareTriangAntiDiag_def] at hs
  rcases Finset.mem_insert.mp hs with rfl | hs'
  · rw [← eq_liftedHyperplaneEval_of_forall_mem (f := planeAffineMap (-1) (-1) 1)
      (hT.isFullSimplex (by simp [unitSquareTriangAntiDiag_def]))
      (by rintro ⟨b₁, b₂⟩ hq; cases b₁ <;> cases b₂ <;> simp [planeAffineMap, ω] at hq ⊢)]
    rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [planeAffineMap, ω] at hp_not ⊢
  · have hs_eq := Finset.mem_singleton.mp hs'; subst hs_eq
    rw [← eq_liftedHyperplaneEval_of_forall_mem (f := planeAffineMap 1 1 (-1))
      (hT.isFullSimplex (by simp [unitSquareTriangAntiDiag_def]))
      (by rintro ⟨b₁, b₂⟩ hq; cases b₁ <;> cases b₂ <;> simp [planeAffineMap, ω] at hq ⊢)]
    rcases p with ⟨b₁, b₂⟩; cases b₁ <;> cases b₂ <;> simp [planeAffineMap, ω] at hp_not ⊢

end UnitSquareRegular

end PaperLib.PointConfiguration
