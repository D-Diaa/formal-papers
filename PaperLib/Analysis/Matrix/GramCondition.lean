module

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.HermitianInverse
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Gram Matrix Conditioning, Precision Diagonals, and Sequential Projection Residuals

Finite orthogonal projection residuals, rank-one Frisch--Waugh--Lovell subspace updates,
precision-matrix diagonal identities for positive definite Gram matrices, condition-number bounds
for unit-column Gram matrices, and sequential residual lower bounds.

## Main declarations

- `Submodule.hasOrthogonalProjection_sup_span_singleton`,
  `Submodule.starProjection_sup_span_singleton_apply`,
  `Submodule.sub_starProjection_sup_span_singleton`,
  `Submodule.norm_sq_sub_starProjection_sup_span_singleton`: rank-one orthogonal projection
  update onto `W ⊔ ℝ ∙ u` for `[W.HasOrthogonalProjection]`.
- `Matrix.orthoProjResidual`: orthogonal residual `x - proj_{span(g(S))}(x)` with orthogonality,
  Pythagorean, contraction, linearity, idempotence, and inclusion antitonicity API.
- `Matrix.orthoProjResidual_insert`, `Matrix.norm_orthoProjResidual_insert_sq`,
  `Matrix.norm_sq_mul_orthoProjResidual_insert_sq`,
  `Matrix.norm_sq_mul_orthoProjResidual_insert_le`: Frisch--Waugh--Lovell update, $R^2$ drop,
  and partial-residual symmetry.
- `Matrix.norm_orthoProjResidual_pos_of_linearIndependent`,
  `Matrix.norm_orthoProjResidual_erase_pos`, `Matrix.gramInv_diag_mul_orthoProjResidual_sq`,
  `Matrix.gramInv_diag_eq_inv_orthoProjResidual_sq`: precision diagonal `(gram ℝ g)⁻¹ i i`.
- `Matrix.gram_trace_eq_card_of_unit`, `Matrix.inf'_norm_orthoProjResidual_erase_pos`,
  `Matrix.gram_eigenvaluesInc_pos`, `Matrix.gram_eigenvaluesInc_ratio_le_sq_div`,
  `Matrix.gram_condition_le_sq_div`: trace and condition-number bound `(p / φ)²`.
- `Matrix.orthoProjResidual_sq_ge_of_sequential`,
  `Matrix.orthoProjResidual_ge_pow_of_sequential`: sequential lower bound on leave-one-out
  residuals.
- `Matrix.gram_condition_fin_two_witness`, `Matrix.orthoProjResidual_sequential_fin_two_witness`:
  concrete `Fin 2` non-vacuity and sharpness witnesses.
-/

public section

open scoped RealInnerProductSpace

namespace Submodule

section RankOneUpdate

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma span_sup_singleton_eq_sup_residual (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (u : E) :
    W ⊔ ℝ ∙ u = W ⊔ ℝ ∙ (u - W.starProjection u) := by
  refine le_antisymm
    (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr ?_))
    (sup_le le_sup_left ((span_singleton_le_iff_mem _ _).mpr
      (sub_mem (mem_sup_right (mem_span_singleton_self u))
        (mem_sup_left (starProjection_apply_mem W u)))))
  simpa only [add_sub_cancel] using add_mem (mem_sup_left (starProjection_apply_mem W u))
    (mem_sup_right (mem_span_singleton_self (u - W.starProjection u)))

private lemma sub_add_starProjection_singleton_mem_orthogonal (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (u x : E) :
    x - (W.starProjection x + (ℝ ∙ (u - W.starProjection u)).starProjection x) ∈
      (W ⊔ ℝ ∙ u)ᗮ := by
  set r : E := u - W.starProjection u
  have hr : r ∈ Wᗮ := sub_starProjection_mem_orthogonal u
  have h1d : FiniteDimensional ℝ (ℝ ∙ r) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton r)
  rw [span_sup_singleton_eq_sup_residual W u, mem_orthogonal]
  intro z hz
  obtain ⟨w, hw, y, hy, rfl⟩ := mem_sup.mp hz
  obtain ⟨c, rfl⟩ := mem_span_singleton.mp hy
  obtain ⟨t, ht⟩ := mem_span_singleton.mp (starProjection_apply_mem (ℝ ∙ r) x)
  have hw_orth : ⟪w, x - (W.starProjection x + (ℝ ∙ r).starProjection x)⟫ = 0 := by
    have h1 : ⟪w, x - W.starProjection x⟫ = 0 :=
      real_inner_comm w _ ▸ starProjection_inner_eq_zero x w hw
    have h2 : ⟪w, (ℝ ∙ r).starProjection x⟫ = 0 := by
      rw [← ht, real_inner_smul_right, (mem_orthogonal W r).mp hr w hw, mul_zero]
    rw [sub_add_eq_sub_sub, inner_sub_right, h1, h2, sub_zero]
  have hr_orth : ⟪c • r, x - (W.starProjection x + (ℝ ∙ r).starProjection x)⟫ = 0 := by
    have h1 : ⟪c • r, x - (ℝ ∙ r).starProjection x⟫ = 0 :=
      real_inner_comm (c • r) _ ▸
        starProjection_inner_eq_zero x (c • r) (smul_mem _ c (mem_span_singleton_self r))
    have h2 : ⟪c • r, W.starProjection x⟫ = 0 := by
      rw [real_inner_smul_left, real_inner_comm,
        (mem_orthogonal W r).mp hr _ (starProjection_apply_mem W x), mul_zero]
    rw [show x - (W.starProjection x + (ℝ ∙ r).starProjection x) =
        (x - (ℝ ∙ r).starProjection x) - W.starProjection x by abel,
      inner_sub_right, h1, h2, sub_zero]
  rw [inner_add_left, hw_orth, hr_orth, add_zero]

/-- Adjoining a single vector `u` to a submodule `W` with `[W.HasOrthogonalProjection]`
preserves existence of the orthogonal projection. -/
theorem hasOrthogonalProjection_sup_span_singleton (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (u : E) : (W ⊔ ℝ ∙ u).HasOrthogonalProjection := by
  refine ⟨fun x ↦ ?_⟩
  have h1d : FiniteDimensional ℝ (ℝ ∙ (u - W.starProjection u)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  refine ⟨W.starProjection x + (ℝ ∙ (u - W.starProjection u)).starProjection x, ?_,
    sub_add_starProjection_singleton_mem_orthogonal W u x⟩
  rw [span_sup_singleton_eq_sup_residual W u]
  exact add_mem (mem_sup_left (starProjection_apply_mem W x))
    (mem_sup_right (starProjection_apply_mem _ x))

/-- Orthogonal projection onto `W ⊔ ℝ ∙ u` splits orthogonally into the projection onto `W`
and the projection onto the line spanned by `u - W.starProjection u`. -/
theorem starProjection_sup_span_singleton_apply (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (u : E) [(W ⊔ ℝ ∙ u).HasOrthogonalProjection] (x : E) :
    (W ⊔ ℝ ∙ u).starProjection x =
      W.starProjection x +
        (let _ : FiniteDimensional ℝ (ℝ ∙ (u - W.starProjection u)) :=
          FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _);
        (ℝ ∙ (u - W.starProjection u)).starProjection x) := by
  have h1d : FiniteDimensional ℝ (ℝ ∙ (u - W.starProjection u)) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton _)
  refine eq_starProjection_of_mem_orthogonal ?_
    (sub_add_starProjection_singleton_mem_orthogonal W u x)
  rw [span_sup_singleton_eq_sup_residual W u]
  exact add_mem (mem_sup_left (starProjection_apply_mem W x))
    (mem_sup_right (starProjection_apply_mem _ x))

/-- Explicit rank-one residual update formula for `x - (W ⊔ ℝ ∙ u).starProjection x`. -/
theorem sub_starProjection_sup_span_singleton (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (u : E) [(W ⊔ ℝ ∙ u).HasOrthogonalProjection] (x : E) :
    x - (W ⊔ ℝ ∙ u).starProjection x =
      (x - W.starProjection x) -
        (⟪u - W.starProjection u, x⟫ / ‖u - W.starProjection u‖ ^ 2) •
          (u - W.starProjection u) := by
  rw [starProjection_sup_span_singleton_apply]
  dsimp only
  rw [starProjection_singleton, sub_add_eq_sub_sub, RCLike.ofReal_real_eq_id, id_eq]

/-- Pythagorean squared-norm reduction for the residual of `x` after adjoining `u` to `W`. -/
theorem norm_sq_sub_starProjection_sup_span_singleton (W : Submodule ℝ E)
    [W.HasOrthogonalProjection] (u : E) [(W ⊔ ℝ ∙ u).HasOrthogonalProjection] (x : E) :
    ‖x - (W ⊔ ℝ ∙ u).starProjection x‖ ^ 2 =
      ‖x - W.starProjection x‖ ^ 2 -
        ⟪x, u - W.starProjection u⟫ ^ 2 / ‖u - W.starProjection u‖ ^ 2 := by
  set r : E := u - W.starProjection u
  have h1d : FiniteDimensional ℝ (ℝ ∙ r) :=
    FiniteDimensional.span_of_finite ℝ (Set.finite_singleton r)
  have hsplit : x - W.starProjection x =
      (x - (W ⊔ ℝ ∙ u).starProjection x) + (ℝ ∙ r).starProjection x := by
    rw [starProjection_sup_span_singleton_apply]; abel
  have horth : ⟪x - (W ⊔ ℝ ∙ u).starProjection x, (ℝ ∙ r).starProjection x⟫ = 0 := by
    have hr_mem : r ∈ W ⊔ ℝ ∙ u :=
      sub_mem (mem_sup_right (mem_span_singleton_self u))
        (mem_sup_left (starProjection_apply_mem W u))
    rw [real_inner_comm]
    exact (mem_orthogonal (W ⊔ ℝ ∙ u) _).mp (sub_starProjection_mem_orthogonal x) _
      (((span_singleton_le_iff_mem _ _).mpr hr_mem) (starProjection_apply_mem (ℝ ∙ r) x))
  have hpyth : ‖x - W.starProjection x‖ ^ 2 =
      ‖x - (W ⊔ ℝ ∙ u).starProjection x‖ ^ 2 + ‖(ℝ ∙ r).starProjection x‖ ^ 2 := by
    simpa only [sq] using
      (congrArg (fun v ↦ ‖v‖ * ‖v‖) hsplit).trans
        (norm_add_sq_eq_norm_sq_add_norm_sq_real horth)
  have hproj_sq : ‖(ℝ ∙ r).starProjection x‖ ^ 2 = ⟪x, r⟫ ^ 2 / ‖r‖ ^ 2 := by
    rw [starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    by_cases hr0 : ‖r‖ = 0 <;> [simp [hr0]; (rw [div_pow, real_inner_comm]; field_simp)]
  linarith

end RankOneUpdate

end Submodule

namespace Matrix

/-! ### 1. Orthogonal Projection Residuals -/

section OrthoProjResidual

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma hasOrthogonalProjection_span_image (g : ι → E) (S : Finset ι) :
    (Submodule.span ℝ (g '' (S : Set ι))).HasOrthogonalProjection := by
  have : FiniteDimensional ℝ (Submodule.span ℝ (g '' (S : Set ι))) :=
    FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image g)
  infer_instance

/-- Orthogonal projection residual `x - proj_{span(g(S))}(x)` of `x : E` against the linear span
of `{g j | j ∈ S}`. -/
noncomputable def orthoProjResidual (g : ι → E) (S : Finset ι) (x : E) : E :=
  let _ : FiniteDimensional ℝ (Submodule.span ℝ (g '' (S : Set ι))) :=
    FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image g)
  x - (Submodule.span ℝ (g '' (S : Set ι))).starProjection x

/-- Definitional expansion of `Matrix.orthoProjResidual` via `Submodule.starProjection`. -/
theorem orthoProjResidual_def (g : ι → E) (S : Finset ι) (x : E) :
    let _ : FiniteDimensional ℝ (Submodule.span ℝ (g '' (S : Set ι))) :=
      FiniteDimensional.span_of_finite ℝ (S.finite_toSet.image g)
    orthoProjResidual g S x = x - (Submodule.span ℝ (g '' (S : Set ι))).starProjection x := by
  unfold orthoProjResidual; rfl

/-- Rewrites `Matrix.orthoProjResidual` using any `HasOrthogonalProjection` instance on
`Submodule.span ℝ (g '' (S : Set ι))`. -/
theorem orthoProjResidual_eq_sub_starProjection (g : ι → E) (S : Finset ι) (x : E)
    [(Submodule.span ℝ (g '' (S : Set ι))).HasOrthogonalProjection] :
    orthoProjResidual g S x = x - (Submodule.span ℝ (g '' (S : Set ι))).starProjection x := by
  unfold orthoProjResidual; rfl

/-- The residual `orthoProjResidual g S x` lies in `(span {g j | j ∈ S})ᗮ`. -/
theorem orthoProjResidual_mem_orthogonal (g : ι → E) (S : Finset ι) (x : E) :
    orthoProjResidual g S x ∈ (Submodule.span ℝ (g '' (S : Set ι)))ᗮ := by
  have := hasOrthogonalProjection_span_image g S
  rw [orthoProjResidual_eq_sub_starProjection]
  exact Submodule.sub_starProjection_mem_orthogonal x

/-- Every vector in `span {g j | j ∈ S}` has zero inner product with `orthoProjResidual g S x`. -/
theorem inner_orthoProjResidual_eq_zero (g : ι → E) (S : Finset ι) (x : E) {w : E}
    (hw : w ∈ Submodule.span ℝ (g '' (S : Set ι))) :
    ⟪orthoProjResidual g S x, w⟫ = 0 := by
  have := hasOrthogonalProjection_span_image g S
  rw [orthoProjResidual_eq_sub_starProjection]
  exact Submodule.starProjection_inner_eq_zero x w hw

/-- Symmetric inner-product orthogonality against `span {g j | j ∈ S}`. -/
theorem inner_mem_orthoProjResidual_eq_zero (g : ι → E) (S : Finset ι) (x : E) {w : E}
    (hw : w ∈ Submodule.span ℝ (g '' (S : Set ι))) :
    ⟪w, orthoProjResidual g S x⟫ = 0 :=
  real_inner_comm (orthoProjResidual g S x) w ▸ inner_orthoProjResidual_eq_zero g S x hw

/-- Each generator `g k` with `k ∈ S` is orthogonal to `orthoProjResidual g S x`. -/
theorem inner_apply_orthoProjResidual_eq_zero (g : ι → E) {S : Finset ι} (x : E) {k : ι}
    (hk : k ∈ S) : ⟪g k, orthoProjResidual g S x⟫ = 0 :=
  inner_mem_orthoProjResidual_eq_zero g S x
    (Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩)

/-- Each generator `g k` (`k ∈ S`) has zero right inner product with `orthoProjResidual g S x`. -/
theorem orthoProjResidual_inner_apply_eq_zero (g : ι → E) {S : Finset ι} (x : E) {k : ι}
    (hk : k ∈ S) : ⟪orthoProjResidual g S x, g k⟫ = 0 :=
  real_inner_comm (g k) (orthoProjResidual g S x) ▸
    inner_apply_orthoProjResidual_eq_zero g x hk

/-- The projection `x - orthoProjResidual g S x` lies in `span {g j | j ∈ S}`. -/
theorem sub_orthoProjResidual_mem_span (g : ι → E) (S : Finset ι) (x : E) :
    x - orthoProjResidual g S x ∈ Submodule.span ℝ (g '' (S : Set ι)) := by
  have := hasOrthogonalProjection_span_image g S
  rw [orthoProjResidual_eq_sub_starProjection, sub_sub_cancel]
  exact Submodule.starProjection_apply_mem _ x

/-- Inner product of `x` with its residual equals `‖orthoProjResidual g S x‖ ^ 2`. -/
theorem inner_self_orthoProjResidual (g : ι → E) (S : Finset ι) (x : E) :
    ⟪x, orthoProjResidual g S x⟫ = ‖orthoProjResidual g S x‖ ^ 2 := by
  have hsum : ⟪(x - orthoProjResidual g S x) + orthoProjResidual g S x,
      orthoProjResidual g S x⟫ = ‖orthoProjResidual g S x‖ ^ 2 := by
    rw [inner_add_left, inner_mem_orthoProjResidual_eq_zero g S x
      (sub_orthoProjResidual_mem_span g S x), zero_add, real_inner_self_eq_norm_sq]
  simpa only [sub_add_cancel] using hsum

/-- Inner product of `orthoProjResidual g S x` with `x` equals `‖orthoProjResidual g S x‖ ^ 2`. -/
theorem orthoProjResidual_inner_self (g : ι → E) (S : Finset ι) (x : E) :
    ⟪orthoProjResidual g S x, x⟫ = ‖orthoProjResidual g S x‖ ^ 2 :=
  real_inner_comm x _ ▸ inner_self_orthoProjResidual g S x

/-- Pythagorean decomposition `‖proj_S(x)‖² + ‖res_S(x)‖² = ‖x‖²`. -/
theorem norm_sq_add_orthoProjResidual_eq_norm_sq (g : ι → E) (S : Finset ι) (x : E) :
    ‖x - orthoProjResidual g S x‖ ^ 2 + ‖orthoProjResidual g S x‖ ^ 2 = ‖x‖ ^ 2 := by
  have horth := inner_mem_orthoProjResidual_eq_zero g S x (sub_orthoProjResidual_mem_span g S x)
  simpa only [sq] using
    (norm_add_sq_eq_norm_sq_add_norm_sq_real horth).symm.trans
      (congrArg (fun v ↦ ‖v‖ * ‖v‖) (sub_add_cancel x (orthoProjResidual g S x)))

/-- Squared-norm contraction `‖orthoProjResidual g S x‖ ^ 2 ≤ ‖x‖ ^ 2`. -/
theorem norm_orthoProjResidual_sq_le (g : ι → E) (S : Finset ι) (x : E) :
    ‖orthoProjResidual g S x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  linarith [norm_sq_add_orthoProjResidual_eq_norm_sq g S x,
    sq_nonneg ‖x - orthoProjResidual g S x‖]

/-- Norm contraction `‖orthoProjResidual g S x‖ ≤ ‖x‖`. -/
theorem norm_orthoProjResidual_le (g : ι → E) (S : Finset ι) (x : E) :
    ‖orthoProjResidual g S x‖ ≤ ‖x‖ :=
  nonneg_le_nonneg_of_sq_le_sq (norm_nonneg x)
    (by simpa only [sq] using norm_orthoProjResidual_sq_le g S x)

/-- Best-approximation property: `‖orthoProjResidual g S x‖ ≤ ‖x - w‖` for every
`w ∈ span {g j | j ∈ S}`. -/
theorem norm_orthoProjResidual_le_norm_sub (g : ι → E) (S : Finset ι) (x : E) {w : E}
    (hw : w ∈ Submodule.span ℝ (g '' (S : Set ι))) :
    ‖orthoProjResidual g S x‖ ≤ ‖x - w‖ := by
  have horth : ⟪orthoProjResidual g S x, (x - orthoProjResidual g S x) - w⟫ = 0 :=
    inner_orthoProjResidual_eq_zero g S x
      (Submodule.sub_mem _ (sub_orthoProjResidual_mem_span g S x) hw)
  have hpyth : ‖x - w‖ ^ 2 =
      ‖orthoProjResidual g S x‖ ^ 2 + ‖(x - orthoProjResidual g S x) - w‖ ^ 2 := by
    simpa only [sq] using
      (congrArg (fun v ↦ ‖v‖ * ‖v‖) (show x - w = orthoProjResidual g S x +
        ((x - orthoProjResidual g S x) - w) by abel)).trans
        (norm_add_sq_eq_norm_sq_add_norm_sq_real horth)
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by
    simpa only [sq] using (show ‖orthoProjResidual g S x‖ ^ 2 ≤ ‖x - w‖ ^ 2 by
      linarith [sq_nonneg ‖(x - orthoProjResidual g S x) - w‖]))

/-- Projecting away the empty set leaves `x` unchanged. -/
@[simp, grind =]
theorem orthoProjResidual_empty (g : ι → E) (x : E) : orthoProjResidual g ∅ x = x := by
  have := hasOrthogonalProjection_span_image g ∅
  rw [orthoProjResidual_eq_sub_starProjection,
    Submodule.eq_starProjection_of_mem_orthogonal (zero_mem _) (by simp), sub_zero]

/-- Linearity at zero: `orthoProjResidual g S 0 = 0`. -/
@[simp, grind =]
theorem orthoProjResidual_zero (g : ι → E) (S : Finset ι) : orthoProjResidual g S 0 = 0 := by
  have := hasOrthogonalProjection_span_image g S; simp [orthoProjResidual_eq_sub_starProjection]

/-- Additivity of `orthoProjResidual g S`. -/
theorem orthoProjResidual_add (g : ι → E) (S : Finset ι) (x y : E) :
    orthoProjResidual g S (x + y) = orthoProjResidual g S x + orthoProjResidual g S y := by
  have := hasOrthogonalProjection_span_image g S
  simp only [orthoProjResidual_eq_sub_starProjection, map_add]; abel

/-- Subtraction compatibility of `orthoProjResidual g S`. -/
theorem orthoProjResidual_sub (g : ι → E) (S : Finset ι) (x y : E) :
    orthoProjResidual g S (x - y) = orthoProjResidual g S x - orthoProjResidual g S y := by
  have := hasOrthogonalProjection_span_image g S
  simp only [orthoProjResidual_eq_sub_starProjection, map_sub]; abel

/-- Negation compatibility of `orthoProjResidual g S`. -/
@[simp, grind =]
theorem orthoProjResidual_neg (g : ι → E) (S : Finset ι) (x : E) :
    orthoProjResidual g S (-x) = -orthoProjResidual g S x := by
  have := hasOrthogonalProjection_span_image g S
  simp only [orthoProjResidual_eq_sub_starProjection, map_neg]; abel

/-- Scalar compatibility of `orthoProjResidual g S`. -/
theorem orthoProjResidual_smul (g : ι → E) (S : Finset ι) (c : ℝ) (x : E) :
    orthoProjResidual g S (c • x) = c • orthoProjResidual g S x := by
  have := hasOrthogonalProjection_span_image g S
  simp only [orthoProjResidual_eq_sub_starProjection, map_smul, smul_sub]

/-- Vectors already in `span {g j | j ∈ S}` have zero residual. -/
theorem orthoProjResidual_eq_zero_of_mem (g : ι → E) (S : Finset ι) {x : E}
    (hx : x ∈ Submodule.span ℝ (g '' (S : Set ι))) : orthoProjResidual g S x = 0 := by
  have := hasOrthogonalProjection_span_image g S
  rw [orthoProjResidual_eq_sub_starProjection, Submodule.starProjection_eq_self_iff.mpr hx,
    sub_self]

/-- Any selected vector `g k` with `k ∈ S` has zero residual against `S`. -/
theorem orthoProjResidual_apply_eq_zero (g : ι → E) {S : Finset ι} {k : ι} (hk : k ∈ S) :
    orthoProjResidual g S (g k) = 0 :=
  orthoProjResidual_eq_zero_of_mem g S (Submodule.subset_span ⟨k, Finset.mem_coe.mpr hk, rfl⟩)

/-- Idempotence of `orthoProjResidual g S`. -/
@[simp, grind =]
theorem orthoProjResidual_idempotent (g : ι → E) (S : Finset ι) (x : E) :
    orthoProjResidual g S (orthoProjResidual g S x) = orthoProjResidual g S x := by
  have := hasOrthogonalProjection_span_image g S
  nth_rw 1 [orthoProjResidual_eq_sub_starProjection]
  rw [(Submodule.starProjection_apply_eq_zero_iff _).mpr
    (orthoProjResidual_mem_orthogonal g S x), sub_zero]

/-- Antitonicity of residual norms under set inclusion. -/
theorem norm_orthoProjResidual_mono (g : ι → E) {S T : Finset ι} (hST : S ⊆ T) (x : E) :
    ‖orthoProjResidual g T x‖ ≤ ‖orthoProjResidual g S x‖ := by
  simpa only [sub_sub_cancel] using norm_orthoProjResidual_le_norm_sub g T x
    (Submodule.span_mono (Set.image_mono (Finset.coe_subset.mpr hST))
      (sub_orthoProjResidual_mem_span g S x))

/-- Conditioning on `S ∪ T` does not increase the residual norm compared to `S`. -/
theorem norm_orthoProjResidual_union_le [DecidableEq ι] (g : ι → E) (S T : Finset ι) (x : E) :
    ‖orthoProjResidual g (S ∪ T) x‖ ≤ ‖orthoProjResidual g S x‖ :=
  norm_orthoProjResidual_mono g Finset.subset_union_left x

/-- Inserting an element `k` into `S` does not increase the residual norm. -/
theorem norm_orthoProjResidual_insert_le [DecidableEq ι] (g : ι → E) (k : ι) (S : Finset ι)
    (x : E) : ‖orthoProjResidual g (insert k S) x‖ ≤ ‖orthoProjResidual g S x‖ :=
  norm_orthoProjResidual_mono g (Finset.subset_insert k S) x

/-! ### 2. Rank-One Insert Decomposition and Partial-Residual Symmetry -/

private lemma starProjection_congr {U V : Submodule ℝ E}
    [U.HasOrthogonalProjection] [V.HasOrthogonalProjection] (h : U = V) (x : E) :
    U.starProjection x = V.starProjection x := by subst h; rfl

private lemma orthoProjResidual_insert_eq_sub [DecidableEq ι] (g : ι → E) (k : ι) (S : Finset ι)
    (x : E) [(Submodule.span ℝ (g '' (S : Set ι)) ⊔ ℝ ∙ g k).HasOrthogonalProjection] :
    orthoProjResidual g (insert k S) x =
      x - (Submodule.span ℝ (g '' (S : Set ι)) ⊔ ℝ ∙ g k).starProjection x := by
  have hIns := hasOrthogonalProjection_span_image g (insert k S)
  have hsp : Submodule.span ℝ (g '' ((insert k S : Finset ι) : Set ι)) =
      Submodule.span ℝ (g '' (S : Set ι)) ⊔ ℝ ∙ g k := by
    rw [Finset.coe_insert, Set.image_insert_eq, Submodule.span_insert, sup_comm]
  rw [orthoProjResidual_eq_sub_starProjection, starProjection_congr hsp x]

/-- **Frisch--Waugh--Lovell vector update**: adjoining `g k` subtracts the projection of `x` onto
the residual `orthoProjResidual g S (g k)` from `orthoProjResidual g S x`. -/
theorem orthoProjResidual_insert [DecidableEq ι] (g : ι → E) (k : ι) (S : Finset ι) (x : E) :
    orthoProjResidual g (insert k S) x =
      orthoProjResidual g S x -
        (⟪orthoProjResidual g S (g k), x⟫ / ‖orthoProjResidual g S (g k)‖ ^ 2) •
          orthoProjResidual g S (g k) := by
  have hS := hasOrthogonalProjection_span_image g S
  have hSk := Submodule.hasOrthogonalProjection_sup_span_singleton
    (Submodule.span ℝ (g '' (S : Set ι))) (g k)
  rw [orthoProjResidual_insert_eq_sub, orthoProjResidual_eq_sub_starProjection]
  exact Submodule.sub_starProjection_sup_span_singleton _ (g k) x

/-- **Frisch--Waugh--Lovell $R^2$ drop**: the squared residual norm decreases by
`⟪x, r⟫² / ‖r‖²` (interpreted as `0` when `r = 0`), where `r = orthoProjResidual g S (g k)`. -/
theorem norm_orthoProjResidual_insert_sq [DecidableEq ι] (g : ι → E) (k : ι) (S : Finset ι)
    (x : E) :
    ‖orthoProjResidual g (insert k S) x‖ ^ 2 =
      ‖orthoProjResidual g S x‖ ^ 2 -
        ⟪x, orthoProjResidual g S (g k)⟫ ^ 2 / ‖orthoProjResidual g S (g k)‖ ^ 2 := by
  have hS := hasOrthogonalProjection_span_image g S
  have hSk := Submodule.hasOrthogonalProjection_sup_span_singleton
    (Submodule.span ℝ (g '' (S : Set ι))) (g k)
  rw [orthoProjResidual_insert_eq_sub, orthoProjResidual_eq_sub_starProjection]
  exact Submodule.norm_sq_sub_starProjection_sup_span_singleton _ (g k) x

private lemma inner_orthoProjResidual_left_eq (g : ι → E) (S : Finset ι) (x y : E) :
    ⟪x, orthoProjResidual g S y⟫ = ⟪orthoProjResidual g S x, orthoProjResidual g S y⟫ := by
  have hsum : ⟪(x - orthoProjResidual g S x) + orthoProjResidual g S x,
      orthoProjResidual g S y⟫ = ⟪orthoProjResidual g S x, orthoProjResidual g S y⟫ := by
    rw [inner_add_left, inner_mem_orthoProjResidual_eq_zero g S y
      (sub_orthoProjResidual_mem_span g S x), zero_add]
  simpa only [sub_add_cancel] using hsum

/-- **Partial-residual symmetry identity**: for any base set `S` and indices `i, m`,
`‖res_S(g m)‖² * ‖res_{insert m S}(g i)‖² = ‖res_S(g i)‖² * ‖res_{insert i S}(g m)‖²`. -/
theorem norm_sq_mul_orthoProjResidual_insert_sq [DecidableEq ι] (g : ι → E) (S : Finset ι)
    (i m : ι) :
    ‖orthoProjResidual g S (g m)‖ ^ 2 * ‖orthoProjResidual g (insert m S) (g i)‖ ^ 2 =
      ‖orthoProjResidual g S (g i)‖ ^ 2 * ‖orthoProjResidual g (insert i S) (g m)‖ ^ 2 := by
  rw [norm_orthoProjResidual_insert_sq g m S (g i), norm_orthoProjResidual_insert_sq g i S (g m),
    inner_orthoProjResidual_left_eq g S (g i) (g m),
    inner_orthoProjResidual_left_eq g S (g m) (g i),
    real_inner_comm (orthoProjResidual g S (g m)) (orthoProjResidual g S (g i))]
  by_cases hm : ‖orthoProjResidual g S (g m)‖ = 0
  · simp [norm_eq_zero.mp hm]
  · by_cases hi : ‖orthoProjResidual g S (g i)‖ = 0
    · simp [norm_eq_zero.mp hi]
    · field_simp

/-- **Sequential residual step bound**: whenever `‖g m‖ ≤ 1`,
`‖res_S(g i)‖² * ‖res_{insert i S}(g m)‖² ≤ ‖res_{insert m S}(g i)‖²`. -/
theorem norm_sq_mul_orthoProjResidual_insert_le [DecidableEq ι] (g : ι → E) (S : Finset ι)
    {i m : ι} (hm : ‖g m‖ ≤ 1) :
    ‖orthoProjResidual g S (g i)‖ ^ 2 * ‖orthoProjResidual g (insert i S) (g m)‖ ^ 2 ≤
      ‖orthoProjResidual g (insert m S) (g i)‖ ^ 2 := by
  have hm_sq : ‖orthoProjResidual g S (g m)‖ ^ 2 ≤ 1 :=
    (norm_orthoProjResidual_sq_le g S (g m)).trans
      (by simpa only [one_pow] using pow_le_pow_left₀ (norm_nonneg _) hm 2)
  calc ‖orthoProjResidual g S (g i)‖ ^ 2 * ‖orthoProjResidual g (insert i S) (g m)‖ ^ 2
      = ‖orthoProjResidual g S (g m)‖ ^ 2 * ‖orthoProjResidual g (insert m S) (g i)‖ ^ 2 :=
        (norm_sq_mul_orthoProjResidual_insert_sq g S i m).symm
    _ ≤ 1 * ‖orthoProjResidual g (insert m S) (g i)‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hm_sq (sq_nonneg _)
    _ = ‖orthoProjResidual g (insert m S) (g i)‖ ^ 2 := one_mul _

end OrthoProjResidual

/-! ### 3. Precision-Matrix Diagonal Identity -/

section PrecisionIdentity

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If `g` is linearly independent and `i ∉ S`, then `‖orthoProjResidual g S (g i)‖ > 0`. -/
theorem norm_orthoProjResidual_pos_of_linearIndependent (g : ι → E) (hg : LinearIndependent ℝ g)
    {S : Finset ι} {i : ι} (hi : i ∉ S) : 0 < ‖orthoProjResidual g S (g i)‖ := by
  refine norm_pos_iff.mpr fun hzero ↦ hg.notMem_span_image (Finset.mem_coe.not.mpr hi) ?_
  have hsub := sub_orthoProjResidual_mem_span g S (g i)
  rwa [hzero, sub_zero] at hsub

/-- For linearly independent `g`, every leave-one-out residual norm is strictly positive. -/
theorem norm_orthoProjResidual_erase_pos [Fintype ι] [DecidableEq ι] (g : ι → E)
    (hg : LinearIndependent ℝ g) (i : ι) :
    0 < ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖ :=
  norm_orthoProjResidual_pos_of_linearIndependent g hg (Finset.notMem_erase i Finset.univ)

/-- **Precision-matrix diagonal identity**: for a linearly independent family `g : ι → E`,
`(gram ℝ g)⁻¹ i i * ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖ ^ 2 = 1`. -/
theorem gramInv_diag_mul_orthoProjResidual_sq [Fintype ι] [DecidableEq ι] (g : ι → E)
    (hg : LinearIndependent ℝ g) (i : ι) :
    (gram ℝ g)⁻¹ i i * ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖ ^ 2 = 1 := by
  set S : Finset ι := Finset.univ.erase i
  set r : E := orthoProjResidual g S (g i)
  obtain ⟨c, hc_eq⟩ := (Submodule.mem_span_image_finset_iff_exists_fun' ℝ).mp
    (sub_orthoProjResidual_mem_span g S (g i))
  let u : ι → ℝ := fun j ↦ if j = i then 1 else -c j
  have hui : u i = 1 := by simp [u]
  have hu_sum : ∑ j : ι, u j • g j = r := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ u j • g j) (Finset.mem_univ i)
    have hS : ∑ j ∈ S, u j • g j = -∑ j ∈ S, c j • g j := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j hj ↦ by simp [u, (Finset.mem_erase.mp hj).1, neg_smul]
    rw [← hsplit, hui, one_smul, hS, hc_eq]; abel
  have hGu : (gram ℝ g) *ᵥ u = fun k ↦ if k = i then ‖r‖ ^ 2 else 0 := by
    ext k
    have hmul : ((gram ℝ g) *ᵥ u) k = ⟪g k, r⟫ := by
      calc ((gram ℝ g) *ᵥ u) k
          = ∑ j : ι, ⟪g k, g j⟫ * u j := by simp [mulVec, dotProduct, gram_apply]
        _ = ∑ j : ι, ⟪g k, u j • g j⟫ :=
            Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_right, mul_comm]
        _ = ⟪g k, ∑ j : ι, u j • g j⟫ := (inner_sum Finset.univ (fun j ↦ u j • g j) (g k)).symm
        _ = ⟪g k, r⟫ := by rw [hu_sum]
    rw [hmul]
    by_cases hk : k = i
    · subst hk
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      exact inner_self_orthoProjResidual g S (g k)
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hk]
      exact inner_apply_orthoProjResidual_eq_zero g (g i)
        (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩)
  let _ : Invertible (gram ℝ g) := (posDef_gram_iff_linearIndependent.mpr hg).isUnit.invertible
  have hinv_u : (gram ℝ g)⁻¹ *ᵥ ((gram ℝ g) *ᵥ u) = u := by
    rw [mulVec_mulVec, inv_mul_of_invertible, one_mulVec]
  have hi_eval := congrFun hinv_u i
  rw [hGu, hui] at hi_eval
  simpa [mulVec, dotProduct] using hi_eval

/-- Diagonal entries of `(gram ℝ g)⁻¹` equal the inverse squared leave-one-out residuals. -/
theorem gramInv_diag_eq_inv_orthoProjResidual_sq [Fintype ι] [DecidableEq ι] (g : ι → E)
    (hg : LinearIndependent ℝ g) (i : ι) :
    (gram ℝ g)⁻¹ i i = (‖orthoProjResidual g (Finset.univ.erase i) (g i)‖ ^ 2)⁻¹ :=
  eq_inv_of_mul_eq_one_left
    (by simpa only [mul_comm] using gramInv_diag_mul_orthoProjResidual_sq g hg i)

end PrecisionIdentity

/-! ### 4. Condition Number Bound of a Unit-Column Gram Matrix -/

section ConditionBound

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The trace of a Gram matrix of unit-norm vectors equals the cardinality of the index set. -/
theorem gram_trace_eq_card_of_unit [Fintype ι] (g : ι → E) (hunit : ∀ i, ‖g i‖ = 1) :
    (gram ℝ g).trace = (Fintype.card ι : ℝ) := by
  simp [Matrix.trace, gram_apply, hunit]

/-- For linearly independent `g` on a nonempty finite index type, the minimum leave-one-out
residual norm `φ = inf_i ‖orthoProjResidual g (univ.erase i) (g i)‖` is strictly positive. -/
theorem inf'_norm_orthoProjResidual_erase_pos [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (g : ι → E) (hg : LinearIndependent ℝ g) :
    0 < Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖) :=
  (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ norm_orthoProjResidual_erase_pos g hg i

/-- Every ascending eigenvalue of the Gram matrix of a linearly independent family is positive. -/
theorem gram_eigenvaluesInc_pos [Fintype ι] [DecidableEq ι] (g : ι → E)
    (hg : LinearIndependent ℝ g) (j : Fin (Fintype.card ι)) :
    0 < (posDef_gram_iff_linearIndependent.mpr hg).isHermitian.eigenvaluesInc j := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (lt_of_le_of_lt (Nat.zero_le _) j.isLt)
  have hGpos := posDef_gram_iff_linearIndependent.mpr hg
  exact hGpos.minEigenvalue_pos.trans_le (hGpos.isHermitian.minEigenvalue_le_eigenvaluesInc j)

private lemma maxEigenvalue_le_trace_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    [Nonempty n] {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    hA.isHermitian.maxEigenvalue ≤ A.trace := by
  obtain ⟨i₀, hi₀⟩ := hA.isHermitian.isGreatest_range_eigenvalues_maxEigenvalue.1
  rw [← hi₀, hA.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.single_le_sum (fun i _ ↦ hA.eigenvalues_nonneg i) (Finset.mem_univ i₀)

/-- **General Gram condition-number bound**: for any unit-norm linearly independent family
`g : ι → E` on a nonempty finite index set `ι`,
`λ_max(G) / λ_min(G) ≤ (|ι| / φ)²`, where `φ` is the minimum leave-one-out residual norm. -/
theorem gram_eigenvaluesInc_ratio_le_sq_div [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (g : ι → E) (hunit : ∀ i, ‖g i‖ = 1) (hg : LinearIndependent ℝ g) :
    let hG : (gram ℝ g).IsHermitian := (posDef_gram_iff_linearIndependent.mpr hg).isHermitian
    let φ := Finset.univ.inf' Finset.univ_nonempty
      (fun i ↦ ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖)
    hG.eigenvaluesInc ⟨Fintype.card ι - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ /
        hG.eigenvaluesInc ⟨0, Fintype.card_pos⟩ ≤
      ((Fintype.card ι : ℝ) / φ) ^ 2 := by
  dsimp only
  set hG : (gram ℝ g).IsHermitian := (posDef_gram_iff_linearIndependent.mpr hg).isHermitian
  set φ := Finset.univ.inf' Finset.univ_nonempty
    (fun i ↦ ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖)
  have hGpos : (gram ℝ g).PosDef := posDef_gram_iff_linearIndependent.mpr hg
  have hφ_pos : 0 < φ := inf'_norm_orthoProjResidual_erase_pos g hg
  have hmax_le : hG.maxEigenvalue ≤ (Fintype.card ι : ℝ) :=
    (maxEigenvalue_le_trace_of_posSemidef hGpos.posSemidef).trans_eq
      (gram_trace_eq_card_of_unit g hunit)
  have hinv_le : (hG.minEigenvalue)⁻¹ ≤ (Fintype.card ι : ℝ) / φ ^ 2 := by
    rw [← hGpos.maxEigenvalue_inv]
    calc hGpos.inv.isHermitian.maxEigenvalue
        ≤ (gram ℝ g)⁻¹.trace := maxEigenvalue_le_trace_of_posSemidef hGpos.inv.posSemidef
      _ = ∑ i : ι, (gram ℝ g)⁻¹ i i := rfl
      _ ≤ ∑ _ : ι, (φ ^ 2)⁻¹ := Finset.sum_le_sum fun i _ ↦ by
          rw [gramInv_diag_eq_inv_orthoProjResidual_sq g hg i]
          exact inv_anti₀ (sq_pos_of_pos hφ_pos)
            (pow_le_pow_left₀ hφ_pos.le (Finset.inf'_le _ (Finset.mem_univ i)) 2)
      _ = (Fintype.card ι : ℝ) / φ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, div_eq_mul_inv]
  rw [← hG.maxEigenvalue_eq_eigenvaluesInc_last, ← hG.minEigenvalue_def, div_eq_mul_inv]
  calc hG.maxEigenvalue * (hG.minEigenvalue)⁻¹
      ≤ (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) / φ ^ 2) :=
        mul_le_mul hmax_le hinv_le (inv_nonneg.mpr hGpos.minEigenvalue_pos.le) (Nat.cast_nonneg _)
    _ = ((Fintype.card ι : ℝ) / φ) ^ 2 := by ring

/-- **Condition-number bound of a unit-column Gram matrix** on `Fin p` (`p ≥ 2`):
`λ_max(G) / λ_min(G) ≤ (p / φ)²`, where `φ = min_i ‖orthoProjResidual g (univ.erase i) (g i)‖`. -/
theorem gram_condition_le_sq_div {p : ℕ} (hp : 2 ≤ p) (g : Fin p → E)
    (hunit : ∀ i, ‖g i‖ = 1) (hg : LinearIndependent ℝ g) :
    let hG : (gram ℝ g).IsHermitian := (posDef_gram_iff_linearIndependent.mpr hg).isHermitian
    let φ := Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
      (fun i ↦ ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖)
    hG.eigenvaluesInc ⟨p - 1, by simpa using Nat.sub_lt (by omega) Nat.one_pos⟩ /
        hG.eigenvaluesInc ⟨0, by simpa using Nat.pos_of_ne_zero (by omega)⟩ ≤
      ((p : ℝ) / φ) ^ 2 := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  simpa only [Fintype.card_fin] using gram_eigenvaluesInc_ratio_le_sq_div g hunit hg

end ConditionBound

/-! ### 5. Sequential Residual Lower Bound (Frisch--Waugh--Lovell) -/

section SequentialBound

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma prefixFilter_zero_eq_lt {p : ℕ} (i : Fin p) :
    (Finset.univ.filter fun j : Fin p ↦ j.1 ≤ i.1 + 0).erase i =
      Finset.univ.filter (· < i) := by
  ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, add_zero,
    Fin.lt_def, ne_eq, Fin.ext_iff]; omega

private lemma prefixFilter_succ_eq_insert {p : ℕ} (i : Fin p) (k : ℕ) (hk : i.1 + (k + 1) < p) :
    let m : Fin p := ⟨i.1 + k + 1, hk⟩
    (Finset.univ.filter fun j : Fin p ↦ j.1 ≤ i.1 + (k + 1)).erase i =
      insert m ((Finset.univ.filter fun j : Fin p ↦ j.1 ≤ i.1 + k).erase i) := by
  intro m; ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, ne_eq, Fin.ext_iff]; dsimp only [m]; omega

private lemma prefixFilter_lt_eq_insert {p : ℕ} (i : Fin p) (k : ℕ) (hk : i.1 + (k + 1) < p) :
    let m : Fin p := ⟨i.1 + k + 1, hk⟩
    Finset.univ.filter (· < m) =
      insert i ((Finset.univ.filter fun j : Fin p ↦ j.1 ≤ i.1 + k).erase i) := by
  intro m; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_erase, ne_eq, Fin.lt_def, Fin.ext_iff]; dsimp only [m]; omega

private lemma prefixFilter_last_eq_erase {p : ℕ} (i : Fin p) :
    (Finset.univ.filter fun j : Fin p ↦ j.1 ≤ i.1 + (p - 1 - i.1)).erase i =
      Finset.univ.erase i := by
  ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
  have := i.isLt; have := j.isLt; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by omega⟩⟩

/-- **Sequential residual lower bound**: if unit vectors `g : Fin p → E` satisfy
`η² ≤ ‖orthoProjResidual g (univ.filter (· < j)) (g j)‖²` for all `j > 0`, then
`η ^ (2 * (p - 1 - i.1) + if 0 < i.1 then 2 else 0) ≤`
`‖orthoProjResidual g (univ.erase i) (g i)‖²`. -/
theorem orthoProjResidual_sq_ge_of_sequential {p : ℕ} (g : Fin p → E)
    (hunit : ∀ i, ‖g i‖ = 1) {η : ℝ} (hη0 : 0 ≤ η)
    (hseq : ∀ i : Fin p, 0 < i.1 →
      η ^ 2 ≤ ‖orthoProjResidual g (Finset.univ.filter (· < i)) (g i)‖ ^ 2)
    (i : Fin p) :
    η ^ (2 * (p - 1 - i.1) + if 0 < i.1 then 2 else 0) ≤
      ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖ ^ 2 := by
  have hstep : ∀ k : ℕ, i.1 + k < p →
      η ^ (2 * k + if 0 < i.1 then 2 else 0) ≤
        ‖orthoProjResidual g
          ((Finset.univ.filter fun j : Fin p ↦ j.1 ≤ i.1 + k).erase i) (g i)‖ ^ 2 := by
    intro k
    induction k with
    | zero =>
      intro _; rw [prefixFilter_zero_eq_lt]
      by_cases hi0 : 0 < i.1
      · simp only [mul_zero, zero_add, ite_eq_left_iff.mpr fun h ↦ absurd hi0 h]; exact hseq i hi0
      · have hempty : Finset.univ.filter (· < i) = ∅ := by
          ext j; simp [Fin.lt_def, Nat.eq_zero_of_not_pos hi0]
        simp only [mul_zero, zero_add, ite_eq_right_iff.mpr fun h ↦ absurd h hi0, pow_zero,
          hempty, orthoProjResidual_empty, hunit i, one_pow, le_refl]
    | succ k ih =>
      intro hk
      set S : Finset (Fin p) := (Finset.univ.filter fun j : Fin p ↦ j.1 ≤ i.1 + k).erase i
      let m : Fin p := ⟨i.1 + k + 1, hk⟩
      have hih := ih (by omega)
      have hm_seq : η ^ 2 ≤ ‖orthoProjResidual g (insert i S) (g m)‖ ^ 2 := by
        rw [← prefixFilter_lt_eq_insert i k hk]; exact hseq m (by dsimp [m]; omega)
      have hexp : 2 * (k + 1) + (if 0 < i.1 then 2 else 0) =
          (2 * k + (if 0 < i.1 then 2 else 0)) + 2 := by ring
      rw [prefixFilter_succ_eq_insert i k hk, hexp, pow_add]
      calc η ^ (2 * k + if 0 < i.1 then 2 else 0) * η ^ 2
          ≤ ‖orthoProjResidual g S (g i)‖ ^ 2 * η ^ 2 :=
            mul_le_mul_of_nonneg_right hih (sq_nonneg η)
        _ ≤ ‖orthoProjResidual g S (g i)‖ ^ 2 * ‖orthoProjResidual g (insert i S) (g m)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hm_seq (le_trans (pow_nonneg hη0 _) hih)
        _ ≤ ‖orthoProjResidual g (insert m S) (g i)‖ ^ 2 :=
            norm_sq_mul_orthoProjResidual_insert_le g S (hunit m).le
  have hlast := hstep (p - 1 - i.1) (by have := i.isLt; omega)
  rwa [prefixFilter_last_eq_erase] at hlast

/-- Corollary of `Matrix.orthoProjResidual_sq_ge_of_sequential` for `0 ≤ η ≤ 1`: every
leave-one-out residual norm is at least `η ^ (p - 1)`. -/
theorem orthoProjResidual_ge_pow_of_sequential {p : ℕ} (g : Fin p → E)
    (hunit : ∀ i, ‖g i‖ = 1) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hseq : ∀ i : Fin p, 0 < i.1 →
      η ^ 2 ≤ ‖orthoProjResidual g (Finset.univ.filter (· < i)) (g i)‖ ^ 2)
    (i : Fin p) :
    η ^ (p - 1) ≤ ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖ := by
  have hexp : 2 * (p - 1 - i.1) + (if 0 < i.1 then 2 else 0) ≤ 2 * (p - 1) := by
    have := i.isLt; split_ifs <;> omega
  have hpow : (η ^ (p - 1)) ^ 2 ≤ ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖ ^ 2 := by
    calc (η ^ (p - 1)) ^ 2 = η ^ (2 * (p - 1)) := by ring
      _ ≤ η ^ (2 * (p - 1 - i.1) + if 0 < i.1 then 2 else 0) :=
          pow_le_pow_of_le_one hη0 hη1 hexp
      _ ≤ ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖ ^ 2 :=
          orthoProjResidual_sq_ge_of_sequential g hunit hη0 hseq i
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hpow)

end SequentialBound

/-! ### 6. Two-Dimensional Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete `Fin 2` non-vacuity and sharpness witness for an orthonormal basis: `φ = 1`,
`G = 1`, `λ_min(G) > 0`, and `λ_max / λ_min = 1 ≤ (2 / 1)² = 4`. -/
theorem gram_condition_fin_two_witness :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
    (∀ i, ‖g i‖ = 1) ∧ LinearIndependent ℝ g ∧
      (∀ i, (gram ℝ g)⁻¹ i i * ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖ ^ 2 = 1) ∧
      (let hG : (gram ℝ g).IsHermitian :=
        (posDef_gram_iff_linearIndependent.mpr
          (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent).isHermitian
      0 < hG.eigenvaluesInc ⟨0, by decide⟩ ∧
      hG.eigenvaluesInc ⟨1, by decide⟩ / hG.eigenvaluesInc ⟨0, by decide⟩ ≤
        ((2 : ℝ) / Finset.univ.inf' Finset.univ_nonempty
          (fun i ↦ ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖)) ^ 2) := by
  let b : Fin 2 → EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ
  have hunit : ∀ i, ‖b i‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1
  have hli : LinearIndependent ℝ b :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.linearIndependent
  refine ⟨hunit, hli, fun i ↦ gramInv_diag_mul_orthoProjResidual_sq b hli i,
    gram_eigenvaluesInc_pos b hli ⟨0, by decide⟩,
    gram_condition_le_sq_div (by decide : 2 ≤ 2) b hunit hli⟩

/-- Concrete non-orthogonal `Fin 2` witness exercising `orthoProjResidual_ge_pow_of_sequential`:
with `g 0 = (1, 0)` and `g 1 = (3/5, 4/5)`, the sequential bound with `η = 4/5` yields
`4/5 ≤ ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖` for both `i = 0, 1`. -/
theorem orthoProjResidual_sequential_fin_two_witness :
    let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
      if i = 0 then !₂[1, 0] else !₂[(3 : ℝ) / 5, (4 : ℝ) / 5]
    (∀ i, ‖g i‖ = 1) ∧
      (∀ i : Fin 2, 0 < i.1 →
        ((4 : ℝ) / 5) ^ 2 ≤ ‖orthoProjResidual g (Finset.univ.filter (· < i)) (g i)‖ ^ 2) ∧
      (∀ i : Fin 2, (4 : ℝ) / 5 ≤ ‖orthoProjResidual g (Finset.univ.erase i) (g i)‖) := by
  let g : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    if i = 0 then !₂[1, 0] else !₂[(3 : ℝ) / 5, (4 : ℝ) / 5]
  have hunit : ∀ i, ‖g i‖ = 1 := by
    intro i; fin_cases i <;>
      · simp only [g, Fin.isValue, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num
  have hseq : ∀ i : Fin 2, 0 < i.1 →
      ((4 : ℝ) / 5) ^ 2 ≤ ‖orthoProjResidual g (Finset.univ.filter (· < i)) (g i)‖ ^ 2 := by
    intro i hi
    have hi1 : i = 1 := by omega
    subst hi1
    have hflt : Finset.univ.filter (· < (1 : Fin 2)) = insert (0 : Fin 2) ∅ := by decide
    rw [hflt, norm_orthoProjResidual_insert_sq, orthoProjResidual_empty,
      orthoProjResidual_empty, hunit 1, hunit 0]
    have hinner : ⟪g 1, g 0⟫ = (3 : ℝ) / 5 := by
      change ⟪!₂[(3 : ℝ) / 5, (4 : ℝ) / 5], !₂[(1 : ℝ), 0]⟫ = (3 : ℝ) / 5
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply]
    rw [hinner]; norm_num
  refine ⟨hunit, hseq, fun i ↦ ?_⟩
  simpa using orthoProjResidual_ge_pow_of_sequential g hunit (by norm_num) (by norm_num) hseq i

end Witnesses

end Matrix
