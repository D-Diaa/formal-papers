/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Constrained Upper Moreau Envelope, Upper Proximal Mapping, and Joint Smoothness

Constrained upper Moreau envelope `upperMoreauEnvelope C p F x y` and proximal mapping
`upperProxMap C p F x y` over nonempty closed convex subsets `C` of real inner product / Hilbert
spaces `Y`, parametrized by `x : X` and center `y : Y`.

## Main declarations

* `Optimization.upperMoreauObj`, `Optimization.upperMoreauObj_def`,
  `Optimization.upperMoreauObj_self`, `Optimization.upperMoreauObj_zero`,
  `Optimization.upperMoreauObj_sub`: proximal objective `F x v - (p / 2) * ‖v - y‖ ^ 2`.
* `Optimization.upperMoreauEnvelope`, `Optimization.upperMoreauEnvelope_def`,
  `Optimization.le_upperMoreauEnvelope_of_mem`, `Optimization.upperMoreauEnvelope_eq_of_isMaxOn`:
  supremum value function over `C`.
* `Optimization.upperProxMap`, `Optimization.upperProxMap_def`,
  `Optimization.upperProxMap_mem_of_existsUnique`,
  `Optimization.isMaxOn_upperProxMap_of_existsUnique`, `Optimization.upperProxMap_eq_of_isMaxOn`,
  `Optimization.upperMoreauEnvelope_eq_upperMoreauObj_upperProxMap`,
  `Optimization.le_upperMoreauEnvelope_self`: proximal maximizer map and choice-free equations.
* `Optimization.hasFDerivAt_upperMoreauObj_snd`, `Optimization.hasGradientAt_upperMoreauObj_snd`,
  `Optimization.strongConcaveOn_upperMoreauObj`, `Optimization.existsUnique_isMaxOn_upperMoreauObj`,
  `Optimization.upperProxMap_mem`, `Optimization.isMaxOn_upperProxMap`,
  `Optimization.isMaxOn_upperMoreauObj_iff_variational`,
  `Optimization.isMaxOn_upperMoreauObj_univ_iff`: well-posedness and variational optimality.
* `Optimization.norm_upperProxMap_sub_le_of_isLipschitzGradOn`,
  `Optimization.norm_upperProxMap_snd_sub_le`, `Optimization.norm_upperProxMap_sub_le_of_lipschitz`,
  `Optimization.norm_upperProxMap_sub_le_withLp`, `Optimization.continuousAt_upperProxMap`,
  `Optimization.continuous_upperProxMap`:
  constrained stability, `L²`-product Lipschitz bounds, and local/global joint continuity.
* `Optimization.hasFDerivAt_upperMoreauEnvelope_snd`,
  `Optimization.hasGradientAt_upperMoreauEnvelope_snd`,
  `Optimization.hasLipschitzGrad_upperMoreauEnvelope_snd`,
  `Optimization.isLipschitzGrad_upperMoreauEnvelope_snd`,
  `Optimization.hasFDerivAt_upperMoreauEnvelope`,
  `Optimization.hasFDerivAt_upperMoreauEnvelope_withLp`,
  `Optimization.hasGradientAt_upperMoreauEnvelope_withLp`,
  `Optimization.hasLipschitzGrad_upperMoreauEnvelope_withLp`:
  slice and joint Danskin differentiability (normed-space and `WithLp 2`) and `L`-smoothness.
* `Optimization.upperProxMap_zero_isMinOn_norm`,
  `Optimization.dist_upperProxMap_zero_eq_infDist`,
  `Optimization.upperMoreauEnvelope_zero_eq_neg_half_mul_infDist_sq`,
  `Optimization.hasLipschitzGrad_upperMoreauEnvelope_zero_snd`:
  `g ≡ 0` closed-convex metric projection and squared-distance specialization.
* `Optimization.upperMoreau_bilinear_quad_witness`, `Optimization.upperMoreau_closedBall_witness`,
  `Optimization.not_bddAbove_upperMoreauObj_of_lt`,
  `Optimization.upperMoreauObj_boundary_sharpness`: nontrivial positive, boundary (`p = L_g`), and
  sub-threshold (`p < L_g`) sharpness witnesses.
-/

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Private norm and calculus helpers -/

section Helpers

private lemma hasFDerivAt_half_mul_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ) (c x : E) :
    HasFDerivAt (fun v : E ↦ (p / 2) * ‖v - c‖ ^ 2) (innerSL ℝ (p • (x - c))) x := by
  have hsq : HasFDerivAt (fun v : E ↦ ‖v - c‖ ^ 2)
      ((2 • innerSL ℝ (x - c)).comp (ContinuousLinearMap.id ℝ E)) x := by
    exact (hasStrictFDerivAt_norm_sq (x - c)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const c)
  refine (hsq.const_mul (p / 2)).congr_fderiv ?_
  ext v
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, innerSL_apply_apply, real_inner_smul_left]
  ring

private lemma hasFDerivAt_neg_half_mul_norm_sub_sq_center {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p : ℝ) (v y : E) :
    HasFDerivAt (fun z : E ↦ -(p / 2) * ‖v - z‖ ^ 2) (innerSL ℝ (p • (v - y))) y := by
  have hfun : (fun z : E ↦ -(p / 2) * ‖v - z‖ ^ 2) = fun z : E ↦ -((p / 2) * ‖z - v‖ ^ 2) := by
    funext z; rw [norm_sub_rev v z]; ring
  rw [hfun]
  refine (hasFDerivAt_half_mul_norm_sub_sq p v y).neg.congr_fderiv ?_
  ext u
  simp only [neg_apply, innerSL_apply_apply, real_inner_smul_left]
  rw [show v - y = -(y - v) by abel, inner_neg_left]; ring

private lemma mul_add_mul_le_sqrt_mul_withLp_norm {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {a b : ℝ} (u : X) (v : Y) :
    a * ‖u‖ + b * ‖v‖ ≤ Real.sqrt (a ^ 2 + b ^ 2) * ‖WithLp.toLp 2 (u, v)‖ := by
  by_cases hneg : a * ‖u‖ + b * ‖v‖ ≤ 0
  · exact hneg.trans (by positivity)
  · have hnorm_sq : ‖WithLp.toLp 2 (u, v)‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
      simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (u, v))
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt (by positivity), hnorm_sq]
    nlinarith [sq_nonneg (a * ‖v‖ - b * ‖u‖)]

private lemma norm_withLp_fst_le {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (z : WithLp 2 (X × Y)) : ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ := by
  have hnorm : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 z
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖(WithLp.ofLp z).2‖]) (norm_nonneg z)

private lemma norm_withLp_snd_le {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (z : WithLp 2 (X × Y)) : ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ := by
  have hnorm : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 z
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖(WithLp.ofLp z).1‖]) (norm_nonneg z)

private lemma hasFDerivAt_fst_slice_of_withLp {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y} (x : X) (v : Y)
    (hz : HasFDerivAt (fun q : WithLp 2 (X × Y) ↦ F (WithLp.ofLp q).1 (WithLp.ofLp q).2)
      (innerSL ℝ (WithLp.toLp 2 (Gx x v, Gy x v))) (WithLp.toLp 2 (x, v))) :
    HasFDerivAt (fun x' : X ↦ F x' v) (innerSL ℝ (Gx x v)) x := by
  let ι : X →L[ℝ] WithLp 2 (X × Y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ X Y)
  have hadd : (fun x' : X ↦ WithLp.toLp 2 (x', v)) = fun x' ↦ ι x' + WithLp.toLp 2 (0, v) := by
    funext x'; apply (WithLp.equiv 2 (X × Y)).injective; simp [ι]
  have hpath : HasFDerivAt (fun x' : X ↦ WithLp.toLp 2 (x', v)) ι x :=
    hadd ▸ ι.hasFDerivAt.add_const _
  refine (hz.comp x hpath).congr_fderiv ?_
  ext u; simp [ι, WithLp.prod_inner_apply]

private lemma hasFDerivAt_snd_slice_of_withLp {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y} (x : X) (v : Y)
    (hz : HasFDerivAt (fun q : WithLp 2 (X × Y) ↦ F (WithLp.ofLp q).1 (WithLp.ofLp q).2)
      (innerSL ℝ (WithLp.toLp 2 (Gx x v, Gy x v))) (WithLp.toLp 2 (x, v))) :
    HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v := by
  let ι : Y →L[ℝ] WithLp 2 (X × Y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ X Y)
  have hadd : (fun v' : Y ↦ WithLp.toLp 2 (x, v')) = fun v' ↦ ι v' + WithLp.toLp 2 (x, 0) := by
    funext v'; apply (WithLp.equiv 2 (X × Y)).injective; simp [ι]
  have hpath : HasFDerivAt (fun v' : Y ↦ WithLp.toLp 2 (x, v')) ι v :=
    hadd ▸ ι.hasFDerivAt.add_const _
  refine (hz.comp v hpath).congr_fderiv ?_
  ext u; simp [ι, WithLp.prod_inner_apply]

private lemma norm_withLp_sub_zero_left {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (x : X) (v₁ v₂ : Y) : ‖WithLp.toLp 2 (x, v₁) - WithLp.toLp 2 (x, v₂)‖ = ‖v₁ - v₂‖ := by
  have hsq : ‖WithLp.toLp 2 (x, v₁) - WithLp.toLp 2 (x, v₂)‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
    simpa [sub_self] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, v₁) - WithLp.toLp 2 (x, v₂))
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma norm_withLp_sub_zero_right {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (x₁ x₂ : X) (v : Y) : ‖WithLp.toLp 2 (x₁, v) - WithLp.toLp 2 (x₂, v)‖ = ‖x₁ - x₂‖ := by
  have hsq : ‖WithLp.toLp 2 (x₁, v) - WithLp.toLp 2 (x₂, v)‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
    simpa [sub_self] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x₁, v) - WithLp.toLp 2 (x₂, v))
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

end Helpers

end Optimization

public section

namespace Optimization

/-! ### Definitions and basic API -/

section Defs

variable {X Y : Type*} [NormedAddCommGroup Y]

/-- Proximal regularization objective `v ↦ F x v - (p / 2) * ‖v - y‖ ^ 2`. -/
@[expose]
def upperMoreauObj (p : ℝ) (F : X → Y → ℝ) (x : X) (y v : Y) : ℝ :=
  F x v - (p / 2) * ‖v - y‖ ^ 2

/-- Definitional unfolding of `Optimization.upperMoreauObj`. -/
theorem upperMoreauObj_def (p : ℝ) (F : X → Y → ℝ) (x : X) (y v : Y) :
    upperMoreauObj p F x y v = F x v - (p / 2) * ‖v - y‖ ^ 2 := rfl

@[simp, grind =]
theorem upperMoreauObj_self (p : ℝ) (F : X → Y → ℝ) (x : X) (y : Y) :
    upperMoreauObj p F x y y = F x y := by simp [upperMoreauObj_def]

@[simp, grind =]
theorem upperMoreauObj_zero (F : X → Y → ℝ) (x : X) (y v : Y) :
    upperMoreauObj 0 F x y v = F x v := by simp [upperMoreauObj_def]

/-- Difference identity for `upperMoreauObj` at two points `v₁, v₂ : Y`. -/
theorem upperMoreauObj_sub (p : ℝ) (F : X → Y → ℝ) (x : X) (y v₁ v₂ : Y) :
    upperMoreauObj p F x y v₁ - upperMoreauObj p F x y v₂ =
      (F x v₁ - F x v₂) - (p / 2) * (‖v₁ - y‖ ^ 2 - ‖v₂ - y‖ ^ 2) := by
  simp only [upperMoreauObj_def]; ring

/-- The **constrained upper Moreau envelope** `sSup ((upperMoreauObj p F x y) '' C)`. -/
@[expose]
def upperMoreauEnvelope (C : Set Y) (p : ℝ) (F : X → Y → ℝ) (x : X) (y : Y) : ℝ :=
  sSup ((upperMoreauObj p F x y) '' C)

/-- Definitional unfolding of `Optimization.upperMoreauEnvelope`. -/
theorem upperMoreauEnvelope_def (C : Set Y) (p : ℝ) (F : X → Y → ℝ) (x : X) (y : Y) :
    upperMoreauEnvelope C p F x y = sSup ((upperMoreauObj p F x y) '' C) := rfl

/-- Pointwise lower bound for `upperMoreauEnvelope` whenever the image is bounded above. -/
theorem le_upperMoreauEnvelope_of_mem {C : Set Y} {p : ℝ} {F : X → Y → ℝ} {x : X} {y v : Y}
    (hbdd : BddAbove ((upperMoreauObj p F x y) '' C)) (hv : v ∈ C) :
    upperMoreauObj p F x y v ≤ upperMoreauEnvelope C p F x y :=
  le_csSup hbdd ⟨v, hv, rfl⟩

/-- At any maximizer `w ∈ C` of `upperMoreauObj p F x y`, the envelope equals the attained value. -/
theorem upperMoreauEnvelope_eq_of_isMaxOn {C : Set Y} {p : ℝ} {F : X → Y → ℝ} {x : X} {y w : Y}
    (hw : w ∈ C) (hmax : IsMaxOn (upperMoreauObj p F x y) C w) :
    upperMoreauEnvelope C p F x y = upperMoreauObj p F x y w :=
  sSup_image_eq_of_isMaxOn hw hmax

/-- The **upper proximal mapping** selecting the unique maximizer of `upperMoreauObj p F x y` on
`C` when one exists uniquely, and defaulting to `y` otherwise. -/
@[expose]
def upperProxMap (C : Set Y) (p : ℝ) (F : X → Y → ℝ) (x : X) (y : Y) : Y :=
  @dite Y (∃! w, w ∈ C ∧ IsMaxOn (upperMoreauObj p F x y) C w) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.exists) (fun _ ↦ y)

/-- Definitional unfolding of `Optimization.upperProxMap`. -/
theorem upperProxMap_def (C : Set Y) (p : ℝ) (F : X → Y → ℝ) (x : X) (y : Y) :
    upperProxMap C p F x y =
      @dite Y (∃! w, w ∈ C ∧ IsMaxOn (upperMoreauObj p F x y) C w) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h.exists) (fun _ ↦ y) := rfl

/-- When a unique maximizer exists on `C`, `upperProxMap C p F x y ∈ C`. -/
theorem upperProxMap_mem_of_existsUnique {C : Set Y} {p : ℝ} {F : X → Y → ℝ} {x : X} {y : Y}
    (h : ∃! w, w ∈ C ∧ IsMaxOn (upperMoreauObj p F x y) C w) :
    upperProxMap C p F x y ∈ C := by
  rw [upperProxMap_def, dite_eq_left h]; exact (Classical.choose_spec h.exists).1

/-- When a unique maximizer exists on `C`, `upperProxMap C p F x y` maximizes
`upperMoreauObj p F x y` on `C`. -/
theorem isMaxOn_upperProxMap_of_existsUnique {C : Set Y} {p : ℝ} {F : X → Y → ℝ} {x : X} {y : Y}
    (h : ∃! w, w ∈ C ∧ IsMaxOn (upperMoreauObj p F x y) C w) :
    IsMaxOn (upperMoreauObj p F x y) C (upperProxMap C p F x y) := by
  rw [upperProxMap_def, dite_eq_left h]; exact (Classical.choose_spec h.exists).2

/-- Uniqueness equation: if a unique maximizer exists and `w ∈ C` maximizes
`upperMoreauObj p F x y` on `C`, then `upperProxMap C p F x y = w`. -/
theorem upperProxMap_eq_of_isMaxOn {C : Set Y} {p : ℝ} {F : X → Y → ℝ} {x : X} {y w : Y}
    (h : ∃! u, u ∈ C ∧ IsMaxOn (upperMoreauObj p F x y) C u)
    (hw : w ∈ C) (hmax : IsMaxOn (upperMoreauObj p F x y) C w) :
    upperProxMap C p F x y = w :=
  h.unique ⟨upperProxMap_mem_of_existsUnique h, isMaxOn_upperProxMap_of_existsUnique h⟩ ⟨hw, hmax⟩

/-- Evaluation identity relating `upperMoreauEnvelope` and `upperProxMap`. -/
theorem upperMoreauEnvelope_eq_upperMoreauObj_upperProxMap {C : Set Y} {p : ℝ} {F : X → Y → ℝ}
    {x : X} {y : Y} (h : ∃! w, w ∈ C ∧ IsMaxOn (upperMoreauObj p F x y) C w) :
    upperMoreauEnvelope C p F x y = upperMoreauObj p F x y (upperProxMap C p F x y) :=
  upperMoreauEnvelope_eq_of_isMaxOn (upperProxMap_mem_of_existsUnique h)
    (isMaxOn_upperProxMap_of_existsUnique h)

/-- Self lower bound `F x y ≤ upperMoreauEnvelope C p F x y` for `y ∈ C`. -/
theorem le_upperMoreauEnvelope_self {C : Set Y} {p : ℝ} {F : X → Y → ℝ} {x : X} {y : Y}
    (h : ∃! w, w ∈ C ∧ IsMaxOn (upperMoreauObj p F x y) C w) (hy : y ∈ C) :
    F x y ≤ upperMoreauEnvelope C p F x y := by
  rw [upperMoreauEnvelope_eq_upperMoreauObj_upperProxMap h, ← upperMoreauObj_self p F x y]
  exact isMaxOn_upperProxMap_of_existsUnique h hy

end Defs

/-! ### Well-posedness, variational characterization, and joint Lipschitz stability -/

section WellPosedness

variable {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Fréchet derivative of `v ↦ upperMoreauObj p F x y v` in the second argument. -/
theorem hasFDerivAt_upperMoreauObj_snd {p : ℝ} {F : X → Y → ℝ} {Gy : X → Y → Y}
    {x : X} {y v : Y} (hF : HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v) :
    HasFDerivAt (upperMoreauObj p F x y) (innerSL ℝ (Gy x v - p • (v - y))) v := by
  have hsub := hF.sub (hasFDerivAt_half_mul_norm_sub_sq p y v)
  rwa [← map_sub (innerSL ℝ)] at hsub

/-- Hilbert-space `HasGradientAt` form of `hasFDerivAt_upperMoreauObj_snd`. -/
theorem hasGradientAt_upperMoreauObj_snd [CompleteSpace Y] {p : ℝ} {F : X → Y → ℝ}
    {Gy : X → Y → Y} {x : X} {y v : Y} (hF : HasGradientAt (F x) (Gy x v) v) :
    HasGradientAt (upperMoreauObj p F x y) (Gy x v - p • (v - y)) v :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_upperMoreauObj_snd (hasGradientAt_iff_hasFDerivAt_innerSL.1 hF))

/-- Under `PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C` on convex `C`,
`upperMoreauObj p F x y` is `(p - Ly)`-strongly concave on `C`. -/
theorem strongConcaveOn_upperMoreauObj {C : Set Y} {Ly p : ℝ} {F : X → Y → ℝ} {Gy : X → Y → Y}
    {x : X} (hC : Convex ℝ C) (hF : PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C)
    (y : Y) :
    StrongConcaveOn C (p - Ly) (upperMoreauObj p F x y) :=
  strongConcaveOn_sub_half_mul_norm_sub_sq_of_isLipschitzGradOn hF hC p y

/-- **Existence and uniqueness of the upper proximal maximizer** on nonempty closed convex `C` in
Hilbert `Y` when `F x` has `Ly`-Lipschitz gradient on `C` and `Ly < p`. -/
theorem existsUnique_isMaxOn_upperMoreauObj [CompleteSpace Y] {C : Set Y} {Ly p : ℝ}
    {F : X → Y → ℝ} {Gy : X → Y → Y} {x : X} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (hF : PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C)
    (hp : Ly < p) (y : Y) :
    ∃! w, w ∈ C ∧ IsMaxOn (upperMoreauObj p F x y) C w :=
  existsUnique_isMaxOn_of_strongConcaveOn hCne hCclosed
    (hF.continuousOn.sub
      (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)).continuousOn)
    (strongConcaveOn_upperMoreauObj hCconv hF y) (sub_pos.2 hp)

/-- Membership of `upperProxMap C p F x y` in `C` under `Ly < p`. -/
theorem upperProxMap_mem [CompleteSpace Y] {C : Set Y} {Ly p : ℝ} {F : X → Y → ℝ}
    {Gy : X → Y → Y} {x : X} (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF : PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly < p) (y : Y) :
    upperProxMap C p F x y ∈ C :=
  upperProxMap_mem_of_existsUnique
    (existsUnique_isMaxOn_upperMoreauObj hCne hCclosed hCconv hF hp y)

/-- Optimality of `upperProxMap C p F x y` on `C` under `Ly < p`. -/
theorem isMaxOn_upperProxMap [CompleteSpace Y] {C : Set Y} {Ly p : ℝ} {F : X → Y → ℝ}
    {Gy : X → Y → Y} {x : X} (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF : PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly < p) (y : Y) :
    IsMaxOn (upperMoreauObj p F x y) C (upperProxMap C p F x y) :=
  isMaxOn_upperProxMap_of_existsUnique
    (existsUnique_isMaxOn_upperMoreauObj hCne hCclosed hCconv hF hp y)

/-- **Variational inequality characterization** of maximizers of `upperMoreauObj p F x y` on convex
`C` for `Ly ≤ p`. -/
theorem isMaxOn_upperMoreauObj_iff_variational {C : Set Y} {Ly p : ℝ} {F : X → Y → ℝ}
    {Gy : X → Y → Y} {x : X} (hCconv : Convex ℝ C)
    (hF : PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly ≤ p) (y w : Y) :
    (w ∈ C ∧ IsMaxOn (upperMoreauObj p F x y) C w) ↔
      w ∈ C ∧ ∀ v ∈ C, ⟪Gy x w - p • (w - y), v - w⟫_ℝ ≤ 0 := by
  have hconc : ConcaveOn ℝ C (upperMoreauObj p F x y) :=
    (strongConcaveOn_upperMoreauObj (p := p) hCconv hF y).concaveOn fun r ↦ by
      have : 0 ≤ p - Ly := sub_nonneg.2 hp; positivity
  exact and_congr_right fun hw ↦ isMaxOn_iff_variational_of_concaveOn hconc hw
    (hasFDerivAt_upperMoreauObj_snd (hF.hasFDerivAt hw))

/-- **Unconstrained stationarity characterization** on `Set.univ`:
`IsMaxOn (upperMoreauObj p F x y) Set.univ w ↔ Gy x w = p • (w - y)` for `Ly ≤ p`. -/
theorem isMaxOn_upperMoreauObj_univ_iff {Ly p : ℝ} {F : X → Y → ℝ} {Gy : X → Y → Y} {x : X}
    (hF : TauCeti.HasLipschitzGrad Ly (F x) (Gy x)) (hp : Ly ≤ p) (y w : Y) :
    IsMaxOn (upperMoreauObj p F x y) univ w ↔ Gy x w = p • (w - y) := by
  have hconc : ConcaveOn ℝ univ (upperMoreauObj p F x y) :=
    (strongConcaveOn_upperMoreauObj (p := p) convex_univ
      (PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 hF)
      y).concaveOn fun r ↦ by
        have : 0 ≤ p - Ly := sub_nonneg.2 hp; positivity
  rw [isMaxOn_univ_iff_grad_eq_zero_of_concaveOn hconc
    (hasFDerivAt_upperMoreauObj_snd (hF.hasFDerivAt w)), sub_eq_zero]

/-- **General constrained proximal stability**:
`(p - Ly) * ‖w₁ - w₂‖ ≤ ‖Gy x₁ w₂ - Gy x₂ w₂‖ + p * ‖y₁ - y₂‖`. -/
theorem norm_upperProxMap_sub_le_of_isLipschitzGradOn [CompleteSpace Y] {C : Set Y} {Ly p : ℝ}
    {F : X → Y → ℝ} {Gy : X → Y → Y} {x₁ x₂ : X} {y₁ y₂ : Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF₁ : PaperLib.Optimization.IsLipschitzGradOn Ly (F x₁) (Gy x₁) C)
    (hF₂ : PaperLib.Optimization.IsLipschitzGradOn Ly (F x₂) (Gy x₂) C) (hp : Ly < p) :
    (p - Ly) * ‖upperProxMap C p F x₁ y₁ - upperProxMap C p F x₂ y₂‖ ≤
      ‖Gy x₁ (upperProxMap C p F x₂ y₂) - Gy x₂ (upperProxMap C p F x₂ y₂)‖ +
        p * ‖y₁ - y₂‖ := by
  set w₁ : Y := upperProxMap C p F x₁ y₁; set w₂ : Y := upperProxMap C p F x₂ y₂
  have hw₁ := upperProxMap_mem hCne hCclosed hCconv hF₁ hp y₁
  have hw₂ := upperProxMap_mem hCne hCclosed hCconv hF₂ hp y₂
  have hd₁ := hasFDerivAt_upperMoreauObj_snd (p := p) (y := y₁) (hF₁.hasFDerivAt hw₁)
  have hd₂ := hasFDerivAt_upperMoreauObj_snd (p := p) (y := y₁) (hF₁.hasFDerivAt hw₂)
  have hd₂' := hasFDerivAt_upperMoreauObj_snd (p := p) (y := y₂) (hF₂.hasFDerivAt hw₂)
  have hstab := mul_norm_sub_le_of_variational_strongConcaveOn
    (strongConcaveOn_upperMoreauObj hCconv hF₁ y₁) hw₁ hw₂ hd₁ hd₂
    (inner_sub_nonpos_of_isMaxOn hCconv
      (isMaxOn_upperProxMap hCne hCclosed hCconv hF₁ hp y₁) hw₁ hd₁)
    (inner_sub_nonpos_of_isMaxOn hCconv
      (isMaxOn_upperProxMap hCne hCclosed hCconv hF₂ hp y₂) hw₂ hd₂')
  have hdiff : (Gy x₁ w₂ - p • (w₂ - y₁)) - (Gy x₂ w₂ - p • (w₂ - y₂)) =
      (Gy x₁ w₂ - Gy x₂ w₂) + p • (y₁ - y₂) := by simp only [smul_sub]; abel
  calc (p - Ly) * ‖w₁ - w₂‖
      ≤ ‖(Gy x₁ w₂ - p • (w₂ - y₁)) - (Gy x₂ w₂ - p • (w₂ - y₂))‖ := hstab
    _ = ‖(Gy x₁ w₂ - Gy x₂ w₂) + p • (y₁ - y₂)‖ := by rw [hdiff]
    _ ≤ ‖Gy x₁ w₂ - Gy x₂ w₂‖ + ‖p • (y₁ - y₂)‖ := norm_add_le _ _
    _ = ‖Gy x₁ w₂ - Gy x₂ w₂‖ + p * ‖y₁ - y₂‖ := by
        rw [norm_smul, Real.norm_of_nonneg (hF₁.nonneg.trans hp.le)]

/-- Fixed-`x` Lipschitz stability of `y ↦ upperProxMap C p F x y`:
`‖upperProxMap C p F x y₁ - upperProxMap C p F x y₂‖ ≤ (p / (p - Ly)) * ‖y₁ - y₂‖`. -/
theorem norm_upperProxMap_snd_sub_le [CompleteSpace Y] {C : Set Y} {Ly p : ℝ}
    {F : X → Y → ℝ} {Gy : X → Y → Y} {x : X} (y₁ y₂ : Y)
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF : PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly < p) :
    ‖upperProxMap C p F x y₁ - upperProxMap C p F x y₂‖ ≤ (p / (p - Ly)) * ‖y₁ - y₂‖ := by
  have h := norm_upperProxMap_sub_le_of_isLipschitzGradOn (y₁ := y₁) (y₂ := y₂)
    hCne hCclosed hCconv hF hF hp
  simp only [sub_self, norm_zero, zero_add] at h
  rw [div_mul_eq_mul_div, le_div_iff₀' (sub_pos.2 hp)]
  exact h

end WellPosedness

section StabilityNormedX

variable {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- **Constrained Lipschitz stability in `(x, y)` (additive bound)**: if `Gy` is `Lx`-Lipschitz in
`x` uniformly over `v ∈ C`, then
`‖w₁ - w₂‖ ≤ (Lx * ‖x₁ - x₂‖ + p * ‖y₁ - y₂‖) / (p - Ly)`. -/
theorem norm_upperProxMap_sub_le_of_lipschitz [CompleteSpace Y] {C : Set Y} {Lx Ly p : ℝ}
    {F : X → Y → ℝ} {Gy : X → Y → Y} {x₁ x₂ : X} {y₁ y₂ : Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF₁ : PaperLib.Optimization.IsLipschitzGradOn Ly (F x₁) (Gy x₁) C)
    (hF₂ : PaperLib.Optimization.IsLipschitzGradOn Ly (F x₂) (Gy x₂) C) (hp : Ly < p)
    (hLx : ∀ v ∈ C, ‖Gy x₁ v - Gy x₂ v‖ ≤ Lx * ‖x₁ - x₂‖) :
    ‖upperProxMap C p F x₁ y₁ - upperProxMap C p F x₂ y₂‖ ≤
      (Lx * ‖x₁ - x₂‖ + p * ‖y₁ - y₂‖) / (p - Ly) := by
  have hbase := norm_upperProxMap_sub_le_of_isLipschitzGradOn (y₁ := y₁) (y₂ := y₂)
    hCne hCclosed hCconv hF₁ hF₂ hp
  rw [le_div_iff₀' (sub_pos.2 hp)]
  linarith [hLx _ (upperProxMap_mem hCne hCclosed hCconv hF₂ hp y₂)]

/-- **Constrained Lipschitz stability in `WithLp 2 (X × Y)`**: under `Ly < p` and
`∀ v ∈ C, ‖Gy x₁ v - Gy x₂ v‖ ≤ Lx * ‖x₁ - x₂‖`,
`‖w₁ - w₂‖ ≤ (√(Lx ^ 2 + p ^ 2) / (p - Ly)) * ‖z₁ - z₂‖`. -/
theorem norm_upperProxMap_sub_le_withLp [CompleteSpace Y] {C : Set Y} {Lx Ly p : ℝ}
    {F : X → Y → ℝ} {Gy : X → Y → Y} {z₁ z₂ : WithLp 2 (X × Y)}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF₁ : PaperLib.Optimization.IsLipschitzGradOn Ly (F (WithLp.ofLp z₁).1)
      (Gy (WithLp.ofLp z₁).1) C)
    (hF₂ : PaperLib.Optimization.IsLipschitzGradOn Ly (F (WithLp.ofLp z₂).1)
      (Gy (WithLp.ofLp z₂).1) C)
    (hp : Ly < p)
    (hLx : ∀ v ∈ C, ‖Gy (WithLp.ofLp z₁).1 v - Gy (WithLp.ofLp z₂).1 v‖ ≤
      Lx * ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖) :
    ‖upperProxMap C p F (WithLp.ofLp z₁).1 (WithLp.ofLp z₁).2 -
      upperProxMap C p F (WithLp.ofLp z₂).1 (WithLp.ofLp z₂).2‖ ≤
      (Real.sqrt (Lx ^ 2 + p ^ 2) / (p - Ly)) * ‖z₁ - z₂‖ := by
  have hadd := norm_upperProxMap_sub_le_of_lipschitz (y₁ := (WithLp.ofLp z₁).2)
    (y₂ := (WithLp.ofLp z₂).2) hCne hCclosed hCconv hF₁ hF₂ hp hLx
  have hcs := mul_add_mul_le_sqrt_mul_withLp_norm (a := Lx) (b := p)
    ((WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1) ((WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2)
  have htoLp : WithLp.toLp 2 ((WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1,
      (WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2) = z₁ - z₂ := rfl
  rw [htoLp] at hcs
  rw [div_mul_eq_mul_div]
  exact hadd.trans (div_le_div_of_nonneg_right hcs (sub_pos.2 hp).le)

/-- **Local joint continuity of `upperProxMap`** at `(x₀, y₀)` on `X' × Y` for any topological
space `X'` and complete real inner product space `Y`, assuming only pointwise continuity of
`x ↦ Gy x (upperProxMap C p F x₀ y₀)` at `x₀`. -/
theorem continuousAt_upperProxMap {X' : Type*} [TopologicalSpace X'] [CompleteSpace Y]
    {C : Set Y} {Ly p : ℝ} {F : X' → Y → ℝ} {Gy : X' → Y → Y} {x₀ : X'} {y₀ : Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF : ∀ x, PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly < p)
    (hGy_cont : ContinuousAt (fun x ↦ Gy x (upperProxMap C p F x₀ y₀)) x₀) :
    ContinuousAt (fun q : X' × Y ↦ upperProxMap C p F q.1 q.2) (x₀, y₀) := by
  set w₀ : Y := upperProxMap C p F x₀ y₀
  have hbound : ∀ q : X' × Y,
      ‖upperProxMap C p F q.1 q.2 - w₀‖ ≤
        (‖Gy q.1 w₀ - Gy x₀ w₀‖ + p * ‖q.2 - y₀‖) / (p - Ly) := fun q ↦ by
    rw [le_div_iff₀' (sub_pos.2 hp)]
    exact norm_upperProxMap_sub_le_of_isLipschitzGradOn hCne hCclosed hCconv (hF q.1) (hF x₀) hp
  have hg_tend : Tendsto (fun q : X' × Y ↦ Gy q.1 w₀ - Gy x₀ w₀) (𝓝 (x₀, y₀)) (𝓝 0) := by
    have hc : ContinuousAt (fun q : X' × Y ↦ Gy q.1 w₀) (x₀, y₀) :=
      ContinuousAt.comp (f := Prod.fst) (g := fun x ↦ Gy x w₀) hGy_cont continuous_fst.continuousAt
    simpa only [sub_self] using hc.tendsto.sub (tendsto_const_nhds (x := Gy x₀ w₀))
  have hy_tend : Tendsto (fun q : X' × Y ↦ q.2 - y₀) (𝓝 (x₀, y₀)) (𝓝 0) := by
    simpa only [sub_self] using
      (continuous_snd.continuousAt (x := (x₀, y₀))).tendsto.sub (tendsto_const_nhds (x := y₀))
  have hrhs : Tendsto
      (fun q : X' × Y ↦ (‖Gy q.1 w₀ - Gy x₀ w₀‖ + p * ‖q.2 - y₀‖) / (p - Ly))
      (𝓝 (x₀, y₀)) (𝓝 0) := by
    simpa only [norm_zero, mul_zero, add_zero, zero_div] using
      (hg_tend.norm.add (hy_tend.norm.const_mul p)).div_const (p - Ly)
  exact tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _) hbound hrhs)

/-- **Joint continuity of `upperProxMap`** on `X' × Y` for any topological space `X'` and complete
real inner product space `Y`. -/
theorem continuous_upperProxMap {X' : Type*} [TopologicalSpace X'] [CompleteSpace Y]
    {C : Set Y} {Ly p : ℝ} {F : X' → Y → ℝ} {Gy : X' → Y → Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF : ∀ x, PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly < p)
    (hGy_cont : ∀ v ∈ C, Continuous (fun x ↦ Gy x v)) :
    Continuous (fun z : X' × Y ↦ upperProxMap C p F z.1 z.2) :=
  continuous_iff_continuousAt.2 fun z₀ ↦
    continuousAt_upperProxMap hCne hCclosed hCconv hF hp
      ((hGy_cont _ (upperProxMap_mem hCne hCclosed hCconv (hF z₀.1) hp z₀.2)).continuousAt)

end StabilityNormedX

/-! ### Danskin differentiability and smoothness of the upper Moreau envelope -/

section SliceSmoothness

variable {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Slice Danskin differentiability in `y`** (without differentiability of `F` in `x`):
`y ↦ upperMoreauEnvelope C p F x y` has Fréchet derivative
`innerSL ℝ (p • (upperProxMap C p F x y₀ - y₀))` at `y₀`. -/
theorem hasFDerivAt_upperMoreauEnvelope_snd {C : Set Y} {Ly p : ℝ} {F : X → Y → ℝ}
    {Gy : X → Y → Y} {x : X} (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF : PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly < p) (y₀ : Y) :
    HasFDerivAt (fun y : Y ↦ upperMoreauEnvelope C p F x y)
      (innerSL ℝ (p • (upperProxMap C p F x y₀ - y₀))) y₀ := by
  have hnn : 0 ≤ p / (p - Ly) := div_nonneg (hF.nonneg.trans hp.le) (sub_pos.2 hp).le
  have hu_cont : Continuous (fun y : Y ↦ upperProxMap C p F x y) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (p / (p - Ly))) fun y₁ y₂ ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal _ hnn] using
        norm_upperProxMap_snd_sub_le y₁ y₂ hCne hCclosed hCconv hF hp).continuous
  have hderiv : ∀ q : Y × Y,
      HasFDerivAt (fun y : Y ↦ upperMoreauObj p F x y q.2) (innerSL ℝ (p • (q.2 - q.1))) q.1 :=
    fun q ↦ by
      have hfun : (fun y : Y ↦ upperMoreauObj p F x y q.2) =
          fun y : Y ↦ F x q.2 + -(p / 2) * ‖q.2 - y‖ ^ 2 := by
        funext y; rw [upperMoreauObj_def]; ring
      rw [hfun]
      simpa only [zero_add] using
        (hasFDerivAt_neg_half_mul_norm_sub_sq_center p q.2 q.1).const_add (F x q.2)
  exact hasFDerivAt_sSup_innerSL_of_isMaxOn
    (φ := fun y v ↦ upperMoreauObj p F x y v) (gx := fun y v ↦ p • (v - y))
    (u := fun y ↦ upperProxMap C p F x y)
    (Eventually.of_forall fun y ↦ ⟨upperProxMap_mem hCne hCclosed hCconv hF hp y,
      isMaxOn_upperProxMap hCne hCclosed hCconv hF hp y⟩)
    hu_cont.continuousAt (Eventually.of_forall hderiv)
    (continuous_const.smul (continuous_snd.sub continuous_fst)).continuousAt

/-- Hilbert-space `HasGradientAt` form of `hasFDerivAt_upperMoreauEnvelope_snd`. -/
theorem hasGradientAt_upperMoreauEnvelope_snd {C : Set Y} {Ly p : ℝ} {F : X → Y → ℝ}
    {Gy : X → Y → Y} {x : X} (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF : PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly < p) (y₀ : Y) :
    HasGradientAt (fun y : Y ↦ upperMoreauEnvelope C p F x y)
      (p • (upperProxMap C p F x y₀ - y₀)) y₀ :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_upperMoreauEnvelope_snd hCne hCclosed hCconv hF hp y₀)

/-- **Lipschitz gradient smoothness of the slice envelope** `y ↦ upperMoreauEnvelope C p F x y`
with constant `p * (2 * p - Ly) / (p - Ly)`. -/
theorem hasLipschitzGrad_upperMoreauEnvelope_snd {C : Set Y} {Ly p : ℝ} {F : X → Y → ℝ}
    {Gy : X → Y → Y} {x : X} (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF : PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly < p) :
    TauCeti.HasLipschitzGrad (p * (2 * p - Ly) / (p - Ly))
      (fun y : Y ↦ upperMoreauEnvelope C p F x y)
      (fun y : Y ↦ p • (upperProxMap C p F x y - y)) := by
  have hp_nn : 0 ≤ p := hF.nonneg.trans hp.le
  have hden : 0 < p - Ly := sub_pos.2 hp
  have hnum : 0 ≤ 2 * p - Ly := by linarith [hF.nonneg]
  refine ⟨by positivity,
    fun y ↦ hasFDerivAt_upperMoreauEnvelope_snd hCne hCclosed hCconv hF hp y, fun y₁ y₂ ↦ ?_⟩
  set w₁ : Y := upperProxMap C p F x y₁; set w₂ : Y := upperProxMap C p F x y₂
  have hsplit : p • (w₁ - y₁) - p • (w₂ - y₂) = p • ((w₁ - w₂) - (y₁ - y₂)) := by
    simp only [smul_sub]; abel
  have hw_lip := norm_upperProxMap_snd_sub_le y₁ y₂ hCne hCclosed hCconv hF hp
  have hcoef : p * (p / (p - Ly) + 1) = p * (2 * p - Ly) / (p - Ly) := by
    have hne : p - Ly ≠ 0 := hden.ne'; field_simp; ring
  calc ‖p • (w₁ - y₁) - p • (w₂ - y₂)‖
      = p * ‖(w₁ - w₂) - (y₁ - y₂)‖ := by rw [hsplit, norm_smul, Real.norm_of_nonneg hp_nn]
    _ ≤ p * (‖w₁ - w₂‖ + ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp_nn
    _ ≤ p * ((p / (p - Ly)) * ‖y₁ - y₂‖ + ‖y₁ - y₂‖) :=
          mul_le_mul_of_nonneg_left (by linarith) hp_nn
    _ = (p * (p / (p - Ly) + 1)) * ‖y₁ - y₂‖ := by ring
    _ = (p * (2 * p - Ly) / (p - Ly)) * ‖y₁ - y₂‖ := by rw [hcoef]

/-- Domain-restricted form (`IsLipschitzGradOn ... univ`) of
`hasLipschitzGrad_upperMoreauEnvelope_snd`. -/
theorem isLipschitzGrad_upperMoreauEnvelope_snd {C : Set Y} {Ly p : ℝ} {F : X → Y → ℝ}
    {Gy : X → Y → Y} {x : X} (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF : PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly < p) :
    PaperLib.Optimization.IsLipschitzGradOn (p * (2 * p - Ly) / (p - Ly))
      (fun y : Y ↦ upperMoreauEnvelope C p F x y)
      (fun y : Y ↦ p • (upperProxMap C p F x y - y)) univ :=
  PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2
    (hasLipschitzGrad_upperMoreauEnvelope_snd hCne hCclosed hCconv hF hp)

end SliceSmoothness

section NormedJointSmoothness

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma hasFDerivAt_upperMoreauObj_prod {p : ℝ} {F : X → Y → ℝ} {dx : X → Y → (X →L[ℝ] ℝ)}
    {x : X} {y v : Y} (hFx : HasFDerivAt (fun x' : X ↦ F x' v) (dx x v) x) :
    HasFDerivAt (fun z : X × Y ↦ upperMoreauObj p F z.1 z.2 v)
      ((dx x v).comp (ContinuousLinearMap.fst ℝ X Y) +
        (innerSL ℝ (p • (v - y))).comp (ContinuousLinearMap.snd ℝ X Y)) (x, y) := by
  have h1 := hFx.comp (x, y) (ContinuousLinearMap.fst ℝ X Y).hasFDerivAt
  have h2 := (hasFDerivAt_neg_half_mul_norm_sub_sq_center p v y).comp (x, y)
    (ContinuousLinearMap.snd ℝ X Y).hasFDerivAt
  have hfun : (fun z : X × Y ↦ F z.1 v + -(p / 2) * ‖v - z.2‖ ^ 2) =
      fun z : X × Y ↦ upperMoreauObj p F z.1 z.2 v := by
    funext z; rw [upperMoreauObj_def]; ring
  exact hfun ▸ h1.add h2

/-- **Joint Danskin Fréchet differentiability on `X × Y`** for a general real normed space `X`
(without `[InnerProductSpace ℝ X]` or `[CompleteSpace X]`) and real Hilbert space `Y`, requiring
only pointwise continuity of `x ↦ Gy x (upperProxMap C p F x₀ y₀)` at `x₀` and local Fréchet
differentiability in `x` near `(x₀, upperProxMap C p F x₀ y₀)`. -/
theorem hasFDerivAt_upperMoreauEnvelope [CompleteSpace Y] {C : Set Y} {Ly p : ℝ}
    {F : X → Y → ℝ} {Gy : X → Y → Y} {dx : X → Y → (X →L[ℝ] ℝ)} {x₀ : X} {y₀ : Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hFy : ∀ x, PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly < p)
    (hGy_cont : ContinuousAt (fun x ↦ Gy x (upperProxMap C p F x₀ y₀)) x₀)
    (hFx : ∀ᶠ q in 𝓝 (x₀, upperProxMap C p F x₀ y₀),
      HasFDerivAt (fun x' ↦ F x' q.2) (dx q.1 q.2) q.1)
    (hdx_cont : ContinuousAt (fun q : X × Y ↦ dx q.1 q.2) (x₀, upperProxMap C p F x₀ y₀)) :
    HasFDerivAt (fun z : X × Y ↦ upperMoreauEnvelope C p F z.1 z.2)
      ((dx x₀ (upperProxMap C p F x₀ y₀)).comp (ContinuousLinearMap.fst ℝ X Y) +
        (innerSL ℝ (p • (upperProxMap C p F x₀ y₀ - y₀))).comp (ContinuousLinearMap.snd ℝ X Y))
      (x₀, y₀) := by
  let u : X × Y → Y := fun z ↦ upperProxMap C p F z.1 z.2
  have hu_cont : ContinuousAt u (x₀, y₀) :=
    continuousAt_upperProxMap hCne hCclosed hCconv hFy hp hGy_cont
  have hproj : Continuous (fun q : (X × Y) × Y ↦ (q.1.1, q.2)) :=
    (continuous_fst.comp continuous_fst).prodMk continuous_snd
  have hFx_ev : ∀ᶠ q : (X × Y) × Y in 𝓝 ((x₀, y₀), u (x₀, y₀)),
      HasFDerivAt (fun x' ↦ F x' q.2) (dx q.1.1 q.2) q.1.1 :=
    (hproj.continuousAt (x := ((x₀, y₀), u (x₀, y₀)))).eventually hFx
  have hφ : ∀ᶠ q : (X × Y) × Y in 𝓝 ((x₀, y₀), u (x₀, y₀)),
      HasFDerivAt (fun z : X × Y ↦ upperMoreauObj p F z.1 z.2 q.2)
        ((dx q.1.1 q.2).comp (ContinuousLinearMap.fst ℝ X Y) +
          (innerSL ℝ (p • (q.2 - q.1.2))).comp (ContinuousLinearMap.snd ℝ X Y)) q.1 :=
    hFx_ev.mono fun _ h ↦ hasFDerivAt_upperMoreauObj_prod h
  have hd1 : ContinuousAt
      (fun q : (X × Y) × Y ↦ (dx q.1.1 q.2).comp (ContinuousLinearMap.fst ℝ X Y))
      ((x₀, y₀), u (x₀, y₀)) := by
    have hcomp : Continuous (fun f : X →L[ℝ] ℝ ↦ f.comp (ContinuousLinearMap.fst ℝ X Y)) :=
      (ContinuousLinearMap.compL ℝ (X × Y) X ℝ).flip (ContinuousLinearMap.fst ℝ X Y) |>.continuous
    exact hcomp.continuousAt.comp
      (ContinuousAt.comp (f := fun q : (X × Y) × Y ↦ (q.1.1, q.2))
        (g := fun q : X × Y ↦ dx q.1 q.2) hdx_cont
        (hproj.continuousAt (x := ((x₀, y₀), u (x₀, y₀)))))
  have hd2 : Continuous
      (fun q : (X × Y) × Y ↦
        (innerSL ℝ (p • (q.2 - q.1.2))).comp (ContinuousLinearMap.snd ℝ X Y)) := by
    have hcomp : Continuous (fun f : Y →L[ℝ] ℝ ↦ f.comp (ContinuousLinearMap.snd ℝ X Y)) :=
      (ContinuousLinearMap.compL ℝ (X × Y) Y ℝ).flip (ContinuousLinearMap.snd ℝ X Y) |>.continuous
    exact hcomp.comp ((innerSL ℝ).continuous.comp
      (continuous_const.smul (continuous_snd.sub (continuous_snd.comp continuous_fst))))
  exact hasFDerivAt_sSup_of_isMaxOn
    (φ := fun z v ↦ upperMoreauObj p F z.1 z.2 v)
    (dx := fun z v ↦ (dx z.1 v).comp (ContinuousLinearMap.fst ℝ X Y) +
      (innerSL ℝ (p • (v - z.2))).comp (ContinuousLinearMap.snd ℝ X Y))
    (u := u)
    (Eventually.of_forall fun z ↦ ⟨upperProxMap_mem hCne hCclosed hCconv (hFy z.1) hp z.2,
      isMaxOn_upperProxMap hCne hCclosed hCconv (hFy z.1) hp z.2⟩)
    hu_cont hφ (hd1.add hd2.continuousAt)

end NormedJointSmoothness

section JointSmoothness

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

private lemma hasFDerivAt_upperMoreauObj_withLp {p : ℝ} {F : X → Y → ℝ} {Gx : X → Y → X}
    (v : Y) (z : WithLp 2 (X × Y))
    (hFx : HasFDerivAt (fun x : X ↦ F x v) (innerSL ℝ (Gx (WithLp.ofLp z).1 v))
      (WithLp.ofLp z).1) :
    HasFDerivAt
      (fun q : WithLp 2 (X × Y) ↦ upperMoreauObj p F (WithLp.ofLp q).1 (WithLp.ofLp q).2 v)
      (innerSL ℝ (WithLp.toLp 2 (Gx (WithLp.ofLp z).1 v, p • (v - (WithLp.ofLp z).2)))) z := by
  have h1 := hFx.comp z (WithLp.fstL 2 ℝ X Y).hasFDerivAt
  have h2 := (hasFDerivAt_neg_half_mul_norm_sub_sq_center p v (WithLp.ofLp z).2).comp z
    (WithLp.sndL 2 ℝ X Y).hasFDerivAt
  have hfun : (fun q : WithLp 2 (X × Y) ↦
      F (WithLp.ofLp q).1 v + -(p / 2) * ‖v - (WithLp.ofLp q).2‖ ^ 2) =
      fun q ↦ upperMoreauObj p F (WithLp.ofLp q).1 (WithLp.ofLp q).2 v := by
    funext q; rw [upperMoreauObj_def]; ring
  have hsum : HasFDerivAt (fun q ↦ upperMoreauObj p F (WithLp.ofLp q).1 (WithLp.ofLp q).2 v)
      ((innerSL ℝ (Gx (WithLp.ofLp z).1 v)).comp (WithLp.fstL 2 ℝ X Y) +
        (innerSL ℝ (p • (v - (WithLp.ofLp z).2))).comp (WithLp.sndL 2 ℝ X Y)) z :=
    hfun ▸ h1.add h2
  refine hsum.congr_fderiv ?_
  ext h
  simp only [add_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    WithLp.prod_inner_apply, WithLp.fstL_apply, WithLp.sndL_apply]
  rfl

/-- **Joint Danskin differentiability on `WithLp 2 (X × Y)`** (`innerSL` form, without
`[CompleteSpace X]`): `z ↦ upperMoreauEnvelope C p F z.ofLp.1 z.ofLp.2` has Fréchet derivative
`innerSL ℝ (WithLp.toLp 2 (Gx x₀ w₀, p • (w₀ - y₀)))` at `z₀`. -/
theorem hasFDerivAt_upperMoreauEnvelope_withLp [CompleteSpace Y] {C : Set Y} {Ly p : ℝ}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hFy : ∀ x, PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly < p)
    (hGy_cont : ∀ v ∈ C, Continuous (fun x ↦ Gy x v))
    (hFx : ∀ x v, HasFDerivAt (fun x' ↦ F x' v) (innerSL ℝ (Gx x v)) x)
    (z₀ : WithLp 2 (X × Y))
    (hGx_cont : ContinuousAt (fun q : X × Y ↦ Gx q.1 q.2)
      ((WithLp.ofLp z₀).1, upperProxMap C p F (WithLp.ofLp z₀).1 (WithLp.ofLp z₀).2)) :
    HasFDerivAt
      (fun z : WithLp 2 (X × Y) ↦
        upperMoreauEnvelope C p F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (innerSL ℝ (WithLp.toLp 2
        (Gx (WithLp.ofLp z₀).1 (upperProxMap C p F (WithLp.ofLp z₀).1 (WithLp.ofLp z₀).2),
          p • (upperProxMap C p F (WithLp.ofLp z₀).1 (WithLp.ofLp z₀).2 -
            (WithLp.ofLp z₀).2)))) z₀ := by
  let u : WithLp 2 (X × Y) → Y := fun z ↦ upperProxMap C p F (WithLp.ofLp z).1 (WithLp.ofLp z).2
  have hofLp := (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).continuous
  have hu_cont : Continuous u :=
    (continuous_upperProxMap hCne hCclosed hCconv hFy hp hGy_cont).comp hofLp
  have hproj : Continuous (fun q : WithLp 2 (X × Y) × Y ↦ ((WithLp.ofLp q.1).1, q.2)) :=
    (continuous_fst.comp (hofLp.comp continuous_fst)).prodMk continuous_snd
  have hg_fst : ContinuousAt (fun q : WithLp 2 (X × Y) × Y ↦ Gx (WithLp.ofLp q.1).1 q.2)
      (z₀, u z₀) :=
    ContinuousAt.comp (f := fun q : WithLp 2 (X × Y) × Y ↦ ((WithLp.ofLp q.1).1, q.2))
      (g := fun q : X × Y ↦ Gx q.1 q.2) hGx_cont (hproj.continuousAt (x := (z₀, u z₀)))
  have hg_snd : Continuous (fun q : WithLp 2 (X × Y) × Y ↦ p • (q.2 - (WithLp.ofLp q.1).2)) :=
    continuous_const.smul (continuous_snd.sub (continuous_snd.comp (hofLp.comp continuous_fst)))
  exact hasFDerivAt_sSup_innerSL_of_isMaxOn
    (φ := fun z v ↦ upperMoreauObj p F (WithLp.ofLp z).1 (WithLp.ofLp z).2 v)
    (gx := fun z v ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 v, p • (v - (WithLp.ofLp z).2)))
    (u := u)
    (Eventually.of_forall fun z ↦ ⟨upperProxMap_mem hCne hCclosed hCconv (hFy _) hp _,
      isMaxOn_upperProxMap hCne hCclosed hCconv (hFy _) hp _⟩)
    hu_cont.continuousAt
    (Eventually.of_forall fun q ↦
      hasFDerivAt_upperMoreauObj_withLp q.2 q.1 (hFx (WithLp.ofLp q.1).1 q.2))
    ((WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.continuous.continuousAt.comp
      (hg_fst.prodMk hg_snd.continuousAt))

/-- **Joint Danskin gradient on `WithLp 2 (X × Y)`** (`HasGradientAt` form on Hilbert `X, Y`). -/
theorem hasGradientAt_upperMoreauEnvelope_withLp [CompleteSpace X] [CompleteSpace Y]
    {C : Set Y} {Ly p : ℝ} {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hFy : ∀ x, PaperLib.Optimization.IsLipschitzGradOn Ly (F x) (Gy x) C) (hp : Ly < p)
    (hGy_cont : ∀ v ∈ C, Continuous (fun x ↦ Gy x v))
    (hF_grad : ∀ z : WithLp 2 (X × Y),
      HasGradientAt (fun q : WithLp 2 (X × Y) ↦ F (WithLp.ofLp q).1 (WithLp.ofLp q).2)
        (WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
          Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2)) z)
    (z₀ : WithLp 2 (X × Y))
    (hGx_cont : ContinuousAt (fun q : X × Y ↦ Gx q.1 q.2)
      ((WithLp.ofLp z₀).1, upperProxMap C p F (WithLp.ofLp z₀).1 (WithLp.ofLp z₀).2)) :
    HasGradientAt
      (fun z : WithLp 2 (X × Y) ↦
        upperMoreauEnvelope C p F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (WithLp.toLp 2
        (Gx (WithLp.ofLp z₀).1 (upperProxMap C p F (WithLp.ofLp z₀).1 (WithLp.ofLp z₀).2),
          p • (upperProxMap C p F (WithLp.ofLp z₀).1 (WithLp.ofLp z₀).2 -
            (WithLp.ofLp z₀).2))) z₀ :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2 <|
    hasFDerivAt_upperMoreauEnvelope_withLp hCne hCclosed hCconv hFy hp hGy_cont
      (fun x v ↦ hasFDerivAt_fst_slice_of_withLp x v
        (hasGradientAt_iff_hasFDerivAt_innerSL.1 (hF_grad (WithLp.toLp 2 (x, v)))))
      z₀ hGx_cont

/-- **Joint `L`-smoothness of the upper Moreau envelope on `WithLp 2 (X × Y)`** when `F` has
`L`-Lipschitz joint gradient `(Gx, Gy)` on `WithLp 2 (X × Y)` and `L < p`. -/
theorem hasLipschitzGrad_upperMoreauEnvelope_withLp [CompleteSpace Y] {C : Set Y} {L p : ℝ}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hCconv : Convex ℝ C)
    (hF : TauCeti.HasLipschitzGrad L
      (fun z : WithLp 2 (X × Y) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z : WithLp 2 (X × Y) ↦
        WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
          Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2)))
    (hp : L < p) :
    TauCeti.HasLipschitzGrad
      (Real.sqrt
        (L ^ 2 * (1 + (Real.sqrt (L ^ 2 + p ^ 2) / (p - L)) ^ 2) +
          (p * (Real.sqrt (L ^ 2 + p ^ 2) / (p - L) + 1)) ^ 2))
      (fun z : WithLp 2 (X × Y) ↦
        upperMoreauEnvelope C p F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z : WithLp 2 (X × Y) ↦
        WithLp.toLp 2
          (Gx (WithLp.ofLp z).1 (upperProxMap C p F (WithLp.ofLp z).1 (WithLp.ofLp z).2),
            p • (upperProxMap C p F (WithLp.ofLp z).1 (WithLp.ofLp z).2 -
              (WithLp.ofLp z).2))) := by
  have hL_nn : 0 ≤ L := hF.nonneg
  have hp_nn : 0 ≤ p := hL_nn.trans hp.le
  let κ : ℝ := Real.sqrt (L ^ 2 + p ^ 2) / (p - L)
  have hden : 0 < p - L := sub_pos.2 hp
  have hGy_lip_v : ∀ x v₁ v₂, ‖Gy x v₁ - Gy x v₂‖ ≤ L * ‖v₁ - v₂‖ := fun x v₁ v₂ ↦ by
    have h : ‖Gy x v₁ - Gy x v₂‖ ≤ L * ‖WithLp.toLp 2 (x, v₁) - WithLp.toLp 2 (x, v₂)‖ :=
      (norm_withLp_snd_le _).trans (hF.lipschitz (WithLp.toLp 2 (x, v₁)) (WithLp.toLp 2 (x, v₂)))
    rwa [norm_withLp_sub_zero_left] at h
  have hGy_lip_x : ∀ x₁ x₂ v, ‖Gy x₁ v - Gy x₂ v‖ ≤ L * ‖x₁ - x₂‖ := fun x₁ x₂ v ↦ by
    have h : ‖Gy x₁ v - Gy x₂ v‖ ≤ L * ‖WithLp.toLp 2 (x₁, v) - WithLp.toLp 2 (x₂, v)‖ :=
      (norm_withLp_snd_le _).trans (hF.lipschitz (WithLp.toLp 2 (x₁, v)) (WithLp.toLp 2 (x₂, v)))
    rwa [norm_withLp_sub_zero_right] at h
  have hFy : ∀ x, PaperLib.Optimization.IsLipschitzGradOn L (F x) (Gy x) C := fun x ↦
    PaperLib.Optimization.isLipschitzGradOn_iff.2
      ⟨hL_nn, fun v _ ↦ hasFDerivAt_snd_slice_of_withLp x v (hF.hasFDerivAt (WithLp.toLp 2 (x, v))),
        fun v₁ _ v₂ _ ↦ hGy_lip_v x v₁ v₂⟩
  have hGy_cont : ∀ v ∈ C, Continuous (fun x ↦ Gy x v) := fun v _ ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x₁ x₂ ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hL_nn] using hGy_lip_x x₁ x₂ v).continuous
  have hGx_cont : Continuous (fun q : X × Y ↦ Gx q.1 q.2) :=
    ((continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).continuous).comp
      hF.continuous_grad).comp (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.continuous
  refine ⟨Real.sqrt_nonneg _, fun z₀ ↦
    hasFDerivAt_upperMoreauEnvelope_withLp hCne hCclosed hCconv hFy hp hGy_cont
      (fun x v ↦ hasFDerivAt_fst_slice_of_withLp x v (hF.hasFDerivAt (WithLp.toLp 2 (x, v))))
      z₀ hGx_cont.continuousAt, fun z₁ z₂ ↦ ?_⟩
  set x₁ := (WithLp.ofLp z₁).1; set y₁ := (WithLp.ofLp z₁).2
  set x₂ := (WithLp.ofLp z₂).1; set y₂ := (WithLp.ofLp z₂).2
  set w₁ := upperProxMap C p F x₁ y₁; set w₂ := upperProxMap C p F x₂ y₂
  have hw_lip : ‖w₁ - w₂‖ ≤ κ * ‖z₁ - z₂‖ :=
    norm_upperProxMap_sub_le_withLp hCne hCclosed hCconv (hFy x₁) (hFy x₂) hp
      (fun v _ ↦ hGy_lip_x x₁ x₂ v)
  have hhat_sq : ‖WithLp.toLp 2 (x₁ - x₂, w₁ - w₂)‖ ^ 2 ≤ (1 + κ ^ 2) * ‖z₁ - z₂‖ ^ 2 := by
    have hnorm : ‖WithLp.toLp 2 (x₁ - x₂, w₁ - w₂)‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 + ‖w₁ - w₂‖ ^ 2 := by
      simpa using WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x₁ - x₂, w₁ - w₂))
    have hx_le : ‖x₁ - x₂‖ ≤ ‖z₁ - z₂‖ := norm_withLp_fst_le (z₁ - z₂)
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hx_le 2
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hw_lip 2
    rw [mul_pow] at h2; linarith
  have hgx_sq : ‖Gx x₁ w₁ - Gx x₂ w₂‖ ^ 2 ≤ L ^ 2 * (1 + κ ^ 2) * ‖z₁ - z₂‖ ^ 2 := by
    have hlip : ‖Gx x₁ w₁ - Gx x₂ w₂‖ ≤ L * ‖WithLp.toLp 2 (x₁ - x₂, w₁ - w₂)‖ :=
      (norm_withLp_fst_le _).trans
        (hF.lipschitz (WithLp.toLp 2 (x₁, w₁)) (WithLp.toLp 2 (x₂, w₂)))
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    rw [mul_pow] at h1
    exact h1.trans (by nlinarith [sq_nonneg L])
  have hgy_le : ‖p • (w₁ - y₁) - p • (w₂ - y₂)‖ ≤ p * (κ + 1) * ‖z₁ - z₂‖ := by
    have hsplit : p • (w₁ - y₁) - p • (w₂ - y₂) = p • ((w₁ - w₂) - (y₁ - y₂)) := by
      simp only [smul_sub]; abel
    calc ‖p • (w₁ - y₁) - p • (w₂ - y₂)‖
        = p * ‖(w₁ - w₂) - (y₁ - y₂)‖ := by rw [hsplit, norm_smul, Real.norm_of_nonneg hp_nn]
      _ ≤ p * (‖w₁ - w₂‖ + ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left (norm_sub_le _ _) hp_nn
      _ ≤ p * (κ * ‖z₁ - z₂‖ + ‖z₁ - z₂‖) :=
          mul_le_mul_of_nonneg_left (add_le_add hw_lip (norm_withLp_snd_le (z₁ - z₂))) hp_nn
      _ = p * (κ + 1) * ‖z₁ - z₂‖ := by ring
  have hgy_sq : ‖p • (w₁ - y₁) - p • (w₂ - y₂)‖ ^ 2 ≤ (p * (κ + 1)) ^ 2 * ‖z₁ - z₂‖ ^ 2 := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hgy_le 2; rwa [mul_pow] at h
  have hnorm :
      ‖WithLp.toLp 2 (Gx x₁ w₁, p • (w₁ - y₁)) - WithLp.toLp 2 (Gx x₂ w₂, p • (w₂ - y₂))‖ ^ 2 =
        ‖Gx x₁ w₁ - Gx x₂ w₂‖ ^ 2 + ‖p • (w₁ - y₁) - p • (w₂ - y₂)‖ ^ 2 := by
    simpa using WithLp.prod_norm_sq_eq_of_L2
      (WithLp.toLp 2 (Gx x₁ w₁, p • (w₁ - y₁)) - WithLp.toLp 2 (Gx x₂ w₂, p • (w₂ - y₂)))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity), hnorm]
  linarith

end JointSmoothness

/-! ### Zero-objective metric-projection and squared-distance specialization -/

section ZeroObjective

variable {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [CompleteSpace Y] in
private lemma isLipschitzGradOn_zero (C : Set Y) :
    PaperLib.Optimization.IsLipschitzGradOn 0 (fun _ : Y ↦ (0 : ℝ)) (fun _ : Y ↦ (0 : Y)) C :=
  PaperLib.Optimization.isLipschitzGradOn_iff.2
    ⟨le_rfl, fun v _ ↦ by simpa using hasFDerivAt_const (0 : ℝ) v, fun _ _ _ _ ↦ by simp⟩

/-- **Metric-projection specialization (`g ≡ 0`)**: on any nonempty closed convex subset `C` of a
real Hilbert space `Y` with `0 < p`, `u := upperProxMap C p (fun _ _ ↦ 0) x y` belongs to `C`,
minimizes `‖v - y‖` over `v ∈ C`, and satisfies the metric-projection variational inequality
`∀ v ∈ C, ⟪y - u, v - u⟫_ℝ ≤ 0`. -/
theorem upperProxMap_zero_isMinOn_norm {C : Set Y} {p : ℝ} (hCne : C.Nonempty)
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C) (hp : 0 < p) (x : X) (y : Y) :
    let u : Y := upperProxMap C p (fun _ _ ↦ (0 : ℝ)) x y
    u ∈ C ∧ (∀ v ∈ C, ‖u - y‖ ≤ ‖v - y‖) ∧ ∀ v ∈ C, ⟪y - u, v - u⟫_ℝ ≤ 0 := by
  let F0 : X → Y → ℝ := fun _ _ ↦ (0 : ℝ)
  let Gy0 : X → Y → Y := fun _ _ ↦ (0 : Y)
  have hF0 : PaperLib.Optimization.IsLipschitzGradOn 0 (F0 x) (Gy0 x) C := isLipschitzGradOn_zero C
  set u : Y := upperProxMap C p F0 x y
  have huC : u ∈ C := upperProxMap_mem hCne hCclosed hCconv hF0 hp y
  have hmax : IsMaxOn (upperMoreauObj p F0 x y) C u :=
    isMaxOn_upperProxMap hCne hCclosed hCconv hF0 hp y
  refine ⟨huC, fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · have hle : upperMoreauObj p F0 x y v ≤ upperMoreauObj p F0 x y u := hmax hv
    simp only [upperMoreauObj_def, F0, zero_sub, neg_le_neg_iff] at hle
    have hsq : ‖u - y‖ ^ 2 ≤ ‖v - y‖ ^ 2 := le_of_mul_le_mul_left hle (half_pos hp)
    exact le_of_sq_le_sq hsq (norm_nonneg _)
  · have hvi := ((isMaxOn_upperMoreauObj_iff_variational (C := C) (Ly := 0) (p := p)
      (F := F0) (Gy := Gy0) hCconv hF0 hp.le y u).1 ⟨huC, hmax⟩).2 v hv
    have hrew : Gy0 x u - p • (u - y) = p • (y - u) := by
      simp only [Gy0, zero_sub, smul_sub]; abel
    rw [hrew, real_inner_smul_left] at hvi
    exact nonpos_of_mul_nonpos_right hvi hp

/-- **Distance attainment for `g ≡ 0`**:
`‖upperProxMap C p (fun _ _ ↦ 0) x y - y‖ = Metric.infDist y C`. -/
theorem dist_upperProxMap_zero_eq_infDist {C : Set Y} {p : ℝ} (hCne : C.Nonempty)
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C) (hp : 0 < p) (x : X) (y : Y) :
    ‖upperProxMap C p (fun _ _ ↦ (0 : ℝ)) x y - y‖ = Metric.infDist y C := by
  obtain ⟨huC, hmin, _⟩ := upperProxMap_zero_isMinOn_norm hCne hCclosed hCconv hp x y
  set u : Y := upperProxMap C p (fun _ _ ↦ (0 : ℝ)) x y
  refine le_antisymm ?_ ?_
  · rw [Metric.infDist_eq_iInf]
    have : Nonempty C := hCne.to_subtype
    refine le_ciInf fun v ↦ ?_
    rw [dist_eq_norm, norm_sub_rev y v.1]
    exact hmin v.1 v.2
  · have hle := Metric.infDist_le_dist_of_mem (x := y) huC
    rwa [dist_eq_norm, norm_sub_rev] at hle

/-- **Squared-distance envelope identity for `g ≡ 0`**:
`upperMoreauEnvelope C p (fun _ _ ↦ 0) x y = -(p / 2) * Metric.infDist y C ^ 2`. -/
theorem upperMoreauEnvelope_zero_eq_neg_half_mul_infDist_sq {C : Set Y} {p : ℝ} (hCne : C.Nonempty)
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C) (hp : 0 < p) (x : X) (y : Y) :
    upperMoreauEnvelope C p (fun _ _ ↦ (0 : ℝ)) x y = -(p / 2) * Metric.infDist y C ^ 2 := by
  let F0 : X → Y → ℝ := fun _ _ ↦ (0 : ℝ)
  let Gy0 : X → Y → Y := fun _ _ ↦ (0 : Y)
  have hF0 : PaperLib.Optimization.IsLipschitzGradOn 0 (F0 x) (Gy0 x) C := isLipschitzGradOn_zero C
  have hex := existsUnique_isMaxOn_upperMoreauObj (F := F0) (Gy := Gy0) (x := x)
    hCne hCclosed hCconv hF0 hp y
  rw [upperMoreauEnvelope_eq_upperMoreauObj_upperProxMap hex, upperMoreauObj_def,
    dist_upperProxMap_zero_eq_infDist hCne hCclosed hCconv hp x y]
  ring

/-- **Sharp `p`-Lipschitz gradient smoothness for `g ≡ 0`**: by firm nonexpansiveness of the metric
projection `u(y) = upperProxMap C p (fun _ _ ↦ 0) x y`, the gradient `y ↦ p • (u(y) - y)` of
`-(p / 2) * dist(y, C) ^ 2` is globally `p`-Lipschitz (improving the general `2 * p` bound from
`hasLipschitzGrad_upperMoreauEnvelope_snd` at `Ly = 0`). -/
theorem hasLipschitzGrad_upperMoreauEnvelope_zero_snd {C : Set Y} {p : ℝ} (hCne : C.Nonempty)
    (hCclosed : IsClosed C) (hCconv : Convex ℝ C) (hp : 0 < p) (x : X) :
    TauCeti.HasLipschitzGrad p
      (fun y : Y ↦ upperMoreauEnvelope C p (fun _ _ ↦ (0 : ℝ)) x y)
      (fun y : Y ↦ p • (upperProxMap C p (fun _ _ ↦ (0 : ℝ)) x y - y)) := by
  let F0 : X → Y → ℝ := fun _ _ ↦ (0 : ℝ)
  let Gy0 : X → Y → Y := fun _ _ ↦ (0 : Y)
  have hF0 : PaperLib.Optimization.IsLipschitzGradOn 0 (F0 x) (Gy0 x) C := isLipschitzGradOn_zero C
  refine ⟨hp.le,
    fun y ↦ hasFDerivAt_upperMoreauEnvelope_snd (F := F0) (Gy := Gy0) hCne hCclosed hCconv hF0 hp y,
    fun y₁ y₂ ↦ ?_⟩
  set u₁ : Y := upperProxMap C p F0 x y₁
  set u₂ : Y := upperProxMap C p F0 x y₂
  obtain ⟨hu₁C, _, hvi₁⟩ := upperProxMap_zero_isMinOn_norm hCne hCclosed hCconv hp x y₁
  obtain ⟨hu₂C, _, hvi₂⟩ := upperProxMap_zero_isMinOn_norm hCne hCclosed hCconv hp x y₂
  have h1 : ⟪y₁ - u₁, u₂ - u₁⟫_ℝ ≤ 0 := hvi₁ u₂ hu₂C
  have h2 : ⟪y₂ - u₂, u₁ - u₂⟫_ℝ ≤ 0 := hvi₂ u₁ hu₁C
  have hfirm : ‖u₁ - u₂‖ ^ 2 ≤ ⟪u₁ - u₂, y₁ - y₂⟫_ℝ := by
    have hrev : u₂ - u₁ = -(u₁ - u₂) := by abel
    rw [hrev, inner_neg_right] at h1
    have hsum : ⟪(y₂ - u₂) - (y₁ - u₁), u₁ - u₂⟫_ℝ ≤ 0 := by rw [inner_sub_left]; linarith
    have halg : (y₂ - u₂) - (y₁ - u₁) = (u₁ - u₂) - (y₁ - y₂) := by abel
    rw [halg, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (u₁ - u₂)] at hsum
    linarith
  have hnonexp : ‖(u₁ - y₁) - (u₂ - y₂)‖ ≤ ‖y₁ - y₂‖ := by
    have hrew : (u₁ - y₁) - (u₂ - y₂) = (u₁ - u₂) - (y₁ - y₂) := by abel
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    rw [hrew, norm_sub_sq_real]
    linarith [sq_nonneg ‖u₁ - u₂‖]
  have hsplit : p • (u₁ - y₁) - p • (u₂ - y₂) = p • ((u₁ - y₁) - (u₂ - y₂)) := by
    rw [← smul_sub]
  rw [hsplit, norm_smul, Real.norm_of_nonneg hp.le]
  exact mul_le_mul_of_nonneg_left hnonexp hp.le

end ZeroObjective

/-! ### Concrete `[Nontrivial]` non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Positive unconstrained witness on any `[Nontrivial]` Hilbert space: for
`F x v = ⟪x, v⟫_ℝ - (1 / 2) * ‖v‖ ^ 2` with `p = 2` (`Ly = 1 < 2`), the proximal maximizer on
`Set.univ` is `(1 / 3) • (x + 2 • y)`, with explicit joint gradient on `WithLp 2 (E × E)`. -/
theorem upperMoreau_bilinear_quad_witness [CompleteSpace E] [Nontrivial E] (x₀ y₀ : E) :
    let F : E → E → ℝ := fun x v ↦ ⟪x, v⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2
    let w : E → E → E := fun x y ↦ (1 / 3 : ℝ) • (x + (2 : ℝ) • y)
    (∀ x y : E, upperProxMap univ (2 : ℝ) F x y = w x y) ∧
    HasGradientAt
      (fun z : WithLp 2 (E × E) ↦
        upperMoreauEnvelope univ (2 : ℝ) F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (WithLp.toLp 2 (w x₀ y₀, (2 : ℝ) • (w x₀ y₀ - y₀)))
      (WithLp.toLp 2 (x₀, y₀)) ∧
    (∃ v : E, v ≠ 0 ∧ upperProxMap univ (2 : ℝ) F v 0 ≠ 0) := by
  let F : E → E → ℝ := fun x v ↦ ⟪x, v⟫_ℝ - (1 / 2 : ℝ) * ‖v‖ ^ 2
  let Gx : E → E → E := fun _ v ↦ v; let Gy : E → E → E := fun x v ↦ x - v
  let w : E → E → E := fun x y ↦ (1 / 3 : ℝ) • (x + (2 : ℝ) • y)
  have hFy_glob : ∀ x : E, TauCeti.HasLipschitzGrad 1 (F x) (Gy x) := fun x ↦ by
    refine ⟨zero_le_one, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
    · have h1 := (innerSL ℝ x).hasFDerivAt (x := v)
      have h2 : HasFDerivAt (fun u : E ↦ (1 / 2 : ℝ) * ‖u‖ ^ 2) (innerSL ℝ v) v := by
        simpa [sub_zero, one_smul] using hasFDerivAt_half_mul_norm_sub_sq 1 (0 : E) v
      have hsub := h1.sub h2
      rwa [← map_sub (innerSL ℝ)] at hsub
    · have hsub : (x - v₁) - (x - v₂) = -(v₁ - v₂) := by abel
      simp only [Gy, hsub, norm_neg, one_mul, le_rfl]
  have hFy : ∀ x : E, PaperLib.Optimization.IsLipschitzGradOn 1 (F x) (Gy x) univ := fun x ↦
    PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad.2 (hFy_glob x)
  have hprox : ∀ x y : E, upperProxMap univ (2 : ℝ) F x y = w x y := fun x y ↦ by
    have hex := existsUnique_isMaxOn_upperMoreauObj (univ_nonempty (α := E)) isClosed_univ
      convex_univ (hFy x) (by norm_num : (1 : ℝ) < 2) y
    refine upperProxMap_eq_of_isMaxOn hex (mem_univ _) ?_
    rw [isMaxOn_upperMoreauObj_univ_iff (hFy_glob x) (by norm_num : (1 : ℝ) ≤ 2) y (w x y)]
    simp only [Gy, w, smul_add, smul_sub, smul_smul]; module
  have hFx : ∀ x v : E, HasFDerivAt (fun x' : E ↦ F x' v) (innerSL ℝ (Gx x v)) x := fun x v ↦ by
    have hlin : HasFDerivAt (fun x' : E ↦ ⟪v, x'⟫_ℝ) (innerSL ℝ v) x := (innerSL ℝ v).hasFDerivAt
    have hfun : (fun x' : E ↦ ⟪v, x'⟫_ℝ) = (fun x' : E ↦ ⟪x', v⟫_ℝ) :=
      funext fun x' ↦ real_inner_comm x' v
    rw [hfun] at hlin
    simpa only [F, Gx, sub_zero] using hlin.sub_const ((1 / 2 : ℝ) * ‖v‖ ^ 2)
  have hfd := hasFDerivAt_upperMoreauEnvelope_withLp (C := univ) (Ly := 1) (p := 2)
    (F := F) (Gx := Gx) (Gy := Gy) (univ_nonempty (α := E)) isClosed_univ convex_univ hFy
    (by norm_num) (fun v _ ↦ continuous_id.sub continuous_const) hFx (WithLp.toLp 2 (x₀, y₀))
    continuous_snd.continuousAt
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  refine ⟨hprox, ?_, v, hv, ?_⟩
  · simpa only [WithLp.ofLp_toLp, Gx, hprox] using hasGradientAt_iff_hasFDerivAt_innerSL.2 hfd
  · rw [hprox v 0]
    simpa [w] using hv

/-- Positive constrained witness on `Metric.closedBall (0 : E) 1`: for `F x v = ⟪x, v⟫_ℝ`
(`Ly = 0`, `p = 1`) at `x = 0`, `upperProxMap` equals `TauCeti.projClosedBall 0 1 y`. -/
theorem upperMoreau_closedBall_witness [CompleteSpace E] [Nontrivial E] (y : E) :
    let F : E → E → ℝ := fun x v ↦ ⟪x, v⟫_ℝ
    (∃! w : E, w ∈ closedBall (0 : E) 1 ∧ IsMaxOn (upperMoreauObj 1 F 0 y) (closedBall 0 1) w) ∧
    upperProxMap (closedBall (0 : E) 1) 1 F 0 y = TauCeti.projClosedBall 0 1 y ∧
    (∃ v : E, v ∉ closedBall (0 : E) 1) := by
  let F : E → E → ℝ := fun x v ↦ ⟪x, v⟫_ℝ; let Gy : E → E → E := fun x _ ↦ x
  have hF0 : PaperLib.Optimization.IsLipschitzGradOn 0 (F 0) (Gy 0) (closedBall 0 1) := by
    refine PaperLib.Optimization.isLipschitzGradOn_iff.2 ⟨le_rfl, fun v _ ↦ ?_,
      fun _ _ _ _ ↦ by simp [Gy]⟩
    have h0 : F 0 = fun _ ↦ (0 : ℝ) := by funext u; simp [F]
    rw [h0]; simpa [Gy] using hasFDerivAt_const (0 : ℝ) v
  have hex := existsUnique_isMaxOn_upperMoreauObj ⟨0, mem_closedBall_self zero_le_one⟩
    isClosed_closedBall (convex_closedBall (0 : E) 1) hF0 zero_lt_one y
  have hproj_mem := TauCeti.mem_closedBall_projClosedBall (c := (0 : E)) zero_le_one y
  have hproj_max : IsMaxOn (upperMoreauObj 1 F 0 y) (closedBall 0 1)
      (TauCeti.projClosedBall 0 1 y) :=
    ((isMaxOn_upperMoreauObj_iff_variational (C := closedBall (0 : E) 1) (Ly := 0) (p := 1)
      (F := F) (Gy := Gy) (convex_closedBall 0 1) hF0 zero_le_one y _).2 ⟨hproj_mem, fun v hv ↦ by
        simpa only [Gy, zero_sub, one_smul, neg_sub] using
          TauCeti.inner_sub_projClosedBall_nonpos (0 : E) 1 y hv⟩).2
  obtain ⟨u, hu⟩ := exists_ne (0 : E)
  refine ⟨hex, upperProxMap_eq_of_isMaxOn hex hproj_mem hproj_max, (2 / ‖u‖) • u, ?_⟩
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
    div_mul_cancel₀ _ (norm_ne_zero_iff.2 hu)]
  norm_num

/-- **Negative sharpness witness (`p < Ly`)**: on any nontrivial real inner product space `E`,
for `F x v = ‖v‖ ^ 2` (`Ly = 2`), choosing `p = 1 < 2` makes `upperMoreauObj 1 F x y` unbounded
above on `Set.univ`. -/
theorem not_bddAbove_upperMoreauObj_of_lt [Nontrivial E] (x y : E) :
    let F : E → E → ℝ := fun _ v ↦ ‖v‖ ^ 2
    TauCeti.HasLipschitzGrad 2 (F x) (fun v ↦ (2 : ℝ) • v) ∧
    ¬ BddAbove ((upperMoreauObj 1 F x y) '' univ) := by
  let F : E → E → ℝ := fun _ v ↦ ‖v‖ ^ 2
  refine ⟨?_, ?_⟩
  · refine ⟨by norm_num, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
    · have h := hasFDerivAt_half_mul_norm_sub_sq 2 (0 : E) v
      have hfun : (fun u : E ↦ (2 / 2 : ℝ) * ‖u - 0‖ ^ 2) = F x := by funext u; simp [F]
      rw [hfun] at h; simpa only [sub_zero] using h
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  · intro ⟨M, hM⟩
    obtain ⟨u, hu⟩ := exists_ne (0 : E)
    have hun : 0 < ‖u‖ := norm_pos_iff.2 hu
    let e : E := (‖u‖)⁻¹ • u
    have he : ‖e‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hun.le), inv_mul_cancel₀ hun.ne']
    obtain ⟨t, ht⟩ := exists_nat_gt (max 0 (2 * (|M| + ‖y‖ + ‖y‖ ^ 2 + 1)))
    have ht_ge : 2 * (|M| + ‖y‖ + ‖y‖ ^ 2 + 1) < (t : ℝ) := lt_of_le_of_lt (le_max_right _ _) ht
    have ht_pos : (0 : ℝ) < t := lt_of_le_of_lt (le_max_left _ _) ht
    set v : E := (t : ℝ) • e
    have hv_norm : ‖v‖ = t := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le, he, mul_one]
    have hle : upperMoreauObj 1 F x y v ≤ M := hM ⟨v, mem_univ v, rfl⟩
    have htri : ‖v - y‖ ≤ (t : ℝ) + ‖y‖ := (norm_sub_le v y).trans (by rw [hv_norm])
    have htri_sq : ‖v - y‖ ^ 2 ≤ ((t : ℝ) + ‖y‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    rw [upperMoreauObj_def] at hle; simp only [F, hv_norm] at hle
    have hM_le : M ≤ |M| := le_abs_self M
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by linarith [abs_nonneg M, norm_nonneg y, sq_nonneg ‖y‖]
    nlinarith [sq_nonneg ((t : ℝ) - 2 * ‖y‖), abs_nonneg M, norm_nonneg y]

/-- **Exact boundary sharpness witness (`p = L_g`)**: on any nontrivial real inner product space
`E`, for `F x v = (p / 2) * ‖v‖ ^ 2` with `0 ≤ p`, `F x` has exact `p`-Lipschitz gradient
`v ↦ p • v`, the inner objective satisfies
`upperMoreauObj p F x y v = p * ⟪y, v⟫_ℝ - (p / 2) * ‖y‖ ^ 2`, which vanishes identically at
`y = 0` (destroying uniqueness of maximizers on `Set.univ`), and whenever `0 < p` and `y ≠ 0` is
unbounded above on `Set.univ` along `v = t • y`. -/
theorem upperMoreauObj_boundary_sharpness [Nontrivial E] {p : ℝ} (hp : 0 ≤ p) (x y : E) :
    let F : E → E → ℝ := fun _ v ↦ (p / 2) * ‖v‖ ^ 2
    TauCeti.HasLipschitzGrad p (F x) (fun v ↦ p • v) ∧
    (∀ v : E, upperMoreauObj p F x y v = p * ⟪y, v⟫_ℝ - (p / 2) * ‖y‖ ^ 2) ∧
    (∀ v : E, upperMoreauObj p F x 0 v = 0) ∧
    (¬ ∃! w : E, w ∈ univ ∧ IsMaxOn (upperMoreauObj p F x 0) univ w) ∧
    (0 < p → y ≠ 0 → ¬ BddAbove ((upperMoreauObj p F x y) '' univ)) := by
  let F : E → E → ℝ := fun _ v ↦ (p / 2) * ‖v‖ ^ 2
  have hlin : ∀ z v : E,
      upperMoreauObj p F x z v = p * ⟪z, v⟫_ℝ - (p / 2) * ‖z‖ ^ 2 := fun z v ↦ by
    rw [upperMoreauObj_def, norm_sub_sq_real, real_inner_comm v z]
    simp only [F]
    ring
  have hzero : ∀ v : E, upperMoreauObj p F x 0 v = 0 := fun v ↦ by simp [hlin]
  refine ⟨?_, hlin y, hzero, ?_, ?_⟩
  · refine ⟨hp, fun v ↦ ?_, fun v₁ v₂ ↦ ?_⟩
    · simpa [F, sub_zero] using hasFDerivAt_half_mul_norm_sub_sq p (0 : E) v
    · rw [← smul_sub, norm_smul, Real.norm_of_nonneg hp]
  · rintro ⟨w, _, huniq⟩
    obtain ⟨u₁, u₂, hne⟩ := exists_pair_ne E
    have h1 : u₁ = w := huniq u₁ ⟨mem_univ _, fun v _ ↦ by
      change upperMoreauObj p F x 0 v ≤ upperMoreauObj p F x 0 u₁
      rw [hzero v, hzero u₁]⟩
    have h2 : u₂ = w := huniq u₂ ⟨mem_univ _, fun v _ ↦ by
      change upperMoreauObj p F x 0 v ≤ upperMoreauObj p F x 0 u₂
      rw [hzero v, hzero u₂]⟩
    exact hne (h1.trans h2.symm)
  · intro hp_pos hy ⟨M, hM⟩
    have hyn : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hy)
    have hpy : 0 < p * ‖y‖ ^ 2 := mul_pos hp_pos hyn
    set t : ℝ := (M + (p / 2) * ‖y‖ ^ 2 + 1) / (p * ‖y‖ ^ 2)
    have hle : upperMoreauObj p F x y (t • y) ≤ M := hM ⟨t • y, mem_univ _, rfl⟩
    rw [hlin y (t • y), real_inner_smul_right, real_inner_self_eq_norm_sq] at hle
    have hmul : p * (t * ‖y‖ ^ 2) = t * (p * ‖y‖ ^ 2) := by ring
    rw [hmul, div_mul_cancel₀ _ hpy.ne'] at hle
    linarith

end Witnesses

end Optimization

end
