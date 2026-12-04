/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Minimax.DanskinEnvelope
public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Smoothness of Strongly Concave Minimax Envelopes and Damped Projected Ascent

Constrained strongly concave minimax envelopes (`minimaxEnvelope`) and unique maximizer selections
(`minimaxArgmax`) in Hilbert spaces, Lin–Jin–Jordan `L * (1 + L / τ)`-Lipschitz gradient
smoothness (both under joint `WithLp 2` smoothness and under separate slice Lipschitz bounds),
squared positive-part penalty calculus (`posPartSq`), and one-step contraction bounds for damped
adaptive projected gradient ascent (`projectedAscentStep`) with fixed or moving maximizers.

## Main declarations

* `Optimization.minimaxEnvelope`, `Optimization.minimaxEnvelope_def`,
  `Optimization.le_minimaxEnvelope_of_mem`, `Optimization.minimaxEnvelope_eq_of_isMaxOn`:
  constrained minimax value function `x ↦ sSup ((F x) '' C)` and evaluation API.
* `Optimization.minimaxArgmax`, `Optimization.minimaxArgmax_def`,
  `Optimization.minimaxArgmax_of_not`, `Optimization.minimaxArgmax_mem_of_existsUnique`,
  `Optimization.isMaxOn_minimaxArgmax_of_existsUnique`, `Optimization.minimaxArgmax_eq_of_isMaxOn`,
  `Optimization.minimaxEnvelope_eq_apply_minimaxArgmax`,
  `Optimization.existsUnique_isMaxOn_minimax`, `Optimization.minimaxArgmax_mem`,
  `Optimization.isMaxOn_minimaxArgmax`: unique maximizer map and choice-free equations.
* `Optimization.le_of_strongConcaveOn_hasLipschitzGrad_on`: `τ ≤ L` whenever `C` contains two
  distinct points.
* `Optimization.norm_minimaxArgmax_sub_le`: `(Lxy / τ)`-Lipschitz stability of `minimaxArgmax`.
* `Optimization.hasFDerivAt_minimaxEnvelope_of_bounds`,
  `Optimization.hasLipschitzGrad_minimaxEnvelope_of_bounds`: slice-bound envelope differentiability
  and `(Lxx + Lxy * Lyx / τ)`-Lipschitz gradient smoothness.
* `Optimization.hasFDerivAt_minimaxEnvelope`, `Optimization.hasGradientAt_minimaxEnvelope`,
  `Optimization.hasLipschitzGrad_minimaxEnvelope`: Lin–Jin–Jordan `L * (1 + L / τ)`-smoothness
  of the strongly concave minimax envelope under joint `WithLp 2 (X × Y)` smoothness.
* `Optimization.posPartSq`, `Optimization.posPartSq_def`, `Optimization.posPartSq_nonneg`,
  `Optimization.posPartSq_of_nonpos`, `Optimization.posPartSq_of_nonneg`,
  `Optimization.posPartSq_zero`, `Optimization.hasDerivAt_posPartSq`,
  `Optimization.hasFDerivAt_posPartSq_comp`, `Optimization.hasFDerivAt_posPartSq_comp_innerSL`,
  `Optimization.hasGradientAt_posPartSq_comp`: squared positive-part penalty calculus.
* `Optimization.projectedAscentStep`, `Optimization.projectedAscentStep_def`,
  `Optimization.projectedAscentStep_mem`, `Optimization.projectedAscentStep_eq_self_iff`,
  `Optimization.projectedAscentStep_criticality_tfae`: projected ascent step and stationarity.
* `Optimization.stronglyConcave_dampedProjectedAscent_step_le`,
  `Optimization.stronglyConcave_dampedProjectedAscent_step_le_of_le`,
  `Optimization.stronglyConcave_dampedProjectedAscent_moving_le`: one-step contraction for damped
  adaptive projected ascent with fixed and moving maximizers.
* `Optimization.minimax_bilinear_quad_witness`,
  `Optimization.not_minimax_hasLipschitzGrad_L_witness`: concrete constrained positive witness and
  sharpness counterexample showing `L` fails as a global envelope smoothness constant.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Private `WithLp 2` calculus and norm helpers -/

section Helpers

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

private lemma norm_withLp_sub_zero_left {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] (x : X) (v₁ v₂ : Y) :
    ‖WithLp.toLp 2 (x, v₁) - WithLp.toLp 2 (x, v₂)‖ = ‖v₁ - v₂‖ := by
  have hsq : ‖WithLp.toLp 2 (x, v₁) - WithLp.toLp 2 (x, v₂)‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
    simpa [sub_self] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, v₁) - WithLp.toLp 2 (x, v₂))
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma norm_withLp_sub_zero_right {X Y : Type*} [NormedAddCommGroup X]
    [NormedAddCommGroup Y] (x₁ x₂ : X) (v : Y) :
    ‖WithLp.toLp 2 (x₁, v) - WithLp.toLp 2 (x₂, v)‖ = ‖x₁ - x₂‖ := by
  have hsq : ‖WithLp.toLp 2 (x₁, v) - WithLp.toLp 2 (x₂, v)‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
    simpa [sub_self] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x₁, v) - WithLp.toLp 2 (x₂, v))
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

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

end Helpers

/-! ### Constrained minimax envelope and argmax API -/

section MinimaxDefs

variable {X Y : Type*}

/-- The constrained minimax envelope `x ↦ sSup ((F x) '' C)`. -/
def minimaxEnvelope (C : Set Y) (F : X → Y → ℝ) (x : X) : ℝ :=
  sSup ((F x) '' C)

/-- Definitional unfolding of `Optimization.minimaxEnvelope`. -/
theorem minimaxEnvelope_def (C : Set Y) (F : X → Y → ℝ) (x : X) :
    minimaxEnvelope C F x = sSup ((F x) '' C) := rfl

/-- Pointwise lower bound for `minimaxEnvelope` whenever the image is bounded above. -/
theorem le_minimaxEnvelope_of_mem {C : Set Y} {F : X → Y → ℝ} {x : X} {v : Y}
    (hbdd : BddAbove ((F x) '' C)) (hv : v ∈ C) :
    F x v ≤ minimaxEnvelope C F x :=
  le_csSup hbdd ⟨v, hv, rfl⟩

/-- At any maximizer `w ∈ C` of `F x` over `C`, `minimaxEnvelope C F x = F x w`. -/
theorem minimaxEnvelope_eq_of_isMaxOn {C : Set Y} {F : X → Y → ℝ} {x : X} {w : Y}
    (hw : w ∈ C) (hmax : IsMaxOn (F x) C w) :
    minimaxEnvelope C F x = F x w :=
  sSup_image_eq_of_isMaxOn hw hmax

/-- The constrained minimax maximizer selection: returns the unique `w ∈ C` maximizing `F x` on
`C` when one exists uniquely, and defaults to `0` otherwise. -/
def minimaxArgmax [Zero Y] (C : Set Y) (F : X → Y → ℝ) (x : X) : Y :=
  @dite Y (∃! w, w ∈ C ∧ IsMaxOn (F x) C w) (Classical.propDecidable _)
    (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0)

/-- Definitional unfolding of `Optimization.minimaxArgmax`. -/
theorem minimaxArgmax_def [Zero Y] (C : Set Y) (F : X → Y → ℝ) (x : X) :
    minimaxArgmax C F x =
      @dite Y (∃! w, w ∈ C ∧ IsMaxOn (F x) C w) (Classical.propDecidable _)
        (fun h ↦ Classical.choose h.exists) (fun _ ↦ 0) := rfl

/-- When no unique maximizer exists on `C`, `minimaxArgmax C F x` defaults to `0`. -/
theorem minimaxArgmax_of_not [Zero Y] {C : Set Y} {F : X → Y → ℝ} {x : X}
    (h : ¬ ∃! w, w ∈ C ∧ IsMaxOn (F x) C w) : minimaxArgmax C F x = 0 := by
  rw [minimaxArgmax_def, dite_eq_right h]

/-- When a unique maximizer exists on `C`, `minimaxArgmax C F x ∈ C`. -/
theorem minimaxArgmax_mem_of_existsUnique [Zero Y] {C : Set Y} {F : X → Y → ℝ} {x : X}
    (h : ∃! w, w ∈ C ∧ IsMaxOn (F x) C w) : minimaxArgmax C F x ∈ C := by
  rw [minimaxArgmax_def, dite_eq_left h]
  exact (Classical.choose_spec h.exists).1

/-- When a unique maximizer exists on `C`, `minimaxArgmax C F x` maximizes `F x` over `C`. -/
theorem isMaxOn_minimaxArgmax_of_existsUnique [Zero Y] {C : Set Y} {F : X → Y → ℝ} {x : X}
    (h : ∃! w, w ∈ C ∧ IsMaxOn (F x) C w) :
    IsMaxOn (F x) C (minimaxArgmax C F x) := by
  rw [minimaxArgmax_def, dite_eq_left h]
  exact (Classical.choose_spec h.exists).2

/-- Uniqueness equation: if a unique maximizer exists on `C` and `w ∈ C` maximizes `F x` on `C`,
then `minimaxArgmax C F x = w`. -/
theorem minimaxArgmax_eq_of_isMaxOn [Zero Y] {C : Set Y} {F : X → Y → ℝ} {x : X} {w : Y}
    (h : ∃! u, u ∈ C ∧ IsMaxOn (F x) C u) (hw : w ∈ C) (hmax : IsMaxOn (F x) C w) :
    minimaxArgmax C F x = w :=
  h.unique ⟨minimaxArgmax_mem_of_existsUnique h, isMaxOn_minimaxArgmax_of_existsUnique h⟩
    ⟨hw, hmax⟩

/-- Evaluation identity relating `minimaxEnvelope` and `minimaxArgmax`. -/
theorem minimaxEnvelope_eq_apply_minimaxArgmax [Zero Y] {C : Set Y} {F : X → Y → ℝ} {x : X}
    (h : ∃! w, w ∈ C ∧ IsMaxOn (F x) C w) :
    minimaxEnvelope C F x = F x (minimaxArgmax C F x) :=
  minimaxEnvelope_eq_of_isMaxOn (minimaxArgmax_mem_of_existsUnique h)
    (isMaxOn_minimaxArgmax_of_existsUnique h)

end MinimaxDefs

/-! ### Well-posedness, argmax Lipschitz stability, and Lin–Jin–Jordan envelope smoothness -/

section WellPosedness

variable {X Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Strong concavity parameter `τ` cannot exceed the gradient Lipschitz constant `L` on any set
`C` containing at least two distinct points. -/
theorem le_of_strongConcaveOn_hasLipschitzGrad_on {C : Set Y} {τ L : ℝ} {f : Y → ℝ} {g : Y → Y}
    (hconc : StrongConcaveOn C τ f) (hsmooth : PaperLib.Optimization.IsLipschitzGradOn L f g C)
    (hpts : ∃ y₁ ∈ C, ∃ y₂ ∈ C, y₁ ≠ y₂) : τ ≤ L := by
  obtain ⟨y₁, hy₁, y₂, hy₂, hne⟩ := hpts
  have ham := mul_norm_sub_sq_le_neg_inner_sub_of_strongConcaveOn hconc hy₁ hy₂
    (hsmooth.hasFDerivAt hy₁) (hsmooth.hasFDerivAt hy₂)
  have hcs : -⟪g y₂ - g y₁, y₂ - y₁⟫_ℝ ≤ L * ‖y₂ - y₁‖ ^ 2 := by
    rw [← inner_neg_left, neg_sub]
    have h1 := real_inner_le_norm (g y₁ - g y₂) (y₂ - y₁)
    have h2 := hsmooth.lipschitz hy₁ hy₂
    rw [norm_sub_rev y₁ y₂] at h2
    nlinarith [norm_nonneg (y₂ - y₁)]
  have hpos : 0 < ‖y₂ - y₁‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hne.symm))
  exact le_of_mul_le_mul_right (ham.trans hcs) hpos

variable [CompleteSpace Y]

/-- Existence and uniqueness of a maximizer of `F x` on a nonempty closed convex set `C` when
`F x` is `τ`-strongly concave (`0 < τ`) and Fréchet differentiable on `C`. -/
theorem existsUnique_isMaxOn_minimax {C : Set Y} {τ : ℝ} {F : X → Y → ℝ} {Gy : X → Y → Y} {x : X}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ)
    (hF : StrongConcaveOn C τ (F x))
    (hFy : ∀ v ∈ C, HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v) :
    ∃! w, w ∈ C ∧ IsMaxOn (F x) C w :=
  existsUnique_isMaxOn_of_strongConcaveOn hCne hCclosed
    (fun v hv ↦ (hFy v hv).continuousAt.continuousWithinAt) hF hτ

/-- Under strong concavity (`0 < τ`) and differentiability on nonempty closed convex `C`,
`minimaxArgmax C F x ∈ C`. -/
theorem minimaxArgmax_mem {C : Set Y} {τ : ℝ} {F : X → Y → ℝ} {Gy : X → Y → Y} {x : X}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ)
    (hF : StrongConcaveOn C τ (F x))
    (hFy : ∀ v ∈ C, HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v) :
    minimaxArgmax C F x ∈ C :=
  minimaxArgmax_mem_of_existsUnique (existsUnique_isMaxOn_minimax hCne hCclosed hτ hF hFy)

/-- Under strong concavity (`0 < τ`) and differentiability on nonempty closed convex `C`,
`minimaxArgmax C F x` maximizes `F x` on `C`. -/
theorem isMaxOn_minimaxArgmax {C : Set Y} {τ : ℝ} {F : X → Y → ℝ} {Gy : X → Y → Y} {x : X}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ)
    (hF : StrongConcaveOn C τ (F x))
    (hFy : ∀ v ∈ C, HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v) :
    IsMaxOn (F x) C (minimaxArgmax C F x) :=
  isMaxOn_minimaxArgmax_of_existsUnique (existsUnique_isMaxOn_minimax hCne hCclosed hτ hF hFy)

end WellPosedness

section ArgmaxLipschitz

variable {X Y : Type*} [SeminormedAddCommGroup X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Lipschitz stability of the constrained minimax argmax**: if `F x₁` and `F x₂` are
`τ`-strongly concave (`0 < τ`) and differentiable on nonempty closed convex `C`, and
`‖Gy x₁ v - Gy x₂ v‖ ≤ Lxy * ‖x₁ - x₂‖` on `C`, then
`‖minimaxArgmax C F x₁ - minimaxArgmax C F x₂‖ ≤ (Lxy / τ) * ‖x₁ - x₂‖`. -/
theorem norm_minimaxArgmax_sub_le {C : Set Y} {τ Lxy : ℝ} {F : X → Y → ℝ} {Gy : X → Y → Y}
    {x₁ x₂ : X} (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ)
    (hF₁ : StrongConcaveOn C τ (F x₁)) (hF₂ : StrongConcaveOn C τ (F x₂))
    (hFy₁ : ∀ v ∈ C, HasFDerivAt (F x₁) (innerSL ℝ (Gy x₁ v)) v)
    (hFy₂ : ∀ v ∈ C, HasFDerivAt (F x₂) (innerSL ℝ (Gy x₂ v)) v)
    (hLxy : ∀ v ∈ C, ‖Gy x₁ v - Gy x₂ v‖ ≤ Lxy * ‖x₁ - x₂‖) :
    ‖minimaxArgmax C F x₁ - minimaxArgmax C F x₂‖ ≤ (Lxy / τ) * ‖x₁ - x₂‖ := by
  set w₁ : Y := minimaxArgmax C F x₁
  set w₂ : Y := minimaxArgmax C F x₂
  have hw₁ : w₁ ∈ C := minimaxArgmax_mem hCne hCclosed hτ hF₁ hFy₁
  have hw₂ : w₂ ∈ C := minimaxArgmax_mem hCne hCclosed hτ hF₂ hFy₂
  have hmax₁ : IsMaxOn (F x₁) C w₁ := isMaxOn_minimaxArgmax hCne hCclosed hτ hF₁ hFy₁
  have hmax₂ : IsMaxOn (F x₂) C w₂ := isMaxOn_minimaxArgmax hCne hCclosed hτ hF₂ hFy₂
  have hstab := norm_sub_le_of_isMaxOn_strongConcaveOn hτ hF₁ hw₁ hw₂ hmax₁ hmax₂
    (hFy₁ w₁ hw₁) (hFy₁ w₂ hw₂) (hFy₂ w₂ hw₂)
  have hdiv : ‖Gy x₁ w₂ - Gy x₂ w₂‖ / τ ≤ (Lxy * ‖x₁ - x₂‖) / τ :=
    div_le_div_of_nonneg_right (hLxy w₂ hw₂) hτ.le
  rw [div_mul_eq_mul_div]
  exact hstab.trans hdiv

end ArgmaxLipschitz

section EnvelopeBounds

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Danskin envelope differentiability under slice Lipschitz bounds**: without requiring
differentiability of `F` outside `C`, `minimaxEnvelope C F` is Fréchet differentiable at every `x₀`
with derivative `innerSL ℝ (Gx x₀ (minimaxArgmax C F x₀))`. -/
theorem hasFDerivAt_minimaxEnvelope_of_bounds {C : Set Y} {τ Lxx Lxy Lyx : ℝ}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ)
    (hLxx0 : 0 ≤ Lxx) (hLxy0 : 0 ≤ Lxy) (hLyx0 : 0 ≤ Lyx)
    (hconc : ∀ x, StrongConcaveOn C τ (F x))
    (hFx : ∀ x, ∀ v ∈ C, HasFDerivAt (fun x' ↦ F x' v) (innerSL ℝ (Gx x v)) x)
    (hFy : ∀ x, ∀ v ∈ C, HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v)
    (hLxx : ∀ x₁ x₂, ∀ v ∈ C, ‖Gx x₁ v - Gx x₂ v‖ ≤ Lxx * ‖x₁ - x₂‖)
    (hLxy : ∀ x, ∀ v₁ ∈ C, ∀ v₂ ∈ C, ‖Gx x v₁ - Gx x v₂‖ ≤ Lxy * ‖v₁ - v₂‖)
    (hLyx : ∀ x₁ x₂, ∀ v ∈ C, ‖Gy x₁ v - Gy x₂ v‖ ≤ Lyx * ‖x₁ - x₂‖) (x₀ : X) :
    HasFDerivAt (minimaxEnvelope C F) (innerSL ℝ (Gx x₀ (minimaxArgmax C F x₀))) x₀ := by
  let u : X → Y := minimaxArgmax C F
  have hu_mem : ∀ x, u x ∈ C := fun x ↦
    minimaxArgmax_mem hCne hCclosed hτ (hconc x) (hFy x)
  have hu_max : ∀ x, IsMaxOn (F x) C (u x) := fun x ↦
    isMaxOn_minimaxArgmax hCne hCclosed hτ (hconc x) (hFy x)
  have heq_env : minimaxEnvelope C F = fun x ↦ F x (u x) := funext fun x ↦
    minimaxEnvelope_eq_of_isMaxOn (hu_mem x) (hu_max x)
  rw [heq_env]
  set K : ℝ := Lxx + Lxy * Lyx / τ
  have hK0 : 0 ≤ K := by positivity
  have hu_lip : ∀ x, ‖u x - u x₀‖ ≤ (Lyx / τ) * ‖x - x₀‖ := fun x ↦
    norm_minimaxArgmax_sub_le hCne hCclosed hτ (hconc x) (hconc x₀) (hFy x) (hFy x₀)
      (hLyx x x₀)
  have hquad : ∀ x : X,
      ‖F x (u x) - F x₀ (u x₀) - innerSL ℝ (Gx x₀ (u x₀)) (x - x₀)‖ ≤ K * ‖x - x₀‖ ^ 2 := by
    intro x
    let r : ℝ := ‖x - x₀‖
    have hxball : x ∈ closedBall x₀ r := mem_closedBall_iff_norm.2 le_rfl
    have hx₀ball : x₀ ∈ closedBall x₀ r := mem_closedBall_self (norm_nonneg _)
    have hmvt₀ : |F x (u x₀) - F x₀ (u x₀) - innerSL ℝ (Gx x₀ (u x₀)) (x - x₀)| ≤
        Lxx * ‖x - x₀‖ ^ 2 := by
      let ψ₀ : X → ℝ := fun w ↦ F w (u x₀) - innerSL ℝ (Gx x₀ (u x₀)) w
      have hψ₀ : ∀ z ∈ closedBall x₀ r,
          HasFDerivWithinAt ψ₀ (innerSL ℝ (Gx z (u x₀) - Gx x₀ (u x₀))) (closedBall x₀ r) z :=
        fun z _ ↦ by
          have hd := (hFx z (u x₀) (hu_mem x₀)).sub (innerSL ℝ (Gx x₀ (u x₀))).hasFDerivAt
          rw [← map_sub (innerSL ℝ)] at hd
          exact hd.hasFDerivWithinAt
      have hbd₀ : ∀ z ∈ closedBall x₀ r, ‖innerSL ℝ (Gx z (u x₀) - Gx x₀ (u x₀))‖ ≤ Lxx * r :=
        fun z hz ↦ by
          rw [innerSL_apply_norm]
          exact (hLxx z x₀ (u x₀) (hu_mem x₀)).trans
            (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) hLxx0)
      have hres := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (hs := convex_closedBall x₀ r) hψ₀ hbd₀ hx₀ball hxball
      have hdiff : ψ₀ x - ψ₀ x₀ = F x (u x₀) - F x₀ (u x₀) - innerSL ℝ (Gx x₀ (u x₀)) (x - x₀) := by
        simp only [ψ₀, map_sub]; ring
      rw [hdiff, Real.norm_eq_abs] at hres
      simpa [r, sq, mul_assoc] using hres
    have hmvt₁ : |F x (u x) - F x₀ (u x) - innerSL ℝ (Gx x₀ (u x₀)) (x - x₀)| ≤
        K * ‖x - x₀‖ ^ 2 := by
      let ψ₁ : X → ℝ := fun w ↦ F w (u x) - innerSL ℝ (Gx x₀ (u x₀)) w
      have hψ₁ : ∀ z ∈ closedBall x₀ r,
          HasFDerivWithinAt ψ₁ (innerSL ℝ (Gx z (u x) - Gx x₀ (u x₀))) (closedBall x₀ r) z :=
        fun z _ ↦ by
          have hd := (hFx z (u x) (hu_mem x)).sub (innerSL ℝ (Gx x₀ (u x₀))).hasFDerivAt
          rw [← map_sub (innerSL ℝ)] at hd
          exact hd.hasFDerivWithinAt
      have hbd₁ : ∀ z ∈ closedBall x₀ r, ‖innerSL ℝ (Gx z (u x) - Gx x₀ (u x₀))‖ ≤ K * r :=
        fun z hz ↦ by
          rw [innerSL_apply_norm]
          have htri : ‖Gx z (u x) - Gx x₀ (u x₀)‖ ≤
              ‖Gx z (u x) - Gx x₀ (u x)‖ + ‖Gx x₀ (u x) - Gx x₀ (u x₀)‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
          have h1 : ‖Gx z (u x) - Gx x₀ (u x)‖ ≤ Lxx * r :=
            (hLxx z x₀ (u x) (hu_mem x)).trans
              (mul_le_mul_of_nonneg_left (mem_closedBall_iff_norm.1 hz) hLxx0)
          have h2 : ‖Gx x₀ (u x) - Gx x₀ (u x₀)‖ ≤ Lxy * (Lyx / τ * r) :=
            (hLxy x₀ (u x) (hu_mem x) (u x₀) (hu_mem x₀)).trans
              (mul_le_mul_of_nonneg_left (hu_lip x) hLxy0)
          calc ‖Gx z (u x) - Gx x₀ (u x₀)‖
              ≤ Lxx * r + Lxy * (Lyx / τ * r) := htri.trans (add_le_add h1 h2)
            _ = K * r := by simp only [K]; ring
      have hres := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (hs := convex_closedBall x₀ r) hψ₁ hbd₁ hx₀ball hxball
      have hdiff : ψ₁ x - ψ₁ x₀ = F x (u x) - F x₀ (u x) - innerSL ℝ (Gx x₀ (u x₀)) (x - x₀) := by
        simp only [ψ₁, map_sub]; ring
      rw [hdiff, Real.norm_eq_abs] at hres
      simpa [r, sq, mul_assoc] using hres
    have hlow : -(K * ‖x - x₀‖ ^ 2) ≤
        F x (u x) - F x₀ (u x₀) - innerSL ℝ (Gx x₀ (u x₀)) (x - x₀) := by
      have hle : F x (u x₀) ≤ F x (u x) := hu_max x (hu_mem x₀)
      have hKxx : Lxx * ‖x - x₀‖ ^ 2 ≤ K * ‖x - x₀‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (by simp only [K]; linarith [show 0 ≤ Lxy * Lyx / τ by positivity])
          (sq_nonneg _)
      linarith [(abs_le.1 hmvt₀).1]
    have hupp : F x (u x) - F x₀ (u x₀) - innerSL ℝ (Gx x₀ (u x₀)) (x - x₀) ≤
        K * ‖x - x₀‖ ^ 2 := by
      have hle : F x₀ (u x) ≤ F x₀ (u x₀) := hu_max x₀ (hu_mem x)
      linarith [(abs_le.1 hmvt₁).2]
    rw [Real.norm_eq_abs]
    exact abs_le.2 ⟨hlow, hupp⟩
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.ball_mem_nhds x₀ (div_pos hε (by positivity : 0 < K + 1))] with x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  have h1 : K * ‖x - x₀‖ ≤ ε := by
    have hlt : K * ‖x - x₀‖ ≤ (K + 1) * (ε / (K + 1)) :=
      mul_le_mul (by linarith) hx.le (norm_nonneg _) (by positivity)
    rwa [mul_div_cancel₀ _ (by positivity : K + 1 ≠ 0)] at hlt
  calc ‖F x (u x) - F x₀ (u x₀) - innerSL ℝ (Gx x₀ (u x₀)) (x - x₀)‖
      ≤ K * ‖x - x₀‖ ^ 2 := hquad x
    _ = (K * ‖x - x₀‖) * ‖x - x₀‖ := by ring
    _ ≤ ε * ‖x - x₀‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)

/-- **Lin–Jin–Jordan envelope smoothness under slice bounds**: under separate Lipschitz bounds
`Lxx`, `Lxy`, `Lyx` on `C` and uniform `τ`-strong concavity (`0 < τ`), `minimaxEnvelope C F` has
`(Lxx + Lxy * Lyx / τ)`-Lipschitz gradient `x ↦ Gx x (minimaxArgmax C F x)`. -/
theorem hasLipschitzGrad_minimaxEnvelope_of_bounds {C : Set Y} {τ Lxx Lxy Lyx : ℝ}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ)
    (hLxx0 : 0 ≤ Lxx) (hLxy0 : 0 ≤ Lxy) (hLyx0 : 0 ≤ Lyx)
    (hconc : ∀ x, StrongConcaveOn C τ (F x))
    (hFx : ∀ x, ∀ v ∈ C, HasFDerivAt (fun x' ↦ F x' v) (innerSL ℝ (Gx x v)) x)
    (hFy : ∀ x, ∀ v ∈ C, HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v)
    (hLxx : ∀ x₁ x₂, ∀ v ∈ C, ‖Gx x₁ v - Gx x₂ v‖ ≤ Lxx * ‖x₁ - x₂‖)
    (hLxy : ∀ x, ∀ v₁ ∈ C, ∀ v₂ ∈ C, ‖Gx x v₁ - Gx x v₂‖ ≤ Lxy * ‖v₁ - v₂‖)
    (hLyx : ∀ x₁ x₂, ∀ v ∈ C, ‖Gy x₁ v - Gy x₂ v‖ ≤ Lyx * ‖x₁ - x₂‖) :
    TauCeti.HasLipschitzGrad (Lxx + Lxy * Lyx / τ)
      (minimaxEnvelope C F) (fun x ↦ Gx x (minimaxArgmax C F x)) := by
  refine ⟨by positivity,
    fun x ↦ hasFDerivAt_minimaxEnvelope_of_bounds hCne hCclosed hτ hLxx0 hLxy0 hLyx0
      hconc hFx hFy hLxx hLxy hLyx x,
    fun x₁ x₂ ↦ ?_⟩
  set w₁ : Y := minimaxArgmax C F x₁
  set w₂ : Y := minimaxArgmax C F x₂
  have hw₁ : w₁ ∈ C := minimaxArgmax_mem hCne hCclosed hτ (hconc x₁) (hFy x₁)
  have hw₂ : w₂ ∈ C := minimaxArgmax_mem hCne hCclosed hτ (hconc x₂) (hFy x₂)
  have hw_lip : ‖w₁ - w₂‖ ≤ (Lyx / τ) * ‖x₁ - x₂‖ :=
    norm_minimaxArgmax_sub_le hCne hCclosed hτ (hconc x₁) (hconc x₂) (hFy x₁) (hFy x₂)
      (hLyx x₁ x₂)
  have h1 : ‖Gx x₁ w₁ - Gx x₂ w₁‖ ≤ Lxx * ‖x₁ - x₂‖ := hLxx x₁ x₂ w₁ hw₁
  have h2 : ‖Gx x₂ w₁ - Gx x₂ w₂‖ ≤ Lxy * (Lyx / τ * ‖x₁ - x₂‖) :=
    (hLxy x₂ w₁ hw₁ w₂ hw₂).trans (mul_le_mul_of_nonneg_left hw_lip hLxy0)
  calc ‖Gx x₁ w₁ - Gx x₂ w₂‖
      ≤ ‖Gx x₁ w₁ - Gx x₂ w₁‖ + ‖Gx x₂ w₁ - Gx x₂ w₂‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ Lxx * ‖x₁ - x₂‖ + Lxy * (Lyx / τ * ‖x₁ - x₂‖) := add_le_add h1 h2
    _ = (Lxx + Lxy * Lyx / τ) * ‖x₁ - x₂‖ := by ring

end EnvelopeBounds

section JointEnvelope

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
variable [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

private lemma argmax_continuousAt_of_withLp {C : Set Y} {τ L : ℝ}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ)
    (hconc : ∀ x, StrongConcaveOn C τ (F x))
    (hF : TauCeti.HasLipschitzGrad L
      (fun z : WithLp 2 (X × Y) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2))) :
    Continuous (minimaxArgmax C F) := by
  have hL_nn : 0 ≤ L := hF.nonneg
  have hFy : ∀ x, ∀ v ∈ C, HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v := fun x v _ ↦
    hasFDerivAt_snd_slice_of_withLp x v (hF.hasFDerivAt (WithLp.toLp 2 (x, v)))
  have hLyx : ∀ x₁ x₂, ∀ v ∈ C, ‖Gy x₁ v - Gy x₂ v‖ ≤ L * ‖x₁ - x₂‖ := fun x₁ x₂ v _ ↦ by
    have h := (norm_withLp_snd_le _).trans (hF.lipschitz (WithLp.toLp 2 (x₁, v))
      (WithLp.toLp 2 (x₂, v)))
    rwa [norm_withLp_sub_zero_right] at h
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (L / τ)) fun x₁ x₂ ↦ ?_).continuous
  simp only [dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hL_nn hτ.le)]
  exact norm_minimaxArgmax_sub_le hCne hCclosed hτ (hconc x₁) (hconc x₂) (hFy x₁) (hFy x₂)
    (hLyx x₁ x₂)

omit [CompleteSpace Y] in
private lemma continuous_gx_of_withLp {L : ℝ} {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (hF : TauCeti.HasLipschitzGrad L
      (fun z : WithLp 2 (X × Y) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2))) :
    Continuous (fun q : X × Y ↦ Gx q.1 q.2) :=
  ((continuous_fst.comp (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).continuous).comp
    hF.continuous_grad).comp (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.continuous

/-- **Danskin envelope differentiability (`HasFDerivAt` form, Lin–Jin–Jordan Lemma 4.3)**:
when `F` has `L`-Lipschitz joint gradient `(Gx, Gy)` on `WithLp 2 (X × Y)` and `F x` is
`τ`-strongly concave on nonempty closed convex `C` (`0 < τ`), `minimaxEnvelope C F` has Fréchet
derivative `innerSL ℝ (Gx x (minimaxArgmax C F x))` at every `x : X`. -/
theorem hasFDerivAt_minimaxEnvelope {C : Set Y} {τ L : ℝ}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ)
    (hconc : ∀ x, StrongConcaveOn C τ (F x))
    (hF : TauCeti.HasLipschitzGrad L
      (fun z : WithLp 2 (X × Y) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2)))
    (x : X) :
    HasFDerivAt (minimaxEnvelope C F) (innerSL ℝ (Gx x (minimaxArgmax C F x))) x := by
  have hFy : ∀ x' v, HasFDerivAt (F x') (innerSL ℝ (Gy x' v)) v := fun x' v ↦
    hasFDerivAt_snd_slice_of_withLp x' v (hF.hasFDerivAt (WithLp.toLp 2 (x', v)))
  have hFx : ∀ q : X × Y, HasFDerivAt (fun x' ↦ F x' q.2) (innerSL ℝ (Gx q.1 q.2)) q.1 :=
    fun q ↦ hasFDerivAt_fst_slice_of_withLp q.1 q.2 (hF.hasFDerivAt (WithLp.toLp 2 (q.1, q.2)))
  have hu_cont : Continuous (minimaxArgmax C F) :=
    argmax_continuousAt_of_withLp hCne hCclosed hτ hconc hF
  have hGx_cont : Continuous (fun q : X × Y ↦ Gx q.1 q.2) := continuous_gx_of_withLp hF
  rw [show minimaxEnvelope C F = fun x' ↦ sSup ((F x') '' C) from
    funext fun x' ↦ minimaxEnvelope_def C F x']
  exact hasFDerivAt_sSup_innerSL_of_isMaxOn
    (u := minimaxArgmax C F) (gx := Gx)
    (Eventually.of_forall fun x' ↦
      ⟨minimaxArgmax_mem hCne hCclosed hτ (hconc x') (fun v _ ↦ hFy x' v),
        isMaxOn_minimaxArgmax hCne hCclosed hτ (hconc x') (fun v _ ↦ hFy x' v)⟩)
    hu_cont.continuousAt (Eventually.of_forall hFx) hGx_cont.continuousAt

/-- **Danskin envelope gradient (`HasGradientAt` form, Lin–Jin–Jordan Lemma 4.3)** on complete
Hilbert `X`. -/
theorem hasGradientAt_minimaxEnvelope [CompleteSpace X] {C : Set Y} {τ L : ℝ}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ)
    (hconc : ∀ x, StrongConcaveOn C τ (F x))
    (hF : TauCeti.HasLipschitzGrad L
      (fun z : WithLp 2 (X × Y) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2)))
    (x : X) :
    HasGradientAt (minimaxEnvelope C F) (Gx x (minimaxArgmax C F x)) x := by
  have hFy : ∀ x' v, HasFDerivAt (F x') (innerSL ℝ (Gy x' v)) v := fun x' v ↦
    hasFDerivAt_snd_slice_of_withLp x' v (hF.hasFDerivAt (WithLp.toLp 2 (x', v)))
  have hFx : ∀ q : X × Y, HasGradientAt (fun x' ↦ F x' q.2) (Gx q.1 q.2) q.1 := fun q ↦
    hasGradientAt_iff_hasFDerivAt_innerSL.2
      (hasFDerivAt_fst_slice_of_withLp q.1 q.2 (hF.hasFDerivAt (WithLp.toLp 2 (q.1, q.2))))
  have hu_cont : Continuous (minimaxArgmax C F) :=
    argmax_continuousAt_of_withLp hCne hCclosed hτ hconc hF
  have hGx_cont : Continuous (fun q : X × Y ↦ Gx q.1 q.2) := continuous_gx_of_withLp hF
  rw [show minimaxEnvelope C F = fun x' ↦ sSup ((F x') '' C) from
    funext fun x' ↦ minimaxEnvelope_def C F x']
  exact hasGradientAt_sSup_of_isMaxOn
    (u := minimaxArgmax C F) (gx := Gx)
    (Eventually.of_forall fun x' ↦
      ⟨minimaxArgmax_mem hCne hCclosed hτ (hconc x') (fun v _ ↦ hFy x' v),
        isMaxOn_minimaxArgmax hCne hCclosed hτ (hconc x') (fun v _ ↦ hFy x' v)⟩)
    hu_cont.continuousAt (Eventually.of_forall hFx) hGx_cont.continuousAt

/-- **Lin–Jin–Jordan Lemma 4.3 (smoothness of strongly concave minimax envelopes)**: when `F` has
`L`-Lipschitz joint gradient `(Gx, Gy)` on `WithLp 2 (X × Y)` and `F x` is `τ`-strongly concave on
nonempty closed convex `C` (`0 < τ`), `minimaxEnvelope C F` has `(L * (1 + L / τ))`-Lipschitz
gradient `x ↦ Gx x (minimaxArgmax C F x)`. -/
theorem hasLipschitzGrad_minimaxEnvelope {C : Set Y} {τ L : ℝ}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ)
    (hconc : ∀ x, StrongConcaveOn C τ (F x))
    (hF : TauCeti.HasLipschitzGrad L
      (fun z : WithLp 2 (X × Y) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2))) :
    TauCeti.HasLipschitzGrad (L * (1 + L / τ))
      (minimaxEnvelope C F) (fun x ↦ Gx x (minimaxArgmax C F x)) := by
  have hL_nn : 0 ≤ L := hF.nonneg
  have hFy : ∀ x, ∀ v ∈ C, HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v := fun x v _ ↦
    hasFDerivAt_snd_slice_of_withLp x v (hF.hasFDerivAt (WithLp.toLp 2 (x, v)))
  have hLyx : ∀ x₁ x₂, ∀ v ∈ C, ‖Gy x₁ v - Gy x₂ v‖ ≤ L * ‖x₁ - x₂‖ := fun x₁ x₂ v _ ↦ by
    have h := (norm_withLp_snd_le _).trans
      (hF.lipschitz (WithLp.toLp 2 (x₁, v)) (WithLp.toLp 2 (x₂, v)))
    rwa [norm_withLp_sub_zero_right] at h
  have hLxx : ∀ x₁ x₂ (v : Y), ‖Gx x₁ v - Gx x₂ v‖ ≤ L * ‖x₁ - x₂‖ := fun x₁ x₂ v ↦ by
    have h := (norm_withLp_fst_le _).trans
      (hF.lipschitz (WithLp.toLp 2 (x₁, v)) (WithLp.toLp 2 (x₂, v)))
    rwa [norm_withLp_sub_zero_right] at h
  have hLxy : ∀ (x : X) (v₁ v₂ : Y), ‖Gx x v₁ - Gx x v₂‖ ≤ L * ‖v₁ - v₂‖ := fun x v₁ v₂ ↦ by
    have h := (norm_withLp_fst_le _).trans
      (hF.lipschitz (WithLp.toLp 2 (x, v₁)) (WithLp.toLp 2 (x, v₂)))
    rwa [norm_withLp_sub_zero_left] at h
  refine ⟨by positivity,
    fun x ↦ hasFDerivAt_minimaxEnvelope hCne hCclosed hτ hconc hF x,
    fun x₁ x₂ ↦ ?_⟩
  set w₁ : Y := minimaxArgmax C F x₁
  set w₂ : Y := minimaxArgmax C F x₂
  have hw_lip : ‖w₁ - w₂‖ ≤ (L / τ) * ‖x₁ - x₂‖ :=
    norm_minimaxArgmax_sub_le hCne hCclosed hτ (hconc x₁) (hconc x₂) (hFy x₁) (hFy x₂)
      (hLyx x₁ x₂)
  calc ‖Gx x₁ w₁ - Gx x₂ w₂‖
      ≤ ‖Gx x₁ w₁ - Gx x₂ w₁‖ + ‖Gx x₂ w₁ - Gx x₂ w₂‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ L * ‖x₁ - x₂‖ + L * ‖w₁ - w₂‖ := add_le_add (hLxx x₁ x₂ w₁) (hLxy x₂ w₁ w₂)
    _ ≤ L * ‖x₁ - x₂‖ + L * ((L / τ) * ‖x₁ - x₂‖) :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hw_lip hL_nn)
    _ = L * (1 + L / τ) * ‖x₁ - x₂‖ := by ring

end JointEnvelope

/-! ### Squared positive-part penalty calculus -/

section PosPartSq

/-- Squared positive part `(max t 0) ^ 2` for smooth inequality penalties. -/
def posPartSq (t : ℝ) : ℝ := (max t 0) ^ 2

/-- Definitional unfolding of `Optimization.posPartSq`. -/
theorem posPartSq_def (t : ℝ) : posPartSq t = (max t 0) ^ 2 := rfl

/-- `posPartSq` is everywhere nonnegative. -/
@[simp]
theorem posPartSq_nonneg (t : ℝ) : 0 ≤ posPartSq t := sq_nonneg _

/-- For `t ≤ 0`, `posPartSq t = 0`. -/
@[simp, grind =]
theorem posPartSq_of_nonpos {t : ℝ} (ht : t ≤ 0) : posPartSq t = 0 := by
  simp [posPartSq_def, max_eq_right ht]

/-- For `0 ≤ t`, `posPartSq t = t ^ 2`. -/
@[simp, grind =]
theorem posPartSq_of_nonneg {t : ℝ} (ht : 0 ≤ t) : posPartSq t = t ^ 2 := by
  simp [posPartSq_def, max_eq_left ht]

/-- At `0`, `posPartSq 0 = 0`. -/
@[grind =]
theorem posPartSq_zero : posPartSq 0 = 0 := posPartSq_of_nonpos le_rfl

/-- Exact derivative of `posPartSq` everywhere on `ℝ`: `HasDerivAt posPartSq (2 * max t 0) t`. -/
theorem hasDerivAt_posPartSq (t : ℝ) : HasDerivAt posPartSq (2 * max t 0) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hconst : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (2 * max t 0) t := by
      simpa [max_eq_right ht.le] using hasDerivAt_const t (0 : ℝ)
    refine hconst.congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs
    exact posPartSq_of_nonpos hs.le
  · rw [hasDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.2 fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hc] with s hs
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs
    simp only [posPartSq_zero, max_self, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    have hsq : posPartSq s ≤ s ^ 2 := by
      by_cases hs0 : 0 ≤ s
      · rw [posPartSq_of_nonneg hs0]
      · rw [posPartSq_of_nonpos (le_of_not_ge hs0)]; exact sq_nonneg s
    rw [abs_of_nonneg (posPartSq_nonneg s)]
    have h1 : s ^ 2 = |s| * |s| := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg s]
  · have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * max t 0) t := by
      simpa [max_eq_left ht.le] using hasDerivAt_pow 2 t
    refine hpow.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds ht] with s hs
    exact posPartSq_of_nonneg hs.le

/-- Chain rule for `y ↦ posPartSq (f y)` with Fréchet derivative `df`. -/
theorem hasFDerivAt_posPartSq_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {df : E →L[ℝ] ℝ} {x : E} (hf : HasFDerivAt f df x) :
    HasFDerivAt (fun y ↦ posPartSq (f y)) ((2 * max (f x) 0) • df) x :=
  (hasDerivAt_posPartSq (f x)).comp_hasFDerivAt x hf

/-- `innerSL` chain rule for `y ↦ posPartSq (f y)`. -/
theorem hasFDerivAt_posPartSq_comp_innerSL {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {f : E → ℝ} {gf : E → E} {x : E}
    (hf : HasFDerivAt f (innerSL ℝ (gf x)) x) :
    HasFDerivAt (fun y ↦ posPartSq (f y)) (innerSL ℝ ((2 * max (f x) 0) • gf x)) x := by
  refine (hasFDerivAt_posPartSq_comp hf).congr_fderiv ?_
  ext v
  simp

/-- Hilbert-space gradient chain rule for `y ↦ posPartSq (f y)`. -/
theorem hasGradientAt_posPartSq_comp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {gf : E → E} {x : E}
    (hf : HasGradientAt f (gf x) x) :
    HasGradientAt (fun y ↦ posPartSq (f y)) ((2 * max (f x) 0) • gf x) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.2
    (hasFDerivAt_posPartSq_comp_innerSL (hasGradientAt_iff_hasFDerivAt_innerSL.1 hf))

end PosPartSq

/-! ### Projected ascent step and damped adaptive projected ascent contraction -/

section ProjectedAscent

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Projected gradient ascent step `metricProj C (y + η • g)` onto `C`. -/
def projectedAscentStep (C : Set Y) (η : ℝ) (y g : Y) : Y :=
  metricProj C (y + η • g)

/-- Definitional unfolding of `Optimization.projectedAscentStep`. -/
theorem projectedAscentStep_def (C : Set Y) (η : ℝ) (y g : Y) :
    projectedAscentStep C η y g = metricProj C (y + η • g) := rfl

/-- On any nonempty closed convex `C`, `projectedAscentStep C η y g ∈ C`. -/
theorem projectedAscentStep_mem {C : Set Y} (hCne : C.Nonempty) (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) (η : ℝ) (y g : Y) :
    projectedAscentStep C η y g ∈ C :=
  metricProj_mem hCne hCclosed hCconv _

/-- Fixed-point variational characterization of `projectedAscentStep` for `0 < η`:
`projectedAscentStep C η y g = y ↔ ∀ v ∈ C, ⟪g, v - y⟫_ℝ ≤ 0`. -/
theorem projectedAscentStep_eq_self_iff {C : Set Y} (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) {y : Y} (hy : y ∈ C) {η : ℝ} (hη : 0 < η) (g : Y) :
    projectedAscentStep C η y g = y ↔ ∀ v ∈ C, ⟪g, v - y⟫_ℝ ≤ 0 := by
  have htfae := criticality_tfae hCclosed hCconv hy (-(η • g))
  have h12 := htfae.out 1 2
  rw [sub_neg_eq_add, ← projectedAscentStep_def] at h12
  refine h12.trans ?_
  refine forall₂_congr fun v _ ↦ ?_
  rw [inner_neg_left, real_inner_smul_left, neg_nonneg]
  exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hη, fun h ↦ mul_nonpos_of_nonneg_of_nonpos hη.le h⟩

/-- Four-way criticality equivalence (`List.TFAE`) linking `projectedAscentStep C η y g = y`,
variational optimality, normal-cone inclusion `g ∈ normalCone C y`, and vanishing projected
gradient `projectedGradient C (-g) y = 0` for `0 < η`. -/
theorem projectedAscentStep_criticality_tfae {C : Set Y} (hCclosed : IsClosed C)
    (hCconv : Convex ℝ C) {y : Y} (hy : y ∈ C) {η : ℝ} (hη : 0 < η) (g : Y) :
    List.TFAE
      [ projectedAscentStep C η y g = y,
        ∀ v ∈ C, ⟪g, v - y⟫_ℝ ≤ 0,
        g ∈ normalCone C y,
        projectedGradient C (-g) y = 0 ] := by
  have htfae := criticality_tfae hCclosed hCconv hy (-g)
  tfae_have 1 ↔ 2 := projectedAscentStep_eq_self_iff hCclosed hCconv hy hη g
  tfae_have 2 ↔ 3 := by
    have h23 := htfae.out 2 3
    rw [neg_neg] at h23
    refine (forall₂_congr fun v _ ↦ ?_).trans h23
    rw [inner_neg_left, neg_nonneg]
  tfae_have 3 ↔ 4 := by
    have h34 := htfae.out 3 4
    rwa [neg_neg] at h34
  tfae_finish

omit [CompleteSpace Y] in
private lemma inner_le_div_add_mul_sq {u v : Y} {γ : ℝ} (hγ : 0 < γ) :
    ⟪u, v⟫_ℝ ≤ (1 / γ) * ‖u‖ ^ 2 + (γ / 4) * ‖v‖ ^ 2 := by
  have hcs : ⟪u, v⟫_ℝ ≤ ‖u‖ * ‖v‖ := real_inner_le_norm u v
  have hmul : 0 ≤ (2 * ‖u‖ - γ * ‖v‖) ^ 2 := sq_nonneg _
  have h4 : 0 ≤ γ := hγ.le
  have hdiv : 4 * γ * ⟪u, v⟫_ℝ ≤ 4 * ‖u‖ ^ 2 + γ ^ 2 * ‖v‖ ^ 2 := by nlinarith
  have hγne : γ ≠ 0 := hγ.ne'
  calc ⟪u, v⟫_ℝ
      = (4 * γ * ⟪u, v⟫_ℝ) / (4 * γ) := by field_simp
    _ ≤ (4 * ‖u‖ ^ 2 + γ ^ 2 * ‖v‖ ^ 2) / (4 * γ) :=
          div_le_div_of_nonneg_right hdiv (by positivity)
    _ = (1 / γ) * ‖u‖ ^ 2 + (γ / 4) * ‖v‖ ^ 2 := by field_simp

/-- **One-step contraction for damped adaptive projected ascent** on a nonempty closed convex set
`C`: for `τ`-strongly concave (`0 < τ`) and `L`-smooth `f` on `C` with maximizer `uMax ∈ C`, any
`p ∈ C`, damped update `pNext := (1 - a) • p + a • metricProj C (p + (η * s) • z)` (`0 < a ≤ 1`,
`0 < η`, `0 < c_l ≤ s ≤ c_u`, `η * c_u * (L / 2 + τ / 4) ≤ 1 / 4`) satisfies
`‖pNext - uMax‖ ^ 2 ≤ -(1 / (2 * a)) * ‖p - pNext‖ ^ 2 + (4 * a * η * c_u / τ) * ‖gf p - z‖ ^ 2 +
  (1 - τ * a * η * c_l / 2) * ‖uMax - p‖ ^ 2`. -/
theorem stronglyConcave_dampedProjectedAscent_step_le {C : Set Y} {τ L η s c_l c_u a : ℝ}
    {f : Y → ℝ} {gf : Y → Y} {uMax p z : Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ)
    (hconc : StrongConcaveOn C τ f) (hsmooth : PaperLib.Optimization.IsLipschitzGradOn L f gf C)
    (huMax : uMax ∈ C) (hmax : IsMaxOn f C uMax) (hp : p ∈ C)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hη : 0 < η) (hcl0 : 0 < c_l) (hcls : c_l ≤ s) (hscu : s ≤ c_u)
    (hstep : η * c_u * (L / 2 + τ / 4) ≤ 1 / 4) :
    let pHat := projectedAscentStep C (η * s) p z
    let pNext := (1 - a) • p + a • pHat
    ‖pNext - uMax‖ ^ 2 ≤
      -(1 / (2 * a)) * ‖p - pNext‖ ^ 2 + (4 * a * η * c_u / τ) * ‖gf p - z‖ ^ 2 +
        (1 - τ * a * η * c_l / 2) * ‖uMax - p‖ ^ 2 := by
  intro pHat pNext
  have hCconv : Convex ℝ C := hconc.1
  have hpHat : pHat ∈ C := projectedAscentStep_mem hCne hCclosed hCconv (η * s) p z
  have hs0 : 0 < s := hcl0.trans_le hcls
  have hηs : 0 < η * s := mul_pos hη hs0
  have hcu0 : 0 < c_u := hs0.trans_le hscu
  have hvi : ⟪(p + (η * s) • z) - pHat, uMax - pHat⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero hCne hCclosed hCconv (p + (η * s) • z) huMax
  have hvi' : ⟪pHat - p, pHat - uMax⟫_ℝ ≤ (η * s) * ⟪z, pHat - uMax⟫_ℝ := by
    have hr1 : (p + (η * s) • z) - pHat = -(pHat - p) + (η * s) • z := by abel
    have hr2 : uMax - pHat = -(pHat - uMax) := by abel
    rw [hr1, hr2, inner_add_left, inner_neg_left, inner_neg_right, neg_neg,
      inner_neg_right, real_inner_smul_left] at hvi
    linarith
  have hsmooth_neg : f p - f pHat + ⟪gf p, pHat - p⟫_ℝ ≤ (L / 2) * ‖pHat - p‖ ^ 2 := by
    have h := hsmooth.neg.apply_le_add_inner_add_div_norm_sq hCconv hp hpHat
    simp only [Pi.neg_apply, inner_neg_left] at h
    linarith
  have hsc_uMax : f uMax ≤ f p + ⟪gf p, uMax - p⟫_ℝ - (τ / 2) * ‖uMax - p‖ ^ 2 :=
    le_add_inner_sub_half_of_strongConcaveOn hconc hp huMax (hsmooth.hasFDerivAt hp)
  have hgf_bound : ⟪gf p, pHat - uMax⟫_ℝ ≤
      (L / 2) * ‖pHat - p‖ ^ 2 - (τ / 2) * ‖uMax - p‖ ^ 2 := by
    have hadd : ⟪gf p, pHat - uMax⟫_ℝ = ⟪gf p, pHat - p⟫_ℝ - ⟪gf p, uMax - p⟫_ℝ := by
      rw [← inner_sub_right]
      congr 1
      abel
    have hfmax : f pHat ≤ f uMax := hmax hpHat
    linarith
  have herr_split : ⟪z - gf p, pHat - uMax⟫_ℝ =
      ⟪z - gf p, pHat - p⟫_ℝ + ⟪z - gf p, p - uMax⟫_ℝ := by
    rw [← inner_add_right]
    congr 1
    abel
  have hyoung1 : ⟪z - gf p, pHat - p⟫_ℝ ≤
      (1 / τ) * ‖gf p - z‖ ^ 2 + (τ / 4) * ‖pHat - p‖ ^ 2 := by
    simpa only [norm_sub_rev z (gf p)] using inner_le_div_add_mul_sq (u := z - gf p)
      (v := pHat - p) hτ
  have hyoung2 : ⟪z - gf p, p - uMax⟫_ℝ ≤
      (1 / τ) * ‖gf p - z‖ ^ 2 + (τ / 4) * ‖uMax - p‖ ^ 2 := by
    simpa only [norm_sub_rev z (gf p), norm_sub_rev p uMax] using
      inner_le_div_add_mul_sq (u := z - gf p) (v := p - uMax) hτ
  have hz_bound : ⟪z, pHat - uMax⟫_ℝ ≤
      (L / 2 + τ / 4) * ‖pHat - p‖ ^ 2 + (2 / τ) * ‖gf p - z‖ ^ 2 -
        (τ / 4) * ‖uMax - p‖ ^ 2 := by
    have hz_eq : ⟪z, pHat - uMax⟫_ℝ = ⟪gf p, pHat - uMax⟫_ℝ + ⟪z - gf p, pHat - uMax⟫_ℝ := by
      rw [← inner_add_left]
      congr 1
      abel
    have hsum : ⟪z, pHat - uMax⟫_ℝ ≤
        (L / 2) * ‖pHat - p‖ ^ 2 - (τ / 2) * ‖uMax - p‖ ^ 2 +
          ((1 / τ) * ‖gf p - z‖ ^ 2 + (τ / 4) * ‖pHat - p‖ ^ 2) +
          ((1 / τ) * ‖gf p - z‖ ^ 2 + (τ / 4) * ‖uMax - p‖ ^ 2) := by linarith
    refine hsum.trans_eq (by ring)
  have hexp : ‖pNext - uMax‖ ^ 2 - ‖p - uMax‖ ^ 2 =
      2 * a * ⟪pHat - p, pHat - uMax⟫_ℝ - a * (2 - a) * ‖pHat - p‖ ^ 2 := by
    have hpNext_sub : pNext - uMax = (pHat - uMax) - (1 - a) • (pHat - p) := by
      simp only [pNext, sub_smul, one_smul, smul_sub]
      abel
    have hp_sub : p - uMax = (pHat - uMax) - (pHat - p) := by abel
    have h1 : ‖pNext - uMax‖ ^ 2 =
        ‖pHat - uMax‖ ^ 2 - 2 * (1 - a) * ⟪pHat - uMax, pHat - p⟫_ℝ +
          (1 - a) ^ 2 * ‖pHat - p‖ ^ 2 := by
      rw [hpNext_sub, norm_sub_sq_real, real_inner_smul_right, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.2 ha1), mul_pow]
      ring
    have h2 : ‖p - uMax‖ ^ 2 =
        ‖pHat - uMax‖ ^ 2 - 2 * ⟪pHat - uMax, pHat - p⟫_ℝ + ‖pHat - p‖ ^ 2 := by
      rw [hp_sub, norm_sub_sq_real]
    rw [h1, h2, real_inner_comm (pHat - p) (pHat - uMax)]
    ring
  have h2a : 2 * a * ⟪pHat - p, pHat - uMax⟫_ℝ ≤
      (2 * a * (η * s) * (L / 2 + τ / 4)) * ‖pHat - p‖ ^ 2 +
        (2 * a * (η * s) * (2 / τ)) * ‖gf p - z‖ ^ 2 -
        (2 * a * (η * s) * (τ / 4)) * ‖uMax - p‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hvi' (by positivity : 0 ≤ 2 * a)
    have h2 := mul_le_mul_of_nonneg_left hz_bound (by positivity : 0 ≤ 2 * a * (η * s))
    have h3 : 2 * a * ⟪pHat - p, pHat - uMax⟫_ℝ ≤
        2 * a * (η * s) * ((L / 2 + τ / 4) * ‖pHat - p‖ ^ 2 + (2 / τ) * ‖gf p - z‖ ^ 2 -
          (τ / 4) * ‖uMax - p‖ ^ 2) := by linarith
    refine h3.trans_eq (by ring)
  have hpNext_diff : p - pNext = (-a) • (pHat - p) := by
    simp only [pNext, sub_smul, one_smul, neg_smul, smul_sub]
    abel
  have hnorm_pNext : ‖p - pNext‖ ^ 2 = a ^ 2 * ‖pHat - p‖ ^ 2 := by
    rw [hpNext_diff, norm_smul, norm_neg, Real.norm_of_nonneg ha0.le, mul_pow]
  have hstep_s : 2 * a * (η * s) * (L / 2 + τ / 4) ≤ a / 2 := by
    have hlt : 0 ≤ L / 2 + τ / 4 := by linarith [hsmooth.nonneg]
    have hs1 : η * s * (L / 2 + τ / 4) ≤ η * c_u * (L / 2 + τ / 4) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hscu hη.le) hlt
    have hs2 : η * s * (L / 2 + τ / 4) ≤ 1 / 4 := hs1.trans hstep
    calc 2 * a * (η * s) * (L / 2 + τ / 4)
        = (2 * a) * (η * s * (L / 2 + τ / 4)) := by ring
      _ ≤ (2 * a) * (1 / 4) := mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = a / 2 := by ring
  have hquad_p : (2 * a * (η * s) * (L / 2 + τ / 4)) * ‖pHat - p‖ ^ 2 -
      (a * (2 - a)) * ‖pHat - p‖ ^ 2 ≤ -(1 / (2 * a)) * ‖p - pNext‖ ^ 2 := by
    have hc1 : 2 * a * (η * s) * (L / 2 + τ / 4) - a * (2 - a) ≤ -(a / 2) := by
      nlinarith
    have hc2 : (2 * a * (η * s) * (L / 2 + τ / 4) - a * (2 - a)) * ‖pHat - p‖ ^ 2 ≤
        -(a / 2) * ‖pHat - p‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hc1 (sq_nonneg _)
    have hane : a ≠ 0 := ha0.ne'
    have heq_a : -(a / 2) * ‖pHat - p‖ ^ 2 = -(1 / (2 * a)) * (a ^ 2 * ‖pHat - p‖ ^ 2) := by
      field_simp
    rw [sub_mul] at hc2
    rwa [hnorm_pNext, ← heq_a]
  have herr_cu : (2 * a * (η * s) * (2 / τ)) * ‖gf p - z‖ ^ 2 ≤
      (4 * a * η * c_u / τ) * ‖gf p - z‖ ^ 2 := by
    have hcoef : 2 * a * (η * s) * (2 / τ) ≤ 4 * a * η * c_u / τ := by
      have h1 : 4 * a * η * s / τ ≤ 4 * a * η * c_u / τ :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hscu (by positivity)) hτ.le
      calc 2 * a * (η * s) * (2 / τ)
          = 4 * a * η * s / τ := by ring
        _ ≤ 4 * a * η * c_u / τ := h1
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hcl_u : -(2 * a * (η * s) * (τ / 4)) * ‖uMax - p‖ ^ 2 ≤
      -(τ * a * η * c_l / 2) * ‖uMax - p‖ ^ 2 := by
    have hcoef : τ * a * η * c_l / 2 ≤ 2 * a * (η * s) * (τ / 4) := by
      have h1 : τ * a * η * c_l / 2 ≤ τ * a * η * s / 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcls (by positivity)) two_pos.le
      linarith
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have hnorm_u : ‖p - uMax‖ ^ 2 = ‖uMax - p‖ ^ 2 := by rw [norm_sub_rev]
  have htarget_u : (1 - τ * a * η * c_l / 2) * ‖uMax - p‖ ^ 2 =
      ‖uMax - p‖ ^ 2 - (τ * a * η * c_l / 2) * ‖uMax - p‖ ^ 2 := by ring
  linarith

/-- Corollary of `stronglyConcave_dampedProjectedAscent_step_le` under the standard step-size
condition `τ ≤ L` and `η ≤ 1 / (3 * c_u * L)`. -/
theorem stronglyConcave_dampedProjectedAscent_step_le_of_le
    {C : Set Y} {τ L η s c_l c_u a : ℝ} {f : Y → ℝ} {gf : Y → Y} {uMax p z : Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ) (hτL : τ ≤ L)
    (hconc : StrongConcaveOn C τ f) (hsmooth : PaperLib.Optimization.IsLipschitzGradOn L f gf C)
    (huMax : uMax ∈ C) (hmax : IsMaxOn f C uMax) (hp : p ∈ C)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hη : 0 < η) (hcl0 : 0 < c_l) (hcls : c_l ≤ s) (hscu : s ≤ c_u)
    (hη_le : η ≤ 1 / (3 * c_u * L)) :
    let pHat := projectedAscentStep C (η * s) p z
    let pNext := (1 - a) • p + a • pHat
    ‖pNext - uMax‖ ^ 2 ≤
      -(1 / (2 * a)) * ‖p - pNext‖ ^ 2 + (4 * a * η * c_u / τ) * ‖gf p - z‖ ^ 2 +
        (1 - τ * a * η * c_l / 2) * ‖uMax - p‖ ^ 2 := by
  have hL : 0 < L := hτ.trans_le hτL
  have hcu : 0 < c_u := hcl0.trans_le (hcls.trans hscu)
  have hstep : η * c_u * (L / 2 + τ / 4) ≤ 1 / 4 := by
    have h1 : η * c_u * (L / 2 + τ / 4) ≤ (1 / (3 * c_u * L)) * c_u * (3 * L / 4) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right hη_le hcu.le) (by linarith)
        (by positivity) (by positivity)
    have hcune : c_u ≠ 0 := hcu.ne'
    have hLne : L ≠ 0 := hL.ne'
    have heq : (1 / (3 * c_u * L)) * c_u * (3 * L / 4) = 1 / 4 := by field_simp
    exact h1.trans_eq heq
  exact stronglyConcave_dampedProjectedAscent_step_le hCne hCclosed hτ hconc hsmooth huMax hmax
    hp ha0 ha1 hη hcl0 hcls hscu hstep

/-- **Moving-maximizer contraction for damped adaptive projected ascent**: for an arbitrary target
`uNext : Y`, applying `(1 + θ)` Young's inequality with `θ = τ * a * η * c_l / 4` (under
`τ * a * η * c_l ≤ 4`) yields
`‖pNext - uNext‖ ^ 2 ≤ -(1 / (2 * a)) * ‖p - pNext‖ ^ 2 + (8 * a * η * c_u / τ) * ‖gf p - z‖ ^ 2 +
  (1 - τ * a * η * c_l / 4) * ‖uMax - p‖ ^ 2 + (1 + 4 / (τ * a * η * c_l)) * ‖uNext - uMax‖ ^ 2`.
-/
theorem stronglyConcave_dampedProjectedAscent_moving_le
    {C : Set Y} {τ L η s c_l c_u a : ℝ} {f : Y → ℝ} {gf : Y → Y} {uMax uNext p z : Y}
    (hCne : C.Nonempty) (hCclosed : IsClosed C) (hτ : 0 < τ)
    (hconc : StrongConcaveOn C τ f) (hsmooth : PaperLib.Optimization.IsLipschitzGradOn L f gf C)
    (huMax : uMax ∈ C) (hmax : IsMaxOn f C uMax) (hp : p ∈ C)
    (ha0 : 0 < a) (ha1 : a ≤ 1) (hη : 0 < η) (hcl0 : 0 < c_l) (hcls : c_l ≤ s) (hscu : s ≤ c_u)
    (hstep : η * c_u * (L / 2 + τ / 4) ≤ 1 / 4) (hsmall : τ * a * η * c_l ≤ 4) :
    let pHat := projectedAscentStep C (η * s) p z
    let pNext := (1 - a) • p + a • pHat
    ‖pNext - uNext‖ ^ 2 ≤
      -(1 / (2 * a)) * ‖p - pNext‖ ^ 2 + (8 * a * η * c_u / τ) * ‖gf p - z‖ ^ 2 +
        (1 - τ * a * η * c_l / 4) * ‖uMax - p‖ ^ 2 +
        (1 + 4 / (τ * a * η * c_l)) * ‖uNext - uMax‖ ^ 2 := by
  intro pHat pNext
  set θ : ℝ := τ * a * η * c_l / 4
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 := by simp only [θ]; linarith
  have hbase := stronglyConcave_dampedProjectedAscent_step_le (z := z) hCne hCclosed hτ hconc
    hsmooth huMax hmax hp ha0 ha1 hη hcl0 hcls hscu hstep
  dsimp only at hbase
  have hyoung : ‖pNext - uNext‖ ^ 2 ≤
      (1 + θ) * ‖pNext - uMax‖ ^ 2 + (1 + 1 / θ) * ‖uNext - uMax‖ ^ 2 := by
    have hsplit : pNext - uNext = (pNext - uMax) + (uMax - uNext) := by abel
    have hexp : ‖pNext - uNext‖ ^ 2 =
        ‖pNext - uMax‖ ^ 2 + 2 * ⟪pNext - uMax, uMax - uNext⟫_ℝ + ‖uNext - uMax‖ ^ 2 := by
      rw [hsplit, norm_add_sq_real, norm_sub_rev uMax uNext]
    have hcs : ⟪pNext - uMax, uMax - uNext⟫_ℝ ≤ ‖pNext - uMax‖ * ‖uNext - uMax‖ := by
      simpa only [norm_sub_rev uMax uNext] using real_inner_le_norm (pNext - uMax) (uMax - uNext)
    have hsq : 0 ≤ (θ * ‖pNext - uMax‖ - ‖uNext - uMax‖) ^ 2 := sq_nonneg _
    have hmul : 2 * θ * (‖pNext - uMax‖ * ‖uNext - uMax‖) ≤
        θ ^ 2 * ‖pNext - uMax‖ ^ 2 + ‖uNext - uMax‖ ^ 2 := by nlinarith
    have hdiv : 2 * ⟪pNext - uMax, uMax - uNext⟫_ℝ ≤
        θ * ‖pNext - uMax‖ ^ 2 + (1 / θ) * ‖uNext - uMax‖ ^ 2 := by
      have h1 : 2 * θ * ⟪pNext - uMax, uMax - uNext⟫_ℝ ≤
          θ ^ 2 * ‖pNext - uMax‖ ^ 2 + ‖uNext - uMax‖ ^ 2 := by nlinarith
      have hθne : θ ≠ 0 := hθ0.ne'
      calc 2 * ⟪pNext - uMax, uMax - uNext⟫_ℝ
          = (2 * θ * ⟪pNext - uMax, uMax - uNext⟫_ℝ) / θ := by field_simp
        _ ≤ (θ ^ 2 * ‖pNext - uMax‖ ^ 2 + ‖uNext - uMax‖ ^ 2) / θ :=
              div_le_div_of_nonneg_right h1 hθ0.le
        _ = θ * ‖pNext - uMax‖ ^ 2 + (1 / θ) * ‖uNext - uMax‖ ^ 2 := by field_simp
    linarith
  have hterm4 : 1 + 1 / θ = 1 + 4 / (τ * a * η * c_l) := by
    simp only [θ]
    field_simp
  rw [hterm4] at hyoung
  change ‖pNext - uMax‖ ^ 2 ≤
    -(1 / (2 * a)) * ‖p - pNext‖ ^ 2 + (4 * a * η * c_u / τ) * ‖gf p - z‖ ^ 2 +
      (1 - τ * a * η * c_l / 2) * ‖uMax - p‖ ^ 2 at hbase
  have hscaled := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ 1 + θ)
  rw [mul_add, mul_add] at hscaled
  have hterm1 : (1 + θ) * (-(1 / (2 * a)) * ‖p - pNext‖ ^ 2) ≤
      -(1 / (2 * a)) * ‖p - pNext‖ ^ 2 := by
    have hnn : 0 ≤ (1 / (2 * a)) * ‖p - pNext‖ ^ 2 := by positivity
    nlinarith
  have hterm2 : (1 + θ) * ((4 * a * η * c_u / τ) * ‖gf p - z‖ ^ 2) ≤
      (8 * a * η * c_u / τ) * ‖gf p - z‖ ^ 2 := by
    have hcu0 : 0 < c_u := hcl0.trans_le (hcls.trans hscu)
    have hnn : 0 ≤ (4 * a * η * c_u / τ) * ‖gf p - z‖ ^ 2 := by positivity
    have h1p : 1 + θ ≤ 2 := by linarith
    have hmul2 := mul_le_mul_of_nonneg_right h1p hnn
    refine hmul2.trans_eq (by ring)
  have hterm3 : (1 + θ) * ((1 - τ * a * η * c_l / 2) * ‖uMax - p‖ ^ 2) ≤
      (1 - θ) * ‖uMax - p‖ ^ 2 := by
    have heq : (1 + θ) * (1 - τ * a * η * c_l / 2) = (1 - θ) - 2 * θ ^ 2 := by
      simp only [θ]; ring
    rw [← mul_assoc, heq]
    nlinarith [sq_nonneg θ, sq_nonneg ‖uMax - p‖]
  linarith

end ProjectedAscent

/-! ### Positive and sharpness witnesses -/

section Witnesses

private lemma hasDerivAt_quad_slice (a b x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ a * y - b * y ^ 2) (a - 2 * b * x) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  have h2 : HasDerivAt (fun y : ℝ ↦ b * y ^ 2) (2 * b * x) x := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using (hasDerivAt_pow 2 x).const_mul b
  exact h1.fun_sub h2

private lemma hasFDerivAt_innerSL_of_hasDerivAt {f : ℝ → ℝ} {d v : ℝ}
    (h : HasDerivAt f d v) : HasFDerivAt f (innerSL ℝ d) v := by
  refine h.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
  simp [smul_eq_mul, mul_comm]

private lemma hasFDerivAt_quad_withLp (b : ℝ) (z : WithLp 2 (ℝ × ℝ)) :
    HasFDerivAt
      (fun q : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp q).1 * (WithLp.ofLp q).2 -
        b * (WithLp.ofLp q).2 ^ 2)
      (innerSL ℝ (WithLp.toLp 2 ((WithLp.ofLp z).2,
        (WithLp.ofLp z).1 - 2 * b * (WithLp.ofLp z).2))) z := by
  let L1 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.fstL 2 ℝ ℝ ℝ
  let L2 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ := WithLp.sndL 2 ℝ ℝ ℝ
  have hmul : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ L1 q * L2 q)
      (L1 z • L2 + L2 z • L1) z :=
    L1.hasFDerivAt.mul L2.hasFDerivAt
  have hsq : HasFDerivAt (fun q : WithLp 2 (ℝ × ℝ) ↦ b * (L2 q) ^ 2)
      ((b * (2 * L2 z)) • L2) z := by
    have hpow := (hasDerivAt_pow 2 (L2 z)).comp_hasFDerivAt z L2.hasFDerivAt
    refine (hpow.const_mul b).congr_fderiv ?_
    ext h
    simp [smul_eq_mul]
    ring
  refine (hmul.sub hsq).congr_fderiv ?_
  ext h
  simp only [sub_apply, add_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
    WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial, L1, L2, WithLp.fstL_apply,
    WithLp.sndL_apply]
  change (WithLp.ofLp z).1 * (WithLp.ofLp h).2 + (WithLp.ofLp z).2 * (WithLp.ofLp h).1 -
      b * (2 * (WithLp.ofLp z).2) * (WithLp.ofLp h).2 =
    (WithLp.ofLp h).1 * (WithLp.ofLp z).2 +
      (WithLp.ofLp h).2 * ((WithLp.ofLp z).1 - 2 * b * (WithLp.ofLp z).2)
  ring

/-- **Positive constrained minimax witness**: on `X = Y = ℝ` and `C = Set.Icc 0 1`, the objective
`F x y = x * y - (1 / 2) * y ^ 2` is `1`-strongly concave in `y` with `2`-Lipschitz joint gradient,
has unique constrained maximizer `minimaxArgmax C F x = max 0 (min 1 x)`, and
`minimaxEnvelope C F` has `(2 * (1 + 2 / 1))`-Lipschitz gradient. -/
theorem minimax_bilinear_quad_witness :
    let C : Set ℝ := Icc 0 1
    let F : ℝ → ℝ → ℝ := fun x y ↦ x * y - (1 / 2 : ℝ) * y ^ 2
    let Gx : ℝ → ℝ → ℝ := fun _ y ↦ y
    (∀ x, minimaxArgmax C F x = max 0 (min 1 x)) ∧
    minimaxArgmax C F (-1) = 0 ∧
    minimaxArgmax C F (1 / 2) = 1 / 2 ∧
    minimaxArgmax C F 2 = 1 ∧
    TauCeti.HasLipschitzGrad (2 * (1 + 2 / 1))
      (minimaxEnvelope C F) (fun x ↦ Gx x (minimaxArgmax C F x)) := by
  intro C F Gx
  let Gy : ℝ → ℝ → ℝ := fun x y ↦ x - y
  have hCne : C.Nonempty := ⟨0, by simp [C]⟩
  have hCclosed : IsClosed C := isClosed_Icc
  have hCconv : Convex ℝ C := convex_Icc 0 1
  have hconc : ∀ x, StrongConcaveOn C 1 (F x) := fun x ↦ by
    rw [strongConcaveOn_iff_convex]
    have heq : (fun y ↦ F x y + 1 / 2 * ‖y‖ ^ 2) = fun y ↦ x * y := by
      funext y; simp only [F, Real.norm_eq_abs, sq_abs]; ring
    rw [heq]
    exact ⟨hCconv, fun u _ v _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hF : TauCeti.HasLipschitzGrad 2
      (fun z : WithLp 2 (ℝ × ℝ) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2)) := by
    refine ⟨by norm_num, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · simpa [F, Gx, Gy] using hasFDerivAt_quad_withLp (1 / 2) z
    · set x₁ := (WithLp.ofLp z₁).1; set y₁ := (WithLp.ofLp z₁).2
      set x₂ := (WithLp.ofLp z₂).1; set y₂ := (WithLp.ofLp z₂).2
      have hsq₁ : ‖WithLp.toLp 2 (Gx x₁ y₁, Gy x₁ y₁) - WithLp.toLp 2 (Gx x₂ y₂, Gy x₂ y₂)‖ ^ 2 =
          (y₁ - y₂) ^ 2 + ((x₁ - x₂) - (y₁ - y₂)) ^ 2 := by
        have hraw := WithLp.prod_norm_sq_eq_of_L2
          (WithLp.toLp 2 (Gx x₁ y₁, Gy x₁ y₁) - WithLp.toLp 2 (Gx x₂ y₂, Gy x₂ y₂))
        simpa [Gx, Gy, Real.norm_eq_abs, sq_abs, show x₁ - y₁ - (x₂ - y₂) =
          (x₁ - x₂) - (y₁ - y₂) by ring] using hraw
      have hsq₂ : ‖z₁ - z₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
        simpa [x₁, y₁, x₂, y₂, Real.norm_eq_abs, sq_abs] using
          WithLp.prod_norm_sq_eq_of_L2 (z₁ - z₂)
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hsq₁, hsq₂]
      nlinarith [sq_nonneg (x₁ - x₂ + (y₁ - y₂))]
  have hargmax : ∀ x, minimaxArgmax C F x = max 0 (min 1 x) := fun x ↦ by
    have hFy : ∀ v ∈ C, HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v := fun v _ ↦ by
      have hd := hasFDerivAt_innerSL_of_hasDerivAt (hasDerivAt_quad_slice x (1 / 2) v)
      simpa [F, Gy, show 2 * (1 / 2 : ℝ) * v = v by ring] using hd
    have hex := existsUnique_isMaxOn_minimax hCne hCclosed one_pos (hconc x) hFy
    set w : ℝ := max 0 (min 1 x)
    have hwC : w ∈ C := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    have hconc0 : ConcaveOn ℝ C (F x) :=
      (hconc x).concaveOn fun r ↦ mul_nonneg (by norm_num) (sq_nonneg r)
    have hvi : ∀ v ∈ C, ⟪Gy x w, v - w⟫_ℝ ≤ 0 := fun v hv ↦ by
      rw [RCLike.inner_apply, conj_trivial]
      simp only [Gy]
      rcases le_total x 0 with hx0 | hx0
      · have hw0 : w = 0 := by simp [w, hx0, min_eq_right (hx0.trans zero_le_one)]
        rw [hw0, sub_zero, sub_zero]
        exact mul_nonpos_of_nonneg_of_nonpos hv.1 hx0
      · rcases le_total x 1 with hx1 | hx1
        · have hwx : w = x := by simp [w, hx1, hx0]
          rw [hwx, sub_self, mul_zero]
        · have hw1 : w = 1 := by simp [w, hx1]
          rw [hw1]
          nlinarith [hv.2]
    have hmax : IsMaxOn (F x) C w :=
      (isMaxOn_iff_variational_of_concaveOn hconc0 hwC (hFy w hwC)).2 hvi
    exact minimaxArgmax_eq_of_isMaxOn hex hwC hmax
  refine ⟨hargmax, ?_, ?_, ?_,
    hasLipschitzGrad_minimaxEnvelope hCne hCclosed one_pos hconc hF⟩
  · rw [hargmax]; norm_num
  · rw [hargmax]; norm_num
  · rw [hargmax]; norm_num

/-- **Sharpness counterexample for `L` vs `L * (1 + L / τ)`**: for
`F x y = x * y - (1 / 8) * y ^ 2` on `X = Y = ℝ` and `C = Set.univ`, `F x` is `(1 / 4)`-strongly
concave (`τ = 1 / 4`) and `(Gx, Gy)` is `(5 / 4)`-Lipschitz (`L = 5 / 4`), yet the envelope
gradient `x ↦ Gx x (minimaxArgmax univ F x)` equals `x ↦ 4 * x`, so `minimaxEnvelope univ F` does
not have `L`-Lipschitz gradient (only `(L * (1 + L / τ))`-Lipschitz gradient). -/
theorem not_minimax_hasLipschitzGrad_L_witness :
    let F : ℝ → ℝ → ℝ := fun x y ↦ x * y - (1 / 8 : ℝ) * y ^ 2
    let Gx : ℝ → ℝ → ℝ := fun _ y ↦ y
    let Gy : ℝ → ℝ → ℝ := fun x y ↦ x - (1 / 4 : ℝ) * y
    (∀ x, StrongConcaveOn univ (1 / 4 : ℝ) (F x)) ∧
    TauCeti.HasLipschitzGrad (5 / 4 : ℝ)
      (fun z : WithLp 2 (ℝ × ℝ) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2)) ∧
    (∀ x, minimaxArgmax univ F x = 4 * x) ∧
    (∀ x, minimaxEnvelope univ F x = 2 * x ^ 2) ∧
    ¬ TauCeti.HasLipschitzGrad (5 / 4 : ℝ)
      (minimaxEnvelope univ F) (fun x ↦ Gx x (minimaxArgmax univ F x)) ∧
    TauCeti.HasLipschitzGrad ((5 / 4 : ℝ) * (1 + (5 / 4 : ℝ) / (1 / 4 : ℝ)))
      (minimaxEnvelope univ F) (fun x ↦ Gx x (minimaxArgmax univ F x)) := by
  intro F Gx Gy
  have hconc : ∀ x, StrongConcaveOn univ (1 / 4 : ℝ) (F x) := fun x ↦ by
    rw [strongConcaveOn_iff_convex]
    have heq : (fun y ↦ F x y + (1 / 4 : ℝ) / 2 * ‖y‖ ^ 2) = fun y ↦ x * y := by
      funext y; simp only [F, Real.norm_eq_abs, sq_abs]; ring
    rw [heq]
    exact ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by simp only [smul_eq_mul]; linarith⟩
  have hF : TauCeti.HasLipschitzGrad (5 / 4 : ℝ)
      (fun z : WithLp 2 (ℝ × ℝ) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2)) := by
    refine ⟨by norm_num, fun z ↦ ?_, fun z₁ z₂ ↦ ?_⟩
    · refine (hasFDerivAt_quad_withLp (1 / 8) z).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
      simp only [innerSL_apply_apply, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial,
        Gx, Gy]
      ring
    · set x₁ := (WithLp.ofLp z₁).1; set y₁ := (WithLp.ofLp z₁).2
      set x₂ := (WithLp.ofLp z₂).1; set y₂ := (WithLp.ofLp z₂).2
      have hsq₁ : ‖WithLp.toLp 2 (Gx x₁ y₁, Gy x₁ y₁) - WithLp.toLp 2 (Gx x₂ y₂, Gy x₂ y₂)‖ ^ 2 =
          (y₁ - y₂) ^ 2 + ((x₁ - x₂) - (1 / 4 : ℝ) * (y₁ - y₂)) ^ 2 := by
        have hraw := WithLp.prod_norm_sq_eq_of_L2
          (WithLp.toLp 2 (Gx x₁ y₁, Gy x₁ y₁) - WithLp.toLp 2 (Gx x₂ y₂, Gy x₂ y₂))
        have h1 : (WithLp.toLp 2 (Gx x₁ y₁, Gy x₁ y₁) -
            WithLp.toLp 2 (Gx x₂ y₂, Gy x₂ y₂)).fst = y₁ - y₂ := rfl
        have h2 : (WithLp.toLp 2 (Gx x₁ y₁, Gy x₁ y₁) -
            WithLp.toLp 2 (Gx x₂ y₂, Gy x₂ y₂)).snd =
            (x₁ - (1 / 4 : ℝ) * y₁) - (x₂ - (1 / 4 : ℝ) * y₂) := rfl
        rw [h1, h2] at hraw
        rw [hraw, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
        ring
      have hsq₂ : ‖z₁ - z₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
        simpa [x₁, y₁, x₂, y₂, Real.norm_eq_abs, sq_abs] using
          WithLp.prod_norm_sq_eq_of_L2 (z₁ - z₂)
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, hsq₁, hsq₂]
      nlinarith [sq_nonneg ((x₁ - x₂) + (y₁ - y₂))]
  have hargmax : ∀ x, minimaxArgmax univ F x = 4 * x := fun x ↦ by
    have hFy : ∀ v ∈ (univ : Set ℝ), HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v := fun v _ ↦ by
      have hd := hasFDerivAt_innerSL_of_hasDerivAt (hasDerivAt_quad_slice x (1 / 8) v)
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
      simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, Gy]
      ring
    have hex := existsUnique_isMaxOn_minimax univ_nonempty isClosed_univ
      (by norm_num : (0 : ℝ) < 1 / 4) (hconc x) hFy
    have hmax : IsMaxOn (F x) univ (4 * x) := fun v _ ↦ by
      change x * v - (1 / 8 : ℝ) * v ^ 2 ≤ x * (4 * x) - (1 / 8 : ℝ) * (4 * x) ^ 2
      nlinarith [sq_nonneg (v - 4 * x)]
    exact minimaxArgmax_eq_of_isMaxOn hex (mem_univ _) hmax
  have henv : ∀ x, minimaxEnvelope univ F x = 2 * x ^ 2 := fun x ↦ by
    have hFy : ∀ v ∈ (univ : Set ℝ), HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v := fun v _ ↦ by
      have hd := hasFDerivAt_innerSL_of_hasDerivAt (hasDerivAt_quad_slice x (1 / 8) v)
      refine hd.congr_fderiv (ContinuousLinearMap.ext fun u ↦ ?_)
      simp only [innerSL_apply_apply, RCLike.inner_apply, conj_trivial, Gy]
      ring
    have hex := existsUnique_isMaxOn_minimax univ_nonempty isClosed_univ
      (by norm_num : (0 : ℝ) < 1 / 4) (hconc x) hFy
    rw [minimaxEnvelope_eq_apply_minimaxArgmax hex, hargmax x]
    simp only [F]
    ring
  refine ⟨hconc, hF, hargmax, henv, ?_,
    hasLipschitzGrad_minimaxEnvelope univ_nonempty isClosed_univ (by norm_num : (0 : ℝ) < 1 / 4)
      hconc hF⟩
  intro hbad
  have hlip := hbad.lipschitz 1 0
  rw [hargmax 1, hargmax 0] at hlip
  simp only [Gx, mul_one, mul_zero, sub_zero, Real.norm_eq_abs] at hlip
  norm_num at hlip

end Witnesses

end Optimization

end
