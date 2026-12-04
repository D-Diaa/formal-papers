module

public import PaperLib.Analysis.PDE.LinearizedConvection
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Prod

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Planar Bochner Integration, Total-Derivative Vanishing, and Polynomial Decay

This module develops two-dimensional Lebesgue–Bochner integration on `EuclideanSpace ℝ (Fin 2)`
together with polynomial / Japanese-bracket decay integrability criteria on
`EuclideanSpace ℝ (Fin d)` and parametric time differentiation under planar integrals.

## Main declarations

* Planar Fubini equivalence:
  `SubgraphCalculus.planarPairEquiv`, `SubgraphCalculus.planarVec`,
  `SubgraphCalculus.volume_preserving_planarPairEquiv`,
  `SubgraphCalculus.volume_preserving_planarPairEquiv_symm`,
  `SubgraphCalculus.integrable_planar_iff_prod`,
  `SubgraphCalculus.integral_planar_eq_prod`,
  `SubgraphCalculus.integral_planar_eq_iterated_fst_outer`,
  `SubgraphCalculus.integral_planar_eq_iterated_snd_outer`.
* Vanishing of total derivatives and integration by parts on `EuclideanSpace ℝ (Fin 2)`:
  `SubgraphCalculus.hasDerivAt_planarVec_left_partialDeriv_zero`,
  `SubgraphCalculus.hasDerivAt_planarVec_right_partialDeriv_one`,
  `SubgraphCalculus.integral_partialDeriv_zero_eq_zero`,
  `SubgraphCalculus.integral_partialDeriv_one_eq_zero`,
  `SubgraphCalculus.integral_partialDeriv_eq_zero`,
  `SubgraphCalculus.integral_spatialDiv_planar_eq_zero`,
  `SubgraphCalculus.integral_partialDeriv_mul_eq_neg_integral_mul_partialDeriv`.
* Polynomial / Japanese-bracket decay integrability on `EuclideanSpace ℝ (Fin d)`:
  `SubgraphCalculus.integrable_of_norm_le_one_add_norm_rpow`,
  `SubgraphCalculus.integrable_norm_pow_mul_of_norm_le_one_add_norm_rpow`,
  `SubgraphCalculus.integrable_coord_pow_mul_of_norm_le_one_add_norm_rpow`,
  `SubgraphCalculus.integrable_mul_of_decay`.
* Parametric time differentiation under planar integrals:
  `SubgraphCalculus.hasDerivAt_integral_planar_of_dominated`,
  `SubgraphCalculus.hasDerivAt_integral_planar_of_dominated_ball`.
-/

@[expose] public section

noncomputable section

namespace SubgraphCalculus

open Filter MeasureTheory PaperLib.Analysis.PDE Set TopologicalSpace
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Planar Fubini Equivalence (`EuclideanSpace ℝ (Fin 2)` vs `ℝ × ℝ`) -/

section PlanarFubini

/-- Continuous linear equivalence `xy ↦ (xy 0, xy 1)` identifying `EuclideanSpace ℝ (Fin 2)` with
`ℝ × ℝ`. -/
def planarPairEquiv : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℝ × ℝ :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).trans
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ)

theorem planarPairEquiv_def :
    planarPairEquiv =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).trans
        (ContinuousLinearEquiv.finTwoArrow ℝ ℝ) := rfl

/-- Planar vector constructor `(x, y) ↦ planarPairEquiv.symm (x, y)` in
`EuclideanSpace ℝ (Fin 2)`. -/
def planarVec (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  planarPairEquiv.symm (x, y)

theorem planarVec_def (x y : ℝ) : planarVec x y = planarPairEquiv.symm (x, y) := rfl

@[simp, grind =]
theorem planarPairEquiv_apply (xy : EuclideanSpace ℝ (Fin 2)) :
    planarPairEquiv xy = (xy 0, xy 1) := rfl

@[simp, grind =]
theorem planarPairEquiv_fst (xy : EuclideanSpace ℝ (Fin 2)) :
    (planarPairEquiv xy).1 = xy 0 := rfl

@[simp, grind =]
theorem planarPairEquiv_snd (xy : EuclideanSpace ℝ (Fin 2)) :
    (planarPairEquiv xy).2 = xy 1 := rfl

theorem planarPairEquiv_symm_eq_planarVec (p : ℝ × ℝ) :
    planarPairEquiv.symm p = planarVec p.1 p.2 := rfl

theorem planarPairEquiv_planarVec (x y : ℝ) :
    planarPairEquiv (planarVec x y) = (x, y) :=
  planarPairEquiv.apply_symm_apply (x, y)

@[simp, grind =]
theorem planarVec_apply_zero (x y : ℝ) : planarVec x y 0 = x :=
  congrArg Prod.fst (planarPairEquiv_planarVec x y)

@[simp, grind =]
theorem planarVec_apply_one (x y : ℝ) : planarVec x y 1 = y :=
  congrArg Prod.snd (planarPairEquiv_planarVec x y)

@[simp, grind =]
theorem planarVec_coords (xy : EuclideanSpace ℝ (Fin 2)) :
    planarVec (xy 0) (xy 1) = xy :=
  planarPairEquiv.symm_apply_apply xy

/-- Decomposition of `planarVec x y` in the standard orthonormal basis of
`EuclideanSpace ℝ (Fin 2)`. -/
theorem planarVec_eq_add_smul_single (x y : ℝ) :
    planarVec x y =
      x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

/-- Squared Euclidean norm of `planarVec x y`. -/
theorem norm_planarVec_sq (x y : ℝ) : ‖planarVec x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, planarVec_apply_zero, planarVec_apply_one]

/-- `planarVec` is jointly smooth (`C^∞`). -/
theorem contDiff_planarVec {n : WithTop ℕ∞} :
    ContDiff ℝ n (fun p : ℝ × ℝ ↦ planarVec p.1 p.2) :=
  planarPairEquiv.symm.contDiff

/-- First-coordinate slice derivative of `planarVec`: `x ↦ planarVec x y` has derivative
`EuclideanSpace.single 0 1`. -/
theorem hasDerivAt_planarVec_left (x y : ℝ) :
    HasDerivAt (fun s ↦ planarVec s y) (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x := by
  have hfn : (fun s : ℝ ↦ planarVec s y) =
      fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun s ↦ planarVec_eq_add_smul_single s y
  rw [hfn]
  have hd : HasDerivAt
      (fun s : ℝ ↦ s • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      ((1 : ℝ) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) x :=
    ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add_const
      (y • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
  rwa [one_smul] at hd

/-- Second-coordinate slice derivative of `planarVec`: `y ↦ planarVec x y` has derivative
`EuclideanSpace.single 1 1`. -/
theorem hasDerivAt_planarVec_right (x y : ℝ) :
    HasDerivAt (fun s ↦ planarVec x s) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) y := by
  have hfn : (fun s : ℝ ↦ planarVec x s) =
      fun s : ℝ ↦ x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) :=
    funext fun s ↦ planarVec_eq_add_smul_single x s
  rw [hfn]
  have hd : HasDerivAt
      (fun s : ℝ ↦ x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        s • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      ((1 : ℝ) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) y :=
    ((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
      (x • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  rwa [one_smul] at hd

/-- `planarPairEquiv` preserves Lebesgue volume between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
theorem volume_preserving_planarPairEquiv :
    MeasurePreserving planarPairEquiv volume volume := by
  have hcomp : (planarPairEquiv : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ) =
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 ↦ ℝ)) ∘ (@WithLp.ofLp 2 (Fin 2 → ℝ)) := by
    ext xy <;> rfl
  rw [hcomp]
  exact (volume_preserving_piFinTwo (fun _ : Fin 2 ↦ ℝ)).comp
    (PiLp.volume_preserving_ofLp (Fin 2))

/-- `planarPairEquiv.symm` preserves Lebesgue volume between `ℝ × ℝ` and
`EuclideanSpace ℝ (Fin 2)`. -/
theorem volume_preserving_planarPairEquiv_symm :
    MeasurePreserving planarPairEquiv.symm volume volume := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ := planarPairEquiv.toHomeomorph.toMeasurableEquiv
  have he : MeasurePreserving e volume volume := volume_preserving_planarPairEquiv
  exact he.symm

/-- Integrability on `EuclideanSpace ℝ (Fin 2)` is equivalent to integrability of the pulled-back
function `p ↦ f (planarVec p.1 p.2)` on `ℝ × ℝ`. -/
theorem integrable_planar_iff_prod {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin 2) → E} :
    Integrable f (volume : Measure (EuclideanSpace ℝ (Fin 2))) ↔
      Integrable (fun p : ℝ × ℝ ↦ f (planarVec p.1 p.2)) (volume : Measure (ℝ × ℝ)) := by
  let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    planarPairEquiv.symm.toHomeomorph.toMeasurableEquiv
  exact (volume_preserving_planarPairEquiv_symm.integrable_comp_emb
    e.measurableEmbedding (g := f)).symm

/-- Equality between the planar Bochner integral on `EuclideanSpace ℝ (Fin 2)` and the product
integral on `ℝ × ℝ`. -/
theorem integral_planar_eq_prod {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : EuclideanSpace ℝ (Fin 2) → E) :
    ∫ xy : EuclideanSpace ℝ (Fin 2), f xy = ∫ p : ℝ × ℝ, f (planarVec p.1 p.2) := by
  let e : (ℝ × ℝ) ≃ᵐ EuclideanSpace ℝ (Fin 2) :=
    planarPairEquiv.symm.toHomeomorph.toMeasurableEquiv
  exact (volume_preserving_planarPairEquiv_symm.integral_comp
    e.measurableEmbedding f).symm

/-- **Planar Fubini theorem (first coordinate outer).** For every integrable Banach-space-valued
function `f` on `EuclideanSpace ℝ (Fin 2)`,
`∫ xy, f xy = ∫ x, ∫ y, f (planarVec x y)`. -/
theorem integral_planar_eq_iterated_fst_outer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Integrable f volume) :
    ∫ xy : EuclideanSpace ℝ (Fin 2), f xy = ∫ x : ℝ, ∫ y : ℝ, f (planarVec x y) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f (planarVec p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_planar_iff_prod.mp hf
  rw [integral_planar_eq_prod, Measure.volume_eq_prod ℝ ℝ]
  exact integral_prod (fun p : ℝ × ℝ ↦ f (planarVec p.1 p.2)) hprod

/-- **Planar Fubini theorem (second coordinate outer).** For every integrable Banach-space-valued
function `f` on `EuclideanSpace ℝ (Fin 2)`,
`∫ xy, f xy = ∫ y, ∫ x, f (planarVec x y)`. -/
theorem integral_planar_eq_iterated_snd_outer {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin 2) → E} (hf : Integrable f volume) :
    ∫ xy : EuclideanSpace ℝ (Fin 2), f xy = ∫ y : ℝ, ∫ x : ℝ, f (planarVec x y) := by
  have hprod : Integrable (fun p : ℝ × ℝ ↦ f (planarVec p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_planar_iff_prod.mp hf
  rw [integral_planar_eq_prod, Measure.volume_eq_prod ℝ ℝ]
  exact integral_prod_symm (fun p : ℝ × ℝ ↦ f (planarVec p.1 p.2)) hprod

end PlanarFubini

/-! ### 2. Total-Derivative Vanishing and Integration by Parts on `EuclideanSpace ℝ (Fin 2)` -/

section PlanarIntegrationByParts

/-- Along a horizontal line `s ↦ planarVec s y`, a Fréchet differentiable function `f` has
derivative `partialDeriv 0 f (planarVec x y)` at `x`. -/
theorem hasDerivAt_planarVec_left_partialDeriv_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (planarVec x y)) :
    HasDerivAt (fun s ↦ f (planarVec s y)) (partialDeriv 0 f (planarVec x y)) x := by
  rw [partialDeriv_apply]
  exact hf.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_planarVec_left x y)

/-- Along a vertical line `s ↦ planarVec x s`, a Fréchet differentiable function `f` has
derivative `partialDeriv 1 f (planarVec x y)` at `y`. -/
theorem hasDerivAt_planarVec_right_partialDeriv_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 2) → E} {x y : ℝ}
    (hf : DifferentiableAt ℝ f (planarVec x y)) :
    HasDerivAt (fun s ↦ f (planarVec x s)) (partialDeriv 1 f (planarVec x y)) y := by
  rw [partialDeriv_apply]
  exact hf.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_planarVec_right x y)

/-- **Vanishing of the integral of `∂₀ f` on `ℝ²`.** If `f : EuclideanSpace ℝ (Fin 2) → ℝ` is
differentiable everywhere and both `f` and `partialDeriv 0 f` are integrable on `ℝ²`, then
`∫ xy, partialDeriv 0 f xy = 0`. -/
theorem integral_partialDeriv_zero_eq_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_int : Integrable f volume)
    (hpf_int : Integrable (partialDeriv 0 f) volume) :
    ∫ xy : EuclideanSpace ℝ (Fin 2), partialDeriv 0 f xy = 0 := by
  have hf_prod : Integrable (fun p : ℝ × ℝ ↦ f (planarVec p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_planar_iff_prod.mp hf_int
  have hpf_prod :
      Integrable (fun p : ℝ × ℝ ↦ partialDeriv 0 f (planarVec p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_planar_iff_prod.mp hpf_int
  rw [integral_planar_eq_iterated_snd_outer hpf_int]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf_prod.prod_left_ae, hpf_prod.prod_left_ae] with y hfy hpfy
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun x ↦ hasDerivAt_planarVec_left_partialDeriv_zero (hf_diff (planarVec x y))) hpfy hfy

/-- **Vanishing of the integral of `∂₁ f` on `ℝ²`.** If `f : EuclideanSpace ℝ (Fin 2) → ℝ` is
differentiable everywhere and both `f` and `partialDeriv 1 f` are integrable on `ℝ²`, then
`∫ xy, partialDeriv 1 f xy = 0`. -/
theorem integral_partialDeriv_one_eq_zero {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_int : Integrable f volume)
    (hpf_int : Integrable (partialDeriv 1 f) volume) :
    ∫ xy : EuclideanSpace ℝ (Fin 2), partialDeriv 1 f xy = 0 := by
  have hf_prod : Integrable (fun p : ℝ × ℝ ↦ f (planarVec p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_planar_iff_prod.mp hf_int
  have hpf_prod :
      Integrable (fun p : ℝ × ℝ ↦ partialDeriv 1 f (planarVec p.1 p.2)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact integrable_planar_iff_prod.mp hpf_int
  rw [integral_planar_eq_iterated_fst_outer hpf_int]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hf_prod.prod_right_ae, hpf_prod.prod_right_ae] with x hfx hpfx
  exact integral_eq_zero_of_hasDerivAt_of_integrable
    (fun y ↦ hasDerivAt_planarVec_right_partialDeriv_one (hf_diff (planarVec x y))) hpfx hfx

/-- **Unified vanishing of total partial derivatives on `ℝ²`.** For `i : Fin 2`, if
`f : EuclideanSpace ℝ (Fin 2) → ℝ` is differentiable everywhere and both `f` and
`partialDeriv i f` are integrable on `ℝ²`, then `∫ xy, partialDeriv i f xy = 0`. -/
theorem integral_partialDeriv_eq_zero (i : Fin 2) {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_int : Integrable f volume)
    (hpf_int : Integrable (partialDeriv i f) volume) :
    ∫ xy : EuclideanSpace ℝ (Fin 2), partialDeriv i f xy = 0 := by
  fin_cases i
  · exact integral_partialDeriv_zero_eq_zero hf_diff hf_int hpf_int
  · exact integral_partialDeriv_one_eq_zero hf_diff hf_int hpf_int

/-- **Global divergence vanishing on `ℝ²`.** If `u : EuclideanSpace ℝ (Fin 2) →
EuclideanSpace ℝ (Fin 2)` is differentiable everywhere and each coordinate `xy ↦ u xy i` together
with its own partial derivative `partialDeriv i (fun xy ↦ u xy i)` is integrable on `ℝ²`, then
`∫ xy, spatialDiv u xy = 0`. -/
theorem integral_spatialDiv_planar_eq_zero
    {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu_diff : Differentiable ℝ u)
    (hu_int : ∀ i : Fin 2, Integrable (fun xy ↦ u xy i) volume)
    (hdu_int : ∀ i : Fin 2, Integrable (partialDeriv i (fun xy ↦ u xy i)) volume) :
    ∫ xy : EuclideanSpace ℝ (Fin 2), spatialDiv u xy = 0 := by
  have hfn : spatialDiv u =
      fun xy ↦ partialDeriv 0 (fun z ↦ u z 0) xy + partialDeriv 1 (fun z ↦ u z 1) xy := by
    ext xy
    rw [spatialDiv_apply, Fin.sum_univ_two]
  have hd0 : Differentiable ℝ (fun xy ↦ u xy 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiable.comp hu_diff
  have hd1 : Differentiable ℝ (fun xy ↦ u xy 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiable.comp hu_diff
  rw [hfn, integral_add (hdu_int 0) (hdu_int 1),
    integral_partialDeriv_zero_eq_zero hd0 (hu_int 0) (hdu_int 0),
    integral_partialDeriv_one_eq_zero hd1 (hu_int 1) (hdu_int 1), add_zero]

/-- **Integration by parts on `EuclideanSpace ℝ (Fin 2)`.** If `f, g : EuclideanSpace ℝ (Fin 2) → ℝ`
are differentiable everywhere and `f * g`, `partialDeriv i f * g`, and `f * partialDeriv i g` are
integrable on `ℝ²`, then
`∫ xy, partialDeriv i f xy * g xy = - ∫ xy, f xy * partialDeriv i g xy`. -/
theorem integral_partialDeriv_mul_eq_neg_integral_mul_partialDeriv (i : Fin 2)
    {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_diff : Differentiable ℝ f) (hg_diff : Differentiable ℝ g)
    (hfg_int : Integrable (fun xy ↦ f xy * g xy) volume)
    (hpfg_int : Integrable (fun xy ↦ partialDeriv i f xy * g xy) volume)
    (hfpg_int : Integrable (fun xy ↦ f xy * partialDeriv i g xy) volume) :
    ∫ xy : EuclideanSpace ℝ (Fin 2), partialDeriv i f xy * g xy =
      -∫ xy : EuclideanSpace ℝ (Fin 2), f xy * partialDeriv i g xy := by
  have hleib : partialDeriv i (fun xy ↦ f xy * g xy) =
      fun xy ↦ partialDeriv i f xy * g xy + f xy * partialDeriv i g xy :=
    funext fun xy ↦ partialDeriv_fun_mul i (hf_diff xy) (hg_diff xy)
  have hprod_diff : Differentiable ℝ (fun xy ↦ f xy * g xy) := hf_diff.mul hg_diff
  have hsum_int : Integrable (partialDeriv i (fun xy ↦ f xy * g xy)) volume := by
    rw [hleib]
    exact hpfg_int.add hfpg_int
  have hzero := integral_partialDeriv_eq_zero i hprod_diff hfg_int hsum_int
  rw [hleib, integral_add hpfg_int hfpg_int] at hzero
  linarith

end PlanarIntegrationByParts

/-! ### 3. Polynomial / Japanese-Bracket Decay Integrability on `EuclideanSpace ℝ (Fin d)` -/

section PolynomialDecay

variable {d : ℕ}

/-- **Japanese-bracket / `(1 + ‖x‖)^(-r)` decay integrability on `ℝ^d`.** If `f` is
a.e. strongly measurable on `EuclideanSpace ℝ (Fin d)`, `(d : ℝ) < r`, and
`‖f x‖ ≤ C * (1 + ‖x‖) ^ (-r)` everywhere (for an arbitrary real constant `C`), then `f` is
Lebesgue integrable. -/
theorem integrable_of_norm_le_one_add_norm_rpow {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} {C r : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hdr : (d : ℝ) < r)
    (hbound : ∀ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-r)) :
    Integrable f volume := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) < r := by
    simpa [finrank_euclideanSpace_fin] using hdr
  have hjap : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 + ‖x‖) ^ (-r)) volume :=
    integrable_one_add_norm hfin
  refine (hjap.const_mul (max C 0)).mono' hf_meas (Eventually.of_forall fun x ↦ ?_)
  exact (hbound x).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (by positivity) (-r)))

private lemma norm_pow_mul_rpow_le (x : EuclideanSpace ℝ (Fin d)) (k : ℕ) (r : ℝ) :
    ‖x‖ ^ k * (1 + ‖x‖) ^ (-r) ≤ (1 + ‖x‖) ^ (-(r - (k : ℝ))) := by
  have hpos : 0 < 1 + ‖x‖ := by positivity
  have hle : ‖x‖ ^ k ≤ (1 + ‖x‖) ^ k :=
    pow_le_pow_left₀ (norm_nonneg x) (by linarith [norm_nonneg x]) k
  calc ‖x‖ ^ k * (1 + ‖x‖) ^ (-r)
      ≤ (1 + ‖x‖) ^ k * (1 + ‖x‖) ^ (-r) :=
        mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hpos.le (-r))
    _ = (1 + ‖x‖) ^ (k : ℝ) * (1 + ‖x‖) ^ (-r) := by rw [Real.rpow_natCast]
    _ = (1 + ‖x‖) ^ ((k : ℝ) + (-r)) := (Real.rpow_add hpos (k : ℝ) (-r)).symm
    _ = (1 + ‖x‖) ^ (-(r - (k : ℝ))) := by ring_nf

/-- **Norm-moment integrability under `(1 + ‖x‖)^(-r)` decay.** If `f` is a.e. strongly measurable
on `EuclideanSpace ℝ (Fin d)`, `(d : ℝ) + (k : ℝ) < r`, and `‖f x‖ ≤ C * (1 + ‖x‖) ^ (-r)`, then
`x ↦ ‖x‖ ^ k * ‖f x‖` is Lebesgue integrable. -/
theorem integrable_norm_pow_mul_of_norm_le_one_add_norm_rpow {E : Type*} [NormedAddCommGroup E]
    {f : EuclideanSpace ℝ (Fin d) → E} {C r : ℝ} (k : ℕ)
    (hf_meas : AEStronglyMeasurable f volume) (hdr : (d : ℝ) + (k : ℝ) < r)
    (hbound : ∀ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-r)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * ‖f x‖) volume := by
  have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ k * ‖f x‖) volume :=
    ((continuous_norm.pow k).aestronglyMeasurable).mul hf_meas.norm
  have hdr' : (d : ℝ) < r - (k : ℝ) := by linarith
  refine integrable_of_norm_le_one_add_norm_rpow (C := max C 0) (r := r - (k : ℝ)) hm hdr'
    fun x ↦ ?_
  have hnonneg : 0 ≤ ‖x‖ ^ k * ‖f x‖ := by positivity
  rw [Real.norm_of_nonneg hnonneg]
  have hC : ‖f x‖ ≤ max C 0 * (1 + ‖x‖) ^ (-r) :=
    (hbound x).trans
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (Real.rpow_nonneg (by positivity) (-r)))
  calc ‖x‖ ^ k * ‖f x‖
      ≤ ‖x‖ ^ k * (max C 0 * (1 + ‖x‖) ^ (-r)) :=
        mul_le_mul_of_nonneg_left hC (pow_nonneg (norm_nonneg x) k)
    _ = max C 0 * (‖x‖ ^ k * (1 + ‖x‖) ^ (-r)) := by ring
    _ ≤ max C 0 * (1 + ‖x‖) ^ (-(r - (k : ℝ))) :=
        mul_le_mul_of_nonneg_left (norm_pow_mul_rpow_le x k r) (le_max_right C 0)

/-- **Coordinate-moment integrability under `(1 + ‖x‖)^(-r)` decay.** If `f :
EuclideanSpace ℝ (Fin d) → ℝ` is a.e. strongly measurable, `(d : ℝ) + (k : ℝ) < r`, and
`‖f x‖ ≤ C * (1 + ‖x‖) ^ (-r)`, then `x ↦ (x i) ^ k * f x` is Lebesgue integrable for every
coordinate `i : Fin d`. -/
theorem integrable_coord_pow_mul_of_norm_le_one_add_norm_rpow
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {C r : ℝ} (i : Fin d) (k : ℕ)
    (hf_meas : AEStronglyMeasurable f volume) (hdr : (d : ℝ) + (k : ℝ) < r)
    (hbound : ∀ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ≤ C * (1 + ‖x‖) ^ (-r)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i) ^ k * f x) volume := by
  have hm : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (x i) ^ k * f x) volume :=
    (((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.pow k).aestronglyMeasurable).mul hf_meas
  refine (integrable_norm_pow_mul_of_norm_le_one_add_norm_rpow k hf_meas hdr hbound).mono' hm
    (Eventually.of_forall fun x ↦ ?_)
  have hxi : |x i| ≤ ‖x‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  rw [norm_mul, norm_pow, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg (x i)) hxi k) (norm_nonneg (f x))

/-- **Product integrability under joint `(1 + ‖x‖)` decay.** If `f` and `g` are a.e. strongly
measurable on `EuclideanSpace ℝ (Fin d)` with `‖f x‖ ≤ C₁ * (1 + ‖x‖) ^ (-r₁)` and
`‖g x‖ ≤ C₂ * (1 + ‖x‖) ^ (-r₂)`, and `(d : ℝ) < r₁ + r₂`, then `x ↦ f x * g x` is integrable. -/
theorem integrable_mul_of_decay {f g : EuclideanSpace ℝ (Fin d) → ℝ} {C₁ C₂ r₁ r₂ : ℝ}
    (hf_meas : AEStronglyMeasurable f volume) (hg_meas : AEStronglyMeasurable g volume)
    (hdr : (d : ℝ) < r₁ + r₂)
    (hf_bound : ∀ x : EuclideanSpace ℝ (Fin d), ‖f x‖ ≤ C₁ * (1 + ‖x‖) ^ (-r₁))
    (hg_bound : ∀ x : EuclideanSpace ℝ (Fin d), ‖g x‖ ≤ C₂ * (1 + ‖x‖) ^ (-r₂)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ f x * g x) volume := by
  refine integrable_of_norm_le_one_add_norm_rpow
    (C := max C₁ 0 * max C₂ 0) (r := r₁ + r₂) (hf_meas.mul hg_meas) hdr fun x ↦ ?_
  have hpos : 0 < 1 + ‖x‖ := by positivity
  have hf' : ‖f x‖ ≤ max C₁ 0 * (1 + ‖x‖) ^ (-r₁) :=
    (hf_bound x).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (Real.rpow_nonneg hpos.le (-r₁)))
  have hg' : ‖g x‖ ≤ max C₂ 0 * (1 + ‖x‖) ^ (-r₂) :=
    (hg_bound x).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (Real.rpow_nonneg hpos.le (-r₂)))
  calc ‖f x * g x‖
      = ‖f x‖ * ‖g x‖ := norm_mul (f x) (g x)
    _ ≤ (max C₁ 0 * (1 + ‖x‖) ^ (-r₁)) * (max C₂ 0 * (1 + ‖x‖) ^ (-r₂)) :=
        mul_le_mul hf' hg' (norm_nonneg (g x)) (by positivity)
    _ = (max C₁ 0 * max C₂ 0) * ((1 + ‖x‖) ^ (-r₁) * (1 + ‖x‖) ^ (-r₂)) := by ring
    _ = (max C₁ 0 * max C₂ 0) * (1 + ‖x‖) ^ (-r₁ + -r₂) := by
        rw [← Real.rpow_add hpos (-r₁) (-r₂)]
    _ = (max C₁ 0 * max C₂ 0) * (1 + ‖x‖) ^ (-(r₁ + r₂)) := by ring_nf

end PolynomialDecay

/-! ### 4. Parametric Time Differentiation Under Planar Integrals -/

section ParametricPlanarIntegral

/-- **Leibniz rule under planar integrals on `EuclideanSpace ℝ (Fin 2)`.** Clean wrapper around
`MeasureTheory.hasDerivAt_integral_of_dominated_loc_of_deriv_le` for time-dependent planar
integrands `F, F' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ` on a neighborhood `s ∈ 𝓝 t₀` with integrable
dominator `bound`. Returns both integrability of `F' t₀` and `HasDerivAt` of
`t ↦ ∫ xy, F t xy`. -/
theorem hasDerivAt_integral_planar_of_dominated
    {F F' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t₀ : ℝ} {s : Set ℝ}
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (F t) volume)
    (hF_int : Integrable (F t₀) volume)
    (hF'_meas : AEStronglyMeasurable (F' t₀) volume)
    (h_bound : ∀ᵐ xy : EuclideanSpace ℝ (Fin 2) ∂volume, ∀ t ∈ s, ‖F' t xy‖ ≤ bound xy)
    (bound_integrable : Integrable bound volume)
    (h_diff : ∀ᵐ xy : EuclideanSpace ℝ (Fin 2) ∂volume, ∀ t ∈ s, HasDerivAt (F · xy) (F' t xy) t) :
    Integrable (F' t₀) volume ∧
      HasDerivAt (fun t ↦ ∫ xy : EuclideanSpace ℝ (Fin 2), F t xy)
        (∫ xy : EuclideanSpace ℝ (Fin 2), F' t₀ xy) t₀ :=
  hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int hF'_meas h_bound
    bound_integrable h_diff

/-- Ball-neighborhood specialization of `hasDerivAt_integral_planar_of_dominated` with uniform
pointwise hypotheses on `Metric.ball t₀ ε` (`ε > 0`). -/
theorem hasDerivAt_integral_planar_of_dominated_ball
    {F F' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} {t₀ ε : ℝ}
    {bound : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hε : 0 < ε)
    (hF_meas : ∀ t ∈ Metric.ball t₀ ε, AEStronglyMeasurable (F t) volume)
    (hF_int : Integrable (F t₀) volume)
    (hF'_meas : AEStronglyMeasurable (F' t₀) volume)
    (h_bound : ∀ xy : EuclideanSpace ℝ (Fin 2), ∀ t ∈ Metric.ball t₀ ε, ‖F' t xy‖ ≤ bound xy)
    (bound_integrable : Integrable bound volume)
    (h_diff : ∀ xy : EuclideanSpace ℝ (Fin 2), ∀ t ∈ Metric.ball t₀ ε,
      HasDerivAt (F · xy) (F' t xy) t) :
    Integrable (F' t₀) volume ∧
      HasDerivAt (fun t ↦ ∫ xy : EuclideanSpace ℝ (Fin 2), F t xy)
        (∫ xy : EuclideanSpace ℝ (Fin 2), F' t₀ xy) t₀ :=
  hasDerivAt_integral_planar_of_dominated (Metric.ball_mem_nhds t₀ hε)
    (eventually_of_mem (Metric.ball_mem_nhds t₀ hε) hF_meas) hF_int hF'_meas
    (Eventually.of_forall h_bound) bound_integrable (Eventually.of_forall h_diff)

end ParametricPlanarIntegral

end SubgraphCalculus
