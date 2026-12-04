/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.BoundedVariation.DerivativeTurn
public import PaperLib.Geometry.Convex.DifferenceBody
public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.MetricVariation
import TauCeti.Analysis.ConstantSpeed

/-!
# Planar Convex Arc-Length Curves

Closed unit-speed curves `Convex.PlanarConvexCurve D` in `EuclideanSpace ℝ (Fin 2)` parameterizing
the topological boundary `frontier convexBody` of a full-dimensional compact convex body
`convexBody ⊆ D` (`Convex.IsConvexBody convexBody`), together with regularity, domain monotonicity,
explicit circle parameterizations `Convex.PlanarConvexCurve.circle`, and open-domain existence.

## Main declarations

* `Convex.PlanarConvexCurve`: closed unit-speed planar boundary curves enclosing a full-dimensional
  convex body `Convex.IsConvexBody convexBody` inside `D`.
* `Convex.PlanarConvexCurve.isCompact_convexBody`, `Convex.PlanarConvexCurve.convex_convexBody`,
  `Convex.PlanarConvexCurve.nonempty_interior_convexBody`: convex-body projections.
* `Convex.PlanarConvexCurve.mapsTo`, `Convex.PlanarConvexCurve.lipschitzOnWith`,
  `Convex.PlanarConvexCurve.continuousOn`, `Convex.PlanarConvexCurve.eVariationOn_eq`,
  `Convex.PlanarConvexCurve.mono`: mapping, `1`-Lipschitz regularity, total variation, and domain
  monotonicity.
* `Convex.PlanarConvexCurve.circle`, `Convex.PlanarConvexCurve.circle_eDerivVariationOn_le`,
  `Convex.PlanarConvexCurve.circle_eDerivVariationOn_lt_top`,
  `Convex.PlanarConvexCurve.exists_of_isOpen`: unit-speed circles and open-domain existence.
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open Filter Metric Set

namespace Convex

/-! ### Private analytic and geometric helpers -/

private lemma hasUnitSpeedOn_Icc_of_contDiff_norm_deriv_eq_one {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {γ : ℝ → F}
    (hγ : ContDiff ℝ 1 γ) (hnorm : ∀ t, ‖deriv γ t‖ = 1) (a b : ℝ) :
    HasUnitSpeedOn γ (Set.Icc a b) := by
  rw [HasUnitSpeedOn, hasConstantSpeedOnWith_iff_ordered]
  intro x hx y hy hxy
  have hinter : Set.Icc a b ∩ Set.Icc x y = Set.Icc x y :=
    Set.inter_eq_right.mpr (Set.Icc_subset_Icc hx.1 hy.2)
  rw [hinter, TauCeti.eVariationOn_eq_lintegral_enorm_derivWithin hγ.contDiffOn,
    ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  have hcongr : Set.EqOn (fun t ↦ ‖derivWithin γ (Set.Icc x y) t‖ₑ) (fun _ ↦ (1 : ℝ≥0∞))
      (Set.Ioo x y) := by
    intro t ht
    dsimp only
    rw [derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), eNorm_eq_nnNorm,
      ← ENNReal.coe_one, ENNReal.coe_inj, ← NNReal.coe_inj, coe_nnNorm, NNReal.coe_one, hnorm t]
  rw [MeasureTheory.setLIntegral_congr_fun measurableSet_Ioo hcongr,
    MeasureTheory.setLIntegral_const, Real.volume_Ioo, NNReal.coe_one, one_mul, one_mul]

private lemma eDerivVariationOn_le_of_eqOn_lipschitzWith {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f g : ℝ → F} {a b : ℝ} {C : ℝ≥0}
    (hg : LipschitzWith C g) (hfg : Set.EqOn (deriv f) g (Set.Ioo a b)) :
    Analysis.eDerivVariationOn f a b ≤ (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by
  rw [Analysis.eDerivVariationOn_def]
  let S : Set ℝ := {t ∈ Set.Ioo a b | DifferentiableAt ℝ f t}
  calc eVariationOn (deriv f) S
      = eVariationOn g S := eVariationOn.congr fun t ht ↦ hfg ht.1
    _ ≤ eVariationOn g (Set.Icc a b) :=
        eVariationOn.mono g fun t ht ↦ Set.Ioo_subset_Icc_self ht.1
    _ = eVariationOn (g ∘ id) (Set.Icc a b) := rfl
    _ ≤ (C : ℝ≥0∞) * eVariationOn id (Set.Icc a b) :=
        hg.lipschitzOnWith.comp_eVariationOn_le (Set.mapsTo_id _)
    _ = (C : ℝ≥0∞) * ENNReal.ofReal (b - a) := by rw [eVariationOn_id_Icc]

private lemma toLp_fin_two_eq (a b : ℝ) :
    WithLp.toLp 2 ![a, b] =
      a • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        b • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
  ext k; fin_cases k <;> simp

private lemma norm_toLp_fin_two_eq_sqrt (a b : ℝ) :
    ‖(WithLp.toLp 2 ![a, b] : EuclideanSpace ℝ (Fin 2))‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

private lemma norm_circleTangent (θ : ℝ) :
    ‖(WithLp.toLp 2 ![-Real.sin θ, Real.cos θ] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  rw [norm_toLp_fin_two_eq_sqrt]
  simp [Real.sin_sq_add_cos_sq]

private lemma norm_circlePoint {ρ : ℝ} (hρ : 0 ≤ ρ) (θ : ℝ) :
    ‖(WithLp.toLp 2 ![ρ * Real.cos θ, ρ * Real.sin θ] : EuclideanSpace ℝ (Fin 2))‖ = ρ := by
  rw [norm_toLp_fin_two_eq_sqrt]
  have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
    linear_combination ρ ^ 2 * Real.cos_sq_add_sin_sq θ
  rw [hsq, Real.sqrt_sq hρ]

private lemma hasDerivAt_mul_cos_div {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ ρ * Real.cos (s / ρ)) (-Real.sin (t / ρ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s / ρ) (1 / ρ) t := by
    simpa using (hasDerivAt_id t).div_const ρ
  have h2 := ((Real.hasDerivAt_cos (t / ρ)).comp t h1).const_mul ρ
  have hmul : ρ * (-Real.sin (t / ρ) * (1 / ρ)) = -Real.sin (t / ρ) := by field_simp
  exact hmul ▸ h2

private lemma hasDerivAt_mul_sin_div {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ ρ * Real.sin (s / ρ)) (Real.cos (t / ρ)) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ s / ρ) (1 / ρ) t := by
    simpa using (hasDerivAt_id t).div_const ρ
  have h2 := ((Real.hasDerivAt_sin (t / ρ)).comp t h1).const_mul ρ
  have hmul : ρ * (Real.cos (t / ρ) * (1 / ρ)) = Real.cos (t / ρ) := by field_simp
  exact hmul ▸ h2

private lemma circleCurve_eq_smul (x₀ : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    (fun s ↦ x₀ + WithLp.toLp 2 ![ρ * Real.cos (s / ρ), ρ * Real.sin (s / ρ)]) =
      fun s ↦ x₀ + ((ρ * Real.cos (s / ρ)) • (WithLp.toLp 2 ![1, 0]) +
        (ρ * Real.sin (s / ρ)) • (WithLp.toLp 2 ![0, 1])) := by
  ext s k; fin_cases k <;> simp

private lemma hasDerivAt_circleCurve (x₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : ρ ≠ 0)
    (t : ℝ) :
    HasDerivAt (fun s ↦ x₀ + WithLp.toLp 2 ![ρ * Real.cos (s / ρ), ρ * Real.sin (s / ρ)])
      (WithLp.toLp 2 ![-Real.sin (t / ρ), Real.cos (t / ρ)]) t := by
  rw [circleCurve_eq_smul, toLp_fin_two_eq (-Real.sin (t / ρ)) (Real.cos (t / ρ))]
  exact (((hasDerivAt_mul_cos_div hρ t).smul_const _).add
    ((hasDerivAt_mul_sin_div hρ t).smul_const _)).const_add x₀

private lemma contDiff_circleCurve (x₀ : EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    ContDiff ℝ 1
      (fun s ↦ x₀ + WithLp.toLp 2 ![ρ * Real.cos (s / ρ), ρ * Real.sin (s / ρ)]) := by
  rw [circleCurve_eq_smul]
  exact contDiff_const.add
    (((contDiff_const.mul (Real.contDiff_cos.comp (contDiff_id.div_const ρ))).smul
        contDiff_const).add
      ((contDiff_const.mul (Real.contDiff_sin.comp (contDiff_id.div_const ρ))).smul
        contDiff_const))

private lemma hasDerivAt_circleTangent {ρ : ℝ} (hρ : ρ ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (WithLp.toLp 2 ![-Real.sin (s / ρ), Real.cos (s / ρ)] :
        EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![-(Real.cos (t / ρ) / ρ), -(Real.sin (t / ρ) / ρ)]) t := by
  have heq : (fun s ↦ (WithLp.toLp 2 ![-Real.sin (s / ρ), Real.cos (s / ρ)] :
        EuclideanSpace ℝ (Fin 2))) =
      fun s ↦ (-Real.sin (s / ρ)) • (WithLp.toLp 2 ![1, 0]) +
        (Real.cos (s / ρ)) • (WithLp.toLp 2 ![0, 1]) := by
    ext s k; fin_cases k <;> simp
  rw [heq, toLp_fin_two_eq (-(Real.cos (t / ρ) / ρ)) (-(Real.sin (t / ρ) / ρ))]
  have hdiv : HasDerivAt (fun s : ℝ ↦ s / ρ) (1 / ρ) t := by
    simpa using (hasDerivAt_id t).div_const ρ
  have h1 : HasDerivAt (fun s ↦ -Real.sin (s / ρ)) (-(Real.cos (t / ρ) / ρ)) t := by
    have h := ((Real.hasDerivAt_sin (t / ρ)).comp t hdiv).neg
    have hmul : -(Real.cos (t / ρ) * (1 / ρ)) = -(Real.cos (t / ρ) / ρ) := by field_simp
    exact hmul ▸ h
  have h2 : HasDerivAt (fun s ↦ Real.cos (s / ρ)) (-(Real.sin (t / ρ) / ρ)) t := by
    have h := (Real.hasDerivAt_cos (t / ρ)).comp t hdiv
    have hmul : -Real.sin (t / ρ) * (1 / ρ) = -(Real.sin (t / ρ) / ρ) := by field_simp
    exact hmul ▸ h
  exact (h1.smul_const _).add (h2.smul_const _)

private lemma lipschitzWith_circleTangent {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith (1 / ρ).toNNReal
      (fun s ↦ (WithLp.toLp 2 ![-Real.sin (s / ρ), Real.cos (s / ρ)] :
        EuclideanSpace ℝ (Fin 2))) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (hasDerivAt_circleTangent hρ.ne' t).differentiableAt) fun t ↦ ?_
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
    (hasDerivAt_circleTangent hρ.ne' t).deriv, norm_toLp_fin_two_eq_sqrt]
  have hsq : (-(Real.cos (t / ρ) / ρ)) ^ 2 + (-(Real.sin (t / ρ) / ρ)) ^ 2 = (1 / ρ) ^ 2 := by
    have htrig : Real.cos (t / ρ) ^ 2 + Real.sin (t / ρ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
    field_simp [hρ.ne']
    exact htrig
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma bijOn_circleCurve_sphere (x₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ) :
    Set.BijOn (fun t ↦ x₀ + WithLp.toLp 2 ![ρ * Real.cos (t / ρ), ρ * Real.sin (t / ρ)])
      (Set.Ico 0 (2 * Real.pi * ρ)) (Metric.sphere x₀ ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t _
    simp only [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left]
    exact norm_circlePoint hρ.le (t / ρ)
  · intro t₁ ht₁ t₂ ht₂ heq
    have heq' : (WithLp.toLp 2 ![ρ * Real.cos (t₁ / ρ), ρ * Real.sin (t₁ / ρ)] :
        EuclideanSpace ℝ (Fin 2)) =
        WithLp.toLp 2 ![ρ * Real.cos (t₂ / ρ), ρ * Real.sin (t₂ / ρ)] := add_left_cancel heq
    have hcos : Real.cos (t₁ / ρ) = Real.cos (t₂ / ρ) :=
      mul_left_cancel₀ hρ.ne' (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq')
    have hsin : Real.sin (t₁ / ρ) = Real.sin (t₂ / ρ) :=
      mul_left_cancel₀ hρ.ne' (congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) heq')
    have hcmap : circleMap 0 1 (t₁ / ρ) = circleMap 0 1 (t₂ / ρ) := by
      simp only [circleMap, zero_add, Complex.ofReal_one, one_mul]
      rw [Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I, hcos, hsin]
    have ht₁_lt : t₁ / ρ < 2 * Real.pi := (div_lt_iff₀ hρ).mpr ht₁.2
    have ht₂_lt : t₂ / ρ < 2 * Real.pi := (div_lt_iff₀ hρ).mpr ht₂.2
    have hdist : |(t₁ / ρ) - (t₂ / ρ)| < 2 * Real.pi :=
      abs_sub_lt_iff.mpr ⟨by linarith [div_nonneg ht₂.1 hρ.le],
        by linarith [div_nonneg ht₁.1 hρ.le]⟩
    exact (div_left_inj₀ hρ.ne').mp (eq_of_circleMap_eq one_ne_zero hdist hcmap)
  · intro y hy
    have hynorm : ‖y - x₀‖ = ρ := mem_sphere_iff_norm.mp hy
    let v : EuclideanSpace ℝ (Fin 2) := y - x₀
    let z : ℂ := ⟨v 0, v 1⟩
    have hznorm : ‖z‖ = ρ := by
      rw [← Real.sqrt_sq (norm_nonneg z), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        ← sq, ← sq]
      have hvnorm : v 0 ^ 2 + v 1 ^ 2 = ρ ^ 2 := by
        rw [← hynorm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      rw [hvnorm, Real.sqrt_sq hρ.le]
    have hv0 : v 0 = ρ * Real.cos (Complex.arg z) := by
      have h := Complex.norm_mul_cos_arg z; rw [hznorm] at h; exact h.symm
    have hv1 : v 1 = ρ * Real.sin (Complex.arg z) := by
      have h := Complex.norm_mul_sin_arg z; rw [hznorm] at h; exact h.symm
    let φ : ℝ := Complex.arg z
    let θ : ℝ := if 0 ≤ φ then φ else φ + 2 * Real.pi
    have hθ_nonneg : 0 ≤ θ := by
      dsimp [θ]; split_ifs <;> linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]
    have hθ_lt : θ < 2 * Real.pi := by
      dsimp [θ]; split_ifs <;> linarith [Complex.arg_le_pi z, Real.pi_pos]
    have hcos_θ : Real.cos θ = Real.cos φ := by
      dsimp [θ]; split_ifs <;> simp [Real.cos_add_two_pi]
    have hsin_θ : Real.sin θ = Real.sin φ := by
      dsimp [θ]; split_ifs <;> simp [Real.sin_add_two_pi]
    refine ⟨ρ * θ, ⟨mul_nonneg hρ.le hθ_nonneg, ?_⟩, ?_⟩
    · calc ρ * θ < ρ * (2 * Real.pi) := mul_lt_mul_of_pos_left hθ_lt hρ
        _ = 2 * Real.pi * ρ := by ring
    · have ht_div : (ρ * θ) / ρ = θ := mul_div_cancel_left₀ θ hρ.ne'
      have hy0 : x₀ 0 + ρ * Real.cos φ = y 0 := by rw [← hv0]; dsimp [v]; ring
      have hy1 : x₀ 1 + ρ * Real.sin φ = y 1 := by rw [← hv1]; dsimp [v]; ring
      ext k
      fin_cases k
      · simp [ht_div, hcos_θ, hy0]
      · simp [ht_div, hsin_θ, hy1]

/-! ### 1. Planar convex arc-length curves -/

/-- A closed unit-speed planar curve `r : ℝ → EuclideanSpace ℝ (Fin 2)` on `[0, T]` parameterizing
the boundary `frontier convexBody` of a full-dimensional compact convex body `convexBody ⊆ D`. -/
@[ext]
structure PlanarConvexCurve (D : Set (EuclideanSpace ℝ (Fin 2))) where
  /-- Period (arc length) of the closed curve. -/
  T : ℝ
  /-- Positivity of the period `T`. -/
  hT : 0 < T
  /-- Ambient unit-speed parameterization of the closed convex boundary curve. -/
  curve : ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Periodicity `curve 0 = curve T`. -/
  closed : curve 0 = curve T
  /-- Unit-speed parameterization on `[0, T]`. -/
  unitSpeed : HasUnitSpeedOn curve (Set.Icc 0 T)
  /-- Unit tangent norm at differentiable interior points of `(0, T)`. -/
  unitDeriv : ∀ t ∈ Set.Ioo 0 T, DifferentiableAt ℝ curve t → ‖deriv curve t‖ = 1
  /-- Planar full-dimensional convex body enclosed by the curve. -/
  convexBody : Set (EuclideanSpace ℝ (Fin 2))
  /-- Full-dimensional convex body witness (`Convex ℝ ∧ IsCompact ∧ (interior _).Nonempty`). -/
  isConvexBody : IsConvexBody convexBody
  /-- Containment of the convex body inside `D`. -/
  subset_domain : convexBody ⊆ D
  /-- Bijectivity of `curve` from `[0, T)` onto `frontier convexBody`. -/
  bijOn_frontier : Set.BijOn curve (Set.Ico 0 T) (frontier convexBody)

namespace PlanarConvexCurve

variable {D : Set (EuclideanSpace ℝ (Fin 2))}

/-- Compactness of `r.convexBody`. -/
theorem isCompact_convexBody (r : PlanarConvexCurve D) : IsCompact r.convexBody :=
  r.isConvexBody.isCompact

/-- Convexity of `r.convexBody`. -/
theorem convex_convexBody (r : PlanarConvexCurve D) : Convex ℝ r.convexBody :=
  r.isConvexBody.convex

/-- Nonempty interior of `r.convexBody`. -/
theorem nonempty_interior_convexBody (r : PlanarConvexCurve D) :
    (interior r.convexBody).Nonempty :=
  r.isConvexBody.nonempty_interior

/-- The frontier of `r.convexBody` is contained in `r.convexBody`. -/
theorem frontier_subset_convexBody (r : PlanarConvexCurve D) :
    frontier r.convexBody ⊆ r.convexBody :=
  frontier_subset_closure.trans r.isCompact_convexBody.isClosed.closure_eq.subset

/-- On `[0, r.T)`, `r.curve` maps into `frontier r.convexBody`. -/
theorem mapsTo_frontier (r : PlanarConvexCurve D) :
    Set.MapsTo r.curve (Set.Ico 0 r.T) (frontier r.convexBody) :=
  r.bijOn_frontier.mapsTo

/-- On `[0, r.T]`, `r.curve` maps into `r.convexBody`. -/
theorem mapsTo_convexBody (r : PlanarConvexCurve D) :
    Set.MapsTo r.curve (Set.Icc 0 r.T) r.convexBody := by
  intro t ht
  by_cases hlt : t < r.T
  · exact r.frontier_subset_convexBody (r.mapsTo_frontier ⟨ht.1, hlt⟩)
  · have heq : t = r.T := le_antisymm ht.2 (not_lt.mp hlt)
    rw [heq, ← r.closed]
    exact r.frontier_subset_convexBody (r.mapsTo_frontier ⟨le_rfl, r.hT⟩)

/-- On `[0, r.T]`, `r.curve` maps into the ambient domain `D`. -/
theorem mapsTo (r : PlanarConvexCurve D) : Set.MapsTo r.curve (Set.Icc 0 r.T) D :=
  r.mapsTo_convexBody.mono_right r.subset_domain

/-- Every point `r.curve t` for `t ∈ [0, r.T]` lies in `D`. -/
theorem mem_domain (r : PlanarConvexCurve D) {t : ℝ} (ht : t ∈ Set.Icc 0 r.T) :
    r.curve t ∈ D :=
  r.mapsTo ht

/-- `r.curve` is injective on the half-open period `[0, r.T)`. -/
theorem injOn (r : PlanarConvexCurve D) : Set.InjOn r.curve (Set.Ico 0 r.T) :=
  r.bijOn_frontier.injOn

/-- `r.curve` maps `[0, r.T)` surjectively onto `frontier r.convexBody`. -/
theorem surjOn (r : PlanarConvexCurve D) :
    Set.SurjOn r.curve (Set.Ico 0 r.T) (frontier r.convexBody) :=
  r.bijOn_frontier.surjOn

/-- The image of `[0, r.T)` under `r.curve` equals `frontier r.convexBody`. -/
theorem image_Ico (r : PlanarConvexCurve D) :
    r.curve '' Set.Ico 0 r.T = frontier r.convexBody :=
  r.bijOn_frontier.image_eq

/-- The image of `[0, r.T]` under `r.curve` equals `frontier r.convexBody`. -/
theorem image_Icc (r : PlanarConvexCurve D) :
    r.curve '' Set.Icc 0 r.T = frontier r.convexBody := by
  apply Set.Subset.antisymm
  · rintro y ⟨t, ht, rfl⟩
    by_cases hlt : t < r.T
    · exact r.mapsTo_frontier ⟨ht.1, hlt⟩
    · have heq : t = r.T := le_antisymm ht.2 (not_lt.mp hlt)
      rw [heq, ← r.closed]
      exact r.mapsTo_frontier ⟨le_rfl, r.hT⟩
  · exact r.image_Ico.symm.subset.trans (Set.image_mono Set.Ico_subset_Icc_self)

/-- A planar convex arc-length curve is `1`-Lipschitz on `[0, r.T]`. -/
theorem lipschitzOnWith (r : PlanarConvexCurve D) :
    LipschitzOnWith 1 r.curve (Set.Icc 0 r.T) :=
  HasConstantSpeedOnWith.lipschitzOnWith r.unitSpeed

/-- A planar convex arc-length curve is continuous on `[0, r.T]`. -/
theorem continuousOn (r : PlanarConvexCurve D) :
    ContinuousOn r.curve (Set.Icc 0 r.T) :=
  r.lipschitzOnWith.continuousOn

/-- The total variation of `r.curve` on `[0, r.T]` equals `ENNReal.ofReal r.T`. -/
theorem eVariationOn_eq (r : PlanarConvexCurve D) :
    eVariationOn r.curve (Set.Icc 0 r.T) = ENNReal.ofReal r.T := by
  have h := r.unitSpeed (Set.left_mem_Icc.mpr r.hT.le) (Set.right_mem_Icc.mpr r.hT.le)
  simpa only [Set.inter_self, NNReal.coe_one, one_mul, sub_zero] using h

/-- Domain monotonicity for `Convex.PlanarConvexCurve`: an inclusion `D ⊆ D'` embeds
`PlanarConvexCurve D` into `PlanarConvexCurve D'`. -/
def mono {D D' : Set (EuclideanSpace ℝ (Fin 2))} (hD : D ⊆ D')
    (r : PlanarConvexCurve D) : PlanarConvexCurve D' where
  T := r.T
  hT := r.hT
  curve := r.curve
  closed := r.closed
  unitSpeed := r.unitSpeed
  unitDeriv := r.unitDeriv
  convexBody := r.convexBody
  isConvexBody := r.isConvexBody
  subset_domain := r.subset_domain.trans hD
  bijOn_frontier := r.bijOn_frontier

@[simp]
theorem mono_T {D D' : Set (EuclideanSpace ℝ (Fin 2))} (hD : D ⊆ D')
    (r : PlanarConvexCurve D) : (r.mono hD).T = r.T := rfl

@[simp]
theorem mono_curve {D D' : Set (EuclideanSpace ℝ (Fin 2))} (hD : D ⊆ D')
    (r : PlanarConvexCurve D) : (r.mono hD).curve = r.curve := rfl

@[simp]
theorem mono_convexBody {D D' : Set (EuclideanSpace ℝ (Fin 2))} (hD : D ⊆ D')
    (r : PlanarConvexCurve D) : (r.mono hD).convexBody = r.convexBody := rfl

/-! ### 2. Explicit planar circle curves -/

/-- Counterclockwise arc-length parameterization of the circle of center `x₀` and radius `ρ > 0`
as an element of `Convex.PlanarConvexCurve D`, whenever `Metric.closedBall x₀ ρ ⊆ D`. -/
noncomputable def circle (x₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hsub : Metric.closedBall x₀ ρ ⊆ D) :
    PlanarConvexCurve D where
  T := 2 * Real.pi * ρ
  hT := by positivity
  curve := fun t ↦ x₀ + WithLp.toLp 2 ![ρ * Real.cos (t / ρ), ρ * Real.sin (t / ρ)]
  closed := by simp [hρ.ne']
  unitSpeed := by
    refine hasUnitSpeedOn_Icc_of_contDiff_norm_deriv_eq_one
      (contDiff_circleCurve x₀ ρ) (fun t ↦ ?_) 0 (2 * Real.pi * ρ)
    rw [(hasDerivAt_circleCurve x₀ hρ.ne' t).deriv]
    exact norm_circleTangent (t / ρ)
  unitDeriv := fun t _ _ ↦ by
    rw [(hasDerivAt_circleCurve x₀ hρ.ne' t).deriv]
    exact norm_circleTangent (t / ρ)
  convexBody := Metric.closedBall x₀ ρ
  isConvexBody := Convex.isConvexBody_closedBall x₀ hρ
  subset_domain := hsub
  bijOn_frontier := by
    rw [frontier_closedBall x₀ hρ.ne']
    exact bijOn_circleCurve_sphere x₀ hρ

@[simp]
theorem circle_T (x₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hsub : Metric.closedBall x₀ ρ ⊆ D) :
    (circle x₀ hρ hsub).T = 2 * Real.pi * ρ := rfl

@[simp]
theorem circle_apply (x₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hsub : Metric.closedBall x₀ ρ ⊆ D) (t : ℝ) :
    (circle x₀ hρ hsub).curve t =
      x₀ + WithLp.toLp 2 ![ρ * Real.cos (t / ρ), ρ * Real.sin (t / ρ)] := rfl

@[simp]
theorem circle_convexBody (x₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hsub : Metric.closedBall x₀ ρ ⊆ D) :
    (circle x₀ hρ hsub).convexBody = Metric.closedBall x₀ ρ := rfl

/-- Derivative formula along `Convex.PlanarConvexCurve.circle`. -/
theorem circle_deriv (x₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hsub : Metric.closedBall x₀ ρ ⊆ D) (t : ℝ) :
    deriv (circle x₀ hρ hsub).curve t =
      WithLp.toLp 2 ![-Real.sin (t / ρ), Real.cos (t / ρ)] :=
  (hasDerivAt_circleCurve x₀ hρ.ne' t).deriv

/-- Derivative total variation bound on `Convex.PlanarConvexCurve.circle`. -/
theorem circle_eDerivVariationOn_le (x₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hsub : Metric.closedBall x₀ ρ ⊆ D) :
    Analysis.eDerivVariationOn (circle x₀ hρ hsub).curve 0 (2 * Real.pi * ρ) ≤
      ENNReal.ofReal (2 * Real.pi) := by
  have hle := eDerivVariationOn_le_of_eqOn_lipschitzWith (a := 0) (b := 2 * Real.pi * ρ)
    (lipschitzWith_circleTangent hρ) fun t _ ↦ circle_deriv x₀ hρ hsub t
  have hprod : ((1 / ρ).toNNReal : ℝ≥0∞) * ENNReal.ofReal (2 * Real.pi * ρ - 0) =
      ENNReal.ofReal (2 * Real.pi) := by
    rw [sub_zero, ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  exact hle.trans_eq hprod

/-- Every `Convex.PlanarConvexCurve.circle` has finite derivative total variation. -/
theorem circle_eDerivVariationOn_lt_top (x₀ : EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hρ : 0 < ρ)
    {D : Set (EuclideanSpace ℝ (Fin 2))} (hsub : Metric.closedBall x₀ ρ ⊆ D) :
    Analysis.eDerivVariationOn (circle x₀ hρ hsub).curve 0 (2 * Real.pi * ρ) < ⊤ :=
  (circle_eDerivVariationOn_le x₀ hρ hsub).trans_lt ENNReal.ofReal_lt_top

/-- Every nonempty open subset `D ⊆ EuclideanSpace ℝ (Fin 2)` admits a planar convex arc-length
curve. -/
theorem exists_of_isOpen {D : Set (EuclideanSpace ℝ (Fin 2))} (hne : D.Nonempty)
    (hopen : IsOpen D) : Nonempty (PlanarConvexCurve D) := by
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  exact ⟨circle x₀ (half_pos hr_pos)
    ((Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_ball)⟩

end PlanarConvexCurve

end Convex
