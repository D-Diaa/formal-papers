/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.ConvexBoundary.PlanarConvexCurve
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Polar Angle Lift and Supporting Half-Planes for Planar Convex Curves

Continuous polar angle lifting, winding number `±2π` monotonicity, and left supporting-half-plane
characterization at points of differentiability for closed unit-speed boundaries of planar convex
bodies (`Convex.PlanarConvexCurve`).

## Main declarations

* `Convex.planarToComplex`, `Convex.planarToComplex_apply`, `Convex.norm_planarToComplex`,
  `Convex.planarToComplex_injective`: continuous `ℝ`-linear isometry
  `EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ`.
* `Convex.PlanarConvexCurve.norm_sub_interior_ge`: lower bound on boundary distance from an
  inscribed ball center.
* `Convex.PlanarConvexCurve.exists_monotone_angle_lift`: existence of a strictly monotone
  continuous polar angle lift around an interior point with total change `±2π`.
* `Convex.PlanarConvexCurve.supporting_halfplane_of_strictMonoOn`: supporting left half-plane at
  every differentiability point of a positively oriented planar convex boundary.
-/

@[expose] public section

open scoped ENNReal NNReal Topology
open Filter Metric Set

namespace Convex

/-! ### 1. Complex identification and elementary angle/chord helpers -/

/-- Continuous ℝ-linear isometry identifying `EuclideanSpace ℝ (Fin 2)` with `ℂ`. -/
noncomputable def planarToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ ⟨x 0, x 1⟩
      map_add' := fun x y ↦ by apply Complex.ext <;> simp
      map_smul' := fun c x ↦ by apply Complex.ext <;> simp }

private noncomputable abbrev toComplex (x : EuclideanSpace ℝ (Fin 2)) : ℂ := planarToComplex x

private lemma toComplex_apply (x : EuclideanSpace ℝ (Fin 2)) : toComplex x = ⟨x 0, x 1⟩ := rfl

private lemma toComplex_add (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplex (x + y) = toComplex x + toComplex y :=
  planarToComplex.map_add x y

private lemma toComplex_sub (x y : EuclideanSpace ℝ (Fin 2)) :
    toComplex (x - y) = toComplex x - toComplex y :=
  planarToComplex.map_sub x y

private lemma toComplex_neg (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex (-x) = -toComplex x :=
  planarToComplex.map_neg x

private lemma toComplex_smul (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    toComplex (c • x) = (c : ℂ) * toComplex x := by
  simpa only [Complex.real_smul] using planarToComplex.map_smul c x

private lemma norm_toComplex (x : EuclideanSpace ℝ (Fin 2)) : ‖toComplex x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [toComplex_apply, ← sq]

private lemma toComplex_injective : Function.Injective toComplex := by
  intro x y hxy
  ext k
  fin_cases k
  · exact congrArg Complex.re hxy
  · exact congrArg Complex.im hxy

private noncomputable def ofComplex (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.re, z.im]

private lemma toComplex_ofComplex (z : ℂ) : toComplex (ofComplex z) = z := by
  apply Complex.ext <;> rfl

private lemma norm_ofComplex (z : ℂ) : ‖ofComplex z‖ = ‖z‖ := by
  rw [← norm_toComplex, toComplex_ofComplex]

/-! ### 2. Continuous angle lift and winding number ±2π -/

private lemma exists_interior_ball {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) :
    ∃ p₀ ∈ interior r.convexBody, ∃ δ₀ > 0, Metric.ball p₀ δ₀ ⊆ interior r.convexBody := by
  obtain ⟨p₀, hp₀⟩ := r.nonempty_interior_convexBody
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀
  exact ⟨p₀, hp₀, δ₀, hδ₀, hball⟩

private lemma norm_sub_interior_ge {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) {p₀ : EuclideanSpace ℝ (Fin 2)} {δ₀ : ℝ}
    (hball : Metric.ball p₀ δ₀ ⊆ interior r.convexBody)
    {t : ℝ} (ht : t ∈ Set.Icc 0 r.T) :
    δ₀ ≤ ‖r.curve t - p₀‖ := by
  have hnot_int : r.curve t ∉ interior r.convexBody := by
    have hfront : r.curve t ∈ frontier r.convexBody := by
      by_cases hlt : t < r.T
      · exact r.mapsTo_frontier ⟨ht.1, hlt⟩
      · have heq : t = r.T := le_antisymm ht.2 (not_lt.mp hlt)
        rw [heq, ← r.closed]
        exact r.mapsTo_frontier ⟨le_rfl, r.hT⟩
    exact hfront.2
  by_contra! hlt
  exact hnot_int (hball (Metric.mem_ball.mpr (by simpa [dist_eq_norm] using hlt)))

private lemma exists_continuous_angle_lift {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) {p₀ : EuclideanSpace ℝ (Fin 2)} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hball : Metric.ball p₀ δ₀ ⊆ interior r.convexBody) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧
      ∀ t ∈ Set.Icc 0 r.T,
        toComplex (r.curve t - p₀) =
          (‖toComplex (r.curve t - p₀)‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
  let clamp : ℝ → ℝ := fun t ↦ max 0 (min r.T t)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Set.Icc 0 r.T := fun t ↦
    ⟨le_max_left 0 _, max_le r.hT.le (min_le_left r.T t)⟩
  have hclamp_eq : ∀ t ∈ Set.Icc 0 r.T, clamp t = t := fun t ht ↦ by
    dsimp [clamp]; rw [min_eq_right ht.2, max_eq_right ht.1]
  let g : ℂ → ℂ := fun w ↦ toComplex (r.curve (clamp w.re) - p₀)
  have hg_cont : ContinuousOn g Set.univ := by
    have hz_cont : ContinuousOn (fun t ↦ toComplex (r.curve t - p₀)) (Set.Icc 0 r.T) :=
      planarToComplex.continuous.comp_continuousOn (r.continuousOn.sub continuousOn_const)
    have hre_cont : Continuous (fun w : ℂ ↦ clamp w.re) :=
      continuous_const.max (continuous_const.min Complex.continuous_re)
    exact (hz_cont.comp_continuous hre_cont (fun w ↦ hclamp_mem w.re)).continuousOn
  have hg_ne : (0 : ℂ) ∉ g '' Set.univ := by
    rintro ⟨w, _, hw⟩
    have hnorm : δ₀ ≤ ‖g w‖ := by
      dsimp [g]
      rw [norm_toComplex]
      exact norm_sub_interior_ge r hball (hclamp_mem w.re)
    rw [hw, norm_zero] at hnorm
    linarith
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) :=
    @SimplyConnectedSpace.ofContractible _ _ (convex_univ.contractibleSpace Set.univ_nonempty)
  obtain ⟨F, hF_cont, hF_exp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ hg_cont hg_ne
  have hF_cont' : Continuous F := continuousOn_univ.mp hF_cont
  refine ⟨fun t ↦ (F (t : ℂ)).im,
    Complex.continuous_im.comp (hF_cont'.comp Complex.continuous_ofReal), fun t ht ↦ ?_⟩
  have hexp : Complex.exp (F (t : ℂ)) = toComplex (r.curve t - p₀) := by
    have h1 := hF_exp (Set.mem_univ (t : ℂ))
    simp only [Function.comp_apply, g, Complex.ofReal_re, hclamp_eq t ht] at h1
    exact h1
  have hdecomp : F (t : ℂ) = ((F (t : ℂ)).re : ℂ) + (((F (t : ℂ)).im : ℂ) * Complex.I) := by
    simpa [mul_comm] using (Complex.re_add_im (F (t : ℂ))).symm
  have hnorm : ‖toComplex (r.curve t - p₀)‖ = Real.exp (F (t : ℂ)).re := by
    rw [← hexp, Complex.norm_exp]
  rw [hnorm, Complex.ofReal_exp, ← Complex.exp_add, ← hdecomp, hexp]

private lemma unit_radial_injOn_aux {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ interior r.convexBody)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hball : Metric.ball p₀ δ₀ ⊆ interior r.convexBody)
    {θ : ℝ → ℝ}
    (hθ_eq : ∀ t ∈ Set.Icc 0 r.T,
      toComplex (r.curve t - p₀) =
        (‖toComplex (r.curve t - p₀)‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I))
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Ico 0 r.T) (hs₂ : s₂ ∈ Set.Ico 0 r.T)
    (hu : Complex.exp ((θ s₁ : ℂ) * Complex.I) = Complex.exp ((θ s₂ : ℂ) * Complex.I))
    (hlt : ‖toComplex (r.curve s₁ - p₀)‖ < ‖toComplex (r.curve s₂ - p₀)‖) : False := by
  let a : ℝ := ‖toComplex (r.curve s₁ - p₀)‖
  let b : ℝ := ‖toComplex (r.curve s₂ - p₀)‖
  have ha_pos : 0 < a := by
    have h1 := norm_sub_interior_ge r hball (Set.Ico_subset_Icc_self hs₁)
    dsimp [a]
    rw [norm_toComplex]
    linarith
  have hb_pos : 0 < b := lt_trans ha_pos hlt
  let lam : ℝ := a / b
  have hlam_pos : 0 < lam := div_pos ha_pos hb_pos
  have hlam_lt : lam < 1 := (div_lt_one hb_pos).mpr hlt
  let y : EuclideanSpace ℝ (Fin 2) := (1 - lam) • p₀ + lam • r.curve s₂
  have hy_int : y ∈ interior r.convexBody :=
    r.convex_convexBody.combo_interior_self_mem_interior hp₀
      (r.mapsTo_convexBody (Set.Ico_subset_Icc_self hs₂))
      (sub_pos.mpr hlam_lt) hlam_pos.le (sub_add_cancel 1 lam)
  have hy_sub : y - p₀ = lam • (r.curve s₂ - p₀) := by
    dsimp [y]; module
  have hto : toComplex (y - p₀) = toComplex (r.curve s₁ - p₀) := by
    rw [hy_sub, toComplex_smul,
      hθ_eq s₂ (Set.Ico_subset_Icc_self hs₂), hθ_eq s₁ (Set.Ico_subset_Icc_self hs₁), ← hu]
    dsimp [lam, a, b]
    rw [Complex.ofReal_div]
    have hb_ne : (‖toComplex (r.curve s₂ - p₀)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
    field_simp [hb_ne]
  have hy_eq : y = r.curve s₁ := by
    have h1 := toComplex_injective hto
    exact sub_left_inj.mp h1
  rw [hy_eq] at hy_int
  exact (r.mapsTo_frontier hs₁).2 hy_int

private lemma unit_radial_injOn {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ interior r.convexBody)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hball : Metric.ball p₀ δ₀ ⊆ interior r.convexBody)
    {θ : ℝ → ℝ}
    (hθ_eq : ∀ t ∈ Set.Icc 0 r.T,
      toComplex (r.curve t - p₀) =
        (‖toComplex (r.curve t - p₀)‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) :
    Set.InjOn (fun t ↦ Complex.exp ((θ t : ℂ) * Complex.I)) (Set.Ico 0 r.T) := by
  intro t₁ ht₁ t₂ ht₂ hu
  dsimp only at hu
  rcases lt_trichotomy ‖toComplex (r.curve t₁ - p₀)‖ ‖toComplex (r.curve t₂ - p₀)‖ with
    hlt | heq | hgt
  · exact False.elim (unit_radial_injOn_aux r hp₀ hδ₀ hball hθ_eq ht₁ ht₂ hu hlt)
  · have hz : toComplex (r.curve t₁ - p₀) = toComplex (r.curve t₂ - p₀) := by
      rw [hθ_eq t₁ (Set.Ico_subset_Icc_self ht₁), hθ_eq t₂ (Set.Ico_subset_Icc_self ht₂), heq, hu]
    have hcurve : r.curve t₁ = r.curve t₂ := sub_left_inj.mp (toComplex_injective hz)
    exact r.injOn ht₁ ht₂ hcurve
  · exact False.elim (unit_radial_injOn_aux r hp₀ hδ₀ hball hθ_eq ht₂ ht₁ hu.symm hgt)

private lemma unit_radial_surjOn {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ interior r.convexBody)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hball : Metric.ball p₀ δ₀ ⊆ interior r.convexBody)
    {θ : ℝ → ℝ}
    (hθ_eq : ∀ t ∈ Set.Icc 0 r.T,
      toComplex (r.curve t - p₀) =
        (‖toComplex (r.curve t - p₀)‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) :
    Set.SurjOn (fun t ↦ Complex.exp ((θ t : ℂ) * Complex.I)) (Set.Ico 0 r.T)
      (Metric.sphere (0 : ℂ) 1) := by
  intro w₀ hw₀
  have hw₀_norm : ‖w₀‖ = 1 := mem_sphere_zero_iff_norm.mp hw₀
  let v₀ : EuclideanSpace ℝ (Fin 2) := ofComplex w₀
  have hv₀_norm : ‖v₀‖ = 1 := by rw [norm_ofComplex, hw₀_norm]
  let S : Set ℝ := {s : ℝ | 0 ≤ s ∧ p₀ + s • v₀ ∈ r.convexBody}
  have hS_ne : S.Nonempty := ⟨0, le_rfl, by simpa using interior_subset hp₀⟩
  have hS_closed : IsClosed S := by
    have h1 : S = Set.Ici 0 ∩ (fun s : ℝ ↦ p₀ + s • v₀) ⁻¹' r.convexBody := rfl
    rw [h1]
    exact isClosed_Ici.inter
      (r.isCompact_convexBody.isClosed.preimage
        (continuous_const.add (continuous_id.smul continuous_const)))
  have hS_bdd : BddAbove S := by
    obtain ⟨R, hR⟩ := r.isCompact_convexBody.isBounded.subset_closedBall p₀
    refine ⟨R, fun s hs ↦ ?_⟩
    have hmem : p₀ + s • v₀ ∈ Metric.closedBall p₀ R := hR hs.2
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs.1, hv₀_norm, mul_one] at hmem
    exact hmem
  let s_max : ℝ := sSup S
  have hs_max_mem : s_max ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  let q : EuclideanSpace ℝ (Fin 2) := p₀ + s_max • v₀
  have hq_not_int : q ∉ interior r.convexBody := by
    intro hq_int
    obtain ⟨ε, hε, hε_ball⟩ := Metric.isOpen_iff.mp isOpen_interior q hq_int
    have hmem_S : s_max + ε / 2 ∈ S := by
      refine ⟨by linarith [hs_max_mem.1], interior_subset (hε_ball ?_)⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : p₀ + (s_max + ε / 2) • v₀ - q = (ε / 2) • v₀ := by
        dsimp [q]; module
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), hv₀_norm, mul_one]
      linarith
    have hle := le_csSup hS_bdd hmem_S
    linarith
  have hq_front : q ∈ frontier r.convexBody := by
    rw [r.isCompact_convexBody.isClosed.frontier_eq]
    exact ⟨hs_max_mem.2, hq_not_int⟩
  obtain ⟨t, ht, hqt⟩ := r.surjOn hq_front
  refine ⟨t, ht, ?_⟩
  have hz_eq : toComplex (r.curve t - p₀) = (s_max : ℂ) * w₀ := by
    rw [hqt]
    dsimp [q]
    rw [add_sub_cancel_left, toComplex_smul, toComplex_ofComplex]
  have hnorm_eq : ‖toComplex (r.curve t - p₀)‖ = s_max := by
    rw [hz_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_max_mem.1, hw₀_norm, mul_one]
  have hs_pos : 0 < s_max := by
    have h1 := norm_sub_interior_ge r hball (Set.Ico_subset_Icc_self ht)
    rw [← norm_toComplex, hnorm_eq] at h1
    linarith
  have hmul : (s_max : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) = (s_max : ℂ) * w₀ := by
    have h1 := hθ_eq t (Set.Ico_subset_Icc_self ht)
    rw [hnorm_eq] at h1
    exact h1.symm.trans hz_eq
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hs_pos.ne') hmul

private lemma strictMonoOn_of_continuous_injOn {T : ℝ} {θ : ℝ → ℝ}
    (hθ_cont : Continuous θ) (hθ_inj : Set.InjOn θ (Set.Icc 0 T)) (hlt : θ 0 < θ T) :
    StrictMonoOn θ (Set.Icc 0 T) := by
  intro t₁ ht₁ t₂ ht₂ ht₁₂
  by_contra! hle
  have hlt21 : θ t₂ < θ t₁ := lt_of_le_of_ne hle (fun h ↦ ht₁₂.ne (hθ_inj ht₂ ht₁ h).symm)
  by_cases h02 : θ t₂ < θ 0
  · obtain ⟨s, hs, hse⟩ := intermediate_value_Icc ht₂.2 hθ_cont.continuousOn ⟨h02.le, hlt.le⟩
    have hs_mem : s ∈ Set.Icc 0 T := ⟨ht₂.1.trans hs.1, hs.2⟩
    have hs0 : s = 0 := hθ_inj hs_mem ⟨le_rfl, ht₁.1.trans (ht₁₂.le.trans ht₂.2)⟩ hse
    linarith [ht₁.1, hs.1]
  · push Not at h02
    have h02_lt : θ 0 < θ t₂ := lt_of_le_of_ne h02 fun h ↦ by
      have ht20 : 0 = t₂ := hθ_inj ⟨le_rfl, ht₁.1.trans (ht₁₂.le.trans ht₂.2)⟩ ht₂ h
      linarith [ht₁.1]
    obtain ⟨s, hs, hse⟩ := intermediate_value_Icc ht₁.1 hθ_cont.continuousOn ⟨h02_lt.le, hlt21.le⟩
    have hs_mem : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans (ht₁₂.le.trans ht₂.2)⟩
    have hst2 : s = t₂ := hθ_inj hs_mem ht₂ hse
    linarith [hs.2]

private lemma angle_lift_monotone_and_winding {T : ℝ} (hT : 0 < T) {θ : ℝ → ℝ}
    (hθ_cont : Continuous θ)
    (hθ_inj : Set.InjOn (fun t ↦ Complex.exp ((θ t : ℂ) * Complex.I)) (Set.Ico 0 T))
    (hθ_surj : Set.SurjOn (fun t ↦ Complex.exp ((θ t : ℂ) * Complex.I)) (Set.Ico 0 T)
      (Metric.sphere (0 : ℂ) 1))
    (hθ_closed : Complex.exp ((θ T : ℂ) * Complex.I) = Complex.exp ((θ 0 : ℂ) * Complex.I)) :
    (StrictMonoOn θ (Set.Icc 0 T) ∧ θ T = θ 0 + 2 * Real.pi) ∨
      (StrictAntiOn θ (Set.Icc 0 T) ∧ θ T = θ 0 - 2 * Real.pi) := by
  have hinj_off : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ ≤ T → (t₁, t₂) ≠ (0, T) →
      θ t₁ ≠ θ t₂ := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂ hne hθ
    by_cases ht₂_lt : t₂ < T
    · have ht₁_lt : t₁ < T := ht₁₂.trans ht₂_lt
      have hu : Complex.exp ((θ t₁ : ℂ) * Complex.I) = Complex.exp ((θ t₂ : ℂ) * Complex.I) := by
        rw [hθ]
      have heq := hθ_inj ⟨ht₁, ht₁_lt⟩ ⟨ht₁.trans ht₁₂.le, ht₂_lt⟩ hu
      exact ht₁₂.ne heq
    · have ht₂_eq : t₂ = T := le_antisymm ht₂ (not_lt.mp ht₂_lt)
      have ht₁_pos : 0 < t₁ := by
        by_contra! hle
        exact hne (Prod.ext (le_antisymm hle ht₁) ht₂_eq)
      have ht₁_lt : t₁ < T := ht₁₂.trans_le ht₂
      have hu : Complex.exp ((θ t₁ : ℂ) * Complex.I) = Complex.exp ((θ 0 : ℂ) * Complex.I) := by
        rw [hθ, ht₂_eq, hθ_closed]
      exact ht₁_pos.ne' (hθ_inj ⟨ht₁, ht₁_lt⟩ ⟨le_rfl, hT⟩ hu)
  have hne_ends : θ 0 ≠ θ T := by
    intro heq_ends
    have hnot_const : ∃ t₀ ∈ Set.Icc 0 T, θ t₀ ≠ θ 0 := by
      by_contra! hconst
      have hmem_sph : -Complex.exp ((θ 0 : ℂ) * Complex.I) ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_neg, Complex.norm_exp_ofReal_mul_I]
      obtain ⟨t, ht, ht_eq⟩ := hθ_surj hmem_sph
      dsimp only at ht_eq
      rw [hconst t (Set.Ico_subset_Icc_self ht)] at ht_eq
      have hz0 : Complex.exp ((θ 0 : ℂ) * Complex.I) = 0 :=
        CharZero.eq_neg_self_iff.mp ht_eq
      exact Complex.exp_ne_zero _ hz0
    obtain ⟨t₀, ht₀, ht₀_ne⟩ := hnot_const
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀.1 (fun h ↦ ht₀_ne (h ▸ rfl))
    have ht₀_lt : t₀ < T := lt_of_le_of_ne ht₀.2 (fun h ↦ ht₀_ne (h ▸ heq_ends.symm))
    rcases lt_or_gt_of_ne ht₀_ne with hlt | hgt
    · let y : ℝ := (θ t₀ + θ 0) / 2
      have hy1 : θ t₀ < y := by dsimp [y]; linarith
      have hy2 : y < θ 0 := by dsimp [y]; linarith
      obtain ⟨s₁, hs₁, hs₁_eq⟩ :=
        intermediate_value_Icc' ht₀_pos.le hθ_cont.continuousOn ⟨hy1.le, hy2.le⟩
      obtain ⟨s₂, hs₂, hs₂_eq⟩ :=
        intermediate_value_Icc ht₀_lt.le hθ_cont.continuousOn ⟨hy1.le, (heq_ends ▸ hy2).le⟩
      have hs₁_lt : s₁ < t₀ := lt_of_le_of_ne hs₁.2 fun h ↦ by
        rw [h] at hs₁_eq; linarith
      have hs₂_gt : t₀ < s₂ := lt_of_le_of_ne hs₂.1 fun h ↦ by
        rw [← h] at hs₂_eq; linarith
      have hs₂_lt : s₂ < T := lt_of_le_of_ne hs₂.2 fun h ↦ by
        rw [h, ← heq_ends] at hs₂_eq; linarith
      exact hinj_off s₁ s₂ hs₁.1 (hs₁_lt.trans hs₂_gt) hs₂.2
        (fun h ↦ hs₂_lt.ne (congrArg Prod.snd h)) (hs₁_eq.trans hs₂_eq.symm)
    · let y : ℝ := (θ 0 + θ t₀) / 2
      have hy1 : θ 0 < y := by dsimp [y]; linarith
      have hy2 : y < θ t₀ := by dsimp [y]; linarith
      obtain ⟨s₁, hs₁, hs₁_eq⟩ :=
        intermediate_value_Icc ht₀_pos.le hθ_cont.continuousOn ⟨hy1.le, hy2.le⟩
      obtain ⟨s₂, hs₂, hs₂_eq⟩ :=
        intermediate_value_Icc' ht₀_lt.le hθ_cont.continuousOn ⟨(heq_ends ▸ hy1).le, hy2.le⟩
      have hs₁_lt : s₁ < t₀ := lt_of_le_of_ne hs₁.2 fun h ↦ by
        rw [h] at hs₁_eq; linarith
      have hs₂_gt : t₀ < s₂ := lt_of_le_of_ne hs₂.1 fun h ↦ by
        rw [← h] at hs₂_eq; linarith
      have hs₂_lt : s₂ < T := lt_of_le_of_ne hs₂.2 fun h ↦ by
        rw [h, ← heq_ends] at hs₂_eq; linarith
      exact hinj_off s₁ s₂ hs₁.1 (hs₁_lt.trans hs₂_gt) hs₂.2
        (fun h ↦ hs₂_lt.ne (congrArg Prod.snd h)) (hs₁_eq.trans hs₂_eq.symm)
  have hθ_injOn : Set.InjOn θ (Set.Icc 0 T) := by
    intro t₁ ht₁ t₂ ht₂ hθ
    rcases lt_trichotomy t₁ t₂ with hlt | heq | hgt
    · by_cases hpair : (t₁, t₂) = (0, T)
      · have h0 : t₁ = 0 := congrArg Prod.fst hpair
        have hT' : t₂ = T := congrArg Prod.snd hpair
        rw [h0, hT'] at hθ
        exact False.elim (hne_ends hθ)
      · exact False.elim (hinj_off t₁ t₂ ht₁.1 hlt ht₂.2 hpair hθ)
    · exact heq
    · by_cases hpair : (t₂, t₁) = (0, T)
      · have h0 : t₂ = 0 := congrArg Prod.fst hpair
        have hT' : t₁ = T := congrArg Prod.snd hpair
        rw [h0, hT'] at hθ
        exact False.elim (hne_ends hθ.symm)
      · exact False.elim (hinj_off t₂ t₁ ht₂.1 hgt ht₁.2 hpair hθ.symm)
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hθ_closed
  have hk_real : θ T = θ 0 + (k : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hk
    have hrhs : ((θ 0 : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)).im =
        θ 0 + (k : ℝ) * (2 * Real.pi) := by
      have hrewrite : (θ 0 : ℂ) * Complex.I + (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) =
          (((θ 0 + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) := by
        push_cast; ring
      rw [hrewrite, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
        Complex.I_im, mul_one, mul_zero, add_zero]
    rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_one, mul_zero, add_zero, hrhs] at him
    exact him
  rcases lt_or_gt_of_ne hne_ends with h0T | hT0
  · left
    refine ⟨strictMonoOn_of_continuous_injOn hθ_cont hθ_injOn h0T, ?_⟩
    have hle_two_pi : θ T ≤ θ 0 + 2 * Real.pi := by
      by_contra! hgt
      obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc hT.le hθ_cont.continuousOn
        ⟨by linarith [Real.pi_pos], hgt.le⟩
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ by linarith [Real.pi_pos, h ▸ hteq])
      have ht_lt : t < T := lt_of_le_of_ne ht.2 (fun h ↦ by linarith [h ▸ hteq])
      have hu : Complex.exp ((θ t : ℂ) * Complex.I) = Complex.exp ((θ 0 : ℂ) * Complex.I) := by
        rw [hteq, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, add_mul,
          Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      exact ht_pos.ne' (hθ_inj ⟨ht.1, ht_lt⟩ ⟨le_rfl, hT⟩ hu)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
    have hk_le : (k : ℝ) ≤ (1 : ℤ) := by norm_num; nlinarith [Real.pi_pos]
    have hk_int_pos : (0 : ℤ) < k := Int.cast_pos.mp hk_pos
    have hk_int_le : k ≤ 1 := Int.cast_le.mp hk_le
    have hk1 : k = 1 := by omega
    rw [hk_real, hk1]
    simp
  · right
    have hneg_inj : Set.InjOn (fun t ↦ -θ t) (Set.Icc 0 T) :=
      fun t₁ ht₁ t₂ ht₂ h ↦ hθ_injOn ht₁ ht₂ (neg_inj.mp h)
    have hneg_mono : StrictMonoOn (fun t ↦ -θ t) (Set.Icc 0 T) :=
      strictMonoOn_of_continuous_injOn hθ_cont.neg hneg_inj (neg_lt_neg hT0)
    refine ⟨fun t₁ ht₁ t₂ ht₂ h ↦ neg_lt_neg_iff.mp (hneg_mono ht₁ ht₂ h), ?_⟩
    have hge_two_pi : θ 0 - 2 * Real.pi ≤ θ T := by
      by_contra! hlt
      obtain ⟨t, ht, hteq⟩ := intermediate_value_Icc' hT.le hθ_cont.continuousOn
        ⟨hlt.le, by linarith [Real.pi_pos]⟩
      have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (fun h ↦ by linarith [Real.pi_pos, h ▸ hteq])
      have ht_lt : t < T := lt_of_le_of_ne ht.2 (fun h ↦ by linarith [h ▸ hteq])
      have hu : Complex.exp ((θ t : ℂ) * Complex.I) = Complex.exp ((θ 0 : ℂ) * Complex.I) := by
        rw [hteq, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, sub_mul,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      exact ht_pos.ne' (hθ_inj ⟨ht.1, ht_lt⟩ ⟨le_rfl, hT⟩ hu)
    have hk_neg : (k : ℝ) < 0 := by nlinarith [Real.pi_pos]
    have hk_ge : ((-1 : ℤ) : ℝ) ≤ (k : ℝ) := by norm_num; nlinarith [Real.pi_pos]
    have hk_int_neg : k < 0 := Int.cast_lt_zero.mp hk_neg
    have hk_int_ge : -1 ≤ k := Int.cast_le.mp hk_ge
    have hk1 : k = -1 := by omega
    rw [hk_real, hk1]
    push_cast
    ring

/-! ### 3. Supporting half-plane and positive angular speed -/

private lemma not_exists_mem_interior_and_mem_convexBody_opp_sign
    {D : Set (EuclideanSpace ℝ (Fin 2))} (r : PlanarConvexCurve D)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 r.T) (hd : DifferentiableAt ℝ r.curve t)
    {p₁ x : EuclideanSpace ℝ (Fin 2)} (hp₁ : p₁ ∈ interior r.convexBody)
    (hx : x ∈ r.convexBody)
    (hopp : (star (toComplex (deriv r.curve t)) * toComplex (p₁ - r.curve t)).im *
      (star (toComplex (deriv r.curve t)) * toComplex (x - r.curve t)).im < 0) : False := by
  let w : ℂ := toComplex (deriv r.curve t)
  have hw_norm : ‖w‖ = 1 := by
    dsimp [w]; rw [norm_toComplex, r.unitDeriv t ht hd]
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (star w * toComplex (z - r.curve t)).im
  change φ p₁ * φ x < 0 at hopp
  have hden_pos : 0 < |φ p₁| + |φ x| := by
    by_contra! hle
    have hp1_0 : φ p₁ = 0 := abs_nonpos_iff.mp (by linarith [abs_nonneg (φ p₁), abs_nonneg (φ x)])
    rw [hp1_0, zero_mul] at hopp
    exact lt_irrefl 0 hopp
  let a : ℝ := |φ x| / (|φ p₁| + |φ x|)
  let b : ℝ := |φ p₁| / (|φ p₁| + |φ x|)
  have ha_pos : 0 < a := div_pos (abs_pos.mpr (right_ne_zero_of_mul hopp.ne)) hden_pos
  have hb_pos : 0 < b := div_pos (abs_pos.mpr (left_ne_zero_of_mul hopp.ne)) hden_pos
  have hab : a + b = 1 := by
    dsimp [a, b]; rw [← add_div, add_comm |φ x|, div_self hden_pos.ne']
  have hφ_zero : a * φ p₁ + b * φ x = 0 := by
    dsimp [a, b]
    rcases mul_neg_iff.mp hopp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [abs_of_pos h1, abs_of_neg h2]; ring
    · rw [abs_of_neg h1, abs_of_pos h2]; ring
  let y : EuclideanSpace ℝ (Fin 2) := a • p₁ + b • x
  have hy_int : y ∈ interior r.convexBody :=
    r.convex_convexBody.combo_interior_self_mem_interior hp₁ hx ha_pos hb_pos.le hab
  have hy_sub : y - r.curve t = a • (p₁ - r.curve t) + b • (x - r.curve t) := by
    have hr_eq : r.curve t = (a + b) • r.curve t := by rw [hab, one_smul]
    dsimp [y]
    conv_lhs => rhs; rw [hr_eq]
    module
  have hy_φ : φ y = 0 := by
    change (star w * toComplex (y - r.curve t)).im = 0
    rw [hy_sub, toComplex_add, toComplex_smul, toComplex_smul, mul_add,
      mul_left_comm (star w) (a : ℂ), mul_left_comm (star w) (b : ℂ),
      Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul]
    exact hφ_zero
  let c : ℝ := (star w * toComplex (y - r.curve t)).re
  have hstar_mul : star w * toComplex (y - r.curve t) = (c : ℂ) := by
    apply Complex.ext
    · rfl
    · rw [Complex.ofReal_im]; exact hy_φ
  have hy_line : y - r.curve t = c • deriv r.curve t := by
    apply toComplex_injective
    have hw_conj : w * star w = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm, one_pow,
        Complex.ofReal_one]
    calc toComplex (y - r.curve t)
        = (w * star w) * toComplex (y - r.curve t) := by rw [hw_conj, one_mul]
      _ = w * (star w * toComplex (y - r.curve t)) := mul_assoc _ _ _
      _ = w * (c : ℂ) := by rw [hstar_mul]
      _ = (c : ℂ) * w := mul_comm _ _
      _ = toComplex (c • deriv r.curve t) := (toComplex_smul c (deriv r.curve t)).symm
  have hc_ne : c ≠ 0 := by
    intro hc0
    rw [hc0, zero_smul, sub_eq_zero] at hy_line
    rw [hy_line] at hy_int
    exact (r.mapsTo_frontier ⟨ht.1.le, ht.2⟩).2 hy_int
  obtain ⟨ε, hε, hball_y⟩ := Metric.isOpen_iff.mp isOpen_interior y hy_int
  let κ : ℝ := ε / (2 * |c|)
  have hκ_pos : 0 < κ := by positivity
  obtain ⟨δ₁, hδ₁, hslope⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd.hasDerivAt.tendsto_slope κ hκ_pos
  let m : ℝ := min (δ₁ / 2) (min (|c| / 2) (min (t / 2) ((r.T - t) / 2)))
  have hm_pos : 0 < m := by
    have ht1 : 0 < t := ht.1
    have ht2 : 0 < r.T - t := sub_pos.mpr ht.2
    have hc_abs : 0 < |c| := abs_pos.mpr hc_ne
    dsimp [m]
    positivity
  let h : ℝ := if 0 < c then m else -m
  have hh_abs : |h| = m := by
    dsimp [h]; split_ifs <;> simp [abs_of_pos hm_pos]
  have hh_ne : h ≠ 0 := abs_pos.mp (hh_abs ▸ hm_pos)
  let lam : ℝ := h / c
  have hlam_eq : lam = m / |c| := by
    dsimp [lam, h]
    split_ifs with hc_pos
    · rw [abs_of_pos hc_pos]
    · have hc_neg : c < 0 := lt_of_le_of_ne (not_lt.mp hc_pos) hc_ne
      rw [abs_of_neg hc_neg, div_neg, neg_div]
  have hlam_pos : 0 < lam := by rw [hlam_eq]; positivity
  have hlam_lt : lam < 1 := by
    rw [hlam_eq, div_lt_one (abs_pos.mpr hc_ne)]
    exact ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (abs_pos.mpr hc_ne))
  have hth_mem : t + h ∈ Set.Ico 0 r.T := by
    have hm_t : m ≤ t / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hm_Tt : m ≤ (r.T - t) / 2 :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hle_abs : -m ≤ h ∧ h ≤ m := abs_le.mp hh_abs.le
    refine ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hslope_lt : ‖h⁻¹ • (r.curve (t + h) - r.curve t) - deriv r.curve t‖ < κ := by
    have hdist : dist (t + h) t < δ₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, hh_abs]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ₁)
    have hne_t : t + h ≠ t := by simp [hh_ne]
    simpa [slope_def_module, dist_eq_norm] using hslope hne_t hdist
  have herr_lt : ‖r.curve (t + h) - (r.curve t + h • deriv r.curve t)‖ < lam * (ε / 2) := by
    have hfac : r.curve (t + h) - (r.curve t + h • deriv r.curve t) =
        h • (h⁻¹ • (r.curve (t + h) - r.curve t) - deriv r.curve t) := by
      rw [smul_sub, smul_inv_smul₀ hh_ne]
      module
    rw [hfac, norm_smul, Real.norm_eq_abs, hh_abs]
    calc m * ‖h⁻¹ • (r.curve (t + h) - r.curve t) - deriv r.curve t‖
        < m * κ := mul_lt_mul_of_pos_left hslope_lt hm_pos
      _ = lam * (ε / 2) := by rw [hlam_eq]; dsimp [κ]; ring
  let y' : EuclideanSpace ℝ (Fin 2) :=
    y + lam⁻¹ • (r.curve (t + h) - (r.curve t + h • deriv r.curve t))
  have hy'_int : y' ∈ interior r.convexBody := by
    refine hball_y (Metric.mem_ball.mpr ?_)
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hlam_pos.le)]
    calc lam⁻¹ * ‖r.curve (t + h) - (r.curve t + h • deriv r.curve t)‖
        < lam⁻¹ * (lam * (ε / 2)) := mul_lt_mul_of_pos_left herr_lt (inv_pos.mpr hlam_pos)
      _ = ε / 2 := by field_simp [hlam_pos.ne']
      _ < ε := half_lt_self hε
  have hcombo_eq : (1 - lam) • r.curve t + lam • y' = r.curve (t + h) := by
    have hy_eq' : y = r.curve t + c • deriv r.curve t := eq_add_of_sub_eq' hy_line
    have hlam_c : lam * c = h := div_mul_cancel₀ h hc_ne
    dsimp [y']
    rw [smul_add, smul_inv_smul₀ hlam_pos.ne', hy_eq', smul_add, smul_smul, hlam_c]
    module
  have hr_int : r.curve (t + h) ∈ interior r.convexBody := by
    rw [← hcombo_eq]
    exact r.convex_convexBody.combo_self_interior_mem_interior
      (r.mapsTo_convexBody ⟨ht.1.le, ht.2.le⟩) hy'_int (sub_pos.mpr hlam_lt).le hlam_pos
      (sub_add_cancel 1 lam)
  exact (r.mapsTo_frontier hth_mem).2 hr_int

private lemma deriv_angle_eq {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) {p₀ : EuclideanSpace ℝ (Fin 2)} {δ₀ : ℝ}
    (hδ₀ : 0 < δ₀) (hball : Metric.ball p₀ δ₀ ⊆ interior r.convexBody)
    {θ : ℝ → ℝ} (hθ_cont : Continuous θ)
    (hθ_eq : ∀ s ∈ Set.Icc 0 r.T,
      toComplex (r.curve s - p₀) =
        (‖toComplex (r.curve s - p₀)‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 r.T) (hd : DifferentiableAt ℝ r.curve t) :
    HasDerivAt θ
      ((star (toComplex (deriv r.curve t)) * toComplex (p₀ - r.curve t)).im /
        ‖toComplex (r.curve t - p₀)‖ ^ 2) t := by
  let z : ℝ → ℂ := fun s ↦ toComplex (r.curve s - p₀)
  let ζ : ℝ → ℂ := fun s ↦ z s * star (z t)
  have hz_norm_pos : 0 < ‖z t‖ := by
    have h1 := norm_sub_interior_ge r hball (Set.Ioo_subset_Icc_self ht)
    dsimp [z]; rw [norm_toComplex]; linarith
  have hζ_t : ζ t = ((‖z t‖ ^ 2 : ℝ) : ℂ) := by
    change z t * (starRingEnd ℂ) (z t) = _
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hζ_t_re : (ζ t).re = ‖z t‖ ^ 2 := by rw [hζ_t, Complex.ofReal_re]
  have hζ_t_im : (ζ t).im = 0 := by rw [hζ_t, Complex.ofReal_im]
  have hz_deriv : HasDerivAt z (toComplex (deriv r.curve t)) t :=
    planarToComplex.hasFDerivAt.comp_hasDerivAt t (hd.hasDerivAt.sub_const p₀)
  have hζ_deriv : HasDerivAt ζ (toComplex (deriv r.curve t) * star (z t)) t :=
    hz_deriv.mul_const (star (z t))
  have hζ_cont : ContinuousAt (fun s ↦ (ζ s).re) t :=
    Complex.continuous_re.continuousAt.comp hζ_deriv.continuousAt
  obtain ⟨δ₁, hδ₁, hre_pos⟩ :=
    Metric.tendsto_nhds_nhds.mp hζ_cont ((ζ t).re / 2) (by rw [hζ_t_re]; positivity)
  obtain ⟨δ₂, hδ₂, hθ_close⟩ :=
    Metric.tendsto_nhds_nhds.mp hθ_cont.continuousAt (Real.pi / 4) (by positivity)
  let δ : ℝ := min δ₁ (min δ₂ (min t (r.T - t)))
  have hδ : 0 < δ := by
    have ht1 : 0 < t := ht.1
    have ht2 : 0 < r.T - t := sub_pos.mpr ht.2
    dsimp [δ]; positivity
  have hev : θ =ᶠ[𝓝 t] fun s ↦ θ t + Real.arctan ((ζ s).im / (ζ s).re) := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds t hδ) fun s hs ↦ ?_
    have hs_dist : |s - t| < δ := by simpa [Real.dist_eq] using Metric.mem_ball.mp hs
    have hs_Icc : s ∈ Set.Icc 0 r.T := by
      have h1 : |s - t| < t := hs_dist.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _)))
      have h2 : |s - t| < r.T - t := hs_dist.trans_le ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_right _ _)))
      obtain ⟨ha, hb⟩ := abs_sub_lt_iff.mp h1
      obtain ⟨hc, hd'⟩ := abs_sub_lt_iff.mp h2
      exact ⟨by linarith, by linarith⟩
    have hs_re : 0 < (ζ s).re := by
      have h1 : |(ζ s).re - (ζ t).re| < (ζ t).re / 2 :=
        by simpa [Real.dist_eq] using hre_pos (by
          rw [Real.dist_eq]; exact hs_dist.trans_le (min_le_left _ _))
      have hpos_t : 0 < (ζ t).re := by rw [hζ_t_re]; positivity
      linarith [(abs_sub_lt_iff.mp h1).2]
    have hs_ang : |θ s - θ t| < Real.pi / 4 := by
      simpa [Real.dist_eq] using hθ_close (by
        rw [Real.dist_eq]
        exact hs_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hs_norm_pos : 0 < ‖z s‖ := by
      have h1 := norm_sub_interior_ge r hball hs_Icc
      dsimp [z]; rw [norm_toComplex]; linarith
    have hζ_polar :
        ζ s = ((‖z s‖ * ‖z t‖ : ℝ) : ℂ) * Complex.exp (((θ s - θ t : ℝ) : ℂ) * Complex.I) := by
      have hconj_t : star (z t) = (‖z t‖ : ℂ) * Complex.exp ((-(θ t : ℝ) : ℂ) * Complex.I) := by
        have h1 := congrArg star (hθ_eq t (Set.Ioo_subset_Icc_self ht))
        change star (z t) = star ((‖z t‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I)) at h1
        rw [Complex.star_def, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
          map_mul, Complex.conj_ofReal, Complex.conj_I] at h1
        rw [Complex.star_def, h1]
        congr 2
        ring
      have hzs : z s = (‖z s‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I) := hθ_eq s hs_Icc
      calc ζ s = z s * star (z t) := rfl
        _ = ((‖z s‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I)) *
              ((‖z t‖ : ℂ) * Complex.exp ((-(θ t : ℝ) : ℂ) * Complex.I)) :=
              congrArg₂ (· * ·) hzs hconj_t
        _ = ((‖z s‖ * ‖z t‖ : ℝ) : ℂ) *
              (Complex.exp ((θ s : ℂ) * Complex.I) *
                Complex.exp ((-(θ t : ℝ) : ℂ) * Complex.I)) := by push_cast; ring
        _ = ((‖z s‖ * ‖z t‖ : ℝ) : ℂ) *
              Complex.exp (((θ s - θ t : ℝ) : ℂ) * Complex.I) := by
              rw [← Complex.exp_add]
              congr 2
              push_cast
              ring
    have harg_eq : Complex.arg (ζ s) = θ s - θ t := by
      rw [hζ_polar, Complex.arg_real_mul _ (mul_pos hs_norm_pos hz_norm_pos),
        Complex.arg_exp_mul_I, toIocMod_eq_self]
      rw [two_mul, neg_add_cancel_left]
      obtain ⟨h1, h2⟩ := abs_lt.mp hs_ang
      exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have htan : (ζ s).im / (ζ s).re = Real.tan (θ s - θ t) := by
      rw [← harg_eq, Complex.tan_arg]
    have harctan : Real.arctan ((ζ s).im / (ζ s).re) = θ s - θ t := by
      rw [htan]
      obtain ⟨h1, h2⟩ := abs_lt.mp hs_ang
      exact Real.arctan_tan (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    linarith
  have hre_deriv : HasDerivAt (fun s ↦ (ζ s).re)
      (toComplex (deriv r.curve t) * star (z t)).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hζ_deriv
  have him_deriv : HasDerivAt (fun s ↦ (ζ s).im)
      (toComplex (deriv r.curve t) * star (z t)).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hζ_deriv
  have hdiv_deriv : HasDerivAt (fun s ↦ (ζ s).im / (ζ s).re)
      (((toComplex (deriv r.curve t) * star (z t)).im * (ζ t).re -
        (ζ t).im * (toComplex (deriv r.curve t) * star (z t)).re) / (ζ t).re ^ 2) t :=
    him_deriv.div hre_deriv (by rw [hζ_t_re]; positivity)
  have harctan_comp : HasDerivAt (fun s ↦ Real.arctan ((ζ s).im / (ζ s).re))
      ((1 + ((ζ t).im / (ζ t).re) ^ 2)⁻¹ *
        (((toComplex (deriv r.curve t) * star (z t)).im * (ζ t).re -
          (ζ t).im * (toComplex (deriv r.curve t) * star (z t)).re) / (ζ t).re ^ 2)) t := by
    have h1 := (Real.hasDerivAt_arctan ((ζ t).im / (ζ t).re)).comp t hdiv_deriv
    simpa [Function.comp_def, one_div] using h1
  have harctan_deriv : HasDerivAt (fun s ↦ θ t + Real.arctan ((ζ s).im / (ζ s).re))
      ((1 + ((ζ t).im / (ζ t).re) ^ 2)⁻¹ *
        (((toComplex (deriv r.curve t) * star (z t)).im * (ζ t).re -
          (ζ t).im * (toComplex (deriv r.curve t) * star (z t)).re) / (ζ t).re ^ 2)) t :=
    harctan_comp.const_add (θ t)
  have hderiv_val : (1 + ((ζ t).im / (ζ t).re) ^ 2)⁻¹ *
      (((toComplex (deriv r.curve t) * star (z t)).im * (ζ t).re -
        (ζ t).im * (toComplex (deriv r.curve t) * star (z t)).re) / (ζ t).re ^ 2) =
      (star (toComplex (deriv r.curve t)) * toComplex (p₀ - r.curve t)).im /
        ‖toComplex (r.curve t - p₀)‖ ^ 2 := by
    rw [hζ_t_im, hζ_t_re, zero_div]
    have him_eq : (toComplex (deriv r.curve t) * star (z t)).im =
        (star (toComplex (deriv r.curve t)) * toComplex (p₀ - r.curve t)).im := by
      have hconj := Complex.conj_im
        (star (toComplex (deriv r.curve t)) * toComplex (p₀ - r.curve t))
      rw [← Complex.star_def, star_mul, star_star] at hconj
      have hz_neg : star (z t) = -star (toComplex (p₀ - r.curve t)) := by
        change star (toComplex (r.curve t - p₀)) = _
        rw [← neg_sub p₀ (r.curve t), toComplex_neg, star_neg]
      rw [hz_neg, mul_neg, Complex.neg_im, mul_comm (toComplex (deriv r.curve t)), hconj]
      ring
    rw [him_eq]
    have hnorm_z : ‖z t‖ = ‖toComplex (r.curve t - p₀)‖ := rfl
    rw [hnorm_z]
    have hne : ‖toComplex (r.curve t - p₀)‖ ≠ 0 := hz_norm_pos.ne'
    field_simp [hne]
    ring
  rw [hderiv_val] at harctan_deriv
  exact harctan_deriv.congr_of_eventuallyEq hev

private lemma supporting_halfplane_of_strictMonoOn
    {D : Set (EuclideanSpace ℝ (Fin 2))} (r : PlanarConvexCurve D)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ interior r.convexBody)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hball : Metric.ball p₀ δ₀ ⊆ interior r.convexBody)
    {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (hθ_mono : StrictMonoOn θ (Set.Icc 0 r.T))
    (hθ_eq : ∀ s ∈ Set.Icc 0 r.T,
      toComplex (r.curve s - p₀) =
        (‖toComplex (r.curve s - p₀)‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 r.T) (hd : DifferentiableAt ℝ r.curve t) :
    0 < (star (toComplex (deriv r.curve t)) * toComplex (p₀ - r.curve t)).im ∧
      ∀ x ∈ r.convexBody,
        0 ≤ (star (toComplex (deriv r.curve t)) * toComplex (x - r.curve t)).im := by
  let w : ℂ := toComplex (deriv r.curve t)
  have hw_norm : ‖w‖ = 1 := by dsimp [w]; rw [norm_toComplex, r.unitDeriv t ht hd]
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (star w * toComplex (z - r.curve t)).im
  have hderiv_θ := deriv_angle_eq r hδ₀ hball hθ_cont hθ_eq ht hd
  have hderiv_nonneg : 0 ≤ φ p₀ / ‖toComplex (r.curve t - p₀)‖ ^ 2 := by
    have hmem_nhds : Set.Icc 0 r.T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    have hge : ∀ᶠ s in 𝓝[≠] t, 0 ≤ slope θ t s := by
      filter_upwards [nhdsWithin_le_nhds hmem_nhds, self_mem_nhdsWithin] with s hs_icc hs_ne
      rw [slope_def_field]
      rcases lt_or_gt_of_ne (Set.mem_compl_singleton_iff.mp hs_ne) with hs_lt | hs_gt
      · exact div_nonneg_of_nonpos
          (sub_nonpos.mpr (hθ_mono.monotoneOn hs_icc ⟨ht.1.le, ht.2.le⟩ hs_lt.le))
          (sub_neg.mpr hs_lt).le
      · exact div_nonneg
          (sub_nonneg.mpr (hθ_mono.monotoneOn ⟨ht.1.le, ht.2.le⟩ hs_icc hs_gt.le))
          (sub_pos.mpr hs_gt).le
    exact ge_of_tendsto hderiv_θ.tendsto_slope hge
  have hnorm_pos : 0 < ‖toComplex (r.curve t - p₀)‖ ^ 2 := by
    have h1 := norm_sub_interior_ge r hball (Set.Ioo_subset_Icc_self ht)
    rw [norm_toComplex]
    have h2 : 0 < ‖r.curve t - p₀‖ := by linarith
    positivity
  have hp₀_nonneg : 0 ≤ φ p₀ := by
    have hmul := mul_nonneg hderiv_nonneg hnorm_pos.le
    rwa [div_mul_cancel₀ _ hnorm_pos.ne'] at hmul
  have hp₀_ne : φ p₀ ≠ 0 := by
    intro hp₀_zero
    let n₀ : EuclideanSpace ℝ (Fin 2) := ofComplex (Complex.I * w)
    have hn₀_norm : ‖n₀‖ = 1 := by
      dsimp [n₀]; rw [norm_ofComplex, norm_mul, Complex.norm_I, hw_norm, mul_one]
    let p_plus : EuclideanSpace ℝ (Fin 2) := p₀ + (δ₀ / 2) • n₀
    let p_minus : EuclideanSpace ℝ (Fin 2) := p₀ - (δ₀ / 2) • n₀
    have hp_plus_int : p_plus ∈ interior r.convexBody := by
      refine hball (Metric.mem_ball.mpr ?_)
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by positivity),
        hn₀_norm, mul_one]
      linarith
    have hp_minus_mem : p_minus ∈ r.convexBody := by
      refine interior_subset (hball (Metric.mem_ball.mpr ?_))
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (by positivity), hn₀_norm, mul_one]
      linarith
    have hw_conj : star w * w = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hw_norm,
        one_pow, Complex.ofReal_one]
    have hφ_plus : φ p_plus = δ₀ / 2 := by
      change (star w * toComplex (p_plus - r.curve t)).im = δ₀ / 2
      have hsub : p_plus - r.curve t = (p₀ - r.curve t) + (δ₀ / 2) • n₀ := by dsimp [p_plus]; module
      rw [hsub, toComplex_add, toComplex_smul, mul_add, Complex.add_im]
      have h0 : (star w * toComplex (p₀ - r.curve t)).im = 0 := hp₀_zero
      rw [h0, zero_add, toComplex_ofComplex]
      have halg : star w * (((δ₀ / 2 : ℝ) : ℂ) * (Complex.I * w)) =
          ((δ₀ / 2 : ℝ) : ℂ) * Complex.I * (star w * w) := by ring
      rw [halg, hw_conj, mul_one, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    have hφ_minus : φ p_minus = -(δ₀ / 2) := by
      change (star w * toComplex (p_minus - r.curve t)).im = -(δ₀ / 2)
      have hsub : p_minus - r.curve t = (p₀ - r.curve t) - (δ₀ / 2) • n₀ := by
        dsimp [p_minus]; module
      rw [hsub, toComplex_sub, toComplex_smul, mul_sub, Complex.sub_im]
      have h0 : (star w * toComplex (p₀ - r.curve t)).im = 0 := hp₀_zero
      rw [h0, zero_sub, toComplex_ofComplex]
      have halg : star w * (((δ₀ / 2 : ℝ) : ℂ) * (Complex.I * w)) =
          ((δ₀ / 2 : ℝ) : ℂ) * Complex.I * (star w * w) := by ring
      rw [halg, hw_conj, mul_one, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero]
    have hopp : φ p_plus * φ p_minus < 0 := by
      rw [hφ_plus, hφ_minus]
      nlinarith
    exact not_exists_mem_interior_and_mem_convexBody_opp_sign r ht hd hp_plus_int hp_minus_mem hopp
  have hp₀_pos : 0 < φ p₀ := lt_of_le_of_ne hp₀_nonneg hp₀_ne.symm
  refine ⟨hp₀_pos, fun x hx ↦ ?_⟩
  by_contra! hx_neg
  exact not_exists_mem_interior_and_mem_convexBody_opp_sign r ht hd hp₀ hx
    (mul_neg_of_pos_of_neg hp₀_pos hx_neg)

/-- Re-expression of `planarToComplex` in coordinates. -/
theorem planarToComplex_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planarToComplex x = ⟨x 0, x 1⟩ := rfl

/-- `planarToComplex` preserves Euclidean norms. -/
@[simp]
theorem norm_planarToComplex (x : EuclideanSpace ℝ (Fin 2)) :
    ‖planarToComplex x‖ = ‖x‖ :=
  norm_toComplex x

/-- `planarToComplex` is injective. -/
theorem planarToComplex_injective : Function.Injective planarToComplex :=
  toComplex_injective

/-- Every point on a planar convex boundary lies at distance at least `δ₀` from the center of any
inscribed ball `Metric.ball p₀ δ₀ ⊆ interior r.convexBody`. -/
theorem PlanarConvexCurve.norm_sub_interior_ge {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) {p₀ : EuclideanSpace ℝ (Fin 2)} {δ₀ : ℝ}
    (hball : Metric.ball p₀ δ₀ ⊆ interior r.convexBody) {t : ℝ} (ht : t ∈ Set.Icc 0 r.T) :
    δ₀ ≤ ‖r.curve t - p₀‖ :=
  Convex.norm_sub_interior_ge r hball ht

/-- **Monotone continuous angle lift**: for every planar convex curve `r : PlanarConvexCurve D`,
there exists an interior ball `Metric.ball p₀ δ₀ ⊆ interior r.convexBody` and a continuous polar
angle lift `θ : ℝ → ℝ` around `p₀` that is either strictly increasing with total increment `+2π`
or strictly decreasing with total increment `-2π` on `[0, r.T]`. -/
theorem PlanarConvexCurve.exists_monotone_angle_lift {D : Set (EuclideanSpace ℝ (Fin 2))}
    (r : PlanarConvexCurve D) :
    ∃ (p₀ : EuclideanSpace ℝ (Fin 2)) (_ : p₀ ∈ interior r.convexBody)
      (δ₀ : ℝ) (_ : 0 < δ₀) (_ : Metric.ball p₀ δ₀ ⊆ interior r.convexBody)
      (θ : ℝ → ℝ),
      Continuous θ ∧
      (∀ s ∈ Set.Icc 0 r.T,
        planarToComplex (r.curve s - p₀) =
          (‖planarToComplex (r.curve s - p₀)‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I)) ∧
      ((StrictMonoOn θ (Set.Icc 0 r.T) ∧ θ r.T = θ 0 + 2 * Real.pi) ∨
        (StrictAntiOn θ (Set.Icc 0 r.T) ∧ θ r.T = θ 0 - 2 * Real.pi)) := by
  obtain ⟨p₀, hp₀, δ₀, hδ₀, hball⟩ := exists_interior_ball r
  obtain ⟨θ, hθ_cont, hθ_eq⟩ := exists_continuous_angle_lift r hδ₀ hball
  have hθ_inj := unit_radial_injOn r hp₀ hδ₀ hball hθ_eq
  have hθ_surj := unit_radial_surjOn r hp₀ hδ₀ hball hθ_eq
  have hθ_closed : Complex.exp ((θ r.T : ℂ) * Complex.I) =
      Complex.exp ((θ 0 : ℂ) * Complex.I) := by
    have hz_eq : planarToComplex (r.curve r.T - p₀) = planarToComplex (r.curve 0 - p₀) := by
      rw [r.closed]
    have hnorm_pos : 0 < ‖planarToComplex (r.curve 0 - p₀)‖ := by
      have h1 := r.norm_sub_interior_ge hball (Set.left_mem_Icc.mpr r.hT.le)
      rw [norm_planarToComplex]
      linarith
    have hmul : (‖planarToComplex (r.curve 0 - p₀)‖ : ℂ) * Complex.exp ((θ r.T : ℂ) * Complex.I) =
        (‖planarToComplex (r.curve 0 - p₀)‖ : ℂ) * Complex.exp ((θ 0 : ℂ) * Complex.I) := by
      calc (‖planarToComplex (r.curve 0 - p₀)‖ : ℂ) * Complex.exp ((θ r.T : ℂ) * Complex.I)
          = (‖planarToComplex (r.curve r.T - p₀)‖ : ℂ) *
              Complex.exp ((θ r.T : ℂ) * Complex.I) := by rw [hz_eq]
        _ = planarToComplex (r.curve r.T - p₀) := (hθ_eq r.T (Set.right_mem_Icc.mpr r.hT.le)).symm
        _ = planarToComplex (r.curve 0 - p₀) := hz_eq
        _ = (‖planarToComplex (r.curve 0 - p₀)‖ : ℂ) * Complex.exp ((θ 0 : ℂ) * Complex.I) :=
              hθ_eq 0 (Set.left_mem_Icc.mpr r.hT.le)
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hnorm_pos.ne') hmul
  exact ⟨p₀, hp₀, δ₀, hδ₀, hball, θ, hθ_cont, hθ_eq,
    angle_lift_monotone_and_winding r.hT hθ_cont hθ_inj hθ_surj hθ_closed⟩

/-- **Supporting half-plane for a positively oriented planar convex curve**: at every point of
differentiability `t ∈ (0, r.T)` of a counterclockwise-oriented `PlanarConvexCurve`, the interior
point `p₀` lies strictly on the left of the tangent ray and the entire convex body lies in the
closed left half-plane. -/
theorem PlanarConvexCurve.supporting_halfplane_of_strictMonoOn
    {D : Set (EuclideanSpace ℝ (Fin 2))} (r : PlanarConvexCurve D)
    {p₀ : EuclideanSpace ℝ (Fin 2)} (hp₀ : p₀ ∈ interior r.convexBody)
    {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hball : Metric.ball p₀ δ₀ ⊆ interior r.convexBody)
    {θ : ℝ → ℝ} (hθ_cont : Continuous θ) (hθ_mono : StrictMonoOn θ (Set.Icc 0 r.T))
    (hθ_eq : ∀ s ∈ Set.Icc 0 r.T,
      planarToComplex (r.curve s - p₀) =
        (‖planarToComplex (r.curve s - p₀)‖ : ℂ) * Complex.exp ((θ s : ℂ) * Complex.I))
    {t : ℝ} (ht : t ∈ Set.Ioo 0 r.T) (hd : DifferentiableAt ℝ r.curve t) :
    0 < (star (planarToComplex (deriv r.curve t)) * planarToComplex (p₀ - r.curve t)).im ∧
      ∀ x ∈ r.convexBody,
        0 ≤ (star (planarToComplex (deriv r.curve t)) * planarToComplex (x - r.curve t)).im :=
  Convex.supporting_halfplane_of_strictMonoOn r hp₀ hδ₀ hball hθ_cont hθ_mono hθ_eq ht hd

end Convex
