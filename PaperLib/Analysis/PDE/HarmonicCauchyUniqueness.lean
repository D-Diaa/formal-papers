/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.C1BoundaryGradient
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic
import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Unique Continuation from Zero Cauchy Data for Harmonic Functions

Unique continuation from zero Cauchy data on a `C¹` boundary patch for harmonic functions in
`EuclideanSpace ℝ (Fin n)` (`n ≥ 1`), proved purely under standard Lean axioms:

1. **Cauchy uniqueness on a `C¹` boundary patch** (`harmonicOnNhd_eqOn_zero_of_cauchy_zero`):
   a harmonic function `u` on a connected open set `Ω ⊆ D` (where `D` is a bounded `C¹` domain)
   with continuous gradient extension `g` on `closure Ω` whose value `u` and normal derivative
   `⟪g, ν_D⟫_ℝ` vanish on an open patch `W ∩ frontier D` adjacent to `Ω` (`W ∩ D ⊆ Ω`) vanishes
   identically on `Ω`. The proof combines boundary gradient alignment from
   `PaperLib.Analysis.PDE.C1BoundaryGradient`, weak harmonicity of the zero extension across
   the boundary patch via smooth tubular cutoffs and compactly supported divergence identities,
   Weyl's lemma, and real analyticity of harmonic functions.
2. **Closure vanishing** (`eqOn_zero_closure_of_cauchy_zero`): under the same hypotheses, both
   `u` and its continuous gradient extension `g` vanish identically on `closure Ω`.
3. **Non-degenerate 2D witness** (`exists_cauchy_zero_unitBall2D`): joint satisfiability of all
   hypotheses of `harmonicOnNhd_eqOn_zero_of_cauchy_zero` on the unit disk `ball 0 1 ⊆ ℝ²`.

## Main declarations

* `EllipticPDE.harmonicOnNhd_eqOn_zero_of_cauchy_zero`
* `EllipticPDE.eqOn_zero_closure_of_cauchy_zero`
* `EllipticPDE.exists_cauchy_zero_unitBall2D`

## References

* L. Bourgeois and J. Dardé, *A quasi-reversibility approach to solve the inverse obstacle
  problem*, Inverse Problems and Imaging 4 (2010), 351–377.
* V. Isakov, *Inverse Problems for Partial Differential Equations*, 2nd ed., Springer, 2006.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Springer, 1983.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace EllipticPDE

open Filter InnerProductSpace MeasureTheory Metric Set TauCeti.PDE
open scoped ContDiff ENNReal Gradient Laplacian NNReal RealInnerProductSpace Topology

/-! ### Unique continuation from zero Cauchy data on a `C¹` boundary patch -/

section CauchyUniqueness

private def coordZeroCLM {n : ℕ} (hn : 0 < n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) ⟨0, hn⟩).comp
    (EuclideanSpace.equiv (Fin n) ℝ).toContinuousLinearMap

/-- Smooth 1D transition equal to `0` on `(-∞, 1/2]` and `1` on `[1, ∞)`. -/
private def cutoff1D (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1)

private lemma contDiff_cutoff1D : ContDiff ℝ ∞ cutoff1D :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

private lemma cutoff1D_eq_zero {t : ℝ} (ht : t ≤ 1 / 2) : cutoff1D t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private lemma cutoff1D_eq_one {t : ℝ} (ht : 1 ≤ t) : cutoff1D t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

private lemma cutoff1D_mem_Icc (t : ℝ) : cutoff1D t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma exists_bound_deriv_cutoff1D : ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, |deriv cutoff1D t| ≤ M := by
  have hc : Continuous (deriv cutoff1D) :=
    contDiff_cutoff1D.continuous_deriv (by simp)
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hc.continuousOn (s := Icc (0 : ℝ) 2))
  refine ⟨max M 0, le_max_right _ _, fun t ↦ ?_⟩
  by_cases ht : t ∈ Icc (0 : ℝ) 2
  · exact le_trans (by simpa [Real.norm_eq_abs] using hM t ht) (le_max_left _ _)
  · rw [mem_Icc, not_and_or, not_le, not_le] at ht
    have h0 : deriv cutoff1D t = 0 := by
      rcases ht with hlt | hgt
      · have hev : cutoff1D =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Iio_mem_nhds (hlt.trans (by norm_num : (0 : ℝ) < 1 / 2))] with s hs
          exact cutoff1D_eq_zero hs.le
        rw [hev.deriv_eq, deriv_const]
      · have hev : cutoff1D =ᶠ[𝓝 t] fun _ ↦ (1 : ℝ) := by
          filter_upwards [Ioi_mem_nhds ((by norm_num : (1 : ℝ) < 2).trans hgt)] with s hs
          exact cutoff1D_eq_one hs.le
        rw [hev.deriv_eq, deriv_const]
    rw [h0, abs_zero]
    exact le_max_right _ _

/-- Volume of the boundary strip `{x ∈ K | ε / 2 ≤ Φ x 0 ≤ ε}` is `O(ε)` as `ε → 0⁺`. -/
private lemma volume_chart_strip_le {n : ℕ} (hn : 0 < n)
    {U V K : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hV : IsOpen V) (hK : IsCompact K) (hKU : K ⊆ U) (hΦUV : MapsTo Φ U V)
    (hL : LeftInvOn Ψ Φ U) (hΦcd : ContDiffOn ℝ 1 Φ U) (hΨcd : ContDiffOn ℝ 1 Ψ V) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε : ℝ, 0 < ε →
      volume {x ∈ K | ε / 2 ≤ Φ x ⟨0, hn⟩ ∧ Φ x ⟨0, hn⟩ ≤ ε} ≤ ENNReal.ofReal (C * ε) := by
  have hΦK_cpt : IsCompact (Φ '' K) := hK.image_of_continuousOn (hΦcd.continuousOn.mono hKU)
  have hΦK_V : Φ '' K ⊆ V := (image_mono hKU).trans hΦUV.image_subset
  -- Bound the Jacobian determinant `|(fderiv ℝ Ψ y).det|` on compact `Φ '' K ⊆ V`
  have hdet_cont : ContinuousOn (fun y ↦ |(fderiv ℝ Ψ y).det|) (Φ '' K) := by
    have hf : ContinuousOn (fderiv ℝ Ψ) (Φ '' K) :=
      (hΨcd.continuousOn_fderiv_of_isOpen hV le_rfl).mono hΦK_V
    have hdet : Continuous (fun T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦
        |T.det|) :=
      continuous_abs.comp ContinuousLinearMap.continuous_det
    exact hdet.comp_continuousOn hf
  obtain ⟨MJ, hMJ⟩ := hΦK_cpt.exists_bound_of_continuousOn hdet_cont
  -- Bound the coordinates of `Φ '' K` by `R ≥ 0`
  obtain ⟨R₀, hR₀⟩ := hΦK_cpt.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let C : ℝ := max MJ 0 * (2 * R) ^ (n - 1)
  refine ⟨C, by positivity, fun ε hε ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin n)) :=
    {x ∈ K | ε / 2 ≤ Φ x ⟨0, hn⟩ ∧ Φ x ⟨0, hn⟩ ≤ ε}
  let T : Set (EuclideanSpace ℝ (Fin n)) :=
    Φ '' K ∩ {y | y ⟨0, hn⟩ ∈ Icc (ε / 2) ε}
  have hS_sub : S ⊆ Ψ '' T := by
    intro x hx
    refine ⟨Φ x, ⟨mem_image_of_mem Φ hx.1, hx.2⟩, hL (hKU hx.1)⟩
  have hT_meas : MeasurableSet T :=
    hΦK_cpt.isClosed.measurableSet.inter
      (measurableSet_Icc.preimage (coordZeroCLM hn).continuous.measurable)
  have hΨ_diff : ∀ y ∈ T, HasFDerivWithinAt Ψ (fderiv ℝ Ψ y) T y := fun y hy ↦
    ((hΨcd.contDiffAt (hV.mem_nhds (hΦK_V hy.1))).differentiableAt one_ne_zero).hasFDerivAt
      |>.hasFDerivWithinAt
  have hvol_img : volume (Ψ '' T) ≤ ENNReal.ofReal (max MJ 0) * volume T := by
    calc volume (Ψ '' T)
        ≤ ∫⁻ y in T, ENNReal.ofReal |(fderiv ℝ Ψ y).det| :=
          addHaar_image_le_lintegral_abs_det_fderiv volume hT_meas hΨ_diff
      _ ≤ ∫⁻ _ in T, ENNReal.ofReal (max MJ 0) :=
          setLIntegral_mono' hT_meas fun y hy ↦ ENNReal.ofReal_le_ofReal <|
            le_trans (by simpa [Real.norm_eq_abs] using hMJ y hy.1) (le_max_left _ _)
      _ = ENNReal.ofReal (max MJ 0) * volume T := by simp
  -- Bound `volume T` by a coordinate box
  let a : Fin n → ℝ := fun i ↦ if i = ⟨0, hn⟩ then ε / 2 else -R
  let b : Fin n → ℝ := fun i ↦ if i = ⟨0, hn⟩ then ε else R
  have hT_box : T ⊆ (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Icc a b := by
    intro y hy
    rw [Set.mem_preimage, mem_Icc]
    constructor <;> intro i
    · by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp only [a, ↓reduceIte]; exact hy.2.1
      · have hyn : ‖y‖ ≤ R := by
          have h1 : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ := hR₀ hy.1
          rw [mem_closedBall, dist_zero_right] at h1
          exact h1.trans (le_max_left _ _)
        have hyi : |y i| ≤ R := (PiLp.norm_apply_le y i).trans hyn
        simp only [a, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact (abs_le.mp hyi).1
    · by_cases hi : i = ⟨0, hn⟩
      · subst hi; simp only [b, ↓reduceIte]; exact hy.2.2
      · have hyn : ‖y‖ ≤ R := by
          have h1 : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) R₀ := hR₀ hy.1
          rw [mem_closedBall, dist_zero_right] at h1
          exact h1.trans (le_max_left _ _)
        have hyi : |y i| ≤ R := (PiLp.norm_apply_le y i).trans hyn
        simp only [b, ite_eq_right_iff.mpr fun h ↦ absurd h hi]
        exact (abs_le.mp hyi).2
  have hvol_box : volume ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Icc a b) =
      ENNReal.ofReal ((ε / 2) * (2 * R) ^ (n - 1)) := by
    rw [(EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n)).measure_preimage
      measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
    have hprod : ∏ i : Fin n, ENNReal.ofReal (b i - a i) =
        ENNReal.ofReal (b ⟨0, hn⟩ - a ⟨0, hn⟩) *
          ∏ i ∈ Finset.univ.erase ⟨0, hn⟩, ENNReal.ofReal (b i - a i) := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, hn⟩)]
    rw [hprod]
    have h0 : b ⟨0, hn⟩ - a ⟨0, hn⟩ = ε / 2 := by simp [a, b]; ring
    have hrest : ∀ i ∈ Finset.univ.erase (⟨0, hn⟩ : Fin n),
        ENNReal.ofReal (b i - a i) = ENNReal.ofReal (2 * R) := by
      intro i hi
      have hne : i ≠ ⟨0, hn⟩ := (Finset.mem_erase.mp hi).1
      simp only [a, b, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
      congr 1; ring
    rw [h0, Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_fin, ← ENNReal.ofReal_pow (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
  calc volume S ≤ volume (Ψ '' T) := measure_mono hS_sub
    _ ≤ ENNReal.ofReal (max MJ 0) * volume T := hvol_img
    _ ≤ ENNReal.ofReal (max MJ 0) *
          volume ((MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm ⁻¹' Icc a b) := by
        gcongr
    _ = ENNReal.ofReal (max MJ 0 * ((ε / 2) * (2 * R) ^ (n - 1))) := by
        rw [hvol_box, ← ENNReal.ofReal_mul (le_max_right _ _)]
    _ ≤ ENNReal.ofReal (C * ε) := by
        apply ENNReal.ofReal_le_ofReal
        dsimp only [C]
        have : 0 ≤ max MJ 0 * (2 * R) ^ (n - 1) := by positivity
        nlinarith

/-- Core weak-harmonicity step: if `u` is harmonic on `Ω ⊆ D` with continuous gradient `g` up to
`closure Ω`, `W ∩ D ⊆ Ω`, and `u = 0` and `g = 0` on `W ∩ frontier D`, then the zero extension of
`u` across `frontier D` is weakly harmonic on any chart open set `U₀ ⊆ U ∩ W`. -/
private lemma weaklyHarmonicOn_zero_ext {n : ℕ} {hn : 0 < n}
    {D Ω U₀ V₀ : Set (EuclideanSpace ℝ (Fin n))}
    {Φ Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hD : IsC1Domain hn D) (hΩ_open : IsOpen Ω) (hU₀ : IsOpen U₀) (hV₀ : IsOpen V₀)
    (hΦUV : MapsTo Φ U₀ V₀) (_hΨVU : MapsTo Ψ V₀ U₀)
    (hL : LeftInvOn Ψ Φ U₀) (hR : RightInvOn Ψ Φ V₀)
    (hΦcd : ContDiffOn ℝ 1 Φ U₀) (hΨcd : ContDiffOn ℝ 1 Ψ V₀)
    (hchart : ∀ x ∈ U₀, x ∈ D ↔ 0 < Φ x ⟨0, hn⟩)
    (hU₀D : U₀ ∩ D ⊆ Ω)
    {u w : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : HarmonicOnNhd u Ω) (hgrad : HasContinuousGradOnClosure Ω u g)
    (hu_zero : ∀ x ∈ U₀ ∩ frontier D, u x = 0)
    (hg_zero : ∀ x ∈ U₀ ∩ frontier D, g x = 0)
    (hw_in : ∀ x ∈ D, w x = u x) (hw_out : ∀ x ∉ D, w x = 0) :
    ContinuousOn w U₀ ∧ TauCeti.WeaklyHarmonicOn volume ⟨U₀, hU₀⟩ w := by
  have ⟨hcl, hfr⟩ := chart_closure_frontier_iff hD.isOpen hU₀ hV₀ hΦUV hL hR hΦcd hΨcd hchart
  have hU₀cl : U₀ ∩ closure D ⊆ closure Ω := by
    intro x hx
    rw [_root_.mem_closure_iff]
    intro N hN hxN
    obtain ⟨y, hy, hyD⟩ := _root_.mem_closure_iff.mp hx.2 (N ∩ U₀) (hN.inter hU₀) ⟨hxN, hx.1⟩
    exact ⟨y, hy.1, hU₀D ⟨hy.2, hyD⟩⟩
  -- Continuity of `w` on `U₀`
  have hw_cont : ContinuousOn w U₀ := by
    intro x hxU
    by_cases hxD : x ∈ D
    · have hev : w =ᶠ[𝓝 x] u := by
        filter_upwards [hD.isOpen.mem_nhds hxD] with y hy
        exact hw_in y hy
      have hu_at : ContinuousAt u x :=
        (hu.continuousOn.continuousAt (hΩ_open.mem_nhds (hU₀D ⟨hxU, hxD⟩)))
      exact (hu_at.congr hev.symm).continuousWithinAt
    · by_cases hxcl : x ∈ closure D
      · have hxfr : x ∈ frontier D := ⟨hxcl, by rwa [hD.isOpen.interior_eq]⟩
        have hwx : w x = 0 := hw_out x hxD
        have hu_at : ContinuousWithinAt u (closure Ω) x :=
          hgrad.continuousOn_val x (hU₀cl ⟨hxU, hxcl⟩)
        rw [Metric.continuousWithinAt_iff] at hu_at ⊢
        intro δ hδ
        obtain ⟨r, hr, hball⟩ := hu_at δ hδ
        obtain ⟨r', hr', hballU⟩ := Metric.isOpen_iff.mp hU₀ x hxU
        refine ⟨min r r', lt_min hr hr', fun y hyU hyd ↦ ?_⟩
        rw [hwx, Real.dist_eq, sub_zero]
        by_cases hyD : y ∈ D
        · rw [hw_in y hyD]
          have h1 := hball (subset_closure (hU₀D ⟨hyU, hyD⟩))
            (lt_of_lt_of_le hyd (min_le_left _ _))
          rwa [hu_zero x ⟨hxU, hxfr⟩, Real.dist_eq, sub_zero] at h1
        · simp [hw_out y hyD, hδ]
      · have hev : w =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
          filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxcl] with y hy
          exact hw_out y fun hyD ↦ hy (subset_closure hyD)
        exact (continuousAt_const.congr hev.symm).continuousWithinAt
  refine ⟨hw_cont, TauCeti.weaklyHarmonicOn_iff.mpr
    ⟨by simpa using hw_cont.locallyIntegrableOn hU₀.measurableSet, fun φ ↦ ?_⟩⟩
  -- Fix a test function `φ : 𝓓(U₀, ℝ)` with compact support `K ⊆ U₀`
  let K : Set (EuclideanSpace ℝ (Fin n)) := tsupport (φ : EuclideanSpace ℝ (Fin n) → ℝ)
  have hK_cpt : IsCompact K := φ.hasCompactSupport
  have hK_U₀ : K ⊆ U₀ := φ.tsupport_subset
  obtain ⟨θ, hθ_cd, hθ_rng, hθ_one, hθ_cpt, hθ_supp⟩ :=
    hK_cpt.exists_contDiff_cutoff_eventuallyEq_one hU₀ hK_U₀
  obtain ⟨Mη, hMη_nonneg, hMη⟩ := exists_bound_deriv_cutoff1D
  -- Bound `‖∇ (Φ · 0)‖` on `K`
  have hΦ0_cd : ContDiffOn ℝ 1 (fun x ↦ Φ x ⟨0, hn⟩) U₀ :=
    (coordZeroCLM hn).contDiff.comp_contDiffOn hΦcd
  have hgradΦ_cont : ContinuousOn (fun x ↦ ∇ (fun y ↦ Φ y ⟨0, hn⟩) x) K :=
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp_continuousOn
      (hΦ0_cd.continuousOn_fderiv_of_isOpen hU₀ le_rfl)).mono hK_U₀
  obtain ⟨MΦ, hMΦ⟩ := hK_cpt.exists_bound_of_continuousOn hgradΦ_cont
  -- Bound `|φ|` and `‖∇ φ‖` on `K`
  have hφ_cd2 : ContDiff ℝ 2 (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    φ.contDiff.of_le (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hφ_cd1 : ContDiff ℝ 1 (φ : EuclideanSpace ℝ (Fin n) → ℝ) :=
    φ.contDiff.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  obtain ⟨Mφ, hMφ_nonneg, hMφ_val, hMφ_grad⟩ :=
    hφ_cd1.exists_abs_le_and_norm_gradient_le φ.hasCompactSupport
  obtain ⟨Cvol, hCvol_nonneg, hvol⟩ :=
    volume_chart_strip_le hn hV₀ hK_cpt hK_U₀ hΦUV hL hΦcd hΨcd
  -- Define `χ ε x := θ x * cutoff1D (Φ x 0 / ε)` for `ε > 0`
  let χ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun ε x ↦ θ x * cutoff1D (Φ x ⟨0, hn⟩ / ε)
  have hχ_props : ∀ ε : ℝ, 0 < ε →
      ContDiff ℝ 1 (χ ε) ∧ HasCompactSupport (χ ε) ∧ tsupport (χ ε) ⊆ Ω := by
    intro ε hε
    have hh_cd : ContDiffOn ℝ 1 (fun x ↦ cutoff1D (Φ x ⟨0, hn⟩ / ε)) U₀ :=
      (contDiff_cutoff1D.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).comp_contDiffOn
        (hΦ0_cd.div_const ε)
    have hχ_cd : ContDiff ℝ 1 (χ ε) := by
      simpa only [χ, smul_eq_mul] using
        hh_cd.contDiff_smul_of_tsupport_subset hU₀
          (hθ_cd.of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).contDiffOn hθ_supp
    have hχ_cpt : HasCompactSupport (χ ε) := hθ_cpt.mul_right
    have hsub : tsupport (χ ε) ⊆ tsupport θ ∩ {x ∈ U₀ | ε / 2 ≤ Φ x ⟨0, hn⟩} := by
      have hclosed : IsClosed (tsupport θ ∩ {x ∈ U₀ | ε / 2 ≤ Φ x ⟨0, hn⟩}) := by
        have hcmpt : IsCompact (tsupport θ ∩ {x ∈ U₀ | ε / 2 ≤ Φ x ⟨0, hn⟩}) := by
          have hinv : tsupport θ ∩ {x ∈ U₀ | ε / 2 ≤ Φ x ⟨0, hn⟩} =
              tsupport θ ∩ (fun x ↦ Φ x ⟨0, hn⟩) ⁻¹' Ici (ε / 2) := by
            ext x; exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, hθ_supp h.1, h.2⟩⟩
          rw [hinv]
          refine hθ_cpt.of_isClosed_subset ?_ inter_subset_left
          exact (hΦ0_cd.continuousOn.mono hθ_supp).preimage_isClosed_of_isClosed
            (isClosed_tsupport θ) isClosed_Ici
        exact hcmpt.isClosed
      refine closure_minimal (fun x hx ↦ ?_) hclosed
      simp only [Function.mem_support, χ, mul_ne_zero_iff] at hx
      have hxθ : x ∈ tsupport θ := subset_tsupport θ hx.1
      refine ⟨hxθ, hθ_supp hxθ, ?_⟩
      by_contra hlt; push Not at hlt
      exact hx.2 (cutoff1D_eq_zero ((div_le_iff₀ hε).mpr (by linarith)))
    refine ⟨hχ_cd, hχ_cpt, hsub.trans fun x hx ↦ hU₀D ⟨hx.2.1,
      (hchart x hx.2.1).mpr (by linarith [hx.2.2])⟩⟩
  -- Key integration identity for every `ε > 0`:
  -- `∫ x, χ ε x * w x * Δ φ x = ∫ x, (φ x * ⟪∇ (χ ε) x, g x⟫_ℝ - u x * ⟪∇ (χ ε) x, ∇ φ x⟫_ℝ)`
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  have hIBP_id : ∀ ε : ℝ, 0 < ε →
      ∫ x, χ ε x * w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x =
        ∫ x, ((φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ -
          u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) := by
    intro ε hε
    obtain ⟨hχ_cd, hχ_cpt, hχ_Ω⟩ := hχ_props ε hε
    have hu_cd2 : ContDiffOn ℝ 2 u Ω := hu.contDiffOn
    have hu_cd1 : ContDiffOn ℝ 1 u Ω := hu_cd2.of_le (by norm_num)
    -- For each basis vector `e = b i`, `J i x := χ ε x * (u x * ∂_e φ x - φ x * ∂_e u x)` is
    -- globally `C¹` with compact support in `Ω`
    let Uε : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ ε x * u x
    have hUε_cd : ContDiff ℝ 1 Uε := by
      simpa only [Uε, smul_eq_mul] using hu_cd1.contDiff_smul_of_tsupport_subset hΩ_open
        hχ_cd.contDiffOn hχ_Ω
    have hUε_cpt : HasCompactSupport Uε := hχ_cpt.mul_right
    let Ψε : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ χ ε x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x
    have hΨε_cd : ContDiff ℝ 1 Ψε := hχ_cd.mul hφ_cd1
    have hΨε_cpt : HasCompactSupport Ψε := hχ_cpt.mul_right
    have hΨε_Ω : tsupport Ψε ⊆ Ω :=
      (tsupport_mul_subset_left (f := χ ε) (g := (φ : EuclideanSpace ℝ (Fin n) → ℝ))).trans hχ_Ω
    have hJ_zero : ∀ i : Fin n,
        ∫ x, fderiv ℝ (fun y ↦ Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i) -
          Ψε y * fderiv ℝ u y (b i)) x (b i) = 0 := by
      intro i
      have hterm1_cd : ContDiff ℝ 1
          (fun y ↦ Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i)) :=
        hUε_cd.mul ((hφ_cd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
      have hdu_cd1 : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ u y (b i)) Ω :=
        (hu_cd2.fderiv_of_isOpen hΩ_open (m := 1) (by norm_num)).clm_apply contDiffOn_const
      have hterm2_cd : ContDiff ℝ 1 (fun y ↦ Ψε y * fderiv ℝ u y (b i)) := by
        simpa only [smul_eq_mul] using
          hdu_cd1.contDiff_smul_of_tsupport_subset hΩ_open hΨε_cd.contDiffOn hΨε_Ω
      have hJ_cpt : HasCompactSupport
          (fun y ↦ Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i) -
            Ψε y * fderiv ℝ u y (b i)) :=
        (hUε_cpt.mul_right).sub (hΨε_cpt.mul_right)
      exact TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport
        (hterm1_cd.sub hterm2_cd) hJ_cpt (b i)
    -- Pointwise computation of `∑ i, fderiv ℝ (J i) x (b i)`
    have hsum_pw : ∀ x : EuclideanSpace ℝ (Fin n),
        ∑ i : Fin n, fderiv ℝ (fun y ↦
          Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i) -
          Ψε y * fderiv ℝ u y (b i)) x (b i) =
        χ ε x * w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x +
        u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ -
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ := by
      intro x
      by_cases hx : x ∈ tsupport (χ ε)
      · have hxΩ : x ∈ Ω := hχ_Ω hx
        have hχd : DifferentiableAt ℝ (χ ε) x := (hχ_cd.differentiable one_ne_zero) x
        have hφd : DifferentiableAt ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x :=
          (hφ_cd1.differentiable one_ne_zero) x
        have hφd2 : DifferentiableAt ℝ (fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) x :=
          ((hφ_cd2.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero) x
        have hud : DifferentiableAt ℝ u x :=
          ((hu_cd1.contDiffAt (hΩ_open.mem_nhds hxΩ)).differentiableAt one_ne_zero)
        have hud2 : DifferentiableAt ℝ (fderiv ℝ u) x :=
          ((hu_cd2.fderiv_of_isOpen hΩ_open (m := 1) (by norm_num)).contDiffAt
            (hΩ_open.mem_nhds hxΩ)).differentiableAt one_ne_zero
        have hterm : ∀ i : Fin n,
            fderiv ℝ (fun y ↦ Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i) -
              Ψε y * fderiv ℝ u y (b i)) x (b i) =
            χ ε x * u x * fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i))
              x (b i) -
            χ ε x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
              fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) +
            u x * (fderiv ℝ (χ ε) x (b i) *
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b i)) -
            (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
              (fderiv ℝ (χ ε) x (b i) * fderiv ℝ u x (b i)) := by
          intro i
          have hd_dφ : DifferentiableAt ℝ
              (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i)) x :=
            hφd2.clm_apply (differentiableAt_const (b i))
          have hd_du : DifferentiableAt ℝ (fun y ↦ fderiv ℝ u y (b i)) x :=
            hud2.clm_apply (differentiableAt_const (b i))
          have hUε_d : DifferentiableAt ℝ Uε x := hχd.mul hud
          have hΨε_d : DifferentiableAt ℝ Ψε x := hχd.mul hφd
          have h1 : fderiv ℝ (fun y ↦ Uε y *
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i)) x (b i) =
              (fderiv ℝ (χ ε) x (b i) * u x + χ ε x * fderiv ℝ u x (b i)) *
                fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) +
              χ ε x * u x *
                fderiv ℝ (fun y ↦ fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i)) x (b i) := by
            rw [fderiv_fun_mul hUε_d hd_dφ, add_apply, smul_apply, smul_apply,
              fderiv_fun_mul hχd hud, add_apply, smul_apply, smul_apply]
            simp only [Uε, smul_eq_mul]; ring
          have h2 : fderiv ℝ (fun y ↦ Ψε y * fderiv ℝ u y (b i)) x (b i) =
              (fderiv ℝ (χ ε) x (b i) * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x +
                χ ε x * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b i)) *
                fderiv ℝ u x (b i) +
              χ ε x * (φ : EuclideanSpace ℝ (Fin n) → ℝ) x *
                fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b i) := by
            rw [fderiv_fun_mul hΨε_d hd_du, add_apply, smul_apply, smul_apply,
              fderiv_fun_mul hχd hφd, add_apply, smul_apply, smul_apply]
            simp only [Ψε, smul_eq_mul]; ring
          have hsub_d : fderiv ℝ (fun y ↦
              Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i) -
              Ψε y * fderiv ℝ u y (b i)) x (b i) =
            fderiv ℝ (fun y ↦ Uε y *
              fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i)) x (b i) -
            fderiv ℝ (fun y ↦ Ψε y * fderiv ℝ u y (b i)) x (b i) := by
            have hd1 : DifferentiableAt ℝ
                (fun y ↦ Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i)) x :=
              hUε_d.mul hd_dφ
            have hd2 : DifferentiableAt ℝ (fun y ↦ Ψε y * fderiv ℝ u y (b i)) x :=
              hΨε_d.mul hd_du
            change fderiv ℝ ((fun y ↦ Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i)) -
                (fun y ↦ Ψε y * fderiv ℝ u y (b i))) x (b i) = _
            rw [fderiv_sub hd1 hd2, sub_apply]
          rw [hsub_d, h1, h2]; ring
        simp only [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [← TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hφd2,
          ← TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hud2,
          (hu x hxΩ).2.self_of_nhds, Pi.zero_apply, mul_zero, sub_zero]
        have hxD : x ∈ D := by
          have h1 : x ∈ U₀ := hθ_supp (tsupport_mul_subset_left
            (f := θ) (g := fun y ↦ cutoff1D (Φ y ⟨0, hn⟩ / ε)) hx)
          by_contra hxD'
          have hle : Φ x ⟨0, hn⟩ ≤ 0 := by
            by_contra hgt; push Not at hgt
            exact hxD' ((hchart x h1).mpr hgt)
          have hev : χ ε =ᶠ[𝓝 x] 0 := by
            filter_upwards [(hΦ0_cd.continuousOn.continuousAt (hU₀.mem_nhds h1)).eventually
              (Iio_mem_nhds (lt_of_le_of_lt hle (half_pos hε)))] with y hy
            have hcut : cutoff1D (Φ y ⟨0, hn⟩ / ε) = 0 :=
              cutoff1D_eq_zero ((div_le_iff₀ hε).mpr (by linarith))
            simp [χ, hcut]
          exact absurd hx (notMem_tsupport_iff_eventuallyEq.mpr hev)
        have hwx : w x = u x := hw_in x hxD
        have hinner1 : ∑ i : Fin n, fderiv ℝ (χ ε) x (b i) *
            fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x (b i) =
            ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ := by
          simp_rw [← inner_gradient_left]
          rw [← b.sum_inner_mul_inner (∇ (χ ε) x) (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) (b i)]
        have hinner2 : ∑ i : Fin n, fderiv ℝ (χ ε) x (b i) * fderiv ℝ u x (b i) =
            ⟪∇ (χ ε) x, g x⟫_ℝ := by
          simp_rw [← inner_gradient_left, hgrad.gradient_eq hxΩ]
          rw [← b.sum_inner_mul_inner (∇ (χ ε) x) (g x)]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_comm (g x) (b i)]
        rw [hwx, hinner1, hinner2]
      · -- Outside `tsupport (χ ε)`, every term vanishes
        have hχ0 : χ ε x = 0 := image_eq_zero_of_notMem_tsupport hx
        have hgradχ0 : ∇ (χ ε) x = 0 := by
          apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
          rw [toDual_gradient, map_zero]
          exact fderiv_of_notMem_tsupport ℝ hx
        have hJ0 : ∀ i : Fin n, fderiv ℝ (fun y ↦
            Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i) -
            Ψε y * fderiv ℝ u y (b i)) x (b i) = 0 := by
          intro i
          have hnot : x ∉ tsupport (fun y ↦
              Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i) -
              Ψε y * fderiv ℝ u y (b i)) := by
            intro hmem
            have hsub := tsupport_sub (f := fun y ↦
                Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i))
              (g := fun y ↦ Ψε y * fderiv ℝ u y (b i)) hmem
            rcases hsub with h1 | h2
            · exact hx (tsupport_mul_subset_left (tsupport_mul_subset_left h1))
            · exact hx (tsupport_mul_subset_left (tsupport_mul_subset_left h2))
          rw [fderiv_of_notMem_tsupport ℝ hnot, zero_apply]
        simp [hJ0, hχ0, hgradχ0]
    -- Integrate `hsum_pw` using `hJ_zero`
    have hIntJ : ∀ i : Fin n, Integrable (fun x ↦ fderiv ℝ (fun y ↦
        Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i) -
        Ψε y * fderiv ℝ u y (b i)) x (b i)) volume := by
      intro i
      have hterm1_cd : ContDiff ℝ 1
          (fun y ↦ Uε y * fderiv ℝ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y (b i)) :=
        hUε_cd.mul ((hφ_cd2.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const)
      have hdu_cd1 : ContDiffOn ℝ 1 (fun y ↦ fderiv ℝ u y (b i)) Ω :=
        (hu_cd2.fderiv_of_isOpen hΩ_open (m := 1) (by norm_num)).clm_apply contDiffOn_const
      have hterm2_cd : ContDiff ℝ 1 (fun y ↦ Ψε y * fderiv ℝ u y (b i)) := by
        simpa only [smul_eq_mul] using
          hdu_cd1.contDiff_smul_of_tsupport_subset hΩ_open hΨε_cd.contDiffOn hΨε_Ω
      exact TauCeti.integrable_fderiv_apply_of_hasCompactSupport
        (hterm1_cd.sub hterm2_cd) ((hUε_cpt.mul_right).sub (hΨε_cpt.mul_right)) (b i)
    have htot0 : ∫ x, (χ ε x * w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x +
        u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ -
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ) = 0 := by
      simp_rw [← hsum_pw]
      rw [integral_finsetSum _ fun i _ ↦ hIntJ i]
      simp [hJ_zero]
    have hInt1 : Integrable (fun x ↦ χ ε x * w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) := by
      have hcont : Continuous (fun x ↦ χ ε x * w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) := by
        have h1 : Continuous (fun x ↦ χ ε x * u x) := hUε_cd.continuous
        have heq : (fun x ↦ χ ε x * w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) =
            fun x ↦ (χ ε x * u x) * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x := by
          ext x
          by_cases hx : x ∈ tsupport (χ ε)
          · have hxU : x ∈ U₀ := hθ_supp (tsupport_mul_subset_left hx)
            have hxD : x ∈ D := by
              by_contra hxD'
              have hle : Φ x ⟨0, hn⟩ ≤ 0 := by
                by_contra hgt; push Not at hgt; exact hxD' ((hchart x hxU).mpr hgt)
              have hev : χ ε =ᶠ[𝓝 x] 0 := by
                filter_upwards [(hΦ0_cd.continuousOn.continuousAt (hU₀.mem_nhds hxU)).eventually
                  (Iio_mem_nhds (lt_of_le_of_lt hle (half_pos hε)))] with y hy
                have hcut : cutoff1D (Φ y ⟨0, hn⟩ / ε) = 0 :=
                  cutoff1D_eq_zero ((div_le_iff₀ hε).mpr (by linarith))
                simp [χ, hcut]
              exact absurd hx (notMem_tsupport_iff_eventuallyEq.mpr hev)
            simp [hw_in x hxD]
          · simp [image_eq_zero_of_notMem_tsupport hx]
        rw [heq]
        exact h1.mul hφ_cd2.continuous_laplacian
      exact hcont.integrable_of_hasCompactSupport (hχ_cpt.mul_right.mul_right)
    have hInt2 : Integrable
        (fun x ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ -
          u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) := by
      have hgradχ_cont : Continuous (∇ (χ ε)) :=
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
          (hχ_cd.continuous_fderiv one_ne_zero)
      have hgradχ_supp : tsupport (∇ (χ ε)) ⊆ tsupport (χ ε) := by
        refine closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport _)
        by_contra hnot
        apply hx
        apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
        rw [toDual_gradient, map_zero]
        exact fderiv_of_notMem_tsupport ℝ hnot
      have hIntA : Integrable (fun x ↦
          (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ) := by
        have hcontA : Continuous (fun x ↦
            (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : x ∈ tsupport (χ ε)
          · exact ((hφ_cd1.continuous.continuousAt).mul
              (hgradχ_cont.continuousAt.inner
                (hgrad.continuousOn_grad.continuousAt
                  (mem_of_superset (hΩ_open.mem_nhds (hχ_Ω hx)) subset_closure))))
          · have hev : (fun y ↦ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y * ⟪∇ (χ ε) y, g y⟫_ℝ) =ᶠ[𝓝 x]
                0 := by
              filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
              have hgrad0 : ∇ (χ ε) y = 0 := by
                apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
                rw [toDual_gradient, map_zero]
                exact fderiv_of_notMem_tsupport ℝ hy
              simp [hgrad0]
            exact continuousAt_const.congr hev.symm
        exact hcontA.integrable_of_hasCompactSupport
          (φ.hasCompactSupport.mono fun _ hx ↦ left_ne_zero_of_mul hx)
      have hIntB : Integrable (fun x ↦
          u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) := by
        have hcontB : Continuous (fun x ↦
            u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) := by
          rw [continuous_iff_continuousAt]
          intro x
          by_cases hx : x ∈ tsupport (χ ε)
          · exact ((hgrad.continuousOn_val.continuousAt
                (mem_of_superset (hΩ_open.mem_nhds (hχ_Ω hx)) subset_closure)).mul
              (hgradχ_cont.continuousAt.inner
                ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.continuous.comp
                  (hφ_cd1.continuous_fderiv one_ne_zero)).continuousAt))
          · have hev : (fun y ↦ u y * ⟪∇ (χ ε) y, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y⟫_ℝ)
                =ᶠ[𝓝 x] 0 := by
              filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hx] with y hy
              have hgrad0 : ∇ (χ ε) y = 0 := by
                apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
                rw [toDual_gradient, map_zero]
                exact fderiv_of_notMem_tsupport ℝ hy
              simp [hgrad0]
            exact continuousAt_const.congr hev.symm
        have hgradφ_cpt : HasCompactSupport (∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) :=
          HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport fun x hx ↦ by
            by_contra hnot
            apply hx
            apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
            rw [toDual_gradient, map_zero]
            exact fderiv_of_notMem_tsupport ℝ hnot
        exact hcontB.integrable_of_hasCompactSupport
          (hgradφ_cpt.mono fun x hx h0 ↦ hx (by simp [h0]))
      exact hIntA.sub hIntB
    have hrearr : (fun x ↦ χ ε x * w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x +
        u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ -
        (φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ) =
      fun x ↦ χ ε x * w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x -
        ((φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ -
          u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ) := by
      ext x; ring
    rw [hrearr, integral_sub hInt1 hInt2] at htot0
    linarith
  -- Step 1: LHS converges to `∫ x, w x * Δ φ x` as `ε → 0⁺` by DCT
  have hLHS_lim : Tendsto (fun ε ↦ ∫ x, χ ε x * w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)
      (𝓝[>] 0) (𝓝 (∫ x, w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x)) := by
    have hbound_int : Integrable (fun x ↦ |w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x|) := by
      have hcont : Continuous (fun x ↦ w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ U₀
        · exact (hw_cont.continuousAt (hU₀.mem_nhds hx)).mul
            hφ_cd2.continuous_laplacian.continuousAt
        · have hev : (fun y ↦ w y * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y) =ᶠ[𝓝 x] 0 := by
            have hnot : x ∉ tsupport (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) := fun h ↦
              hx (hK_U₀ (TauCeti.tsupport_laplacian_subset _ h))
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr hev.symm
      exact hcont.abs.integrable_of_hasCompactSupport
        ((φ.hasCompactSupport.laplacian.mul_left).comp_left abs_zero)
    refine tendsto_integral_filter_of_dominated_convergence
      (fun x ↦ |w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x|) ?_ ?_ hbound_int ?_
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      have hε' : 0 < ε := hε
      obtain ⟨hχ_cd, _, _⟩ := hχ_props ε hε'
      have hcont : Continuous (fun x ↦ χ ε x * w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x) := by
        rw [continuous_iff_continuousAt]
        intro x
        by_cases hx : x ∈ U₀
        · exact (hχ_cd.continuous.continuousAt.mul (hw_cont.continuousAt (hU₀.mem_nhds hx))).mul
            hφ_cd2.continuous_laplacian.continuousAt
        · have hnot : x ∉ tsupport (Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ)) := fun h ↦
            hx (hK_U₀ (TauCeti.tsupport_laplacian_subset _ h))
          have hev : (fun y ↦ χ ε y * w y * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) y) =ᶠ[𝓝 x] 0 := by
            filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with y hy
            simp [image_eq_zero_of_notMem_tsupport hy]
          exact continuousAt_const.congr hev.symm
      exact hcont.aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε _
      refine ae_of_all _ fun x ↦ ?_
      rw [Real.norm_eq_abs, mul_assoc, abs_mul]
      have hχ_le : |χ ε x| ≤ 1 := by
        have h1 := hθ_rng (mem_range_self x)
        have h2 := cutoff1D_mem_Icc (Φ x ⟨0, hn⟩ / ε)
        rw [abs_of_nonneg (mul_nonneg h1.1 h2.1)]
        calc θ x * cutoff1D (Φ x ⟨0, hn⟩ / ε)
            ≤ 1 * 1 := mul_le_mul h1.2 h2.2 h2.1 zero_le_one
          _ = 1 := one_mul 1
      exact mul_le_of_le_one_left (abs_nonneg _) hχ_le
    · refine ae_of_all _ fun x ↦ ?_
      by_cases hxK : x ∈ K
      · by_cases hxD : x ∈ D
        · have hΦpos : 0 < Φ x ⟨0, hn⟩ := (hchart x (hK_U₀ hxK)).mp hxD
          have hθ1 : θ x = 1 := (hθ_one x hxK).self_of_nhds
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsGT hΦpos] with ε hε
          have hcut : cutoff1D (Φ x ⟨0, hn⟩ / ε) = 1 :=
            cutoff1D_eq_one ((one_le_div hε.1).mpr hε.2.le)
          simp [χ, hθ1, hcut]
        · simp [hw_out x hxD]
      · have hΔ0 : Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
          image_eq_zero_of_notMem_tsupport fun h ↦ hxK (TauCeti.tsupport_laplacian_subset _ h)
        simp [hΔ0]
  -- Step 2: RHS converges to `0` as `ε → 0⁺`
  have hRHS_lim : Tendsto (fun ε ↦
      ∫ x, ((φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ -
        u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ))
      (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    -- Choose `τ > 0` so `2 * Mφ * (Mη * max MΦ 0) * τ * Cvol < η`
    let A : ℝ := 2 * Mφ * (Mη * max MΦ 0) * Cvol + 1
    have hA : 0 < A := by positivity
    let τ : ℝ := η / (2 * A)
    have hτ : 0 < τ := by positivity
    -- Compactness argument: find `ε₀ > 0` such that `|u x| < τ` and `‖g x‖ < τ` on `S_ε`
    let Kcl : Set (EuclideanSpace ℝ (Fin n)) := K ∩ closure D
    have hKcl_cpt : IsCompact Kcl := hK_cpt.inter_right isClosed_closure
    have hKcl_Ω : Kcl ⊆ closure Ω := fun x hx ↦ hU₀cl ⟨hK_U₀ hx.1, hx.2⟩
    let Bτ : Set (EuclideanSpace ℝ (Fin n)) := {x ∈ Kcl | τ ≤ |u x| ∨ τ ≤ ‖g x‖}
    have hBτ_cpt : IsCompact Bτ := by
      have hcl1 : IsClosed (Kcl ∩ (fun x ↦ |u x|) ⁻¹' Ici τ) :=
        ((hgrad.continuousOn_val.mono hKcl_Ω).abs).preimage_isClosed_of_isClosed
          hKcl_cpt.isClosed isClosed_Ici
      have hcl2 : IsClosed (Kcl ∩ (fun x ↦ ‖g x‖) ⁻¹' Ici τ) :=
        ((hgrad.continuousOn_grad.mono hKcl_Ω).norm).preimage_isClosed_of_isClosed
          hKcl_cpt.isClosed isClosed_Ici
      have hB_eq : Bτ = (Kcl ∩ (fun x ↦ |u x|) ⁻¹' Ici τ) ∪
          (Kcl ∩ (fun x ↦ ‖g x‖) ⁻¹' Ici τ) := by
        ext x; simp [Bτ]
      rw [hB_eq]
      exact hKcl_cpt.of_isClosed_subset (hcl1.union hcl2)
        (union_subset inter_subset_left inter_subset_left)
    have hε₀ : ∃ ε₀ > 0, ∀ x ∈ Kcl, Φ x ⟨0, hn⟩ < ε₀ → |u x| < τ ∧ ‖g x‖ < τ := by
      by_cases hne : Bτ.Nonempty
      · obtain ⟨x₀, hx₀B, hx₀min⟩ := hBτ_cpt.exists_isMinOn hne
          (hΦ0_cd.continuousOn.mono fun x hx ↦ hK_U₀ hx.1.1)
        have hpos : 0 < Φ x₀ ⟨0, hn⟩ := by
          have hge := (hcl x₀ (hK_U₀ hx₀B.1.1)).mp hx₀B.1.2
          refine lt_of_le_of_ne hge fun h0 ↦ ?_
          have hfr0 : x₀ ∈ frontier D := (hfr x₀ (hK_U₀ hx₀B.1.1)).mpr h0.symm
          rcases hx₀B.2 with h1 | h2
          · rw [hu_zero x₀ ⟨hK_U₀ hx₀B.1.1, hfr0⟩, abs_zero] at h1; linarith
          · rw [hg_zero x₀ ⟨hK_U₀ hx₀B.1.1, hfr0⟩, norm_zero] at h2; linarith
        refine ⟨Φ x₀ ⟨0, hn⟩, hpos, fun x hx hlt ↦ ?_⟩
        by_contra hnot
        rw [not_and_or, not_lt, not_lt] at hnot
        have hge : Φ x₀ ⟨0, hn⟩ ≤ Φ x ⟨0, hn⟩ := hx₀min ⟨hx, hnot⟩
        linarith
      · refine ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
        by_contra hnot
        rw [not_and_or, not_lt, not_lt] at hnot
        exact hne ⟨x, hx, hnot⟩
    obtain ⟨ε₀, hε₀_pos, hsmall⟩ := hε₀
    filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε hε
    have hε_pos : 0 < ε := hε.1
    rw [Real.dist_eq, sub_zero]
    let Sε : Set (EuclideanSpace ℝ (Fin n)) :=
      {x ∈ K | ε / 2 ≤ Φ x ⟨0, hn⟩ ∧ Φ x ⟨0, hn⟩ ≤ ε}
    have hSε_meas : MeasurableSet Sε := by
      have hK_eq : Sε = K ∩ (fun x ↦ Φ x ⟨0, hn⟩) ⁻¹' Icc (ε / 2) ε := rfl
      rw [hK_eq]
      exact ((hΦ0_cd.continuousOn.mono hK_U₀).preimage_isClosed_of_isClosed
        hK_cpt.isClosed isClosed_Icc).measurableSet
    -- Pointwise bound on integrand: `0` outside `Sε`, `≤ 2 * Mφ * (Mη * max MΦ 0) * τ / ε` on `Sε`
    let Bnd : ℝ := 2 * Mφ * (Mη * max MΦ 0) * τ / ε
    have hpw : ∀ x : EuclideanSpace ℝ (Fin n),
        |(φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ -
          u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ| ≤
        Sε.indicator (fun _ ↦ Bnd) x := by
      intro x
      by_cases hxS : x ∈ Sε
      · simp only [indicator_of_mem hxS]
        have hxK : x ∈ K := hxS.1
        have hxU : x ∈ U₀ := hK_U₀ hxK
        have hxD : x ∈ D := (hchart x hxU).mpr (by linarith [hxS.2.1, hε.1])
        have hsm := hsmall x ⟨hxK, subset_closure hxD⟩ (hxS.2.2.trans_lt hε.2)
        -- Compute `∇ (χ ε) x` since `θ = 1` near `x ∈ K`
        have hev : χ ε =ᶠ[𝓝 x] fun y ↦ cutoff1D (Φ y ⟨0, hn⟩ / ε) := by
          filter_upwards [hθ_one x hxK] with y hy
          simp [χ, hy]
        have hΦ0_d : DifferentiableAt ℝ (fun y ↦ Φ y ⟨0, hn⟩) x :=
          ((hΦ0_cd.contDiffAt (hU₀.mem_nhds hxU)).differentiableAt one_ne_zero)
        have hcomp_d : HasFDerivAt (fun y ↦ cutoff1D (Φ y ⟨0, hn⟩ / ε))
            ((deriv cutoff1D (Φ x ⟨0, hn⟩ / ε) * ε⁻¹) • fderiv ℝ (fun y ↦ Φ y ⟨0, hn⟩) x) x := by
          have h1 : HasDerivAt cutoff1D (deriv cutoff1D (Φ x ⟨0, hn⟩ / ε)) (Φ x ⟨0, hn⟩ / ε) :=
            (contDiff_cutoff1D.differentiable (by simp) _).hasDerivAt
          have h2 : HasFDerivAt (fun y ↦ Φ y ⟨0, hn⟩ / ε)
              (ε⁻¹ • fderiv ℝ (fun y ↦ Φ y ⟨0, hn⟩) x) x := by
            simpa only [div_eq_inv_mul] using hΦ0_d.hasFDerivAt.const_mul ε⁻¹
          simpa only [Function.comp_def, smul_smul] using h1.comp_hasFDerivAt x h2
        have hgradχ_eq : ∇ (χ ε) x =
            (deriv cutoff1D (Φ x ⟨0, hn⟩ / ε) * ε⁻¹) • ∇ (fun y ↦ Φ y ⟨0, hn⟩) x := by
          rw [hev.gradient_eq]
          apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
          rw [toDual_gradient, map_smul, toDual_gradient, hcomp_d.fderiv]
        have hgradχ_le : ‖∇ (χ ε) x‖ ≤ Mη * max MΦ 0 / ε := by
          rw [hgradχ_eq, norm_smul, Real.norm_eq_abs, abs_mul,
            abs_of_nonneg (inv_nonneg.mpr hε.1.le)]
          have h1 : |deriv cutoff1D (Φ x ⟨0, hn⟩ / ε)| ≤ Mη := hMη _
          have h2 : ‖∇ (fun y ↦ Φ y ⟨0, hn⟩) x‖ ≤ max MΦ 0 :=
            (hMΦ x hxK).trans (le_max_left _ _)
          have : |deriv cutoff1D (Φ x ⟨0, hn⟩ / ε)| * ε⁻¹ * ‖∇ (fun y ↦ Φ y ⟨0, hn⟩) x‖ ≤
              Mη * ε⁻¹ * max MΦ 0 := by gcongr
          linarith [show Mη * ε⁻¹ * max MΦ 0 = Mη * max MΦ 0 / ε by ring]
        have hterm1 : |(φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ| ≤
            Mφ * (Mη * max MΦ 0 / ε) * τ := by
          rw [abs_mul]
          calc |(φ : EuclideanSpace ℝ (Fin n) → ℝ) x| * |⟪∇ (χ ε) x, g x⟫_ℝ|
              ≤ |(φ : EuclideanSpace ℝ (Fin n) → ℝ) x| * (‖∇ (χ ε) x‖ * ‖g x‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
            _ ≤ Mφ * ((Mη * max MΦ 0 / ε) * τ) := by
                gcongr <;> first | exact hMφ_val x | exact hsm.2.le
            _ = Mφ * (Mη * max MΦ 0 / ε) * τ := by ring
        have hterm2 : |u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ| ≤
            Mφ * (Mη * max MΦ 0 / ε) * τ := by
          rw [abs_mul]
          calc |u x| * |⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ|
              ≤ |u x| * (‖∇ (χ ε) x‖ * ‖∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
            _ ≤ τ * ((Mη * max MΦ 0 / ε) * Mφ) := by
                gcongr <;> first | exact hsm.1.le | exact hMφ_grad x
            _ = Mφ * (Mη * max MΦ 0 / ε) * τ := by ring
        calc |(φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ -
              u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ|
            ≤ |(φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ| +
              |u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ| := abs_sub _ _
          _ ≤ Mφ * (Mη * max MΦ 0 / ε) * τ + Mφ * (Mη * max MΦ 0 / ε) * τ :=
              add_le_add hterm1 hterm2
          _ = Bnd := by dsimp only [Bnd]; ring
      · simp only [indicator_of_notMem hxS]
        by_cases hxK : x ∈ K
        · have hxU : x ∈ U₀ := hK_U₀ hxK
          have hnot_in : Φ x ⟨0, hn⟩ < ε / 2 ∨ ε < Φ x ⟨0, hn⟩ := by
            by_contra h
            push Not at h
            exact hxS ⟨hxK, h.1, h.2⟩
          have hgrad0 : ∇ (χ ε) x = 0 := by
            rcases hnot_in with hlt | hgt
            · have hev : χ ε =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
                filter_upwards [(hΦ0_cd.continuousOn.continuousAt (hU₀.mem_nhds hxU)).eventually
                  (Iio_mem_nhds hlt)] with y hy
                have hcut : cutoff1D (Φ y ⟨0, hn⟩ / ε) = 0 :=
                  cutoff1D_eq_zero ((div_le_iff₀ hε.1).mpr (by linarith))
                simp [χ, hcut]
              rw [hev.gradient_eq, gradient_fun_const]
            · have hev : χ ε =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
                filter_upwards [hθ_one x hxK,
                  (hΦ0_cd.continuousOn.continuousAt (hU₀.mem_nhds hxU)).eventually
                    (Ioi_mem_nhds hgt)] with y hyθ hy
                simp [χ, hyθ, cutoff1D_eq_one ((one_le_div hε.1).mpr hy.le)]
              rw [hev.gradient_eq, gradient_fun_const]
          simp [hgrad0]
        · have hφ0 : (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
            image_eq_zero_of_notMem_tsupport hxK
          have hgradφ0 : ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 := by
            apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).injective
            rw [toDual_gradient, map_zero]
            exact fderiv_of_notMem_tsupport ℝ hxK
          simp [hφ0, hgradφ0]
    have hvol_Sε : volume Sε ≤ ENNReal.ofReal (Cvol * ε) := hvol ε hε.1
    have hvol_fin : volume Sε < ⊤ := hvol_Sε.trans_lt ENNReal.ofReal_lt_top
    have hInt_ind : Integrable (Sε.indicator (fun _ ↦ Bnd)) volume :=
      (integrableOn_const hvol_fin.ne).integrable_indicator hSε_meas
    have hBnd_nonneg : 0 ≤ Bnd := by positivity
    calc |∫ x, ((φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ -
            u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ)|
        ≤ ∫ x, |(φ : EuclideanSpace ℝ (Fin n) → ℝ) x * ⟪∇ (χ ε) x, g x⟫_ℝ -
            u x * ⟪∇ (χ ε) x, ∇ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x⟫_ℝ| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x, Sε.indicator (fun _ ↦ Bnd) x := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _) hInt_ind
            (ae_of_all _ hpw)
      _ = (volume Sε).toReal * Bnd := by
          rw [integral_indicator_const _ hSε_meas, smul_eq_mul, Measure.real_def]
      _ ≤ (Cvol * ε) * Bnd := by
          gcongr
          calc (volume Sε).toReal ≤ (ENNReal.ofReal (Cvol * ε)).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol_Sε
            _ = Cvol * ε := ENNReal.toReal_ofReal (by positivity)
      _ = 2 * Mφ * (Mη * max MΦ 0) * Cvol * τ := by
          dsimp only [Bnd]; field_simp [hε.1.ne']
      _ ≤ A * τ := by
          have : 2 * Mφ * (Mη * max MΦ 0) * Cvol ≤ A := by dsimp only [A]; linarith
          nlinarith
      _ = η / 2 := by dsimp only [τ]; field_simp [hA.ne']
      _ < η := half_lt_self hη
  -- Conclude `∫ x, Δ φ x • w x = 0`
  have hlim_eq : ∫ x, w x * Δ (φ : EuclideanSpace ℝ (Fin n) → ℝ) x = 0 :=
    tendsto_nhds_unique hLHS_lim
      (hRHS_lim.congr' (by
        filter_upwards [self_mem_nhdsWithin] with ε hε
        exact (hIBP_id ε hε).symm))
  simpa only [smul_eq_mul, mul_comm] using hlim_eq

/-- **Unique continuation from zero Cauchy data on a `C¹` boundary patch**: if `u` is harmonic on
a connected open subset `Ω ⊆ D` of a `C¹` domain `D`, admits a continuous gradient `g` on
`closure Ω`, and both `u` and `⟪g, ν_D⟫_ℝ` vanish on an open boundary patch `W ∩ frontier D`
adjacent to `Ω` (`W ∩ D ⊆ Ω`), then `u = 0` identically on `Ω`. -/
theorem harmonicOnNhd_eqOn_zero_of_cauchy_zero {n : ℕ} (hn : 0 < n)
    {D Ω W : Set (EuclideanSpace ℝ (Fin n))} (hD : IsC1Domain hn D)
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_sub : Ω ⊆ D)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : HarmonicOnNhd u Ω) (hgrad : HasContinuousGradOnClosure Ω u g)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_fr : z₀ ∈ frontier D)
    (hW_open : IsOpen W) (hz₀_W : z₀ ∈ W) (hWD : W ∩ D ⊆ Ω)
    (hu_zero : ∀ x ∈ W ∩ frontier D, u x = 0)
    (hgn_zero : ∀ x ∈ W ∩ frontier D, ⟪g x, c1OutwardNormal hn D x⟫_ℝ = 0) :
    ∀ x ∈ Ω, u x = 0 := by
  classical
  -- Step A: `g x = 0` on `W ∩ frontier D`
  have hu_diff : ∀ y ∈ Ω, DifferentiableAt ℝ u y := fun y hy ↦
    ((hu.contDiffOn.contDiffAt (hΩ_open.mem_nhds hy)).differentiableAt (by norm_num))
  have hg_zero : ∀ x ∈ W ∩ frontier D, g x = 0 := by
    intro x hx
    have hpar := grad_eq_inner_c1OutwardNormal_smul hD hW_open hgrad hu_diff (σ := 1)
      (Or.inl rfl) (fun y hyW ↦ ⟨fun _ hyD ↦ hWD ⟨hyW, hyD⟩, fun h ↦ by norm_num at h⟩)
      hu_zero hx.1 hx.2
    rw [hpar, hgn_zero x hx, zero_smul]
  -- Step B: take a `C¹` chart around `z₀`, shrunk into `W`, and show zero extension is harmonic
  obtain ⟨U₁, V₁, Φ, Ψ, hU₁, hV₁, hz₀U₁, hΦUV₁, hΨVU₁, hL₁, hR₁, hΦcd₁, hΨcd₁, hchart₁⟩ :=
    (isC1Domain_iff hn D).1 hD |>.2.2.2 z₀ hz₀_fr
  let U₀ : Set (EuclideanSpace ℝ (Fin n)) := U₁ ∩ W
  have hU₀ : IsOpen U₀ := hU₁.inter hW_open
  have hz₀U₀ : z₀ ∈ U₀ := ⟨hz₀U₁, hz₀_W⟩
  let V₀ : Set (EuclideanSpace ℝ (Fin n)) := V₁ ∩ Ψ ⁻¹' W
  have hV₀ : IsOpen V₀ := hΨcd₁.continuousOn.isOpen_inter_preimage hV₁ hW_open
  have hΦUV : MapsTo Φ U₀ V₀ := fun z hz ↦ ⟨hΦUV₁ hz.1, by simp [hL₁ hz.1, hz.2]⟩
  have hΨVU : MapsTo Ψ V₀ U₀ := fun y hy ↦ ⟨hΨVU₁ hy.1, hy.2⟩
  have hL : LeftInvOn Ψ Φ U₀ := hL₁.mono inter_subset_left
  have hR : RightInvOn Ψ Φ V₀ := hR₁.mono inter_subset_left
  have hΦcd : ContDiffOn ℝ 1 Φ U₀ := hΦcd₁.mono inter_subset_left
  have hΨcd : ContDiffOn ℝ 1 Ψ V₀ := hΨcd₁.mono inter_subset_left
  have hchart : ∀ x ∈ U₀, x ∈ D ↔ 0 < Φ x ⟨0, hn⟩ := fun x hx ↦ hchart₁ x hx.1
  set w : EuclideanSpace ℝ (Fin n) → ℝ := fun x ↦ if x ∈ D then u x else 0
  have ⟨hw_cont, hw_weak⟩ := weaklyHarmonicOn_zero_ext hD hΩ_open hU₀ hV₀ hΦUV hΨVU hL hR
    hΦcd hΨcd hchart (fun x hx ↦ hWD ⟨hx.1.2, hx.2⟩) hu hgrad
    (fun x hx ↦ hu_zero x ⟨hx.1.2, hx.2⟩) (fun x hx ↦ hg_zero x ⟨hx.1.2, hx.2⟩)
    (fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h)
    (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx)
  -- Step C: Weyl's lemma + real analyticity + identity theorem on ball `B ⊆ U₀` and on `Ω`
  have hw_harm : HarmonicOnNhd w U₀ :=
    (TauCeti.harmonicOnNhd_iff_weaklyHarmonicOn (μ := volume) (Ω := ⟨U₀, hU₀⟩) hw_cont).mpr hw_weak
  have hw_anal : AnalyticOnNhd ℝ w U₀ := hw_harm.analyticOnNhd
  obtain ⟨r, hr, hB_sub⟩ := Metric.isOpen_iff.mp hU₀ z₀ hz₀U₀
  let B : Set (EuclideanSpace ℝ (Fin n)) := ball z₀ r
  have hB_conn : IsPreconnected B := (convex_ball z₀ r).isPreconnected
  -- Find a point `y_out ∈ B \ closure D` where `w = 0` on a neighborhood
  have ⟨hcl, hfr⟩ := chart_closure_frontier_iff hD.isOpen hU₀ hV₀ hΦUV hL hR hΦcd hΨcd hchart
  have hΦz0 : Φ z₀ ⟨0, hn⟩ = 0 := (hfr z₀ hz₀U₀).mp hz₀_fr
  have hΨc : ContinuousAt Ψ (Φ z₀) := hΨcd.continuousOn.continuousAt (hV₀.mem_nhds (hΦUV hz₀U₀))
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.mem_nhds_iff.mp <| Filter.inter_mem
    (hV₀.mem_nhds (hΦUV hz₀U₀))
    (hΨc.preimage_mem_nhds (isOpen_ball.mem_nhds (by rw [hL hz₀U₀]; exact mem_ball_self hr)))
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, hn⟩ 1
  have hnorm_half : ‖(δ / 2) • e0‖ < δ := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ δ / 2), PiLp.norm_single,
      norm_one, mul_one]
    exact half_lt_self hδ
  -- Exterior point `y_out = Ψ (Φ z₀ - (δ/2) • e0) ∈ B \ closure D`
  let q_out : EuclideanSpace ℝ (Fin n) := Φ z₀ - (δ / 2) • e0
  obtain ⟨hq_outV, hy_outB⟩ := hδ_ball (by
    rw [mem_ball, dist_eq_norm, show q_out - Φ z₀ = -((δ / 2) • e0) by simp [q_out], norm_neg]
    exact hnorm_half)
  let y_out : EuclideanSpace ℝ (Fin n) := Ψ q_out
  have hy_out_ncl : y_out ∉ closure D := by
    intro hmem
    have hge := (hcl y_out (hB_sub hy_outB)).mp hmem
    rw [hR hq_outV] at hge
    have hneg : q_out ⟨0, hn⟩ = -(δ / 2) := by simp [q_out, e0, hΦz0]
    linarith
  have hw_ev0 : w =ᶠ[𝓝 y_out] 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hy_out_ncl] with y hy
    exact ite_eq_right_iff.mpr fun hyD ↦ absurd (subset_closure hyD) hy
  have hw_zero_B : EqOn w 0 B :=
    (hw_anal.mono hB_sub).eqOn_zero_of_preconnected_of_eventuallyEq_zero hB_conn hy_outB hw_ev0
  -- Interior point `y_in = Ψ (Φ z₀ + (δ/2) • e0) ∈ B ∩ D ⊆ Ω`
  let q_in : EuclideanSpace ℝ (Fin n) := Φ z₀ + (δ / 2) • e0
  obtain ⟨hq_inV, hy_inB⟩ := hδ_ball (by
    rw [mem_ball, dist_eq_norm, show q_in - Φ z₀ = (δ / 2) • e0 by simp [q_in]]
    exact hnorm_half)
  let y_in : EuclideanSpace ℝ (Fin n) := Ψ q_in
  have hy_inD : y_in ∈ D := by
    refine (hchart y_in (hB_sub hy_inB)).mpr ?_
    rw [hR hq_inV]
    have hpos : q_in ⟨0, hn⟩ = δ / 2 := by simp [q_in, e0, hΦz0]
    linarith
  have hy_inΩ : y_in ∈ Ω := hWD ⟨(hB_sub hy_inB).2, hy_inD⟩
  have hu_ev0 : u =ᶠ[𝓝 y_in] 0 := by
    have hy_in_ball : y_in ∈ B := hy_inB
    filter_upwards [(isOpen_ball.inter hΩ_open).mem_nhds
      (show y_in ∈ B ∩ Ω from ⟨hy_in_ball, hy_inΩ⟩)] with y hy
    have hwy : w y = 0 := hw_zero_B hy.1
    exact (ite_eq_left_iff.mpr fun h ↦ absurd (hΩ_sub hy.2) h).symm.trans hwy
  have hu_zero_Ω : EqOn u 0 Ω :=
    hu.analyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩ_conn.isPreconnected
      hy_inΩ hu_ev0
  exact fun x hx ↦ hu_zero_Ω hx

/-- Under the hypotheses of `harmonicOnNhd_eqOn_zero_of_cauchy_zero`, both `u` and its continuous
gradient extension `g` vanish identically on `closure Ω`. -/
theorem eqOn_zero_closure_of_cauchy_zero {n : ℕ} (hn : 0 < n)
    {D Ω W : Set (EuclideanSpace ℝ (Fin n))} (hD : IsC1Domain hn D)
    (hΩ_open : IsOpen Ω) (hΩ_conn : IsConnected Ω) (hΩ_sub : Ω ⊆ D)
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hu : HarmonicOnNhd u Ω) (hgrad : HasContinuousGradOnClosure Ω u g)
    {z₀ : EuclideanSpace ℝ (Fin n)} (hz₀_fr : z₀ ∈ frontier D)
    (hW_open : IsOpen W) (hz₀_W : z₀ ∈ W) (hWD : W ∩ D ⊆ Ω)
    (hu_zero : ∀ x ∈ W ∩ frontier D, u x = 0)
    (hgn_zero : ∀ x ∈ W ∩ frontier D, ⟪g x, c1OutwardNormal hn D x⟫_ℝ = 0) :
    (∀ x ∈ closure Ω, u x = 0) ∧ (∀ x ∈ closure Ω, g x = 0) := by
  have hu0 : ∀ x ∈ Ω, u x = 0 :=
    harmonicOnNhd_eqOn_zero_of_cauchy_zero hn hD hΩ_open hΩ_conn hΩ_sub hu hgrad hz₀_fr
      hW_open hz₀_W hWD hu_zero hgn_zero
  have hg0 : ∀ x ∈ Ω, g x = 0 := fun x hx ↦ by
    rw [← hgrad.gradient_eq hx]
    have hev : u =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hΩ_open.mem_nhds hx] with y hy
      exact hu0 y hy
    rw [hev.gradient_eq, gradient_fun_const]
  exact ⟨fun x hx ↦ (Set.EqOn.of_subset_closure (f := u) (g := 0) hu0
      hgrad.continuousOn_val continuousOn_const subset_closure Subset.rfl) hx,
    fun x hx ↦ (Set.EqOn.of_subset_closure (f := g) (g := 0) hg0
      hgrad.continuousOn_grad continuousOn_const subset_closure Subset.rfl) hx⟩

/-- Non-degenerate 2D witness verifying that all hypotheses of
`harmonicOnNhd_eqOn_zero_of_cauchy_zero` are jointly satisfiable on the unit disk
`D = Ω = ball 0 1` in `ℝ²` with `W = univ`, `u = 0`, `g = 0`, and boundary point `z₀ = e₀`. -/
theorem exists_cauchy_zero_unitBall2D :
    let hn : 0 < 2 := by omega
    let D : Set (EuclideanSpace ℝ (Fin 2)) := ball 0 1
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := D
    let W : Set (EuclideanSpace ℝ (Fin 2)) := univ
    let z₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single ⟨0, hn⟩ 1
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := 0
    let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := 0
    IsC1Domain hn D ∧ IsOpen Ω ∧ IsConnected Ω ∧ Ω ⊆ D ∧
      HarmonicOnNhd u Ω ∧ HasContinuousGradOnClosure Ω u g ∧
      z₀ ∈ frontier D ∧ IsOpen W ∧ z₀ ∈ W ∧ W ∩ D ⊆ Ω ∧
      (∀ x ∈ W ∩ frontier D, u x = 0) ∧
      (∀ x ∈ W ∩ frontier D, ⟪g x, c1OutwardNormal hn D x⟫_ℝ = 0) := by
  have hn : 0 < 2 := by omega
  have hD : IsC1Domain hn (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    isC1Domain_ball hn 0 zero_lt_one
  have hconn : IsConnected (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
    ⟨⟨0, mem_ball_self zero_lt_one⟩, (convex_ball (0 : EuclideanSpace ℝ (Fin 2)) 1).isPreconnected⟩
  have hz₀_fr : EuclideanSpace.single (⟨0, hn⟩ : Fin 2) (1 : ℝ) ∈
      frontier (ball (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
    rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, mem_sphere_zero_iff_norm,
      PiLp.norm_single, norm_one]
  refine ⟨hD, isOpen_ball, hconn, Subset.rfl, harmonicOnNhd_const 0,
    HasContinuousGradOnClosure.zero _, hz₀_fr, isOpen_univ, mem_univ _, inter_subset_right,
    fun _ _ ↦ rfl, fun _ _ ↦ ?_⟩
  simp

end CauchyUniqueness

end EllipticPDE

end
