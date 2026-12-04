/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.FisherKPP.CauchySymmetry
public import PaperLib.Analysis.PDE.FisherKPP.StrongMaxHopf
public import PaperLib.Analysis.PDE.FisherKPP.TravelingWave

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Topology.Connected.PathConnected
import TauCeti.AlgebraicTopology.Singular.BrouwerFixedPoint
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.LocalExtr
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation
import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.Basic

/-!
# One-Dimensional Fisher--KPP Heaviside Solution and KPP Steepness Comparison

This module develops the one-dimensional Fisher--KPP Cauchy solution starting from the Heaviside
step function `heaviside1D` and proves the Kolmogorov--Petrovskii--Piskunov (1937) steepness
comparison theorem against the canonical minimal-speed traveling front `kppFront f`, entirely in
standard Lean axioms without Bramson shift machinery.

## Main declarations

* `TauCeti.PDE.heaviside1D`: the indicator function of `{x : ℝ¹ | x 0 ≤ 0}`.
* `TauCeti.PDE.kppHeavisideSol`: the one-dimensional Fisher--KPP Cauchy solution
  `(t, x) ↦ kppSol f heaviside1D t (EuclideanSpace.single 0 x)`.
* `TauCeti.PDE.kppHeavisideSol_le_two_mul_kppFront`: upper comparison
  `kppHeavisideSol f t x ≤ 2 * kppFront f (x - kppMinimalSpeed f * t)`.
* `TauCeti.PDE.kppHeavisideSol_mem_Ioo`: strict bounds `0 < kppHeavisideSol f t x < 1` for `t > 0`.
* `TauCeti.PDE.tendsto_kppHeavisideSol_atBot`, `TauCeti.PDE.tendsto_kppHeavisideSol_atTop`:
  spatial limits `1` at `-∞` and `0` at `+∞`.
* `TauCeti.PDE.strictAnti_kppHeavisideSol`: strict spatial monotonicity for `t > 0`.
* `TauCeti.PDE.existsUnique_kppHeavisideSol_eq_half`, `TauCeti.PDE.kppHeavisideMedian`,
  `TauCeti.PDE.kppHeavisideSol_median`, `TauCeti.PDE.kppHeavisideMedian_eq_iff`,
  `TauCeti.PDE.kppHeavisideMedian_le`: unique median location and linear speed upper bound.
* `TauCeti.PDE.exists_path_intersection_rectangle`, `TauCeti.PDE.exists_path_intersection_strip`:
  two-dimensional topological path-crossing lemmas deduced from Brouwer's fixed-point theorem.
* `TauCeti.PDE.kppHeavisideSol_le_kppFront_of_nonneg`,
  `TauCeti.PDE.kppFront_le_kppHeavisideSol_of_nonpos`: KPP (1937) steepness comparison of the
  median-centered Heaviside solution against `kppFront f`.
* `TauCeti.PDE.kppHeavisideSol_logistic_witness`: concrete non-vacuity witness for the logistic
  reaction `s ↦ s * (1 - s)` at `t = 1`.

## Source correspondence

* Kolmogorov--Petrovskii--Piskunov (1937) single-crossing steepness comparison of the Heaviside
  Fisher--KPP solution against the minimal-speed traveling front.
-/

public section

noncomputable section

namespace TauCeti

namespace PDE

open Filter InnerProductSpace Laplacian MeasureTheory Metric Real Set Topology
open scoped Convolution NNReal RealInnerProductSpace unitInterval

/-! ### Private analytic helpers -/

section Helpers

/-- Canonical linear isometry equivalence identifying `ℝ¹` with `ℝ`. -/
private def iso1D : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun p := p 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun s := EuclideanSpace.single 0 s
  left_inv p := by ext i; fin_cases i; simp
  right_inv _ := by simp
  norm_map' p := by
    change ‖p 0‖ = ‖p‖
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]

/-- Translation affine isometry `y ↦ y + single 0 a` on `ℝ¹`. -/
private def translate1D (a : ℝ) : EuclideanSpace ℝ (Fin 1) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 1) :=
  AffineIsometryEquiv.vaddConst ℝ (EuclideanSpace.single 0 a)

private lemma translate1D_apply (a : ℝ) (y : EuclideanSpace ℝ (Fin 1)) :
    translate1D a y = y + EuclideanSpace.single 0 a := by
  simp [translate1D, vadd_eq_add]

private lemma measurePreserving_translate1D (a : ℝ) :
    MeasurePreserving (translate1D a).toIsometryEquiv volume volume := by
  have heq : ((translate1D a).toIsometryEquiv :
      EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) =
      fun y ↦ y + EuclideanSpace.single 0 a := funext (translate1D_apply a)
  rw [heq]; exact measurePreserving_add_right volume _

private lemma laplacian_eq_deriv_deriv_1D {u : EuclideanSpace ℝ (Fin 1) → ℝ} (x : ℝ) :
    Δ u (EuclideanSpace.single 0 x) =
      deriv (deriv fun y : ℝ ↦ u (EuclideanSpace.single 0 y)) x := by
  have hcomp : u = (fun y : ℝ ↦ u (EuclideanSpace.single 0 y)) ∘ iso1D := funext fun p ↦ by
    change u p = u (iso1D.symm (iso1D p)); rw [iso1D.symm_apply_apply]
  conv_lhs => rw [hcomp, show EuclideanSpace.single (0 : Fin 1) x = iso1D.symm x from rfl]
  rw [congrFun (laplacian_comp_linearIsometryEquiv_right iso1D _) (iso1D.symm x)]
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply,
    laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_zero]

private lemma continuous_eval_time {N : ℕ} {u : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hu : ContinuousOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ)) {t : ℝ} (ht : 0 < t) :
    Continuous (u t) := by
  simpa [Function.comp_def] using
    hu.comp_continuous (continuous_const.prodMk continuous_id) fun y ↦ ⟨ht, mem_univ y⟩

private lemma tendsto_setIntegral_abs_sub_of_continuousOn_Ici {N : ℕ}
    {v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hv : ContinuousOn (Function.uncurry v) (Ici (0 : ℝ) ×ˢ univ))
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) :
    Tendsto (fun t ↦ ∫ y in K, |v t y - v 0 y|) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
    (hv.mono (prod_mono Icc_subset_Ici_self (subset_univ K)))
  have hzero : ∫ _y in K, (0 : ℝ) = 0 := by simp
  conv_rhs => rw [← hzero]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 2 * max M 0) ?_ ?_
    (integrableOn_const hK.measure_lt_top.ne) ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    have hv_t : ContinuousOn (v t) K :=
      hv.comp (continuous_const.prodMk continuous_id).continuousOn fun y _ ↦ ⟨ht.1.le, mem_univ y⟩
    have hv_0 : ContinuousOn (v 0) K :=
      hv.comp (continuous_const.prodMk continuous_id).continuousOn fun y _ ↦ ⟨le_rfl, mem_univ y⟩
    exact (hv_t.sub hv_0).abs.aestronglyMeasurable hK.measurableSet
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
    rw [Real.norm_eq_abs, abs_abs]
    have h1 : |v t y| ≤ M := by simpa [Real.norm_eq_abs] using hM (t, y) ⟨⟨ht.1.le, ht.2.le⟩, hy⟩
    have h2 : |v 0 y| ≤ M := by simpa [Real.norm_eq_abs] using hM (0, y) ⟨⟨le_rfl, zero_le_one⟩, hy⟩
    linarith [abs_sub (v t y) (v 0 y), le_max_left M 0]
  · filter_upwards [ae_restrict_mem hK.measurableSet] with y _
    have hmap : Tendsto (fun t : ℝ ↦ (t, y)) (𝓝[>] 0) (𝓝[Ici (0 : ℝ) ×ˢ univ] (0, y)) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨(continuous_id.prodMk continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,
          by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); exact ⟨ht.le, mem_univ y⟩⟩
    have htend : Tendsto (fun t ↦ v t y) (𝓝[>] 0) (𝓝 (v 0 y)) :=
      (hv (0, y) ⟨le_rfl, mem_univ y⟩).tendsto.comp hmap
    simpa [sub_self] using (htend.sub (tendsto_const_nhds (x := v 0 y))).abs

private lemma tendsto_setIntegral_max_sub_of_continuous_sub_sol {N : ℕ}
    {u v : ℝ → EuclideanSpace ℝ (Fin N) → ℝ} {u₀ v₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hu_c : ContinuousOn (Function.uncurry u) (Ioi (0 : ℝ) ×ˢ univ))
    (hv_c : ContinuousOn (Function.uncurry v) (Ioi (0 : ℝ) ×ˢ univ))
    (hu₀_loc : LocallyIntegrable u₀ volume) (hv₀_loc : LocallyIntegrable v₀ volume)
    (hle : u₀ ≤ᵐ[volume] v₀)
    (hu_t : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      Tendsto (fun t ↦ ∫ x in K, |u t x - u₀ x|) (𝓝[>] 0) (𝓝 0))
    (hv_t : ∀ K : Set (EuclideanSpace ℝ (Fin N)), IsCompact K →
      Tendsto (fun t ↦ ∫ x in K, |v t x - v₀ x|) (𝓝[>] 0) (𝓝 0))
    {K : Set (EuclideanSpace ℝ (Fin N))} (hK : IsCompact K) :
    Tendsto (fun t ↦ ∫ x in K, max (u t x - v t x) 0) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun t ↦ setIntegral_nonneg hK.measurableSet
    fun _ _ ↦ le_max_right _ _) ?_ (by simpa using (hu_t K hK).add (hv_t K hK))
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hint_m : IntegrableOn (fun x ↦ max (u t x - v t x) 0) K :=
    (((continuous_eval_time hu_c ht).sub (continuous_eval_time hv_c ht)).max
      continuous_const).continuousOn.integrableOn_compact hK
  have hint_u : IntegrableOn (fun x ↦ |u t x - u₀ x|) K :=
    (((continuous_eval_time hu_c ht).continuousOn.integrableOn_compact hK).sub
      (hu₀_loc.integrableOn_isCompact hK)).abs
  have hint_v : IntegrableOn (fun x ↦ |v t x - v₀ x|) K :=
    (((continuous_eval_time hv_c ht).continuousOn.integrableOn_compact hK).sub
      (hv₀_loc.integrableOn_isCompact hK)).abs
  calc ∫ x in K, max (u t x - v t x) 0
      ≤ ∫ x in K, (|u t x - u₀ x| + |v t x - v₀ x|) := by
        refine setIntegral_mono_ae_restrict hint_m (hint_u.add hint_v) ?_
        filter_upwards [ae_restrict_of_ae hle] with x hx
        have h1 : u t x - u₀ x ≤ |u t x - u₀ x| := le_abs_self _
        have h2 : v₀ x - v t x ≤ |v t x - v₀ x| := by rw [abs_sub_comm]; exact le_abs_self _
        exact max_le (by linarith) (add_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = (∫ x in K, |u t x - u₀ x|) + ∫ x in K, |v t x - v₀ x| := integral_add hint_u hint_v

/-- Lower comparison of `kppSol f u₀` against the heat Cauchy potential of any continuous initial
minorant `g ≤ u₀`. -/
private lemma heatCauchyPotential_le_kppSol {N : ℕ} {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {g u₀ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hg_cont : Continuous g) (hg_Icc : ∀ x, g x ∈ Icc (0 : ℝ) 1)
    (hu₀_m : AEStronglyMeasurable u₀ volume) (hu₀_Icc : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1)
    (hle : g ≤ᵐ[volume] u₀) {t : ℝ} (ht : 0 < t) (x : EuclideanSpace ℝ (Fin N)) :
    heatCauchyPotential g t x ≤ kppSol f u₀ t x := by
  have hg_norm : ∀ y, ‖g y‖ ≤ 1 := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hg_Icc y).1]; exact (hg_Icc y).2
  have hu := isFisherKPPSolution_kppSol hf hu₀_m hu₀_Icc
  have hpot_cont : Continuous (Function.uncurry (heatCauchyPotential g)) :=
    continuous_heatCauchyPotential hg_cont hg_norm
  refine le_of_classical_subsol_le_supersol hf hpot_cont.continuousOn hu.continuousOn
    (fun _ _ ↦ ⟨1, fun s hs y ↦ by
      have h1 : heatCauchyPotential g s y ≤ 1 := (le_abs_self _).trans
        (by simpa [Real.norm_eq_abs] using norm_heatCauchyPotential_le hg_norm s y)
      linarith [(hu.mem_Icc hs.1 y).1, h1]⟩)
    (fun s hs y ↦ by
      rw [heatCauchyPotential_eq_convolution_fun g hs]
      exact ((contDiff_heatKernel_convolution hs
        (ae_of_all _ hg_norm)).of_le (by norm_num)).contDiffAt)
    (fun s hs y ↦ hu.contDiffAt_space hs y)
    (fun s hs y ↦ (hasDerivAt_heatCauchyPotential_of_ae_norm_le
      (ae_of_all _ hg_norm) hs y).differentiableAt)
    (fun s hs y ↦ hu.differentiableAt_time hs y)
    (fun s hs y ↦ by
      rw [(hasDerivAt_heatCauchyPotential_of_ae_norm_le
        (ae_of_all _ hg_norm) hs y).deriv]
      exact le_add_of_nonneg_right (kppExt_nonneg hf _))
    (fun s hs y ↦ (hu.deriv_eq hs y).ge)
    (fun K hK ↦ tendsto_setIntegral_max_sub_of_continuous_sub_sol
      hpot_cont.continuousOn hu.continuousOn hg_cont.locallyIntegrable hu.locallyIntegrable hle
      (fun K' hK' ↦ by
        simpa only [heatCauchyPotential_zero] using
          tendsto_setIntegral_abs_sub_of_continuousOn_Ici hpot_cont.continuousOn hK')
      (fun K' hK' ↦ hu.tendsto_setIntegral_abs_sub hK') hK)
    t ht x

/-- Joint continuity of `kppSol f u₀` up to `t = 0` on `[0, ∞) × ℝᴺ` whenever `u₀` is continuous
and takes values in `[0, 1]`. -/
private lemma continuousOn_kppSol_Ici {N : ℕ} {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {u₀ : EuclideanSpace ℝ (Fin N) → ℝ} (hu₀_cont : Continuous u₀)
    (hu₀_Icc : ∀ x, u₀ x ∈ Icc (0 : ℝ) 1) :
    ContinuousOn (Function.uncurry (kppSol f u₀)) (Ici (0 : ℝ) ×ˢ univ) := by
  have hu := isFisherKPPSolution_kppSol hf hu₀_cont.aestronglyMeasurable hu₀_Icc
  have hu₀_norm : ∀ y, ‖u₀ y‖ ≤ 1 := fun y ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hu₀_Icc y).1]; exact (hu₀_Icc y).2
  have hpot_cont : Continuous (Function.uncurry (heatCauchyPotential u₀)) :=
    continuous_heatCauchyPotential hu₀_cont hu₀_norm
  have hupper_cont : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      Real.exp (kppDerivZero f * p.1) * heatCauchyPotential u₀ p.1 p.2 :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_fst)).mul hpot_cont
  rintro ⟨t, x⟩ ⟨ht, -⟩
  rcases eq_or_lt_of_le (ht : 0 ≤ t) with rfl | ht_pos
  · have hlow : Tendsto (Function.uncurry (heatCauchyPotential u₀))
        (𝓝[Ici (0 : ℝ) ×ˢ univ] (0, x)) (𝓝 (u₀ x)) := by
      have h0 : Function.uncurry (heatCauchyPotential u₀) (0, x) = u₀ x := by
        simp [heatCauchyPotential_zero]
      exact h0 ▸ hpot_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hhi : Tendsto (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
          Real.exp (kppDerivZero f * p.1) * heatCauchyPotential u₀ p.1 p.2)
        (𝓝[Ici (0 : ℝ) ×ˢ univ] (0, x)) (𝓝 (u₀ x)) := by
      have h0 : Real.exp (kppDerivZero f * 0) * heatCauchyPotential u₀ 0 x = u₀ x := by
        simp [heatCauchyPotential_zero]
      exact h0 ▸ hupper_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, Function.uncurry_apply_pair, kppSol_zero]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with ⟨s, y⟩ ⟨hs, _⟩
      rcases eq_or_lt_of_le (hs : 0 ≤ s) with rfl | hs_pos
      · simp [heatCauchyPotential_zero, kppSol_zero]
      · exact heatCauchyPotential_le_kppSol hf hu₀_cont hu₀_Icc
          hu₀_cont.aestronglyMeasurable hu₀_Icc EventuallyLE.rfl hs_pos y
    · filter_upwards [self_mem_nhdsWithin] with ⟨s, y⟩ ⟨hs, _⟩
      rcases eq_or_lt_of_le (hs : 0 ≤ s) with rfl | hs_pos
      · simp [heatCauchyPotential_zero, kppSol_zero]
      · simpa only [Function.uncurry_apply_pair,
            heatCauchyPotential_eq_convolution u₀ hs_pos y] using
          kppSol_le_exp_mul_heatKernel_convolution hf hu₀_cont.aestronglyMeasurable hu₀_Icc
            hs_pos y
  · exact (hu.continuousOn.continuousAt
      ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht_pos, mem_univ x⟩)).continuousWithinAt

end Helpers

/-! ### One-dimensional Heaviside solution and median -/

section Heaviside

/-- The one-dimensional Heaviside step function `1_{(-∞, 0]}` on `ℝ¹`. -/
def heaviside1D : EuclideanSpace ℝ (Fin 1) → ℝ :=
  Set.indicator {x | x 0 ≤ 0} (fun _ ↦ 1)

theorem heaviside1D_def :
    heaviside1D = Set.indicator {x : EuclideanSpace ℝ (Fin 1) | x 0 ≤ 0} (fun _ ↦ 1) := by
  rfl

@[simp, grind =]
theorem heaviside1D_apply_of_nonpos {x : EuclideanSpace ℝ (Fin 1)} (hx : x 0 ≤ 0) :
    heaviside1D x = 1 :=
  indicator_of_mem hx _

@[simp, grind =]
theorem heaviside1D_apply_of_pos {x : EuclideanSpace ℝ (Fin 1)} (hx : 0 < x 0) :
    heaviside1D x = 0 :=
  indicator_of_notMem (not_le_of_gt hx) _

theorem aestronglyMeasurable_heaviside1D : AEStronglyMeasurable heaviside1D volume :=
  aestronglyMeasurable_const.indicator
    (isClosed_le (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const).measurableSet

theorem heaviside1D_mem_Icc (x : EuclideanSpace ℝ (Fin 1)) : heaviside1D x ∈ Icc (0 : ℝ) 1 := by
  by_cases hx : x 0 ≤ 0
  · simp [hx]
  · simp [not_le.mp hx]

/-- The one-dimensional Fisher--KPP Cauchy solution with Heaviside step initial datum
`heaviside1D`. -/
def kppHeavisideSol (f : ℝ → ℝ) (t x : ℝ) : ℝ :=
  kppSol f heaviside1D t (EuclideanSpace.single 0 x)

theorem kppHeavisideSol_def (f : ℝ → ℝ) (t x : ℝ) :
    kppHeavisideSol f t x = kppSol f heaviside1D t (EuclideanSpace.single 0 x) := by
  rfl

/-- Upper comparison of the Heaviside Fisher--KPP solution against twice the minimal-speed
traveling front: `kppHeavisideSol f t x ≤ 2 * kppFront f (x - kppMinimalSpeed f * t)`. -/
theorem kppHeavisideSol_le_two_mul_kppFront {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    kppHeavisideSol f t x ≤ 2 * kppFront f (x - kppMinimalSpeed f * t) := by
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let S : Finset (EuclideanSpace ℝ (Fin 1)) := {e₀}
  let V : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := retractingFrontSum f S 0 0
  have hV_eq : ∀ s y, V s y = 2 * kppFront f (y 0 - kppMinimalSpeed f * s) := fun s y ↦ by
    simp only [V, S, retractingFrontSum_def, Finset.sum_singleton, sub_zero, zero_div, add_zero]
    have hinner : ⟪y, e₀⟫_ℝ = y 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [e₀, dotProduct]
    rw [hinner]
  have hV_cd := contDiff_retractingFrontSum hf S 0 0
  have hu := isFisherKPPSolution_kppSol hf aestronglyMeasurable_heaviside1D heaviside1D_mem_Icc
  have hinit_le : heaviside1D ≤ᵐ[volume] V 0 := ae_of_all _ fun y ↦ by
    rw [hV_eq 0 y, mul_zero, sub_zero]
    by_cases hy : y 0 ≤ 0
    · rw [heaviside1D_apply_of_nonpos hy]
      linarith [kppFront_zero hf ▸ (strictAnti_kppFront hf).antitone hy]
    · rw [heaviside1D_apply_of_pos (not_le.mp hy)]
      linarith [(kppFront_mem_Ioo hf (y 0)).1]
  have hcmp := le_of_classical_subsol_le_supersol hf hu.continuousOn
    (hV_cd.continuous.continuousOn.mono (subset_univ _))
    (fun _ _ ↦ ⟨1, fun s hs y ↦ by
      linarith [(hu.mem_Icc hs.1 y).2,
        retractingFrontSum_pos hf (Finset.singleton_nonempty e₀) 0 0 s y]⟩)
    (fun s hs y ↦ hu.contDiffAt_space hs y)
    (fun s _ y ↦ (hV_cd.comp (contDiff_const.prodMk contDiff_id)).contDiffAt)
    (fun s hs y ↦ hu.differentiableAt_time hs y)
    (fun s _ y ↦ (hV_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by norm_num) s)
    (fun s hs y ↦ (hu.deriv_eq hs y).le)
    (fun s _ y ↦ by
      have hp := kppExt_le_deriv_sub_laplacian_retractingFrontSum hf
        (fun e' he' ↦ by rw [Finset.mem_singleton.mp he']; exact he₀) 0 0 s y
      linarith)
    (fun K hK ↦ tendsto_setIntegral_max_sub_of_continuous_sub_sol hu.continuousOn
      (hV_cd.continuous.continuousOn.mono (subset_univ _)) hu.locallyIntegrable
      (hV_cd.continuous.comp (continuous_const.prodMk continuous_id)).locallyIntegrable hinit_le
      (fun K' hK' ↦ hu.tendsto_setIntegral_abs_sub hK')
      (fun K' hK' ↦ tendsto_setIntegral_abs_sub_of_continuousOn_Ici
        (hV_cd.continuous.continuousOn.mono (subset_univ _)) hK') hK)
    t ht (EuclideanSpace.single 0 x)
  rw [kppHeavisideSol_def]
  exact hcmp.trans_eq (by simpa [V] using hV_eq t (EuclideanSpace.single 0 x))

/-- Right spatial limit of the Heaviside Fisher--KPP solution:
`kppHeavisideSol f t x → 0` as `x → +∞`. -/
theorem tendsto_kppHeavisideSol_atTop {f : ℝ → ℝ} (hf : IsFisherKPP f) {t : ℝ} (ht : 0 < t) :
    Tendsto (kppHeavisideSol f t) atTop (𝓝 0) := by
  have hshift : Tendsto (fun x : ℝ ↦ x - kppMinimalSpeed f * t) atTop atTop := by
    simpa [sub_eq_add_neg] using
      tendsto_id.atTop_add (tendsto_const_nhds (x := -(kppMinimalSpeed f * t)))
  have hupper : Tendsto (fun x : ℝ ↦ 2 * kppFront f (x - kppMinimalSpeed f * t)) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using
      ((tendsto_kppFront_atTop hf).comp hshift).const_mul 2
  exact squeeze_zero
    (fun x ↦ (kppSol_mem_Icc hf aestronglyMeasurable_heaviside1D heaviside1D_mem_Icc t _).1)
    (fun x ↦ kppHeavisideSol_le_two_mul_kppFront hf ht x) hupper

/-- Left spatial limit of the Heaviside Fisher--KPP solution:
`kppHeavisideSol f t x → 1` as `x → -∞`. -/
theorem tendsto_kppHeavisideSol_atBot {f : ℝ → ℝ} (hf : IsFisherKPP f) {t : ℝ} (ht : 0 < t) :
    Tendsto (kppHeavisideSol f t) atBot (𝓝 1) := by
  let g : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ min 1 (max 0 (-y 0))
  have hg_cont : Continuous g :=
    continuous_const.min (continuous_const.max (EuclideanSpace.proj (0 : Fin 1)).continuous.neg)
  have hg_Icc : ∀ y, g y ∈ Icc (0 : ℝ) 1 := fun y ↦
    ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hg_le : g ≤ᵐ[volume] heaviside1D := ae_of_all _ fun y ↦ by
    by_cases hy : y 0 ≤ 0
    · rw [heaviside1D_apply_of_nonpos hy]; exact (hg_Icc y).2
    · have hpos : 0 < y 0 := not_le.mp hy
      rw [heaviside1D_apply_of_pos hpos]
      simp [g, max_eq_left (by linarith : -y 0 ≤ 0)]
  have hpot_tendsto :
      Tendsto (fun x : ℝ ↦ heatCauchyPotential g t (EuclideanSpace.single 0 x)) atBot (𝓝 1) := by
    have heq : (fun x : ℝ ↦ heatCauchyPotential g t (EuclideanSpace.single 0 x)) =
        fun x ↦ ∫ z : EuclideanSpace ℝ (Fin 1),
          heatKernel t z * g (EuclideanSpace.single 0 x - z) := funext fun x ↦ by
      rw [heatCauchyPotential_eq_convolution g ht, convolution_def]; rfl
    rw [heq, ← integral_heatKernel (E := EuclideanSpace ℝ (Fin 1)) ht]
    refine tendsto_integral_filter_of_dominated_convergence (heatKernel t)
      (Eventually.of_forall fun x ↦ (((contDiff_heatKernel (k := 0) t).continuous).mul
        (hg_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (heatKernel_pos ht z),
          abs_of_nonneg (hg_Icc _).1]
        exact mul_le_of_le_one_right (heatKernel_pos ht z).le (hg_Icc _).2)
      (integrable_heatKernel ht) (ae_of_all _ fun z ↦ tendsto_const_nhds.congr' ?_)
    filter_upwards [Iic_mem_atBot (z 0 - 1)] with x hx
    have hx' : x ≤ z 0 - 1 := mem_Iic.mp hx
    have hcoord : (EuclideanSpace.single (0 : Fin 1) x - z) 0 ≤ -1 := by
      simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte]; linarith
    have hgz : g (EuclideanSpace.single 0 x - z) = 1 :=
      min_eq_left (le_max_of_le_right (by linarith))
    rw [hgz, mul_one]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hpot_tendsto tendsto_const_nhds
    (fun x ↦ heatCauchyPotential_le_kppSol hf hg_cont hg_Icc
      aestronglyMeasurable_heaviside1D heaviside1D_mem_Icc hg_le ht _)
    (fun x ↦ (kppSol_mem_Icc hf aestronglyMeasurable_heaviside1D heaviside1D_mem_Icc t _).2)

/-- Strict `(0, 1)` bounds for the Heaviside Fisher--KPP solution at all positive times. -/
theorem kppHeavisideSol_mem_Ioo {f : ℝ → ℝ} (hf : IsFisherKPP f) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    kppHeavisideSol f t x ∈ Ioo (0 : ℝ) 1 := by
  have hpos : 0 < kppHeavisideSol f t x := by
    refine kppSol_strict_pos_of_pos_on_ball hf aestronglyMeasurable_heaviside1D heaviside1D_mem_Icc
      (x₀ := EuclideanSpace.single 0 (-1)) (r := 1 / 2) (c := 1) (by norm_num) one_pos ?_ ht _
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have hdist : |y 0 + 1| < 1 / 2 := by
      have h1 := PiLp.norm_apply_le (y - EuclideanSpace.single (0 : Fin 1) (-1)) 0
      simp only [PiLp.sub_apply, PiLp.single_apply, ↓reduceIte, sub_neg_eq_add,
        Real.norm_eq_abs] at h1
      rw [mem_ball, dist_eq_norm] at hy
      exact h1.trans_lt hy
    rw [heaviside1D_apply_of_nonpos (by linarith [(abs_lt.mp hdist).2])]
  have hlt1 : kppHeavisideSol f t x < 1 := by
    have hu := isFisherKPPSolution_kppSol hf aestronglyMeasurable_heaviside1D heaviside1D_mem_Icc
    obtain ⟨L, hL⟩ := hf.exists_lipschitzWith_kppExt
    let w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun s y ↦ 1 - kppSol f heaviside1D s y
    have ht2 : 0 < t / 2 := half_pos ht
    obtain ⟨x₀, hx₀⟩ := ((tendsto_kppHeavisideSol_atTop hf ht2).eventually
      (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
    have hw_pos := wholeSpace_strict_pos_of_nonneg_supersol (t₀ := t / 2) (t₁ := t)
      (L := (L : ℝ)) (M := 1) (w := w)
      (continuousOn_const.sub (hu.continuousOn.mono
        (prod_mono (fun s (hs : s ∈ Icc (t / 2) t) ↦ ht2.trans_le hs.1) le_rfl)))
      (fun s hs y ↦ by
        have hI := hu.mem_Icc (ht2.trans_le hs.1) y
        rw [abs_of_nonneg (sub_nonneg.mpr hI.2)]; linarith [hI.1])
      (fun s hs y ↦ sub_nonneg.mpr (hu.mem_Icc (ht2.trans_le hs.1) y).2)
      (fun s hs ↦ contDiff_const.sub (contDiff_iff_contDiffAt.mpr
        fun y ↦ hu.contDiffAt_space (ht2.trans hs.1) y))
      (fun s hs y ↦
        (differentiableAt_const (1 : ℝ)).sub (hu.differentiableAt_time (ht2.trans hs.1) y))
      (fun s hs y ↦ by
        have hs' : 0 < s := ht2.trans hs.1
        have hdt : deriv (fun r ↦ w r y) s = -deriv (fun r ↦ kppSol f heaviside1D r y) s :=
          ((hu.differentiableAt_time hs' y).hasDerivAt.const_sub 1).deriv
        have hlap : Δ (w s) y = -Δ (kppSol f heaviside1D s) y := by
          have hw_eq : w s = (fun _ ↦ (1 : ℝ)) - kppSol f heaviside1D s := rfl
          rw [hw_eq, (contDiffAt_const (c := (1 : ℝ))).laplacian_sub (hu.contDiffAt_space hs' y),
            laplacian_const]
          simp
        have hlip : kppExt f (kppSol f heaviside1D s y) ≤ (L : ℝ) * w s y := by
          have hdist := hL.dist_le_mul (kppSol f heaviside1D s y) 1
          rw [kppExt_of_mem_Icc (right_mem_Icc.mpr zero_le_one), hf.map_one,
            Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg (kppExt_nonneg hf _),
            abs_of_nonpos (sub_nonpos.mpr (hu.mem_Icc hs' y).2)] at hdist
          simpa [w] using hdist
        rw [hdt, hlap, hu.deriv_eq hs' y]; linarith)
      ⟨EuclideanSpace.single 0 x₀, by change 0 < 1 - kppHeavisideSol f (t / 2) x₀; linarith⟩
      t ⟨half_lt_self ht, le_rfl⟩ (EuclideanSpace.single 0 x)
    change 0 < 1 - kppHeavisideSol f t x at hw_pos
    linarith
  exact ⟨hpos, hlt1⟩

/-- Strict spatial monotonicity of the Heaviside Fisher--KPP solution for all `t > 0`. -/
theorem strictAnti_kppHeavisideSol {f : ℝ → ℝ} (hf : IsFisherKPP f) {t : ℝ} (ht : 0 < t) :
    StrictAnti (kppHeavisideSol f t) := by
  intro x₁ x₂ hx
  set a : ℝ := x₂ - x₁
  have ha : 0 < a := sub_pos.mpr hx
  let shift : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 a
  let A := translate1D a
  have hmeas_shift : AEStronglyMeasurable (heaviside1D ∘ A.toIsometryEquiv) volume :=
    aestronglyMeasurable_heaviside1D.comp_measurePreserving (measurePreserving_translate1D a)
  have hle_init : heaviside1D ∘ A.toIsometryEquiv ≤ᵐ[volume] heaviside1D := ae_of_all _ fun y ↦ by
    change heaviside1D (A y) ≤ heaviside1D y
    rw [translate1D_apply]
    by_cases hy : (y + shift) 0 ≤ 0
    · have hy0 : y 0 ≤ 0 := by
        have : (y + shift) 0 = y 0 + a := by simp [shift]
        linarith
      rw [heaviside1D_apply_of_nonpos hy, heaviside1D_apply_of_nonpos hy0]
    · rw [heaviside1D_apply_of_pos (not_le.mp hy)]; exact (heaviside1D_mem_Icc y).1
  have hu := isFisherKPPSolution_kppSol hf aestronglyMeasurable_heaviside1D heaviside1D_mem_Icc
  let w : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ := fun s y ↦
    kppSol f heaviside1D s y - kppSol f heaviside1D s (y + shift)
  have hw_nonneg : ∀ s > 0, ∀ y, 0 ≤ w s y := fun s hs y ↦ by
    have hsh : kppSol f heaviside1D s (y + shift) =
        kppSol f (heaviside1D ∘ A.toIsometryEquiv) s y := by
      rw [← translate1D_apply a y]
      exact (kppSol_comp_isometry hf aestronglyMeasurable_heaviside1D heaviside1D_mem_Icc
        A.toIsometryEquiv hs y).symm
    dsimp only [w]; rw [hsh]
    exact sub_nonneg.mpr (kppSol_le_of_le_ae hf hmeas_shift (fun _ ↦ heaviside1D_mem_Icc _)
      aestronglyMeasurable_heaviside1D heaviside1D_mem_Icc hle_init hs y)
  have ht2 : 0 < t / 2 := half_pos ht
  have hex_pos : ∃ y₀, 0 < w (t / 2) y₀ := by
    by_contra hnot; push Not at hnot
    have hper : ∀ y, kppHeavisideSol f (t / 2) (y + a) = kppHeavisideSol f (t / 2) y := fun y ↦ by
      have h0 : w (t / 2) (EuclideanSpace.single 0 y) = 0 :=
        le_antisymm (hnot _) (hw_nonneg (t / 2) ht2 _)
      have hsing : EuclideanSpace.single (0 : Fin 1) y + shift =
          EuclideanSpace.single (0 : Fin 1) (y + a) := by ext i; fin_cases i; simp [shift]
      dsimp only [w] at h0; rw [hsing] at h0
      rw [kppHeavisideSol_def, kppHeavisideSol_def]; linarith
    have hnat : ∀ n : ℕ, kppHeavisideSol f (t / 2) (n * a) = kppHeavisideSol f (t / 2) 0 := by
      intro n; induction n with
      | zero => simp
      | succ n ih =>
        rw [show ((n + 1 : ℕ) : ℝ) * a = (n : ℝ) * a + a by push_cast; ring, hper, ih]
    have hzero := tendsto_nhds_unique
      (by simpa only [hnat] using tendsto_const_nhds :
        Tendsto (fun n : ℕ ↦ kppHeavisideSol f (t / 2) (n * a)) atTop
          (𝓝 (kppHeavisideSol f (t / 2) 0)))
      ((tendsto_kppHeavisideSol_atTop hf ht2).comp
        (Tendsto.atTop_mul_const ha tendsto_natCast_atTop_atTop))
    linarith [(kppHeavisideSol_mem_Ioo hf ht2 0).1]
  obtain ⟨L, hL⟩ := hf.exists_lipschitzWith_kppExt
  have hA_cd : ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 1) ↦ y + shift) :=
    contDiff_id.add contDiff_const
  have hw_pos := wholeSpace_strict_pos_of_nonneg_supersol (t₀ := t / 2) (t₁ := t)
    (L := (L : ℝ)) (M := 1) (w := w)
    ((hu.continuousOn.mono
      (prod_mono (fun s (hs : s ∈ Icc (t / 2) t) ↦ ht2.trans_le hs.1) le_rfl)).sub
      (hu.continuousOn.comp
        (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
        fun ⟨s, _⟩ ⟨hs, _⟩ ↦ ⟨ht2.trans_le hs.1, mem_univ _⟩))
    (fun s hs y ↦ by
      have hs' : 0 < s := ht2.trans_le hs.1
      rw [abs_of_nonneg (hw_nonneg s hs' y)]
      dsimp only [w]; linarith [(hu.mem_Icc hs' y).2, (hu.mem_Icc hs' (y + shift)).1])
    (fun s hs y ↦ hw_nonneg s (ht2.trans_le hs.1) y)
    (fun s hs ↦ contDiff_iff_contDiffAt.mpr fun y ↦
      (hu.contDiffAt_space (ht2.trans hs.1) y).sub
        ((hu.contDiffAt_space (ht2.trans hs.1) (y + shift)).comp y hA_cd.contDiffAt))
    (fun s hs y ↦ (hu.differentiableAt_time (ht2.trans hs.1) y).sub
      (hu.differentiableAt_time (ht2.trans hs.1) (y + shift)))
    (fun s hs y ↦ by
      have hs' : 0 < s := ht2.trans hs.1
      have hdt : deriv (fun r ↦ w r y) s =
          deriv (fun r ↦ kppSol f heaviside1D r y) s -
            deriv (fun r ↦ kppSol f heaviside1D r (y + shift)) s :=
        ((hu.differentiableAt_time hs' y).hasDerivAt.sub
          (hu.differentiableAt_time hs' (y + shift)).hasDerivAt).deriv
      have hlap_shift : Δ (fun z ↦ kppSol f heaviside1D s (z + shift)) y =
          Δ (kppSol f heaviside1D s) (y + shift) := by
        rw [show (fun z ↦ kppSol f heaviside1D s (z + shift)) = kppSol f heaviside1D s ∘ A from
            funext fun z ↦ by rw [Function.comp_apply, translate1D_apply],
          congrFun (laplacian_comp_affineIsometryEquiv_right A (kppSol f heaviside1D s)) y,
          Function.comp_apply, translate1D_apply]
      have hlap : Δ (w s) y =
          Δ (kppSol f heaviside1D s) y - Δ (kppSol f heaviside1D s) (y + shift) := by
        rw [show w s = kppSol f heaviside1D s - kppSol f heaviside1D s ∘ fun z ↦ z + shift from rfl,
          (hu.contDiffAt_space hs' y).laplacian_sub
            ((hu.contDiffAt_space hs' (y + shift)).comp y hA_cd.contDiffAt)]
        exact congrArg _ hlap_shift
      have hlip := hL.dist_le_mul (kppSol f heaviside1D s y) (kppSol f heaviside1D s (y + shift))
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (hw_nonneg s hs' y)] at hlip
      rw [hdt, hlap, hu.deriv_eq hs' y, hu.deriv_eq hs' (y + shift)]
      linarith [(abs_le.mp hlip).1])
    hex_pos t ⟨half_lt_self ht, le_rfl⟩ (EuclideanSpace.single 0 x₁)
  have hsing :
      EuclideanSpace.single (0 : Fin 1) x₁ + shift = EuclideanSpace.single (0 : Fin 1) x₂ := by
    ext i; fin_cases i; simp [shift, a]
  dsimp only [w] at hw_pos; rw [hsing] at hw_pos
  rw [kppHeavisideSol_def, kppHeavisideSol_def]; linarith

/-- For every `t > 0`, the Heaviside Fisher--KPP solution takes the value `1 / 2` at a unique
spatial point. -/
theorem existsUnique_kppHeavisideSol_eq_half {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {t : ℝ} (ht : 0 < t) :
    ∃! z : ℝ, kppHeavisideSol f t z = 1 / 2 := by
  obtain ⟨a, ha⟩ := ((tendsto_kppHeavisideSol_atBot hf ht).eventually
    (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).exists
  obtain ⟨b, hb⟩ := ((tendsto_kppHeavisideSol_atTop hf ht).eventually
    (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have hanti := strictAnti_kppHeavisideSol hf ht
  have hab : a ≤ b := by by_contra hnot; linarith [hanti (not_le.mp hnot)]
  have hu := isFisherKPPSolution_kppSol hf aestronglyMeasurable_heaviside1D heaviside1D_mem_Icc
  have hcont : Continuous (kppHeavisideSol f t) :=
    (continuous_eval_time hu.continuousOn ht).comp iso1D.symm.continuous
  obtain ⟨z, -, hz⟩ := intermediate_value_Icc' hab hcont.continuousOn ⟨hb.le, ha.le⟩
  exact ⟨z, hz, fun z' hz' ↦ hanti.injective (hz'.trans hz.symm)⟩

/-- The canonical median location `m(t)` of the Heaviside Fisher--KPP solution, defined as the
unique spatial point with `kppHeavisideSol f t (kppHeavisideMedian f t) = 1 / 2` when `t > 0`,
and `0` for `t ≤ 0`. -/
def kppHeavisideMedian (f : ℝ → ℝ) (t : ℝ) : ℝ := by
  classical
  exact if h : 0 < t ∧ ∃ z : ℝ, kppHeavisideSol f t z = 1 / 2 then Classical.choose h.2 else 0

@[simp, grind =]
theorem kppHeavisideMedian_of_nonpos (f : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    kppHeavisideMedian f t = 0 := by
  classical
  simp [kppHeavisideMedian, not_lt_of_ge ht]

/-- Defining level-set identity: `kppHeavisideSol f t (kppHeavisideMedian f t) = 1 / 2` for
`t > 0`. -/
theorem kppHeavisideSol_median {f : ℝ → ℝ} (hf : IsFisherKPP f) {t : ℝ} (ht : 0 < t) :
    kppHeavisideSol f t (kppHeavisideMedian f t) = 1 / 2 := by
  classical
  have hex : ∃ z : ℝ, kppHeavisideSol f t z = 1 / 2 :=
    (existsUnique_kppHeavisideSol_eq_half hf ht).exists
  have hcond : 0 < t ∧ ∃ z : ℝ, kppHeavisideSol f t z = 1 / 2 := ⟨ht, hex⟩
  rw [kppHeavisideMedian, dite_eq_left hcond]
  exact Classical.choose_spec hex

/-- Characterization of the Heaviside median by the `1 / 2` level set. -/
theorem kppHeavisideMedian_eq_iff {f : ℝ → ℝ} (hf : IsFisherKPP f) {t : ℝ} (ht : 0 < t) (z : ℝ) :
    kppHeavisideMedian f t = z ↔ kppHeavisideSol f t z = 1 / 2 :=
  ⟨fun h ↦ h ▸ kppHeavisideSol_median hf ht,
   fun hz ↦ (strictAnti_kppHeavisideSol hf ht).injective
     ((kppHeavisideSol_median hf ht).trans hz.symm)⟩

/-- Linear upper bound on the Heaviside median:
`kppHeavisideMedian f t ≤ kppMinimalSpeed f * t + kppFrontInv f (1 / 4)`. -/
theorem kppHeavisideMedian_le {f : ℝ → ℝ} (hf : IsFisherKPP f) {t : ℝ} (ht : 0 < t) :
    kppHeavisideMedian f t ≤ kppMinimalSpeed f * t + kppFrontInv f (1 / 4) := by
  have hcmp := kppHeavisideSol_le_two_mul_kppFront hf ht (kppHeavisideMedian f t)
  rw [kppHeavisideSol_median hf ht] at hcmp
  have hquarter : kppFront f (kppFrontInv f (1 / 4)) ≤
      kppFront f (kppHeavisideMedian f t - kppMinimalSpeed f * t) := by
    rw [kppFront_kppFrontInv hf (by norm_num)]; linarith
  have hle : kppHeavisideMedian f t - kppMinimalSpeed f * t ≤ kppFrontInv f (1 / 4) := by
    by_contra hnot; linarith [strictAnti_kppFront hf (not_le.mp hnot)]
  linarith

end Heaviside

/-! ### Two-dimensional rectangle and strip path-crossing lemmas -/

section PathCrossing

/-- Straight-line path in `ℝ × ℝ` from `p` to `q`. -/
private def linePath (p q : ℝ × ℝ) : Path p q where
  toFun t := ((1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1, (1 - (t : ℝ)) * p.2 + (t : ℝ) * q.2)
  continuous_toFun := by fun_prop
  source' := by ext <;> simp
  target' := by ext <;> simp

private lemma linePath_mem_bounds {p q r : ℝ × ℝ} (hr : r ∈ range (linePath p q)) :
    r.1 ∈ Icc (min p.1 q.1) (max p.1 q.1) ∧ r.2 ∈ Icc (min p.2 q.2) (max p.2 q.2) := by
  obtain ⟨t, rfl⟩ := hr
  have ht0 : 0 ≤ (t : ℝ) := t.2.1
  have ht1 : (t : ℝ) ≤ 1 := t.2.2
  change ((1 - (t : ℝ)) * p.1 + (t : ℝ) * q.1) ∈ _ ∧ ((1 - (t : ℝ)) * p.2 + (t : ℝ) * q.2) ∈ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    nlinarith [min_le_left p.1 q.1, min_le_right p.1 q.1, le_max_left p.1 q.1, le_max_right p.1 q.1,
      min_le_left p.2 q.2, min_le_right p.2 q.2, le_max_left p.2 q.2, le_max_right p.2 q.2]

/-- **2D rectangle path-crossing lemma.** Any continuous path connecting the bottom and top edges
of `[a, b] × [c, d]` intersects any continuous path connecting the left and right edges. -/
theorem exists_path_intersection_rectangle {a b c d : ℝ}
    {γ η : Icc (0 : ℝ) 1 → ℝ × ℝ}
    (hγ : Continuous γ) (hη : Continuous η)
    (hγ_mem : ∀ s, γ s ∈ Icc a b ×ˢ Icc c d)
    (hη_mem : ∀ r, η r ∈ Icc a b ×ˢ Icc c d)
    (hγ0 : (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩).2 = c)
    (hγ1 : (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩).2 = d)
    (hη0 : (η ⟨0, left_mem_Icc.mpr zero_le_one⟩).1 = a)
    (hη1 : (η ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 = b) :
    ∃ s r, γ s = η r := by
  let C : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  let pI : ℝ → Icc (0 : ℝ) 1 := projIcc (0 : ℝ) 1 zero_le_one
  let clamp : ℝ → ℝ := fun u ↦ max 0 (min 1 u)
  let T : ℝ × ℝ → ℝ × ℝ := fun p ↦
    (clamp (p.1 - (γ (pI p.1)).2 + (η (pI p.2)).2),
     clamp (p.2 - (η (pI p.2)).1 + (γ (pI p.1)).1))
  have hT_cont : Continuous T := by
    have hγp : Continuous fun p : ℝ × ℝ ↦ γ (pI p.1) :=
      hγ.comp (continuous_projIcc.comp continuous_fst)
    have hηp : Continuous fun p : ℝ × ℝ ↦ η (pI p.2) :=
      hη.comp (continuous_projIcc.comp continuous_snd)
    have hcl : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
    exact (hcl.comp ((continuous_fst.sub hγp.snd).add hηp.snd)).prodMk
      (hcl.comp ((continuous_snd.sub hηp.fst).add hγp.fst))
  have hT_maps : MapsTo T C C := fun _ _ ↦
    ⟨⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩,
     ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
  obtain ⟨p, hpC, hpFix⟩ := brouwerFixedPoint_compactConvex_continuousOn (C := C)
    (isCompact_Icc.prod isCompact_Icc) ((convex_Icc 0 1).prod (convex_Icc 0 1))
    ⟨(0, 0), ⟨left_mem_Icc.mpr zero_le_one, left_mem_Icc.mpr zero_le_one⟩⟩
    hT_cont.continuousOn hT_maps
  let s : Icc (0 : ℝ) 1 := ⟨p.1, hpC.1⟩
  let r : Icc (0 : ℝ) 1 := ⟨p.2, hpC.2⟩
  have hp1 : pI p.1 = s := projIcc_of_mem zero_le_one hpC.1
  have hp2 : pI p.2 = r := projIcc_of_mem zero_le_one hpC.2
  have hfix1 : clamp (p.1 - (γ s).2 + (η r).2) = p.1 := by
    simpa only [T, hp1, hp2] using congrArg Prod.fst hpFix
  have hfix2 : clamp (p.2 - (η r).1 + (γ s).1) = p.2 := by
    simpa only [T, hp1, hp2] using congrArg Prod.snd hpFix
  have hclamp_zero : ∀ {u δ : ℝ}, u ∈ Icc (0 : ℝ) 1 → clamp (u + δ) = u →
      (u = 0 → 0 ≤ δ) → (u = 1 → δ ≤ 0) → δ = 0 := fun {u δ} hu hcl h0 h1 ↦ by
    rcases lt_trichotomy δ 0 with hlt | heq | hgt
    · by_cases hneg : u + δ < 0
      · have hu0 : u = 0 := by
          rw [← hcl]; dsimp only [clamp]; rw [min_eq_right (by linarith), max_eq_left hneg.le]
        linarith [h0 hu0]
      · have : clamp (u + δ) = u + δ := by
          dsimp only [clamp]; rw [min_eq_right (by linarith [hu.2]), max_eq_right (not_lt.mp hneg)]
        linarith
    · exact heq
    · by_cases hbig : 1 < u + δ
      · have hu1 : u = 1 := by
          rw [← hcl]; dsimp only [clamp]; rw [min_eq_left hbig.le, max_eq_right zero_le_one]
        linarith [h1 hu1]
      · have : clamp (u + δ) = u + δ := by
          dsimp only [clamp]; rw [min_eq_right (not_lt.mp hbig), max_eq_right (by linarith [hu.1])]
        linarith
  have hy_eq : (η r).2 - (γ s).2 = 0 :=
    hclamp_zero hpC.1 (by convert hfix1 using 2; ring)
      (fun hs0 ↦ by
        rw [show s = ⟨0, left_mem_Icc.mpr zero_le_one⟩ from Subtype.ext hs0, hγ0]
        linarith [(hη_mem r).2.1])
      (fun hs1 ↦ by
        rw [show s = ⟨1, right_mem_Icc.mpr zero_le_one⟩ from Subtype.ext hs1, hγ1]
        linarith [(hη_mem r).2.2])
  have hx_eq : (γ s).1 - (η r).1 = 0 :=
    hclamp_zero hpC.2 (by convert hfix2 using 2; ring)
      (fun hr0 ↦ by
        rw [show r = ⟨0, left_mem_Icc.mpr zero_le_one⟩ from Subtype.ext hr0, hη0]
        linarith [(hγ_mem s).1.1])
      (fun hr1 ↦ by
        rw [show r = ⟨1, right_mem_Icc.mpr zero_le_one⟩ from Subtype.ext hr1, hη1]
        linarith [(hγ_mem s).1.2])
  exact ⟨s, r, Prod.ext (by linarith) (by linarith)⟩

/-- **2D strip path-crossing lemma.** If two continuous paths across `[0, T] × ℝ` start at
`t = 0` and end at `t = T` with reversed spatial ordering at the two endpoints, they must
intersect. -/
theorem exists_path_intersection_strip {T : ℝ} (hT : 0 < T)
    {γ η : Icc (0 : ℝ) 1 → Icc (0 : ℝ) T × ℝ}
    (hγ : Continuous γ) (hη : Continuous η)
    (hγ0t : ((γ ⟨0, left_mem_Icc.mpr zero_le_one⟩).1 : ℝ) = 0)
    (hγ1t : ((γ ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 : ℝ) = T)
    (hη0t : ((η ⟨0, left_mem_Icc.mpr zero_le_one⟩).1 : ℝ) = 0)
    (hη1t : ((η ⟨1, right_mem_Icc.mpr zero_le_one⟩).1 : ℝ) = T)
    (h0x : (γ ⟨0, left_mem_Icc.mpr zero_le_one⟩).2 < (η ⟨0, left_mem_Icc.mpr zero_le_one⟩).2)
    (h1x : (η ⟨1, right_mem_Icc.mpr zero_le_one⟩).2 < (γ ⟨1, right_mem_Icc.mpr zero_le_one⟩).2) :
    ∃ s r, γ s = η r := by
  let i0 : Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  let i1 : Icc (0 : ℝ) 1 := ⟨1, right_mem_Icc.mpr zero_le_one⟩
  set x₀ : ℝ := (γ i0).2; set x₁ : ℝ := (γ i1).2
  set y₀ : ℝ := (η i0).2; set y₁ : ℝ := (η i1).2
  obtain ⟨M₁, hM₁⟩ := isCompact_univ.exists_bound_of_continuousOn hγ.snd.continuousOn
  obtain ⟨M₂, hM₂⟩ := isCompact_univ.exists_bound_of_continuousOn hη.snd.continuousOn
  set M : ℝ := max (max M₁ M₂) 0 + 1
  have hγ_bd : ∀ s, |(γ s).2| ≤ M - 1 := fun s ↦ by
    have h := hM₁ s (mem_univ s); rw [Real.norm_eq_abs] at h
    dsimp only [M]; linarith [le_max_left M₁ M₂, le_max_left (max M₁ M₂) 0]
  have hη_bd : ∀ r, |(η r).2| ≤ M - 1 := fun r ↦ by
    have h := hM₂ r (mem_univ r); rw [Real.norm_eq_abs] at h
    dsimp only [M]; linarith [le_max_right M₁ M₂, le_max_left (max M₁ M₂) 0]
  have hM_pos : 0 < M := by linarith [le_max_right (max M₁ M₂) 0]
  have hx₀_Icc : x₀ ∈ Icc (-M) M := by have := abs_le.mp (hγ_bd i0); constructor <;> linarith
  have hx₁_Icc : x₁ ∈ Icc (-M) M := by have := abs_le.mp (hγ_bd i1); constructor <;> linarith
  have hy₀_Icc : y₀ ∈ Icc (-M) M := by have := abs_le.mp (hη_bd i0); constructor <;> linarith
  have hy₁_Icc : y₁ ∈ Icc (-M) M := by have := abs_le.mp (hη_bd i1); constructor <;> linarith
  let γP : Path (x₀, (0 : ℝ)) (x₁, T) :=
    ⟨⟨fun s ↦ ((γ s).2, ((γ s).1 : ℝ)), hγ.snd.prodMk (continuous_subtype_val.comp hγ.fst)⟩,
      Prod.ext rfl hγ0t, Prod.ext rfl hγ1t⟩
  let ηP : Path (y₀, (0 : ℝ)) (y₁, T) :=
    ⟨⟨fun r ↦ ((η r).2, ((η r).1 : ℝ)), hη.snd.prodMk (continuous_subtype_val.comp hη.fst)⟩,
      Prod.ext rfl hη0t, Prod.ext rfl hη1t⟩
  let γExt : Path (x₀, (-1 : ℝ)) (x₁, T + 1) :=
    (linePath (x₀, -1) (x₀, 0)).trans (γP.trans (linePath (x₁, T) (x₁, T + 1)))
  let ηExt : Path (-M, T + 1 / 2) (M, -1 / 2) :=
    (linePath (-M, T + 1 / 2) (y₁, T + 1 / 2)).trans
      ((linePath (y₁, T + 1 / 2) (y₁, T)).trans
        (ηP.symm.trans
          ((linePath (y₀, 0) (y₀, -1 / 2)).trans (linePath (y₀, -1 / 2) (M, -1 / 2)))))
  have hseg_mem : ∀ {p q r : ℝ × ℝ}, p ∈ Icc (-M) M ×ˢ Icc (-1 : ℝ) (T + 1) →
      q ∈ Icc (-M) M ×ˢ Icc (-1 : ℝ) (T + 1) → r ∈ range (linePath p q) →
      r ∈ Icc (-M) M ×ˢ Icc (-1 : ℝ) (T + 1) := fun hp hq hr ↦ by
    obtain ⟨h1, h2⟩ := linePath_mem_bounds hr
    exact ⟨⟨(le_min hp.1.1 hq.1.1).trans h1.1, h1.2.trans (max_le hp.1.2 hq.1.2)⟩,
      ⟨(le_min hp.2.1 hq.2.1).trans h2.1, h2.2.trans (max_le hp.2.2 hq.2.2)⟩⟩
  have hγExt_mem : ∀ s, γExt s ∈ Icc (-M) M ×ˢ Icc (-1 : ℝ) (T + 1) := fun s ↦ by
    have hmem : γExt s ∈ range γExt := mem_range_self s
    simp only [γExt, Path.trans_range, mem_union] at hmem
    rcases hmem with h | ⟨u, hu⟩ | h
    · exact hseg_mem ⟨hx₀_Icc, by linarith, by linarith⟩ ⟨hx₀_Icc, by linarith, by linarith⟩ h
    · rw [← hu]; change ((γ u).2, ((γ u).1 : ℝ)) ∈ _; have hu' := abs_le.mp (hγ_bd u)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [(γ u).1.2.1], by linarith [(γ u).1.2.2]⟩⟩
    · exact hseg_mem ⟨hx₁_Icc, by linarith, by linarith⟩ ⟨hx₁_Icc, by linarith, by linarith⟩ h
  have hηExt_mem : ∀ r, ηExt r ∈ Icc (-M) M ×ˢ Icc (-1 : ℝ) (T + 1) := fun r ↦ by
    have hmem : ηExt r ∈ range ηExt := mem_range_self r
    simp only [ηExt, Path.trans_range, Path.symm_range, mem_union] at hmem
    rcases hmem with h | h | ⟨v, hv⟩ | h | h
    · exact hseg_mem ⟨⟨le_rfl, by linarith⟩, by linarith, by linarith⟩
        ⟨hy₁_Icc, by linarith, by linarith⟩ h
    · exact hseg_mem ⟨hy₁_Icc, by linarith, by linarith⟩ ⟨hy₁_Icc, by linarith, by linarith⟩ h
    · rw [← hv]; change ((η v).2, ((η v).1 : ℝ)) ∈ _; have hv' := abs_le.mp (hη_bd v)
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith [(η v).1.2.1], by linarith [(η v).1.2.2]⟩⟩
    · exact hseg_mem ⟨hy₀_Icc, by linarith, by linarith⟩ ⟨hy₀_Icc, by linarith, by linarith⟩ h
    · exact hseg_mem ⟨hy₀_Icc, by linarith, by linarith⟩
        ⟨⟨by linarith, le_rfl⟩, by linarith, by linarith⟩ h
  obtain ⟨s, r, hsr⟩ := exists_path_intersection_rectangle (a := -M) (b := M) (c := -1) (d := T + 1)
    γExt.continuous ηExt.continuous hγExt_mem hηExt_mem
    (congrArg Prod.snd γExt.source) (congrArg Prod.snd γExt.target)
    (congrArg Prod.fst ηExt.source) (congrArg Prod.fst ηExt.target)
  set P : ℝ × ℝ := γExt s
  have hPγ : P ∈ range γExt := mem_range_self s
  have hPη : P ∈ range ηExt := ⟨r, hsr.symm⟩
  simp only [γExt, Path.trans_range, mem_union] at hPγ
  simp only [ηExt, Path.trans_range, Path.symm_range, mem_union] at hPη
  have hpair : ∀ {u v : Icc (0 : ℝ) 1}, γP u = ηP v → γ u = η v := fun h ↦
    Prod.ext (Subtype.ext (congrArg Prod.snd h)) (congrArg Prod.fst h)
  rcases hPη with hη1 | hη2 | ⟨v, hv⟩ | hη4 | hη5
  · obtain ⟨h1, h2⟩ := linePath_mem_bounds hη1
    simp only [min_self, max_self, mem_Icc] at h2
    have hPt : P.2 = T + 1 / 2 := le_antisymm h2.2 h2.1
    have hPx : P.1 ≤ y₁ := h1.2.trans (max_le hy₁_Icc.1 le_rfl)
    rcases hPγ with hγ1 | ⟨u, hu⟩ | hγ3
    · linarith [(linePath_mem_bounds hγ1).2.2.trans (max_le (by norm_num) le_rfl)]
    · linarith [show P.2 ≤ T by rw [← hu]; exact (γ u).1.2.2]
    · obtain ⟨hb1, -⟩ := linePath_mem_bounds hγ3
      simp only [min_self, max_self, mem_Icc] at hb1; linarith [h1x]
  · obtain ⟨h1, h2⟩ := linePath_mem_bounds hη2
    simp only [min_self, max_self, mem_Icc] at h1
    have hPx : P.1 = y₁ := le_antisymm h1.2 h1.1
    have hPt : T ≤ P.2 := (le_min (by linarith) le_rfl).trans h2.1
    rcases hPγ with hγ1 | ⟨u, hu⟩ | hγ3
    · linarith [(linePath_mem_bounds hγ1).2.2.trans (max_le (by norm_num) le_rfl)]
    · have huT : ((γ u).1 : ℝ) = T := le_antisymm (γ u).1.2.2 (by rw [← hu] at hPt; exact hPt)
      exact ⟨u, i1, hpair (Prod.ext (by rw [← hu] at hPx; exact hPx) (huT.trans hη1t.symm))⟩
    · obtain ⟨hb1, -⟩ := linePath_mem_bounds hγ3
      simp only [min_self, max_self, mem_Icc] at hb1; linarith [h1x]
  · rcases hPγ with hγ1 | ⟨u, hu⟩ | hγ3
    · obtain ⟨hb1, hb2⟩ := linePath_mem_bounds hγ1
      simp only [min_self, max_self, mem_Icc] at hb1
      have hPx : P.1 = x₀ := le_antisymm hb1.2 hb1.1
      have hPt : P.2 ≤ 0 := hb2.2.trans (max_le (by norm_num) le_rfl)
      have hv0 : ((η v).1 : ℝ) = 0 := le_antisymm (by rw [← hv] at hPt; exact hPt) (η v).1.2.1
      exact ⟨i0, v, hpair (Prod.ext (by rw [← hv] at hPx; exact hPx.symm) (hγ0t.trans hv0.symm))⟩
    · exact ⟨u, v, hpair (hu.trans hv.symm)⟩
    · obtain ⟨hb1, hb2⟩ := linePath_mem_bounds hγ3
      simp only [min_self, max_self, mem_Icc] at hb1
      have hPx : P.1 = x₁ := le_antisymm hb1.2 hb1.1
      have hPt : T ≤ P.2 := (le_min le_rfl (by linarith)).trans hb2.1
      have hvT : ((η v).1 : ℝ) = T := le_antisymm (η v).1.2.2 (by rw [← hv] at hPt; exact hPt)
      exact ⟨i1, v, hpair (Prod.ext (by rw [← hv] at hPx; exact hPx.symm) (hγ1t.trans hvT.symm))⟩
  · obtain ⟨h1, h2⟩ := linePath_mem_bounds hη4
    simp only [min_self, max_self, mem_Icc] at h1
    have hPx : P.1 = y₀ := le_antisymm h1.2 h1.1
    have hPt : P.2 ≤ 0 := h2.2.trans (max_le le_rfl (by norm_num))
    rcases hPγ with hγ1 | ⟨u, hu⟩ | hγ3
    · obtain ⟨hb1, -⟩ := linePath_mem_bounds hγ1
      simp only [min_self, max_self, mem_Icc] at hb1; linarith [h0x]
    · have hu0 : ((γ u).1 : ℝ) = 0 := le_antisymm (by rw [← hu] at hPt; exact hPt) (γ u).1.2.1
      exact ⟨u, i0, hpair (Prod.ext (by rw [← hu] at hPx; exact hPx) (hu0.trans hη0t.symm))⟩
    · linarith [(le_min le_rfl (by linarith)).trans (linePath_mem_bounds hγ3).2.1]
  · obtain ⟨h1, h2⟩ := linePath_mem_bounds hη5
    simp only [min_self, max_self, mem_Icc] at h2
    have hPt : P.2 = -1 / 2 := le_antisymm h2.2 h2.1
    have hPx : y₀ ≤ P.1 := (le_min le_rfl hy₀_Icc.2).trans h1.1
    rcases hPγ with hγ1 | ⟨u, hu⟩ | hγ3
    · obtain ⟨hb1, -⟩ := linePath_mem_bounds hγ1
      simp only [min_self, max_self, mem_Icc] at hb1; linarith [h0x]
    · linarith [show 0 ≤ P.2 by rw [← hu]; exact (γ u).1.2.1]
    · linarith [(le_min le_rfl (by linarith)).trans (linePath_mem_bounds hγ3).2.1]

end PathCrossing

/-! ### KPP (1937) single-crossing steepness theorem -/

section Steepness

/-- Continuous linear ramp `min 1 (max 0 (-x / η))` approximating `1_{(-∞, 0]}`. -/
private def ramp1D (η x : ℝ) : ℝ :=
  min 1 (max 0 (-x / η))

private lemma continuous_ramp1D (η : ℝ) : Continuous (ramp1D η) :=
  continuous_const.min (continuous_const.max (continuous_id.neg.div_const η))

private lemma ramp1D_mem_Icc (η x : ℝ) : ramp1D η x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩

private lemma ramp1D_of_le_neg {η x : ℝ} (hη : 0 < η) (hx : x ≤ -η) : ramp1D η x = 1 :=
  min_eq_left (le_max_of_le_right ((one_le_div hη).mpr (by linarith)))

private lemma ramp1D_of_nonneg {η x : ℝ} (hη : 0 < η) (hx : 0 ≤ x) : ramp1D η x = 0 := by
  simp [ramp1D, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith : -x ≤ 0) hη.le)]

private lemma ramp1D_of_mem_Icc {η x : ℝ} (hη : 0 < η) (hx : x ∈ Icc (-η) 0) :
    ramp1D η x = -x / η := by
  rw [ramp1D, max_eq_right (div_nonneg (by linarith [hx.2]) hη.le),
    min_eq_right ((div_le_one hη).mpr (by linarith [hx.1]))]

/-- Unique initial crossing of a steep continuous ramp `ramp1D η` with a shifted traveling front
`x ↦ kppFront f (x - a)`. -/
private lemma exists_unique_ramp_front_crossing {f : ℝ → ℝ} (hf : IsFisherKPP f) (a : ℝ) :
    ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∃ x₀ ∈ Ioo (-η) 0,
      (∀ x < x₀, kppFront f (x - a) < ramp1D η x) ∧
      (∀ x > x₀, ramp1D η x < kppFront f (x - a)) := by
  have hφ := isTravelingFront_kppFront hf
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (-1 : ℝ) 0)
    (hφ.differentiable_deriv.continuous.comp (continuous_id.sub continuous_const)).continuousOn
  set M' := max M 0 + 1
  have hM'_pos : 0 < M' := by linarith [le_max_right M 0]
  refine ⟨min 1 (1 / M'), lt_min one_pos (one_div_pos.mpr hM'_pos), fun η hη ↦ ?_⟩
  have hη_pos : 0 < η := hη.1
  have hη_le1 : η ≤ 1 := (hη.2.trans_le (min_le_left _ _)).le
  have hη_inv : M < 1 / η := by
    have h1 : η < 1 / M' := hη.2.trans_le (min_le_right _ _)
    have h2 : M' < 1 / η := by rwa [lt_div_iff₀ hη_pos, ← lt_div_iff₀' hM'_pos]
    linarith [le_max_left M 0]
  let g : ℝ → ℝ := fun x ↦ -x / η - kppFront f (x - a)
  have hg_deriv : ∀ x : ℝ, HasDerivAt g (-1 / η - deriv (kppFront f) (x - a)) x := fun x ↦ by
    have h1 : HasDerivAt (fun s ↦ -s / η) (-1 / η) x := by
      simpa using ((hasDerivAt_id x).neg.div_const η)
    have h2 : HasDerivAt (fun s ↦ kppFront f (s - a)) (deriv (kppFront f) (x - a)) x := by
      simpa [Function.comp_def] using
        (hφ.differentiable (x - a)).hasDerivAt.comp x ((hasDerivAt_id x).sub_const a)
    exact h1.sub h2
  have hg_anti : StrictAntiOn g (Icc (-η) 0) :=
    strictAntiOn_of_deriv_neg (convex_Icc (-η) 0)
      (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Icc] at hx; rw [(hg_deriv x).deriv, neg_div]
        have hbd : |deriv (kppFront f) (x - a)| ≤ M := by
          simpa [Real.norm_eq_abs] using hM x ⟨by linarith [hx.1], hx.2.le⟩
        linarith [(abs_le.mp hbd).1]
  have hg_left : 0 < g (-η) := by
    dsimp only [g]; rw [neg_neg, div_self hη_pos.ne']; linarith [(kppFront_mem_Ioo hf (-η - a)).2]
  have hg_right : g 0 < 0 := by
    dsimp only [g]; rw [neg_zero, zero_div, zero_sub]; linarith [(kppFront_mem_Ioo hf (0 - a)).1]
  obtain ⟨x₀, hx₀_Icc, hx₀_eq⟩ := intermediate_value_Icc' (neg_nonpos.mpr hη_pos.le)
    (fun x _ ↦ (hg_deriv x).continuousAt.continuousWithinAt) ⟨hg_right.le, hg_left.le⟩
  have hx₀_oo : x₀ ∈ Ioo (-η) 0 :=
    ⟨lt_of_le_of_ne hx₀_Icc.1 fun h ↦ by linarith [h ▸ hx₀_eq],
     lt_of_le_of_ne hx₀_Icc.2 fun h ↦ by linarith [h ▸ hx₀_eq]⟩
  refine ⟨x₀, hx₀_oo, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · by_cases hle : x ≤ -η
    · rw [ramp1D_of_le_neg hη_pos hle]; exact (kppFront_mem_Ioo hf (x - a)).2
    · have hx_Icc : x ∈ Icc (-η) 0 := ⟨(not_le.mp hle).le, hx.le.trans hx₀_Icc.2⟩
      rw [ramp1D_of_mem_Icc hη_pos hx_Icc]
      have hgt := hg_anti hx_Icc hx₀_Icc hx; dsimp only [g] at hgt hx₀_eq; linarith
  · by_cases hge : 0 ≤ x
    · rw [ramp1D_of_nonneg hη_pos hge]; exact (kppFront_mem_Ioo hf (x - a)).1
    · have hx_Icc : x ∈ Icc (-η) 0 := ⟨hx₀_Icc.1.trans hx.le, (not_le.mp hge).le⟩
      rw [ramp1D_of_mem_Icc hη_pos hx_Icc]
      have hlt := hg_anti hx₀_Icc hx_Icc hx; dsimp only [g] at hlt hx₀_eq; linarith

/-- Parabolic component maximum principle: if `u` is a continuous bounded subsolution to
`∂ₜu ≤ ∂ₓₓu + L u` on `{u > 0} ∩ ((0, t₁] × ℝ)` and `u t₁ x₀ > 0`, then the path component of
`(t₁, x₀)` in `{p ∈ [0, t₁] × ℝ | u p > 0}` meets the initial slice `{t = 0}`. -/
private lemma exists_initial_mem_pathComponentIn_pos {t₁ L M x₀ : ℝ}
    (ht₁ : 0 < t₁) (hL : 0 ≤ L) (hM : 0 ≤ M) {u : ℝ → ℝ → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u) (Icc (0 : ℝ) t₁ ×ˢ univ))
    (hu_bdd : ∀ t ∈ Icc (0 : ℝ) t₁, ∀ x, u t x ≤ M)
    (hu_c2 : ∀ t ∈ Ioc (0 : ℝ) t₁, ContDiff ℝ 2 (u t))
    (hu_dt : ∀ t ∈ Ioc (0 : ℝ) t₁, ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hu_pde : ∀ t ∈ Ioc (0 : ℝ) t₁, ∀ x, 0 < u t x →
      deriv (fun s ↦ u s x) t ≤ deriv (deriv (u t)) x + L * u t x)
    (hx₀ : 0 < u t₁ x₀) :
    ∃ y₀ : ℝ,
      ((⟨0, left_mem_Icc.mpr ht₁.le⟩ : Icc (0 : ℝ) t₁), y₀) ∈
        pathComponentIn {p : Icc (0 : ℝ) t₁ × ℝ | 0 < u p.1 p.2}
          (⟨t₁, right_mem_Icc.mpr ht₁.le⟩, x₀) := by
  let D := Icc (0 : ℝ) t₁ × ℝ
  let U : Set D := {p : D | 0 < u p.1 p.2}
  let p₁ : D := (⟨t₁, right_mem_Icc.mpr ht₁.le⟩, x₀)
  let C : Set D := pathComponentIn U p₁
  have huD_cont : Continuous fun p : D ↦ u p.1 p.2 :=
    hu_cont.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p ↦ ⟨p.1.2, mem_univ p.2⟩
  have hU_open : IsOpen U := isOpen_lt continuous_const huD_cont
  have hbox_joined : ∀ {q : D}, q ∈ U → ∃ r > 0,
      ∀ p : D, |(p.1 : ℝ) - (q.1 : ℝ)| < r → |p.2 - q.2| < r → JoinedIn U q p := by
    intro q hq
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open q hq
    refine ⟨r, hr, fun p hp1 hp2 ↦ ?_⟩
    let γ : Path q p :=
      { toFun := fun θ ↦
          (⟨(1 - (θ : ℝ)) * q.1 + (θ : ℝ) * p.1,
            (convex_Icc (0 : ℝ) t₁) q.1.2 p.1.2 (sub_nonneg.mpr θ.2.2) θ.2.1 (sub_add_cancel _ _)⟩,
           (1 - (θ : ℝ)) * q.2 + (θ : ℝ) * p.2)
        continuous_toFun :=
          (Continuous.subtype_mk
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const)) _).prodMk
            (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
              (continuous_subtype_val.mul continuous_const))
        source' := by ext <;> simp
        target' := by ext <;> simp }
    refine ⟨γ, fun θ ↦ hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hθ0 : 0 ≤ (θ : ℝ) := θ.2.1
    have hθ1 : (θ : ℝ) ≤ 1 := θ.2.2
    have h1 : |((1 - (θ : ℝ)) * (q.1 : ℝ) + (θ : ℝ) * (p.1 : ℝ)) - (q.1 : ℝ)| < r := by
      rw [show (1 - (θ : ℝ)) * (q.1 : ℝ) + (θ : ℝ) * (p.1 : ℝ) - (q.1 : ℝ) =
          (θ : ℝ) * ((p.1 : ℝ) - (q.1 : ℝ)) by ring, abs_mul, abs_of_nonneg hθ0]
      nlinarith [abs_nonneg ((p.1 : ℝ) - (q.1 : ℝ))]
    have h2 : |((1 - (θ : ℝ)) * q.2 + (θ : ℝ) * p.2) - q.2| < r := by
      rw [show (1 - (θ : ℝ)) * q.2 + (θ : ℝ) * p.2 - q.2 = (θ : ℝ) * (p.2 - q.2) by ring,
        abs_mul, abs_of_nonneg hθ0]
      nlinarith [abs_nonneg (p.2 - q.2)]
    exact ⟨by simpa [γ, Subtype.dist_eq, Real.dist_eq] using h1,
      by simpa [γ, Real.dist_eq] using h2⟩
  have hC_open : IsOpen C := by
    rw [Metric.isOpen_iff]
    intro q hq
    obtain ⟨r, hr, hjoin⟩ := hbox_joined (pathComponentIn_subset hq)
    refine ⟨r, hr, fun p hp ↦ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hp
    exact hq.trans (hjoin p (by simpa [Subtype.dist_eq, Real.dist_eq] using hp.1)
      (by simpa [Real.dist_eq] using hp.2))
  have hbdry_zero : ∀ q ∈ closure C, q ∉ C → u q.1 q.2 ≤ 0 := fun q hqcl hqnotC ↦ by
    by_contra hpos; push Not at hpos
    obtain ⟨r, hr, hjoin⟩ := hbox_joined hpos
    obtain ⟨q', hq'ball, hq'C⟩ := mem_closure_iff_nhds.mp hqcl _ (Metric.ball_mem_nhds q hr)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hq'ball
    exact hqnotC (hq'C.trans (hjoin q' (by simpa [Subtype.dist_eq, Real.dist_eq] using hq'ball.1)
      (by simpa [Real.dist_eq] using hq'ball.2)).symm)
  by_contra hno_init; push Not at hno_init
  set δ : ℝ := (Real.exp (-L * t₁) * u t₁ x₀) / (2 * Real.exp (2 * t₁) * Real.cosh x₀)
  have hδ : 0 < δ := div_pos (mul_pos (Real.exp_pos _) hx₀)
    (mul_pos (mul_pos two_pos (Real.exp_pos _)) (Real.cosh_pos x₀))
  let Ψ : D → ℝ := fun p ↦
    Real.exp (-L * p.1) * u p.1 p.2 - δ * Real.exp (2 * p.1) * Real.cosh p.2
  have hΨ_cont : Continuous Ψ := by
    have ht_c : Continuous fun p : D ↦ (p.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact ((Real.continuous_exp.comp (continuous_const.mul ht_c)).mul huD_cont).sub
      ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul ht_c))).mul
        (Real.continuous_cosh.comp continuous_snd))
  have hΨ_p₁ : 0 < Ψ p₁ := by
    have hden : 2 * Real.exp (2 * t₁) * Real.cosh x₀ ≠ 0 :=
      (mul_pos (mul_pos two_pos (Real.exp_pos _)) (Real.cosh_pos x₀)).ne'
    have hval : Ψ p₁ = (Real.exp (-L * t₁) * u t₁ x₀) / 2 := by
      dsimp only [Ψ, p₁, δ]; field_simp [hden]; ring
    rw [hval]; exact half_pos (mul_pos (Real.exp_pos _) hx₀)
  set R : ℝ := max |x₀| (2 * M / δ + 1)
  have hcosh_ge : ∀ x : ℝ, |x| / 2 ≤ Real.cosh x := fun x ↦ by
    rw [Real.cosh_eq]
    have h1 : |x| ≤ Real.exp |x| := by linarith [Real.add_one_le_exp |x|]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx] at h1 ⊢; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx] at h1 ⊢; linarith [Real.exp_pos x]
  have hout : ∀ p : D, R < |p.2| → Ψ p < 0 := fun p hp ↦ by
    have hexp_le : Real.exp (-L * p.1) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [p.1.2.1])
    have hu_term : Real.exp (-L * p.1) * u p.1 p.2 ≤ M := by
      rcases le_total 0 (u p.1 p.2) with hnn | hnp
      · exact (mul_le_mul_of_nonneg_right hexp_le hnn).trans
          (by rw [one_mul]; exact hu_bdd p.1 p.1.2 p.2)
      · exact (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hnp).trans hM
    have hexp2 : 1 ≤ Real.exp (2 * (p.1 : ℝ)) := Real.one_le_exp (by linarith [p.1.2.1])
    have hbig : M < δ * (|p.2| / 2) := by
      have h1 : 2 * M / δ < |p.2| :=
        lt_of_le_of_lt (by linarith [le_max_right |x₀| (2 * M / δ + 1)]) hp
      have h2 : 2 * M < δ * |p.2| := by simpa [mul_comm] using (div_lt_iff₀ hδ).mp h1
      linarith
    have hbar : δ * (|p.2| / 2) ≤ δ * Real.exp (2 * p.1) * Real.cosh p.2 :=
      (mul_le_mul_of_nonneg_left (hcosh_ge p.2) hδ.le).trans
        (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hδ.le hexp2) (Real.cosh_pos p.2).le)
    dsimp only [Ψ]; linarith
  let K : Set D := closure C ∩ {p : D | p.2 ∈ Icc (-R) R}
  have hK_compact : IsCompact K :=
    (isCompact_univ.prod isCompact_Icc).of_isClosed_subset
      (isClosed_closure.inter (isClosed_Icc.preimage continuous_snd))
      fun p hp ↦ ⟨mem_univ p.1, hp.2⟩
  have hp₁_K : p₁ ∈ K :=
    ⟨subset_closure (mem_pathComponentIn_self hx₀), abs_le.mp (le_max_left _ _)⟩
  obtain ⟨q₀, hq₀K, hq₀_max⟩ := hK_compact.exists_isMaxOn ⟨p₁, hp₁_K⟩ hΨ_cont.continuousOn
  have hΨ_q₀ : 0 < Ψ q₀ := hΨ_p₁.trans_le (hq₀_max hp₁_K)
  have hglob : ∀ p ∈ closure C, Ψ p ≤ Ψ q₀ := fun p hp ↦ by
    by_cases hR : |p.2| ≤ R
    · exact hq₀_max ⟨hp, abs_le.mp hR⟩
    · exact ((hout p (not_le.mp hR)).trans hΨ_q₀).le
  have hbar_pos : 0 < δ * Real.exp (2 * q₀.1) * Real.cosh q₀.2 :=
    mul_pos (mul_pos hδ (Real.exp_pos _)) (Real.cosh_pos _)
  have hu_q₀_pos : 0 < u q₀.1 q₀.2 :=
    (mul_pos_iff_of_pos_left (Real.exp_pos (-L * q₀.1))).mp (by dsimp only [Ψ] at hΨ_q₀; linarith)
  have hq₀C : q₀ ∈ C := by by_contra hnot; linarith [hbdry_zero q₀ hq₀K.1 hnot]
  have ht₀_pos : 0 < (q₀.1 : ℝ) := lt_of_le_of_ne q₀.1.2.1 fun h0 ↦
    hno_init q₀.2
      ((Prod.ext (Subtype.ext h0.symm) rfl : q₀ = (⟨0, left_mem_Icc.mpr ht₁.le⟩, q₀.2)) ▸ hq₀C)
  have ht₀_Ioc : (q₀.1 : ℝ) ∈ Ioc (0 : ℝ) t₁ := ⟨ht₀_pos, q₀.1.2.2⟩
  obtain ⟨ε, hε, hballC⟩ := Metric.isOpen_iff.mp hC_open q₀ hq₀C
  have hspace_max : IsLocalMax
      (fun y : ℝ ↦ Real.exp (-L * q₀.1) * u q₀.1 y - δ * Real.exp (2 * q₀.1) * Real.cosh y) q₀.2 :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds q₀.2 hε) fun y hy ↦
      hglob (q₀.1, y) (subset_closure (hballC (by
        rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]; exact hy)))
  have hlap_nonpos :
      Real.exp (-L * q₀.1) * deriv (deriv (u q₀.1)) q₀.2 -
        δ * Real.exp (2 * q₀.1) * Real.cosh q₀.2 ≤ 0 := by
    have h := laplacian_nonpos_of_isLocalMax
      ((contDiffAt_const.mul (hu_c2 q₀.1 ht₀_Ioc).contDiffAt).sub
        (contDiffAt_const.mul Real.contDiff_cosh.contDiffAt)) hspace_max
    simp only [laplacian_eq_iteratedDeriv_real, iteratedDeriv_succ, iteratedDeriv_zero] at h
    have hd1 : deriv (fun y : ℝ ↦ Real.exp (-L * q₀.1) * u q₀.1 y -
          δ * Real.exp (2 * q₀.1) * Real.cosh y) =
        fun y ↦ Real.exp (-L * q₀.1) * deriv (u q₀.1) y -
          δ * Real.exp (2 * q₀.1) * Real.sinh y := funext fun y ↦
      ((((hu_c2 q₀.1 ht₀_Ioc).differentiable (by norm_num) y).hasDerivAt.const_mul _).sub
        ((Real.hasDerivAt_cosh y).const_mul _)).deriv
    have h2 : ContDiff ℝ ((1 : ℕ) + 1) (u q₀.1) := by exact_mod_cast hu_c2 q₀.1 ht₀_Ioc
    have hd2 : deriv (deriv (fun y : ℝ ↦ Real.exp (-L * q₀.1) * u q₀.1 y -
          δ * Real.exp (2 * q₀.1) * Real.cosh y)) q₀.2 =
        Real.exp (-L * q₀.1) * deriv (deriv (u q₀.1)) q₀.2 -
          δ * Real.exp (2 * q₀.1) * Real.cosh q₀.2 := by
      rw [hd1]
      have hu'_d :=
        ((contDiff_succ_iff_deriv.mp h2).2.2.differentiable (by norm_num) q₀.2).hasDerivAt
      exact ((hu'_d.const_mul _).sub ((Real.hasDerivAt_sinh q₀.2).const_mul _)).deriv
    rwa [hd2] at h
  have htime_max : IsLocalMaxOn
      (fun s : ℝ ↦ Real.exp (-L * s) * u s q₀.2 - δ * Real.exp (2 * s) * Real.cosh q₀.2)
      (Iic (q₀.1 : ℝ)) q₀.1 := by
    have hρ : 0 < min (q₀.1 : ℝ) (ε / 2) := lt_min ht₀_pos (half_pos hε)
    refine Filter.mem_of_superset (Icc_mem_nhdsLE (sub_lt_self (q₀.1 : ℝ) hρ)) fun s hs ↦ ?_
    have hs_Icc : s ∈ Icc (0 : ℝ) t₁ :=
      ⟨by linarith [hs.1, min_le_left (q₀.1 : ℝ) (ε / 2)], hs.2.trans q₀.1.2.2⟩
    exact hglob (⟨s, hs_Icc⟩, q₀.2) (subset_closure (hballC (by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg,
        Subtype.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.2)]
      linarith [hs.1, min_le_right (q₀.1 : ℝ) (ε / 2)])))
  have htime_deriv : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-L * s) * u s q₀.2 - δ * Real.exp (2 * s) * Real.cosh q₀.2)
      ((-L * Real.exp (-L * q₀.1)) * u q₀.1 q₀.2 +
        Real.exp (-L * q₀.1) * deriv (fun s ↦ u s q₀.2) q₀.1 -
        2 * δ * Real.exp (2 * q₀.1) * Real.cosh q₀.2) q₀.1 := by
    have he1 : HasDerivAt (fun s ↦ Real.exp (-L * s)) (-L * Real.exp (-L * q₀.1)) q₀.1 := by
      simpa [mul_comm] using ((hasDerivAt_id (q₀.1 : ℝ)).const_mul (-L)).exp
    have he2 : HasDerivAt (fun s ↦ Real.exp (2 * s)) (2 * Real.exp (2 * q₀.1)) q₀.1 := by
      simpa [mul_comm] using ((hasDerivAt_id (q₀.1 : ℝ)).const_mul 2).exp
    convert (he1.mul (hu_dt q₀.1 ht₀_Ioc q₀.2).hasDerivAt).sub
      ((he2.const_mul δ).mul_const (Real.cosh q₀.2)) using 1; ring
  have htime_nonneg := htime_max.hasDerivWithinAt_Iic_nonneg htime_deriv.hasDerivWithinAt
  have hpde := mul_le_mul_of_nonneg_left (hu_pde q₀.1 ht₀_Ioc q₀.2 hu_q₀_pos)
    (Real.exp_pos (-L * q₀.1)).le
  linarith

/-- Single-crossing property for the ramp Fisher--KPP solution against a shifted minimal-speed
traveling front. -/
private lemma not_rampSol_lt_and_gt_kppFront {f : ℝ → ℝ} (hf : IsFisherKPP f) (a : ℝ) :
    ∃ η₀ > 0, ∀ η ∈ Ioo 0 η₀, ∀ {t : ℝ}, 0 < t → ∀ {x₁ x₂ : ℝ}, x₁ < x₂ →
      ¬(kppSol f (fun y : EuclideanSpace ℝ (Fin 1) ↦ ramp1D η (y 0)) t
            (EuclideanSpace.single 0 x₁) < kppFront f (x₁ - kppMinimalSpeed f * t - a) ∧
        kppFront f (x₂ - kppMinimalSpeed f * t - a) <
          kppSol f (fun y : EuclideanSpace ℝ (Fin 1) ↦ ramp1D η (y 0)) t
            (EuclideanSpace.single 0 x₂)) := by
  obtain ⟨η₀, hη₀, hcross⟩ := exists_unique_ramp_front_crossing hf a
  refine ⟨η₀, hη₀, fun η hη t ht x₁ x₂ hx₁₂ ⟨hneg, hpos⟩ ↦ ?_⟩
  obtain ⟨x₀, -, hleft, hright⟩ := hcross η hη
  let r₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ramp1D η (y 0)
  have hr₀_cont : Continuous r₀ :=
    (continuous_ramp1D η).comp (EuclideanSpace.proj (0 : Fin 1)).continuous
  have hr₀_Icc : ∀ y, r₀ y ∈ Icc (0 : ℝ) 1 := fun y ↦ ramp1D_mem_Icc η (y 0)
  have hv := isFisherKPPSolution_kppSol hf hr₀_cont.aestronglyMeasurable hr₀_Icc
  set c := kppMinimalSpeed f
  have hφ := isTravelingFront_kppFront hf
  let v₁ : ℝ → ℝ → ℝ := fun s x ↦ kppSol f r₀ s (EuclideanSpace.single 0 x)
  let φ₁ : ℝ → ℝ → ℝ := fun s x ↦ kppFront f (x - c * s - a)
  let w : ℝ → ℝ → ℝ := fun s x ↦ v₁ s x - φ₁ s x
  have hw_cont : ContinuousOn (Function.uncurry w) (Icc (0 : ℝ) t ×ˢ univ) :=
    ((continuousOn_kppSol_Ici hf hr₀_cont hr₀_Icc).comp
      (continuous_fst.prodMk (iso1D.symm.continuous.comp continuous_snd)).continuousOn
      fun ⟨s, _⟩ ⟨hs, _⟩ ↦ ⟨hs.1, mem_univ _⟩).sub
      ((hφ.continuous.comp ((continuous_snd.sub (continuous_const.mul continuous_fst)).sub
        continuous_const)).continuousOn.mono (subset_univ _))
  have hv₁_c2 : ∀ s ∈ Ioc (0 : ℝ) t, ContDiff ℝ 2 (v₁ s) := fun s hs ↦
    (contDiff_iff_contDiffAt.mpr fun y ↦ hv.contDiffAt_space hs.1 y).comp iso1D.symm.contDiff
  have hφ₁_c2 : ∀ s : ℝ, ContDiff ℝ 2 (φ₁ s) := fun s ↦
    hφ.contDiff.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)
  have hw_c2 : ∀ s ∈ Ioc (0 : ℝ) t, ContDiff ℝ 2 (w s) := fun s hs ↦
    (hv₁_c2 s hs).sub (hφ₁_c2 s)
  have hφ₁_dt : ∀ s x, HasDerivAt (fun r ↦ φ₁ r x) (-c * deriv (kppFront f) (x - c * s - a)) s :=
    fun s x ↦ by
      have harg : HasDerivAt (fun r ↦ x - c * r - a) (-c) s := by
        simpa using ((hasDerivAt_const s x).sub ((hasDerivAt_id s).const_mul c)).sub_const a
      exact ((hφ.differentiable (x - c * s - a)).hasDerivAt.comp s harg).congr_deriv (by ring)
  have hφ₁_dxx : ∀ s x, deriv (deriv (φ₁ s)) x = deriv (deriv (kppFront f)) (x - c * s - a) :=
    fun s x ↦ by
      have harg : ∀ y, HasDerivAt (fun z ↦ z - c * s - a) 1 y := fun y ↦ by
        simpa using ((hasDerivAt_id y).sub_const (c * s)).sub_const a
      have hd1 : deriv (φ₁ s) = fun y ↦ deriv (kppFront f) (y - c * s - a) := funext fun y ↦ by
        simpa [Function.comp_def] using
          ((hφ.differentiable (y - c * s - a)).hasDerivAt.comp y (harg y)).deriv
      rw [hd1]
      simpa [Function.comp_def] using
        ((hφ.differentiable_deriv (x - c * s - a)).hasDerivAt.comp x (harg x)).deriv
  have hw_dt : ∀ s ∈ Ioc (0 : ℝ) t, ∀ x, DifferentiableAt ℝ (fun r ↦ w r x) s := fun s hs x ↦
    (hv.differentiableAt_time hs.1 (EuclideanSpace.single 0 x)).sub (hφ₁_dt s x).differentiableAt
  have hw_pde_eq : ∀ s ∈ Ioc (0 : ℝ) t, ∀ x,
      deriv (fun r ↦ w r x) s =
        deriv (deriv (w s)) x + (kppExt f (v₁ s x) - kppExt f (φ₁ s x)) := fun s hs x ↦ by
    have hdt : deriv (fun r ↦ w r x) s =
        deriv (fun r ↦ v₁ r x) s - deriv (fun r ↦ φ₁ r x) s := by
      have h := ((hv.differentiableAt_time hs.1 (EuclideanSpace.single 0 x)).hasDerivAt.sub
        (hφ₁_dt s x)).deriv
      rw [← (hφ₁_dt s x).deriv] at h; exact h
    have hd1 : deriv (w s) = fun y ↦ deriv (v₁ s) y - deriv (φ₁ s) y := funext fun y ↦
      (((hv₁_c2 s hs).differentiable (by norm_num) y).hasDerivAt.sub
        ((hφ₁_c2 s).differentiable (by norm_num) y).hasDerivAt).deriv
    have hd2 : deriv (deriv (w s)) x = deriv (deriv (v₁ s)) x - deriv (deriv (φ₁ s)) x := by
      rw [hd1]
      have hv2 : ContDiff ℝ ((1 : ℕ) + 1) (v₁ s) := by exact_mod_cast hv₁_c2 s hs
      have hφ2 : ContDiff ℝ ((1 : ℕ) + 1) (φ₁ s) := by exact_mod_cast hφ₁_c2 s
      exact (((contDiff_succ_iff_deriv.mp hv2).2.2.differentiable (by norm_num) x).hasDerivAt.sub
        ((contDiff_succ_iff_deriv.mp hφ2).2.2.differentiable (by norm_num) x).hasDerivAt).deriv
    have hv_eq : deriv (fun r ↦ v₁ r x) s = deriv (deriv (v₁ s)) x + kppExt f (v₁ s x) := by
      rw [← laplacian_eq_deriv_deriv_1D x]; exact hv.deriv_eq hs.1 (EuclideanSpace.single 0 x)
    have hφ_eq : deriv (fun r ↦ φ₁ r x) s = deriv (deriv (φ₁ s)) x + kppExt f (φ₁ s x) := by
      rw [(hφ₁_dt s x).deriv, hφ₁_dxx s x]; linarith [hφ.ode (x - c * s - a)]
    rw [hdt, hd2, hv_eq, hφ_eq]; ring
  obtain ⟨L, hL⟩ := hf.exists_lipschitzWith_kppExt
  obtain ⟨y₂, hy₂⟩ := exists_initial_mem_pathComponentIn_pos (x₀ := x₂) ht L.coe_nonneg zero_le_one
    hw_cont
    (fun s _ x ↦ by
      linarith [(kppSol_mem_Icc hf hr₀_cont.aestronglyMeasurable hr₀_Icc s
        (EuclideanSpace.single 0 x)).2, (kppFront_mem_Ioo hf (x - c * s - a)).1])
    hw_c2 hw_dt
    (fun s hs x hwx ↦ by
      rw [hw_pde_eq s hs x]
      have hlip := hL.dist_le_mul (v₁ s x) (φ₁ s x)
      rw [Real.dist_eq, Real.dist_eq, abs_of_pos hwx] at hlip
      linarith [(abs_le.mp hlip).2])
    (sub_pos.mpr hpos)
  obtain ⟨y₁, hy₁⟩ := exists_initial_mem_pathComponentIn_pos (x₀ := x₁) ht L.coe_nonneg zero_le_one
    (u := fun s x ↦ -w s x) hw_cont.neg
    (fun s _ x ↦ by
      dsimp only [w]
      linarith [(kppSol_mem_Icc hf hr₀_cont.aestronglyMeasurable hr₀_Icc s
        (EuclideanSpace.single 0 x)).1, (kppFront_mem_Ioo hf (x - c * s - a)).2])
    (fun s hs ↦ (hw_c2 s hs).neg) (fun s hs x ↦ (hw_dt s hs x).neg)
    (fun s hs x hwx ↦ by
      have hdt : deriv (fun r ↦ -w r x) s = -deriv (fun r ↦ w r x) s :=
        (hw_dt s hs x).hasDerivAt.neg.deriv
      have hd1 : deriv (fun y ↦ -w s y) = fun y ↦ -deriv (w s) y := funext fun y ↦
        ((hw_c2 s hs).differentiable (by norm_num) y).hasDerivAt.neg.deriv
      have hd2 : deriv (deriv (fun y ↦ -w s y)) x = -deriv (deriv (w s)) x := by
        rw [hd1]
        have hw2 : ContDiff ℝ ((1 : ℕ) + 1) (w s) := by exact_mod_cast hw_c2 s hs
        exact ((contDiff_succ_iff_deriv.mp hw2).2.2.differentiable
          (by norm_num) x).hasDerivAt.neg.deriv
      have hlip := hL.dist_le_mul (φ₁ s x) (v₁ s x)
      rw [Real.dist_eq, Real.dist_eq, show φ₁ s x - v₁ s x = -w s x by dsimp only [w]; ring,
        abs_of_pos hwx] at hlip
      rw [hdt, hd2, hw_pde_eq s hs x]; linarith [(abs_le.mp hlip).2])
    (by dsimp only [w, v₁, φ₁]; linarith)
  have hcont0 : Continuous fun x ↦ ramp1D η x - kppFront f (x - a) :=
    (continuous_ramp1D η).sub (hφ.continuous.comp (continuous_id.sub continuous_const))
  have hy₂_lt : y₂ < x₀ := by
    have h0 : 0 < w 0 y₂ := pathComponentIn_subset hy₂
    have h0' : kppFront f (y₂ - a) < ramp1D η y₂ := by
      dsimp only [w, v₁, φ₁] at h0; rw [kppSol_zero, mul_zero, sub_zero] at h0; simpa [r₀] using h0
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with hy₂eq | hgt
    · have hle0 : ramp1D η y₂ - kppFront f (y₂ - a) ≤ 0 :=
        le_of_tendsto (hcont0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin (s := Ioi y₂)] with x (hx : y₂ < x)
              exact sub_nonpos.mpr (hright x (hy₂eq ▸ hx)).le)
      linarith
    · linarith [hright y₂ hgt]
  have hy₁_gt : x₀ < y₁ := by
    have h0 : 0 < -w 0 y₁ := pathComponentIn_subset hy₁
    have h0' : ramp1D η y₁ < kppFront f (y₁ - a) := by
      dsimp only [w, v₁, φ₁] at h0; rw [kppSol_zero, mul_zero, sub_zero] at h0; simpa [r₀] using h0
    by_contra hnot
    rcases eq_or_lt_of_le (not_lt.mp hnot) with hy₁eq | hlt
    · have hge0 : 0 ≤ ramp1D η y₁ - kppFront f (y₁ - a) :=
        ge_of_tendsto (hcont0.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (by filter_upwards [self_mem_nhdsWithin (s := Iio y₁)] with x (hx : x < y₁)
              exact sub_nonneg.mpr (hleft x (hy₁eq ▸ hx)).le)
      linarith
    · linarith [hleft y₁ hlt]
  obtain ⟨γ, hγ_in⟩ := hy₂.symm
  obtain ⟨ηp, hηp_in⟩ := hy₁.symm
  obtain ⟨s, r, hsr⟩ := exists_path_intersection_strip ht γ.continuous ηp.continuous
    (congrArg (fun p : Icc (0 : ℝ) t × ℝ ↦ (p.1 : ℝ)) γ.source)
    (congrArg (fun p : Icc (0 : ℝ) t × ℝ ↦ (p.1 : ℝ)) γ.target)
    (congrArg (fun p : Icc (0 : ℝ) t × ℝ ↦ (p.1 : ℝ)) ηp.source)
    (congrArg (fun p : Icc (0 : ℝ) t × ℝ ↦ (p.1 : ℝ)) ηp.target)
    (by change (γ 0).2 < (ηp 0).2
        rw [congrArg Prod.snd γ.source, congrArg Prod.snd ηp.source]; exact hy₂_lt.trans hy₁_gt)
    (by change (ηp 1).2 < (γ 1).2
        rw [congrArg Prod.snd γ.target, congrArg Prod.snd ηp.target]; exact hx₁₂)
  have h1 : 0 < w (γ s).1 (γ s).2 := hγ_in s
  have h2 : 0 < -w (ηp r).1 (ηp r).2 := hηp_in r
  rw [← hsr] at h2; linarith

/-- Sandwich comparison between the ramp Fisher--KPP solution and shifted Heaviside solutions. -/
private lemma kppHeavisideSol_sandwich_ramp {f : ℝ → ℝ} (hf : IsFisherKPP f) {η t : ℝ}
    (hη : 0 < η) (ht : 0 < t) (x : ℝ) :
    kppHeavisideSol f t (x + η) ≤
        kppSol f (fun y : EuclideanSpace ℝ (Fin 1) ↦ ramp1D η (y 0)) t
          (EuclideanSpace.single 0 x) ∧
      kppSol f (fun y : EuclideanSpace ℝ (Fin 1) ↦ ramp1D η (y 0)) t
          (EuclideanSpace.single 0 x) ≤
        kppHeavisideSol f t x := by
  let r₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ramp1D η (y 0)
  have hr₀_m : AEStronglyMeasurable r₀ volume :=
    ((continuous_ramp1D η).comp (EuclideanSpace.proj (0 : Fin 1)).continuous).aestronglyMeasurable
  have hr₀_Icc : ∀ y, r₀ y ∈ Icc (0 : ℝ) 1 := fun y ↦ ramp1D_mem_Icc η (y 0)
  let A := translate1D η
  have hmeas_shift : AEStronglyMeasurable (heaviside1D ∘ A.toIsometryEquiv) volume :=
    aestronglyMeasurable_heaviside1D.comp_measurePreserving (measurePreserving_translate1D η)
  constructor
  · have hsing : EuclideanSpace.single (0 : Fin 1) (x + η) =
        A.toIsometryEquiv (EuclideanSpace.single 0 x) := by
      change _ = A (EuclideanSpace.single 0 x)
      rw [translate1D_apply]; ext i; fin_cases i; simp
    rw [kppHeavisideSol_def, hsing,
      ← kppSol_comp_isometry hf aestronglyMeasurable_heaviside1D heaviside1D_mem_Icc
        A.toIsometryEquiv ht]
    refine kppSol_le_of_le_ae hf hmeas_shift (fun _ ↦ heaviside1D_mem_Icc _) hr₀_m hr₀_Icc
      (ae_of_all _ fun y ↦ ?_) ht _
    change heaviside1D (A y) ≤ ramp1D η (y 0)
    rw [translate1D_apply]
    by_cases hy : (y + EuclideanSpace.single (0 : Fin 1) η) 0 ≤ 0
    · have hy' : y 0 ≤ -η := by
        have : (y + EuclideanSpace.single (0 : Fin 1) η) 0 = y 0 + η := by simp
        linarith
      rw [heaviside1D_apply_of_nonpos hy, ramp1D_of_le_neg hη hy']
    · rw [heaviside1D_apply_of_pos (not_le.mp hy)]; exact (ramp1D_mem_Icc η (y 0)).1
  · refine kppSol_le_of_le_ae hf hr₀_m hr₀_Icc aestronglyMeasurable_heaviside1D heaviside1D_mem_Icc
      (ae_of_all _ fun y ↦ ?_) ht _
    dsimp only [r₀]
    by_cases hy : y 0 ≤ 0
    · rw [heaviside1D_apply_of_nonpos hy]; exact (ramp1D_mem_Icc η (y 0)).2
    · rw [heaviside1D_apply_of_pos (not_le.mp hy), ramp1D_of_nonneg hη (not_le.mp hy).le]

/-- **KPP (1937) steepness comparison ahead of the median:** for every `t > 0` and `y ≥ 0`,
`kppHeavisideSol f t (kppHeavisideMedian f t + y) ≤ kppFront f y`. -/
theorem kppHeavisideSol_le_kppFront_of_nonneg {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {t y : ℝ} (ht : 0 < t) (hy : 0 ≤ y) :
    kppHeavisideSol f t (kppHeavisideMedian f t + y) ≤ kppFront f y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · rw [add_zero, kppHeavisideSol_median hf ht, kppFront_zero hf]
  · set m := kppHeavisideMedian f t; set c := kppMinimalSpeed f
    have hcont : Tendsto (fun ε : ℝ ↦ kppFront f (y - 2 * ε)) (𝓝[>] 0) (𝓝 (kppFront f y)) := by
      have harg : Tendsto (fun ε : ℝ ↦ y - 2 * ε) (𝓝[>] 0) (𝓝 y) := by
        simpa using ((tendsto_const_nhds (x := y)).sub
          ((tendsto_const_nhds (x := (2 : ℝ))).mul
            (tendsto_id (x := 𝓝 (0 : ℝ))))).mono_left nhdsWithin_le_nhds
      exact ((isTravelingFront_kppFront hf).continuous.continuousAt.tendsto).comp harg
    refine ge_of_tendsto hcont ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    set a := m - c * t + ε
    obtain ⟨η₀, hη₀, hnc⟩ := not_rampSol_lt_and_gt_kppFront hf a
    set η := min (η₀ / 2) (min (y / 2) (ε / 2))
    have hη_pos : 0 < η := lt_min (half_pos hη₀) (lt_min (half_pos hy_pos) (half_pos hε))
    have hη_lt₀ : η < η₀ := (min_le_left _ _).trans_lt (half_lt_self hη₀)
    have hη_lty : η < y :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hy_pos)
    have hη_ltε : η < ε :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
    have hlt1 : kppSol f (fun z : EuclideanSpace ℝ (Fin 1) ↦ ramp1D η (z 0)) t
          (EuclideanSpace.single 0 m) < kppFront f (m - c * t - a) := by
      rw [show m - c * t - a = -ε by dsimp only [a]; ring]
      calc _ ≤ kppHeavisideSol f t m := (kppHeavisideSol_sandwich_ramp hf hη_pos ht m).2
        _ = kppFront f 0 := (kppHeavisideSol_median hf ht).trans (kppFront_zero hf).symm
        _ < kppFront f (-ε) := strictAnti_kppFront hf (neg_neg_of_pos hε)
    have hle2 : kppSol f (fun z : EuclideanSpace ℝ (Fin 1) ↦ ramp1D η (z 0)) t
          (EuclideanSpace.single 0 (m + y - η)) ≤ kppFront f (y - η - ε) := by
      rw [show y - η - ε = (m + y - η) - c * t - a by dsimp only [a]; ring]
      by_contra hnot
      exact hnc η ⟨hη_pos, hη_lt₀⟩ ht (by linarith : m < m + y - η) ⟨hlt1, not_le.mp hnot⟩
    have hsand := (kppHeavisideSol_sandwich_ramp hf hη_pos ht (m + y - η)).1
    rw [show m + y - η + η = m + y by ring] at hsand
    exact (hsand.trans hle2).trans ((strictAnti_kppFront hf).antitone (by linarith))

/-- **KPP (1937) steepness comparison behind the median:** for every `t > 0` and `y ≤ 0`,
`kppFront f y ≤ kppHeavisideSol f t (kppHeavisideMedian f t + y)`. -/
theorem kppFront_le_kppHeavisideSol_of_nonpos {f : ℝ → ℝ} (hf : IsFisherKPP f)
    {t y : ℝ} (ht : 0 < t) (hy : y ≤ 0) :
    kppFront f y ≤ kppHeavisideSol f t (kppHeavisideMedian f t + y) := by
  rcases eq_or_lt_of_le hy with rfl | hy_neg
  · rw [add_zero, kppHeavisideSol_median hf ht, kppFront_zero hf]
  · set m := kppHeavisideMedian f t; set c := kppMinimalSpeed f
    have hcont : Tendsto (fun ε : ℝ ↦ kppFront f (y + ε)) (𝓝[>] 0) (𝓝 (kppFront f y)) := by
      have harg : Tendsto (fun ε : ℝ ↦ y + ε) (𝓝[>] 0) (𝓝 y) := by
        simpa using ((tendsto_const_nhds (x := y)).add
          (tendsto_id (x := 𝓝 (0 : ℝ)))).mono_left nhdsWithin_le_nhds
      exact ((isTravelingFront_kppFront hf).continuous.continuousAt.tendsto).comp harg
    refine le_of_tendsto hcont ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    set a := m - c * t - ε
    obtain ⟨η₀, hη₀, hnc⟩ := not_rampSol_lt_and_gt_kppFront hf a
    set η := min (η₀ / 2) (min ((-y) / 2) (ε / 2))
    have hη_pos : 0 < η :=
      lt_min (half_pos hη₀) (lt_min (half_pos (neg_pos.mpr hy_neg)) (half_pos hε))
    have hη_lt₀ : η < η₀ := (min_le_left _ _).trans_lt (half_lt_self hη₀)
    have hη_lty : η < -y :=
      ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self (neg_pos.mpr hy_neg))
    have hη_ltε : η < ε :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε)
    have hsand1 := (kppHeavisideSol_sandwich_ramp hf hη_pos ht (m - η)).1
    rw [show m - η + η = m by ring] at hsand1
    have hgt2 : kppFront f ((m - η) - c * t - a) <
        kppSol f (fun z : EuclideanSpace ℝ (Fin 1) ↦ ramp1D η (z 0)) t
          (EuclideanSpace.single 0 (m - η)) := by
      rw [show (m - η) - c * t - a = ε - η by dsimp only [a]; ring]
      calc kppFront f (ε - η) < kppFront f 0 := strictAnti_kppFront hf (sub_pos.mpr hη_ltε)
        _ = kppHeavisideSol f t m := (kppFront_zero hf).trans (kppHeavisideSol_median hf ht).symm
        _ ≤ _ := hsand1
    have hle1 : kppFront f (y + ε) ≤
        kppSol f (fun z : EuclideanSpace ℝ (Fin 1) ↦ ramp1D η (z 0)) t
          (EuclideanSpace.single 0 (m + y)) := by
      rw [show y + ε = (m + y) - c * t - a by dsimp only [a]; ring]
      by_contra hnot
      exact hnc η ⟨hη_pos, hη_lt₀⟩ ht (by linarith : m + y < m - η) ⟨not_le.mp hnot, hgt2⟩
    exact hle1.trans (kppHeavisideSol_sandwich_ramp hf hη_pos ht (m + y)).2

end Steepness

/-! ### Concrete non-vacuity witness -/

section Witness

/-- Concrete non-vacuity witness for the logistic reaction `s ↦ s * (1 - s)` at `t = 1`:
the Heaviside solution attains `1 / 2` at `kppHeavisideMedian`, satisfies the linear median
bound `m(1) ≤ 2 + kppFrontInv (1 / 4)`, obeys both KPP steepness inequalities at `y = ±1`,
and is strictly separated from `1 / 2` on both sides of the median. -/
theorem kppHeavisideSol_logistic_witness :
    let f : ℝ → ℝ := fun s ↦ s * (1 - s)
    let m : ℝ := kppHeavisideMedian f 1
    kppHeavisideSol f 1 m = 1 / 2 ∧
      m ≤ 2 + kppFrontInv f (1 / 4) ∧
      kppHeavisideSol f 1 (m + 1) ≤ kppFront f 1 ∧
      kppFront f (-1) ≤ kppHeavisideSol f 1 (m - 1) ∧
      kppHeavisideSol f 1 (m + 1) < 1 / 2 ∧
      1 / 2 < kppHeavisideSol f 1 (m - 1) := by
  have hf := isFisherKPP_logistic
  have hmed := kppHeavisideSol_median hf one_pos
  have hle := kppHeavisideMedian_le hf one_pos
  rw [kppMinimalSpeed_logistic, mul_one] at hle
  have hanti := strictAnti_kppHeavisideSol hf one_pos
  exact ⟨hmed, hle,
    kppHeavisideSol_le_kppFront_of_nonneg hf one_pos zero_le_one,
    by simpa only [sub_eq_add_neg] using
      kppFront_le_kppHeavisideSol_of_nonpos hf one_pos (by norm_num : (-1 : ℝ) ≤ 0),
    hmed ▸ hanti (by linarith : kppHeavisideMedian (fun s : ℝ ↦ s * (1 - s)) 1 <
      kppHeavisideMedian (fun s : ℝ ↦ s * (1 - s)) 1 + 1),
    hmed ▸ hanti (by linarith : kppHeavisideMedian (fun s : ℝ ↦ s * (1 - s)) 1 - 1 <
      kppHeavisideMedian (fun s : ℝ ↦ s * (1 - s)) 1)⟩

end Witness

end PDE

end TauCeti
