/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.Talagrand
public import PaperLib.Probability.Concentration.TorusLogSobolev.HolleyStroock
public import PaperLib.Probability.Concentration.TorusLogSobolev.HopfLaxTorus

import Mathlib.Analysis.Calculus.ParametricIntegral
import TauCeti.InformationTheory.KullbackLeibler.Variational

/-!
# Otto–Villani Quadratic Transportation–Entropy Inequality on Flat Tori

This module proves the Otto–Villani theorem on `Dynamics.EuclideanTorus d` via the
Bobkov–Gentil–Ledoux Hamilton–Jacobi argument: every Borel probability measure `ρ` satisfying
`IsTorusLogSobolev ρ κ` (`0 ≤ κ`) satisfies `HasQuadraticTransportEntropy ρ (2 * κ)`, i.e.
$W_2(\mu, \rho)^2 \le 4\kappa\,\mathcal{H}(\mu \mid \rho)$.

* **Case `κ = 0`**: testing `IsTorusLogSobolev ρ 0` on `exp (u / 2)` via `Measure.entropy_nonneg`
  and `Measure.entropy_eq_zero_iff_ae_eq_integral` forces `∫ u dμ = ∫ u dρ` for `μ ≪ ρ` and `C¹`
  (hence continuous, via `euclideanTorusHeatSemigroup`) potentials, giving `W₂(μ, ρ) = 0`.
* **Case `κ > 0`**: descending `torusHopfLaxMollify f δ` to `EuclideanTorus d` and differentiating
  `log (∫ exp ((t / (2 * κ)) * u_δ(t, z)) dρ) / (t / (2 * κ))` on `[t₀, 1]` cancels the
  Fisher-information and gradient-squared terms via `IsTorusLogSobolev` and
  `deriv_add_half_norm_gradient_sq_torusHopfLaxMollify_le_zero`. Letting `δ → 0⁺` and `t₀ → 0⁺`
  yields `2 * κ * log ∫ exp (torusHopfLax f 1 / (2 * κ)) dρ ≤ ∫ f dρ`, which combines with
  Donsker–Varadhan and compact Kantorovich duality.

## Main declarations

* `PaperLib.ProbabilityTheory.IsTorusLogSobolev.two_mul_log_integral_exp_torusHopfLax_le`:
  Bobkov–Gentil–Ledoux exponential Hamilton–Jacobi bound for continuous `f`.
* `PaperLib.ProbabilityTheory.IsTorusLogSobolev.hasQuadraticTransportEntropy_nnreal`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.hasQuadraticTransportEntropy`:
  `IsTorusLogSobolev ρ κ → HasQuadraticTransportEntropy ρ (Real.toNNReal (2 * κ))`.
* `PaperLib.ProbabilityTheory.IsTorusLogSobolev.wassersteinEDist_two_sq_le`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.wassersteinEDist_two_sq_le_of_ne_top`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.wassersteinEDist_two_le`: `W₂²` and `W₂` bounds.
* `PaperLib.ProbabilityTheory.IsTorusLogSobolev.hasTransportEntropy`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.wassersteinEDist_one_sq_le`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.wassersteinEDist_one_sq_le_of_ne_top`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.wassersteinEDist_one_le`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.wassersteinEDist_one_le_of_ne_top`:
  `T₁(2κ)` and `W₁` bounds.
* `PaperLib.ProbabilityTheory.IsTorusLogSobolev.hasQuadraticTransportEntropy_tilted`,
  `PaperLib.ProbabilityTheory.IsTorusLogSobolev.wassersteinEDist_two_sq_le_tilted`:
  Holley–Stroock Gibbs perturbation corollaries.
* `PaperLib.ProbabilityTheory.isTorusLogSobolev_dirac_zero`,
  `PaperLib.ProbabilityTheory.isTorusLogSobolev_dirac`,
  `PaperLib.ProbabilityTheory.hasQuadraticTransportEntropy_dirac_zero_euclideanTorus`,
  `PaperLib.ProbabilityTheory.hasQuadraticTransportEntropy_euclideanTorusHaar_zero`,
  `PaperLib.ProbabilityTheory.wassersteinEDist_two_sq_le_of_subsingleton`,
  `PaperLib.ProbabilityTheory.not_wassersteinEDist_two_sq_le_dirac_zero`: witnesses and separation.

## Design notes

* Theorem
  uses the extended-real convention $0 \cdot \infty = \infty$. In Lean's `ℝ≥0∞`, `0 * ⊤ = 0`, so at
  `κ = 0` and `d ≥ 1` the inequality `W₂(μ, ρ)² ≤ ENNReal.ofReal (4 * κ) * klDiv μ ρ` fails when
  `klDiv μ ρ = ⊤` (witnessed by `not_wassersteinEDist_two_sq_le_dirac_zero`). Accordingly,
  `HasQuadraticTransportEntropy` and `HasTransportEntropy` hold for all `0 ≤ κ`,
  `wassersteinEDist_two_sq_le` / `wassersteinEDist_one_sq_le` / `wassersteinEDist_one_le` hold
  unconditionally for `0 < κ`, and the `_of_ne_top` variants hold for all `0 ≤ κ` under
  `klDiv μ ρ ≠ ⊤`.
-/

public section

noncomputable section

open Dynamics Filter InformationTheory MeasureTheory Metric Real Set Topology
open scoped ContDiff ENNReal Gradient NNReal

namespace PaperLib.ProbabilityTheory

variable {d : ℕ}

/-! ### 1. Degenerate `κ = 0` rigidity and Bobkov–Gentil–Ledoux Hopf–Lax bound -/

section Helpers

private lemma continuous_torusHopfLax_at {f : EuclideanTorus d → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 < t) : Continuous (torusHopfLax f t) :=
  (continuousOn_torusHopfLax hf).comp_continuous (continuous_const.prodMk continuous_id)
    fun _ ↦ ht

private lemma torusHopfLax_le_self {f : EuclideanTorus d → ℝ} (hf : Continuous f)
    {t : ℝ} (ht : 0 < t) (z : EuclideanTorus d) :
    torusHopfLax f t z ≤ f z := by
  rw [torusHopfLax_eq_iInf_torus f ht z]
  obtain ⟨m, hm⟩ := (isCompact_range hf).bddBelow
  have hbdd : BddBelow (Set.range fun w : EuclideanTorus d ↦ f w + dist z w ^ 2 / (2 * t)) :=
    ⟨m, forall_mem_range.2 fun w ↦
      le_add_of_le_of_nonneg (hm (mem_range_self w)) (by positivity)⟩
  calc (⨅ w : EuclideanTorus d, f w + dist z w ^ 2 / (2 * t))
      ≤ f z + dist z z ^ 2 / (2 * t) := ciInf_le hbdd z
    _ = f z := by simp

private lemma descend_torusHopfLaxMollify_mk {f : EuclideanTorus d → ℝ} (δ t : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    torusHopfLaxMollify f δ t (Quotient.out (euclideanTorusMk d x)) =
      torusHopfLaxMollify f δ t x := by
  let c := Quotient.out (euclideanTorusMk d x) - x
  have hc : c ∈ euclideanIntLattice d :=
    euclideanTorusMk_eq_iff.mp (Quotient.out_eq (euclideanTorusMk d x))
  have hper := periodic_torusHopfLaxMollify f δ t hc x
  have hxc : x + c = Quotient.out (euclideanTorusMk d x) := by dsimp [c]; abel
  simpa [hxc] using hper

private lemma continuous_descend_torusHopfLaxMollify {f : EuclideanTorus d → ℝ}
    (hf : Continuous f) (δ t : ℝ) :
    Continuous (fun z : EuclideanTorus d ↦ torusHopfLaxMollify f δ t (Quotient.out z)) := by
  refine QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr ?_
  change Continuous fun x : EuclideanSpace ℝ (Fin d) ↦
    torusHopfLaxMollify f δ t (Quotient.out (euclideanTorusMk d x))
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦
      torusHopfLaxMollify f δ t (Quotient.out (euclideanTorusMk d x))) =
      fun x ↦ Function.uncurry (torusHopfLaxMollify f δ) (t, x) :=
    funext fun x ↦ descend_torusHopfLaxMollify_mk δ t x
  rw [heq]
  exact (contDiff_torusHopfLaxMollify hf δ).continuous.comp (continuous_const.prodMk continuous_id)

private lemma tendsto_integral_of_tendstoUniformly {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {F : ℝ → α → ℝ} {φ : α → ℝ}
    {l : Filter ℝ} (hF_int : ∀ᶠ t in l, Integrable (F t) μ) (hφ_int : Integrable φ μ)
    (h_unif : TendstoUniformly F φ l) :
    Tendsto (fun t ↦ ∫ z, F t z ∂μ) l (𝓝 (∫ z, φ z ∂μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h_ev := Metric.tendstoUniformly_iff.mp h_unif (ε / 2) (half_pos hε)
  filter_upwards [hF_int, h_ev] with t ht_int ht_u
  rw [Real.dist_eq, ← integral_sub ht_int hφ_int]
  have hle : |∫ z, (F t z - φ z) ∂μ| ≤ ε / 2 := by
    calc |∫ z, (F t z - φ z) ∂μ| ≤ ∫ z, |F t z - φ z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _, (ε / 2) ∂μ := integral_mono (ht_int.sub hφ_int).abs (integrable_const _)
          fun z ↦ by rw [← Real.dist_eq, dist_comm]; exact (ht_u z).le
      _ = ε / 2 := by simp
  exact hle.trans_lt (half_lt_self hε)

private lemma integral_eq_of_isTorusLogSobolev_zero
    {ρ μ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    (hLSI : IsTorusLogSobolev ρ 0) (hac : μ ≪ ρ)
    {φ : EuclideanTorus d → ℝ} (hφ : Continuous φ) :
    ∫ z, φ z ∂μ = ∫ z, φ z ∂ρ := by
  have hsmooth : ∀ u : EuclideanTorus d → ℝ, IsTorusContDiff 1 u →
      ∫ z, u z ∂μ = ∫ z, u z ∂ρ := fun u hu ↦ by
    let g : EuclideanTorus d → ℝ := fun z ↦ Real.exp ((1 / 2 : ℝ) * u z)
    have hg_cd : IsTorusContDiff 1 g := (hu.const_smul (1 / 2)).exp
    have hg_sq : (fun z ↦ g z ^ 2) = fun z ↦ Real.exp (u z) := by
      ext z; dsimp [g]; rw [← Real.exp_nat_mul]; ring_nf
    have hg2_int : Integrable (fun z ↦ g z ^ 2) ρ :=
      (hg_cd.continuous.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)
    have hg2log_int : Integrable (fun z ↦ g z ^ 2 * Real.log (g z ^ 2)) ρ :=
      (Real.continuous_mul_log.comp (hg_cd.continuous.pow 2)).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    have hae := (Measure.entropy_eq_zero_iff_ae_eq_integral
      (.of_forall fun _ ↦ sq_nonneg _) hg2_int hg2log_int).mp <| le_antisymm
      (by simpa using (isTorusLogSobolev_iff ρ 0).mp hLSI g hg_cd)
      (Measure.entropy_nonneg (.of_forall fun _ ↦ sq_nonneg _) hg2_int hg2log_int)
    let c : ℝ := Real.log (∫ y, g y ^ 2 ∂ρ)
    have hu_ae_ρ : u =ᵐ[ρ] fun _ ↦ c := hae.mono fun z hz ↦ by
      have hz' : Real.exp (u z) = ∫ y, g y ^ 2 ∂ρ := by simpa only [← congrFun hg_sq z] using hz
      dsimp only [c]; rw [← hz', Real.log_exp]
    rw [integral_congr_ae (hac.ae_le hu_ae_ρ), integral_congr_ae hu_ae_ρ]; simp
  have hφ_int_haar : Integrable φ (euclideanTorusHaar d) :=
    hφ.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∫ z, euclideanTorusHeatSemigroup t φ z ∂μ = ∫ z, euclideanTorusHeatSemigroup t φ z ∂ρ :=
    eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
      hsmooth (euclideanTorusHeatSemigroup t φ)
        ((isTorusContDiff_euclideanTorusHeatSemigroup ht hφ_int_haar).of_le (by simp))
  have htend_heat : ∀ (ν : Measure (EuclideanTorus d)) [IsProbabilityMeasure ν],
      Tendsto (fun t ↦ ∫ z, euclideanTorusHeatSemigroup t φ z ∂ν) (𝓝[>] 0) (𝓝 (∫ z, φ z ∂ν)) :=
    fun ν _ ↦ tendsto_integral_of_tendstoUniformly
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦
        (isTorusContDiff_euclideanTorusHeatSemigroup ht hφ_int_haar).continuous
          |>.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hφ.integrable_of_hasCompactSupport (.of_compactSpace _))
      (tendstoUniformly_euclideanTorusHeatSemigroup hφ)
  exact tendsto_nhds_unique ((htend_heat μ).congr' hev) (htend_heat ρ)

private lemma exp_sub_one_le_add_two_sq {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.exp x - 1 ≤ x + 2 * x ^ 2 := by
  have hx_le : x ≤ 1 / 2 := (abs_le.mp hx).2
  have h1mx : 0 < 1 - x := by linarith
  have h1 := Real.add_one_le_exp (-x); rw [Real.exp_neg] at h1
  have hle_inv : Real.exp x ≤ (1 - x)⁻¹ :=
    (le_inv_comm₀ (Real.exp_pos x) h1mx).mpr (by linarith)
  have hid : (1 - x)⁻¹ - 1 - (x + 2 * x ^ 2) = x ^ 2 * (2 * x - 1) / (1 - x) := by
    field_simp [h1mx.ne']; ring
  have hfrac : x ^ 2 * (2 * x - 1) / (1 - x) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x) (by linarith))
      h1mx.le
  linarith

private lemma mollified_hopfLax_log_integral_le {ρ : Measure (EuclideanTorus d)}
    [IsProbabilityMeasure ρ] {κ : ℝ} (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 < κ)
    {f : EuclideanTorus d → ℝ} (hf : Continuous f) {M : ℝ} (hfM : ∀ z, |f z| ≤ M)
    {t₀ δ : ℝ} (ht₀ : t₀ ∈ Ioo (0 : ℝ) 1) (hδ : δ ∈ Ioo (0 : ℝ) (t₀ / 2)) :
    2 * κ * Real.log
        (∫ z, Real.exp ((1 / (2 * κ)) * torusHopfLaxMollify f δ 1 (Quotient.out z)) ∂ρ) ≤
      (2 * κ / t₀) * Real.log
        (∫ z, Real.exp ((t₀ / (2 * κ)) * torusHopfLaxMollify f δ t₀ (Quotient.out z)) ∂ρ) := by
  have hM0 : 0 ≤ M := (abs_nonneg (f 0)).trans (hfM 0)
  let u : ℝ → EuclideanTorus d → ℝ := fun t z ↦ torusHopfLaxMollify f δ t (Quotient.out z)
  have hu_cd : ∀ t, IsTorusContDiff ∞ (u t) := fun t ↦ by
    rw [isTorusContDiff_iff, show u t ∘ euclideanTorusMk d =
        (Function.uncurry (torusHopfLaxMollify f δ)) ∘ fun x ↦ (t, x) from
      funext fun x ↦ descend_torusHopfLaxMollify_mk δ t x]
    exact (contDiff_torusHopfLaxMollify hf δ).comp (contDiff_const.prodMk contDiff_id)
  let ut : ℝ → EuclideanTorus d → ℝ := fun t z ↦ deriv (fun s ↦ u s z) t
  have hut_mk : ∀ t x, ut t (euclideanTorusMk d x) =
      fderiv ℝ (Function.uncurry (torusHopfLaxMollify f δ)) (t, x) (1, 0) := fun t x ↦ by
    have hfun : (fun s ↦ u s (euclideanTorusMk d x)) = fun s ↦ torusHopfLaxMollify f δ s x :=
      funext fun s ↦ descend_torusHopfLaxMollify_mk δ s x
    have hdiff := ((contDiff_torusHopfLaxMollify hf δ).differentiable (by simp)) (t, x)
    have hline : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hder := (hdiff.hasFDerivAt.comp_hasDerivAt t hline).deriv
    change deriv (fun s ↦ u s (euclideanTorusMk d x)) t = _
    rw [hfun]; exact hder
  have hut_cont : ∀ t, Continuous (ut t) := fun t ↦ by
    refine QuotientAddGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.mpr ?_
    change Continuous fun x ↦ ut t (euclideanTorusMk d x)
    simp_rw [hut_mk t]
    exact (((contDiff_torusHopfLaxMollify hf δ).continuous_fderiv (by simp)).comp
      (continuous_const.prodMk continuous_id)).clm_apply continuous_const
  have hgrad_u : ∀ t z,
      torusGrad (u t) z = ∇ (fun y ↦ torusHopfLaxMollify f δ t y) (Quotient.out z) := fun t z ↦ by
    have hz : euclideanTorusMk d (Quotient.out z) = z := Quotient.out_eq z
    conv_lhs => rw [← hz, torusGrad_mk]
    rw [show u t ∘ euclideanTorusMk d = torusHopfLaxMollify f δ t from
      funext fun y ↦ descend_torusHopfLaxMollify_mk δ t y]
  let p : ℝ → ℝ := fun s ↦ s / (2 * κ)
  let F : ℝ → EuclideanTorus d → ℝ := fun s z ↦ Real.exp (p s * u s z)
  let F' : ℝ → EuclideanTorus d → ℝ := fun s z ↦ ((1 / (2 * κ)) * u s z + p s * ut s z) * F s z
  let Z : ℝ → ℝ := fun s ↦ ∫ z, F s z ∂ρ
  have hF_cont : ∀ s, Continuous (F s) := fun s ↦
    Real.continuous_exp.comp (continuous_const.mul (hu_cd s).continuous)
  have hF_int : ∀ s, Integrable (F s) ρ := fun s ↦
    (hF_cont s).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hZ_pos : ∀ s, 0 < Z s := fun s ↦ integral_exp_pos (hF_int s)
  let B_grad : ℝ := M * ∫ q : ℝ × EuclideanSpace ℝ (Fin d),
    ‖fderiv ℝ ((torusHopfLaxBump (d := d) hδ.1).normed volume) q‖
  let bound : ℝ := ((1 / (2 * κ)) * M + (1 / κ) * B_grad) * Real.exp ((1 / κ) * M)
  have hZ_deriv : ∀ t ∈ Icc t₀ 1, HasDerivAt Z (∫ z, F' t z ∂ρ) t := fun t ht ↦ by
    have hF'_meas : AEStronglyMeasurable (F' t) ρ :=
      (((continuous_const.mul (hu_cd t).continuous).add
        (continuous_const.mul (hut_cont t))).mul (hF_cont t)).aestronglyMeasurable
    have h_bound : ∀ᵐ z ∂ρ, ∀ s ∈ Metric.ball t 1, ‖F' s z‖ ≤ bound := .of_forall fun z s hs ↦ by
      have hs_abs : |s| ≤ 2 := by
        rw [Metric.mem_ball, Real.dist_eq] at hs
        have ht1 : |t| ≤ 1 := abs_le.mpr ⟨by linarith [ht₀.1, ht.1], ht.2⟩
        linarith [abs_sub_abs_le_abs_sub s t]
      have hp_abs : |p s| ≤ 1 / κ := by
        dsimp only [p]; rw [abs_div, abs_of_pos (by positivity : 0 < 2 * κ)]
        calc |s| / (2 * κ) ≤ 2 / (2 * κ) := by gcongr
          _ = 1 / κ := by field_simp
      have hu_abs : |u s z| ≤ M := abs_torusHopfLaxMollify_le hfM δ s (Quotient.out z)
      have hut_abs : |ut s z| ≤ B_grad :=
        norm_deriv_torusHopfLaxMollify_le hf hfM hδ.1 s (Quotient.out z)
      have hF_le : F s z ≤ Real.exp ((1 / κ) * M) := Real.exp_le_exp.mpr <|
        (le_abs_self _).trans <| by
          rw [abs_mul]; exact mul_le_mul hp_abs hu_abs (abs_nonneg _) (by positivity)
      have hfac_abs : |(1 / (2 * κ)) * u s z + p s * ut s z| ≤
          (1 / (2 * κ)) * M + (1 / κ) * B_grad :=
        (abs_add_le _ _).trans <| add_le_add
          (by rw [abs_mul, abs_of_pos (by positivity : 0 < 1 / (2 * κ))]; gcongr)
          (by rw [abs_mul]; exact mul_le_mul hp_abs hut_abs (abs_nonneg _) (by positivity))
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul hfac_abs hF_le (Real.exp_pos _).le (by positivity)
    have h_diff : ∀ᵐ z ∂ρ, ∀ s ∈ Metric.ball t 1, HasDerivAt (F · z) (F' s z) s :=
      .of_forall fun z s _ ↦ by
        have hp_d : HasDerivAt p (1 / (2 * κ)) s := by
          simpa [p, one_div] using (hasDerivAt_id s).div_const (2 * κ)
        have hcd : ContDiff ℝ ∞ (fun r ↦ u r z) :=
          (contDiff_torusHopfLaxMollify hf δ).comp (contDiff_id.prodMk contDiff_const)
        simpa [F, F', mul_comm (F s z)] using
          (hp_d.mul ((hcd.differentiable (by simp)) s).hasDerivAt).exp
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t zero_lt_one)
      (.of_forall fun s ↦ (hF_cont s).aestronglyMeasurable) (hF_int t) hF'_meas
      h_bound (integrable_const bound) h_diff).2
  let L : ℝ → ℝ := fun s ↦ Real.log (Z s) / p s
  have hL_deriv : ∀ t ∈ Icc t₀ 1, HasDerivAt L
      (((∫ z, F' t z ∂ρ) / Z t * p t - Real.log (Z t) * (1 / (2 * κ))) / p t ^ 2) t :=
    fun t ht ↦ by
      have hp_pos : 0 < p t := by dsimp [p]; have : 0 < t := lt_of_lt_of_le ht₀.1 ht.1; positivity
      have hp_d : HasDerivAt p (1 / (2 * κ)) t := by
        simpa [p, one_div] using (hasDerivAt_id t).div_const (2 * κ)
      exact ((hZ_deriv t ht).log (hZ_pos t).ne').div hp_d hp_pos.ne'
  have hL_nonpos : ∀ t ∈ Icc t₀ 1,
      ((∫ z, F' t z ∂ρ) / Z t * p t - Real.log (Z t) * (1 / (2 * κ))) / p t ^ 2 ≤ 0 :=
    fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀.1 ht.1
      have hp_pos : 0 < p t := by dsimp [p]; positivity
      let g : EuclideanTorus d → ℝ := fun z ↦ Real.exp ((p t / 2) * u t z)
      have hg_cd : IsTorusContDiff 1 g := ((hu_cd t).of_le (by simp)).const_smul (p t / 2) |>.exp
      have hg_sq : ∀ z, g z ^ 2 = F t z := fun z ↦ by
        dsimp [g, F]; rw [← Real.exp_nat_mul]; ring_nf
      have hgrad_g : ∀ z, ‖torusGrad g z‖ ^ 2 = (p t ^ 2 / 4) * ‖torusGrad (u t) z‖ ^ 2 * F t z :=
        fun z ↦ by
          have hge := torusGrad_exp (((hu_cd t).of_le (by simp)).const_smul (p t / 2)) z
          have hgs := torusGrad_const_smul (p t / 2) (u t) z
          change torusGrad g z = Real.exp ((p t / 2) * u t z) •
            torusGrad (fun w ↦ (p t / 2) * u t w) z at hge
          change torusGrad (fun w ↦ (p t / 2) * u t w) z = _ at hgs
          rw [hge, hgs, smul_smul, norm_smul,
            Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (by positivity)),
            mul_pow, mul_pow, hg_sq z]; ring
      have hlsi := (isTorusLogSobolev_iff ρ κ).mp hLSI g hg_cd
      have huF_int : Integrable (fun z ↦ u t z * F t z) ρ :=
        ((hu_cd t).continuous.mul (hF_cont t)).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hutF_int : Integrable (fun z ↦ ut t z * F t z) ρ :=
        ((hut_cont t).mul (hF_cont t)).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hgrF_int : Integrable (fun z ↦ ‖torusGrad (u t) z‖ ^ 2 * F t z) ρ :=
        ((((continuous_torusGrad ((hu_cd t).of_le (by simp))).norm.pow 2).mul
          (hF_cont t))).integrable_of_hasCompactSupport (.of_compactSpace _)
      have hent_eq : ρ.entropy (fun z ↦ g z ^ 2) =
          p t * ∫ z, u t z * F t z ∂ρ - Z t * Real.log (Z t) := by
        rw [Measure.entropy_def, integral_congr_ae (.of_forall hg_sq), ← integral_const_mul]
        congr 1; refine integral_congr_ae (.of_forall fun z ↦ ?_)
        dsimp only; rw [hg_sq z]; dsimp only [F]; rw [Real.log_exp]; ring
      have hdir_eq : 4 * κ * ∫ z, ‖torusGrad g z‖ ^ 2 ∂ρ =
          κ * p t ^ 2 * ∫ z, ‖torusGrad (u t) z‖ ^ 2 * F t z ∂ρ := by
        rw [show (fun z ↦ ‖torusGrad g z‖ ^ 2) =
            fun z ↦ (p t ^ 2 / 4) * (‖torusGrad (u t) z‖ ^ 2 * F t z) from
          funext fun z ↦ by rw [hgrad_g z]; ring, integral_const_mul]; ring
      have hF'_eq : ∫ z, F' t z ∂ρ =
          (1 / (2 * κ)) * ∫ z, u t z * F t z ∂ρ + p t * ∫ z, ut t z * F t z ∂ρ := by
        rw [show F' t = fun z ↦ (1 / (2 * κ)) * (u t z * F t z) + p t * (ut t z * F t z) from
            funext fun z ↦ by dsimp only [F']; ring,
          integral_add (huF_int.const_mul _) (hutF_int.const_mul _),
          integral_const_mul, integral_const_mul]
      have hnum_split : (∫ z, F' t z ∂ρ) / Z t * p t - Real.log (Z t) * (1 / (2 * κ)) =
          (1 / (2 * κ * Z t)) * ρ.entropy (fun z ↦ g z ^ 2) +
            (p t ^ 2 / Z t) * ∫ z, ut t z * F t z ∂ρ := by
        rw [hF'_eq, hent_eq]; field_simp [(hZ_pos t).ne', hκ.ne']; ring
      have hhj : ∫ z, ut t z * F t z ∂ρ ≤ -(1 / 2) * ∫ z, ‖torusGrad (u t) z‖ ^ 2 * F t z ∂ρ := by
        rw [← integral_const_mul]
        refine integral_mono hutF_int (hgrF_int.const_mul _) fun z ↦ ?_
        have hsub := deriv_add_half_norm_gradient_sq_torusHopfLaxMollify_le_zero
          hf hδ.1 hδ.2 ht.1 (Quotient.out z)
        rw [← hgrad_u t z] at hsub
        have hut_le : ut t z ≤ -(1 / 2) * ‖torusGrad (u t) z‖ ^ 2 := by
          change deriv (fun s ↦ torusHopfLaxMollify f δ s (Quotient.out z)) t ≤ _; linarith
        nlinarith [hut_le, Real.exp_pos (p t * u t z)]
      have h_ent_le : (1 / (2 * κ * Z t)) * ρ.entropy (fun z ↦ g z ^ 2) ≤
          (1 / (2 * Z t)) * p t ^ 2 * ∫ z, ‖torusGrad (u t) z‖ ^ 2 * F t z ∂ρ := by
        rw [hdir_eq] at hlsi
        calc (1 / (2 * κ * Z t)) * ρ.entropy (fun z ↦ g z ^ 2)
            ≤ (1 / (2 * κ * Z t)) * (κ * p t ^ 2 * ∫ z, ‖torusGrad (u t) z‖ ^ 2 * F t z ∂ρ) :=
              mul_le_mul_of_nonneg_left hlsi (by positivity)
          _ = (1 / (2 * Z t)) * p t ^ 2 * ∫ z, ‖torusGrad (u t) z‖ ^ 2 * F t z ∂ρ := by
              field_simp [(hZ_pos t).ne', hκ.ne']
      have h2 := mul_le_mul_of_nonneg_left hhj (div_nonneg (sq_nonneg (p t)) (hZ_pos t).le)
      have hcancel : (1 / (2 * Z t)) * p t ^ 2 * ∫ z, ‖torusGrad (u t) z‖ ^ 2 * F t z ∂ρ +
          (p t ^ 2 / Z t) * (-(1 / 2) * ∫ z, ‖torusGrad (u t) z‖ ^ 2 * F t z ∂ρ) = 0 := by
        field_simp [(hZ_pos t).ne']; ring
      exact div_nonpos_of_nonpos_of_nonneg
        (by linarith [hnum_split, h_ent_le, h2, hcancel]) (sq_nonneg _)
  have hanti : AntitoneOn L (Icc t₀ 1) :=
    antitoneOn_of_deriv_nonpos (convex_Icc t₀ 1)
      (fun t ht ↦ (hL_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hL_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hL_deriv t (interior_subset ht)).deriv]; exact hL_nonpos t (interior_subset ht))
  have hle := hanti ⟨le_rfl, ht₀.2.le⟩ ⟨ht₀.2.le, le_rfl⟩ ht₀.2.le
  have hL1 : L 1 = 2 * κ * Real.log
      (∫ z, Real.exp ((1 / (2 * κ)) * torusHopfLaxMollify f δ 1 (Quotient.out z)) ∂ρ) := by
    dsimp [L, Z, F, p, u]; rw [div_div_eq_mul_div, div_one, mul_comm]
  have hLt₀ : L t₀ = (2 * κ / t₀) * Real.log
      (∫ z, Real.exp ((t₀ / (2 * κ)) * torusHopfLaxMollify f δ t₀ (Quotient.out z)) ∂ρ) := by
    dsimp [L, Z, F, p, u]; rw [div_div_eq_mul_div]; ring
  rwa [← hL1, ← hLt₀]

private lemma wassersteinEDist_two_sq_eq_transportCost
    (μ ρ : Measure (EuclideanTorus d)) :
    TauCeti.wassersteinEDist 2 μ ρ ^ 2 =
      TauCeti.transportCost
        (fun z : EuclideanTorus d × EuclideanTorus d ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) μ ρ := by
  have h := TauCeti.wassersteinEDist_rpow_eq_transportCost
    (X := EuclideanTorus d) measurable_edist two_ne_zero ENNReal.ofNat_ne_top μ ρ
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two, edist_dist,
    ← ENNReal.ofReal_pow dist_nonneg 2] using h

private lemma rpow_le_of_sq_le_ofReal_mul {a b : ℝ≥0∞} {κ : ℝ} (hκ : 0 ≤ κ)
    (h : a ^ 2 ≤ ENNReal.ofReal (4 * κ) * b) :
    a ≤ ENNReal.ofReal (2 * Real.sqrt κ) * b ^ (1 / 2 : ℝ) := by
  have hsq : a ^ (2 : ℝ) ≤ (ENNReal.ofReal (2 * Real.sqrt κ) * b ^ (1 / 2 : ℝ)) ^ (2 : ℝ) := by
    rw [ENNReal.rpow_two, ENNReal.mul_rpow_of_nonneg _ _ zero_le_two,
      ← ENNReal.rpow_mul, one_div_mul_cancel two_ne_zero, ENNReal.rpow_one, ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (by positivity)]
    have h4 : (2 * Real.sqrt κ) ^ 2 = 4 * κ := by
      rw [mul_pow, Real.sq_sqrt hκ]; norm_num
    rw [h4]
    exact h
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0 : ℝ) < 2)).mp hsq

private lemma isProbabilityMeasure_tilted_of_mem_Icc
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {V : EuclideanTorus d → ℝ}
    {a b : ℝ} (hVm : AEStronglyMeasurable V ρ) (hV : ∀ᵐ z ∂ρ, V z ∈ Icc a b) :
    IsProbabilityMeasure (ρ.tilted V) := by
  have hexp : Integrable (fun z ↦ Real.exp (V z)) ρ :=
    (integrable_const (Real.exp b)).mono' (Real.continuous_exp.comp_aestronglyMeasurable hVm)
      (hV.mono fun z hz ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_exp.mpr hz.2)
  exact isProbabilityMeasure_tilted hexp

end Helpers

/-! ### 2. Main Otto–Villani Theorems on `EuclideanTorus d` -/

section MainTheorems

/-- **Bobkov–Gentil–Ledoux Hopf–Lax bound**: if `ρ` satisfies `IsTorusLogSobolev ρ κ` with
`0 < κ`, then for every continuous `f : Dynamics.EuclideanTorus d → ℝ`,
`2 * κ * Real.log (∫ z, Real.exp (torusHopfLax f 1 z / (2 * κ)) ∂ρ) ≤ ∫ z, f z ∂ρ`. -/
theorem IsTorusLogSobolev.two_mul_log_integral_exp_torusHopfLax_le
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 < κ) {f : EuclideanTorus d → ℝ} (hf : Continuous f) :
    2 * κ * Real.log (∫ z, Real.exp (torusHopfLax f 1 z / (2 * κ)) ∂ρ) ≤ ∫ z, f z ∂ρ := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_range hf.norm).bddAbove
  let M : ℝ := max M₀ 0
  have hfM : ∀ z, |f z| ≤ M := fun z ↦ (hM₀ (mem_range_self z)).trans (le_max_left _ _)
  have : 0 ≤ M := le_max_right _ _
  have h_time : ∀ t₀ ∈ Ioo (0 : ℝ) 1,
      2 * κ * Real.log (∫ z, Real.exp (torusHopfLax f 1 z / (2 * κ)) ∂ρ) ≤
        (2 * κ / t₀) * Real.log
          (∫ z, Real.exp ((t₀ / (2 * κ)) * torusHopfLax f t₀ z) ∂ρ) := by
    intro t₀ ht₀
    have hunif := Metric.tendstoUniformlyOn_iff.mp
      (tendstoUniformlyOn_torusHopfLaxMollify (d := d) hf ht₀.1 1)
    have htend_at : ∀ t ∈ Icc t₀ 1, Tendsto (fun δ : ℝ ↦
        (2 * κ / t) * Real.log
          (∫ z, Real.exp ((t / (2 * κ)) * torusHopfLaxMollify f δ t (Quotient.out z)) ∂ρ))
        (𝓝[>] 0)
        (𝓝 ((2 * κ / t) * Real.log (∫ z, Real.exp ((t / (2 * κ)) * torusHopfLax f t z) ∂ρ))) :=
      fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le ht₀.1 ht.1
        have h_int_tend : Tendsto (fun δ : ℝ ↦
            ∫ z, Real.exp ((t / (2 * κ)) * torusHopfLaxMollify f δ t (Quotient.out z)) ∂ρ)
            (𝓝[>] 0) (𝓝 (∫ z, Real.exp ((t / (2 * κ)) * torusHopfLax f t z) ∂ρ)) := by
          refine tendsto_integral_filter_of_dominated_convergence
            (fun _ ↦ Real.exp ((1 / (2 * κ)) * M)) ?_ ?_ (integrable_const _) ?_
          · exact eventually_mem_nhdsWithin.mono fun δ _ ↦ (Real.continuous_exp.comp
              (continuous_const.mul (continuous_descend_torusHopfLaxMollify hf δ t)))
                |>.aestronglyMeasurable
          · refine eventually_mem_nhdsWithin.mono fun δ _ ↦ .of_forall fun z ↦ ?_
            rw [Real.norm_of_nonneg (Real.exp_pos _).le]
            refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
            rw [abs_mul, abs_of_pos (by positivity : 0 < t / (2 * κ))]
            exact mul_le_mul (div_le_div_of_nonneg_right ht.2 (by positivity))
              (abs_torusHopfLaxMollify_le hfM δ t (Quotient.out z)) (abs_nonneg _) (by positivity)
          · refine .of_forall fun z ↦ (Real.continuous_exp.tendsto _).comp
              (tendsto_const_nhds.mul (Metric.tendsto_nhds.mpr fun ε hε ↦ ?_))
            filter_upwards [hunif ε hε] with δ hδ
            have hmk : torusHopfLax f t (euclideanTorusMk d (Quotient.out z)) =
                torusHopfLax f t z := by
              rw [show euclideanTorusMk d (Quotient.out z) = z from Quotient.out_eq z]
            simpa [Function.uncurry_apply_pair, hmk, dist_comm] using
              hδ (t, Quotient.out z) ⟨ht, mem_univ _⟩
        have hZ_pos : 0 < ∫ z, Real.exp ((t / (2 * κ)) * torusHopfLax f t z) ∂ρ :=
          integral_exp_pos ((Real.continuous_exp.comp (continuous_const.mul
            (continuous_torusHopfLax_at hf ht_pos))).integrable_of_hasCompactSupport
              (.of_compactSpace _))
        exact ((Real.continuousAt_log hZ_pos.ne').tendsto.comp h_int_tend).const_mul (2 * κ / t)
    have h_ev : ∀ᶠ δ : ℝ in 𝓝[>] 0,
        (2 * κ / 1) * Real.log
            (∫ z, Real.exp ((1 / (2 * κ)) * torusHopfLaxMollify f δ 1 (Quotient.out z)) ∂ρ) ≤
          (2 * κ / t₀) * Real.log
            (∫ z, Real.exp ((t₀ / (2 * κ)) * torusHopfLaxMollify f δ t₀ (Quotient.out z)) ∂ρ) :=
      Filter.Eventually.mono (Ioo_mem_nhdsGT (half_pos ht₀.1)) fun δ hδ ↦ by
        simpa [div_one] using mollified_hopfLax_log_integral_le hLSI hκ hf hfM ht₀ hδ
    simpa [div_one, div_eq_inv_mul] using le_of_tendsto_of_tendsto
      (htend_at 1 ⟨ht₀.2.le, le_rfl⟩) (htend_at t₀ ⟨le_rfl, ht₀.2.le⟩) h_ev
  have hT_pos : 0 < min 1 (κ / (M + 1)) := by positivity
  have h_upper : ∀ᶠ t₀ in 𝓝[>] (0 : ℝ),
      2 * κ * Real.log (∫ z, Real.exp (torusHopfLax f 1 z / (2 * κ)) ∂ρ) ≤
        ∫ z, f z ∂ρ + (t₀ / κ) * M ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT hT_pos] with t₀ ⟨ht₀_pos, ht₀_T⟩
    have htime := h_time t₀ ⟨ht₀_pos, ht₀_T.trans_le (min_le_left _ _)⟩
    let s : ℝ := t₀ / (2 * κ)
    have hs_pos : 0 < s := by positivity
    have hsM : s * M ≤ 1 / 2 := by
      have h1 : t₀ * (M + 1) < κ :=
        (lt_div_iff₀ (by positivity : 0 < M + 1)).mp (ht₀_T.trans_le (min_le_right _ _))
      dsimp only [s]; rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) zero_lt_two]
      nlinarith
    have hexp_int : Integrable (fun z ↦ Real.exp (s * torusHopfLax f t₀ z)) ρ :=
      (Real.continuous_exp.comp (continuous_const.mul
        (continuous_torusHopfLax_at hf ht₀_pos))).integrable_of_hasCompactSupport
          (.of_compactSpace _)
    have hf_int : Integrable f ρ := hf.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hpt_le : ∀ z, Real.exp (s * torusHopfLax f t₀ z) ≤ 1 + s * f z + 2 * s ^ 2 * M ^ 2 :=
      fun z ↦ by
        have harg_abs : |s * torusHopfLax f t₀ z| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hs_pos]
          exact (mul_le_mul_of_nonneg_left (abs_torusHopfLax_le hfM ht₀_pos.le z) hs_pos.le).trans
            hsM
        have hexp1 := exp_sub_one_le_add_two_sq harg_abs
        have hsq_le : (s * torusHopfLax f t₀ z) ^ 2 ≤ s ^ 2 * M ^ 2 := by
          rw [mul_pow, ← sq_abs (torusHopfLax f t₀ z)]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (abs_torusHopfLax_le hfM ht₀_pos.le z) 2)
            (sq_nonneg s)
        have hsq_mul : s * torusHopfLax f t₀ z ≤ s * f z :=
          mul_le_mul_of_nonneg_left (torusHopfLax_le_self hf ht₀_pos z) hs_pos.le
        linarith
    have h_int1 : Integrable (fun z ↦ 1 + s * f z) ρ :=
      (integrable_const 1).add (hf_int.const_mul s)
    have hint_le : ∫ z, Real.exp (s * torusHopfLax f t₀ z) ∂ρ ≤
        1 + s * ∫ z, f z ∂ρ + 2 * s ^ 2 * M ^ 2 := by
      calc ∫ z, Real.exp (s * torusHopfLax f t₀ z) ∂ρ
          ≤ ∫ z, (1 + s * f z + 2 * s ^ 2 * M ^ 2) ∂ρ :=
            integral_mono hexp_int (h_int1.add (integrable_const _)) hpt_le
        _ = (∫ z, (1 + s * f z) ∂ρ) + ∫ _, (2 * s ^ 2 * M ^ 2) ∂ρ :=
            integral_add h_int1 (integrable_const _)
        _ = 1 + s * ∫ z, f z ∂ρ + 2 * s ^ 2 * M ^ 2 := by
            rw [integral_add (integrable_const 1) (hf_int.const_mul s), integral_const_mul]; simp
    have hlog_le : Real.log (∫ z, Real.exp (s * torusHopfLax f t₀ z) ∂ρ) ≤
        s * ∫ z, f z ∂ρ + 2 * s ^ 2 * M ^ 2 := by
      linarith [Real.log_le_sub_one_of_pos (integral_exp_pos hexp_int), hint_le]
    have hmul_log : s⁻¹ * Real.log (∫ z, Real.exp (s * torusHopfLax f t₀ z) ∂ρ) ≤
        ∫ z, f z ∂ρ + (t₀ / κ) * M ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hlog_le (inv_nonneg.mpr hs_pos.le)
      have heq : s⁻¹ * (s * ∫ z, f z ∂ρ + 2 * s ^ 2 * M ^ 2) =
          ∫ z, f z ∂ρ + (t₀ / κ) * M ^ 2 := by
        dsimp only [s]; field_simp [hκ.ne', ht₀_pos.ne']
      linarith
    have hs_inv : s⁻¹ = 2 * κ / t₀ := by dsimp only [s]; rw [inv_div]
    rw [hs_inv] at hmul_log
    exact htime.trans hmul_log
  have h_lim : Tendsto (fun t₀ : ℝ ↦ ∫ z, f z ∂ρ + (t₀ / κ) * M ^ 2)
      (𝓝[>] 0) (𝓝 (∫ z, f z ∂ρ)) := by
    have hc : Continuous fun t₀ : ℝ ↦ ∫ z, f z ∂ρ + (t₀ / κ) * M ^ 2 := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto h_lim h_upper

/-- **Otto–Villani quadratic transportation–entropy inequality on flat tori (`ℝ≥0` form)**:
if `ρ` is a Borel probability measure on `Dynamics.EuclideanTorus d` satisfying
`IsTorusLogSobolev ρ κ` (`κ : ℝ≥0`), then `ρ` satisfies Talagrand's `T₂(2 * κ)` inequality
`InformationTheory.HasQuadraticTransportEntropy ρ (2 * κ)`. -/
theorem IsTorusLogSobolev.hasQuadraticTransportEntropy_nnreal
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ≥0}
    (hLSI : IsTorusLogSobolev ρ κ) :
    InformationTheory.HasQuadraticTransportEntropy ρ (2 * κ) := by
  rw [InformationTheory.hasQuadraticTransportEntropy_iff]
  intro μ hμprob hkl
  have hc : Continuous fun z : EuclideanTorus d × EuclideanTorus d ↦ dist z.1 z.2 ^ 2 :=
    continuous_dist.pow 2
  have hcost_ne_top : TauCeti.transportCost
      (fun z : EuclideanTorus d × EuclideanTorus d ↦ ENNReal.ofReal (dist z.1 z.2 ^ 2)) μ ρ ≠ ⊤ :=
    TauCeti.transportCost_ne_top_of_continuous ⟨_, TauCeti.isCoupling_prod μ ρ⟩ hc
  have h_dual_toReal : ∀ B : ℝ,
      (∀ φ ψ : EuclideanTorus d → ℝ, Continuous φ → Continuous ψ →
        (∀ x y, φ x + ψ y ≤ dist x y ^ 2) → TauCeti.kantorovichDualValue μ ρ φ ψ ≤ B) →
      TauCeti.wassersteinEDist 2 μ ρ ^ 2 ≤ ENNReal.ofReal B := fun B hB ↦ by
    have hlub := (TauCeti.isLUB_kantorovichDualValue_continuous (μ := μ) (ν := ρ) hc
      fun _ ↦ sq_nonneg _).2 (by rintro r ⟨φ, ψ, hφ, hψ, hfeas, rfl⟩; exact hB φ ψ hφ hψ hfeas)
    rw [wassersteinEDist_two_sq_eq_transportCost, ← ENNReal.ofReal_toReal hcost_ne_top]
    exact ENNReal.ofReal_le_ofReal hlub
  rcases eq_or_ne κ 0 with rfl | hκ0
  · have hac : μ ≪ ρ := (InformationTheory.klDiv_ne_top_iff.mp hkl).1
    have hLSI0 : IsTorusLogSobolev ρ 0 := by simpa using hLSI
    have hW0 : TauCeti.wassersteinEDist 2 μ ρ ^ 2 ≤ ENNReal.ofReal 0 := by
      refine h_dual_toReal 0 fun φ ψ hφ hψ hfeas ↦ ?_
      have hφ_int : Integrable φ ρ := hφ.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hψ_int : Integrable ψ ρ := hψ.integrable_of_hasCompactSupport (.of_compactSpace _)
      rw [TauCeti.kantorovichDualValue_def, integral_eq_of_isTorusLogSobolev_zero hLSI0 hac hφ,
        ← integral_add hφ_int hψ_int]
      calc ∫ z, (φ z + ψ z) ∂ρ ≤ ∫ z, dist z z ^ 2 ∂ρ :=
            integral_mono (hφ_int.add hψ_int) (integrable_const 0 |>.congr (.of_forall fun z ↦ by
              simp)) fun z ↦ hfeas z z
        _ = 0 := by simp
    simpa using hW0
  · have hκ_pos : (0 : ℝ) < (κ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hκ0)
    have h_bound := h_dual_toReal (4 * (κ : ℝ) * (InformationTheory.klDiv μ ρ).toReal)
      fun φ ψ hφ hψ hfeas ↦ by
        let f : EuclideanTorus d → ℝ := fun y ↦ -(ψ y) / 2
        have hf : Continuous f := hψ.neg.div_const 2
        have h_hj := hLSI.two_mul_log_integral_exp_torusHopfLax_le hκ_pos hf
        have hq_cont : Continuous (torusHopfLax f 1) := continuous_torusHopfLax_at hf zero_lt_one
        have hu_int : Integrable (fun x ↦ torusHopfLax f 1 x / (2 * (κ : ℝ))) μ :=
          (hq_cont.div_const _).integrable_of_hasCompactSupport (.of_compactSpace _)
        have hexp_int :
            Integrable (fun z ↦ Real.exp (torusHopfLax f 1 z / (2 * (κ : ℝ)))) ρ :=
          (Real.continuous_exp.comp (hq_cont.div_const _)).integrable_of_hasCompactSupport
            (.of_compactSpace _)
        have hdv := (ENNReal.ofReal_le_iff_le_toReal hkl).mp
          (TauCeti.ofReal_integral_sub_log_integral_exp_le_klDiv hu_int hexp_int)
        have hdv_mul : ∫ x, torusHopfLax f 1 x ∂μ -
            2 * (κ : ℝ) * Real.log (∫ z, Real.exp (torusHopfLax f 1 z / (2 * (κ : ℝ))) ∂ρ) ≤
            2 * (κ : ℝ) * (InformationTheory.klDiv μ ρ).toReal := by
          have h1 := mul_le_mul_of_nonneg_left hdv (by positivity : 0 ≤ 2 * (κ : ℝ))
          rw [integral_div] at h1
          have h2 : 2 * (κ : ℝ) * ((∫ x, torusHopfLax f 1 x ∂μ) / (2 * (κ : ℝ)) -
              Real.log (∫ z, Real.exp (torusHopfLax f 1 z / (2 * (κ : ℝ))) ∂ρ)) =
              ∫ x, torusHopfLax f 1 x ∂μ -
                2 * (κ : ℝ) * Real.log (∫ z, Real.exp (torusHopfLax f 1 z / (2 * (κ : ℝ))) ∂ρ) := by
            field_simp [hκ_pos.ne']
          linarith
        have hφ_int : Integrable φ μ := hφ.integrable_of_hasCompactSupport (.of_compactSpace _)
        have hq_int : Integrable (torusHopfLax f 1) μ :=
          hq_cont.integrable_of_hasCompactSupport (.of_compactSpace _)
        have hφ_le_q : ∫ x, φ x / 2 ∂μ ≤ ∫ x, torusHopfLax f 1 x ∂μ :=
          integral_mono (hφ_int.div_const 2) hq_int
            fun x ↦ le_torusHopfLax_of_add_le_dist_sq hfeas x
        have hf_int : ∫ z, f z ∂ρ = -(∫ z, ψ z ∂ρ) / 2 := by
          dsimp only [f]; rw [integral_div, integral_neg]
        rw [TauCeti.kantorovichDualValue_def]; rw [integral_div] at hφ_le_q; linarith
    refine h_bound.trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hkl,
      show ENNReal.ofReal (4 * (κ : ℝ)) = 2 * ((2 * κ : ℝ≥0) : ℝ≥0∞) by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_mul zero_le_two]
        congr 1; push_cast; ring]

/-- **Otto–Villani quadratic transportation–entropy inequality on flat tori (real-parameter
`κ ≥ 0` form)**: if `IsTorusLogSobolev ρ κ` with `0 ≤ κ`, then
`InformationTheory.HasQuadraticTransportEntropy ρ (Real.toNNReal (2 * κ))`. -/
theorem IsTorusLogSobolev.hasQuadraticTransportEntropy
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 ≤ κ) :
    InformationTheory.HasQuadraticTransportEntropy ρ (Real.toNNReal (2 * κ)) := by
  let κ₀ : ℝ≥0 := ⟨κ, hκ⟩
  have hT := (show IsTorusLogSobolev ρ (κ₀ : ℝ) from hLSI).hasQuadraticTransportEntropy_nnreal
  have hcoef : 2 * κ₀ = Real.toNNReal (2 * κ) := by
    ext; rw [Real.coe_toNNReal _ (by linarith)]; push_cast [κ₀]; rfl
  rwa [hcoef] at hT

private lemma two_mul_coe_toNNReal_two_mul {κ : ℝ} (hκ : 0 ≤ κ) :
    (2 : ℝ≥0∞) * (Real.toNNReal (2 * κ) : ℝ≥0∞) = ENNReal.ofReal (4 * κ) := by
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
    Real.coe_toNNReal _ (by positivity)]
  congr 1; ring

/-- **Unconditional `W₂`–KL bound for positive torus LSI constant**: if `IsTorusLogSobolev ρ κ`
with `0 < κ`, then for every probability measure `μ` on `Dynamics.EuclideanTorus d` (including
when `klDiv μ ρ = ⊤`), `W₂(μ, ρ)² ≤ ENNReal.ofReal (4 * κ) * klDiv μ ρ`. -/
theorem IsTorusLogSobolev.wassersteinEDist_two_sq_le
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 < κ)
    (μ : Measure (EuclideanTorus d)) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 2 μ ρ ^ 2 ≤
      ENNReal.ofReal (4 * κ) * InformationTheory.klDiv μ ρ := by
  have hc_pos : 0 < Real.toNNReal (2 * κ) := Real.toNNReal_pos.mpr (by positivity)
  exact ((hLSI.hasQuadraticTransportEntropy hκ.le).wassersteinEDist_sq_le_of_pos
    hc_pos μ).trans_eq (by rw [two_mul_coe_toNNReal_two_mul hκ.le])

/-- **Finite-KL `W₂`–KL bound for nonnegative torus LSI constant**: if `IsTorusLogSobolev ρ κ`
with `0 ≤ κ` and `klDiv μ ρ ≠ ⊤`, then `W₂(μ, ρ)² ≤ ENNReal.ofReal (4 * κ) * klDiv μ ρ`. -/
theorem IsTorusLogSobolev.wassersteinEDist_two_sq_le_of_ne_top
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 ≤ κ)
    (μ : Measure (EuclideanTorus d)) [IsProbabilityMeasure μ]
    (hkl : InformationTheory.klDiv μ ρ ≠ ⊤) :
    TauCeti.wassersteinEDist 2 μ ρ ^ 2 ≤
      ENNReal.ofReal (4 * κ) * InformationTheory.klDiv μ ρ :=
  ((hLSI.hasQuadraticTransportEntropy hκ).wassersteinEDist_sq_le μ hkl).trans_eq
    (by rw [two_mul_coe_toNNReal_two_mul hκ])

/-- **Square-root `W₂`–KL bound for positive torus LSI constant**:
`W₂(μ, ρ) ≤ ENNReal.ofReal (2 * Real.sqrt κ) * klDiv μ ρ ^ (1 / 2 : ℝ)`. -/
theorem IsTorusLogSobolev.wassersteinEDist_two_le
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 < κ)
    (μ : Measure (EuclideanTorus d)) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 2 μ ρ ≤
      ENNReal.ofReal (2 * Real.sqrt κ) * InformationTheory.klDiv μ ρ ^ (1 / 2 : ℝ) :=
  rpow_le_of_sq_le_ofReal_mul hκ.le (hLSI.wassersteinEDist_two_sq_le hκ μ)

/-- **`T₁(2κ)` transfer from torus LSI**: if `IsTorusLogSobolev ρ κ` with `0 ≤ κ`, then `ρ`
satisfies Marton's `L¹` transportation–entropy inequality
`InformationTheory.HasTransportEntropy ρ (Real.toNNReal (2 * κ))`. -/
theorem IsTorusLogSobolev.hasTransportEntropy
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 ≤ κ) :
    InformationTheory.HasTransportEntropy ρ (Real.toNNReal (2 * κ)) :=
  (hLSI.hasQuadraticTransportEntropy hκ).hasTransportEntropy

/-- **Unconditional `W₁²`–KL bound for positive torus LSI constant**:
`W₁(μ, ρ)² ≤ ENNReal.ofReal (4 * κ) * klDiv μ ρ`. -/
theorem IsTorusLogSobolev.wassersteinEDist_one_sq_le
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 < κ)
    (μ : Measure (EuclideanTorus d)) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 1 μ ρ ^ 2 ≤
      ENNReal.ofReal (4 * κ) * InformationTheory.klDiv μ ρ :=
  (pow_le_pow_left' (TauCeti.wassersteinEDist_mono_exponent one_le_two μ ρ) 2).trans
    (hLSI.wassersteinEDist_two_sq_le hκ μ)

/-- **Finite-KL `W₁²`–KL bound for nonnegative torus LSI constant**:
if `0 ≤ κ` and `klDiv μ ρ ≠ ⊤`, then `W₁(μ, ρ)² ≤ ENNReal.ofReal (4 * κ) * klDiv μ ρ`. -/
theorem IsTorusLogSobolev.wassersteinEDist_one_sq_le_of_ne_top
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 ≤ κ)
    (μ : Measure (EuclideanTorus d)) [IsProbabilityMeasure μ]
    (hkl : InformationTheory.klDiv μ ρ ≠ ⊤) :
    TauCeti.wassersteinEDist 1 μ ρ ^ 2 ≤
      ENNReal.ofReal (4 * κ) * InformationTheory.klDiv μ ρ :=
  (pow_le_pow_left' (TauCeti.wassersteinEDist_mono_exponent one_le_two μ ρ) 2).trans
    (hLSI.wassersteinEDist_two_sq_le_of_ne_top hκ μ hkl)

/-- **Unconditional `W₁`–KL bound for positive torus LSI constant**:
`W₁(μ, ρ) ≤ ENNReal.ofReal (2 * Real.sqrt κ) * klDiv μ ρ ^ (1 / 2 : ℝ)`. -/
theorem IsTorusLogSobolev.wassersteinEDist_one_le
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 < κ)
    (μ : Measure (EuclideanTorus d)) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 1 μ ρ ≤
      ENNReal.ofReal (2 * Real.sqrt κ) * InformationTheory.klDiv μ ρ ^ (1 / 2 : ℝ) :=
  (TauCeti.wassersteinEDist_mono_exponent one_le_two μ ρ).trans
    (hLSI.wassersteinEDist_two_le hκ μ)

/-- **Finite-KL `W₁`–KL bound for nonnegative torus LSI constant**:
if `0 ≤ κ` and `klDiv μ ρ ≠ ⊤`, then
`W₁(μ, ρ) ≤ ENNReal.ofReal (2 * Real.sqrt κ) * klDiv μ ρ ^ (1 / 2 : ℝ)`. -/
theorem IsTorusLogSobolev.wassersteinEDist_one_le_of_ne_top
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 ≤ κ)
    (μ : Measure (EuclideanTorus d)) [IsProbabilityMeasure μ]
    (hkl : InformationTheory.klDiv μ ρ ≠ ⊤) :
    TauCeti.wassersteinEDist 1 μ ρ ≤
      ENNReal.ofReal (2 * Real.sqrt κ) * InformationTheory.klDiv μ ρ ^ (1 / 2 : ℝ) :=
  rpow_le_of_sq_le_ofReal_mul hκ (hLSI.wassersteinEDist_one_sq_le_of_ne_top hκ μ hkl)

/-- **Holley–Stroock Gibbs perturbation corollary for Otto–Villani**: if `ρ` satisfies
`IsTorusLogSobolev ρ κ` (`0 ≤ κ`) and `V : Dynamics.EuclideanTorus d → ℝ` satisfies
`∀ᵐ z ∂ρ, V z ∈ Set.Icc a b`, then `ρ.tilted V` satisfies
`HasQuadraticTransportEntropy (ρ.tilted V) (Real.toNNReal (2 * (Real.exp (b - a) * κ)))`. -/
theorem IsTorusLogSobolev.hasQuadraticTransportEntropy_tilted
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 ≤ κ) {V : EuclideanTorus d → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V ρ) (hV : ∀ᵐ z ∂ρ, V z ∈ Icc a b) :
    InformationTheory.HasQuadraticTransportEntropy (ρ.tilted V)
      (Real.toNNReal (2 * (Real.exp (b - a) * κ))) := by
  have hprob := isProbabilityMeasure_tilted_of_mem_Icc hVm hV
  exact (hLSI.tilted hκ hVm hV).hasQuadraticTransportEntropy
    (mul_nonneg (Real.exp_pos _).le hκ)

/-- **Unconditional Gibbs perturbation `W₂²`–KL bound for positive torus LSI constant**:
if `IsTorusLogSobolev ρ κ` with `0 < κ` and `∀ᵐ z ∂ρ, V z ∈ Set.Icc a b`, then for every
probability measure `μ` on `Dynamics.EuclideanTorus d`,
`W₂(μ, ρ.tilted V)² ≤ ENNReal.ofReal (4 * Real.exp (b - a) * κ) * klDiv μ (ρ.tilted V)`. -/
theorem IsTorusLogSobolev.wassersteinEDist_two_sq_le_tilted
    {ρ : Measure (EuclideanTorus d)} [IsProbabilityMeasure ρ] {κ : ℝ}
    (hLSI : IsTorusLogSobolev ρ κ) (hκ : 0 < κ) {V : EuclideanTorus d → ℝ} {a b : ℝ}
    (hVm : AEStronglyMeasurable V ρ) (hV : ∀ᵐ z ∂ρ, V z ∈ Icc a b)
    (μ : Measure (EuclideanTorus d)) [IsProbabilityMeasure μ] :
    TauCeti.wassersteinEDist 2 μ (ρ.tilted V) ^ 2 ≤
      ENNReal.ofReal (4 * Real.exp (b - a) * κ) * InformationTheory.klDiv μ (ρ.tilted V) := by
  have hprob := isProbabilityMeasure_tilted_of_mem_Icc hVm hV
  have h := (hLSI.tilted hκ.le hVm hV).wassersteinEDist_two_sq_le
    (mul_pos (Real.exp_pos _) hκ) μ
  simpa only [mul_assoc] using h

end MainTheorems

/-! ### 3. Concrete Non-Vacuity Witnesses and Boundary Separation -/

section Witnesses

/-- Every Dirac measure `Measure.dirac z₀` on `Dynamics.EuclideanTorus d` satisfies
`IsTorusLogSobolev (Measure.dirac z₀) 0`. -/
theorem isTorusLogSobolev_dirac_zero (d : ℕ) (z₀ : EuclideanTorus d) :
    IsTorusLogSobolev (Measure.dirac z₀) 0 := fun f _ ↦ by
  rw [Measure.entropy_def]
  simp

/-- Every Dirac measure `Measure.dirac z₀` on `Dynamics.EuclideanTorus d` satisfies
`IsTorusLogSobolev (Measure.dirac z₀) κ` for all `0 ≤ κ`. -/
theorem isTorusLogSobolev_dirac (d : ℕ) (z₀ : EuclideanTorus d) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsTorusLogSobolev (Measure.dirac z₀) κ :=
  (isTorusLogSobolev_dirac_zero d z₀).mono hκ

/-- Non-vacuity witness on `Dynamics.EuclideanTorus 1`: `Measure.dirac 0` satisfies
`InformationTheory.HasQuadraticTransportEntropy (Measure.dirac 0) 0` via Otto–Villani. -/
theorem hasQuadraticTransportEntropy_dirac_zero_euclideanTorus :
    InformationTheory.HasQuadraticTransportEntropy
      (Measure.dirac (0 : EuclideanTorus 1)) 0 := by
  have h : IsTorusLogSobolev (Measure.dirac (0 : EuclideanTorus 1)) ((0 : ℝ≥0) : ℝ) :=
    isTorusLogSobolev_dirac_zero 1 0
  simpa using h.hasQuadraticTransportEntropy_nnreal

/-- Dimension-`0` non-vacuity witness: `euclideanTorusHaar 0` satisfies
`InformationTheory.HasQuadraticTransportEntropy (euclideanTorusHaar 0) 0`. -/
theorem hasQuadraticTransportEntropy_euclideanTorusHaar_zero :
    InformationTheory.HasQuadraticTransportEntropy (euclideanTorusHaar 0) 0 := by
  have h : IsTorusLogSobolev (euclideanTorusHaar 0) ((0 : ℝ≥0) : ℝ) :=
    isTorusLogSobolev_euclideanTorusHaar_zero
  simpa using h.hasQuadraticTransportEntropy_nnreal

/-- In dimension `0`, every pair of probability measures `μ, ρ` on `Dynamics.EuclideanTorus 0`
satisfies `W₂(μ, ρ)² ≤ ENNReal.ofReal (4 * κ) * klDiv μ ρ` unconditionally for every real `κ`. -/
theorem wassersteinEDist_two_sq_le_of_subsingleton
    (μ ρ : Measure (EuclideanTorus 0)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]
    (κ : ℝ) :
    TauCeti.wassersteinEDist 2 μ ρ ^ 2 ≤
      ENNReal.ofReal (4 * κ) * InformationTheory.klDiv μ ρ := by
  have hμρ : μ = ρ := by
    ext s _
    exact Subsingleton.set_cases (p := fun t ↦ μ t = ρ t) (by simp) (by simp) s
  subst hμρ
  rw [TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist 2 μ]
  simp

/-- Boundary separation witness for Lean's `0 * ⊤ = 0` convention in `ℝ≥0∞`:
on `Dynamics.EuclideanTorus 1`, `Measure.dirac 0` satisfies `IsTorusLogSobolev (Measure.dirac 0) 0`,
yet there exists a probability measure `μ` with `klDiv μ (Measure.dirac 0) = ⊤` for which
`W₂(μ, Measure.dirac 0)² ≤ ENNReal.ofReal (4 * 0) * klDiv μ (Measure.dirac 0)` fails. -/
theorem not_wassersteinEDist_two_sq_le_dirac_zero :
    IsTorusLogSobolev (Measure.dirac (0 : EuclideanTorus 1)) 0 ∧
      ∃ μ : Measure (EuclideanTorus 1), IsProbabilityMeasure μ ∧
        ¬ (TauCeti.wassersteinEDist 2 μ (Measure.dirac 0) ^ 2 ≤
          ENNReal.ofReal (4 * 0) * InformationTheory.klDiv μ (Measure.dirac 0)) := by
  refine ⟨isTorusLogSobolev_dirac_zero 1 0, ?_⟩
  let y₀ : EuclideanTorus 1 :=
    euclideanTorusMk 1 (WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)))
  refine ⟨Measure.dirac y₀, inferInstance, ?_⟩
  have hdist : dist (0 : EuclideanTorus 1) y₀ = 1 / 2 := dist_zero_euclideanTorusMk_half_one
  have hne : y₀ ≠ 0 := by
    intro h0
    rw [h0, dist_self] at hdist
    norm_num at hdist
  have hnot_ac : ¬ Measure.dirac y₀ ≪ Measure.dirac (0 : EuclideanTorus 1) := by
    intro hac
    have h0 : Measure.dirac (0 : EuclideanTorus 1) {y₀} = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_singleton y₀)]
      simp [hne.symm]
    have hy : Measure.dirac y₀ {y₀} = 1 := by simp
    have hy0 := hac h0
    rw [hy] at hy0
    exact one_ne_zero hy0
  rw [InformationTheory.klDiv_of_not_ac hnot_ac, mul_zero, ENNReal.ofReal_zero, zero_mul,
    TauCeti.wassersteinEDist_dirac_dirac two_ne_zero, edist_dist, dist_comm, hdist]
  norm_num

end Witnesses

end PaperLib.ProbabilityTheory
