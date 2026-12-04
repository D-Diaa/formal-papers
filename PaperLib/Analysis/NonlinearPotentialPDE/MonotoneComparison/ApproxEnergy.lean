/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.CutoffEnergy

import PaperLib.Analysis.NonlinearPotentialPDE.RenormalizedMeasures
import PaperLib.MeasureTheory.Function.VitaliConvergence

/-!
# Density Measures, Renormalized Solutions, and Localized Cutoff Energy Bounds

This module provides the shared infrastructure and localized singular-support energy bound for
nonnegative $W_0^{1,p}(\Omega)$ approximating weak solutions of
$-\Delta_p v_n = \mu_{0,n} + s_n\,\mathrm{d}x$ on a bounded open set
$\Omega \subseteq \mathbb{R}^N$:

1. Density measures `TauCeti.PDE.densityMeasure` with `densityMeasure_def`, finiteness, Bochner
   integral evaluation, capacity-decomposition closure, and $W_0^{1,p}$ pairing identities.
2. Riesz–Scheffé–Fatou $L^p$ convergence, cutoff measure bounds, sublevel dominated convergence,
   and weak/strong inner-product pairing limits.
3. `TauCeti.PDE.exists_isSignedRenormalizedPLaplaceSol_of_w1p0`: lifting a nonnegative
   $W_0^{1,p}(\Omega)$ weak solution to a canonical `IsSignedRenormalizedPLaplaceSol`.
4. `TauCeti.PDE.eventually_cutoff_energy_le_approx`: localized truncation energy estimate near a
   smooth cutoff $\psi$.

## Main declarations

* `TauCeti.PDE.densityMeasure`, `TauCeti.PDE.densityMeasure_def`,
  `TauCeti.PDE.isFiniteMeasure_densityMeasure`, `TauCeti.PDE.integral_densityMeasure_eq`,
  `TauCeti.PDE.isSignedCapacityDecomp_add_density`, `TauCeti.PDE.pairing_of_hasDivergenceRepOn`.
* `TauCeti.PDE.tendsto_eLpNorm_zero_of_ae_and_limsup`,
  `TauCeti.PDE.integral_le_measure_diff_of_eq_zero_on_compact`,
  `TauCeti.PDE.tendsto_setIntegral_sublevel`,
  `TauCeti.PDE.tendsto_integral_smul_inner_of_weak`,
  `TauCeti.PDE.tendsto_integral_mul_inner_of_L1`.
* `TauCeti.PDE.exists_isSignedRenormalizedPLaplaceSol_of_w1p0`.
* `TauCeti.PDE.eventually_cutoff_energy_le_approx`.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE PaperLib.MeasureTheory

section ApproxEnergy

variable {N : ℕ}

/-! ### 1. Elementary Helpers, Density Measures, and Pairing Limits -/

private lemma integrable_norm_rpow_of_memLp {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} {r : ℝ} (hr : 0 < r) {v : α → E}
    (hv : MemLp v (ENNReal.ofReal r) μ) : Integrable (fun x ↦ ‖v x‖ ^ r) μ := by
  simpa [ENNReal.toReal_ofReal hr.le] using
    hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

private lemma conj_conj_eq {p : ℝ} (hp1 : 1 < p) : (p / (p - 1)) / (p / (p - 1) - 1) = p := by
  have : p - 1 ≠ 0 := sub_ne_zero.mpr hp1.ne'; field_simp; ring

private lemma integrable_mul_of_bound {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {a f : α → ℝ} {B : ℝ} (hB : 0 ≤ B) (ha : AEStronglyMeasurable a μ)
    (hb : ∀ x, |a x| ≤ B) (hf : Integrable f μ) : Integrable (fun x ↦ a x * f x) μ :=
  (hf.norm.const_mul B).mono' (ha.mul hf.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (hb x) le_rfl (abs_nonneg _) hB)

private lemma memLp_smul_of_bound {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {r : ℝ≥0∞} {a : α → ℝ} {v : α → E} {B : ℝ} (hB : 0 ≤ B)
    (ha : AEStronglyMeasurable a μ) (hv : MemLp v r μ) (hb : ∀ᵐ x ∂μ, |a x| ≤ B) :
    MemLp (fun x ↦ a x • v x) r μ :=
  (hv.const_smul B).mono (ha.smul hv.aestronglyMeasurable) (hb.mono fun _ hx ↦ by
    change ‖a _ • v _‖ ≤ ‖B • v _‖
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hB]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _))

private lemma eLpNorm_smul_toReal_le {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {μ : Measure α} {r : ℝ≥0∞} {a : α → ℝ} {v : α → E} {B : ℝ} (hB : 0 ≤ B)
    (hav : AEStronglyMeasurable (fun x ↦ a x • v x) μ) (hv : MemLp v r μ)
    (hb : ∀ x, |a x| ≤ B) :
    (eLpNorm (fun x ↦ a x • v x) r μ).toReal ≤ B * (eLpNorm v r μ).toReal := by
  have hle : eLpNorm (fun x ↦ a x • v x) r μ ≤ ENNReal.ofReal B * eLpNorm v r μ := by
    conv_rhs => rw [← Real.norm_of_nonneg hB, ofReal_norm, ← eLpNorm_const_smul]
    exact eLpNorm_mono hav fun x ↦ by
      change ‖a x • v x‖ ≤ ‖B • v x‖
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_of_nonneg hB]
      exact mul_le_mul_of_nonneg_right (hb x) (norm_nonneg _)
  have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv.eLpNorm_ne_top) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hB] at htr

private lemma mul_div_le_of_add_one {a c ε : ℝ} (ha : 0 ≤ a) (hc : 0 < c) (hε : 0 ≤ ε) :
    a * (ε / (c * (a + 1))) ≤ ε / c := by
  rw [show a * (ε / (c * (a + 1))) = ε * (a / (c * (a + 1))) by ring,
    show ε / c = ε * (1 / c) by ring]
  refine mul_le_mul_of_nonneg_left ?_ hε
  rw [div_le_div_iff₀ (by positivity) hc]; nlinarith

private lemma eLpNorm_le_of_integral_rpow {r C : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hv : MemLp v (ENNReal.ofReal r) (volume.restrict Ω))
    (hen : ∫ x in Ω, ‖v x‖ ^ r ∂volume ≤ C) :
    (eLpNorm v (ENNReal.ofReal r) (volume.restrict Ω)).toReal ≤ C ^ (1 / r) := by
  have hpow := Real.rpow_le_rpow (by positivity)
    (eLpNorm_toReal_rpow_eq_integral hr hv ▸ hen) (by positivity : 0 ≤ 1 / r)
  rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hr.ne', Real.rpow_one] at hpow

private lemma tendsto_rpow_div_self {p C D : ℝ} (hp1 : 1 < p) (hD : 0 ≤ D) :
    Tendsto (fun M : ℝ ↦ C * (M * D) ^ (1 / p) / M) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have heq : ∀ᶠ M : ℝ in atTop, C * (M * D) ^ (1 / p) / M =
      (C * D ^ (1 / p)) * M ^ (-(1 - 1 / p)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with M hM
    rw [Real.mul_rpow hM.le hD, Real.rpow_neg hM.le, Real.rpow_sub hM, Real.rpow_one]; field_simp
  refine Tendsto.congr' (heq.mono fun _ h ↦ h.symm) ?_
  have hexp : 0 < 1 - 1 / p := by have := (div_lt_one hp0).mpr hp1; linarith
  simpa using (tendsto_rpow_neg_atTop hexp).const_mul (C * D ^ (1 / p))

/-- Nonnegative Lebesgue density measure `(volume.withDensity (ENNReal.ofReal ∘ s)).restrict Ω`
supported on `Ω`. -/
@[expose] def densityMeasure (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (s : EuclideanSpace ℝ (Fin N) → ℝ) : Measure (EuclideanSpace ℝ (Fin N)) :=
  (volume.withDensity fun x ↦ ENNReal.ofReal (s x)).restrict Ω

/-- Definitional unfolding of `densityMeasure`. -/
theorem densityMeasure_def (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (s : EuclideanSpace ℝ (Fin N) → ℝ) :
    densityMeasure Ω s = (volume.withDensity fun x ↦ ENNReal.ofReal (s x)).restrict Ω := rfl

/-- Finiteness of `(densityMeasure Ω s).restrict Ω` when `s` is nonnegative and `IntegrableOn` `Ω`.
-/
lemma isFiniteMeasure_densityMeasure {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩm : MeasurableSet Ω) {s : EuclideanSpace ℝ (Fin N) → ℝ}
    (hs_nn : ∀ x, 0 ≤ s x) (hs_int : IntegrableOn s Ω volume) :
    IsFiniteMeasure ((densityMeasure Ω s).restrict Ω) := by
  rw [show (densityMeasure Ω s).restrict Ω = densityMeasure Ω s by
    simp only [densityMeasure, Measure.restrict_restrict hΩm, inter_self]]
  refine ⟨?_⟩
  simp only [densityMeasure, Measure.restrict_apply_univ, withDensity_apply _ hΩm]
  exact (ofReal_integral_eq_lintegral_ofReal hs_int
    (Eventually.of_forall hs_nn)).symm.trans_lt ENNReal.ofReal_lt_top

/-- Bochner integral against `densityMeasure Ω s` over `Ω` equals the weighted Lebesgue integral
`∫ x in Ω, s x * ψ x ∂volume`. -/
lemma integral_densityMeasure_eq {Ω : Set (EuclideanSpace ℝ (Fin N))}
    (hΩm : MeasurableSet Ω) {s ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hs_nn : ∀ x, 0 ≤ s x) (hs_int : IntegrableOn s Ω volume) :
    ∫ x in Ω, ψ x ∂(densityMeasure Ω s) = ∫ x in Ω, s x * ψ x ∂volume := by
  rw [show (densityMeasure Ω s).restrict Ω = densityMeasure Ω s by
    simp only [densityMeasure, Measure.restrict_restrict hΩm, inter_self]]
  dsimp only [densityMeasure]
  rw [restrict_withDensity hΩm, integral_withDensity_eq_integral_toReal_smul₀
    hs_int.aemeasurable.ennreal_ofReal (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [smul_eq_mul, ENNReal.toReal_ofReal (hs_nn x)])

/-- Adding a nonnegative integrable density `s` to a diffuse divergence-represented measure `μ₀`
yields a valid `IsSignedCapacityDecomp` with diffuse data `(μ₀ + densityMeasure Ω s, 0, 0, 0)`
and representation `(f + s, g)`. -/
lemma isSignedCapacityDecomp_add_density [NeZero N] {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin N))} {f s : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hμ₀_fin : IsFiniteMeasure (μ₀.restrict Ω)) (hμ₀_diff : IsPCapDiffuseOn p Ω μ₀)
    (hμ₀_rep : HasDivergenceRepOn p Ω μ₀ f g)
    (hs_nn : ∀ x, 0 ≤ s x) (hs_int : IntegrableOn s Ω volume) :
    IsSignedCapacityDecomp p Ω (μ₀ + densityMeasure Ω s) 0 0 0 (f + s) g := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rcases hasDivergenceRepOn_iff.mp hμ₀_rep with ⟨hf_int, hg_lp, hrep⟩
  have hνs_fin := isFiniteMeasure_densityMeasure hΩ.measurableSet hs_nn hs_int
  have hsum_fin : IsFiniteMeasure ((μ₀ + densityMeasure Ω s).restrict Ω) := by
    rw [Measure.restrict_add]; infer_instance
  refine isSignedCapacityDecomp_iff.mpr
    ⟨hsum_fin, by rw [Measure.restrict_zero]; infer_instance,
      by rw [Measure.restrict_zero]; infer_instance, by rw [Measure.restrict_zero]; infer_instance,
      isPCapDiffuseOn_add hμ₀_diff (isPCapDiffuseOn_restrict
        (isPCapDiffuseOn_withDensity (isPCapDiffuseOn_volume_of_isBounded hp1.le hΩb) _)),
      isPCapDiffuseOn_zero p Ω, isPCapConcentratedOn_zero hp0 Ω, isPCapConcentratedOn_zero hp0 Ω,
      by rw [Measure.restrict_zero]; exact Measure.MutuallySingular.zero_right,
      hf_int.add hs_int, hg_lp, fun φ hφ_cd hφ_cs hφ_ts ↦ ?_⟩
  obtain ⟨M, hM⟩ := hφ_cs.exists_bound_of_continuous hφ_cd.continuous
  have hφ_μ0 : IntegrableOn φ Ω μ₀ :=
    Integrable.of_bound hφ_cd.continuous.aestronglyMeasurable M (Eventually.of_forall hM)
  have hφ_νs : IntegrableOn φ Ω (densityMeasure Ω s) :=
    Integrable.of_bound hφ_cd.continuous.aestronglyMeasurable M (Eventually.of_forall hM)
  have hmul : ∀ {k : EuclideanSpace ℝ (Fin N) → ℝ}, IntegrableOn k Ω volume →
      IntegrableOn (fun x ↦ k x * φ x) Ω volume := fun hk ↦
    (hk.norm.const_mul (max M 0)).mono'
      (hk.aestronglyMeasurable.mul hφ_cd.continuous.aestronglyMeasurable.restrict)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right ((hM x).trans (le_max_left M 0)) (abs_nonneg _))
  rw [Measure.restrict_zero, integral_zero_measure, sub_zero, Measure.restrict_add,
    integral_add_measure hφ_μ0 hφ_νs, hrep φ hφ_cd hφ_cs hφ_ts,
    integral_densityMeasure_eq hΩ.measurableSet hs_nn hs_int]
  have hadd : ∫ x in Ω, (f + s) x * φ x ∂volume =
      (∫ x in Ω, f x * φ x ∂volume) + ∫ x in Ω, s x * φ x ∂volume := by
    simpa [Pi.add_apply, add_mul] using integral_add (hmul hf_int) (hmul hs_int)
  linarith

/-- Pairing identity `∫_Ω φ dμ₀ = ∫_Ω f φ dx + ∫_Ω ⟪gradPhi, g⟫ dx` for bounded
`HasWeakDirichletGrad` test functions against a diffuse divergence-represented measure `μ₀`. -/
lemma pairing_of_hasDivergenceRepOn {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {μ₀ : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ} {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hμ₀_fin : IsFiniteMeasure (μ₀.restrict Ω)) (hμ₀_diff : IsPCapDiffuseOn p Ω μ₀)
    (hμ₀_rep : HasDivergenceRepOn p Ω μ₀ f g)
    {φ : EuclideanSpace ℝ (Fin N) → ℝ}
    {gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hφ : HasWeakDirichletGrad p Ω φ gradPhi) {M : ℝ} (hM : 0 ≤ M) (hφ_b : ∀ x, |φ x| ≤ M) :
    ∫ x in Ω, φ x ∂μ₀ =
      (∫ x in Ω, f x * φ x ∂volume) + ∫ x in Ω, ⟪gradPhi x, g x⟫_ℝ ∂volume := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rcases hasDivergenceRepOn_iff.mp hμ₀_rep with ⟨hf, hg, hrep⟩
  have hdec : IsSignedCapacityDecomp p Ω μ₀ 0 0 0 f g :=
    isSignedCapacityDecomp_iff.mpr ⟨hμ₀_fin, by rw [Measure.restrict_zero]; infer_instance,
      by rw [Measure.restrict_zero]; infer_instance, by rw [Measure.restrict_zero]; infer_instance,
      hμ₀_diff, isPCapDiffuseOn_zero p Ω, isPCapConcentratedOn_zero hp0 Ω,
      isPCapConcentratedOn_zero hp0 Ω,
      by rw [Measure.restrict_zero]; exact Measure.MutuallySingular.zero_right,
      hf, hg, fun η h1 h2 h3 ↦ by simpa using hrep η h1 h2 h3⟩
  simpa using signedCapacityDecomp_pairing_of_hasWeakDirichletGrad hp1 hdec hφ hM hφ_b

/-- Riesz–Scheffé–Fatou lemma in `L^p(Ω)` (`1 < p`): a.e. convergence together with an asymptotic
upper bound on the `L^p` energies implies strong `L^p(Ω)` convergence. -/
lemma tendsto_eLpNorm_zero_of_ae_and_limsup {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hgSeq : ∀ n, MemLp (gSeq n) (ENNReal.ofReal p) (volume.restrict Ω))
    (hg : MemLp g (ENNReal.ofReal p) (volume.restrict Ω))
    (hae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ gSeq n x) atTop (𝓝 (g x)))
    (hlimsup : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ∫ x in Ω, ‖gSeq n x‖ ^ p ∂volume ≤ (∫ x in Ω, ‖g x‖ ^ p ∂volume) + ε) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h2p : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  let h : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    2 ^ (p - 1) * (‖gSeq n x‖ ^ p + ‖g x‖ ^ p) - ‖gSeq n x - g x‖ ^ p
  have hh_nn : ∀ n x, 0 ≤ h n x := fun n x ↦ by
    have hconv := (convexOn_rpow hp1.le).2 (norm_nonneg (gSeq n x)) (norm_nonneg (g x))
      (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hconv
    have h1 : ‖gSeq n x - g x‖ ^ p ≤ (‖gSeq n x‖ + ‖g x‖) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp0.le
    have h2 : (‖gSeq n x‖ + ‖g x‖) ^ p =
        2 ^ p * ((1 / 2 : ℝ) * ‖gSeq n x‖ + (1 / 2 : ℝ) * ‖g x‖) ^ p := by
      rw [← Real.mul_rpow zero_le_two (by positivity)]; congr 1; ring
    have h3 : 2 ^ p * ((1 / 2 : ℝ) * ‖gSeq n x‖ ^ p + (1 / 2 : ℝ) * ‖g x‖ ^ p) =
        2 ^ (p - 1) * (‖gSeq n x‖ ^ p + ‖g x‖ ^ p) := by
      rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
    dsimp only [h]; linarith [mul_le_mul_of_nonneg_left hconv (by positivity : (0 : ℝ) ≤ 2 ^ p)]
  have hg_int := integrable_norm_rpow_of_memLp hp0 hg
  have hgn_int := fun n ↦ integrable_norm_rpow_of_memLp hp0 (hgSeq n)
  have hdiff_lp : ∀ n, MemLp (fun x ↦ gSeq n x - g x) (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun n ↦ (hgSeq n).sub hg
  have hdiff_int := fun n ↦ integrable_norm_rpow_of_memLp hp0 (hdiff_lp n)
  have hh_int : ∀ n, Integrable (h n) (volume.restrict Ω) := fun n ↦
    (((hgn_int n).add hg_int).const_mul (2 ^ (p - 1))).sub (hdiff_int n)
  have hh_eq : ∀ n, ∫ x in Ω, h n x ∂volume =
      2 ^ (p - 1) * ((∫ x in Ω, ‖gSeq n x‖ ^ p ∂volume) + (∫ x in Ω, ‖g x‖ ^ p ∂volume)) -
      ∫ x in Ω, ‖gSeq n x - g x‖ ^ p ∂volume := fun n ↦ by
    dsimp only [h]
    have hadd : Integrable (fun x ↦ ‖gSeq n x‖ ^ p + ‖g x‖ ^ p) (volume.restrict Ω) :=
      (hgn_int n).add hg_int
    rw [integral_sub (hadd.const_mul _) (hdiff_int n), integral_const_mul,
      integral_add (hgn_int n) hg_int]
  have hh_ae : ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n ↦ h n x) atTop (𝓝 (2 ^ p * ‖g x‖ ^ p)) := by
    filter_upwards [hae] with x hx
    have hdp : Tendsto (fun n ↦ ‖gSeq n x - g x‖ ^ p) atTop (𝓝 0) := by
      simpa [Real.zero_rpow hp0.ne'] using
        ((hx.sub (tendsto_const_nhds (x := g x))).norm).rpow_const (p := p) (Or.inr hp0.le)
    rw [show 2 ^ p * ‖g x‖ ^ p = 2 ^ (p - 1) * (‖g x‖ ^ p + ‖g x‖ ^ p) - 0 by
      calc 2 ^ p * ‖g x‖ ^ p = (2 ^ (p - 1) * 2) * ‖g x‖ ^ p := by rw [h2p]
        _ = _ := by ring]
    exact (((hx.norm.rpow_const (Or.inr hp0.le)).add tendsto_const_nhds).const_mul _).sub hdp
  have hfatou : ENNReal.ofReal (2 ^ p * ∫ x in Ω, ‖g x‖ ^ p ∂volume) ≤
      liminf (fun n ↦ ENNReal.ofReal (∫ x in Ω, h n x ∂volume)) atTop := by
    rw [← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (hg_int.const_mul _)
      (Eventually.of_forall fun _ ↦ by positivity),
      lintegral_congr_ae (hh_ae.mono fun x hx ↦
        ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq).symm)]
    simp_rw [fun n ↦
      ofReal_integral_eq_lintegral_ofReal (hh_int n) (Eventually.of_forall (hh_nn n))]
    exact lintegral_liminf_le' fun n ↦ (hh_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hdiff_zero : Tendsto (fun n ↦ ∫ x in Ω, ‖gSeq n x - g x‖ ^ p ∂volume) atTop (𝓝 0) := by
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ eventually_atTop.mp ?_
    set δ : ℝ := ε / (2 ^ (p - 1) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hev_low : ∀ᶠ n in atTop,
        2 ^ p * (∫ x in Ω, ‖g x‖ ^ p ∂volume) - δ ≤ ∫ x in Ω, h n x ∂volume := by
      by_cases hle : 2 ^ p * (∫ x in Ω, ‖g x‖ ^ p ∂volume) ≤ δ
      · exact Eventually.of_forall fun n ↦ le_trans (by linarith) (integral_nonneg (hh_nn n))
      · push Not at hle
        have hpos_g : 0 < 2 ^ p * ∫ x in Ω, ‖g x‖ ^ p ∂volume := by linarith
        refine (eventually_lt_of_lt_liminf (lt_of_lt_of_le
          ((ENNReal.ofReal_lt_ofReal_iff hpos_g).mpr
            (show 2 ^ p * (∫ x in Ω, ‖g x‖ ^ p ∂volume) - δ <
              2 ^ p * (∫ x in Ω, ‖g x‖ ^ p ∂volume) by linarith))
          hfatou)).mono fun n hn ↦ ?_
        have hpos : 0 < ∫ x in Ω, h n x ∂volume := by
          by_contra hnp; push Not at hnp
          rw [ENNReal.ofReal_of_nonpos hnp] at hn; exact not_lt_zero hn
        exact ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hn).le
    filter_upwards [hev_low, hlimsup (δ / 2) (half_pos hδ)] with n hlow hup
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦ by positivity)]
    have ha := mul_le_mul_of_nonneg_left hup (by positivity : (0 : ℝ) ≤ 2 ^ (p - 1))
    have hb : 2 ^ (p - 1) * (2 * ∫ x in Ω, ‖g x‖ ^ p ∂volume) =
        2 ^ p * ∫ x in Ω, ‖g x‖ ^ p ∂volume := by rw [← mul_assoc, h2p]
    have hmul : (2 ^ (p - 1) + 1) * δ = ε := by dsimp only [δ]; field_simp
    have hpos2 : (0 : ℝ) < 2 ^ (p - 1) := by positivity
    nlinarith [hh_eq n]
  have htr : Tendsto (fun n ↦ (eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    have h1 := hdiff_zero.rpow_const (p := 1 / p) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at h1
    refine h1.congr fun n ↦ ?_
    rw [← eLpNorm_toReal_rpow_eq_integral hp0 (hdiff_lp n),
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
  simpa only [Function.comp_def, ENNReal.ofReal_zero] using
    (ENNReal.continuous_ofReal.continuousAt.tendsto.comp htr).congr
      fun n ↦ ENNReal.ofReal_toReal (hdiff_lp n).eLpNorm_ne_top

/-- Bounding `∫ x in Ω, f x ∂μ` by `(μ (Ω \ K)).toReal` when `0 ≤ f ≤ 1` and `f = 0` on a compact
set `K`. -/
lemma integral_le_measure_diff_of_eq_zero_on_compact
    {Ω K : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hK : IsCompact K)
    {μ : Measure (EuclideanSpace ℝ (Fin N))} (hfin_m : IsFiniteMeasure (μ.restrict Ω))
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf_cont : Continuous f)
    (hf_rng : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hf_K : ∀ x ∈ K, f x = 0) :
    ∫ x in Ω, f x ∂μ ≤ (μ (Ω \ K)).toReal := by
  have hdiff_m : MeasurableSet (Ω \ K) := hΩ.measurableSet.diff hK.isClosed.measurableSet
  have hfin : μ Ω < ⊤ := by
    have hlt := @measure_lt_top _ _ (μ.restrict Ω) hfin_m univ
    rwa [Measure.restrict_apply_univ] at hlt
  have h1_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin N) ↦ (1 : ℝ)) Ω μ :=
    integrableOn_const (hs := hfin.ne)
  have hf_int : IntegrableOn f Ω μ :=
    h1_int.mono' hf_cont.aestronglyMeasurable (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_rng x).1]; exact (hf_rng x).2)
  calc ∫ x in Ω, f x ∂μ
      ≤ ∫ x in Ω, (Ω \ K).indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
        setIntegral_mono_on hf_int (h1_int.indicator hdiff_m) hΩ.measurableSet fun x hxΩ ↦ by
          by_cases hxK : x ∈ K
          · have hnot : x ∉ Ω \ K := fun h ↦ h.2 hxK
            rw [hf_K x hxK, indicator_of_notMem hnot]
          · have hmem : x ∈ Ω \ K := ⟨hxΩ, hxK⟩
            rw [indicator_of_mem hmem]; exact (hf_rng x).2
    _ = (μ (Ω \ K)).toReal := by
        rw [setIntegral_indicator hdiff_m,
          inter_eq_right.mpr (show Ω \ K ⊆ Ω from fun _ h ↦ h.1),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real]

/-- Dominated convergence of `∫ x in {y ∈ Ω | -k < u y < k}, F x ∂μ` to `∫ x in Ω, F x ∂μ` as
`k → ∞` for any `μ.restrict Ω`-a.e. finite measurable `u`. -/
lemma tendsto_setIntegral_sublevel {μ : Measure (EuclideanSpace ℝ (Fin N))}
    {Ω : Set (EuclideanSpace ℝ (Fin N))} {u : EuclideanSpace ℝ (Fin N) → EReal}
    (hu_m : Measurable u) (hu_fin : ∀ᵐ x ∂(μ.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤)
    {F : EuclideanSpace ℝ (Fin N) → ℝ} (hF : Integrable F (μ.restrict Ω)) :
    Tendsto (fun k : ℝ ↦
        ∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}, F x ∂μ)
      atTop (𝓝 (∫ x in Ω, F x ∂μ)) := by
  have hsm : ∀ k : ℝ, MeasurableSet {y | ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)} := fun _ ↦
    (measurableSet_lt measurable_const hu_m).inter (measurableSet_lt hu_m measurable_const)
  simp_rw [fun k : ℝ ↦ show
      ∫ x in {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}, F x ∂μ =
      ∫ x in Ω, ({y | ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}).indicator F x ∂μ by
    rw [setIntegral_indicator (hsm k)]; rfl]
  refine tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖F x‖)
    (Eventually.of_forall fun k ↦ hF.aestronglyMeasurable.indicator (hsm k))
    (Eventually.of_forall fun k ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal)
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx, norm_zero]; exact norm_nonneg _) hF.norm ?_
  filter_upwards [hu_fin] with x ⟨hbot, htop⟩
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioi_mem_atTop |(u x).toReal|] with k (hk : |(u x).toReal| < k)
  refine (indicator_of_mem (show ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal) by
    rw [← EReal.coe_toReal htop hbot, EReal.coe_lt_coe_iff, EReal.coe_lt_coe_iff]
    exact abs_lt.mp hk) F).symm

/-- Passing to the limit `∫_Ω a_n ⟪F_n, G⟫ → ∫_Ω a ⟪F, G⟫` when `F_n ⇀ F` weakly in `L^r(Ω)`
and `a_n → a` a.e. with uniform `L^∞` bound. -/
lemma tendsto_integral_smul_inner_of_weak {r : ℝ} (hr1 : 1 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {FSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {F G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {aSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {a : EuclideanSpace ℝ (Fin N) → ℝ}
    {C B : ℝ} (hB : 0 ≤ B)
    (hFSeq : ∀ n, MemLp (FSeq n) (ENNReal.ofReal r) (volume.restrict Ω))
    (hFbdd : ∀ n, (eLpNorm (FSeq n) (ENNReal.ofReal r) (volume.restrict Ω)).toReal ≤ C)
    (hG : MemLp G (ENNReal.ofReal (r / (r - 1))) (volume.restrict Ω))
    (haSeq_m : ∀ n, AEStronglyMeasurable (aSeq n) (volume.restrict Ω))
    (ha_m : AEStronglyMeasurable a (volume.restrict Ω))
    (haSeq_b : ∀ n, ∀ᵐ x ∂(volume.restrict Ω), |aSeq n x| ≤ B)
    (ha_b : ∀ᵐ x ∂(volume.restrict Ω), |a x| ≤ B)
    (ha_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ aSeq n x) atTop (𝓝 (a x)))
    (hweak : ∀ {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
      MemLp Φ (ENNReal.ofReal (r / (r - 1))) (volume.restrict Ω) →
      Tendsto (fun n ↦ ∫ x in Ω, ⟪FSeq n x, Φ x⟫_ℝ ∂volume) atTop
        (𝓝 (∫ x in Ω, ⟪F x, Φ x⟫_ℝ ∂volume))) :
    Tendsto (fun n ↦ ∫ x in Ω, aSeq n x * ⟪FSeq n x, G x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, a x * ⟪F x, G x⟫_ℝ ∂volume)) := by
  have haG := memLp_smul_of_bound hB ha_m hG ha_b
  have hdiff_lp : ∀ n, MemLp (fun x ↦ (aSeq n x - a x) • G x)
      (ENNReal.ofReal (r / (r - 1))) (volume.restrict Ω) := fun n ↦
    memLp_smul_of_bound (by positivity : 0 ≤ 2 * B) ((haSeq_m n).sub ha_m) hG
      ((haSeq_b n).and ha_b |>.mono fun _ ⟨h1, h2⟩ ↦ (abs_sub _ _).trans (by linarith))
  have hdiff_eLp : Tendsto (fun n ↦ eLpNorm (fun x ↦ (aSeq n x - a x) • G x)
      (ENNReal.ofReal (r / (r - 1))) (volume.restrict Ω)) atTop (𝓝 0) :=
    tendsto_eLpNorm_smul_zero (a := fun n x ↦ aSeq n x - a x) (by positivity : 0 ≤ 2 * B) hG
      (fun n ↦ (haSeq_m n).sub ha_m)
      (fun n ↦ (haSeq_b n).and ha_b |>.mono fun _ ⟨h1, h2⟩ ↦ (abs_sub _ _).trans (by linarith))
      (ha_ae.mono fun x hx ↦ by simpa [sub_self] using hx.sub_const (a x))
  have hdiff_tr : Tendsto (fun n ↦ (eLpNorm (fun x ↦ (aSeq n x - a x) • G x)
      (ENNReal.ofReal (r / (r - 1))) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hdiff_eLp
  have hpart1 : Tendsto (fun n ↦
      ∫ x in Ω, ⟪FSeq n x, (aSeq n x - a x) • G x⟫_ℝ ∂volume) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ C * (eLpNorm (fun x ↦ (aSeq n x - a x) • G x)
        (ENNReal.ofReal (r / (r - 1))) (volume.restrict Ω)).toReal) (fun n ↦ ?_)
      (by simpa only [mul_zero] using hdiff_tr.const_mul C)
    rw [Real.norm_eq_abs]
    exact (abs_integral_inner_le_eLpNorm_mul hr1 (hFSeq n) (hdiff_lp n)).trans
      (mul_le_mul_of_nonneg_right (hFbdd n) ENNReal.toReal_nonneg)
  have hpart2 : Tendsto (fun n ↦ ∫ x in Ω, ⟪FSeq n x, a x • G x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, a x * ⟪F x, G x⟫_ℝ ∂volume)) := by
    convert hweak haG using 2
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only; rw [inner_smul_right]
  have hsum := hpart1.add hpart2; rw [zero_add] at hsum
  refine hsum.congr fun n ↦ ?_
  rw [← integral_add (integrable_inner_of_memLp hr1 (hFSeq n) (hdiff_lp n))
    (integrable_inner_of_memLp hr1 (hFSeq n) haG)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by
    dsimp only; rw [inner_smul_right, inner_smul_right]; ring)

/-- Passing to the limit `∫_Ω a_n ⟪J_n, G⟫ → ∫_Ω a ⟪J, G⟫` when `J_n → J` strongly in `L^1(Ω)`,
`G ∈ L^∞(Ω)`, and `a_n → a` a.e. with uniform `L^∞` bound. -/
lemma tendsto_integral_mul_inner_of_L1 {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {JSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {J G : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {aSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ} {a : EuclideanSpace ℝ (Fin N) → ℝ}
    {B G_b : ℝ} (hB : 0 ≤ B)
    (hJ : Integrable J (volume.restrict Ω))
    (hJSeq_l1 : Tendsto (fun n ↦ eLpNorm (fun x ↦ JSeq n x - J x) 1 (volume.restrict Ω))
      atTop (𝓝 0))
    (hJSeq_asm : ∀ n, AEStronglyMeasurable (JSeq n) (volume.restrict Ω))
    (hG_asm : AEStronglyMeasurable G (volume.restrict Ω)) (hG_b : ∀ x, ‖G x‖ ≤ G_b)
    (haSeq_m : ∀ n, AEStronglyMeasurable (aSeq n) (volume.restrict Ω))
    (haSeq_b : ∀ n x, |aSeq n x| ≤ B)
    (ha_ae : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ aSeq n x) atTop (𝓝 (a x))) :
    Tendsto (fun n ↦ ∫ x in Ω, aSeq n x * ⟪JSeq n x, G x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, a x * ⟪J x, G x⟫_ℝ ∂volume)) := by
  have hbd : ∀ {c : ℝ} {v w : EuclideanSpace ℝ (Fin N)},
      |c| ≤ B → ‖w‖ ≤ G_b → ‖c * ⟪v, w⟫_ℝ‖ ≤ (B * G_b) * ‖v‖ := fun {c v w} hc hw ↦ by
    rw [Real.norm_eq_abs, abs_mul]
    calc |c| * |⟪v, w⟫_ℝ| ≤ B * (‖v‖ * ‖w‖) :=
          mul_le_mul hc (abs_real_inner_le_norm v w) (abs_nonneg _) hB
      _ ≤ B * (‖v‖ * G_b) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw (norm_nonneg _)) hB
      _ = (B * G_b) * ‖v‖ := by ring
  have hpart2 : Tendsto (fun n ↦ ∫ x in Ω, aSeq n x * ⟪J x, G x⟫_ℝ ∂volume) atTop
      (𝓝 (∫ x in Ω, a x * ⟪J x, G x⟫_ℝ ∂volume)) :=
    tendsto_integral_of_dominated_convergence (fun x ↦ (B * G_b) * ‖J x‖)
      (fun n ↦ (haSeq_m n).mul (hJ.aestronglyMeasurable.inner hG_asm)) (hJ.norm.const_mul _)
      (fun n ↦ Eventually.of_forall fun x ↦ hbd (haSeq_b n x) (hG_b x))
      (ha_ae.mono fun _ hx ↦ hx.mul_const _)
  have htr : Tendsto (fun n ↦ (eLpNorm (fun x ↦ JSeq n x - J x) 1 (volume.restrict Ω)).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hJSeq_l1
  have hlt := hJSeq_l1.eventually (Iio_mem_nhds ENNReal.zero_lt_top)
  have hint_fn : ∀ {n} {K : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
      Integrable K (volume.restrict Ω) →
      Integrable (fun x ↦ aSeq n x * ⟪K x, G x⟫_ℝ) (volume.restrict Ω) := fun {n K} hK ↦
    (hK.norm.const_mul (B * G_b)).mono' ((haSeq_m n).mul (hK.aestronglyMeasurable.inner hG_asm))
      (Eventually.of_forall fun x ↦ hbd (haSeq_b n x) (hG_b x))
  have hpart1 : Tendsto (fun n ↦ ∫ x in Ω, aSeq n x * ⟪JSeq n x - J x, G x⟫_ℝ ∂volume)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using htr.const_mul (B * G_b))
    filter_upwards [hlt] with n hn
    have hd : Integrable (fun x ↦ JSeq n x - J x) (volume.restrict Ω) :=
      memLp_one_iff_integrable.mp (memLp_iff.mpr hn)
    calc ‖∫ x in Ω, aSeq n x * ⟪JSeq n x - J x, G x⟫_ℝ ∂volume‖
        ≤ ∫ x in Ω, (B * G_b) * ‖JSeq n x - J x‖ ∂volume :=
          (norm_integral_le_integral_norm _).trans (integral_mono (hint_fn hd).norm
            (hd.norm.const_mul _) fun x ↦ hbd (haSeq_b n x) (hG_b x))
      _ = (B * G_b) * (eLpNorm (fun x ↦ JSeq n x - J x) 1 (volume.restrict Ω)).toReal := by
          rw [integral_const_mul, eLpNorm_one_eq_lintegral_eNorm,
            integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _)
              hd.norm.aestronglyMeasurable]
          · congr 2; exact lintegral_congr fun x ↦ ofReal_norm _
          · exact (hJSeq_asm n).sub hJ.aestronglyMeasurable
  have hsum := hpart1.add hpart2; rw [zero_add] at hsum
  refine hsum.congr' (hlt.mono fun n hn ↦ ?_)
  have hd : Integrable (fun x ↦ JSeq n x - J x) (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp (memLp_iff.mpr hn)
  rw [← integral_add (hint_fn hd) (hint_fn hJ)]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; rw [inner_sub_left]; ring)

/-! ### 2. `IsSignedRenormalizedPLaplaceSol` from Nonnegative $W_0^{1,p}$ Weak Solutions -/

private lemma exists_nonneg_hasWeakDirichletGrad_of_w1p0 [NeZero N] {p : ℝ} (hp1 : 1 < p)
    [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)}
    (hv_mem : v ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))
    (hv_nn : 0 ≤ᵐ[volume.restrict Ω] W1p.value v) :
    ∃ w : EuclideanSpace ℝ (Fin N) → ℝ, Measurable w ∧ (∀ x, 0 ≤ w x) ∧
      w =ᵐ[volume.restrict Ω] (W1p.value v : EuclideanSpace ℝ (Fin N) → ℝ) ∧
      HasWeakDirichletGrad p Ω w
        (Ω.indicator (W1p.gradient v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))) := by
  obtain ⟨w₀, hw₀_m, hw₀_ae, hw₀_hw⟩ :=
    exists_hasWeakDirichletGrad_of_w1p0 hp1 hΩ hΩb ⟨v, hv_mem⟩
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ max (w₀ x - 0) 0
  have hw_ae_w₀ : w =ᵐ[volume.restrict Ω] w₀ := by
    filter_upwards [hw₀_ae, hv_nn] with x hx1 hx2
    simp only [w, sub_zero, max_eq_left (show 0 ≤ w₀ x by simpa [hx1] using hx2)]
  have hw_hw0 := hw₀_hw.posPartAbove hp1 hΩ hΩb le_rfl
  refine ⟨w, (hw₀_m.sub measurable_const).max measurable_const, fun _ ↦ le_max_right _ _,
    hw_ae_w₀.trans hw₀_ae, hw_hw0.congr_grad hp1 hΩ ?_⟩
  filter_upwards [(ae_eq_of_ae_eq hp1 hΩ hΩb hw_hw0 hw₀_hw hw_ae_w₀).1,
    ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
  simpa only [indicator_of_mem hxΩ] using hx

/-- Lifting a nonnegative $W_0^{1,p}(\Omega)$ weak solution of
$-\Delta_p v = \mu_0 + s\,\mathrm{d}x$ to a nonnegative Borel representative `w` and a canonical
`IsSignedRenormalizedPLaplaceSol`. -/
lemma exists_isSignedRenormalizedPLaplaceSol_of_w1p0 [NeZero N] {p : ℝ} (hp1 : 1 < p)
    (hpN : p ≤ (N : ℝ)) [Fact (1 ≤ ENNReal.ofReal p)]
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {v : W1p volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p)}
    (hv_mem : v ∈ w1p0Submodule volume ⟨Ω, hΩ⟩ (ENNReal.ofReal p))
    (hv_nn : 0 ≤ᵐ[volume.restrict Ω] W1p.value v)
    {μ₀ : Measure (EuclideanSpace ℝ (Fin N))} {f s : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hμ₀_fin : IsFiniteMeasure (μ₀.restrict Ω)) (hμ₀_diff : IsPCapDiffuseOn p Ω μ₀)
    (hμ₀_rep : HasDivergenceRepOn p Ω μ₀ f g)
    (hs_nn : ∀ x, 0 ≤ s x) (hs_int : IntegrableOn s Ω volume)
    (hv_eq : ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient v x), gradPhi x⟫_ℝ ∂volume =
        (∫ x in Ω, φ x ∂μ₀) + ∫ x in Ω, s x * φ x ∂volume) :
    ∃ (w : EuclideanSpace ℝ (Fin N) → ℝ)
      (hu : IsSignedRenormalizedPLaplaceSol p Ω (μ₀ + densityMeasure Ω s) 0 0 0 (f + s) g
        (fun x ↦ (w x : EReal))),
      Measurable w ∧ (∀ x, 0 ≤ w x) ∧
      w =ᵐ[volume.restrict Ω] (W1p.value v : EuclideanSpace ℝ (Fin N) → ℝ) ∧
      renormGradU hu =ᵐ[volume.restrict Ω]
        Ω.indicator (W1p.gradient v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  obtain ⟨w, hw_m, hw_nn, hw_ae, hw_hw⟩ :=
    exists_nonneg_hasWeakDirichletGrad_of_w1p0 hp1 hΩ hΩb hv_mem hv_nn
  set gw : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator (W1p.gradient v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
  set μ : Measure (EuclideanSpace ℝ (Fin N)) := μ₀ + densityMeasure Ω s
  have hdec := isSignedCapacityDecomp_add_density hp1 hΩ hΩb hμ₀_fin hμ₀_diff hμ₀_rep hs_nn hs_int
  have hμ_fin : IsFiniteMeasure (μ.restrict Ω) := (isSignedCapacityDecomp_iff.mp hdec).1
  have hμ_diff : IsPCapDiffuseOn p Ω μ := (isSignedCapacityDecomp_iff.mp hdec).2.2.2.2.1
  have hνs_fin := isFiniteMeasure_densityMeasure hΩ.measurableSet hs_nn hs_int
  have hv_eq_μ : ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      ∫ x in Ω, ⟪pLaplaceVec p (gw x), gradPhi x⟫_ℝ ∂volume = ∫ x in Ω, φ x ∂μ := by
    intro φ gradPhi hφ ⟨M, hM⟩
    have h1 : ∫ x in Ω, ⟪pLaplaceVec p (gw x), gradPhi x⟫_ℝ ∂volume =
        ∫ x in Ω, ⟪pLaplaceVec p (W1p.gradient v x), gradPhi x⟫_ℝ ∂volume :=
      setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ by simp [gw, indicator_of_mem hxΩ]
    rcases hasWeakDirichletGrad_iff.mp hφ with ⟨_, _, _, _, φs, hφs_c, _, _, hφs_ae⟩
    have hνs_diff : IsPCapDiffuseOn p Ω (densityMeasure Ω s) :=
      isPCapDiffuseOn_restrict
        (isPCapDiffuseOn_withDensity (isPCapDiffuseOn_volume_of_isBounded hp1.le hΩb) _)
    have hφ_int : ∀ ν, IsFiniteMeasure (ν.restrict Ω) → IsPCapDiffuseOn p Ω ν →
        IntegrableOn φ Ω ν := fun ν hνf hνd ↦ Integrable.of_bound
      (aestronglyMeasurable_of_tendsto_ae atTop
        (fun j ↦ (hφs_c j).1.continuous.aestronglyMeasurable) (hφs_ae ν hνf hνd)) M
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM x)
    rw [h1, hv_eq φ gradPhi hφ ⟨M, hM⟩, ← integral_densityMeasure_eq hΩ.measurableSet hs_nn hs_int,
      Measure.restrict_add, integral_add_measure (hφ_int μ₀ hμ₀_fin hμ₀_diff)
        (hφ_int _ hνs_fin hνs_diff)]
  let u : EuclideanSpace ℝ (Fin N) → EReal := fun x ↦ (w x : EReal)
  let gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun k ↦ Ω.indicator fun x ↦ if -k ≤ w x ∧ w x ≤ k then gw x else 0
  have hgt_hw : ∀ k : ℝ, 0 < k →
      HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) (gradTrunc k) := fun k hk ↦ by
    rw [show (fun x ↦ symmTruncEReal k (u x)) = fun x ↦ symmTrunc k (w x) from
      funext fun x ↦ symmTruncEReal_coe k (w x)]
    exact hw_hw.comp_symmTrunc hp1 hΩ hΩb hk.le
  have hgt_ae : ∀ k : ℝ, 0 < k → gradTrunc k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal) then gw x else 0 := fun k _ ↦ by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
    simp only [gradTrunc, indicator_of_mem hxΩ, u, EReal.coe_le_coe_iff]
  have hgt_ae_strict : ∀ k : ℝ, 0 < k → gradTrunc k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal) then gw x else 0 := fun k _ ↦ by
    filter_upwards [ae_restrict_mem hΩ.measurableSet,
      gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad hp1 hΩ hΩb hw_hw k,
      gradient_ae_eq_zero_on_level_set_of_hasWeakDirichletGrad hp1 hΩ hΩb hw_hw (-k)]
      with x hxΩ h1 h2
    simp only [gradTrunc, indicator_of_mem hxΩ, u, EReal.coe_lt_coe_iff]
    by_cases hlt : -k < w x ∧ w x < k
    · simp only [hlt, hlt.1.le, hlt.2.le, and_self, ↓reduceIte]
    · simp only [hlt, ↓reduceIte]
      split_ifs with hle
      · rcases eq_or_lt_of_le hle.1 with hmk | hmk
        · exact h2 hmk.symm
        · rcases eq_or_lt_of_le hle.2 with hk' | hk'
          · exact h1 hk'
          · exact absurd ⟨hmk, hk'⟩ hlt
      · rfl
  let D : RenormLimit p Ω μ 0 :=
    { u := u, gradU := gw, gradTrunc := gradTrunc
      meas_u := (EReal.continuous_coe_iff.mpr continuous_id).measurable.comp hw_m
      zero_compl_u := fun x hx ↦ by
        simp only [u, (hasWeakDirichletGrad_iff.mp hw_hw).1 x hx, EReal.coe_zero]
      ae_finite_u := Eventually.of_forall fun _ ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩
      aestronglyMeasurable_gradU := (hasWeakDirichletGrad_iff.mp hw_hw).2.2.1.aestronglyMeasurable
      hasWeakDirichletGrad_trunc := hgt_hw, gradTrunc_ae := hgt_ae
      gradTrunc_ae_strict := hgt_ae_strict, finite_μ₀Pos := hμ_fin
      finite_μ₀Neg := by rw [Measure.restrict_zero]; infer_instance
      diffuse_μ₀Pos := hμ_diff, diffuse_μ₀Neg := isPCapDiffuseOn_zero p Ω
      renorm_compact := fun {R} hR {h} hh_cd hh_zero {φ gradPhi} hφ {Mφ} hMφ hφ_b ↦ by
        obtain ⟨Mh0, hMh0⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
          hh_cd.continuous.continuousOn
        obtain ⟨Dh0, hDh0⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
          (hh_cd.continuous_deriv le_rfl).continuousOn
        set Mh := max Mh0 0; set Dh := max Dh0 0
        have hh_b : ∀ t, |h t| ≤ Mh := fun t ↦ by
          by_cases ht : |t| ≤ R
          · exact (show |h t| ≤ Mh0 by simpa [Real.norm_eq_abs] using hMh0 t (abs_le.mp ht)).trans
              (le_max_left _ _)
          · rw [hh_zero t (le_of_not_ge ht), abs_zero]; exact le_max_right _ _
        have hh_db : ∀ t, |deriv h t| ≤ Dh := fun t ↦ by
          by_cases ht : |t| ≤ R
          · exact (show |deriv h t| ≤ Dh0 by
              simpa [Real.norm_eq_abs] using hDh0 t (abs_le.mp ht)).trans (le_max_left _ _)
          · push Not at ht
            have hev : h =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
              filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
              exact hh_zero s (le_of_lt hs)
            rw [hev.deriv_eq, deriv_const, abs_zero]; exact le_max_right _ _
        have htest_hw := hasWeakDirichletGrad_mul_comp_contDiff hp1 hΩ hΩb (hgt_hw R hR) hφ hh_cd
          (le_max_right _ _) (le_max_right _ _) hMφ hh_b hh_db hφ_b
        have heq := hv_eq_μ _ _ htest_hw ⟨Mh * Mφ, fun x ↦ by
          rw [abs_mul]; exact mul_le_mul (hh_b _) (hφ_b x) (abs_nonneg _) (le_max_right _ _)⟩
        rw [Measure.restrict_zero, integral_zero_measure, sub_zero, ← heq]
        have hgt_lp := (hasWeakDirichletGrad_iff.mp (hgt_hw R hR)).2.2.1
        have hq1 : 1 < p / (p - 1) := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
        have hi := integrable_inner_of_memLp hq1 (memLp_pLaplaceVec_of_memLp hp1 hgt_lp)
          (by rw [conj_conj_eq hp1]; exact (hasWeakDirichletGrad_iff.mp hφ).2.2.1)
        have hTr_m := (continuous_symmTruncEReal hR.le).measurable.comp
          ((EReal.continuous_coe_iff.mpr continuous_id).measurable.comp hw_m)
        have ht1_int : Integrable (fun x ↦ h (symmTruncEReal R (u x)) *
            ⟪pLaplaceVec p (gradTrunc R x), gradPhi x⟫_ℝ) (volume.restrict Ω) :=
          (hi.norm.const_mul Mh).mono'
            ((hh_cd.continuous.measurable.comp hTr_m).aestronglyMeasurable.mul
              hi.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact mul_le_mul_of_nonneg_right (hh_b _) (abs_nonneg _))
        have hg_int := integrable_norm_rpow_of_memLp hp0 hgt_lp
        have ht2_int : Integrable (fun x ↦ deriv h (symmTruncEReal R (u x)) * φ x *
            ‖gradTrunc R x‖ ^ p) (volume.restrict Ω) :=
          (hg_int.const_mul (Dh * Mφ)).mono'
            ((((hh_cd.continuous_deriv le_rfl).measurable.comp hTr_m).aestronglyMeasurable.mul
              (hasWeakDirichletGrad_iff.mp hφ).2.1.aestronglyMeasurable).mul
              hg_int.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul (hh_db _) (hφ_b x) (abs_nonneg _) (le_max_right _ _))
                (Real.rpow_nonneg (norm_nonneg _) p))
        rw [← integral_add ht1_int ht2_int]
        refine integral_congr_ae ?_
        filter_upwards [hgt_ae_strict R hR, ae_restrict_mem hΩ.measurableSet] with x hgt hxΩ
        simp only [indicator_of_mem hxΩ, inner_add_right, inner_smul_right]
        by_cases hxR : ((-R : ℝ) : EReal) < u x ∧ u x < (R : EReal)
        · rw [show gradTrunc R x = gw x by simp only [hgt, hxR, and_self, ↓reduceIte],
            inner_pLaplaceVec_self hp1 (gw x)]; ring
        · have hge : R ≤ w x := by
            by_contra hlt; push Not at hlt
            exact hxR ⟨EReal.coe_lt_coe_iff.mpr (by linarith [hw_nn x]),
              EReal.coe_lt_coe_iff.mpr hlt⟩
          have hzh : h (symmTruncEReal R (u x)) = 0 := hh_zero _ (by
            rw [symmTruncEReal_coe, symmTrunc_def, min_eq_left hge, max_eq_right (by linarith),
              abs_of_pos hR])
          rw [show gradTrunc R x = 0 by simp only [hgt, hxR, ↓reduceIte], hzh, pLaplaceVec_zero,
            inner_zero_right, norm_zero, Real.zero_rpow hp0.ne']; ring }
  have hlamN_zero : ∀ k : ℝ, 0 < k → lamNeg hp1 hΩ hΩb D k = 0 := fun k hk ↦ by
    have h0 := lamNeg_compl_eq_zero hp1 hΩ hΩb D hk
    rw [show {x | x ∈ Ω ∧ D.u x = ((-k : ℝ) : EReal)}ᶜ = univ by
      ext x; simp only [mem_compl_iff, mem_ofPred_eq, mem_univ, iff_true]
      rintro ⟨_, heq⟩
      exact (EReal.coe_lt_coe_iff.mpr (by linarith [hw_nn x]) :
        ((-k : ℝ) : EReal) < (w x : EReal)).ne' heq] at h0
    exact Measure.measure_univ_eq_zero.mp h0
  have hlamN_narrow : TendstoNarrowOn Ω atTop (lamNeg hp1 hΩ hΩb D) 0 :=
    tendstoNarrowOn_iff.mpr fun _ _ _ ↦ tendsto_const_nhds.congr'
      (eventually_atTop.mpr ⟨1, fun k hk ↦ by dsimp only; rw [hlamN_zero k (by linarith)]⟩)
  have hlamP_mass_zero : Tendsto (fun k : ℝ ↦ (lamPos hp1 hΩ hΩb D k Ω).toReal) atTop (𝓝 0) := by
    obtain ⟨Cst, hCst_pos, hCst_b⟩ := exists_deriv_rampPos_bound
    have hle : ∀ k : ℝ, 0 < k → (lamPos hp1 hΩ hΩb D k Ω).toReal ≤
        ∫ x in Ω, ({y | k ≤ w y}).indicator (fun _ ↦ (1 : ℝ)) x ∂μ := fun k hk ↦ by
      have hk2 : 0 < k / 2 := half_pos hk; have hrp := rampPos_props hk2
      let φk : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ rampPos (k / 2) (symmTruncEReal k (u x))
      let gφk : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
        Ω.indicator fun x ↦ deriv (rampPos (k / 2)) (symmTruncEReal k (u x)) • gradTrunc k x
      have hφk_hw : HasWeakDirichletGrad p Ω φk gφk :=
        (hgt_hw k hk).comp_contDiff_zero hp1 hΩ hrp.1 (hrp.2.2.1 0 hk2.le)
          (by positivity : 0 ≤ Cst / (k / 2))
          fun t ↦ by rw [abs_of_nonneg (hCst_b hk2 t).1]; exact (hCst_b hk2 t).2.1
      have hφk_b : ∀ x, |φk x| ≤ 1 := fun x ↦ by
        rw [abs_of_nonneg (hrp.2.1 _).1]; exact (hrp.2.1 _).2
      have hfull := hv_eq_μ φk gφk hφk_hw ⟨1, hφk_b⟩
      have hren := renormLimit_eq hp1 hΩ hΩb D hk hφk_hw zero_le_one hφk_b
      simp only [hlamN_zero k hk, Measure.restrict_zero, integral_zero_measure, add_zero,
        sub_zero] at hren
      set Sk : Set (EuclideanSpace ℝ (Fin N)) :=
        {y | y ∈ Ω ∧ ((-k : ℝ) : EReal) < u y ∧ u y < (k : EReal)}
      have hSk_m : MeasurableSet Sk := hΩ.measurableSet.inter
        ((measurableSet_lt measurable_const D.meas_u).inter
          (measurableSet_lt D.meas_u measurable_const))
      have hgrad_eq : ∫ x in Sk, ⟪pLaplaceVec p (gw x), gφk x⟫_ℝ ∂volume =
          ∫ x in Ω, ⟪pLaplaceVec p (gw x), gφk x⟫_ℝ ∂volume := by
        rw [← inter_eq_right.mpr (show Sk ⊆ Ω from fun _ h ↦ h.1), ← setIntegral_indicator hSk_m]
        refine integral_congr_ae ?_
        filter_upwards [hgt_ae_strict k hk, ae_restrict_mem hΩ.measurableSet] with x hgt hxΩ
        by_cases hxSk : x ∈ Sk
        · rw [indicator_of_mem hxSk]
        · have hnot : ¬(((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal)) := fun h ↦ hxSk ⟨hxΩ, h⟩
          rw [indicator_of_notMem hxSk]
          simp only [gφk, indicator_of_mem hxΩ, hgt, hnot, ↓reduceIte, smul_zero, inner_zero_right]
      have hlamP_eval : ∫ x in Ω, φk x ∂(lamPos hp1 hΩ hΩb D k) =
          (lamPos hp1 hΩ hΩb D k Ω).toReal := by
        have heq : ∫ x in Ω, φk x ∂(lamPos hp1 hΩ hΩb D k) =
            ∫ x in Ω, (1 : ℝ) ∂(lamPos hp1 hΩ hΩb D k) :=
          integral_congr_ae ((ae_restrict_of_ae (ae_iff.mpr
            (lamPos_compl_eq_zero hp1 hΩ hΩb D hk))).mono fun x ⟨_, hux⟩ ↦ by
              dsimp only [φk]
              change u x = (k : EReal) at hux
              rw [hux, symmTruncEReal_coe, symmTrunc_def, min_eq_left le_rfl,
                max_eq_right (by linarith), hrp.2.2.2.1 k (by linarith)])
        simpa only [setIntegral_const, smul_eq_mul, mul_one, Measure.real] using heq
      have hφk_int : IntegrableOn φk Ω μ := Integrable.of_bound
        (hrp.1.continuous.measurable.comp
          ((continuous_symmTruncEReal hk.le).measurable.comp D.meas_u)).aestronglyMeasurable 1
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hφk_b x)
      have hdiff_eq : (∫ x in Ω, φk x ∂μ) - (∫ x in Sk, φk x ∂μ) =
          ∫ x in Ω, ({y | k ≤ w y}).indicator φk x ∂μ := by
        rw [← inter_eq_right.mpr (show Sk ⊆ Ω from fun _ h ↦ h.1), ← setIntegral_indicator hSk_m,
          ← integral_sub hφk_int (hφk_int.indicator hSk_m)]
        refine setIntegral_congr_fun hΩ.measurableSet fun x hxΩ ↦ ?_
        by_cases hkw : k ≤ w x
        · rw [indicator_of_notMem
              (fun h : x ∈ Sk ↦ not_lt_of_ge hkw (EReal.coe_lt_coe_iff.mp h.2.2)),
            sub_zero, indicator_of_mem hkw]
        · push Not at hkw
          rw [indicator_of_mem (show x ∈ Sk from ⟨hxΩ, EReal.coe_lt_coe_iff.mpr
              (by linarith [hw_nn x]), EReal.coe_lt_coe_iff.mpr hkw⟩),
            sub_self, indicator_of_notMem (not_le_of_gt hkw)]
      rw [show (lamPos hp1 hΩ hΩb D k Ω).toReal =
        ∫ x in Ω, ({y | k ≤ w y}).indicator φk x ∂μ by linarith]
      refine setIntegral_mono_on (hφk_int.indicator (measurableSet_le measurable_const hw_m))
        ((integrable_const (1 : ℝ)).indicator (measurableSet_le measurable_const hw_m))
        hΩ.measurableSet fun x _ ↦ ?_
      by_cases hkw : k ≤ w x
      · rw [indicator_of_mem hkw, indicator_of_mem hkw]; exact (hrp.2.1 _).2
      · rw [indicator_of_notMem hkw, indicator_of_notMem hkw]
    have htend : Tendsto (fun k : ℝ ↦
        ∫ x in Ω, ({y | k ≤ w y}).indicator (fun _ ↦ (1 : ℝ)) x ∂μ) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ x in Ω, (0 : ℝ) ∂μ by simp]
      refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (Eventually.of_forall fun _ ↦
          aestronglyMeasurable_const.indicator (measurableSet_le measurable_const hw_m))
        (Eventually.of_forall fun k ↦ Eventually.of_forall fun x ↦ by
          by_cases h : k ≤ w x <;> simp [h]) (integrable_const 1)
        (Eventually.of_forall fun x ↦ tendsto_const_nhds.congr' (by
          filter_upwards [Ioi_mem_atTop (w x)] with k (hk : w x < k)
          exact (indicator_of_notMem (not_le_of_gt hk) _).symm))
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (eventually_atTop.mpr ⟨1, fun k hk ↦ hle k (by linarith)⟩) htend
  have hlamP_narrow : TendstoNarrowOn Ω atTop (lamPos hp1 hΩ hΩb D) 0 := by
    refine tendstoNarrowOn_iff.mpr fun ψ hψc ⟨B0, hB0⟩ ↦ ?_
    set B := max B0 0; have hψ_b : ∀ x, |ψ x| ≤ B := fun x ↦ (hB0 x).trans (le_max_left _ _)
    rw [Measure.restrict_zero, integral_zero_measure]
    refine squeeze_zero_norm' ?_ (by simpa using hlamP_mass_zero.const_mul B)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with k hk
    have : IsFiniteMeasure ((lamPos hp1 hΩ hΩb D k).restrict Ω) :=
      isFiniteMeasure_lamPos hp1 hΩ hΩb D hk
    have hψ_int : Integrable ψ ((lamPos hp1 hΩ hΩb D k).restrict Ω) :=
      (integrable_const B).mono' hψc.aestronglyMeasurable
        (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_b x)
    calc ‖∫ x in Ω, ψ x ∂(lamPos hp1 hΩ hΩb D k)‖
        ≤ ∫ x in Ω, B ∂(lamPos hp1 hΩ hΩb D k) :=
          (norm_integral_le_integral_norm _).trans (integral_mono hψ_int.norm (integrable_const B)
            fun x ↦ by rw [Real.norm_eq_abs]; exact hψ_b x)
      _ = B * (lamPos hp1 hΩ hΩb D k Ω).toReal := by simp [Measure.real, mul_comm]
  have hflux_r : ∀ r : ℝ, 1 < r → r < (N : ℝ) / ((N : ℝ) - 1) →
      MemLp (fun x ↦ pLaplaceVec p (gw x)) (ENNReal.ofReal r) (volume.restrict Ω) :=
    fun r _ hrN ↦ by
      have hNq : (N : ℝ) / ((N : ℝ) - 1) ≤ p / (p - 1) := by
        rw [div_le_div_iff₀ (sub_pos.mpr (hp1.trans_le hpN)) (sub_pos.mpr hp1)]; nlinarith
      exact (memLp_pLaplaceVec_of_memLp hp1 (hasWeakDirichletGrad_iff.mp hw_hw).2.2.1).mono_exponent
        (ENNReal.ofReal_le_ofReal (hrN.le.trans hNq))
  have hu : IsSignedRenormalizedPLaplaceSol p Ω (μ₀ + densityMeasure Ω s) 0 0 0 (f + s) g
      (fun x ↦ (w x : EReal)) :=
    ⟨D.meas_u, hdec, D.zero_compl_u, D.ae_finite_u, gw, gradTrunc,
      lamPos hp1 hΩ hΩb D, lamNeg hp1 hΩ hΩb D, D.aestronglyMeasurable_gradU,
      fun k hk ↦ ⟨hgt_hw k hk, hgt_ae k hk⟩, hflux_r,
      fun _ hk ↦ ⟨isFiniteMeasure_lamPos hp1 hΩ hΩb D hk,
        isFiniteMeasure_lamNeg hp1 hΩ hΩb D hk, isPCapDiffuseOn_lamPos hp1 hΩ hΩb D hk,
        isPCapDiffuseOn_lamNeg hp1 hΩ hΩb D hk, lamPos_compl_eq_zero hp1 hΩ hΩb D hk,
        lamNeg_compl_eq_zero hp1 hΩ hΩb D hk⟩,
      hlamP_narrow, hlamN_narrow, fun _ hk _ _ hφ ⟨M0, hM0⟩ ↦
        renormLimit_eq hp1 hΩ hΩb D hk hφ (le_max_right M0 0)
          fun x ↦ (hM0 x).trans (le_max_left M0 0)⟩
  refine ⟨w, hu, hw_m, hw_nn, hw_ae, renormGradU_ae_eq_of_trunc hu fun k hk ↦ ?_⟩
  exact (renormGradTrunc_ae_eq_of_hasWeakDirichletGrad hp1 hΩ hΩb hu hk (hgt_hw k hk)).trans
    (hgt_ae k hk)

/-! ### 3. Localized Cutoff Energy Bound -/

/-- Localized truncation energy bound near a smooth cutoff `ψ` for approximating nonnegative
$W_0^{1,p}(\Omega)$ weak solutions. -/
lemma eventually_cutoff_energy_le_approx {p : ℝ} (hp1 : 1 < p)
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀Seq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq sSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {w : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    (hw_m : ∀ n, Measurable (w n)) (hw_nn : ∀ n x, 0 ≤ w n x)
    (hμ₀_fin : ∀ n, IsFiniteMeasure ((μ₀Seq n).restrict Ω))
    (hμ₀_diff : ∀ n, IsPCapDiffuseOn p Ω (μ₀Seq n))
    (hμ₀_rep : ∀ n, HasDivergenceRepOn p Ω (μ₀Seq n) (fSeq n) (gSeq n))
    (hs_nn : ∀ n x, 0 ≤ sSeq n x)
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀Seq n + densityMeasure Ω (sSeq n)) 0 0 0
      (fSeq n + sSeq n) (gSeq n) (fun x ↦ (w n x : EReal)))
    (hv_eq : ∀ n, ∀ (φ : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradPhi : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)),
      HasWeakDirichletGrad p Ω φ gradPhi → (∃ M : ℝ, ∀ x, |φ x| ≤ M) →
      ∫ x in Ω, ⟪pLaplaceVec p (renormGradU (huSeq n) x), gradPhi x⟫_ℝ ∂volume =
        (∫ x in Ω, φ x ∂(μ₀Seq n)) + ∫ x in Ω, sSeq n x * φ x ∂volume)
    {M_data : ℝ} (hM_nn : 0 ≤ M_data)
    (hEn : ∀ n {m : ℝ}, 0 < m →
      ∫ x in Ω, ‖renormGradTrunc (huSeq n) m x‖ ^ p ∂volume ≤ m * (3 * M_data))
    (L : GradConvLimit p Ω (fun n ↦ μ₀Seq n + densityMeasure Ω (sSeq n)) (fun _ ↦ 0)
      (fun _ ↦ 0) (fun _ ↦ 0) (fun n ↦ fSeq n + sSeq n) gSeq (fun n x ↦ (w n x : EReal))
      huSeq M_data)
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hf_int : IntegrableOn f Ω volume)
    (hg_lp : MemLp g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω))
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ, Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_cs : HasCompactSupport ψ) (hψ_ts : tsupport ψ ⊆ Ω)
    (hψ_rng : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hψ_grad : (∫ x in Ω, ‖gradient ψ x‖ ^ p ∂volume) <
      (ε / (12 * (k * ((k * (3 * M_data)) ^ ((p - 1) / p) +
        ((eLpNorm g (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)).toReal + 1)) + 1))) ^ p)
    (hψ_f : (∫ x in Ω, |f x| * ψ x ∂volume) < ε / (12 * (k + 1)))
    (hψ_g : (∫ x in Ω, ‖g x‖ ^ (p / (p - 1)) * ψ x ∂volume) <
      (ε / (12 * ((k * (3 * M_data)) ^ (1 / p) + 1))) ^ (p / (p - 1))) :
    ∀ᶠ n in atTop, ∫ x in Ω, ψ x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p ∂volume ≤ ε := by
  have : IsFiniteMeasure (volume.restrict Ω) :=
    ⟨by simpa [Measure.restrict_apply_univ] using hΩb.measure_lt_top⟩
  have hp0 : 0 < p := zero_lt_one.trans hp1; set q := p / (p - 1)
  have hq1 : 1 < q := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  have hq0 : 0 < q := zero_lt_one.trans hq1
  set Ek := (k * (3 * M_data)) ^ (1 / p); set Jk := (k * (3 * M_data)) ^ ((p - 1) / p)
  set Gb := (eLpNorm g (ENNReal.ofReal q) (volume.restrict Ω)).toReal + 1
  obtain ⟨_, Gψ, _, hGψ, _, hψ_g_b⟩ := exists_val_and_grad_bound_of_hasCompactSupport hψ_cd hψ_cs
  have hψ_b : ∀ x, |ψ x| ≤ 1 := fun x ↦ by rw [abs_of_nonneg (hψ_rng x).1]; exact (hψ_rng x).2
  have hψ_hw := hasWeakDirichletGrad_of_contDiff_one hp1 hψ_cd hψ_cs hψ_ts
  have hψg_lp := (hasWeakDirichletGrad_iff.mp hψ_hw).2.2.1
  have hψg_norm : (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
      ε / (12 * (k * (Jk + Gb) + 1)) := by
    have h1 := eLpNorm_le_of_integral_rpow hp0 hψg_lp hψ_grad.le
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one] at h1
  have hψg_q := memLp_smul_of_bound zero_le_one hψ_cd.continuous.aestronglyMeasurable hg_lp
    (Eventually.of_forall hψ_b)
  have hψ_g_norm : (eLpNorm (fun x ↦ ψ x • g x) (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤
      ε / (12 * (Ek + 1)) := by
    have hle : ∫ x in Ω, ‖ψ x • g x‖ ^ q ∂volume ≤ ∫ x in Ω, ‖g x‖ ^ q * ψ x ∂volume := by
      refine integral_mono (integrable_norm_rpow_of_memLp hq0 hψg_q)
        ((integrable_norm_rpow_of_memLp hq0 hg_lp).mono'
          ((integrable_norm_rpow_of_memLp hq0 hg_lp).aestronglyMeasurable.mul
            hψ_cd.continuous.aestronglyMeasurable) (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity),
              abs_of_nonneg (hψ_rng x).1]
            exact mul_le_of_le_one_right (by positivity) (hψ_rng x).2)) fun x ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hψ_rng x).1,
        Real.mul_rpow (hψ_rng x).1 (norm_nonneg _), mul_comm]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_self_of_le_one (hψ_rng x).1 (hψ_rng x).2 hq1.le) (by positivity)
    have h1 := eLpNorm_le_of_integral_rpow hq0 hψg_q (hle.trans hψ_g.le)
    rwa [← Real.rpow_mul (by positivity), mul_one_div_cancel hq0.ne', Real.rpow_one] at h1
  have hg_sub_conv : Tendsto (fun n ↦ (eLpNorm (fun x ↦ gSeq (L.φ n) x - g x)
      (ENNReal.ofReal q) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hg_conv.comp L.strictMono_φ.tendsto_atTop)
  have hev_g_diff : ∀ᶠ n in atTop,
      (eLpNorm (fun x ↦ gSeq (L.φ n) x - g x) (ENNReal.ofReal q) (volume.restrict Ω)).toReal ≤
        ε / (6 * (Ek + 1)) :=
    (hg_sub_conv.eventually (Iio_mem_nhds (by positivity))).mono fun _ h ↦ h.le
  have hev_g_bdd := (eventually_eLpNorm_le_add_of_tendsto hq1.le zero_lt_one
    (fun n ↦ (hasDivergenceRepOn_iff.mp (hμ₀_rep (L.φ n))).2.1) hg_lp
    (hg_conv.comp L.strictMono_φ.tendsto_atTop)).mono fun _ h ↦ h.1
  have hf_lim : Tendsto (fun n ↦ ∫ x in Ω, fSeq (L.φ n) x *
        ((k - symmTruncEReal k ((w (L.φ n) x : ℝ) : EReal)) * ψ x) ∂volume) atTop
      (𝓝 (∫ x in Ω, f x * ((k - L.tLim k x) * ψ x) ∂volume)) :=
    tendsto_integral_mul_of_weakL1_ae
      (fun n ↦ (hasDivergenceRepOn_iff.mp (hμ₀_rep (L.φ n))).1) hf_int
      (fun η hηm hηb ↦ (hf_weak η hηm hηb).comp L.strictMono_φ.tendsto_atTop)
      (fun n ↦ ((continuous_const.sub ((continuous_symmTruncEReal hk.le).comp
        (EReal.continuous_coe_iff.mpr continuous_id))).measurable.comp
        (hw_m (L.φ n))).aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
      ((measurable_const.sub (L.meas_tLim k hk)).aestronglyMeasurable.mul
        hψ_cd.continuous.aestronglyMeasurable) (by positivity : 0 ≤ 2 * k)
      (fun n ↦ Eventually.of_forall fun x ↦ by
        rw [abs_mul, abs_of_nonneg (hψ_rng x).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hψ_rng x).2).trans
          ((abs_sub _ _).trans (by
            rw [abs_of_pos hk]
            linarith [abs_symmTruncEReal_le hk.le (w (L.φ n) x : EReal)])))
      (Eventually.of_forall fun x ↦ by
        rw [abs_mul, abs_of_nonneg (hψ_rng x).1]
        exact (mul_le_of_le_one_right (abs_nonneg _) (hψ_rng x).2).trans
          ((abs_sub _ _).trans (by rw [abs_of_pos hk]; linarith [L.abs_tLim_le hk x])))
      (L.ae_tendsto_uLim.and (L.tLim_ae k hk) |>.mono fun x ⟨hxu, hxt⟩ ↦ by
        rw [hxt]; exact (tendsto_const_nhds.sub
          ((continuous_symmTruncEReal hk.le).continuousAt.tendsto.comp hxu)).mul_const (ψ x))
  have hev_f : ∀ᶠ n in atTop,
      |∫ x in Ω, fSeq (L.φ n) x *
        ((k - symmTruncEReal k ((w (L.φ n) x : ℝ) : EReal)) * ψ x) ∂volume| ≤ ε / 4 := by
    have hmul_int : Integrable (fun x ↦ |f x| * ψ x) (volume.restrict Ω) :=
      hf_int.norm.mono' (hf_int.norm.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_abs, abs_of_nonneg (hψ_rng x).1]
          exact mul_le_of_le_one_right (abs_nonneg _) (hψ_rng x).2)
    have hpt : ∀ x, ‖f x * ((k - L.tLim k x) * ψ x)‖ ≤ 2 * k * (|f x| * ψ x) := fun x ↦ by
      have hsub : |k - L.tLim k x| ≤ 2 * k :=
        (abs_sub _ _).trans (by rw [abs_of_pos hk]; linarith [L.abs_tLim_le hk x])
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (hψ_rng x).1]
      calc |f x| * (|k - L.tLim k x| * ψ x) ≤ |f x| * (2 * k * ψ x) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsub (hψ_rng x).1) (abs_nonneg _)
        _ = 2 * k * (|f x| * ψ x) := by ring
    have hfi := (hmul_int.const_mul (2 * k)).mono' (hf_int.aestronglyMeasurable.mul
      ((measurable_const.sub (L.meas_tLim k hk)).aestronglyMeasurable.mul
        hψ_cd.continuous.aestronglyMeasurable)) (Eventually.of_forall hpt)
    have hbd : |∫ x in Ω, f x * ((k - L.tLim k x) * ψ x) ∂volume| ≤
        2 * k * ∫ x in Ω, |f x| * ψ x ∂volume := by
      rw [← Real.norm_eq_abs, ← integral_const_mul]
      exact (norm_integral_le_integral_norm _).trans
        (integral_mono hfi.norm (hmul_int.const_mul _) hpt)
    have hlt : |∫ x in Ω, f x * ((k - L.tLim k x) * ψ x) ∂volume| < ε / 4 := by
      have h1 := mul_div_le_of_add_one hk.le (show (0 : ℝ) < 12 by norm_num) hε.le
      linarith [hbd.trans_lt (mul_lt_mul_of_pos_left hψ_f (by positivity))]
    exact (hf_lim.abs.eventually (Iio_mem_nhds hlt)).mono fun _ h ↦ h.le
  filter_upwards [hev_g_diff, hev_g_bdd, hev_f] with n hgd hgb hfb
  set m := L.φ n; have htr_hw := hasWeakDirichletGrad_renormGradTrunc (huSeq m) hk
  have hφ_hw0 := (hψ_hw.smul' hp1 hΩ k).sub hp1 hΩ
    (htr_hw.mul_contDiff_bounded hp1 hΩ hψ_cd zero_le_one hGψ hψ_b hψ_g_b)
  let φ : EuclideanSpace ℝ (Fin N) → ℝ :=
    fun x ↦ (k - symmTruncEReal k ((w m x : ℝ) : EReal)) * ψ x
  let gφ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    Ω.indicator fun x ↦ (k - symmTruncEReal k ((w m x : ℝ) : EReal)) • gradient ψ x -
      ψ x • renormGradTrunc (huSeq m) k x
  rw [show k • ψ - (fun x ↦ symmTruncEReal k ((w m x : ℝ) : EReal) * ψ x) = φ from
    funext fun _ ↦ by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, φ]; ring] at hφ_hw0
  have hφ_hw : HasWeakDirichletGrad p Ω φ gφ := hφ_hw0.congr_grad hp1 hΩ (by
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
    simp only [Pi.sub_apply, Pi.smul_apply, indicator_of_mem hxΩ, sub_smul]; abel)
  have htr_rng : ∀ x, 0 ≤ k - symmTruncEReal k ((w m x : ℝ) : EReal) ∧
      k - symmTruncEReal k ((w m x : ℝ) : EReal) ≤ k := fun x ↦ by
    rw [symmTruncEReal_coe, symmTrunc_def]
    exact ⟨by linarith [max_le (by linarith : -k ≤ k) (min_le_left k (w m x))],
      by linarith [(le_min hk.le (hw_nn m x)).trans (le_max_right (-k) _)]⟩
  have hφ_b : ∀ x, |φ x| ≤ k := fun x ↦ by
    dsimp only [φ]; rw [abs_mul, abs_of_nonneg (htr_rng x).1, abs_of_nonneg (hψ_rng x).1]
    exact (mul_le_of_le_one_right (htr_rng x).1 (hψ_rng x).2).trans (htr_rng x).2
  have heq_pde := hv_eq m φ gφ hφ_hw ⟨k, hφ_b⟩
  have hs_nn_int : 0 ≤ ∫ x in Ω, sSeq m x * φ x ∂volume :=
    integral_nonneg fun x ↦ mul_nonneg (hs_nn m x) (mul_nonneg (htr_rng x).1 (hψ_rng x).1)
  have hμ₀_pair := pairing_of_hasDivergenceRepOn hp1 (hμ₀_fin m) (hμ₀_diff m) (hμ₀_rep m)
    hφ_hw hk.le hφ_b
  have hgt_lp := (hasWeakDirichletGrad_iff.mp htr_hw).2.2.1
  have hgt_fl_lp := memLp_pLaplaceVec_of_memLp hp1 hgt_lp
  have hgn_lp := (hasDivergenceRepOn_iff.mp (hμ₀_rep m)).2.1
  have hgd_lp : MemLp (fun x ↦ gSeq m x - g x) (ENNReal.ofReal q) (volume.restrict Ω) :=
    hgn_lp.sub hg_lp
  have hT1_lp : MemLp (fun x ↦ (k - symmTruncEReal k ((w m x : ℝ) : EReal)) • gradient ψ x)
      (ENNReal.ofReal p) (volume.restrict Ω) := memLp_smul_of_bound hk.le
    ((continuous_const.sub ((continuous_symmTruncEReal hk.le).comp
      (EReal.continuous_coe_iff.mpr continuous_id))).measurable.comp
      (hw_m m)).aestronglyMeasurable hψg_lp
    (Eventually.of_forall fun x ↦ by rw [abs_of_nonneg (htr_rng x).1]; exact (htr_rng x).2)
  have hψgd_lp : MemLp (fun x ↦ ψ x • (gSeq m x - g x)) (ENNReal.ofReal q) (volume.restrict Ω) :=
    memLp_smul_of_bound zero_le_one hψ_cd.continuous.aestronglyMeasurable hgd_lp
      (Eventually.of_forall hψ_b)
  have hLHS_split : ∫ x in Ω, ⟪pLaplaceVec p (renormGradU (huSeq m) x), gφ x⟫_ℝ ∂volume =
      (∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (huSeq m) k x),
        (k - symmTruncEReal k ((w m x : ℝ) : EReal)) • gradient ψ x⟫_ℝ ∂volume) -
      ∫ x in Ω, ψ x * ‖renormGradTrunc (huSeq m) k x‖ ^ p ∂volume := by
    have hi1 := integrable_inner_of_memLp hq1 hgt_fl_lp (by rw [conj_conj_eq hp1]; exact hT1_lp)
    have hi2 := integrable_mul_of_bound zero_le_one hψ_cd.continuous.aestronglyMeasurable hψ_b
      (integrable_norm_rpow_of_memLp hp0 hgt_lp)
    rw [← integral_sub hi1 hi2]
    refine integral_congr_ae ?_
    filter_upwards [gradTrunc_ae_strict (huSeq m) hp1 hΩ hΩb hk,
      ae_restrict_mem hΩ.measurableSet] with x hgt hxΩ
    simp only [gφ, indicator_of_mem hxΩ, inner_sub_right, inner_smul_right]
    by_cases hwk : w m x < k
    · have hlt : ((-k : ℝ) : EReal) < (w m x : EReal) ∧ (w m x : EReal) < (k : EReal) :=
        ⟨EReal.coe_lt_coe_iff.mpr (by linarith [hw_nn m x]), EReal.coe_lt_coe_iff.mpr hwk⟩
      rw [show renormGradTrunc (huSeq m) k x = renormGradU (huSeq m) x by
        simp only [hgt, hlt, and_self, ↓reduceIte], inner_pLaplaceVec_self hp1]
    · push Not at hwk
      have hnot : ¬(((-k : ℝ) : EReal) < (w m x : EReal) ∧ (w m x : EReal) < (k : EReal)) :=
        fun h ↦ not_lt_of_ge hwk (EReal.coe_lt_coe_iff.mp h.2)
      rw [show renormGradTrunc (huSeq m) k x = 0 by simp only [hgt, hnot, ↓reduceIte],
        show symmTruncEReal k ((w m x : ℝ) : EReal) = k by
          rw [symmTruncEReal_coe, symmTrunc_def, min_eq_left hwk, max_eq_right (by linarith)],
        sub_self, zero_mul, pLaplaceVec_zero, inner_zero_left, inner_zero_right, norm_zero,
        Real.zero_rpow hp0.ne', mul_zero, zero_mul, sub_self]
  have hg_split : ∫ x in Ω, ⟪gφ x, gSeq m x⟫_ℝ ∂volume =
      (∫ x in Ω, ⟪(k - symmTruncEReal k ((w m x : ℝ) : EReal)) • gradient ψ x, gSeq m x⟫_ℝ ∂volume)
      - ∫ x in Ω, ⟪renormGradTrunc (huSeq m) k x, ψ x • (gSeq m x - g x)⟫_ℝ ∂volume
      - ∫ x in Ω, ⟪renormGradTrunc (huSeq m) k x, ψ x • g x⟫_ℝ ∂volume := by
    have hi1 := integrable_inner_of_memLp hp1 hT1_lp hgn_lp
    have hi2 := integrable_inner_of_memLp hp1 hgt_lp hψgd_lp
    have hi3 := integrable_inner_of_memLp hp1 hgt_lp hψg_q
    have hi12 : Integrable (fun x ↦
        ⟪(k - symmTruncEReal k ((w m x : ℝ) : EReal)) • gradient ψ x, gSeq m x⟫_ℝ -
        ⟪renormGradTrunc (huSeq m) k x, ψ x • (gSeq m x - g x)⟫_ℝ) (volume.restrict Ω) :=
      hi1.sub hi2
    rw [← integral_sub hi1 hi2, ← integral_sub hi12 hi3]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
    simp only [gφ, indicator_of_mem hxΩ, inner_sub_left, inner_smul_left, inner_smul_right,
      inner_sub_right, conj_trivial]; ring
  have hT1_norm := eLpNorm_smul_toReal_le hk.le hT1_lp.aestronglyMeasurable hψg_lp
    fun x ↦ by rw [abs_of_nonneg (htr_rng x).1]; exact (htr_rng x).2
  have hB1 : |∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (huSeq m) k x),
      (k - symmTruncEReal k ((w m x : ℝ) : EReal)) • gradient ψ x⟫_ℝ ∂volume| ≤
      Jk * (k * (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) := by
    have h1 := abs_integral_inner_le_eLpNorm_mul hq1 hgt_fl_lp
      (by rw [conj_conj_eq hp1]; exact hT1_lp)
    rw [conj_conj_eq hp1] at h1
    exact h1.trans (mul_le_mul (eLpNorm_pLaplaceVec_le_of_energy hp1 hgt_lp (hEn m hk))
      hT1_norm ENNReal.toReal_nonneg (by positivity))
  have hB2 : |∫ x in Ω, ⟪(k - symmTruncEReal k ((w m x : ℝ) : EReal)) • gradient ψ x,
      gSeq m x⟫_ℝ ∂volume| ≤
      (k * (eLpNorm (gradient ψ) (ENNReal.ofReal p) (volume.restrict Ω)).toReal) * Gb :=
    (abs_integral_inner_le_eLpNorm_mul hp1 hT1_lp hgn_lp).trans
      (mul_le_mul hT1_norm hgb ENNReal.toReal_nonneg (by positivity))
  have hB3 : |∫ x in Ω, ⟪renormGradTrunc (huSeq m) k x, ψ x • (gSeq m x - g x)⟫_ℝ ∂volume| ≤
      Ek * (eLpNorm (fun x ↦ gSeq m x - g x) (ENNReal.ofReal q) (volume.restrict Ω)).toReal :=
    (abs_integral_inner_le_eLpNorm_mul hp1 hgt_lp hψgd_lp).trans
      (mul_le_mul (eLpNorm_le_of_integral_rpow hp0 hgt_lp (hEn m hk))
        (by simpa only [one_mul] using
          (eLpNorm_smul_toReal_le zero_le_one hψgd_lp.aestronglyMeasurable hgd_lp hψ_b))
        ENNReal.toReal_nonneg (by positivity))
  have hB4 : |∫ x in Ω, ⟪renormGradTrunc (huSeq m) k x, ψ x • g x⟫_ℝ ∂volume| ≤
      Ek * (eLpNorm (fun x ↦ ψ x • g x) (ENNReal.ofReal q) (volume.restrict Ω)).toReal :=
    (abs_integral_inner_le_eLpNorm_mul hp1 hgt_lp hψg_q).trans
      (mul_le_mul_of_nonneg_right (eLpNorm_le_of_integral_rpow hp0 hgt_lp (hEn m hk))
        ENNReal.toReal_nonneg)
  have h12 := (mul_le_mul_of_nonneg_left hψg_norm (by positivity : 0 ≤ k * (Jk + Gb))).trans
    (mul_div_le_of_add_one (by positivity) (by norm_num) hε.le)
  have h3 := (mul_le_mul_of_nonneg_left hgd (by positivity : 0 ≤ Ek)).trans
    (mul_div_le_of_add_one (by positivity) (by norm_num) hε.le)
  have h4 := (mul_le_mul_of_nonneg_left hψ_g_norm (by positivity : 0 ≤ Ek)).trans
    (mul_div_le_of_add_one (by positivity) (by norm_num) hε.le)
  linarith [le_abs_self (∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (huSeq m) k x),
      (k - symmTruncEReal k ((w m x : ℝ) : EReal)) • gradient ψ x⟫_ℝ ∂volume),
    neg_le_abs (∫ x in Ω, fSeq m x * φ x ∂volume),
    neg_le_abs (∫ x in Ω, ⟪(k - symmTruncEReal k ((w m x : ℝ) : EReal)) • gradient ψ x,
      gSeq m x⟫_ℝ ∂volume),
    le_abs_self (∫ x in Ω, ⟪renormGradTrunc (huSeq m) k x, ψ x • (gSeq m x - g x)⟫_ℝ ∂volume),
    le_abs_self (∫ x in Ω, ⟪renormGradTrunc (huSeq m) k x, ψ x • g x⟫_ℝ ∂volume)]

end ApproxEnergy

end TauCeti.PDE
