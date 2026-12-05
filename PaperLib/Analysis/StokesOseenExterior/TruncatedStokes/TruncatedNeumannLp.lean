/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.TruncatedStokes.TruncatedNeumannH1
import TauCeti.MeasureTheory.Function.Lp.DominatedConvergence

/-!
# Truncated-Domain $W^{2,q}(\Omega_R)$ Neumann Resolvent and Pure Neumann Solver ($1 < q < \infty$)

Building on the $H^2(\Omega_R)$ Lax-Milgram existence, partition-of-unity gluing, and shifted
$W^{2,q}(\Omega_R)$ a priori/compatibility estimates in `TruncatedNeumannH1`, this module
establishes the complete $L^q(\Omega_R)$ ($1 < q < \infty$) strong theory on a bounded $C^{1,1}$
truncated exterior domain $\Omega_R = \Omega \cap B(0, R)$:

1. **Sobolev bootstrap ($q \ge 2$)**: upgrades $H^2(\Omega_R)$ solutions to $W^{2,q}(\Omega_R)$ via
   two-step subcritical Sobolev embedding $W^{2,2} \hookrightarrow W^{1,4} \to W^{2,4}
   \hookrightarrow W^{1,q} \to W^{2,q}$ (`exists_sobolev_embedding_truncatedDomain`,
   `global_neumann_compat_any_lam`, `global_neumann_apriori_shift`).
2. **Duality & Cauchy completeness ($1 < q < 2$)**: tests against the $W^{2,q'}$ ($q' > 2$) solver
   via `isTruncatedNeumannResolvent_test_w1p` and `lpNorm_le_of_dual_bound`, then takes the
   $W^{2,q}(\Omega_R)$ Cauchy limit of bounded $L^2$ truncations.

## Main public declarations

* `truncated_neumann_resolvent_unique`: $W^{1,q}$ uniqueness for $(\lambda - \Delta) v = g$
  ($\lambda > 0$, $1 < q < \infty$).
* `exists_truncated_neumann_resolvent_w2q`: $W^{2,q}(\Omega_R)$ existence and bound for
  $(\lambda - \Delta) v = g$ ($\lambda > 0$, $1 < q < \infty$).
* `truncated_neumann_resolvent_apriori_w2q`: global $W^{2,q}(\Omega_R)$ a priori estimate for
  $(\lambda - \Delta) v = g$ ($\lambda > 0$, $1 < q < \infty$).
* `truncated_pure_neumann_unique`: $W^{1,q}$ uniqueness for zero-mean pure Neumann solutions
  $-\Delta v = g$ ($1 < q < \infty$).
* `exists_truncated_pure_neumann_w2q`: $W^{2,q}(\Omega_R)$ existence and bound for the zero-mean
  pure Neumann problem $-\Delta v = g$ ($1 < q < \infty$).
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.PDE
open Filter MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

section TruncatedNeumannLp

/-! ### Section 1: Elementary $L^p$, Duality, Truncation, and Cauchy-Limit Helpers -/

private abbrev pQ (q : ℝ) : ℝ≥0∞ := ENNReal.ofReal q

private abbrev qConj (q : ℝ) : ℝ := q / (q - 1)

private lemma qConj_gt_one {q : ℝ} (hq : 1 < q) : 1 < qConj q := by
  rw [qConj, one_lt_div (by linarith)]; linarith

private lemma qConj_gt_two {q : ℝ} (hq1 : 1 < q) (hq2 : q < 2) : 2 < qConj q := by
  rw [qConj, lt_div_iff₀ (by linarith)]; linarith

private lemma qConj_qConj {q : ℝ} (hq : 1 < q) : qConj (qConj q) = q := by
  have h1 : q - 1 ≠ 0 := by linarith
  have h2 : q / (q - 1) - 1 = 1 / (q - 1) := by field_simp [h1]; ring
  dsimp only [qConj]; rw [h2]; field_simp [h1]

private lemma realHolderConj {q : ℝ} (hq : 1 < q) : Real.HolderConjugate q (qConj q) :=
  Real.holderConjugate_iff.mpr ⟨hq, by
    dsimp only [qConj]; field_simp [show q - 1 ≠ 0 by linarith]; ring⟩

private lemma holderConj_pQ {q : ℝ} (hq : 1 < q) :
    ENNReal.HolderConjugate (pQ q) (pQ (qConj q)) :=
  ⟨by
    rw [pQ, pQ, ← ENNReal.ofReal_inv_of_pos (by linarith),
      ← ENNReal.ofReal_inv_of_pos (div_pos (by linarith) (by linarith)),
      ← ENNReal.ofReal_add (by positivity) (by positivity), (realHolderConj hq).inv_add_inv_eq_one,
      ENNReal.ofReal_one, inv_one]⟩

private lemma fact_pQ_ge_one {q : ℝ} (hq : 1 ≤ q) : Fact ((1 : ℝ≥0∞) ≤ pQ q) :=
  ⟨by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hq⟩

private lemma isFiniteMeasure_truncated {Ω : Set Euclid3} {R : ℝ} :
    IsFiniteMeasure (volume.restrict (truncatedDomain Ω R)) :=
  isFiniteMeasure_restrict.mpr
    ((measure_mono (truncatedDomain_subset_ball Ω R)).trans_lt measure_ball_lt_top).ne

private lemma memLp_piLp_apply {ι : Type*} [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    {μ : Measure Euclid3} {p : ℝ≥0∞} {f : Euclid3 → WithLp 2 (ι → E)}
    (hf : MemLp f p μ) (i : ι) : MemLp (fun x ↦ f x i) p μ :=
  (memLp_piLp_iff.mp hf) i

private lemma lpNorm_congr_ae {E : Type*} [NormedAddCommGroup E] {μ : Measure Euclid3}
    {p : ℝ≥0∞} {f g : Euclid3 → E} (h : f =ᵐ[μ] g) : lpNorm f p μ = lpNorm g p μ := by
  simp only [lpNorm, eLpNorm_congr_ae h]

private lemma lpNorm_add_le' {μ : Measure Euclid3} {q : ℝ} (hq : 1 ≤ q)
    {E : Type*} [NormedAddCommGroup E] {f g : Euclid3 → E}
    (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ q) μ) :
    lpNorm (fun x ↦ f x + g x) (pQ q) μ ≤ lpNorm f (pQ q) μ + lpNorm g (pQ q) μ := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (fact_pQ_ge_one hq).out
  have h : eLpNorm (f + g) (pQ q) μ ≤ eLpNorm f (pQ q) μ + eLpNorm g (pQ q) μ :=
    eLpNorm_add_le hp1
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hf.eLpNorm_ne_top, hg.eLpNorm_ne_top⟩)
    h).trans_eq (ENNReal.toReal_add hf.eLpNorm_ne_top hg.eLpNorm_ne_top)

private lemma lpNorm_sub_le' {μ : Measure Euclid3} {q : ℝ} (hq : 1 ≤ q)
    {E : Type*} [NormedAddCommGroup E] {f g : Euclid3 → E}
    (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ q) μ) :
    lpNorm (fun x ↦ f x - g x) (pQ q) μ ≤ lpNorm f (pQ q) μ + lpNorm g (pQ q) μ := by
  have heq : (fun x ↦ f x - g x) = fun x ↦ f x + (-g x) := by ext x; abel
  rw [heq]
  exact (lpNorm_add_le' hq hf hg.neg).trans_eq (by simp [lpNorm])

private lemma lpNorm_mono_exp {D : Set Euclid3} {R p q : ℝ} (hD : D ⊆ ball 0 R)
    (hp : 1 ≤ p) (hpq : p ≤ q) {E : Type*} [NormedAddCommGroup E] {f : Euclid3 → E}
    (hf : MemLp f (pQ q) (volume.restrict D)) :
    MemLp f (pQ p) (volume.restrict D) ∧
      lpNorm f (pQ p) (volume.restrict D) ≤
        ((volume D).toReal ^ (p⁻¹ - q⁻¹)) * lpNorm f (pQ q) (volume.restrict D) := by
  set μ := volume.restrict D
  have : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr ((measure_mono hD).trans_lt measure_ball_lt_top).ne
  refine ⟨hf.mono_exponent (ENNReal.ofReal_le_ofReal hpq), ?_⟩
  have h0p : 0 < p := by linarith
  have h0q : 0 < q := by linarith
  have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ
    (ENNReal.ofReal_le_ofReal hpq) hf.aestronglyMeasurable
  have htop : eLpNorm f (pQ q) μ * μ Set.univ ^ (1 / (pQ p).toReal - 1 / (pQ q).toReal) ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top (ENNReal.rpow_ne_top_of_nonneg (by
      rw [ENNReal.toReal_ofReal h0p.le, ENNReal.toReal_ofReal h0q.le, one_div, one_div]
      exact sub_nonneg.mpr (inv_anti₀ h0p hpq)) (measure_ne_top μ Set.univ))
  have htr := ENNReal.toReal_mono htop hle
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, Measure.restrict_apply_univ,
    ENNReal.toReal_ofReal h0p.le, ENNReal.toReal_ofReal h0q.le, one_div, one_div, mul_comm] at htr
  exact htr

private lemma integrable_mul_conj {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {f g : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ (qConj q)) μ) :
    Integrable (fun x ↦ f x * g x) μ := by
  have : ENNReal.HolderConjugate (pQ q) (pQ (qConj q)) := holderConj_pQ hq
  exact hf.integrable_mul hg

private lemma norm_integral_mul_le {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {f g : Euclid3 → ℂ} (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ (qConj q)) μ) :
    ‖∫ x, f x * g x ∂μ‖ ≤ lpNorm f (pQ q) μ * lpNorm g (pQ (qConj q)) μ := by
  have hle : (∫⁻ x, ‖f x * g x‖ₑ ∂μ) ≤ eLpNorm f (pQ q) μ * eLpNorm g (pQ (qConj q)) μ := by
    have hq0 : pQ q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hq'0 : pQ (qConj q) ≠ 0 := (ENNReal.ofReal_pos.mpr (by
      have := qConj_gt_one hq; linarith)).ne'
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'0 ENNReal.ofReal_ne_top hg.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by
        have := qConj_gt_one hq; linarith)]
    simpa only [eNorm_mul, Pi.mul_apply] using
      ENNReal.lintegral_mul_le_Lp_mul_Lq μ (realHolderConj hq)
        hf.aestronglyMeasurable.eNorm hg.aestronglyMeasurable.eNorm
  have hne : eLpNorm f (pQ q) μ * eLpNorm g (pQ (qConj q)) μ ≠ ⊤ :=
    ENNReal.mul_ne_top hf.eLpNorm_ne_top hg.eLpNorm_ne_top
  calc ‖∫ x, f x * g x ∂μ‖
      ≤ ∫ x, ‖f x * g x‖ ∂μ := norm_integral_le_integral_norm _
    _ = (∫⁻ x, ‖f x * g x‖ₑ ∂μ).toReal :=
        integral_norm_eq_lintegral_eNorm (integrable_mul_conj hq hf hg).aestronglyMeasurable
    _ ≤ (eLpNorm f (pQ q) μ * eLpNorm g (pQ (qConj q)) μ).toReal := ENNReal.toReal_mono hne hle
    _ = lpNorm f (pQ q) μ * lpNorm g (pQ (qConj q)) μ := ENNReal.toReal_mul

private lemma tendsto_integral_mul_left_conj {μ : Measure Euclid3} {q : ℝ} (hq : 1 < q)
    {fn : ℕ → Euclid3 → ℂ} {f g : Euclid3 → ℂ}
    (hfn : ∀ n, MemLp (fn n) (pQ q) μ) (hf : MemLp f (pQ q) μ) (hg : MemLp g (pQ (qConj q)) μ)
    (ht : Tendsto (fun n ↦ lpNorm (fun x ↦ fn n x - f x) (pQ q) μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, fn n x * g x ∂μ) atTop (𝓝 (∫ x, f x * g x ∂μ)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (by simpa [zero_mul] using ht.mul_const (lpNorm g (pQ (qConj q)) μ))
  have hsub : (∫ x, fn n x * g x ∂μ) - (∫ x, f x * g x ∂μ) =
      ∫ x, (fn n x - f x) * g x ∂μ := by
    rw [← integral_sub (integrable_mul_conj hq (hfn n) hg) (integrable_mul_conj hq hf hg)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [hsub]
  exact norm_integral_mul_le hq ((hfn n).sub hf) hg

private lemma memLp_smooth_ofReal {D : Set Euclid3} {r : ℝ} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn Set.univ φ) :
    MemLp (fun x ↦ (φ x : ℂ)) (pQ r) (volume.restrict D) :=
  (Complex.ofRealCLM.comp_memLp'
    (hφ.2.1.continuous.memLp_of_hasCompactSupport hφ.1)).mono_measure Measure.restrict_le_self

private lemma memLp_smooth_ofReal_on {D : Set Euclid3} {r : ℝ} {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn D φ) :
    MemLp (fun x ↦ (φ x : ℂ)) (pQ r) (volume.restrict D) :=
  memLp_smooth_ofReal ⟨hφ.1, hφ.2.1, fun _ _ ↦ trivial⟩

private lemma ae_eq_zero_of_lpNorm_eq_zero {μ : Measure Euclid3} {E : Type*}
    [NormedAddCommGroup E] {q : ℝ} (hq : 1 ≤ q) {f : Euclid3 → E}
    (hf : MemLp f (pQ q) μ) (h0 : lpNorm f (pQ q) μ = 0) :
    f =ᵐ[μ] 0 := by
  have hq0 : pQ q ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have he0 : eLpNorm f (pQ q) μ = 0 := by
    rw [lpNorm] at h0
    rcases (ENNReal.toReal_eq_zero_iff _).mp h0 with hz | ht
    · exact hz
    · exact absurd ht hf.eLpNorm_ne_top
  exact (eLpNorm_eq_zero_iff hq0).mp he0

private lemma hasWeakGradScalarOn_conj {D : Set Euclid3} {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (h : HasWeakGradScalarOn D v Dv) :
    HasWeakGradScalarOn D (fun x ↦ starRingEnd ℂ (v x))
      (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ starRingEnd ℂ (Dv x k)) := fun k ↦ by
  refine ⟨by simpa only [Complex.conj_re] using (h k).1, ?_⟩
  refine ⟨(h k).2.1.neg, (h k).2.2.1.neg, fun φ hφ ↦ ?_⟩
  have h1 := (h k).2.2.2 φ hφ
  simp only [Complex.conj_im, neg_mul, integral_neg]
  linarith

private lemma neumann_duality_pairing {Ω : Set Euclid3} {R q lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q)
    {g v h w : Euclid3 → ℂ} {Dv Dw : Euclid3 → Vec3C}
    (hv_sol : IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam g v Dv)
    (hw_sol : IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam h w Dw)
    (hg : MemLp g (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hv : MemLp v (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hDv : MemLp Dv (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hh : MemLp h (pQ (qConj q)) (volume.restrict (truncatedDomain Ω R)))
    (hw : MemLp w (pQ (qConj q)) (volume.restrict (truncatedDomain Ω R)))
    (hDw : MemLp Dw (pQ (qConj q)) (volume.restrict (truncatedDomain Ω R))) :
    ∫ x in truncatedDomain Ω R, v x * h x = ∫ x in truncatedDomain Ω R, g x * w x := by
  have h1 := isTruncatedNeumannResolvent_test_w1p hΩ hR hcompl hq hv_sol hg hv hDv
    hw_sol.hasWeakGrad hw hDw
  have hq' : 1 < qConj q := qConj_gt_one hq
  have hv' : MemLp v (pQ (qConj (qConj q))) (volume.restrict (truncatedDomain Ω R)) := by
    rwa [qConj_qConj hq]
  have hDv' : MemLp Dv (pQ (qConj (qConj q))) (volume.restrict (truncatedDomain Ω R)) := by
    rwa [qConj_qConj hq]
  have h2 := isTruncatedNeumannResolvent_test_w1p hΩ hR hcompl hq' hw_sol hh hw hDw
    hv_sol.hasWeakGrad hv' hDv'
  have hsym : (∫ x in truncatedDomain Ω R, ((lam : ℂ) * v x * w x +
        ∑ k : Fin 3, Dv x k * Dw x k)) =
      ∫ x in truncatedDomain Ω R, ((lam : ℂ) * w x * v x +
        ∑ k : Fin 3, Dw x k * Dv x k) :=
    integral_congr_ae (Eventually.of_forall fun x ↦
      congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun k _ ↦ mul_comm _ _))
  have hcomm : ∫ x in truncatedDomain Ω R, v x * h x = ∫ x in truncatedDomain Ω R, h x * v x :=
    integral_congr_ae (Eventually.of_forall fun x ↦ mul_comm _ _)
  rw [hcomm, ← h2, ← hsym, h1]

private lemma exists_truncation_l2_approx {Ω : Set Euclid3} {R q : ℝ}
    {g : Euclid3 → ℂ} (hg : MemLp g (pQ q) (volume.restrict (truncatedDomain Ω R))) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ gn : ℕ → Euclid3 → ℂ, (∀ n, MemLp (gn n) (pQ 2) μ) ∧ (∀ n, MemLp (gn n) (pQ q) μ) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ gn n x - g x) (pQ q) μ) atTop (𝓝 0) := by
  intro ΩR μ
  have : IsFiniteMeasure μ := isFiniteMeasure_truncated
  let g' : Euclid3 → ℂ := hg.aestronglyMeasurable.mk g
  have hgm : StronglyMeasurable g' := hg.aestronglyMeasurable.stronglyMeasurable_mk
  have hae : g =ᵐ[μ] g' := hg.aestronglyMeasurable.ae_eq_mk
  have hg'_m : MemLp g' (pQ q) μ := hg.ae_eq hae
  let gn : ℕ → Euclid3 → ℂ := fun n ↦ ({x : Euclid3 | ‖g' x‖ ≤ (n : ℝ)}).indicator g'
  have hmeas (n : ℕ) : MeasurableSet {x : Euclid3 | ‖g' x‖ ≤ (n : ℝ)} :=
    measurableSet_le hgm.norm.measurable measurable_const
  have hgn_sm (n : ℕ) : StronglyMeasurable (gn n) := hgm.indicator (hmeas n)
  have hgn_bd (n : ℕ) (x : Euclid3) : ‖gn n x‖ ≤ (n : ℝ) := by
    by_cases hx : x ∈ {y : Euclid3 | ‖g' y‖ ≤ (n : ℝ)}
    · rw [show gn n x = g' x from Set.indicator_of_mem hx g']; exact hx
    · rw [show gn n x = 0 from Set.indicator_of_notMem hx g', norm_zero]; positivity
  have hgn_l2 (n : ℕ) : MemLp (gn n) (pQ 2) μ :=
    MemLp.of_bound (hgn_sm n).aestronglyMeasurable (n : ℝ) (Eventually.of_forall (hgn_bd n))
  have hgn_lq (n : ℕ) : MemLp (gn n) (pQ q) μ :=
    MemLp.of_bound (hgn_sm n).aestronglyMeasurable (n : ℝ) (Eventually.of_forall (hgn_bd n))
  have ht_e : Tendsto (fun n ↦ eLpNorm (gn n - g') (pQ q) μ) atTop (𝓝 0) := by
    refine TauCeti.tendsto_eLpNorm_sub_of_ae_tendsto ENNReal.ofReal_ne_top
      (Eventually.of_forall fun n ↦ (hgn_sm n).aestronglyMeasurable) hg'_m (C := 1)
      (Eventually.of_forall fun n ↦ Eventually.of_forall fun x ↦ ?_)
      (Eventually.of_forall fun x ↦ ?_)
    · rw [ENNReal.coe_one, one_mul]
      by_cases hx : x ∈ {y : Euclid3 | ‖g' y‖ ≤ (n : ℝ)}
      · rw [show gn n x = g' x from Set.indicator_of_mem hx g', sub_self, eNorm_zero]
        exact zero_le
      · rw [show gn n x = 0 from Set.indicator_of_notMem hx g', zero_sub, eNorm_neg]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (Nat.ceil ‖g' x‖)] with n hn
      have hx : x ∈ {y : Euclid3 | ‖g' y‖ ≤ (n : ℝ)} :=
        (Nat.le_ceil _).trans (Nat.cast_le.mpr hn)
      exact (Set.indicator_of_mem hx g').symm
  have ht_r : Tendsto (fun n ↦ lpNorm (fun x ↦ gn n x - g' x) (pQ q) μ) atTop (𝓝 0) := by
    have h0 := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp ht_e
    exact h0.congr fun _ ↦ rfl
  refine ⟨gn, hgn_l2, hgn_lq, ht_r.congr fun n ↦ ?_⟩
  exact lpNorm_congr_ae (hae.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma exists_truncation_l2_approx_zeroMean {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R) (hq : 1 < q)
    {g : Euclid3 → ℂ} (hg : MemLp g (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hzm : IsZeroMeanOn (truncatedDomain Ω R) g) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ gn : ℕ → Euclid3 → ℂ, (∀ n, MemLp (gn n) (pQ 2) μ) ∧ (∀ n, MemLp (gn n) (pQ q) μ) ∧
      (∀ n, IsZeroMeanOn ΩR (gn n)) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ gn n x - g x) (pQ q) μ) atTop (𝓝 0) := by
  intro ΩR μ
  have : IsFiniteMeasure μ := isFiniteMeasure_truncated
  obtain ⟨gn0, hgn0_2, hgn0_q, ht0⟩ := exists_truncation_l2_approx hg
  let c : ℕ → ℂ := fun n ↦ ((volume ΩR).toReal : ℂ)⁻¹ * ∫ x in ΩR, gn0 n x
  let gn : ℕ → Euclid3 → ℂ := fun n x ↦ gn0 n x - c n
  have hgn_zm (n : ℕ) : IsZeroMeanOn ΩR (gn n) :=
    (subtract_mean_props hΩ hR hcompl hq (hgn0_q n)).1
  have hgn_2 (n : ℕ) : MemLp (gn n) (pQ 2) μ := (hgn0_2 n).sub (memLp_const (c n))
  have hgn_q (n : ℕ) : MemLp (gn n) (pQ q) μ := (hgn0_q n).sub (memLp_const (c n))
  have hc_t : Tendsto (fun n ↦ lpNorm (fun _ : Euclid3 ↦ c n) (pQ q) μ) atTop (𝓝 0) := by
    have h1m : MemLp (fun _ : Euclid3 ↦ (1 : ℂ)) (pQ (qConj q)) μ := memLp_const 1
    have hint_t : Tendsto (fun n ↦ ∫ x in ΩR, gn0 n x) atTop (𝓝 (∫ x in ΩR, g x)) := by
      simpa only [mul_one] using tendsto_integral_mul_left_conj hq hgn0_q hg h1m ht0
    have hcz : Tendsto c atTop (𝓝 0) := by
      have h := hint_t.const_mul ((volume ΩR).toReal : ℂ)⁻¹
      rw [hzm.2, mul_zero] at h; exact h
    have hq0 : 0 < q := by linarith
    have hnorm_le (n : ℕ) : lpNorm (fun _ : Euclid3 ↦ c n) (pQ q) μ ≤
        ‖c n‖ * (volume ΩR).toReal ^ q⁻¹ := by
      have hle : eLpNorm (fun _ : Euclid3 ↦ c n) (pQ q) μ ≤
          (μ Set.univ) ^ (pQ q).toReal⁻¹ * ENNReal.ofReal ‖c n‖ :=
        eLpNorm_le_of_ae_bound (C := ‖c n‖) aestronglyMeasurable_const
          (Eventually.of_forall fun _ ↦ le_rfl)
      have hfin : (μ Set.univ) ^ (pQ q).toReal⁻¹ * ENNReal.ofReal ‖c n‖ ≠ ⊤ :=
        ENNReal.mul_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ Set.univ))
          ENNReal.ofReal_ne_top
      have htr := ENNReal.toReal_mono hfin hle
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _), ← ENNReal.toReal_rpow,
        Measure.restrict_apply_univ, ENNReal.toReal_ofReal hq0.le, mul_comm] at htr
      exact htr
    refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) hnorm_le ?_
    simpa only [norm_zero, zero_mul] using hcz.norm.mul_const ((volume ΩR).toReal ^ q⁻¹)
  refine ⟨gn, hgn_2, hgn_q, hgn_zm, ?_⟩
  refine squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦ ?_)
    (by simpa only [add_zero] using ht0.add hc_t)
  have heq : (fun x ↦ gn n x - g x) = fun x ↦ (gn0 n x - g x) - c n := by
    ext x; dsimp only [gn]; ring
  rw [heq]
  exact lpNorm_sub_le' hq.le ((hgn0_q n).sub hg) (memLp_const (c n))

private lemma hasComplexMultiIndexWeakDeriv_of_lp_tendsto {D : Set Euclid3} {q : ℝ} (hq : 1 < q)
    [IsFiniteMeasure (volume.restrict D)] {α : Fin 3 → ℕ}
    {fn : ℕ → Euclid3 → ℂ} {f : Euclid3 → ℂ} {gn : ℕ → Euclid3 → ℂ} {g : Euclid3 → ℂ}
    (hfn : ∀ n, MemLp (fn n) (pQ q) (volume.restrict D))
    (hf : MemLp f (pQ q) (volume.restrict D))
    (hgn : ∀ n, MemLp (gn n) (pQ q) (volume.restrict D))
    (hg : MemLp g (pQ q) (volume.restrict D))
    (hwk : ∀ n, HasComplexMultiIndexWeakDeriv D α (fn n) (gn n))
    (htf : Tendsto (fun n ↦ lpNorm (fun x ↦ fn n x - f x) (pQ q) (volume.restrict D))
      atTop (𝓝 0))
    (htg : Tendsto (fun n ↦ lpNorm (fun x ↦ gn n x - g x) (pQ q) (volume.restrict D))
      atTop (𝓝 0)) :
    HasComplexMultiIndexWeakDeriv D α f g := by
  have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (fact_pQ_ge_one hq.le).out
  have hpart (part : ℂ →L[ℝ] ℝ)
      (hp_wk : ∀ n, HasMultiIndexWeakDeriv D α (fun x ↦ part (fn n x)) (fun x ↦ part (gn n x))) :
      HasMultiIndexWeakDeriv D α (fun x ↦ part (f x)) (fun x ↦ part (g x)) := by
    refine ⟨IntegrableOn.locallyIntegrableOn ((part.comp_memLp' hf).integrable hp1),
      IntegrableOn.locallyIntegrableOn ((part.comp_memLp' hg).integrable hp1), fun ψ hψ ↦ ?_⟩
    have hψa := hψ.multiIndexPartialDeriv α
    have hint_c {h : Euclid3 → ℂ} (hh : MemLp h (pQ q) (volume.restrict D))
        {χ : Euclid3 → ℝ} (hχ : IsSmoothCompactSupportedOn D χ) :
        part (∫ x in D, h x * (χ x : ℂ)) = ∫ x in D, part (h x) * χ x := by
      rw [← part.integral_comp_comm (integrable_mul_conj hq hh (memLp_smooth_ofReal_on hχ))]
      congr 1; ext x; rw [mul_comm, ← Complex.real_smul, map_smul, smul_eq_mul, mul_comm]
    have hL := (part.continuous.tendsto _).comp
      (tendsto_integral_mul_left_conj hq hfn hf (memLp_smooth_ofReal_on hψa) htf)
    have hR := ((part.continuous.tendsto _).comp
      (tendsto_integral_mul_left_conj hq hgn hg (memLp_smooth_ofReal_on hψ) htg)).const_mul
        ((-1 : ℝ) ^ multiIndexAbs α)
    rw [hint_c hf hψa] at hL; rw [hint_c hg hψ] at hR
    have heq_n (n : ℕ) : part (∫ x in D, fn n x * (multiIndexPartialDeriv α ψ x : ℂ)) =
        (-1 : ℝ) ^ multiIndexAbs α * part (∫ x in D, gn n x * (ψ x : ℂ)) := by
      rw [hint_c (hfn n) hψa, hint_c (hgn n) hψ]; exact (hp_wk n).2.2 ψ hψ
    exact tendsto_nhds_unique (hL.congr heq_n) hR
  exact ⟨hpart Complex.reCLM fun n ↦ (hwk n).1, hpart Complex.imCLM fun n ↦ (hwk n).2⟩

private lemma lp_cauchy_limit {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {μ : Measure Euclid3} {q : ℝ} (hq : 1 ≤ q) {fn : ℕ → Euclid3 → E}
    (hfn : ∀ n, MemLp (fn n) (pQ q) μ)
    (hcauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n →
      lpNorm (fun x ↦ fn m x - fn n x) (pQ q) μ < ε) :
    ∃ f : Euclid3 → E, MemLp f (pQ q) μ ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ fn n x - f x) (pQ q) μ) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fn n) (pQ q) μ) atTop (𝓝 (lpNorm f (pQ q) μ)) := by
  have : Fact ((1 : ℝ≥0∞) ≤ pQ q) := fact_pQ_ge_one hq
  let u : ℕ → Lp E (pQ q) μ := fun n ↦ (hfn n).toLp (fn n)
  have hdist_eq (m n : ℕ) : dist (u m) (u n) = lpNorm (fun x ↦ fn m x - fn n x) (pQ q) μ := by
    rw [dist_eq_norm, Lp.norm_def, lpNorm]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u m) (u n), (hfn m).coeFn_toLp, (hfn n).coeFn_toLp]
      with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3]
  have hcs : CauchySeq u := Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hcauchy ε hε
    exact ⟨N, fun m hm n hn ↦ by rw [hdist_eq]; exact hN m n hm hn⟩
  obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hcs
  refine ⟨u₀, Lp.memLp u₀, ?_, ?_⟩
  · have ht : Tendsto (fun n ↦ dist (u n) u₀) atTop (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.mp hu₀
    refine ht.congr fun n ↦ ?_
    rw [dist_eq_norm, Lp.norm_def, lpNorm]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (u n) u₀, (hfn n).coeFn_toLp] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  · have ht := hu₀.norm
    have hlim : ‖u₀‖ = lpNorm u₀ (pQ q) μ := by rw [Lp.norm_def, lpNorm]
    rw [hlim] at ht
    refine ht.congr fun n ↦ ?_
    rw [Lp.norm_def, lpNorm]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hfn n).coeFn_toLp)

private lemma cauchy_limit_neumann_w2q {Ω : Set Euclid3} {R q lam C : ℝ}
    (hq : 1 < q) (hC : 0 < C) {g : Euclid3 → ℂ}
    {gn vn : ℕ → Euclid3 → ℂ} {Dvn : ℕ → Euclid3 → Vec3C} {D2vn : ℕ → Euclid3 → Mat3C}
    (hg : MemLp g (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hgn : ∀ n, MemLp (gn n) (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hvn : ∀ n, MemLp (vn n) (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hDvn : ∀ n, MemLp (Dvn n) (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hD2vn : ∀ n, MemLp (D2vn n) (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hsol_n : ∀ n, IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam (gn n) (vn n) (Dvn n))
    (hD2_n : ∀ n, HasWeakSpatialGradVec (truncatedDomain Ω R) (Dvn n) (D2vn n))
    (hgt : Tendsto (fun n ↦ lpNorm (fun x ↦ gn n x - g x) (pQ q) (volume.restrict
      (truncatedDomain Ω R))) atTop (𝓝 0))
    (hdiff : ∀ m n,
      lpNorm (fun x ↦ vn m x - vn n x) (pQ q) (volume.restrict (truncatedDomain Ω R)) +
        lpNorm (fun x ↦ Dvn m x - Dvn n x) (pQ q) (volume.restrict (truncatedDomain Ω R)) +
        lpNorm (fun x ↦ D2vn m x - D2vn n x) (pQ q) (volume.restrict (truncatedDomain Ω R)) ≤
      C * lpNorm (fun x ↦ gn m x - gn n x) (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hbd_n : ∀ n, lpNorm (vn n) (pQ q) (volume.restrict (truncatedDomain Ω R)) +
        lpNorm (Dvn n) (pQ q) (volume.restrict (truncatedDomain Ω R)) +
        lpNorm (D2vn n) (pQ q) (volume.restrict (truncatedDomain Ω R)) ≤
      C * lpNorm (gn n) (pQ q) (volume.restrict (truncatedDomain Ω R))) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
      IsTruncatedNeumannResolvent ΩR lam g v Dv ∧ HasWeakSpatialGradVec ΩR Dv D2v ∧
      MemLp v (pQ q) μ ∧ MemLp Dv (pQ q) μ ∧ MemLp D2v (pQ q) μ ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ vn n x - v x) (pQ q) μ) atTop (𝓝 0) ∧
      lpNorm v (pQ q) μ + lpNorm Dv (pQ q) μ + lpNorm D2v (pQ q) μ ≤ C * lpNorm g (pQ q) μ := by
  intro ΩR μ
  have : IsFiniteMeasure μ := isFiniteMeasure_truncated
  have hg_cauchy (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m n, N ≤ m → N ≤ n → C * lpNorm (fun x ↦ gn m x - gn n x) (pQ q) μ < ε := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hgt) (ε / (2 * C)) (by positivity)
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    have hm' : lpNorm (fun x ↦ gn m x - g x) (pQ q) μ < ε / (2 * C) := by
      have h := hN m hm
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg] at h
    have hn' : lpNorm (fun x ↦ gn n x - g x) (pQ q) μ < ε / (2 * C) := by
      have h := hN n hn
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg lpNorm_nonneg] at h
    have htri : lpNorm (fun x ↦ gn m x - gn n x) (pQ q) μ ≤
        lpNorm (fun x ↦ gn m x - g x) (pQ q) μ + lpNorm (fun x ↦ gn n x - g x) (pQ q) μ := by
      have heq : (fun x ↦ gn m x - gn n x) = fun x ↦ (gn m x - g x) - (gn n x - g x) := by
        ext x; ring
      rw [heq]; exact lpNorm_sub_le' hq.le ((hgn m).sub hg) ((hgn n).sub hg)
    have hlt : lpNorm (fun x ↦ gn m x - gn n x) (pQ q) μ < ε / C := by
      have hsum : ε / (2 * C) + ε / (2 * C) = ε / C := by field_simp [hC.ne']; ring
      linarith
    exact (mul_lt_mul_of_pos_left hlt hC).trans_eq (mul_div_cancel₀ ε hC.ne')
  obtain ⟨v, hv_m, hvt, hvn_t⟩ := lp_cauchy_limit hq.le hvn fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hg_cauchy ε hε
    exact ⟨N, fun m n hm hn ↦ lt_of_le_of_lt
      (by linarith [hdiff m n,
        lpNorm_nonneg (f := fun x ↦ Dvn m x - Dvn n x) (p := pQ q) (μ := μ),
        lpNorm_nonneg (f := fun x ↦ D2vn m x - D2vn n x) (p := pQ q) (μ := μ)]) (hN m n hm hn)⟩
  obtain ⟨Dv, hDv_m, hDvt, hDvn_t⟩ := lp_cauchy_limit hq.le hDvn fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hg_cauchy ε hε
    exact ⟨N, fun m n hm hn ↦ lt_of_le_of_lt
      (by linarith [hdiff m n,
        lpNorm_nonneg (f := fun x ↦ vn m x - vn n x) (p := pQ q) (μ := μ),
        lpNorm_nonneg (f := fun x ↦ D2vn m x - D2vn n x) (p := pQ q) (μ := μ)]) (hN m n hm hn)⟩
  obtain ⟨D2v, hD2v_m, hD2vt, hD2vn_t⟩ := lp_cauchy_limit hq.le hD2vn fun ε hε ↦ by
    obtain ⟨N, hN⟩ := hg_cauchy ε hε
    exact ⟨N, fun m n hm hn ↦ lt_of_le_of_lt
      (by linarith [hdiff m n,
        lpNorm_nonneg (f := fun x ↦ vn m x - vn n x) (p := pQ q) (μ := μ),
        lpNorm_nonneg (f := fun x ↦ Dvn m x - Dvn n x) (p := pQ q) (μ := μ)]) (hN m n hm hn)⟩
  have hDv_comp_t (k : Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ Dvn n x k - Dv x k) (pQ q) μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦
      ENNReal.toReal_mono ((hDvn n).sub hDv_m).eLpNorm_ne_top
        (eLpNorm_mono_ae ((memLp_piLp_apply (hDvn n) k).sub (memLp_piLp_apply hDv_m k)
            |>.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            simpa only [Pi.sub_apply, PiLp.sub_apply] using
              PiLp.norm_apply_le (Dvn n x - Dv x) k))) hDvt
  have hD2v_comp_t (p : Fin 3 × Fin 3) :
      Tendsto (fun n ↦ lpNorm (fun x ↦ D2vn n x p - D2v x p) (pQ q) μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ ENNReal.toReal_nonneg) (fun n ↦
      ENNReal.toReal_mono ((hD2vn n).sub hD2v_m).eLpNorm_ne_top
        (eLpNorm_mono_ae ((memLp_piLp_apply (hD2vn n) p).sub (memLp_piLp_apply hD2v_m p)
            |>.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            simpa only [Pi.sub_apply, PiLp.sub_apply] using
              PiLp.norm_apply_le (D2vn n x - D2v x) p))) hD2vt
  have hv_wk : HasWeakGradScalarOn ΩR v Dv := fun k ↦
    hasComplexMultiIndexWeakDeriv_of_lp_tendsto hq hvn hv_m
      (fun n ↦ memLp_piLp_apply (hDvn n) k) (memLp_piLp_apply hDv_m k)
      (fun n ↦ (hsol_n n).hasWeakGrad k) hvt (hDv_comp_t k)
  have hD2v_wk : HasWeakSpatialGradVec ΩR Dv D2v := fun j l ↦
    hasComplexMultiIndexWeakDeriv_of_lp_tendsto hq
      (fun n ↦ memLp_piLp_apply (hDvn n) j) (memLp_piLp_apply hDv_m j)
      (fun n ↦ memLp_piLp_apply (hD2vn n) (j, l)) (memLp_piLp_apply hD2v_m (j, l))
      (fun n ↦ hD2_n n j l) (hDv_comp_t j) (hD2v_comp_t (j, l))
  have hsol : IsTruncatedNeumannResolvent ΩR lam g v Dv := by
    have hp1 : (1 : ℝ≥0∞) ≤ pQ q := (fact_pQ_ge_one hq.le).out
    refine {
      isOpen := (hsol_n 0).isOpen
      hasWeakGrad := hv_wk
      locallyIntegrable_g := hg.locallyIntegrable hp1
      locallyIntegrable_v := hv_m.locallyIntegrable hp1
      locallyIntegrable_Dv := hDv_m.locallyIntegrable hp1
      weak_eq := fun φ hφ ↦ ?_ }
    have hR := tendsto_integral_mul_left_conj hq hgn hg (memLp_smooth_ofReal hφ) hgt
    have hLv := (tendsto_integral_mul_left_conj hq hvn hv_m (memLp_smooth_ofReal hφ) hvt).const_mul
      (lam : ℂ)
    have hLDv : Tendsto (fun n ↦ ∑ k : Fin 3,
        ∫ x in ΩR, Dvn n x k * (partialDerivReal k φ x : ℂ)) atTop
        (𝓝 (∑ k : Fin 3, ∫ x in ΩR, Dv x k * (partialDerivReal k φ x : ℂ))) := by
      have hk (k : Fin 3) :=
        tendsto_integral_mul_left_conj hq (fun n ↦ memLp_piLp_apply (hDvn n) k)
          (memLp_piLp_apply hDv_m k) (memLp_smooth_ofReal (hφ.partialDerivReal k)) (hDv_comp_t k)
      simp_rw [Fin.sum_univ_three]
      exact ((hk 0).add (hk 1)).add (hk 2)
    have hsplit {w : Euclid3 → ℂ} {Dw : Euclid3 → Vec3C}
        (hw : MemLp w (pQ q) μ) (hDw : MemLp Dw (pQ q) μ) :
        ∫ x in ΩR, ((lam : ℂ) * w x * (φ x : ℂ) +
          ∑ k : Fin 3, Dw x k * (partialDerivReal k φ x : ℂ)) =
        (lam : ℂ) * (∫ x in ΩR, w x * (φ x : ℂ)) +
          ∑ k : Fin 3, ∫ x in ΩR, Dw x k * (partialDerivReal k φ x : ℂ) := by
      have hi1 : Integrable (fun x ↦ (lam : ℂ) * w x * (φ x : ℂ)) μ :=
        ((integrable_mul_conj hq hw (memLp_smooth_ofReal hφ)).const_mul (lam : ℂ)).congr
          (Eventually.of_forall fun x ↦ by ring)
      have hi2 : Integrable (fun x ↦ ∑ k : Fin 3, Dw x k * (partialDerivReal k φ x : ℂ)) μ :=
        integrable_finsetSum Finset.univ fun k _ ↦
          integrable_mul_conj hq (memLp_piLp_apply hDw k)
            (memLp_smooth_ofReal (hφ.partialDerivReal k))
      rw [integral_add hi1 hi2, integral_finsetSum Finset.univ fun k _ ↦
          integrable_mul_conj hq (memLp_piLp_apply hDw k)
            (memLp_smooth_ofReal (hφ.partialDerivReal k)),
        ← integral_const_mul]
      congr 1; exact integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
    rw [hsplit hv_m hDv_m]
    exact tendsto_nhds_unique ((hLv.add hLDv).congr fun n ↦ by
      rw [← hsplit (hvn n) (hDvn n)]; exact (hsol_n n).weak_eq φ hφ) hR
  have hgn_norm_t : Tendsto (fun n ↦ lpNorm (gn n) (pQ q) μ) atTop (𝓝 (lpNorm g (pQ q) μ)) := by
    have : Fact ((1 : ℝ≥0∞) ≤ pQ q) := fact_pQ_ge_one hq.le
    have ht : Tendsto (fun n ↦ (hgn n).toLp (gn n)) atTop (𝓝 (hg.toLp g)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      refine hgt.congr fun n ↦ ?_
      rw [dist_eq_norm, Lp.norm_def, lpNorm]
      congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hgn n).toLp (gn n)) (hg.toLp g),
        (hgn n).coeFn_toLp, hg.coeFn_toLp] with x h1 h2 h3
      rw [h1, Pi.sub_apply, h2, h3]
    have htn := ht.norm
    have hlim : ‖hg.toLp g‖ = lpNorm g (pQ q) μ := by
      rw [Lp.norm_def, lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_congr_ae hg.coeFn_toLp)
    rw [hlim] at htn
    exact htn.congr fun n ↦ by
      rw [Lp.norm_def, lpNorm]; exact congrArg ENNReal.toReal (eLpNorm_congr_ae (hgn n).coeFn_toLp)
  refine ⟨v, Dv, D2v, hsol, hD2v_wk, hv_m, hDv_m, hD2v_m, hvt, ?_⟩
  exact le_of_tendsto_of_tendsto ((hvn_t.add hDvn_t).add hD2vn_t)
    (hgn_norm_t.const_mul C) (Eventually.of_forall hbd_n)

private lemma isZeroMeanOn_of_lp_tendsto {Ω : Set Euclid3} {R q : ℝ} (hq : 1 < q)
    {vn : ℕ → Euclid3 → ℂ} {v : Euclid3 → ℂ}
    (hvn : ∀ n, MemLp (vn n) (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hv : MemLp v (pQ q) (volume.restrict (truncatedDomain Ω R)))
    (hzm_n : ∀ n, IsZeroMeanOn (truncatedDomain Ω R) (vn n))
    (hvt : Tendsto (fun n ↦ lpNorm (fun x ↦ vn n x - v x) (pQ q)
      (volume.restrict (truncatedDomain Ω R))) atTop (𝓝 0)) :
    IsZeroMeanOn (truncatedDomain Ω R) v := by
  have : IsFiniteMeasure (volume.restrict (truncatedDomain Ω R)) := isFiniteMeasure_truncated
  have h1m : MemLp (fun _ : Euclid3 ↦ (1 : ℂ)) (pQ (qConj q))
      (volume.restrict (truncatedDomain Ω R)) := memLp_const 1
  have ht : Tendsto (fun n ↦ ∫ x in truncatedDomain Ω R, vn n x) atTop
      (𝓝 (∫ x in truncatedDomain Ω R, v x)) := by
    simpa only [mul_one] using tendsto_integral_mul_left_conj hq hvn hv h1m hvt
  have hzero : ∫ x in truncatedDomain Ω R, v x = 0 :=
    tendsto_nhds_unique ht (tendsto_const_nhds.congr fun n ↦ (hzm_n n).2.symm)
  exact isZeroMeanOn_iff.mpr ⟨hv.integrable (fact_pQ_ge_one hq.le).out, hzero⟩

/-! ### Section 2: Sobolev Bootstrap $H^2(\Omega_R) \to W^{2,q}(\Omega_R)$ for $q \ge 2$ -/

private lemma neumann_w2p_to_w2s {Ω : Set Euclid3} {R p s lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hp : 1 < p) (hs : 1 < s) (hgap : p⁻¹ < s⁻¹ + 1 / 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
      IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam g v Dv →
      HasWeakSpatialGradVec (truncatedDomain Ω R) Dv D2v →
      MemLp g (pQ p) (volume.restrict (truncatedDomain Ω R)) →
      MemLp v (pQ p) (volume.restrict (truncatedDomain Ω R)) →
      MemLp Dv (pQ p) (volume.restrict (truncatedDomain Ω R)) →
      MemLp D2v (pQ p) (volume.restrict (truncatedDomain Ω R)) →
      MemLp g (pQ s) (volume.restrict (truncatedDomain Ω R)) →
      MemLp v (pQ s) (volume.restrict (truncatedDomain Ω R)) ∧
        MemLp Dv (pQ s) (volume.restrict (truncatedDomain Ω R)) ∧
        MemLp D2v (pQ s) (volume.restrict (truncatedDomain Ω R)) ∧
        lpNorm v (pQ s) (volume.restrict (truncatedDomain Ω R)) +
          lpNorm Dv (pQ s) (volume.restrict (truncatedDomain Ω R)) +
          lpNorm D2v (pQ s) (volume.restrict (truncatedDomain Ω R)) ≤
          C * (lpNorm g (pQ s) (volume.restrict (truncatedDomain Ω R)) +
            lpNorm v (pQ p) (volume.restrict (truncatedDomain Ω R)) +
            lpNorm Dv (pQ p) (volume.restrict (truncatedDomain Ω R))) := by
  set ΩR := truncatedDomain Ω R
  set μ := volume.restrict ΩR
  obtain ⟨C_sob, hC_sob_pos, hSob⟩ :=
    exists_sobolev_embedding_truncatedDomain hΩ hR hcompl hp.le hs.le hgap
  obtain ⟨C_ap, hC_ap_pos, hAp⟩ := global_neumann_apriori_shift (lam := lam) hΩ hR hcompl hs
  refine ⟨C_ap * max 1 C_sob, by positivity,
    fun g v Dv D2v hsol hD2v_wk hgp hvp hDvp hD2vp hgs ↦ ?_⟩
  obtain ⟨hvs, hvs_bd⟩ := hSob v Dv hsol.hasWeakGrad hvp hDvp
  have hDvs : MemLp Dv (pQ s) μ := memLp_piLp_iff.mpr fun k ↦
    (hSob (fun x ↦ Dv x k) (fun x ↦ WithLp.toLp 2 fun l : Fin 3 ↦ D2v x (k, l))
      (fun l ↦ hD2v_wk k l) (memLp_piLp_apply hDvp k)
      (memLp_piLp_iff.mpr fun l ↦ memLp_piLp_apply hD2vp (k, l))).1
  have hD2vs : MemLp D2v (pQ s) μ :=
    global_neumann_compat_any_lam hΩ hR hcompl hp hs hsol hD2v_wk hgp hvp hDvp hD2vp hgs hvs hDvs
  have hap := hAp g v Dv D2v hsol hD2v_wk hgs hvs hDvs hD2vs
  have h0g : 0 ≤ lpNorm g (pQ s) μ := ENNReal.toReal_nonneg
  have h0v : 0 ≤ lpNorm v (pQ p) μ := ENNReal.toReal_nonneg
  have h0Dv : 0 ≤ lpNorm Dv (pQ p) μ := ENNReal.toReal_nonneg
  refine ⟨hvs, hDvs, hD2vs, hap.trans ?_⟩
  calc C_ap * (lpNorm g (pQ s) μ + lpNorm v (pQ s) μ)
      ≤ C_ap * (lpNorm g (pQ s) μ + C_sob * (lpNorm v (pQ p) μ + lpNorm Dv (pQ p) μ)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hvs_bd) hC_ap_pos.le
    _ ≤ C_ap * (max 1 C_sob * lpNorm g (pQ s) μ +
          max 1 C_sob * (lpNorm v (pQ p) μ + lpNorm Dv (pQ p) μ)) := by
          refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hC_ap_pos.le
          · exact le_mul_of_one_le_left h0g (le_max_left 1 C_sob)
          · exact mul_le_mul_of_nonneg_right (le_max_right 1 C_sob) (by linarith)
    _ = (C_ap * max 1 C_sob) * (lpNorm g (pQ s) μ + lpNorm v (pQ p) μ + lpNorm Dv (pQ p) μ) := by
          ring

private lemma neumann_h2_to_w2q_ge_two {Ω : Set Euclid3} {R q lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 2 ≤ q) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
      IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam g v Dv →
      HasWeakSpatialGradVec (truncatedDomain Ω R) Dv D2v →
      MemLp g (pQ q) (volume.restrict (truncatedDomain Ω R)) →
      MemLp v (pQ 2) (volume.restrict (truncatedDomain Ω R)) →
      MemLp Dv (pQ 2) (volume.restrict (truncatedDomain Ω R)) →
      MemLp D2v (pQ 2) (volume.restrict (truncatedDomain Ω R)) →
      MemLp v (pQ q) (volume.restrict (truncatedDomain Ω R)) ∧
        MemLp Dv (pQ q) (volume.restrict (truncatedDomain Ω R)) ∧
        MemLp D2v (pQ q) (volume.restrict (truncatedDomain Ω R)) ∧
        lpNorm v (pQ q) (volume.restrict (truncatedDomain Ω R)) +
          lpNorm Dv (pQ q) (volume.restrict (truncatedDomain Ω R)) +
          lpNorm D2v (pQ q) (volume.restrict (truncatedDomain Ω R)) ≤
          C * (lpNorm g (pQ q) (volume.restrict (truncatedDomain Ω R)) +
            lpNorm v (pQ 2) (volume.restrict (truncatedDomain Ω R)) +
            lpNorm Dv (pQ 2) (volume.restrict (truncatedDomain Ω R))) := by
  set ΩR := truncatedDomain Ω R
  set μ := volume.restrict ΩR
  have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  rcases le_or_gt q 4 with hq4 | hq4
  · have hgap : (2 : ℝ)⁻¹ < q⁻¹ + 1 / 3 := by
      have h1 : (4 : ℝ)⁻¹ ≤ q⁻¹ := inv_anti₀ (by linarith) hq4
      linarith
    obtain ⟨C, hC_pos, hstep⟩ :=
      neumann_w2p_to_w2s (lam := lam) hΩ hR hcompl (by norm_num) (by linarith) hgap
    refine ⟨C, hC_pos, fun g v Dv D2v hsol hD2v_wk hgq hv2 hDv2 hD2v2 ↦ ?_⟩
    have hg2 : MemLp g (pQ 2) μ := (lpNorm_mono_exp hsub (by norm_num) hq hgq).1
    exact hstep g v Dv D2v hsol hD2v_wk hg2 hv2 hDv2 hD2v2 hgq
  · obtain ⟨C₁, hC₁_pos, hstep1⟩ := neumann_w2p_to_w2s (lam := lam) hΩ hR hcompl
      (p := 2) (s := 4) (by norm_num) (by norm_num) (by norm_num)
    have hgap2 : (4 : ℝ)⁻¹ < q⁻¹ + 1 / 3 := by
      have hpos : (0 : ℝ) < q⁻¹ := inv_pos.mpr (by linarith)
      linarith
    obtain ⟨C₂, hC₂_pos, hstep2⟩ := neumann_w2p_to_w2s (lam := lam) hΩ hR hcompl
      (p := 4) (s := q) (by norm_num) (by linarith) hgap2
    let V4q : ℝ := (volume ΩR).toReal ^ ((4 : ℝ)⁻¹ - q⁻¹)
    have hV4q_nn : 0 ≤ V4q := Real.rpow_nonneg ENNReal.toReal_nonneg _
    refine ⟨C₂ * (1 + C₁ * max 1 V4q), by positivity,
      fun g v Dv D2v hsol hD2v_wk hgq hv2 hDv2 hD2v2 ↦ ?_⟩
    have hg2 : MemLp g (pQ 2) μ := (lpNorm_mono_exp hsub (by norm_num) hq hgq).1
    obtain ⟨hg4, hg4_le⟩ := lpNorm_mono_exp hsub (by norm_num : (1 : ℝ) ≤ 4) hq4.le hgq
    have hg4_le' : lpNorm g (pQ 4) μ ≤ V4q * lpNorm g (pQ q) μ := hg4_le
    obtain ⟨hv4, hDv4, hD2v4, hbd4⟩ := hstep1 g v Dv D2v hsol hD2v_wk hg2 hv2 hDv2 hD2v2 hg4
    obtain ⟨hvq, hDvq, hD2vq, hbdq⟩ := hstep2 g v Dv D2v hsol hD2v_wk hg4 hv4 hDv4 hD2v4 hgq
    refine ⟨hvq, hDvq, hD2vq, hbdq.trans ?_⟩
    have h0D2v4 : 0 ≤ lpNorm D2v (pQ 4) μ := ENNReal.toReal_nonneg
    have h0g : 0 ≤ lpNorm g (pQ q) μ := ENNReal.toReal_nonneg
    have h0v2 : 0 ≤ lpNorm v (pQ 2) μ := ENNReal.toReal_nonneg
    have h0Dv2 : 0 ≤ lpNorm Dv (pQ 2) μ := ENNReal.toReal_nonneg
    have hsum4 : lpNorm v (pQ 4) μ + lpNorm Dv (pQ 4) μ ≤
        C₁ * max 1 V4q * (lpNorm g (pQ q) μ + lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ) := by
      have h1 : lpNorm v (pQ 4) μ + lpNorm Dv (pQ 4) μ ≤
          C₁ * (V4q * lpNorm g (pQ q) μ + lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ) := by
        have h2 := mul_le_mul_of_nonneg_left
          (show lpNorm g (pQ 4) μ + lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ ≤
            V4q * lpNorm g (pQ q) μ + lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ by linarith [hg4_le'])
          hC₁_pos.le
        linarith
      have h2 : V4q * lpNorm g (pQ q) μ + lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ ≤
          max 1 V4q * (lpNorm g (pQ q) μ + lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ) := by
        have ha : V4q * lpNorm g (pQ q) μ ≤ max 1 V4q * lpNorm g (pQ q) μ :=
          mul_le_mul_of_nonneg_right (le_max_right 1 V4q) h0g
        have hb : lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ ≤
            max 1 V4q * (lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ) :=
          le_mul_of_one_le_left (by linarith) (le_max_left 1 V4q)
        linarith
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 hC₁_pos.le).trans_eq (by ring))
    have htot : lpNorm g (pQ q) μ + lpNorm v (pQ 4) μ + lpNorm Dv (pQ 4) μ ≤
        (1 + C₁ * max 1 V4q) * (lpNorm g (pQ q) μ + lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ) := by
      linarith
    exact (mul_le_mul_of_nonneg_left htot hC₂_pos.le).trans_eq (by ring)

private lemma exists_neumann_resolvent_w2q_ge_two {Ω : Set Euclid3} {R q lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 2 ≤ q) (hlam : 0 < lam) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ g : Euclid3 → ℂ, MemLp g (pQ q) μ →
      ∃ (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
        IsTruncatedNeumannResolvent ΩR lam g v Dv ∧ HasWeakSpatialGradVec ΩR Dv D2v ∧
        MemLp v (pQ q) μ ∧ MemLp Dv (pQ q) μ ∧ MemLp D2v (pQ q) μ ∧
        lpNorm v (pQ q) μ + lpNorm Dv (pQ q) μ + lpNorm D2v (pQ q) μ ≤ C * lpNorm g (pQ q) μ := by
  intro ΩR μ
  have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  obtain ⟨C₂, hC₂_pos, hh2⟩ := exists_h2_neumann_resolvent_l2 hΩ hR hcompl hlam
  obtain ⟨Cb, hCb_pos, hboot⟩ := neumann_h2_to_w2q_ge_two (lam := lam) hΩ hR hcompl hq
  let V2q : ℝ := (volume ΩR).toReal ^ ((2 : ℝ)⁻¹ - q⁻¹)
  have hV2q_nn : 0 ≤ V2q := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨Cb * (1 + C₂ * V2q), by positivity, fun g hgq ↦ ?_⟩
  obtain ⟨hg2, hg2_le⟩ := lpNorm_mono_exp hsub (by norm_num : (1 : ℝ) ≤ 2) hq hgq
  have hg2_le' : lpNorm g (pQ 2) μ ≤ V2q * lpNorm g (pQ q) μ := hg2_le
  obtain ⟨v, Dv, D2v, hsol, hD2v_wk, hv2, hDv2, hD2v2, hbd2⟩ := hh2 g hg2
  have hbd2' : lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ + lpNorm D2v (pQ 2) μ ≤
      C₂ * lpNorm g (pQ 2) μ := hbd2
  obtain ⟨hvq, hDvq, hD2vq, hbdq⟩ := hboot g v Dv D2v hsol hD2v_wk hgq hv2 hDv2 hD2v2
  refine ⟨v, Dv, D2v, hsol, hD2v_wk, hvq, hDvq, hD2vq, hbdq.trans ?_⟩
  have h0D2v2 : 0 ≤ lpNorm D2v (pQ 2) μ := ENNReal.toReal_nonneg
  have h1 : lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ ≤ C₂ * V2q * lpNorm g (pQ q) μ := by
    have h := mul_le_mul_of_nonneg_left hg2_le' hC₂_pos.le
    linarith
  have htot : lpNorm g (pQ q) μ + lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ ≤
      (1 + C₂ * V2q) * lpNorm g (pQ q) μ := by linarith
  exact (mul_le_mul_of_nonneg_left htot hCb_pos.le).trans_eq (by ring)

private lemma exists_pure_neumann_w2q_ge_two {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 2 ≤ q) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ g : Euclid3 → ℂ, MemLp g (pQ q) μ → IsZeroMeanOn ΩR g →
      ∃ (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
        IsTruncatedNeumannResolvent ΩR 0 g v Dv ∧ HasWeakSpatialGradVec ΩR Dv D2v ∧
        IsZeroMeanOn ΩR v ∧ MemLp v (pQ q) μ ∧ MemLp Dv (pQ q) μ ∧ MemLp D2v (pQ q) μ ∧
        lpNorm v (pQ q) μ + lpNorm Dv (pQ q) μ + lpNorm D2v (pQ q) μ ≤ C * lpNorm g (pQ q) μ := by
  intro ΩR μ
  have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
  obtain ⟨C₂, hC₂_pos, hh2⟩ := exists_h2_pure_neumann_l2 hΩ hR hcompl
  obtain ⟨Cb, hCb_pos, hboot⟩ := neumann_h2_to_w2q_ge_two (lam := 0) hΩ hR hcompl hq
  let V2q : ℝ := (volume ΩR).toReal ^ ((2 : ℝ)⁻¹ - q⁻¹)
  have hV2q_nn : 0 ≤ V2q := Real.rpow_nonneg ENNReal.toReal_nonneg _
  refine ⟨Cb * (1 + C₂ * V2q), by positivity, fun g hgq hgzm ↦ ?_⟩
  obtain ⟨hg2, hg2_le⟩ := lpNorm_mono_exp hsub (by norm_num : (1 : ℝ) ≤ 2) hq hgq
  have hg2_le' : lpNorm g (pQ 2) μ ≤ V2q * lpNorm g (pQ q) μ := hg2_le
  obtain ⟨v, Dv, D2v, hsol, hD2v_wk, hvzm, hv2, hDv2, hD2v2, hbd2⟩ := hh2 g hg2 hgzm
  have hbd2' : lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ + lpNorm D2v (pQ 2) μ ≤
      C₂ * lpNorm g (pQ 2) μ := hbd2
  obtain ⟨hvq, hDvq, hD2vq, hbdq⟩ := hboot g v Dv D2v hsol hD2v_wk hgq hv2 hDv2 hD2v2
  refine ⟨v, Dv, D2v, hsol, hD2v_wk, hvzm, hvq, hDvq, hD2vq, hbdq.trans ?_⟩
  have h0D2v2 : 0 ≤ lpNorm D2v (pQ 2) μ := ENNReal.toReal_nonneg
  have h1 : lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ ≤ C₂ * V2q * lpNorm g (pQ q) μ := by
    have h := mul_le_mul_of_nonneg_left hg2_le' hC₂_pos.le
    linarith
  have htot : lpNorm g (pQ q) μ + lpNorm v (pQ 2) μ + lpNorm Dv (pQ 2) μ ≤
      (1 + C₂ * V2q) * lpNorm g (pQ q) μ := by linarith
  exact (mul_le_mul_of_nonneg_left htot hCb_pos.le).trans_eq (by ring)

/-! ### Section 3: Uniqueness, $L^q$ Duality, and $W^{2,q}(\Omega_R)$ Resolvent ($\lambda > 0$) -/

private lemma neumann_l2_hom_energy_zero {Ω : Set Euclid3} {R lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hlam : 0 ≤ lam) {v : Euclid3 → ℂ} {Dv : Euclid3 → Vec3C}
    (hsol : IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam 0 v Dv)
    (hv : MemLp v (pQ 2) (volume.restrict (truncatedDomain Ω R)))
    (hDv : MemLp Dv (pQ 2) (volume.restrict (truncatedDomain Ω R))) :
    let μ := volume.restrict (truncatedDomain Ω R)
    (fun x ↦ lam * ‖v x‖ ^ 2 + ‖Dv x‖ ^ 2) =ᵐ[μ] 0 := by
  intro μ
  set ΩR := truncatedDomain Ω R
  have hvc : MemLp (fun x ↦ starRingEnd ℂ (v x)) (pQ (qConj 2)) μ := by
    have heq : qConj 2 = 2 := by norm_num
    rw [heq]; exact Complex.conjCLE.toContinuousLinearMap.comp_memLp' hv
  have hDvc : MemLp (fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦ starRingEnd ℂ (Dv x k))
      (pQ (qConj 2)) μ := by
    have heq : qConj 2 = 2 := by norm_num
    rw [heq]
    exact memLp_piLp_iff.mpr fun k ↦
      Complex.conjCLE.toContinuousLinearMap.comp_memLp' (memLp_piLp_apply hDv k)
  have htest := isTruncatedNeumannResolvent_test_w1p hΩ hR hcompl (by norm_num : (1 : ℝ) < 2)
    hsol MemLp.zero hv hDv (hasWeakGradScalarOn_conj hsol.hasWeakGrad) hvc hDvc
  simp only [Pi.zero_apply, zero_mul, integral_zero] at htest
  have hre_pt (x : Euclid3) : ((lam : ℂ) * v x * starRingEnd ℂ (v x) +
      ∑ k : Fin 3, Dv x k * starRingEnd ℂ (Dv x k)).re = lam * ‖v x‖ ^ 2 + ‖Dv x‖ ^ 2 := by
    have hmul (z : ℂ) : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, hmul (v x), Complex.add_re, ← Complex.ofReal_mul, Complex.ofReal_re,
      Complex.re_sum]
    congr 1
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [hmul, Complex.ofReal_re]
  have hint_c : Integrable (fun x ↦ (lam : ℂ) * v x * starRingEnd ℂ (v x) +
      ∑ k : Fin 3, Dv x k * starRingEnd ℂ (Dv x k)) μ := by
    have hq2 : (1 : ℝ) < 2 := by norm_num
    have h1 : Integrable (fun x ↦ (lam : ℂ) * v x * starRingEnd ℂ (v x)) μ :=
      ((integrable_mul_conj hq2 hv hvc).const_mul (lam : ℂ)).congr
        (Eventually.of_forall fun x ↦ by ring)
    have h2 : Integrable (fun x ↦ ∑ k : Fin 3, Dv x k * starRingEnd ℂ (Dv x k)) μ :=
      integrable_finsetSum Finset.univ fun k _ ↦
        integrable_mul_conj hq2 (memLp_piLp_apply hDv k) (memLp_piLp_apply hDvc k)
    exact h1.add h2
  have hint_r : Integrable (fun x ↦ lam * ‖v x‖ ^ 2 + ‖Dv x‖ ^ 2) μ :=
    (Complex.reCLM.integrable_comp hint_c).congr (Eventually.of_forall hre_pt)
  have hzero_int : ∫ x in ΩR, (lam * ‖v x‖ ^ 2 + ‖Dv x‖ ^ 2) = 0 := by
    have h := congrArg Complex.re htest
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c, Complex.zero_re] at h
    exact (integral_congr_ae (Eventually.of_forall hre_pt)).symm.trans h
  exact (integral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun x ↦ add_nonneg (mul_nonneg hlam (sq_nonneg _)) (sq_nonneg _))
    hint_r).mp hzero_int

private lemma neumann_resolvent_duality_bound_lt_two {Ω : Set Euclid3} {R q lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq1 : 1 < q) (hq2 : q < 2) (hlam : 0 < lam) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C),
      IsTruncatedNeumannResolvent ΩR lam g v Dv →
      MemLp g (pQ q) μ → MemLp v (pQ q) μ → MemLp Dv (pQ q) μ →
      lpNorm v (pQ q) μ ≤ C * lpNorm g (pQ q) μ := by
  intro ΩR μ
  have hq'_ge2 : 2 ≤ qConj q := (qConj_gt_two hq1 hq2).le
  obtain ⟨C', hC'_pos, hsolve'⟩ :=
    exists_neumann_resolvent_w2q_ge_two hΩ hR hcompl hq'_ge2 hlam
  refine ⟨C', hC'_pos, fun g v Dv hsol hg hv hDv ↦ ?_⟩
  refine lpNorm_le_of_dual_bound hq1 (mul_nonneg hC'_pos.le ENNReal.toReal_nonneg) hv ?_
  obtain ⟨hh_m, _, _⟩ := dualWitness_props hq1 hv
  obtain ⟨w, Dw, D2w, hw_sol, _, hw_m, hDw_m, _, hbd'⟩ := hsolve' (dualWitness q v) hh_m
  have hpair := neumann_duality_pairing hΩ hR hcompl hq1 hsol hw_sol hg hv hDv hh_m hw_m hDw_m
  have hw_le : lpNorm w (pQ (qConj q)) μ ≤ C' * lpNorm (dualWitness q v) (pQ (qConj q)) μ := by
    linarith [lpNorm_nonneg (f := Dw) (p := pQ (qConj q)) (μ := μ),
      lpNorm_nonneg (f := D2w) (p := pQ (qConj q)) (μ := μ)]
  rw [hpair]
  calc ‖∫ x in ΩR, g x * w x‖
      ≤ lpNorm g (pQ q) μ * lpNorm w (pQ (qConj q)) μ := norm_integral_mul_le hq1 hg hw_m
    _ ≤ lpNorm g (pQ q) μ * (C' * lpNorm (dualWitness q v) (pQ (qConj q)) μ) :=
        mul_le_mul_of_nonneg_left hw_le ENNReal.toReal_nonneg
    _ = C' * lpNorm g (pQ q) μ * lpNorm (dualWitness q v) (pQ (qConj q)) μ := by ring

/-- **$W^{1,q}(\Omega_R)$ uniqueness for the Neumann resolvent $(\lambda - \Delta) v = g$**
with $\lambda > 0$ and any $1 < q < \infty$. -/
theorem truncated_neumann_resolvent_unique {Ω : Set Euclid3} {R q lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 1 < q) (hlam : 0 < lam)
    {g v₁ v₂ : Euclid3 → ℂ} {Dv₁ Dv₂ : Euclid3 → Vec3C}
    (h1 : IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam g v₁ Dv₁)
    (h2 : IsTruncatedNeumannResolvent (truncatedDomain Ω R) lam g v₂ Dv₂)
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hv₁ : MemLp v₁ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hv₂ : MemLp v₂ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDv₁ : MemLp Dv₁ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDv₂ : MemLp Dv₂ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R))) :
    let μ := volume.restrict (truncatedDomain Ω R)
    v₁ =ᵐ[μ] v₂ ∧ Dv₁ =ᵐ[μ] Dv₂ := by
  intro μ
  set ΩR := truncatedDomain Ω R
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have hsub_sol : IsTruncatedNeumannResolvent ΩR lam 0
      (fun x ↦ v₁ x - v₂ x) (fun x ↦ Dv₁ x - Dv₂ x) := by
    have hs := isTruncatedNeumannResolvent_sub hq h1 h2 hg hg hv₁ hv₂ hDv₁ hDv₂
    rwa [show (fun x ↦ g x - g x) = (0 : Euclid3 → ℂ) from funext fun x ↦ sub_self (g x)] at hs
  have hv_zero : (fun x ↦ v₁ x - v₂ x) =ᵐ[μ] 0 := by
    rcases le_or_gt 2 q with hq2 | hq2
    · have hv2 := (lpNorm_mono_exp (truncatedDomain_subset_ball Ω R)
        (by norm_num : (1 : ℝ) ≤ 2) hq2 (hv₁.sub hv₂)).1
      have hDv2 := (lpNorm_mono_exp (truncatedDomain_subset_ball Ω R)
        (by norm_num : (1 : ℝ) ≤ 2) hq2 (hDv₁.sub hDv₂)).1
      have h0 := neumann_l2_hom_energy_zero hΩ hR hcompl hlam.le hsub_sol hv2 hDv2
      refine h0.mono fun x hx ↦ ?_
      simp only [Pi.zero_apply] at hx ⊢
      have hsq : ‖v₁ x - v₂ x‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖v₁ x - v₂ x‖, sq_nonneg ‖Dv₁ x - Dv₂ x‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    · obtain ⟨C, _, hbd⟩ := neumann_resolvent_duality_bound_lt_two hΩ hR hcompl hq hq2 hlam
      have hle := hbd 0 _ _ hsub_sol MemLp.zero (hv₁.sub hv₂) (hDv₁.sub hDv₂)
      simp only [lpNorm, eLpNorm_zero, ENNReal.toReal_zero, mul_zero] at hle
      exact ae_eq_zero_of_lpNorm_eq_zero hq.le (hv₁.sub hv₂)
        (le_antisymm hle ENNReal.toReal_nonneg)
  have hv_eq : v₁ =ᵐ[μ] v₂ := hv_zero.mono fun x hx ↦ sub_eq_zero.mp hx
  have hDv_eq : Dv₁ =ᵐ[μ] Dv₂ := by
    have hall : ∀ᵐ x ∂μ, ∀ k : Fin 3, Dv₁ x k = Dv₂ x k := ae_all_iff.mpr fun k ↦ by
      have h1k : HasComplexMultiIndexWeakDeriv ΩR (unitMultiIndex k) v₂ (fun x ↦ Dv₁ x k) :=
        (h1.hasWeakGrad k).congr_ae hv_eq EventuallyEq.rfl
      exact h1k.ae_eq hopen (h2.hasWeakGrad k)
    exact hall.mono fun x hx ↦ by ext k; exact hx k
  exact ⟨hv_eq, hDv_eq⟩

/-- **$W^{2,q}(\Omega_R)$ existence and bound for the Neumann resolvent $(\lambda - \Delta) v = g$**
for every $1 < q < \infty$ and $\lambda > 0$. -/
theorem exists_truncated_neumann_resolvent_w2q {Ω : Set Euclid3} {R q lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 1 < q) (hlam : 0 < lam) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ g : Euclid3 → ℂ, MemLp g (ENNReal.ofReal q) μ →
      ∃ (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
        IsTruncatedNeumannResolvent ΩR lam g v Dv ∧ HasWeakSpatialGradVec ΩR Dv D2v ∧
        MemLp v (ENNReal.ofReal q) μ ∧ MemLp Dv (ENNReal.ofReal q) μ ∧
        MemLp D2v (ENNReal.ofReal q) μ ∧
        lpNorm v (ENNReal.ofReal q) μ + lpNorm Dv (ENNReal.ofReal q) μ +
          lpNorm D2v (ENNReal.ofReal q) μ ≤ C * lpNorm g (ENNReal.ofReal q) μ := by
  intro ΩR μ
  rcases le_or_gt 2 q with hq2 | hq2
  · exact exists_neumann_resolvent_w2q_ge_two hΩ hR hcompl hq2 hlam
  · obtain ⟨Cd, hCd_pos, hdual⟩ :=
      neumann_resolvent_duality_bound_lt_two hΩ hR hcompl hq hq2 hlam
    obtain ⟨Cap, hCap_pos, hap⟩ := global_neumann_apriori_shift (lam := lam) hΩ hR hcompl hq
    obtain ⟨_, _, hh2⟩ := exists_h2_neumann_resolvent_l2 hΩ hR hcompl hlam
    have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
    let C : ℝ := Cap * (1 + Cd)
    have hC_pos : 0 < C := by positivity
    have hfull {f w : Euclid3 → ℂ} {Dw : Euclid3 → Vec3C} {D2w : Euclid3 → Mat3C}
        (hsol : IsTruncatedNeumannResolvent ΩR lam f w Dw)
        (hD2w_wk : HasWeakSpatialGradVec ΩR Dw D2w)
        (hf : MemLp f (pQ q) μ) (hw : MemLp w (pQ q) μ) (hDw : MemLp Dw (pQ q) μ)
        (hD2w : MemLp D2w (pQ q) μ) :
        lpNorm w (pQ q) μ + lpNorm Dw (pQ q) μ + lpNorm D2w (pQ q) μ ≤ C * lpNorm f (pQ q) μ := by
      have h1 := hap f w Dw D2w hsol hD2w_wk hf hw hDw hD2w
      have h2 := hdual f w Dw hsol hf hw hDw
      calc lpNorm w (pQ q) μ + lpNorm Dw (pQ q) μ + lpNorm D2w (pQ q) μ
          ≤ Cap * (lpNorm f (pQ q) μ + lpNorm w (pQ q) μ) := h1
        _ ≤ Cap * (lpNorm f (pQ q) μ + Cd * lpNorm f (pQ q) μ) :=
            mul_le_mul_of_nonneg_left (by linarith) hCap_pos.le
        _ = C * lpNorm f (pQ q) μ := by dsimp only [C]; ring
    refine ⟨C, hC_pos, fun g hg ↦ ?_⟩
    obtain ⟨gn, hgn_2, hgn_q, hgt⟩ := exists_truncation_l2_approx hg
    choose vn Dvn D2vn hsol_n hD2_n hv2_n hDv2_n hD2v2_n _ using fun n ↦ hh2 (gn n) (hgn_2 n)
    have hvq_n (n : ℕ) : MemLp (vn n) (pQ q) μ := (lpNorm_mono_exp hsub hq.le hq2.le (hv2_n n)).1
    have hDvq_n (n : ℕ) : MemLp (Dvn n) (pQ q) μ :=
      (lpNorm_mono_exp hsub hq.le hq2.le (hDv2_n n)).1
    have hD2vq_n (n : ℕ) : MemLp (D2vn n) (pQ q) μ :=
      (lpNorm_mono_exp hsub hq.le hq2.le (hD2v2_n n)).1
    have hdiff (m n : ℕ) :
        lpNorm (fun x ↦ vn m x - vn n x) (pQ q) μ +
          lpNorm (fun x ↦ Dvn m x - Dvn n x) (pQ q) μ +
          lpNorm (fun x ↦ D2vn m x - D2vn n x) (pQ q) μ ≤
        C * lpNorm (fun x ↦ gn m x - gn n x) (pQ q) μ :=
      hfull (isTruncatedNeumannResolvent_sub hq (hsol_n m) (hsol_n n) (hgn_q m) (hgn_q n)
          (hvq_n m) (hvq_n n) (hDvq_n m) (hDvq_n n))
        ((hD2_n m).sub (hD2_n n)) ((hgn_q m).sub (hgn_q n)) ((hvq_n m).sub (hvq_n n))
        ((hDvq_n m).sub (hDvq_n n)) ((hD2vq_n m).sub (hD2vq_n n))
    have hbd_n (n : ℕ) : lpNorm (vn n) (pQ q) μ + lpNorm (Dvn n) (pQ q) μ +
        lpNorm (D2vn n) (pQ q) μ ≤ C * lpNorm (gn n) (pQ q) μ :=
      hfull (hsol_n n) (hD2_n n) (hgn_q n) (hvq_n n) (hDvq_n n) (hD2vq_n n)
    obtain ⟨v, Dv, D2v, hsol, hD2v_wk, hv_m, hDv_m, hD2v_m, _, hbd⟩ :=
      cauchy_limit_neumann_w2q hq hC_pos hg hgn_q hvq_n hDvq_n hD2vq_n hsol_n hD2_n hgt hdiff hbd_n
    exact ⟨v, Dv, D2v, hsol, hD2v_wk, hv_m, hDv_m, hD2v_m, hbd⟩

/-- **Global $W^{2,q}(\Omega_R)$ a priori estimate for the Neumann resolvent
$(\lambda - \Delta) v = g$** for every $1 < q < \infty$ and $\lambda > 0$. -/
theorem truncated_neumann_resolvent_apriori_w2q {Ω : Set Euclid3} {R q lam : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 1 < q) (hlam : 0 < lam) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
      IsTruncatedNeumannResolvent ΩR lam g v Dv →
      HasWeakSpatialGradVec ΩR Dv D2v →
      MemLp g (ENNReal.ofReal q) μ → MemLp v (ENNReal.ofReal q) μ →
      MemLp Dv (ENNReal.ofReal q) μ → MemLp D2v (ENNReal.ofReal q) μ →
      lpNorm v (ENNReal.ofReal q) μ + lpNorm Dv (ENNReal.ofReal q) μ +
        lpNorm D2v (ENNReal.ofReal q) μ ≤ C * lpNorm g (ENNReal.ofReal q) μ := by
  intro ΩR μ
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  obtain ⟨C, hC_pos, hex⟩ := exists_truncated_neumann_resolvent_w2q hΩ hR hcompl hq hlam
  refine ⟨C, hC_pos, fun g v Dv D2v hsol hD2v_wk hg hv hDv _ ↦ ?_⟩
  obtain ⟨w, Dw, D2w, hw_sol, hD2w_wk, hw_m, hDw_m, _, hbd⟩ := hex g hg
  obtain ⟨hv_ae, hDv_ae⟩ :=
    truncated_neumann_resolvent_unique hΩ hR hcompl hq hlam hsol hw_sol hg hv hw_m hDv hDw_m
  have hD2_ae : D2v =ᵐ[μ] D2w :=
    (hD2v_wk.congr_ae hDv_ae EventuallyEq.rfl).ae_eq hopen hD2w_wk
  rw [lpNorm_congr_ae hv_ae, lpNorm_congr_ae hDv_ae, lpNorm_congr_ae hD2_ae]
  exact hbd

/-! ### Section 4: Uniqueness and Full $W^{2,q}(\Omega_R)$ Pure Neumann Solver ($\lambda = 0$) -/

private lemma pure_neumann_duality_bound_lt_two {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq1 : 1 < q) (hq2 : q < 2) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ (g v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C),
      IsTruncatedNeumannResolvent ΩR 0 g v Dv → IsZeroMeanOn ΩR v →
      MemLp g (pQ q) μ → MemLp v (pQ q) μ → MemLp Dv (pQ q) μ →
      lpNorm v (pQ q) μ ≤ C * lpNorm g (pQ q) μ := by
  intro ΩR μ
  have : IsFiniteMeasure μ := isFiniteMeasure_truncated
  have hq'_gt1 : 1 < qConj q := qConj_gt_one hq1
  have hq'_ge2 : 2 ≤ qConj q := (qConj_gt_two hq1 hq2).le
  obtain ⟨C', hC'_pos, hsolve'⟩ := exists_pure_neumann_w2q_ge_two hΩ hR hcompl hq'_ge2
  refine ⟨2 * C', by positivity, fun g v Dv hsol hv_zm hg hv hDv ↦ ?_⟩
  refine lpNorm_le_of_dual_bound hq1 (mul_nonneg (by positivity) ENNReal.toReal_nonneg) hv ?_
  obtain ⟨hh_m, _, _⟩ := dualWitness_props hq1 hv
  set h := dualWitness q v
  set c : ℂ := ((volume ΩR).toReal : ℂ)⁻¹ * ∫ x in ΩR, h x
  set h₀ : Euclid3 → ℂ := fun x ↦ h x - c
  obtain ⟨hh₀_zm, hh₀_m, hh₀_le⟩ := subtract_mean_props hΩ hR hcompl hq'_gt1 hh_m
  obtain ⟨w, Dw, D2w, hw_sol, _, _, hw_m, hDw_m, _, hbd'⟩ := hsolve' h₀ hh₀_m hh₀_zm
  have hint_eq : ∫ x in ΩR, v x * h x = ∫ x in ΩR, v x * h₀ x := by
    have hsub_i : (∫ x in ΩR, v x * h₀ x) =
        (∫ x in ΩR, v x * h x) - (∫ x in ΩR, v x * c) := by
      have hi1 := integrable_mul_conj hq1 hv hh_m
      have hi2 := integrable_mul_conj hq1 hv (memLp_const c)
      rw [← integral_sub hi1 hi2]
      exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [h₀]; ring)
    have hvc0 : ∫ x in ΩR, v x * c = 0 := by
      rw [integral_mul_const, hv_zm.2, zero_mul]
    rw [hsub_i, hvc0, sub_zero]
  have hpair := neumann_duality_pairing hΩ hR hcompl hq1 hsol hw_sol hg hv hDv hh₀_m hw_m hDw_m
  have hw_le : lpNorm w (pQ (qConj q)) μ ≤ 2 * C' * lpNorm h (pQ (qConj q)) μ := by
    have h3 : lpNorm w (pQ (qConj q)) μ ≤ C' * lpNorm h₀ (pQ (qConj q)) μ := by
      linarith [lpNorm_nonneg (f := Dw) (p := pQ (qConj q)) (μ := μ),
        lpNorm_nonneg (f := D2w) (p := pQ (qConj q)) (μ := μ)]
    exact h3.trans ((mul_le_mul_of_nonneg_left hh₀_le hC'_pos.le).trans_eq (by ring))
  rw [hint_eq, hpair]
  calc ‖∫ x in ΩR, g x * w x‖
      ≤ lpNorm g (pQ q) μ * lpNorm w (pQ (qConj q)) μ := norm_integral_mul_le hq1 hg hw_m
    _ ≤ lpNorm g (pQ q) μ * (2 * C' * lpNorm h (pQ (qConj q)) μ) :=
        mul_le_mul_of_nonneg_left hw_le ENNReal.toReal_nonneg
    _ = 2 * C' * lpNorm g (pQ q) μ * lpNorm h (pQ (qConj q)) μ := by ring

/-- **$W^{1,q}(\Omega_R)$ uniqueness for the zero-mean pure Neumann problem $-\Delta v = g$**
for any $1 < q < \infty$. -/
theorem truncated_pure_neumann_unique {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 1 < q)
    {g v₁ v₂ : Euclid3 → ℂ} {Dv₁ Dv₂ : Euclid3 → Vec3C}
    (h1 : IsTruncatedNeumannResolvent (truncatedDomain Ω R) 0 g v₁ Dv₁)
    (h2 : IsTruncatedNeumannResolvent (truncatedDomain Ω R) 0 g v₂ Dv₂)
    (hzm₁ : IsZeroMeanOn (truncatedDomain Ω R) v₁)
    (hzm₂ : IsZeroMeanOn (truncatedDomain Ω R) v₂)
    (hg : MemLp g (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hv₁ : MemLp v₁ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hv₂ : MemLp v₂ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDv₁ : MemLp Dv₁ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R)))
    (hDv₂ : MemLp Dv₂ (ENNReal.ofReal q) (volume.restrict (truncatedDomain Ω R))) :
    let μ := volume.restrict (truncatedDomain Ω R)
    v₁ =ᵐ[μ] v₂ ∧ Dv₁ =ᵐ[μ] Dv₂ := by
  intro μ
  set ΩR := truncatedDomain Ω R
  have hopen : IsOpen ΩR := isOpen_truncatedDomain hΩ.isOpen R
  have hsub_sol : IsTruncatedNeumannResolvent ΩR 0 0
      (fun x ↦ v₁ x - v₂ x) (fun x ↦ Dv₁ x - Dv₂ x) := by
    have hs := isTruncatedNeumannResolvent_sub hq h1 h2 hg hg hv₁ hv₂ hDv₁ hDv₂
    rwa [show (fun x ↦ g x - g x) = (0 : Euclid3 → ℂ) from funext fun x ↦ sub_self (g x)] at hs
  have hsub_zm : IsZeroMeanOn ΩR (fun x ↦ v₁ x - v₂ x) :=
    isZeroMeanOn_iff.mpr ⟨hzm₁.1.sub hzm₂.1, by
      rw [integral_sub hzm₁.1 hzm₂.1, hzm₁.2, hzm₂.2, sub_self]⟩
  have hv_zero : (fun x ↦ v₁ x - v₂ x) =ᵐ[μ] 0 := by
    rcases le_or_gt 2 q with hq2 | hq2
    · have hv2 := (lpNorm_mono_exp (truncatedDomain_subset_ball Ω R)
        (by norm_num : (1 : ℝ) ≤ 2) hq2 (hv₁.sub hv₂)).1
      have hDv2 := (lpNorm_mono_exp (truncatedDomain_subset_ball Ω R)
        (by norm_num : (1 : ℝ) ≤ 2) hq2 (hDv₁.sub hDv₂)).1
      have h0 := neumann_l2_hom_energy_zero hΩ hR hcompl le_rfl hsub_sol hv2 hDv2
      have hDv_zero : (fun x ↦ Dv₁ x - Dv₂ x) =ᵐ[μ] 0 := h0.mono fun x hx ↦ by
        simp only [Pi.zero_apply, zero_mul, zero_add] at hx ⊢
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
      obtain ⟨C_PW, _, hPW⟩ :=
        exists_poincare_wirtinger_truncatedDomain hΩ hR hcompl (q := 2) (by norm_num)
      have hpw := hPW _ _ hsub_sol.hasWeakGrad hsub_zm hv2 hDv2
      have hD0 : lpNorm (fun x ↦ Dv₁ x - Dv₂ x) (pQ 2) μ = 0 := by
        rw [lpNorm_congr_ae hDv_zero]; simp [lpNorm]
      rw [hD0, mul_zero] at hpw
      exact ae_eq_zero_of_lpNorm_eq_zero (by norm_num) hv2 (le_antisymm hpw ENNReal.toReal_nonneg)
    · obtain ⟨C, _, hbd⟩ := pure_neumann_duality_bound_lt_two hΩ hR hcompl hq hq2
      have hle := hbd 0 _ _ hsub_sol hsub_zm MemLp.zero (hv₁.sub hv₂) (hDv₁.sub hDv₂)
      simp only [lpNorm, eLpNorm_zero, ENNReal.toReal_zero, mul_zero] at hle
      exact ae_eq_zero_of_lpNorm_eq_zero hq.le (hv₁.sub hv₂)
        (le_antisymm hle ENNReal.toReal_nonneg)
  have hv_eq : v₁ =ᵐ[μ] v₂ := hv_zero.mono fun x hx ↦ sub_eq_zero.mp hx
  have hDv_eq : Dv₁ =ᵐ[μ] Dv₂ := by
    have hall : ∀ᵐ x ∂μ, ∀ k : Fin 3, Dv₁ x k = Dv₂ x k := ae_all_iff.mpr fun k ↦ by
      have h1k : HasComplexMultiIndexWeakDeriv ΩR (unitMultiIndex k) v₂ (fun x ↦ Dv₁ x k) :=
        (h1.hasWeakGrad k).congr_ae hv_eq EventuallyEq.rfl
      exact h1k.ae_eq hopen (h2.hasWeakGrad k)
    exact hall.mono fun x hx ↦ by ext k; exact hx k
  exact ⟨hv_eq, hDv_eq⟩

/-- **$W^{2,q}(\Omega_R)$ existence and bound for the zero-mean pure Neumann problem
$-\Delta v = g$** for every $1 < q < \infty$. -/
theorem exists_truncated_pure_neumann_w2q {Ω : Set Euclid3} {R q : ℝ}
    (hΩ : IsExteriorCkHolderDomain 1 1 Ω) (hR : 0 < R) (hcompl : Ωᶜ ⊆ ball 0 R)
    (hq : 1 < q) :
    let ΩR := truncatedDomain Ω R
    let μ := volume.restrict ΩR
    ∃ C : ℝ, 0 < C ∧ ∀ g : Euclid3 → ℂ, MemLp g (ENNReal.ofReal q) μ → IsZeroMeanOn ΩR g →
      ∃ (v : Euclid3 → ℂ) (Dv : Euclid3 → Vec3C) (D2v : Euclid3 → Mat3C),
        IsTruncatedNeumannResolvent ΩR 0 g v Dv ∧ HasWeakSpatialGradVec ΩR Dv D2v ∧
        IsZeroMeanOn ΩR v ∧
        MemLp v (ENNReal.ofReal q) μ ∧ MemLp Dv (ENNReal.ofReal q) μ ∧
        MemLp D2v (ENNReal.ofReal q) μ ∧
        lpNorm v (ENNReal.ofReal q) μ + lpNorm Dv (ENNReal.ofReal q) μ +
          lpNorm D2v (ENNReal.ofReal q) μ ≤ C * lpNorm g (ENNReal.ofReal q) μ := by
  intro ΩR μ
  rcases le_or_gt 2 q with hq2 | hq2
  · exact exists_pure_neumann_w2q_ge_two hΩ hR hcompl hq2
  · obtain ⟨Cd, hCd_pos, hdual⟩ := pure_neumann_duality_bound_lt_two hΩ hR hcompl hq hq2
    obtain ⟨Cap, hCap_pos, hap⟩ := global_neumann_apriori_shift (lam := 0) hΩ hR hcompl hq
    obtain ⟨_, _, hh2⟩ := exists_h2_pure_neumann_l2 hΩ hR hcompl
    have hsub : ΩR ⊆ ball 0 R := truncatedDomain_subset_ball Ω R
    let C : ℝ := Cap * (1 + Cd)
    have hC_pos : 0 < C := by positivity
    have hfull {f w : Euclid3 → ℂ} {Dw : Euclid3 → Vec3C} {D2w : Euclid3 → Mat3C}
        (hsol : IsTruncatedNeumannResolvent ΩR 0 f w Dw) (hD2w_wk : HasWeakSpatialGradVec ΩR Dw D2w)
        (hw_zm : IsZeroMeanOn ΩR w) (hf : MemLp f (pQ q) μ) (hw : MemLp w (pQ q) μ)
        (hDw : MemLp Dw (pQ q) μ) (hD2w : MemLp D2w (pQ q) μ) :
        lpNorm w (pQ q) μ + lpNorm Dw (pQ q) μ + lpNorm D2w (pQ q) μ ≤ C * lpNorm f (pQ q) μ := by
      have h1 := hap f w Dw D2w hsol hD2w_wk hf hw hDw hD2w
      have h2 := hdual f w Dw hsol hw_zm hf hw hDw
      calc lpNorm w (pQ q) μ + lpNorm Dw (pQ q) μ + lpNorm D2w (pQ q) μ
          ≤ Cap * (lpNorm f (pQ q) μ + lpNorm w (pQ q) μ) := h1
        _ ≤ Cap * (lpNorm f (pQ q) μ + Cd * lpNorm f (pQ q) μ) :=
            mul_le_mul_of_nonneg_left (by linarith) hCap_pos.le
        _ = C * lpNorm f (pQ q) μ := by dsimp only [C]; ring
    refine ⟨C, hC_pos, fun g hg hgzm ↦ ?_⟩
    obtain ⟨gn, hgn_2, hgn_q, hgn_zm, hgt⟩ :=
      exists_truncation_l2_approx_zeroMean hΩ hR hcompl hq hg hgzm
    choose vn Dvn D2vn hsol_n hD2_n hzm_n hv2_n hDv2_n hD2v2_n _ using
      fun n ↦ hh2 (gn n) (hgn_2 n) (hgn_zm n)
    have hvq_n (n : ℕ) : MemLp (vn n) (pQ q) μ := (lpNorm_mono_exp hsub hq.le hq2.le (hv2_n n)).1
    have hDvq_n (n : ℕ) : MemLp (Dvn n) (pQ q) μ :=
      (lpNorm_mono_exp hsub hq.le hq2.le (hDv2_n n)).1
    have hD2vq_n (n : ℕ) : MemLp (D2vn n) (pQ q) μ :=
      (lpNorm_mono_exp hsub hq.le hq2.le (hD2v2_n n)).1
    have hdiff (m n : ℕ) :
        lpNorm (fun x ↦ vn m x - vn n x) (pQ q) μ +
          lpNorm (fun x ↦ Dvn m x - Dvn n x) (pQ q) μ +
          lpNorm (fun x ↦ D2vn m x - D2vn n x) (pQ q) μ ≤
        C * lpNorm (fun x ↦ gn m x - gn n x) (pQ q) μ :=
      hfull (isTruncatedNeumannResolvent_sub hq (hsol_n m) (hsol_n n) (hgn_q m) (hgn_q n)
          (hvq_n m) (hvq_n n) (hDvq_n m) (hDvq_n n))
        ((hD2_n m).sub (hD2_n n))
        (isZeroMeanOn_iff.mpr ⟨(hzm_n m).1.sub (hzm_n n).1, by
          rw [integral_sub (hzm_n m).1 (hzm_n n).1, (hzm_n m).2, (hzm_n n).2, sub_self]⟩)
        ((hgn_q m).sub (hgn_q n)) ((hvq_n m).sub (hvq_n n))
        ((hDvq_n m).sub (hDvq_n n)) ((hD2vq_n m).sub (hD2vq_n n))
    have hbd_n (n : ℕ) : lpNorm (vn n) (pQ q) μ + lpNorm (Dvn n) (pQ q) μ +
        lpNorm (D2vn n) (pQ q) μ ≤ C * lpNorm (gn n) (pQ q) μ :=
      hfull (hsol_n n) (hD2_n n) (hzm_n n) (hgn_q n) (hvq_n n) (hDvq_n n) (hD2vq_n n)
    obtain ⟨v, Dv, D2v, hsol, hD2v_wk, hv_m, hDv_m, hD2v_m, hvt, hbd⟩ :=
      cauchy_limit_neumann_w2q hq hC_pos hg hgn_q hvq_n hDvq_n hD2vq_n hsol_n hD2_n hgt hdiff hbd_n
    exact ⟨v, Dv, D2v, hsol, hD2v_wk, isZeroMeanOn_of_lp_tendsto hq hvq_n hv_m hzm_n hvt,
      hv_m, hDv_m, hD2v_m, hbd⟩

end TruncatedNeumannLp

end TauCeti.PDE

end
