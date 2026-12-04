/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearPotentialPDE.TruncationEnergy

import PaperLib.MeasureTheory.Function.VitaliConvergence

/-!
# Strong `L^p` Truncation-Gradient Convergence and Quasi-Everywhere Stability

This module proves strong `L^p(Ω)` convergence of truncation gradients and extracts a canonical
Borel `EReal`-valued limit with diffuse-measure a.e. finiteness and convergence for sequences of
signed renormalized $p$-Laplace solutions in the Dal Maso–Murat–Orsina–Prignet renormalized
stability proof, building on `PaperLib.Analysis.NonlinearPotentialPDE.TruncationEnergy`.

## Main declarations

* `TauCeti.PDE.tendsto_gradTrunc_Lp_of_gradConvLimit`: combines the localized singular-support
  energy bounds (`exists_cutoff_energy_le` on both signs via
  `isSignedRenormalizedPLaplaceSol_neg`), the away-from-singular-support bound
  (`eventually_energy_away_from_cutoffs`), and the Riesz–Scheffé–Fatou lemma to prove strong
  `L^p(Ω)` convergence `∇T_k(u_{L.φ n}) → L.gradTruncLim k` for every `k > 0`.
* `TauCeti.PDE.StrongTruncLimit`: bundled limit structure carrying a fast subsequence `φ`, the
  canonical Borel limit `u`, generalized gradient `gradU`, truncation gradients `gradTrunc`,
  strong `L^p(Ω)` truncation and gradient convergence, weak `L^{p'}` truncation-flux convergence,
  `ν`-a.e. finiteness and convergence for every finite `p`-capacity diffuse measure `ν`, and
  strong `L^r(Ω)` flux convergence for `1 ≤ r < N / (N - 1)`.
* `TauCeti.PDE.exists_strongTruncLimit`: constructs a `StrongTruncLimit` from a `GradConvLimit`
  and the stability hypotheses.
-/

public section
noncomputable section

open Bornology Filter Function MeasureTheory Metric Module Set TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

open PaperLib.Analysis.NonlinearPotentialPDE PaperLib.MeasureTheory

/-! ### 1. Elementary Helpers: Convex Power Bound, Cutoff Integral, Riesz–Scheffé–Fatou -/

section Helpers

variable {N : ℕ}

private lemma add_rpow_le_two_rpow_mul {r a b : ℝ} (hr : 1 < r) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ r ≤ 2 ^ (r - 1) * (a ^ r + b ^ r) := by
  have hconv := (convexOn_rpow hr.le).2 ha hb (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hconv
  have h1 : (a + b) ^ r = 2 ^ r * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ r := by
    rw [← Real.mul_rpow zero_le_two (by positivity)]; congr 1; ring
  rw [h1]
  calc 2 ^ r * ((1 / 2 : ℝ) * a + (1 / 2 : ℝ) * b) ^ r
      ≤ 2 ^ r * ((1 / 2 : ℝ) * a ^ r + (1 / 2 : ℝ) * b ^ r) :=
        mul_le_mul_of_nonneg_left hconv (by positivity)
    _ = 2 ^ (r - 1) * (a ^ r + b ^ r) := by
        rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring

private lemma integrable_norm_rpow_of_memLp {r : ℝ} (hr : 0 < r)
    {Ω : Set (EuclideanSpace ℝ (Fin N))}
    {v : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hv : MemLp v (ENNReal.ofReal r) (volume.restrict Ω)) :
    Integrable (fun x ↦ ‖v x‖ ^ r) (volume.restrict Ω) := by
  simpa [ENNReal.toReal_ofReal hr.le] using
    hv.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top

private lemma exists_gradient_bound_of_hasCompactSupport
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ_cd : ContDiff ℝ 1 ψ) (hψ_cs : HasCompactSupport ψ) :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ x, ‖gradient ψ x‖ ≤ G := by
  obtain ⟨G₀, hG₀⟩ := hψ_cs.exists_bound_of_continuousOn
    (hψ_cd.continuous_gradient one_ne_zero).continuousOn
  refine ⟨max G₀ 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport ψ
  · exact (hG₀ x hx).trans (le_max_left _ _)
  · rw [gradient, fderiv_of_notMem_tsupport ℝ hx, map_zero, norm_zero]
    exact le_max_right _ _

private lemma integral_le_measure_diff_of_eq_zero_on_compact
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
      rw [Real.norm_eq_abs, abs_of_nonneg (hf_rng x).1]
      exact (hf_rng x).2)
  have hind_int : IntegrableOn ((Ω \ K).indicator (fun _ ↦ (1 : ℝ))) Ω μ :=
    h1_int.indicator hdiff_m
  calc ∫ x in Ω, f x ∂μ
      ≤ ∫ x in Ω, (Ω \ K).indicator (fun _ ↦ (1 : ℝ)) x ∂μ :=
        setIntegral_mono_on hf_int hind_int hΩ.measurableSet fun x hxΩ ↦ by
          by_cases hxK : x ∈ K
          · have hnot : x ∉ Ω \ K := fun h ↦ h.2 hxK
            rw [hf_K x hxK, indicator_of_notMem hnot]
          · have hmem : x ∈ Ω \ K := ⟨hxΩ, hxK⟩
            rw [indicator_of_mem hmem]; exact (hf_rng x).2
    _ = (μ (Ω \ K)).toReal := by
        rw [setIntegral_indicator hdiff_m, inter_eq_right.mpr (show Ω \ K ⊆ Ω from fun _ h ↦ h.1),
          setIntegral_const, smul_eq_mul, mul_one, Measure.real]

/-- Riesz–Scheffé–Fatou lemma in `L^p(Ω)` (`1 < p`): a.e. convergence together with an asymptotic
upper bound on the `L^p` energies implies strong `L^p(Ω)` convergence. -/
private lemma tendsto_eLpNorm_zero_of_ae_and_limsup {p : ℝ} (hp1 : 1 < p)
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
  have h2p_eq : (2 : ℝ) ^ (p - 1) * 2 = 2 ^ p := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  let h : ℕ → EuclideanSpace ℝ (Fin N) → ℝ := fun n x ↦
    2 ^ (p - 1) * (‖gSeq n x‖ ^ p + ‖g x‖ ^ p) - ‖gSeq n x - g x‖ ^ p
  have hh_nn : ∀ n x, 0 ≤ h n x := fun n x ↦ by
    dsimp only [h]
    have h1 : ‖gSeq n x - g x‖ ^ p ≤ (‖gSeq n x‖ + ‖g x‖) ^ p :=
      Real.rpow_le_rpow (norm_nonneg _) (norm_sub_le _ _) hp0.le
    have h2 := add_rpow_le_two_rpow_mul hp1 (norm_nonneg (gSeq n x)) (norm_nonneg (g x))
    linarith
  have hg_int : Integrable (fun x ↦ ‖g x‖ ^ p) (volume.restrict Ω) :=
    integrable_norm_rpow_of_memLp hp0 hg
  have hgn_int : ∀ n, Integrable (fun x ↦ ‖gSeq n x‖ ^ p) (volume.restrict Ω) :=
    fun n ↦ integrable_norm_rpow_of_memLp hp0 (hgSeq n)
  have hdiff_lp : ∀ n, MemLp (fun x ↦ gSeq n x - g x) (ENNReal.ofReal p) (volume.restrict Ω) :=
    fun n ↦ (hgSeq n).sub hg
  have hdiff_int : ∀ n, Integrable (fun x ↦ ‖gSeq n x - g x‖ ^ p) (volume.restrict Ω) :=
    fun n ↦ integrable_norm_rpow_of_memLp hp0 (hdiff_lp n)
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
    have hnp : Tendsto (fun n ↦ ‖gSeq n x‖ ^ p) atTop (𝓝 (‖g x‖ ^ p)) :=
      (hx.norm).rpow_const (Or.inr hp0.le)
    have hdp : Tendsto (fun n ↦ ‖gSeq n x - g x‖ ^ p) atTop (𝓝 0) := by
      have h1 := ((hx.sub (tendsto_const_nhds (x := g x))).norm).rpow_const (p := p) (Or.inr hp0.le)
      simpa [Real.zero_rpow hp0.ne'] using h1
    have hlim : 2 ^ (p - 1) * (‖g x‖ ^ p + ‖g x‖ ^ p) - 0 = 2 ^ p * ‖g x‖ ^ p := by
      calc 2 ^ (p - 1) * (‖g x‖ ^ p + ‖g x‖ ^ p) - 0
          = (2 ^ (p - 1) * 2) * ‖g x‖ ^ p := by ring
        _ = 2 ^ p * ‖g x‖ ^ p := by rw [h2p_eq]
    rw [← hlim]
    exact ((hnp.add tendsto_const_nhds).const_mul (2 ^ (p - 1))).sub hdp
  have hfatou : ENNReal.ofReal (2 ^ p * ∫ x in Ω, ‖g x‖ ^ p ∂volume) ≤
      liminf (fun n ↦ ENNReal.ofReal (∫ x in Ω, h n x ∂volume)) atTop := by
    have hlim_ae : (fun x ↦ ENNReal.ofReal (2 ^ p * ‖g x‖ ^ p)) =ᵐ[volume.restrict Ω]
        fun x ↦ liminf (fun n ↦ ENNReal.ofReal (h n x)) atTop := by
      filter_upwards [hh_ae] with x hx
      exact ((ENNReal.continuous_ofReal.continuousAt.tendsto.comp hx).liminf_eq).symm
    have hl1 : ENNReal.ofReal (2 ^ p * ∫ x in Ω, ‖g x‖ ^ p ∂volume) =
        ∫⁻ x in Ω, ENNReal.ofReal (2 ^ p * ‖g x‖ ^ p) ∂volume := by
      rw [← integral_const_mul]
      exact ofReal_integral_eq_lintegral_ofReal (hg_int.const_mul _)
        (Eventually.of_forall fun x ↦ by positivity)
    have hl2 : ∀ n, ENNReal.ofReal (∫ x in Ω, h n x ∂volume) =
        ∫⁻ x in Ω, ENNReal.ofReal (h n x) ∂volume := fun n ↦
      ofReal_integral_eq_lintegral_ofReal (hh_int n) (Eventually.of_forall (hh_nn n))
    rw [hl1, lintegral_congr_ae hlim_ae]
    simp_rw [hl2]
    exact lintegral_liminf_le' fun n ↦ (hh_int n).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hdiff_zero : Tendsto (fun n ↦ ∫ x in Ω, ‖gSeq n x - g x‖ ^ p ∂volume) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    set δ : ℝ := ε / (2 ^ (p - 1) + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    have hev_low : ∀ᶠ n in atTop,
        2 ^ p * (∫ x in Ω, ‖g x‖ ^ p ∂volume) - δ ≤ ∫ x in Ω, h n x ∂volume := by
      by_cases hle : 2 ^ p * (∫ x in Ω, ‖g x‖ ^ p ∂volume) ≤ δ
      · exact Eventually.of_forall fun n ↦
          le_trans (by linarith) (integral_nonneg (hh_nn n))
      · push Not at hle
        have hlt : ENNReal.ofReal (2 ^ p * (∫ x in Ω, ‖g x‖ ^ p ∂volume) - δ) <
            liminf (fun n ↦ ENNReal.ofReal (∫ x in Ω, h n x ∂volume)) atTop :=
          lt_of_lt_of_le
            ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)) hfatou
        refine (eventually_lt_of_lt_liminf hlt).mono fun n hn ↦ ?_
        have hpos : 0 < ∫ x in Ω, h n x ∂volume := by
          by_contra hnp; push Not at hnp
          rw [ENNReal.ofReal_of_nonpos hnp] at hn
          exact not_lt_zero hn
        exact ((ENNReal.ofReal_lt_ofReal_iff hpos).mp hn).le
    have hev : ∀ᶠ n in atTop, dist (∫ x in Ω, ‖gSeq n x - g x‖ ^ p ∂volume) 0 < ε := by
      filter_upwards [hev_low, hlimsup (δ / 2) (half_pos hδ)] with n hlow hup
      have hnn : 0 ≤ ∫ x in Ω, ‖gSeq n x - g x‖ ^ p ∂volume :=
        integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
      have hheq := hh_eq n
      have hbound : ∫ x in Ω, ‖gSeq n x - g x‖ ^ p ∂volume ≤
          (2 ^ (p - 1) / 2 + 1) * δ := by
        have h1 : 2 ^ (p - 1) * ((∫ x in Ω, ‖gSeq n x‖ ^ p ∂volume) +
            (∫ x in Ω, ‖g x‖ ^ p ∂volume)) ≤
            2 ^ p * (∫ x in Ω, ‖g x‖ ^ p ∂volume) + 2 ^ (p - 1) * (δ / 2) := by
          have ha := mul_le_mul_of_nonneg_left hup (by positivity : (0 : ℝ) ≤ 2 ^ (p - 1))
          have hb : 2 ^ (p - 1) * (2 * ∫ x in Ω, ‖g x‖ ^ p ∂volume) =
              2 ^ p * ∫ x in Ω, ‖g x‖ ^ p ∂volume := by
            rw [← mul_assoc, h2p_eq]
          linarith
        linarith
      have hlt_eps : (2 ^ (p - 1) / 2 + 1) * δ < ε := by
        have hpos2 : (0 : ℝ) < 2 ^ (p - 1) := by positivity
        have hmul : (2 ^ (p - 1) + 1) * δ = ε := by
          dsimp only [δ]; field_simp
        nlinarith
      exact hbound.trans_lt hlt_eps
    exact eventually_atTop.mp hev
  have htr_zero : Tendsto (fun n ↦ (eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) := by
    have h1 := hdiff_zero.rpow_const (p := 1 / p) (Or.inr (by positivity))
    have h0 : (0 : ℝ) ^ (1 / p) = 0 := Real.zero_rpow (by positivity)
    rw [h0] at h1
    refine h1.congr fun n ↦ ?_
    rw [← eLpNorm_toReal_rpow_eq_integral hp0 (hdiff_lp n),
      ← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hof := ENNReal.continuous_ofReal.continuousAt.tendsto.comp htr_zero
  rw [ENNReal.ofReal_zero] at hof
  exact hof.congr fun n ↦ ENNReal.ofReal_toReal (hdiff_lp n).eLpNorm_ne_top

private lemma eq_coe_symmTruncEReal_of_abs_lt {m : ℝ} (hm : 0 < m) {z : EReal}
    (h : |symmTruncEReal m z| < m) : z = (symmTruncEReal m z : EReal) := by
  cases z with
  | bot => simp [abs_of_pos hm] at h
  | top => simp [abs_of_pos hm] at h
  | coe t =>
    rw [symmTruncEReal_coe, symmTrunc_def] at h ⊢
    by_cases h1 : t ≤ -m
    · rw [min_eq_right (by linarith), max_eq_left h1, abs_neg, abs_of_pos hm] at h
      exact (lt_irrefl m h).elim
    · by_cases h2 : m ≤ t
      · rw [min_eq_left h2, max_eq_right (by linarith), abs_of_pos hm] at h
        exact (lt_irrefl m h).elim
      · push Not at h1 h2
        rw [min_eq_right h2.le, max_eq_right h1.le]

end Helpers

/-! ### 2. Strong `L^p(Ω)` Convergence of Truncation Gradients -/

section StrongGradConvergence

variable {N : ℕ}

/-- **Strong `L^p(Ω)` convergence of truncation gradients**: combining the localized singular
support bounds (`exists_cutoff_energy_le` on both signs via
`isSignedRenormalizedPLaplaceSol_neg`), the away-from-singular-support bound
(`eventually_energy_away_from_cutoffs`), and the Riesz–Scheffé–Fatou lemma yields strong
`L^p(Ω)` convergence `∇T_k(u_{L.φ n}) → L.gradTruncLim k` for every `k > 0`. -/
theorem tendsto_gradTrunc_Lp_of_gradConvLimit [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    {M_data : ℝ} (hM_data : 0 ≤ M_data)
    (hEn : ∀ n {m : ℝ}, 0 < m →
      ∫ x in Ω, ‖renormGradTrunc (huSeq n) m x‖ ^ p ∂volume ≤ m * (3 * M_data))
    (L : GradConvLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq M_data)
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hdLim : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    (hμsPos : TendstoNarrowOn Ω atTop μsPosSeq μsPos)
    (hμsNeg : TendstoNarrowOn Ω atTop μsNegSeq μsNeg)
    {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n ↦ eLpNorm (fun x ↦ renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  rcases isSignedCapacityDecomp_iff.mp hdLim with
    ⟨_, _, hfinP, hfinN, _, _, _, _, _, hf, hg_lp, _⟩
  have hN2 : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le hp1 hpN
  have hNfrac : 1 < (N : ℝ) / ((N : ℝ) - 1) := (one_lt_div (sub_pos.mpr hN2)).mpr (by linarith)
  have hJ_int : Integrable (fun x ↦ pLaplaceVec p (L.gradULim x)) (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp (by simpa using L.memLp_fluxLim le_rfl hNfrac)
  have hJ_L1 : Tendsto (fun n ↦ eLpNorm
      (fun x ↦ pLaplaceVec p (renormGradU (huSeq (L.φ n)) x) - pLaplaceVec p (L.gradULim x))
      1 (volume.restrict Ω)) atTop (𝓝 0) := by
    simpa using L.tendsto_flux_Lr le_rfl hNfrac
  have hf_weak_sub : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq (L.φ n) x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)) :=
    fun ψ hψm hψb ↦ (hf_weak ψ hψm hψb).comp L.strictMono_φ.tendsto_atTop
  have hg_conv_sub : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq (L.φ n) x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0) :=
    hg_conv.comp L.strictMono_φ.tendsto_atTop
  have hμsP_sub : TendstoNarrowOn Ω atTop (fun n ↦ μsPosSeq (L.φ n)) μsPos :=
    tendstoNarrowOn_iff.mpr fun ψ hψc hψb ↦
      ((tendstoNarrowOn_iff.mp hμsPos) ψ hψc hψb).comp L.strictMono_φ.tendsto_atTop
  have hμsN_sub : TendstoNarrowOn Ω atTop (fun n ↦ μsNegSeq (L.φ n)) μsNeg :=
    tendstoNarrowOn_iff.mpr fun ψ hψc hψb ↦
      ((tendstoNarrowOn_iff.mp hμsNeg) ψ hψc hψb).comp L.strictMono_φ.tendsto_atTop
  refine tendsto_eLpNorm_zero_of_ae_and_limsup hp1
    (fun n ↦ (hasWeakDirichletGrad_iff.mp
      (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) hk)).2.2.1)
    (hasWeakDirichletGrad_iff.mp (L.hasWeakDirichletGrad_tLim k hk)).2.2.1
    (L.ae_tendsto_gradTrunc k hk) fun ε hε ↦ ?_
  set δ : ℝ := ε / (64 * k + 25)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨KPos, KNeg, hKP_comp, hKN_comp, hKP_Ω, hKN_Ω, hK_disj, hKP_cap, hKN_cap,
      hKP_mass, hKN_mass, _, _⟩ :=
    exists_disjoint_compact_cap_zero_of_signedCapacityDecomp hΩ hdLim hδ
  rcases normal_separation hKP_comp.isClosed hKN_comp.isClosed hK_disj with
    ⟨VP, VN, hVP_open, hVN_open, hKP_VP, hKN_VN, hV_disj⟩
  let UPos : Set (EuclideanSpace ℝ (Fin N)) := VP ∩ Ω
  let UNeg : Set (EuclideanSpace ℝ (Fin N)) := VN ∩ Ω
  have hUP_open : IsOpen UPos := hVP_open.inter hΩ
  have hUN_open : IsOpen UNeg := hVN_open.inter hΩ
  have hUP_Ω : UPos ⊆ Ω := inter_subset_right
  have hUN_Ω : UNeg ⊆ Ω := inter_subset_right
  have hKP_UP : KPos ⊆ UPos := subset_inter hKP_VP hKP_Ω
  have hKN_UN : KNeg ⊆ UNeg := subset_inter hKN_VN hKN_Ω
  have hU_disj : Disjoint UPos UNeg := hV_disj.mono inter_subset_left inter_subset_left
  obtain ⟨ψP0, hψP0_top, hψP0_cs, hψP0_ts, hψP0_rng, hψP0_K⟩ :=
    exists_smoothUrysohn_of_isCompact_subset_isOpen hKP_comp hUP_open hKP_UP
  obtain ⟨ψN0, hψN0_top, hψN0_cs, hψN0_ts, hψN0_rng, hψN0_K⟩ :=
    exists_smoothUrysohn_of_isCompact_subset_isOpen hKN_comp hUN_open hKN_UN
  have hψP0_cd : ContDiff ℝ 1 ψP0 := hψP0_top.of_le (by simp)
  have hψN0_cd : ContDiff ℝ 1 ψN0 := hψN0_top.of_le (by simp)
  have hψN0_mass : ∫ x in Ω, (1 - ψN0 x) ∂μsNeg < δ :=
    (integral_le_measure_diff_of_eq_zero_on_compact hΩ hKN_comp hfinN
      (f := fun x ↦ 1 - ψN0 x) (continuous_const.sub hψN0_cd.continuous)
      (fun x ↦ ⟨sub_nonneg.mpr (hψN0_rng x).2, by linarith [(hψN0_rng x).1]⟩)
      (fun x hx ↦ by rw [hψN0_K x hx, sub_self])).trans_lt hKN_mass
  have hψP0_mass : ∫ x in Ω, (1 - ψP0 x) ∂μsPos < δ :=
    (integral_le_measure_diff_of_eq_zero_on_compact hΩ hKP_comp hfinP
      (f := fun x ↦ 1 - ψP0 x) (continuous_const.sub hψP0_cd.continuous)
      (fun x ↦ ⟨sub_nonneg.mpr (hψP0_rng x).2, by linarith [(hψP0_rng x).1]⟩)
      (fun x hx ↦ by rw [hψP0_K x hx, sub_self])).trans_lt hKP_mass
  obtain ⟨ψPos, hψP_top, hψP_cs, hψP_ts, hψP_rng, hψP_K, hψP_en⟩ :=
    exists_cutoff_energy_le hp1 hpN hΩ hΩb (fun n ↦ huSeq (L.φ n)) hM_data
      (fun n {m} hm ↦ hEn (L.φ n) hm) hf hf_weak_sub hg_lp hg_conv_sub hμsN_sub
      L.ae_finite_uLim L.ae_tendsto_uLim hJ_int hJ_L1 hUP_open hUP_Ω hKP_comp hKP_UP hKP_cap
      hψN0_cd hψN0_cs hψN0_rng (hU_disj.symm.mono hψN0_ts hKP_UP) hk hδ hψN0_mass
  have hneg_norm : ∀ n {m : ℝ}, 0 < m →
      (fun x ↦ ‖renormGradTrunc (isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq (L.φ n)))
        m x‖) =ᵐ[volume.restrict Ω]
      fun x ↦ ‖renormGradTrunc (huSeq (L.φ n)) m x‖ := fun n {m} hm ↦
    (renormGradTrunc_neg_ae hp1 hΩ hΩb (huSeq (L.φ n)) hm).mono fun x hx ↦ by
      dsimp only at hx ⊢
      rw [hx, Pi.neg_apply, norm_neg]
  obtain ⟨ψNeg, hψN_top, hψN_cs, hψN_ts, hψN_rng, hψN_K, hψN_en_neg⟩ :=
    exists_cutoff_energy_le (uLim := -L.uLim) (gradULim := -L.gradULim) hp1 hpN hΩ hΩb
      (fun n ↦ isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq (L.φ n))) hM_data
      (fun n {m} hm ↦ by
        have heq : ∫ x in Ω, ‖renormGradTrunc
            (isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq (L.φ n))) m x‖ ^ p ∂volume =
            ∫ x in Ω, ‖renormGradTrunc (huSeq (L.φ n)) m x‖ ^ p ∂volume :=
          integral_congr_ae ((hneg_norm n hm).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
        rw [heq]; exact hEn (L.φ n) hm)
      hf.neg
      (fun ψ hψm hψb ↦ by
        have h1 : ∀ n, ∫ x in Ω, (-fSeq (L.φ n)) x * ψ x ∂volume =
            -(∫ x in Ω, fSeq (L.φ n) x * ψ x ∂volume) := fun n ↦ by
          rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)
        have h2 : ∫ x in Ω, (-f) x * ψ x ∂volume = -(∫ x in Ω, f x * ψ x ∂volume) := by
          rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp)
        simp_rw [h1]; rw [h2]; exact (hf_weak_sub ψ hψm hψb).neg)
      hg_lp.neg
      (hg_conv_sub.congr fun n ↦ by
        have heq : (fun x ↦ (-gSeq (L.φ n)) x - (-g) x) = -(fun x ↦ gSeq (L.φ n) x - g x) :=
          funext fun x ↦ by simp only [Pi.neg_apply]; abel
        rw [heq, eLpNorm_neg])
      hμsP_sub
      (L.ae_finite_uLim.mono fun x ⟨hb, ht⟩ ↦
        ⟨fun h ↦ ht (by simpa using congrArg Neg.neg h),
         fun h ↦ hb (by simpa using congrArg Neg.neg h)⟩)
      (L.ae_tendsto_uLim.mono fun x hx ↦ continuous_neg.continuousAt.tendsto.comp hx)
      (hJ_int.neg.congr (Eventually.of_forall fun _ ↦ by simp [pLaplaceVec_neg]))
      (hJ_L1.congr fun n ↦ by
        have hae : (fun x ↦ pLaplaceVec p
            (renormGradU (isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq (L.φ n))) x) -
            pLaplaceVec p ((-L.gradULim) x)) =ᵐ[volume.restrict Ω]
            -(fun x ↦ pLaplaceVec p (renormGradU (huSeq (L.φ n)) x) -
              pLaplaceVec p (L.gradULim x)) :=
          (renormGradU_neg_ae hp1 hΩ hΩb (huSeq (L.φ n))).mono fun x hx ↦ by
            dsimp only at hx ⊢
            rw [hx]
            simp only [Pi.neg_apply, pLaplaceVec_neg]; abel
        rw [eLpNorm_congr_ae hae, eLpNorm_neg])
      hUN_open hUN_Ω hKN_comp hKN_UN hKN_cap hψP0_cd hψP0_cs hψP0_rng
      (hU_disj.mono hψP0_ts hKN_UN) hk hδ hψP0_mass
  have hψN_en : ∀ᶠ n in atTop,
      ∫ x in Ω, ψNeg x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p ∂volume ≤ (24 * k + 12) * δ :=
    hψN_en_neg.mono fun n hn ↦ by
      have heq : ∫ x in Ω, ψNeg x * ‖renormGradTrunc
          (isSignedRenormalizedPLaplaceSol_neg hp1 hΩ (huSeq (L.φ n))) k x‖ ^ p ∂volume =
          ∫ x in Ω, ψNeg x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p ∂volume :=
        integral_congr_ae ((hneg_norm n hk).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      rwa [heq] at hn
  have hψP_cd : ContDiff ℝ 1 ψPos := hψP_top.of_le (by simp)
  have hψN_cd : ContDiff ℝ 1 ψNeg := hψN_top.of_le (by simp)
  have hψ_disj : Disjoint (tsupport ψPos) (tsupport ψNeg) :=
    hU_disj.mono (hψP_ts.trans fun _ h ↦ h.1) (hψN_ts.trans fun _ h ↦ h.1)
  let η : EuclideanSpace ℝ (Fin N) → ℝ := fun x ↦ 1 - ψPos x - ψNeg x
  have hη_cd : ContDiff ℝ 1 η := (contDiff_const.sub hψP_cd).sub hψN_cd
  have hη_rng : ∀ x, 0 ≤ η x ∧ η x ≤ 1 := fun x ↦ by
    dsimp only [η]
    have hsum : ψPos x + ψNeg x ≤ 1 := by
      by_cases hx : x ∈ tsupport ψPos
      · have hnot : x ∉ tsupport ψNeg := disjoint_left.mp hψ_disj hx
        rw [image_eq_zero_of_notMem_tsupport hnot, add_zero]
        exact (hψP_rng x).2
      · rw [image_eq_zero_of_notMem_tsupport hx, zero_add]
        exact (hψN_rng x).2
    exact ⟨by linarith, by linarith [(hψP_rng x).1, (hψN_rng x).1]⟩
  obtain ⟨GP, hGP, hψP_g⟩ := exists_gradient_bound_of_hasCompactSupport hψP_cd hψP_cs
  obtain ⟨GN, hGN, hψN_g⟩ := exists_gradient_bound_of_hasCompactSupport hψN_cd hψN_cs
  have hη_g : ∀ x, ‖gradient η x‖ ≤ GP + GN := fun x ↦ by
    have hgrad : gradient η x = -gradient ψPos x - gradient ψNeg x := by
      apply (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).injective
      ext v
      simp only [gradient, LinearIsometryEquiv.apply_symm_apply, map_sub, map_neg,
        sub_apply, neg_apply]
      have hd : HasFDerivAt η (0 - fderiv ℝ ψPos x - fderiv ℝ ψNeg x) x :=
        ((hasFDerivAt_const (1 : ℝ) x).sub (hψP_cd.differentiable one_ne_zero x).hasFDerivAt).sub
          (hψN_cd.differentiable one_ne_zero x).hasFDerivAt
      rw [hd.fderiv]
      simp
    rw [hgrad]
    calc ‖-gradient ψPos x - gradient ψNeg x‖
        ≤ ‖-gradient ψPos x‖ + ‖gradient ψNeg x‖ := norm_sub_le _ _
      _ = ‖gradient ψPos x‖ + ‖gradient ψNeg x‖ := by rw [norm_neg]
      _ ≤ GP + GN := add_le_add (hψP_g x) (hψN_g x)
  have hη_pos_mass : ∫ x in Ω, η x ∂μsPos < δ :=
    (integral_le_measure_diff_of_eq_zero_on_compact hΩ hKP_comp hfinP hη_cd.continuous hη_rng
      (fun x hx ↦ by
        have hnot : x ∉ tsupport ψNeg :=
          disjoint_left.mp (hU_disj.mono hKP_UP (hψN_ts.trans fun _ h ↦ h.1)) hx
        dsimp only [η]
        rw [hψP_K x hx, image_eq_zero_of_notMem_tsupport hnot]; ring)).trans_lt hKP_mass
  have hη_neg_mass : ∫ x in Ω, η x ∂μsNeg < δ :=
    (integral_le_measure_diff_of_eq_zero_on_compact hΩ hKN_comp hfinN hη_cd.continuous hη_rng
      (fun x hx ↦ by
        have hnot : x ∉ tsupport ψPos :=
          disjoint_left.mp (hU_disj.symm.mono hKN_UN (hψP_ts.trans fun _ h ↦ h.1)) hx
        dsimp only [η]
        rw [hψN_K x hx, image_eq_zero_of_notMem_tsupport hnot]; ring)).trans_lt hKN_mass
  have hη_en :=
    PaperLib.Analysis.NonlinearPotentialPDE.eventually_energy_away_from_cutoffs hp1 hpN hΩ hΩb
      huSeq (mul_nonneg (by norm_num) hM_data) hEn L hf hf_weak hg_lp hg_conv hμsPos hμsNeg hη_cd
      (add_nonneg hGP hGN) hη_rng hη_g hk hδ
  filter_upwards [hψP_en, hψN_en, hη_en] with n hnP hnN hnη
  have hgn_int := integrable_norm_rpow_of_memLp hp0
    (hasWeakDirichletGrad_iff.mp
      (hasWeakDirichletGrad_renormGradTrunc (huSeq (L.φ n)) hk)).2.2.1
  have hint_mul : ∀ {a : EuclideanSpace ℝ (Fin N) → ℝ}, Continuous a → (∀ x, 0 ≤ a x ∧ a x ≤ 1) →
      Integrable (fun x ↦ a x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p) (volume.restrict Ω) :=
    fun {a} hac har ↦ hgn_int.mono (hac.aestronglyMeasurable.mul hgn_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (har x).1,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _), Real.norm_eq_abs,
          abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact mul_le_of_le_one_left (Real.rpow_nonneg (norm_nonneg _) _) (har x).2)
  have hsum_eq : ∫ x in Ω, ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p ∂volume =
      (∫ x in Ω, ψPos x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p ∂volume) +
      (∫ x in Ω, ψNeg x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p ∂volume) +
      (∫ x in Ω, η x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p ∂volume) := by
    have hiP := hint_mul hψP_cd.continuous hψP_rng
    have hiN := hint_mul hψN_cd.continuous hψN_rng
    have hiη := hint_mul hη_cd.continuous hη_rng
    have hiPN : Integrable (fun x ↦ ψPos x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p +
        ψNeg x * ‖renormGradTrunc (huSeq (L.φ n)) k x‖ ^ p) (volume.restrict Ω) := hiP.add hiN
    rw [← integral_add hiP hiN, ← integral_add hiPN hiη]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only [η]; ring)
  have hη_err :
      8 * k * ((∫ x in Ω, η x ∂μsPos) + (∫ x in Ω, η x ∂μsNeg)) ≤ 16 * k * δ :=
    (mul_le_mul_of_nonneg_left (add_le_add hη_pos_mass.le hη_neg_mass.le)
      (by positivity)).trans_eq (by ring)
  have hδ_eq : (64 * k + 25) * δ = ε := by
    dsimp only [δ]
    have hpos : (0 : ℝ) < 64 * k + 25 := by positivity
    field_simp
  linarith

end StrongGradConvergence

/-! ### 3. Fast Subsequence, Canonical Borel Limit, and Diffuse-Measure Convergence -/

section StrongTruncLimitSection

variable {N : ℕ}

/-- Bundled strong-truncation limit data for a sequence of signed renormalized $p$-Laplace
solutions: strongly `L^p(Ω)`-convergent truncation gradients, canonical Borel `EReal`-valued
limit `u`, `ν`-a.e. finiteness and convergence for every finite `p`-capacity diffuse measure `ν`,
`HasWeakDirichletGrad` for `T_k(u)` at every real `k > 0`, and strong `L^r` flux convergence. -/
structure StrongTruncLimit (p : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin N)))
    (μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N)))
    (fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ)
    (gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N))
    (uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal)
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n)) where
  /-- Extracted subsequence index map. -/
  φ : ℕ → ℕ
  /-- Strict monotonicity of `φ`. -/
  strictMono_φ : StrictMono φ
  /-- Canonical Borel-measurable `EReal`-valued limit `u`. -/
  u : EuclideanSpace ℝ (Fin N) → EReal
  /-- Generalized gradient `gradU` of `u`. -/
  gradU : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  /-- Weak Dirichlet gradients `gradTrunc k` of `T_k(u)` for `k > 0`. -/
  gradTrunc : ℝ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)
  /-- Borel measurability of `u`. -/
  meas_u : Measurable u
  /-- Zero boundary extension `u = 0` outside `Ω`. -/
  zero_compl_u : ∀ x ∈ Ωᶜ, u x = 0
  /-- Almost-everywhere finiteness of `u` on `Ω`. -/
  ae_finite_u : ∀ᵐ x ∂(volume.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤
  /-- Almost-everywhere convergence `uSeq (φ n) → u` on `Ω`. -/
  ae_tendsto_u : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ uSeq (φ n) x) atTop (𝓝 (u x))
  /-- Strong a.e.-measurability of `gradU` on `Ω`. -/
  aestronglyMeasurable_gradU : AEStronglyMeasurable gradU (volume.restrict Ω)
  /-- Almost-everywhere convergence `renormGradU (huSeq (φ n)) → gradU` on `Ω`. -/
  ae_tendsto_gradU : ∀ᵐ x ∂(volume.restrict Ω),
    Tendsto (fun n ↦ renormGradU (huSeq (φ n)) x) atTop (𝓝 (gradU x))
  /-- `HasWeakDirichletGrad` for `(T_k(u), gradTrunc k)` for every real `k > 0`. -/
  hasWeakDirichletGrad_trunc : ∀ k : ℝ, 0 < k →
    HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) (gradTrunc k)
  /-- Consistency `gradTrunc k = 1_{-k ≤ u ≤ k} gradU` a.e. on `Ω`. -/
  gradTrunc_ae : ∀ k : ℝ, 0 < k →
    gradTrunc k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) ≤ u x ∧ u x ≤ (k : EReal) then gradU x else 0
  /-- Strict consistency `gradTrunc k = 1_{-k < u < k} gradU` a.e. on `Ω`. -/
  gradTrunc_ae_strict : ∀ k : ℝ, 0 < k →
    gradTrunc k =ᵐ[volume.restrict Ω]
      fun x ↦ if ((-k : ℝ) : EReal) < u x ∧ u x < (k : EReal) then gradU x else 0
  /-- Strong `L^p(Ω)` convergence of truncations `T_k(uSeq (φ n)) → T_k(u)` for `k > 0`. -/
  tendsto_trunc_Lp : ∀ k : ℝ, 0 < k →
    Tendsto (fun n ↦ eLpNorm (fun x ↦ symmTruncEReal k (uSeq (φ n) x) - symmTruncEReal k (u x))
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0)
  /-- Almost-everywhere convergence `∇T_k(uSeq (φ n)) → gradTrunc k` on `Ω` for `k > 0`. -/
  ae_tendsto_gradTrunc : ∀ k : ℝ, 0 < k →
    ∀ᵐ x ∂(volume.restrict Ω),
      Tendsto (fun n ↦ renormGradTrunc (huSeq (φ n)) k x) atTop (𝓝 (gradTrunc k x))
  /-- Strong `L^p(Ω)` convergence of truncation gradients `∇T_k(uSeq (φ n)) → gradTrunc k` for
  `k > 0`. -/
  tendsto_gradTrunc_Lp : ∀ k : ℝ, 0 < k →
    Tendsto (fun n ↦ eLpNorm (fun x ↦ renormGradTrunc (huSeq (φ n)) k x - gradTrunc k x)
      (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0)
  /-- Weak `L^{p'}` flux convergence `J_p(∇T_k(uSeq (φ n))) ⇀ J_p(gradTrunc k)` against
  `Φ ∈ L^p(Ω)` for `k > 0`. -/
  tendsto_weak_fluxTrunc : ∀ k : ℝ, 0 < k →
    ∀ {Φ : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)},
      MemLp Φ (ENNReal.ofReal p) (volume.restrict Ω) →
      Tendsto (fun n ↦
          ∫ x in Ω, ⟪pLaplaceVec p (renormGradTrunc (huSeq (φ n)) k x), Φ x⟫_ℝ ∂volume)
        atTop (𝓝 (∫ x in Ω, ⟪pLaplaceVec p (gradTrunc k x), Φ x⟫_ℝ ∂volume))
  /-- `ν`-a.e. finiteness of `u` on `Ω` for every finite `p`-capacity diffuse measure `ν`. -/
  ae_finite_u_diffuse : ∀ ν : Measure (EuclideanSpace ℝ (Fin N)),
    IsFiniteMeasure (ν.restrict Ω) → IsPCapDiffuseOn p Ω ν →
    ∀ᵐ x ∂(ν.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤
  /-- `ν`-a.e. convergence `uSeq (φ n) → u` on `Ω` for every finite `p`-capacity diffuse
  measure `ν`. -/
  ae_tendsto_u_diffuse : ∀ ν : Measure (EuclideanSpace ℝ (Fin N)),
    IsFiniteMeasure (ν.restrict Ω) → IsPCapDiffuseOn p Ω ν →
    ∀ᵐ x ∂(ν.restrict Ω), Tendsto (fun n ↦ uSeq (φ n) x) atTop (𝓝 (u x))
  /-- `ν`-a.e. truncation convergence `T_k(uSeq (φ n)) → T_k(u)` on `Ω` for `k > 0` and every
  finite `p`-capacity diffuse measure `ν`. -/
  ae_tendsto_trunc_diffuse : ∀ k : ℝ, 0 < k → ∀ ν : Measure (EuclideanSpace ℝ (Fin N)),
    IsFiniteMeasure (ν.restrict Ω) → IsPCapDiffuseOn p Ω ν →
    ∀ᵐ x ∂(ν.restrict Ω),
      Tendsto (fun n ↦ symmTruncEReal k (uSeq (φ n) x)) atTop (𝓝 (symmTruncEReal k (u x)))
  /-- Boccardo–Gallouët `L^r` regularity `J_p(gradU) ∈ L^r(Ω)` for `1 ≤ r < N / (N - 1)`. -/
  memLp_flux : ∀ {r : ℝ}, 1 ≤ r → r < (N : ℝ) / ((N : ℝ) - 1) →
    MemLp (fun x ↦ pLaplaceVec p (gradU x)) (ENNReal.ofReal r) (volume.restrict Ω)
  /-- Strong `L^r(Ω)` convergence `J_p(renormGradU (huSeq (φ n))) → J_p(gradU)` for
  `1 ≤ r < N / (N - 1)`. -/
  tendsto_flux_Lr : ∀ {r : ℝ}, 1 ≤ r → r < (N : ℝ) / ((N : ℝ) - 1) →
    Tendsto (fun n ↦ eLpNorm
      (fun x ↦ pLaplaceVec p (renormGradU (huSeq (φ n)) x) - pLaplaceVec p (gradU x))
      (ENNReal.ofReal r) (volume.restrict Ω)) atTop (𝓝 0)

/-- Constructs a `StrongTruncLimit` from a `GradConvLimit` and the hypotheses of the
Dal Maso–Murat–Orsina–Prignet stability theorem. -/
theorem exists_strongTruncLimit [NeZero N] {p : ℝ}
    (hp1 : 1 < p) (hpN : p ≤ (N : ℝ))
    {Ω : Set (EuclideanSpace ℝ (Fin N))} (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    {μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq : ℕ → Measure (EuclideanSpace ℝ (Fin N))}
    {fSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ}
    {gSeq : ℕ → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    {uSeq : ℕ → EuclideanSpace ℝ (Fin N) → EReal}
    (huSeq : ∀ n, IsSignedRenormalizedPLaplaceSol p Ω (μ₀PosSeq n) (μ₀NegSeq n)
      (μsPosSeq n) (μsNegSeq n) (fSeq n) (gSeq n) (uSeq n))
    {M_data : ℝ} (hM_data : 0 ≤ M_data)
    (hEn : ∀ n {m : ℝ}, 0 < m →
      ∫ x in Ω, ‖renormGradTrunc (huSeq n) m x‖ ^ p ∂volume ≤ m * (3 * M_data))
    (L : GradConvLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq M_data)
    {μ₀Pos μ₀Neg μsPos μsNeg : Measure (EuclideanSpace ℝ (Fin N))}
    {f : EuclideanSpace ℝ (Fin N) → ℝ}
    {g : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N)}
    (hdLim : IsSignedCapacityDecomp p Ω μ₀Pos μ₀Neg μsPos μsNeg f g)
    (hf_weak : ∀ ψ : EuclideanSpace ℝ (Fin N) → ℝ,
      Measurable ψ → (∃ M : ℝ, ∀ x, |ψ x| ≤ M) →
      Tendsto (fun n ↦ ∫ x in Ω, fSeq n x * ψ x ∂volume) atTop
        (𝓝 (∫ x in Ω, f x * ψ x ∂volume)))
    (hg_conv : Tendsto (fun n ↦ eLpNorm (fun x ↦ gSeq n x - g x)
      (ENNReal.ofReal (p / (p - 1))) (volume.restrict Ω)) atTop (𝓝 0))
    (hμsPos : TendstoNarrowOn Ω atTop μsPosSeq μsPos)
    (hμsNeg : TendstoNarrowOn Ω atTop μsNegSeq μsNeg) :
    Nonempty (StrongTruncLimit p Ω μ₀PosSeq μ₀NegSeq μsPosSeq μsNegSeq fSeq gSeq uSeq huSeq) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have hstrong : ∀ k : ℝ, 0 < k →
      Tendsto (fun n ↦ eLpNorm (fun x ↦ renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x)
        (ENNReal.ofReal p) (volume.restrict Ω)) atTop (𝓝 0) :=
    fun _ hk ↦ tendsto_gradTrunc_Lp_of_gradConvLimit hp1 hpN hΩ hΩb huSeq hM_data hEn L
      hdLim hf_weak hg_conv hμsPos hμsNeg hk
  have hstrong_tr : ∀ k : ℝ, 0 < k →
      Tendsto (fun n ↦ (eLpNorm (fun x ↦ renormGradTrunc (huSeq (L.φ n)) k x - L.gradTruncLim k x)
        (ENNReal.ofReal p) (volume.restrict Ω)).toReal) atTop (𝓝 0) :=
    fun k hk ↦ by
      simpa only [Function.comp_def, ENNReal.toReal_zero] using
        (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hstrong k hk)
  have hstep : ∀ n prev : ℕ, ∃ j : ℕ, prev < j ∧ ∀ m ≤ n,
      (eLpNorm (fun x ↦ renormGradTrunc (huSeq (L.φ j)) ((m : ℝ) + 1) x -
        L.gradTruncLim ((m : ℝ) + 1) x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
        (1 / 4 : ℝ) ^ n := fun n prev ↦ by
    have hev_all : ∀ m ∈ Finset.range (n + 1), ∀ᶠ j in atTop,
        (eLpNorm (fun x ↦ renormGradTrunc (huSeq (L.φ j)) ((m : ℝ) + 1) x -
          L.gradTruncLim ((m : ℝ) + 1) x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
          (1 / 4 : ℝ) ^ n := fun m _ ↦
      ((hstrong_tr ((m : ℝ) + 1) (by positivity)).eventually
        (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ n))).mono fun _ hj ↦ hj.le
    have hfin := (Filter.eventually_all_finset (Finset.range (n + 1))).mpr hev_all
    obtain ⟨J, hJ⟩ := eventually_atTop.mp hfin
    refine ⟨max J (prev + 1), by omega, fun m hm ↦ ?_⟩
    exact hJ (max J (prev + 1)) (le_max_left _ _) m (Finset.mem_range.mpr (by omega))
  let sub : ℕ → ℕ := Nat.rec (Classical.choose (hstep 0 0))
    (fun n prev ↦ Classical.choose (hstep (n + 1) prev))
  have hsub_lt : ∀ n, sub n < sub (n + 1) := fun n ↦
    (Classical.choose_spec (hstep (n + 1) (sub n))).1
  have hsub_mono : StrictMono sub := strictMono_nat_of_lt_succ hsub_lt
  have hsub_bd : ∀ n m, m ≤ n →
      (eLpNorm (fun x ↦ renormGradTrunc (huSeq (L.φ (sub n))) ((m : ℝ) + 1) x -
        L.gradTruncLim ((m : ℝ) + 1) x) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
        (1 / 4 : ℝ) ^ n := fun n ↦ by
    cases n with
    | zero => exact (Classical.choose_spec (hstep 0 0)).2
    | succ k => exact (Classical.choose_spec (hstep (k + 1) (sub k))).2
  let φ' : ℕ → ℕ := L.φ ∘ sub
  have hφ'_mono : StrictMono φ' := L.strictMono_φ.comp hsub_mono
  let u : EuclideanSpace ℝ (Fin N) → EReal :=
    Ω.indicator fun x ↦ liminf (fun n ↦ uSeq (φ' n) x) atTop
  have hmeas_u : Measurable u :=
    (Measurable.liminf fun n ↦ (huSeq (φ' n)).1).indicator hΩ.measurableSet
  have hzero_compl : ∀ x ∈ Ωᶜ, u x = 0 := fun x hx ↦ indicator_of_notMem hx _
  have hu_ae_eq : u =ᵐ[volume.restrict Ω] L.uLim := by
    filter_upwards [ae_restrict_mem hΩ.measurableSet, L.ae_tendsto_uLim] with x hxΩ hx
    dsimp only [u]
    rw [indicator_of_mem hxΩ]
    exact (hx.comp hsub_mono.tendsto_atTop).liminf_eq
  have hae_fin : ∀ᵐ x ∂(volume.restrict Ω), u x ≠ ⊥ ∧ u x ≠ ⊤ := by
    filter_upwards [hu_ae_eq, L.ae_finite_uLim] with x heq hf; rwa [heq]
  have hae_u : ∀ᵐ x ∂(volume.restrict Ω), Tendsto (fun n ↦ uSeq (φ' n) x) atTop (𝓝 (u x)) := by
    filter_upwards [hu_ae_eq, L.ae_tendsto_uLim] with x heq hx
    rw [heq]; exact hx.comp hsub_mono.tendsto_atTop
  have hdecay : Tendsto (fun m : ℕ ↦ ((((m : ℝ) + 1) * (3 * M_data)) ^ (1 / p)) / ((m : ℝ) + 1))
      atTop (𝓝 0) := by
    have hpow_eq : ∀ m : ℕ, ((((m : ℝ) + 1) * (3 * M_data)) ^ (1 / p)) / ((m : ℝ) + 1) =
        (3 * M_data) ^ (1 / p) * (((m : ℝ) + 1) ^ (-(1 - 1 / p))) := fun m ↦ by
      have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      rw [Real.mul_rpow hm.le (by positivity), Real.rpow_neg hm.le,
        Real.rpow_sub hm, Real.rpow_one]
      field_simp
    simp_rw [hpow_eq]
    have hexp : 0 < 1 - 1 / p := by
      have h1 : 1 / p < 1 := (div_lt_one hp0).mpr hp1
      linarith
    have ht1 : Tendsto (fun m : ℕ ↦ (m : ℝ) + 1) atTop atTop :=
      tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
    have ht2 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (-(1 - 1 / p))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hexp).comp ht1
    simpa using (tendsto_const_nhds (x := (3 * M_data) ^ (1 / p))).mul ht2
  have hm_ex : ∀ j : ℕ, ∃ m : ℕ,
      ((((m : ℝ) + 1) * (3 * M_data)) ^ (1 / p)) / ((m : ℝ) + 1) ≤ (1 / 4 : ℝ) ^ j := fun j ↦ by
    obtain ⟨m, hm⟩ := (hdecay.eventually
      (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ j))).exists
    exact ⟨m, hm.le⟩
  choose mSeq hmSeq using hm_ex
  have hscale_hw : ∀ j : ℕ, HasWeakDirichletGrad p Ω
      ((((mSeq j : ℝ) + 1)⁻¹) • L.tLim ((mSeq j : ℝ) + 1))
      (Ω.indicator ((((mSeq j : ℝ) + 1)⁻¹) • L.gradTruncLim ((mSeq j : ℝ) + 1))) := fun j ↦
    (L.hasWeakDirichletGrad_tLim ((mSeq j : ℝ) + 1) (by positivity)).smul' hp1 hΩ _
  have hscale_fast : ∀ j : ℕ,
      (eLpNorm (Ω.indicator ((((mSeq j : ℝ) + 1)⁻¹) • L.gradTruncLim ((mSeq j : ℝ) + 1)))
        (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ 1 * (1 / 4 : ℝ) ^ j := fun j ↦ by
    have hm : (0 : ℝ) < (mSeq j : ℝ) + 1 := by positivity
    have hglp := (hasWeakDirichletGrad_iff.mp
      (L.hasWeakDirichletGrad_tLim ((mSeq j : ℝ) + 1) hm)).2.2.1
    have h1 : (eLpNorm (L.gradTruncLim ((mSeq j : ℝ) + 1)) (ENNReal.ofReal p)
        (volume.restrict Ω)).toReal ≤ (((mSeq j : ℝ) + 1) * (3 * M_data)) ^ (1 / p) := by
      have heq := eLpNorm_toReal_rpow_eq_integral hp0 hglp
      have hpow := Real.rpow_le_rpow (by positivity) (heq ▸ L.energy_tLim_le _ hm)
        (by positivity : 0 ≤ 1 / p)
      rwa [← Real.rpow_mul ENNReal.toReal_nonneg, mul_one_div_cancel hp0.ne',
        Real.rpow_one] at hpow
    have hind : eLpNorm (Ω.indicator ((((mSeq j : ℝ) + 1)⁻¹) • L.gradTruncLim ((mSeq j : ℝ) + 1)))
        (ENNReal.ofReal p) (volume.restrict Ω) =
        eLpNorm ((((mSeq j : ℝ) + 1)⁻¹) • L.gradTruncLim ((mSeq j : ℝ) + 1))
          (ENNReal.ofReal p) (volume.restrict Ω) :=
      eLpNorm_congr_ae (indicator_ae_eq_restrict hΩ.measurableSet _)
    have hsm : eLpNorm ((((mSeq j : ℝ) + 1)⁻¹) • L.gradTruncLim ((mSeq j : ℝ) + 1))
        (ENNReal.ofReal p) (volume.restrict Ω) =
        ENNReal.ofReal (((mSeq j : ℝ) + 1)⁻¹) *
          eLpNorm (L.gradTruncLim ((mSeq j : ℝ) + 1)) (ENNReal.ofReal p) (volume.restrict Ω) := by
      rw [eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    rw [hind, hsm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), one_mul]
    calc ((mSeq j : ℝ) + 1)⁻¹ * (eLpNorm (L.gradTruncLim ((mSeq j : ℝ) + 1))
            (ENNReal.ofReal p) (volume.restrict Ω)).toReal
        ≤ ((mSeq j : ℝ) + 1)⁻¹ * (((mSeq j : ℝ) + 1) * (3 * M_data)) ^ (1 / p) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ((((mSeq j : ℝ) + 1) * (3 * M_data)) ^ (1 / p)) / ((mSeq j : ℝ) + 1) := by ring
      _ ≤ (1 / 4 : ℝ) ^ j := hmSeq j
  have hdiff_ae_int : ∀ (m : ℕ) (ν : Measure (EuclideanSpace ℝ (Fin N))),
      IsFiniteMeasure (ν.restrict Ω) → IsPCapDiffuseOn p Ω ν →
      ∀ᵐ x ∂(ν.restrict Ω),
        Tendsto (fun n ↦ symmTruncEReal ((m : ℝ) + 1) (uSeq (φ' n) x)) atTop
          (𝓝 (L.tLim ((m : ℝ) + 1) x)) := fun m ν hνf hνd ↦ by
    have hm : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfast_shift : ∀ n : ℕ,
        (eLpNorm (Ω.indicator (renormGradTrunc (huSeq (φ' (n + m))) ((m : ℝ) + 1) -
          L.gradTruncLim ((m : ℝ) + 1))) (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤
          1 * (1 / 4 : ℝ) ^ n := fun n ↦ by
      have heq : eLpNorm (Ω.indicator (renormGradTrunc (huSeq (φ' (n + m))) ((m : ℝ) + 1) -
          L.gradTruncLim ((m : ℝ) + 1))) (ENNReal.ofReal p) (volume.restrict Ω) =
          eLpNorm (fun x ↦ renormGradTrunc (huSeq (L.φ (sub (n + m)))) ((m : ℝ) + 1) x -
            L.gradTruncLim ((m : ℝ) + 1) x) (ENNReal.ofReal p) (volume.restrict Ω) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
        simp [indicator_of_mem hxΩ, φ']
      rw [heq, one_mul]
      exact (hsub_bd (n + m) m (by omega)).trans
        (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega))
    have hzero := ae_tendsto_zero_of_hasWeakDirichletGrad_fast hp1.le hΩ hΩb
      (fun n ↦ (hasWeakDirichletGrad_renormGradTrunc (huSeq (φ' (n + m))) hm).sub hp1 hΩ
        (L.hasWeakDirichletGrad_tLim ((m : ℝ) + 1) hm))
      zero_le_one hfast_shift hνd
    refine hzero.mono fun x hx ↦ ?_
    have hadd : Tendsto (fun n ↦ symmTruncEReal ((m : ℝ) + 1) (uSeq (φ' (n + m)) x)) atTop
        (𝓝 (L.tLim ((m : ℝ) + 1) x)) := by
      simpa using hx.add (tendsto_const_nhds (x := L.tLim ((m : ℝ) + 1) x))
    exact (tendsto_add_atTop_iff_nat m).mp hadd
  have hae_diffuse_both : ∀ ν : Measure (EuclideanSpace ℝ (Fin N)),
      IsFiniteMeasure (ν.restrict Ω) → IsPCapDiffuseOn p Ω ν →
      ∀ᵐ x ∂(ν.restrict Ω),
        (u x ≠ ⊥ ∧ u x ≠ ⊤) ∧ Tendsto (fun n ↦ uSeq (φ' n) x) atTop (𝓝 (u x)) := fun ν hνf hνd ↦ by
    have hscale_zero := ae_tendsto_zero_of_hasWeakDirichletGrad_fast hp1.le hΩ hΩb
      hscale_hw zero_le_one hscale_fast hνd
    have hall_m : ∀ᵐ x ∂(ν.restrict Ω), ∀ m : ℕ,
        Tendsto (fun n ↦ symmTruncEReal ((m : ℝ) + 1) (uSeq (φ' n) x)) atTop
          (𝓝 (L.tLim ((m : ℝ) + 1) x)) :=
      ae_all_iff.mpr fun m ↦ hdiff_ae_int m ν hνf hνd
    filter_upwards [ae_restrict_mem hΩ.measurableSet, hscale_zero, hall_m] with x hxΩ hsc hm_all
    obtain ⟨j, hj⟩ := (hsc.eventually
      (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))).exists
    change (((mSeq j : ℝ) + 1)⁻¹) * L.tLim ((mSeq j : ℝ) + 1) x ∈ Metric.ball (0 : ℝ) (1 / 2) at hj
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((mSeq j : ℝ) + 1)⁻¹)] at hj
    set Mj : ℝ := (mSeq j : ℝ) + 1
    have hMj_pos : 0 < Mj := by positivity
    have hlt_Mj : |L.tLim Mj x| < Mj := by
      have h1 : |L.tLim Mj x| < (1 / 2 : ℝ) * Mj := by
        have := (inv_mul_lt_iff₀ hMj_pos).mp hj
        linarith
      linarith
    have ht_Mj := hm_all (mSeq j)
    have hev_lt : ∀ᶠ n in atTop, |symmTruncEReal Mj (uSeq (φ' n) x)| < Mj :=
      (ht_Mj.abs).eventually (Iio_mem_nhds hlt_Mj)
    have ht_u : Tendsto (fun n ↦ uSeq (φ' n) x) atTop (𝓝 ((L.tLim Mj x : ℝ) : EReal)) := by
      have hcoe := EReal.continuous_coe_iff.mpr continuous_id |>.continuousAt.tendsto.comp ht_Mj
      refine hcoe.congr' (hev_lt.mono fun n hn ↦ ?_)
      exact (eq_coe_symmTruncEReal_of_abs_lt hMj_pos hn).symm
    have hu_eq : u x = ((L.tLim Mj x : ℝ) : EReal) := by
      dsimp only [u]; rw [indicator_of_mem hxΩ]; exact ht_u.liminf_eq
    rw [hu_eq]
    exact ⟨⟨EReal.coe_ne_bot _, EReal.coe_ne_top _⟩, ht_u⟩
  have htrunc_ae_diffuse : ∀ k : ℝ, 0 < k → ∀ ν : Measure (EuclideanSpace ℝ (Fin N)),
      IsFiniteMeasure (ν.restrict Ω) → IsPCapDiffuseOn p Ω ν →
      (fun x ↦ symmTruncEReal k (u x)) =ᵐ[ν.restrict Ω] L.tLim k := fun k hk ν hνf hνd ↦ by
    have hfast_mono : ∀ j prev : ℕ, ∃ n : ℕ, prev < n ∧
        (eLpNorm (fun x ↦ renormGradTrunc (huSeq (φ' n)) k x - L.gradTruncLim k x)
          (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ (1 / 4 : ℝ) ^ j := fun j prev ↦ by
      have ht := (hstrong_tr k hk).comp hsub_mono.tendsto_atTop
      obtain ⟨N0, hN0⟩ := eventually_atTop.mp
        (ht.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < (1 / 4 : ℝ) ^ j)))
      exact ⟨max N0 (prev + 1), by omega, (hN0 _ (le_max_left _ _)).le⟩
    let idx : ℕ → ℕ := Nat.rec (Classical.choose (hfast_mono 0 0))
      (fun j prev ↦ Classical.choose (hfast_mono (j + 1) prev))
    have hidx_mono : StrictMono idx :=
      strictMono_nat_of_lt_succ fun j ↦ (Classical.choose_spec (hfast_mono (j + 1) (idx j))).1
    have hidx_bd : ∀ j : ℕ,
        (eLpNorm (Ω.indicator (renormGradTrunc (huSeq (φ' (idx j))) k - L.gradTruncLim k))
          (ENNReal.ofReal p) (volume.restrict Ω)).toReal ≤ 1 * (1 / 4 : ℝ) ^ j := fun j ↦ by
      have heq : eLpNorm (Ω.indicator (renormGradTrunc (huSeq (φ' (idx j))) k - L.gradTruncLim k))
          (ENNReal.ofReal p) (volume.restrict Ω) =
          eLpNorm (fun x ↦ renormGradTrunc (huSeq (φ' (idx j))) k x - L.gradTruncLim k x)
            (ENNReal.ofReal p) (volume.restrict Ω) := by
        refine eLpNorm_congr_ae ?_
        filter_upwards [ae_restrict_mem hΩ.measurableSet] with x hxΩ
        simp [indicator_of_mem hxΩ]
      rw [heq, one_mul]
      cases j with
      | zero => exact (Classical.choose_spec (hfast_mono 0 0)).2
      | succ r => exact (Classical.choose_spec (hfast_mono (r + 1) (idx r))).2
    have hzero := ae_tendsto_zero_of_hasWeakDirichletGrad_fast hp1.le hΩ hΩb
      (fun j ↦ (hasWeakDirichletGrad_renormGradTrunc (huSeq (φ' (idx j))) hk).sub hp1 hΩ
        (L.hasWeakDirichletGrad_tLim k hk))
      zero_le_one hidx_bd hνd
    filter_upwards [hae_diffuse_both ν hνf hνd, hzero] with x ⟨_, hxu⟩ hxz
    have ht1 : Tendsto (fun j ↦ symmTruncEReal k (uSeq (φ' (idx j)) x)) atTop
        (𝓝 (symmTruncEReal k (u x))) :=
      ((continuous_symmTruncEReal hk.le).continuousAt.tendsto.comp hxu).comp
        hidx_mono.tendsto_atTop
    have ht2 : Tendsto (fun j ↦ symmTruncEReal k (uSeq (φ' (idx j)) x)) atTop
        (𝓝 (L.tLim k x)) := by
      simpa using hxz.add (tendsto_const_nhds (x := L.tLim k x))
    exact tendsto_nhds_unique ht1 ht2
  have htrunc_zero : ∀ k : ℝ, 0 < k → symmTruncEReal k (0 : EReal) = 0 := fun k hk ↦ by
    rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, symmTruncEReal_coe, symmTrunc_def,
      min_eq_right hk.le, max_eq_right (by linarith)]
  have hvol_trunc_ae : ∀ k : ℝ, 0 < k →
      (fun x ↦ symmTruncEReal k (u x)) =ᵐ[volume.restrict Ω] L.tLim k := fun k hk ↦ by
    filter_upwards [hu_ae_eq, L.tLim_ae k hk] with x hxu hxt
    rw [hxu, hxt]
  have hhw_trunc : ∀ k : ℝ, 0 < k →
      HasWeakDirichletGrad p Ω (fun x ↦ symmTruncEReal k (u x)) (L.gradTruncLim k) :=
    fun k hk ↦ by
      rcases hasWeakDirichletGrad_iff.mp (L.hasWeakDirichletGrad_tLim k hk) with
        ⟨ht_zero, ht_lp, hgt_lp, hibp, φs, hφs_c, hφs_lp, hφs_glp, hφs_dif⟩
      have hvol_ae := hvol_trunc_ae k hk
      have hfull_ae : (fun x ↦ symmTruncEReal k (u x)) =ᵐ[volume] L.tLim k := by
        have h1 : ∀ᵐ x ∂volume, x ∈ Ω → symmTruncEReal k (u x) = L.tLim k x :=
          (ae_restrict_iff' hΩ.measurableSet).mp hvol_ae
        filter_upwards [h1] with x hx
        by_cases hxΩ : x ∈ Ω
        · exact hx hxΩ
        · rw [hzero_compl x hxΩ, htrunc_zero k hk, ht_zero x hxΩ]
      refine hasWeakDirichletGrad_iff.mpr ⟨fun x hx ↦ by rw [hzero_compl x hx, htrunc_zero k hk],
        ht_lp.ae_eq hvol_ae.symm, hgt_lp, fun ψ hψc hψcs v ↦ ?_,
        φs, hφs_c, ?_, hφs_glp, fun ν hνf hνd ↦ ?_⟩
      · rw [← hibp ψ hψc hψcs v]
        exact integral_congr_ae (hfull_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      · refine hφs_lp.congr fun j ↦
          eLpNorm_congr_ae (hvol_ae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
      · filter_upwards [hφs_dif ν hνf hνd, htrunc_ae_diffuse k hk ν hνf hνd] with x hlim heq
        rwa [heq]
  refine ⟨⟨φ', hφ'_mono, u, L.gradULim, L.gradTruncLim, hmeas_u, hzero_compl, hae_fin, hae_u,
    L.aestronglyMeasurable_gradULim,
    L.ae_tendsto_gradULim.mono fun x hx ↦ hx.comp hsub_mono.tendsto_atTop,
    hhw_trunc,
    fun k hk ↦ by
      filter_upwards [L.gradTruncLim_ae k hk, hu_ae_eq] with x hg hxu
      rwa [hxu],
    fun k hk ↦ by
      filter_upwards [L.gradTruncLim_ae_strict k hk, hu_ae_eq] with x hg hxu
      rwa [hxu],
    fun k hk ↦ ((L.tendsto_trunc_Lp k hk).comp hsub_mono.tendsto_atTop).congr fun n ↦
      eLpNorm_congr_ae ((hvol_trunc_ae k hk).mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx]; rfl),
    fun k hk ↦ (L.ae_tendsto_gradTrunc k hk).mono fun x hx ↦ hx.comp hsub_mono.tendsto_atTop,
    fun k hk ↦ (hstrong k hk).comp hsub_mono.tendsto_atTop,
    fun k hk {Φ} hΦ ↦ (L.tendsto_weak_fluxTrunc k hk hΦ).comp hsub_mono.tendsto_atTop,
    fun ν hνf hνd ↦ (hae_diffuse_both ν hνf hνd).mono fun _ h ↦ h.1,
    fun ν hνf hνd ↦ (hae_diffuse_both ν hνf hνd).mono fun _ h ↦ h.2,
    fun k hk ν hνf hνd ↦ (hae_diffuse_both ν hνf hνd).mono fun _ h ↦
      (continuous_symmTruncEReal hk.le).continuousAt.tendsto.comp h.2,
    fun hr1 hrN ↦ L.memLp_fluxLim hr1 hrN,
    fun hr1 hrN ↦ (L.tendsto_flux_Lr hr1 hrN).comp hsub_mono.tendsto_atTop⟩⟩

end StrongTruncLimitSection

end TauCeti.PDE

end
