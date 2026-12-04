/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejComparison
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejIntegrability
public import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejStability

import TauCeti.Analysis.SpecificLimits.Stampacchia

/-!
# Guo–Phong–Tong $L^\infty$ Estimate and $L^1$–$L^\infty$ Stability

This module proves the Guo–Phong–Tong (2022) pluripotential $L^\infty$ oscillation estimate and
$L^p \to C^0$ stability theorem for smooth complex Monge–Ampère equations on compact Kähler
manifolds, conditional on Yau's smooth existence theorem (`SmoothYauHyp`).

## Main Results

* `TauCeti.SmoothTwoForm.IsKahler.exists_gpt_osc_bound_of_smooth_yau`: uniform $C^0$ oscillation
  bound for normalized smooth Kähler potentials whose Monge–Ampère ratio lies in a bounded ball of
  $L^p(M, \mu_\sigma)$ ($1 < p < \infty$).
* `TauCeti.SmoothTwoForm.IsKahler.exists_gpt_stability_of_smooth_yau`: uniform $L^p \to C^0$
  stability for normalized smooth Kähler potentials, combining Guo–Phong–Tong sublevel comparison
  with Błocki's $L^2$ stability (`KolodziejStability.blocki_l2_stability`).
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal Manifold RealInnerProductSpace Topology TauCeti.ComplexManifold

namespace TauCeti

namespace SmoothTwoForm.IsKahler

/-! ### Part 3: Master GPT sublevel iteration and Stampacchia bound -/

section GPTIteration

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

omit [ConnectedSpace M] in
/-- Convert an `eLpNorm` bound on a nonnegative continuous function into a Bochner integral
bound. -/
private theorem integral_rpow_le_of_eLpNorm_le {μ : Measure M} [IsFiniteMeasure μ]
    {f : M → ℝ} (hf_cont : Continuous f) (hf_nn : ∀ x, 0 ≤ f x)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {B : ℝ} (hB : 0 ≤ B)
    (hnorm : eLpNorm f p μ ≤ ENNReal.ofReal B) :
    (∫ x, f x ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤ B := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans hp1).ne' hptop
  have hint : Integrable (fun x ↦ f x ^ p.toReal) μ :=
    (hf_cont.rpow_const fun x ↦ Or.inr hp0.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hl : ∫⁻ x, ENNReal.ofReal (f x ^ p.toReal) ∂μ ≤ ENNReal.ofReal (B ^ p.toReal) := by
    have hnorm' : (∫⁻ x, (‖f x‖ₑ) ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤ ENNReal.ofReal B := by
      rwa [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans hp1).ne' hptop
        hf_cont.aestronglyMeasurable] at hnorm
    have hpow := ENNReal.rpow_le_rpow hnorm' hp0.le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one] at hpow
    rw [← ENNReal.ofReal_rpow_of_nonneg hB hp0.le]
    refine le_trans (le_of_eq (lintegral_congr fun x ↦ ?_)) hpow
    rw [Real.eNorm_eq_ofReal (hf_nn x), ENNReal.ofReal_rpow_of_nonneg (hf_nn x) hp0.le]
  have hle_pow : ∫ x, f x ^ p.toReal ∂μ ≤ B ^ p.toReal := by
    rw [← ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hB _),
      ofReal_integral_eq_lintegral_ofReal hint
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (hf_nn x) _)]
    exact hl
  calc (∫ x, f x ^ p.toReal ∂μ) ^ (1 / p.toReal)
      ≤ (B ^ p.toReal) ^ (1 / p.toReal) :=
        Real.rpow_le_rpow (integral_nonneg fun x ↦ Real.rpow_nonneg (hf_nn x) _) hle_pow
          (by positivity)
    _ = B := by rw [← Real.rpow_mul hB, mul_one_div_cancel hp0.ne', Real.rpow_one]

/-- For `p ∈ (1, ∞)`, `p.toReal` and `p.toReal / (p.toReal - 1)` are Hölder conjugates. -/
private lemma holderConjugate_toReal_of_one_lt {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) :
    p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) := by
  have hpr1 : 1 < p.toReal := by
    simpa using (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
  exact Real.holderConjugate_iff.mpr ⟨hpr1, by
    field_simp [(sub_pos.mpr hpr1).ne']; ring⟩

/-- **Master Guo–Phong–Tong sublevel iteration**: given `SmoothYauHyp`, `p ∈ (1, ∞)`, and `B ≥ 0`,
there exists a uniform constant `C ≥ 0` (independent of `η` and `s₀`) such that for any smooth
Kähler potentials `φ₁, φ₂` with `‖f₁‖_{L^p} ≤ B`, any `θ ∈ [0, 1)` (`η = 1 - θ`), and any level
`s₀` where `μ_{f₁}({θ φ₂ - φ₁ > s₀}) ≤ η^n / 2`, we have
`θ φ₂(x) - φ₁(x) ≤ s₀ + C * μ_{f₁}({θ φ₂ - φ₁ > s₀})^(1/(2n))` everywhere on `M`. -/
private theorem gpt_sublevel_iteration [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (hYau : SmoothYauHyp hσ hn)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {B : ℝ} (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        φ₁ ∈ σ.kahlerPotentials → φ₂ ∈ σ.kahlerPotentials →
        eLpNorm (maRatio hσ (σ.perturbedForm φ₁) hn) p hσ.kahlerVolMeasure ≤ ENNReal.ofReal B →
        ∀ (θ : ℝ), 0 ≤ θ → θ < 1 →
        ∀ (s₀ : ℝ),
          let μ := hσ.kahlerVolMeasure
          let V : ℝ := (μ Set.univ).toReal
          let f₁ : M → ℝ := maRatio hσ (σ.perturbedForm φ₁) hn
          let w : M → ℝ := fun x ↦ θ * φ₂ x - φ₁ x
          let phi : ℝ → ℝ := fun s ↦ (∫ x in {y | s < w y}, f₁ x ∂μ) / V
          phi s₀ ≤ (1 - θ) ^ n / 2 →
          ∀ x : M, w x ≤ s₀ + C * phi s₀ ^ (1 / (2 * (n : ℝ))) := by
  have _ : IsFiniteMeasure hσ.kahlerVolMeasure := hσ.isFiniteMeasure_kahlerVolMeasure
  have _ : Measure.IsOpenPosMeasure hσ.kahlerVolMeasure := hσ.isOpenPosMeasure_kahlerVolMeasure
  set μ := hσ.kahlerVolMeasure
  set V : ℝ := (μ Set.univ).toReal
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos hσ.kahlerVolMeasure_univ_pos.ne' (measure_ne_top μ Set.univ)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn0
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  set pr : ℝ := p.toReal
  set q : ℝ := pr / (pr - 1)
  have hpq : pr.HolderConjugate q := holderConjugate_toReal_of_one_lt hp1 hptop
  have hpr1 : 1 < pr := hpq.lt
  have hq1 : 1 < q := hpq.symm.lt
  set Q : ℝ := 2 * (n : ℝ) * q
  have hQ1 : 1 ≤ Q := by
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn0
    dsimp only [Q]; nlinarith
  obtain ⟨C_int, hC_int_nn, hC_int⟩ :=
    hσ.exists_integral_neg_rpow_le_of_mem_kahlerPotentials_sSup hQ1
  set α : ℝ := (n : ℝ) / ((n : ℝ) + 1)
  have hα_pos : 0 < α := div_pos hn_pos hn1_pos
  have hα_le1 : α ≤ 1 := (div_le_one hn1_pos).mpr (by linarith)
  set r : ℝ := 2 * ((n : ℝ) + 1)
  have hr1 : 1 < r := by dsimp only [r]; linarith
  set r' : ℝ := r / (r - 1)
  have hrr'_inv : 1 / r + 1 / r' = 1 := by
    dsimp only [r']; field_simp [(sub_pos.mpr hr1).ne']; ring
  have hrr' : r.HolderConjugate r' := Real.holderConjugate_iff.mpr ⟨hr1, by
    simpa [one_div] using hrr'_inv⟩
  -- Define Stampacchia multiplier `M₀ > 0` independent of `φ₁, φ₂, θ, s₀`.
  set K₀ : ℝ := α ^ (-α) * ((B * C_int ^ (1 / q)) / V) ^ (1 / r)
  have hK₀_nn : 0 ≤ K₀ := by positivity
  set M₀ : ℝ := (2 * K₀) ^ (((n : ℝ) + 1) / (n : ℝ)) + 1
  have hM₀_pos : 0 < M₀ := by positivity
  set β : ℝ := 1 + 1 / (2 * (n : ℝ))
  have hβ1 : 1 < β := by dsimp only [β]; linarith [div_pos one_pos (mul_pos zero_lt_two hn_pos)]
  set C_tot : ℝ := M₀ * (2 : ℝ) ^ (β / (β - 1))
  refine ⟨C_tot, by positivity, fun φ₁ φ₂ hφ₁ hφ₂ hnorm θ hθ0 hθ1 s₀ hphi_s₀ ↦ ?_⟩
  set f₁ : M → ℝ := maRatio hσ (σ.perturbedForm φ₁) hn
  set w : M → ℝ := fun x ↦ θ * φ₂ x - φ₁ x
  set η : ℝ := 1 - θ
  have hη_pos : 0 < η := sub_pos.mpr hθ1
  have hω₁ : (σ.perturbedForm φ₁).IsKahler E := hσ.isKahler_perturbedForm_of_mem hφ₁
  have hf₁_cont : Continuous f₁ := (contMDiff_maRatio hσ (σ.perturbedForm φ₁) hn).continuous
  have hf₁_pos : ∀ x, 0 < f₁ x := fun x ↦ maRatio_pos hσ hω₁ hn x
  have hf₁_nn : ∀ x, 0 ≤ f₁ x := fun x ↦ (hf₁_pos x).le
  have hw_cont : Continuous w :=
    (continuous_const.mul φ₂.contMDiff.continuous).sub φ₁.contMDiff.continuous
  have hf₁_int_univ : ∫ x, f₁ x ∂μ = V := by
    have hmass := hσ.kahlerVolMeasure_perturbed_univ hn hn0 hφ₁
    have hwd := hσ.kahlerVolMeasure_eq_withDensity_maRatio hω₁ hn
    rw [hwd, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at hmass
    have hf₁_int : Integrable f₁ μ :=
      hf₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h1 := ofReal_integral_eq_lintegral_ofReal hf₁_int (ae_of_all _ hf₁_nn)
    rw [← h1] at hmass
    have h2 := congrArg ENNReal.toReal hmass
    rwa [ENNReal.toReal_ofReal (integral_nonneg hf₁_nn)] at h2
  have hf₁_lp : (∫ x, f₁ x ^ pr ∂μ) ^ (1 / pr) ≤ B :=
    integral_rpow_le_of_eLpNorm_le hf₁_cont hf₁_nn hp1 hptop hB hnorm
  -- Sublevel measure `phi s := (∫_{w > s} f₁ dμ) / V` and `As s := (∫ max(w - s, 0) f₁ dμ) / V`.
  let Ω (s : ℝ) : Set M := {y | s < w y}
  have hΩ_open (s : ℝ) : IsOpen (Ω s) := isOpen_lt continuous_const hw_cont
  have hΩ_meas (s : ℝ) : MeasurableSet (Ω s) := (hΩ_open s).measurableSet
  let phi (s : ℝ) : ℝ := (∫ x in Ω s, f₁ x ∂μ) / V
  have hphi_nn (s : ℝ) : 0 ≤ phi s :=
    div_nonneg (setIntegral_nonneg (hΩ_meas s) fun x _ ↦ hf₁_nn x) hV_pos.le
  have hphi_anti : Antitone phi := fun s₁ s₂ hle ↦ by
    refine div_le_div_of_nonneg_right ?_ hV_pos.le
    refine setIntegral_mono_set
      (hf₁_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
      (ae_of_all _ hf₁_nn) (ae_of_all _ fun y hy ↦ lt_of_le_of_lt hle hy)
  -- Key energy inequality: for every `s ≥ s₀`, `As s ≤ (2 * K₀)^((n+1)/n) * (phi s)^β`.
  have hA_bound (s : ℝ) (hs : s₀ ≤ s) :
      (∫ x, max (w x - s) 0 * f₁ x ∂μ) / V ≤ M₀ * phi s ^ β := by
    set As : ℝ := (∫ x, max (w x - s) 0 * f₁ x ∂μ) / V
    have hAs_nn : 0 ≤ As :=
      div_nonneg (integral_nonneg fun x ↦ mul_nonneg (le_max_right _ _) (hf₁_nn x)) hV_pos.le
    -- For every `ε > 0`, derive `As ≤ K₀ * A_ε^(1/(n+1)) * (phi s)^(1 - 1/r) + A_ε * phi s / η^n`.
    have hstep_eps (ε : ℝ) (hε : 0 < ε) :
        let Aε : ℝ := (∫ x, tauEps ε (w x - s) * f₁ x ∂μ) / V
        As ≤ K₀ * Aε ^ (1 / ((n : ℝ) + 1)) * phi s ^ (1 - 1 / r) + Aε * phi s / η ^ n := by
      intro Aε
      obtain ⟨hAε_pos, ψ, hψ_mem, hψ_sup, hcmp⟩ :=
        gpt_pointwise_comparison hσ hn hn0 hYau hφ₁ hφ₂ hθ0 hθ1 s hε
      set δ : ℝ := α ^ (-α) * Aε ^ (1 / ((n : ℝ) + 1))
      set Λ : ℝ := α * Aε / η ^ (n + 1)
      have hδ_pos : 0 < δ := by positivity
      have hΛ_pos : 0 < Λ := by positivity
      have hψ_nonpos : ∀ x, ψ x ≤ 0 := fun x ↦ by
        have hbdd : BddAbove (Set.range ψ) := by
          rw [← Set.image_univ]; exact (isCompact_univ.image ψ.contMDiff.continuous).bddAbove
        exact hψ_sup ▸ le_csSup hbdd ⟨x, rfl⟩
      -- Bound `max (w x - s) 0 ≤ 1_{Ω s}(x) * (δ * (-ψ x)^α + δ * Λ^α)`.
      have hpt (x : M) : max (w x - s) 0 * f₁ x ≤
          (Ω s).indicator (fun y ↦ δ * (-ψ y) ^ α * f₁ y) x +
          (Ω s).indicator (fun y ↦ δ * Λ ^ α * f₁ y) x := by
        by_cases hx : x ∈ Ω s
        · rw [indicator_of_mem hx, indicator_of_mem hx]
          have hwx : 0 ≤ w x - s := sub_nonneg.mpr (le_of_lt hx)
          rw [max_eq_left hwx]
          have h1 : w x - s ≤ δ * ((-ψ x) ^ α + Λ ^ α) :=
            (hcmp x).trans (mul_le_mul_of_nonneg_left
              (rpow_add_le_add_rpow (neg_nonneg.mpr (hψ_nonpos x)) hΛ_pos.le hα_pos hα_le1)
              hδ_pos.le)
          have h2 := mul_le_mul_of_nonneg_right h1 (hf₁_nn x)
          linarith
        · rw [indicator_of_notMem hx, indicator_of_notMem hx, add_zero]
          have hwx : w x - s ≤ 0 := sub_nonpos.mpr (not_lt.mp hx)
          rw [max_eq_right hwx, zero_mul]
      have hint_lhs : Integrable (fun x ↦ max (w x - s) 0 * f₁ x) μ :=
        (((hw_cont.sub continuous_const).max continuous_const).mul
          hf₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_t1 : Integrable ((Ω s).indicator fun y ↦ δ * (-ψ y) ^ α * f₁ y) μ :=
        (((continuous_const.mul ((ψ.contMDiff.continuous.neg).rpow_const fun _ ↦
          Or.inr hα_pos.le)).mul hf₁_cont).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).indicator (hΩ_meas s)
      have hint_t2 : Integrable ((Ω s).indicator fun y ↦ δ * Λ ^ α * f₁ y) μ :=
        ((continuous_const.mul hf₁_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator (hΩ_meas s)
      have hAs_split : As ≤
          (∫ x, (Ω s).indicator (fun y ↦ δ * (-ψ y) ^ α * f₁ y) x ∂μ) / V +
          (∫ x, (Ω s).indicator (fun y ↦ δ * Λ ^ α * f₁ y) x ∂μ) / V := by
        rw [← add_div, ← integral_add hint_t1 hint_t2]
        exact div_le_div_of_nonneg_right (integral_mono hint_lhs (hint_t1.add hint_t2) hpt)
          hV_pos.le
      -- Simplify Term 2: `δ * Λ ^ α = Aε / η ^ n`.
      have hterm2 : (∫ x, (Ω s).indicator (fun y ↦ δ * Λ ^ α * f₁ y) x ∂μ) / V =
          Aε * phi s / η ^ n := by
        rw [integral_indicator (hΩ_meas s)]
        have hmul : ∫ x in Ω s, δ * Λ ^ α * f₁ x ∂μ = (δ * Λ ^ α) * ∫ x in Ω s, f₁ x ∂μ :=
          integral_const_mul (δ * Λ ^ α) f₁
        rw [hmul]
        have hδΛ : δ * Λ ^ α = Aε / η ^ n := by
          have hΛ_pow : Λ ^ α = α ^ α * Aε ^ α / η ^ n := by
            dsimp only [Λ]
            rw [Real.div_rpow (mul_nonneg hα_pos.le hAε_pos.le) (pow_nonneg hη_pos.le _),
              Real.mul_rpow hα_pos.le hAε_pos.le,
              ← Real.rpow_natCast η (n + 1), ← Real.rpow_mul hη_pos.le]
            have h1 : ((n + 1 : ℕ) : ℝ) * α = (n : ℝ) := by
              dsimp only [α]; push_cast; field_simp [hn1_pos.ne']
            rw [h1, Real.rpow_natCast]
          have h2 : α ^ (-α) * α ^ α = 1 := by
            rw [← Real.rpow_add hα_pos, neg_add_cancel, Real.rpow_zero]
          have h3 : Aε ^ (1 / ((n : ℝ) + 1)) * Aε ^ α = Aε := by
            rw [← Real.rpow_add hAε_pos]
            have he : 1 / ((n : ℝ) + 1) + α = 1 := by
              dsimp only [α]; field_simp [hn1_pos.ne']; ring
            rw [he, Real.rpow_one]
          rw [hΛ_pow]; dsimp only [δ]
          calc α ^ (-α) * Aε ^ (1 / ((n : ℝ) + 1)) * (α ^ α * Aε ^ α / η ^ n)
              = (α ^ (-α) * α ^ α) * (Aε ^ (1 / ((n : ℝ) + 1)) * Aε ^ α) / η ^ n := by ring
            _ = Aε / η ^ n := by rw [h2, h3, one_mul]
        rw [hδΛ]; dsimp only [phi]; ring
      -- Bound Term 1 by Hölder `(r, r')` then Hölder `(pr, q)` + integrability theorem.
      have hterm1 : (∫ x, (Ω s).indicator (fun y ↦ δ * (-ψ y) ^ α * f₁ y) x ∂μ) / V ≤
          K₀ * Aε ^ (1 / ((n : ℝ) + 1)) * phi s ^ (1 - 1 / r) := by
        let g₁ : M → ℝ := fun y ↦ (-ψ y) ^ α * f₁ y ^ (1 / r)
        let g₂ : M → ℝ := (Ω s).indicator fun y ↦ f₁ y ^ (1 / r')
        have hg₁_nn : ∀ y, 0 ≤ g₁ y := fun y ↦
          mul_nonneg (Real.rpow_nonneg (neg_nonneg.mpr (hψ_nonpos y)) _)
            (Real.rpow_nonneg (hf₁_nn y) _)
        have hg₂_nn : ∀ y, 0 ≤ g₂ y := fun y ↦
          indicator_nonneg (fun z _ ↦ Real.rpow_nonneg (hf₁_nn z) _) y
        have hg₁_cont : Continuous g₁ :=
          ((ψ.contMDiff.continuous.neg).rpow_const fun _ ↦ Or.inr hα_pos.le).mul
            (hf₁_cont.rpow_const fun _ ↦ Or.inr (by positivity))
        have hg₁_mem : MemLp g₁ (ENNReal.ofReal r) μ :=
          hg₁_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hg₂_mem : MemLp g₂ (ENNReal.ofReal r') μ := by
          have hb : MemLp (fun y ↦ f₁ y ^ (1 / r')) (ENNReal.ofReal r') μ :=
            (hf₁_cont.rpow_const fun _ ↦ Or.inr (by positivity)).memLp_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          exact hb.indicator (hΩ_meas s).nullMeasurableSet
        have hprod_eq (y : M) :
            (Ω s).indicator (fun z ↦ (-ψ z) ^ α * f₁ z) y = g₁ y * g₂ y := by
          by_cases hy : y ∈ Ω s
          · rw [indicator_of_mem hy]; dsimp only [g₁, g₂]; rw [indicator_of_mem hy]
            have h1 : f₁ y ^ (1 / r) * f₁ y ^ (1 / r') = f₁ y := by
              rw [← Real.rpow_add (hf₁_pos y), hrr'_inv, Real.rpow_one]
            calc (-ψ y) ^ α * f₁ y = (-ψ y) ^ α * (f₁ y ^ (1 / r) * f₁ y ^ (1 / r')) := by rw [h1]
              _ = (-ψ y) ^ α * f₁ y ^ (1 / r) * f₁ y ^ (1 / r') := by ring
          · rw [indicator_of_notMem hy]; dsimp only [g₂]; rw [indicator_of_notMem hy, mul_zero]
        have hg₁_pow (y : M) : g₁ y ^ r = (-ψ y) ^ (2 * (n : ℝ)) * f₁ y := by
          dsimp only [g₁]
          rw [Real.mul_rpow (Real.rpow_nonneg (neg_nonneg.mpr (hψ_nonpos y)) _)
              (Real.rpow_nonneg (hf₁_nn y) _),
            ← Real.rpow_mul (neg_nonneg.mpr (hψ_nonpos y)), ← Real.rpow_mul (hf₁_nn y),
            one_div_mul_cancel (by positivity : r ≠ 0), Real.rpow_one]
          congr 2; dsimp only [α, r]; field_simp [hn1_pos.ne']
        have hg₂_pow (y : M) : g₂ y ^ r' = (Ω s).indicator f₁ y := by
          dsimp only [g₂]
          by_cases hy : y ∈ Ω s
          · rw [indicator_of_mem hy, indicator_of_mem hy, ← Real.rpow_mul (hf₁_nn y),
              one_div_mul_cancel hrr'.symm.pos.ne', Real.rpow_one]
          · rw [indicator_of_notMem hy, indicator_of_notMem hy,
              Real.zero_rpow hrr'.symm.pos.ne']
        have hH1 := integral_mul_le_Lp_mul_Lq_of_nonneg hrr' (ae_of_all _ hg₁_nn)
          (ae_of_all _ hg₂_nn) hg₁_mem hg₂_mem
        simp_rw [← hprod_eq, hg₁_pow, hg₂_pow, integral_indicator (hΩ_meas s)] at hH1
        -- Second Hölder `(pr, q)` on `∫ (-ψ)^(2n) * f₁ dμ`.
        have hH2 : ∫ y, (-ψ y) ^ (2 * (n : ℝ)) * f₁ y ∂μ ≤ B * C_int ^ (1 / q) := by
          have hf₁_memp : MemLp f₁ (ENNReal.ofReal pr) μ :=
            hf₁_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hψ_memq : MemLp (fun y ↦ (-ψ y) ^ (2 * (n : ℝ))) (ENNReal.ofReal q) μ :=
            ((ψ.contMDiff.continuous.neg).rpow_const fun _ ↦
              Or.inr (by positivity)).memLp_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          have h2 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ hf₁_nn)
            (ae_of_all _ fun y ↦ Real.rpow_nonneg (neg_nonneg.mpr (hψ_nonpos y)) _)
            hf₁_memp hψ_memq
          have hcomm : (∫ y, (-ψ y) ^ (2 * (n : ℝ)) * f₁ y ∂μ) =
              ∫ y, f₁ y * (-ψ y) ^ (2 * (n : ℝ)) ∂μ :=
            integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
          have hpowQ : (fun y ↦ ((-ψ y) ^ (2 * (n : ℝ))) ^ q) = fun y ↦ (-ψ y) ^ Q :=
            funext fun y ↦ by rw [← Real.rpow_mul (neg_nonneg.mpr (hψ_nonpos y))]
          have hC_bd : ∫ y, (-ψ y) ^ Q ∂μ ≤ C_int := hC_int ψ hψ_mem hψ_sup
          rw [hcomm]; rw [hpowQ] at h2
          exact h2.trans (mul_le_mul hf₁_lp
            (Real.rpow_le_rpow (integral_nonneg fun y ↦ Real.rpow_nonneg
              (neg_nonneg.mpr (hψ_nonpos y)) _) hC_bd (by positivity))
            (Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg
              (neg_nonneg.mpr (hψ_nonpos y)) _) _) hB)
        have hpull : (∫ x, (Ω s).indicator (fun y ↦ δ * (-ψ y) ^ α * f₁ y) x ∂μ) =
            δ * ∫ x, (Ω s).indicator (fun y ↦ (-ψ y) ^ α * f₁ y) x ∂μ := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          dsimp only
          by_cases hy : y ∈ Ω s
          · rw [indicator_of_mem hy, indicator_of_mem hy]; ring
          · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
        have hV_split : V = V ^ (1 / r) * V ^ (1 / r') := by
          rw [← Real.rpow_add hV_pos, hrr'_inv, Real.rpow_one]
        have h1r' : 1 / r' = 1 - 1 / r := by linarith [hrr'_inv]
        have hH1' : (∫ x, (Ω s).indicator (fun y ↦ (-ψ y) ^ α * f₁ y) x ∂μ) / V ≤
            ((B * C_int ^ (1 / q)) / V) ^ (1 / r) * phi s ^ (1 - 1 / r) := by
          calc (∫ x, (Ω s).indicator (fun y ↦ (-ψ y) ^ α * f₁ y) x ∂μ) / V
              ≤ ((∫ y, (-ψ y) ^ (2 * (n : ℝ)) * f₁ y ∂μ) ^ (1 / r) *
                  (∫ y in Ω s, f₁ y ∂μ) ^ (1 / r')) / (V ^ (1 / r) * V ^ (1 / r')) := by
                rw [← hV_split, integral_indicator (hΩ_meas s)]
                exact div_le_div_of_nonneg_right hH1 hV_pos.le
            _ = ((∫ y, (-ψ y) ^ (2 * (n : ℝ)) * f₁ y ∂μ) / V) ^ (1 / r) *
                  ((∫ y in Ω s, f₁ y ∂μ) / V) ^ (1 / r') := by
                rw [Real.div_rpow (integral_nonneg fun y ↦ mul_nonneg
                    (Real.rpow_nonneg (neg_nonneg.mpr (hψ_nonpos y)) _) (hf₁_nn y)) hV_pos.le,
                  Real.div_rpow (setIntegral_nonneg (hΩ_meas s) fun y _ ↦ hf₁_nn y) hV_pos.le]
                ring
            _ ≤ ((B * C_int ^ (1 / q)) / V) ^ (1 / r) * phi s ^ (1 - 1 / r) := by
                rw [h1r']
                exact mul_le_mul_of_nonneg_right
                  (Real.rpow_le_rpow (div_nonneg (integral_nonneg fun y ↦ mul_nonneg
                    (Real.rpow_nonneg (neg_nonneg.mpr (hψ_nonpos y)) _) (hf₁_nn y)) hV_pos.le)
                    (div_le_div_of_nonneg_right hH2 hV_pos.le) (by positivity))
                  (Real.rpow_nonneg (hphi_nn s) _)
        rw [hpull, mul_div_assoc]
        calc δ * ((∫ x, (Ω s).indicator (fun y ↦ (-ψ y) ^ α * f₁ y) x ∂μ) / V)
            ≤ δ * (((B * C_int ^ (1 / q)) / V) ^ (1 / r) * phi s ^ (1 - 1 / r)) :=
              mul_le_mul_of_nonneg_left hH1' hδ_pos.le
          _ = K₀ * Aε ^ (1 / ((n : ℝ) + 1)) * phi s ^ (1 - 1 / r) := by dsimp only [δ, K₀]; ring
      linarith [hAs_split, hterm1, hterm2]
    -- Let `ε = 1 / (k + 1) → 0` using `As ≤ A_ε ≤ As + ε / 2`.
    have hA_lim : Tendsto (fun k : ℕ ↦ (∫ x, tauEps (1 / ((k : ℝ) + 1)) (w x - s) * f₁ x ∂μ) / V)
        atTop (𝓝 As) := by
      have hup_lim : Tendsto (fun k : ℕ ↦ As + (1 / ((k : ℝ) + 1)) / 2) atTop (𝓝 As) := by
        simpa only [zero_div, add_zero] using
          (tendsto_const_nhds (x := As)).add (tendsto_one_div_add_atTop_nhds_zero_nat.div_const 2)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup_lim
        (fun k ↦ ?_) (fun k ↦ ?_)
      · have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        refine div_le_div_of_nonneg_right ?_ hV_pos.le
        exact integral_mono
          ((((hw_cont.sub continuous_const).max continuous_const).mul
            hf₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((((contDiff_tauEps hε).continuous.comp (hw_cont.sub continuous_const)).mul
            hf₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          fun x ↦ mul_le_mul_of_nonneg_right (max_le_tauEps hε (w x - s)) (hf₁_nn x)
      · have hε : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have h1 : (∫ x, tauEps (1 / ((k : ℝ) + 1)) (w x - s) * f₁ x ∂μ) ≤
            (∫ x, max (w x - s) 0 * f₁ x ∂μ) + (1 / ((k : ℝ) + 1)) / 2 * V := by
          have hint1 : Integrable (fun x ↦ max (w x - s) 0 * f₁ x) μ :=
            (((hw_cont.sub continuous_const).max continuous_const).mul
              hf₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hint2 : Integrable (fun x ↦ (1 / ((k : ℝ) + 1)) / 2 * f₁ x) μ :=
            (continuous_const.mul hf₁_cont).integrable_of_hasCompactSupport
              (HasCompactSupport.of_compactSpace _)
          rw [← hf₁_int_univ, ← integral_const_mul, ← integral_add hint1 hint2]
          refine integral_mono
            ((((contDiff_tauEps hε).continuous.comp (hw_cont.sub continuous_const)).mul
              hf₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (hint1.add hint2) fun x ↦ ?_
          have hle := mul_le_mul_of_nonneg_right (tauEps_le_max_add hε (w x - s)) (hf₁_nn x)
          dsimp only [Pi.add_apply]; linarith
        have h2 := div_le_div_of_nonneg_right h1 hV_pos.le
        rw [add_div, mul_div_cancel_right₀ _ hV_pos.ne'] at h2
        exact h2
    have hAs_ineq : As ≤ K₀ * As ^ (1 / ((n : ℝ) + 1)) * phi s ^ (1 - 1 / r) +
        As * phi s / η ^ n := by
      have hrhs_lim : Tendsto
          (fun k : ℕ ↦
            K₀ * ((∫ x, tauEps (1 / ((k : ℝ) + 1)) (w x - s) * f₁ x ∂μ) / V) ^ (1 / ((n : ℝ) + 1)) *
              phi s ^ (1 - 1 / r) +
            ((∫ x, tauEps (1 / ((k : ℝ) + 1)) (w x - s) * f₁ x ∂μ) / V) * phi s / η ^ n)
          atTop
          (𝓝 (K₀ * As ^ (1 / ((n : ℝ) + 1)) * phi s ^ (1 - 1 / r) + As * phi s / η ^ n)) := by
        refine ((tendsto_const_nhds.mul
          (hA_lim.rpow_const (Or.inr (by positivity)))).mul tendsto_const_nhds).add
          ((hA_lim.mul tendsto_const_nhds).div_const _)
      exact ge_of_tendsto hrhs_lim (Eventually.of_forall fun k ↦
        hstep_eps (1 / ((k : ℝ) + 1)) (by positivity))
    -- Absorb `As * phi s / η^n ≤ As / 2` since `phi s ≤ phi s₀ ≤ η^n / 2`.
    have hphi_le : phi s ≤ η ^ n / 2 := (hphi_anti hs).trans hphi_s₀
    have habs : As * phi s / η ^ n ≤ As / 2 := by
      have h1 : phi s / η ^ n ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (pow_pos hη_pos n) two_pos]
        have := (le_div_iff₀ two_pos).mp hphi_le
        linarith
      calc As * phi s / η ^ n = As * (phi s / η ^ n) := by ring
        _ ≤ As * (1 / 2) := mul_le_mul_of_nonneg_left h1 hAs_nn
        _ = As / 2 := by ring
    have hhalf : As ≤ (2 * K₀) * As ^ (1 / ((n : ℝ) + 1)) * phi s ^ (1 - 1 / r) := by linarith
    rcases hAs_nn.eq_or_lt with hAs0 | hAs_pos
    · rw [← hAs0]; exact mul_nonneg hM₀_pos.le (Real.rpow_nonneg (hphi_nn s) _)
    · have hdiv : As ^ α ≤ (2 * K₀) * phi s ^ (1 - 1 / r) := by
        have h1 : As / As ^ (1 / ((n : ℝ) + 1)) = As ^ α := by
          have hexp_eq : (1 : ℝ) + -(1 / ((n : ℝ) + 1)) = α := by
            dsimp only [α]; field_simp [hn1_pos.ne']; ring
          rw [div_eq_mul_inv, ← Real.rpow_neg hAs_pos.le,
            ← Real.rpow_one_add' hAs_pos.le (hexp_eq.symm ▸ hα_pos.ne'), hexp_eq]
        rw [← h1, div_le_iff₀ (Real.rpow_pos_of_pos hAs_pos _)]
        linarith
      have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hAs_pos.le _) hdiv
        (by positivity : (0 : ℝ) ≤ ((n : ℝ) + 1) / (n : ℝ))
      rw [← Real.rpow_mul hAs_pos.le, Real.mul_rpow (by positivity)
        (Real.rpow_nonneg (hphi_nn s) _), ← Real.rpow_mul (hphi_nn s)] at hpow
      have hα_inv : α * (((n : ℝ) + 1) / (n : ℝ)) = 1 := by
        dsimp only [α]; field_simp [hn_pos.ne', hn1_pos.ne']
      have hβ_eq : (1 - 1 / r) * (((n : ℝ) + 1) / (n : ℝ)) = β := by
        dsimp only [r, β]; field_simp [hn_pos.ne', hn1_pos.ne']; ring
      rw [hα_inv, Real.rpow_one, hβ_eq] at hpow
      exact hpow.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (hphi_nn s) _))
  -- Chebyshev + Stampacchia on `phi`.
  have hrec (k h : ℝ) (hk : s₀ ≤ k) (hkh : k < h) :
      phi h ≤ (M₀ / (h - k)) ^ (1 : ℝ) * phi k ^ β := by
    rw [Real.rpow_one, div_mul_eq_mul_div, le_div_iff₀ (sub_pos.mpr hkh)]
    have hcheb : (h - k) * phi h ≤ (∫ x, max (w x - k) 0 * f₁ x ∂μ) / V := by
      dsimp only [phi]; rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ hV_pos.le
      rw [← integral_const_mul, ← integral_indicator (hΩ_meas h)]
      refine integral_mono
        (((continuous_const.mul hf₁_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)).indicator (hΩ_meas h))
        ((((hw_cont.sub continuous_const).max continuous_const).mul
          hf₁_cont).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) fun x ↦ ?_
      by_cases hx : x ∈ Ω h
      · rw [indicator_of_mem hx]
        have hlt : h - k ≤ w x - k := by linarith [show h < w x from hx]
        exact mul_le_mul_of_nonneg_right (hlt.trans (le_max_left _ _)) (hf₁_nn x)
      · rw [indicator_of_notMem hx]
        exact mul_nonneg (le_max_right _ _) (hf₁_nn x)
    have hb := hA_bound k hk
    linarith
  have hstamp := apply_add_eq_zero_of_le_div_sub_rpow_mul_rpow hM₀_pos zero_lt_one hβ1
    (fun h _ ↦ hphi_nn h) (hphi_anti.antitoneOn _) hrec
  have hβ_sub : (β - 1) / 1 = 1 / (2 * (n : ℝ)) := by dsimp only [β]; ring
  rw [hβ_sub] at hstamp
  set S_end : ℝ := s₀ + C_tot * phi s₀ ^ (1 / (2 * (n : ℝ)))
  have hphi_zero : phi S_end = 0 := by
    have heq : s₀ + M₀ * phi s₀ ^ (1 / (2 * (n : ℝ))) * (2 : ℝ) ^ (β / (β - 1)) = S_end := by
      dsimp only [S_end, C_tot]; ring
    rwa [heq] at hstamp
  -- Since `f₁ > 0` and `Ω S_end` is open with `∫_{Ω S_end} f₁ = 0`, `Ω S_end = ∅`!
  intro x
  by_contra hgt
  push Not at hgt
  have hne : (Ω S_end).Nonempty := ⟨x, hgt⟩
  have hμ_pos : 0 < μ (Ω S_end) := (hΩ_open S_end).measure_pos μ hne
  have hint_zero : ∫ y in Ω S_end, f₁ y ∂μ = 0 := by
    have h1 : (∫ y in Ω S_end, f₁ y ∂μ) / V = 0 := hphi_zero
    exact (div_eq_zero_iff.mp h1).resolve_right hV_pos.ne'
  have hae : f₁ =ᵐ[μ.restrict (Ω S_end)] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun y ↦ hf₁_nn y)
      (hf₁_cont.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn).mp hint_zero
  have hpos_ae : ∀ᵐ y ∂(μ.restrict (Ω S_end)), (0 : ℝ) < f₁ y := ae_of_all _ hf₁_pos
  have hfalse_ae : ∀ᵐ y ∂(μ.restrict (Ω S_end)), False := by
    filter_upwards [hae, hpos_ae] with y hy0 hypos
    exact hypos.ne' hy0
  have hzero_m : μ.restrict (Ω S_end) Set.univ = 0 := by
    simpa [ae_iff] using hfalse_ae
  rw [Measure.restrict_apply_univ] at hzero_m
  exact hμ_pos.ne' hzero_m

end GPTIteration

/-! ### Part 4: Uniform GPT $L^\infty$ oscillation bound and $L^p \to C^0$ stability -/

section GPTBounds

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [ConnectedSpace M] [T2Space M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Guo–Phong–Tong uniform $L^\infty$ oscillation bound** (conditional on smooth Yau): for any
`p ∈ (1, ∞)` and finite `B < ⊤`, every normalized smooth Kähler potential `φ` with
`eLpNorm (maRatio hσ (σ.perturbedForm φ) hn) p hσ.kahlerVolMeasure ≤ B` satisfies `-C ≤ φ ≤ 0`. -/
theorem exists_gpt_osc_bound_of_smooth_yau
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (hYau : SmoothYauHyp hσ hn)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
        φ ∈ σ.kahlerPotentials → sSup (Set.range φ) = 0 →
        eLpNorm (maRatio hσ (σ.perturbedForm φ) hn) p hσ.kahlerVolMeasure ≤ B →
        ∀ x : M, -C ≤ φ x ∧ φ x ≤ 0 := by
  have _ : IsFiniteMeasure hσ.kahlerVolMeasure := hσ.isFiniteMeasure_kahlerVolMeasure
  set μ := hσ.kahlerVolMeasure
  set V : ℝ := (μ Set.univ).toReal
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos hσ.kahlerVolMeasure_univ_pos.ne' (measure_ne_top μ Set.univ)
  set Br : ℝ := B.toReal
  have hBr_nn : 0 ≤ Br := ENNReal.toReal_nonneg
  have hB_eq : ENNReal.ofReal Br = B := ENNReal.ofReal_toReal hB
  set pr : ℝ := p.toReal
  set q : ℝ := pr / (pr - 1)
  have hpq : pr.HolderConjugate q := holderConjugate_toReal_of_one_lt hp1 hptop
  have hq1 : 1 ≤ q := hpq.symm.lt.le
  obtain ⟨Cq, hCq_nn, hCq⟩ :=
    hσ.exists_integral_neg_rpow_le_of_mem_kahlerPotentials_sSup hq1
  obtain ⟨C_gpt, hC_gpt_nn, hgpt⟩ := gpt_sublevel_iteration hσ hn hn0 hYau hp1 hptop hBr_nn
  set s₀ : ℝ := 2 * Br * Cq ^ (1 / q) / V + 1
  have hs₀_pos : 0 < s₀ := by positivity
  set C : ℝ := s₀ + C_gpt
  refine ⟨C, by positivity, fun φ hφ hsup hnorm x ↦ ?_⟩
  have hbdd : BddAbove (Set.range φ) := by
    rw [← Set.image_univ]; exact (isCompact_univ.image φ.contMDiff.continuous).bddAbove
  have hle0 : ∀ y, φ y ≤ 0 := fun y ↦ hsup ▸ le_csSup hbdd ⟨y, rfl⟩
  refine ⟨?_, hle0 x⟩
  have hω : (σ.perturbedForm φ).IsKahler E := hσ.isKahler_perturbedForm_of_mem hφ
  set f : M → ℝ := maRatio hσ (σ.perturbedForm φ) hn
  have hf_cont : Continuous f := (contMDiff_maRatio hσ (σ.perturbedForm φ) hn).continuous
  have hf_nn : ∀ y, 0 ≤ f y := fun y ↦ (maRatio_pos hσ hω hn y).le
  have hnorm' : eLpNorm f p μ ≤ ENNReal.ofReal Br := hB_eq.symm ▸ hnorm
  have hf_lp : (∫ y, f y ^ pr ∂μ) ^ (1 / pr) ≤ Br :=
    integral_rpow_le_of_eLpNorm_le hf_cont hf_nn hp1 hptop hBr_nn hnorm'
  -- Markov + Hölder `(pr, q)` + integrability gives `phi s₀ ≤ 1 / 2`.
  let Ω : Set M := {y | s₀ < 0 * φ y - φ y}
  have hΩ_meas : MeasurableSet Ω :=
    (isOpen_lt continuous_const ((continuous_const.mul φ.contMDiff.continuous).sub
      φ.contMDiff.continuous)).measurableSet
  have hmarkov : s₀ * ((∫ y in Ω, f y ∂μ) / V) ≤ (∫ y, (-φ y) * f y ∂μ) / V := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ hV_pos.le
    rw [← integral_const_mul, ← integral_indicator hΩ_meas]
    refine integral_mono
      (((continuous_const.mul hf_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).indicator hΩ_meas)
      ((φ.contMDiff.continuous.neg.mul hf_cont).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) fun y ↦ ?_
    by_cases hy : y ∈ Ω
    · rw [indicator_of_mem hy]
      have h1 : s₀ ≤ -φ y := by
        have hlt : s₀ < 0 * φ y - φ y := hy
        linarith
      exact mul_le_mul_of_nonneg_right h1 (hf_nn y)
    · rw [indicator_of_notMem hy]
      exact mul_nonneg (neg_nonneg.mpr (hle0 y)) (hf_nn y)
  have hholder : ∫ y, (-φ y) * f y ∂μ ≤ Br * Cq ^ (1 / q) := by
    have hcomm : (∫ y, (-φ y) * f y ∂μ) = ∫ y, f y * (-φ y) ∂μ :=
      integral_congr_ae (ae_of_all _ fun y ↦ mul_comm _ _)
    rw [hcomm]
    have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ hf_nn)
      (ae_of_all _ fun y ↦ neg_nonneg.mpr (hle0 y))
      (hf_cont.memLp_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _))
      (φ.contMDiff.continuous.neg.memLp_of_hasCompactSupport (μ := μ)
        (HasCompactSupport.of_compactSpace _))
    exact h1.trans (mul_le_mul hf_lp
      (Real.rpow_le_rpow (integral_nonneg fun y ↦ Real.rpow_nonneg (neg_nonneg.mpr (hle0 y)) _)
        (hCq φ hφ hsup) (by positivity))
      (Real.rpow_nonneg (integral_nonneg fun y ↦ Real.rpow_nonneg (neg_nonneg.mpr (hle0 y)) _) _)
      hBr_nn)
  have hphi_le : (∫ y in Ω, f y ∂μ) / V ≤ (1 - 0 : ℝ) ^ n / 2 := by
    rw [sub_zero, one_pow]
    have h1 : s₀ * ((∫ y in Ω, f y ∂μ) / V) ≤ Br * Cq ^ (1 / q) / V :=
      hmarkov.trans (div_le_div_of_nonneg_right hholder hV_pos.le)
    have h2 : Br * Cq ^ (1 / q) / V ≤ s₀ * (1 / 2) := by
      have heq : s₀ * (1 / 2) = Br * Cq ^ (1 / q) / V + 1 / 2 := by dsimp only [s₀]; ring
      linarith
    have h3 : s₀ * ((∫ y in Ω, f y ∂μ) / V) ≤ s₀ * (1 / 2) := h1.trans h2
    exact le_of_mul_le_mul_left h3 hs₀_pos
  have hbound := hgpt φ φ hφ hφ hnorm' 0 le_rfl zero_lt_one s₀ hphi_le x
  have hphi_nn : 0 ≤ (∫ y in Ω, f y ∂μ) / V :=
    div_nonneg (setIntegral_nonneg hΩ_meas fun y _ ↦ hf_nn y) hV_pos.le
  have hphi_le1 : ((∫ y in Ω, f y ∂μ) / V) ^ (1 / (2 * (n : ℝ))) ≤ 1 := by
    have h1 : (∫ y in Ω, f y ∂μ) / V ≤ 1 := by
      have := hphi_le; rw [sub_zero, one_pow] at this; linarith
    exact Real.rpow_le_one hphi_nn h1 (by positivity)
  have h2 : 0 * φ x - φ x ≤ s₀ + C_gpt * 1 :=
    hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hphi_le1 hC_gpt_nn))
  dsimp only [C]
  linarith

/-- **Guo–Phong–Tong $L^p \to C^0$ stability theorem** (conditional on smooth Yau): for any
`p ∈ (1, ∞)`, finite `B < ⊤`, and `ε > 0`, there exists `δ > 0` such that any two normalized
smooth Kähler potentials `φ₁, φ₂` with `‖fᵢ‖_{L^p} ≤ B` and `‖f₁ - f₂‖_{L^p} ≤ δ` satisfy
`∀ x, |φ₁ x - φ₂ x| ≤ ε`. -/
theorem exists_gpt_stability_of_smooth_yau
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (hYau : SmoothYauHyp hσ hn)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤)
    {B : ℝ≥0∞} (hB : B ≠ ⊤) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (φ₁ φ₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
        φ₁ ∈ σ.kahlerPotentials → φ₂ ∈ σ.kahlerPotentials →
        sSup (Set.range φ₁) = 0 → sSup (Set.range φ₂) = 0 →
        eLpNorm (maRatio hσ (σ.perturbedForm φ₁) hn) p hσ.kahlerVolMeasure ≤ B →
        eLpNorm (maRatio hσ (σ.perturbedForm φ₂) hn) p hσ.kahlerVolMeasure ≤ B →
        eLpNorm (fun x ↦ maRatio hσ (σ.perturbedForm φ₁) hn x -
            maRatio hσ (σ.perturbedForm φ₂) hn x) p hσ.kahlerVolMeasure ≤ ENNReal.ofReal δ →
        ∀ x : M, |φ₁ x - φ₂ x| ≤ ε := by
  have _ : IsFiniteMeasure hσ.kahlerVolMeasure := hσ.isFiniteMeasure_kahlerVolMeasure
  set μ := hσ.kahlerVolMeasure
  set V : ℝ := (μ Set.univ).toReal
  have hV_pos : 0 < V :=
    ENNReal.toReal_pos hσ.kahlerVolMeasure_univ_pos.ne' (measure_ne_top μ Set.univ)
  set Br : ℝ := B.toReal
  have hBr_nn : 0 ≤ Br := ENNReal.toReal_nonneg
  have hB_eq : ENNReal.ofReal Br = B := ENNReal.ofReal_toReal hB
  set pr : ℝ := p.toReal
  set q : ℝ := pr / (pr - 1)
  have hpq : pr.HolderConjugate q := holderConjugate_toReal_of_one_lt hp1 hptop
  have hq_pos : 0 < q := hpq.symm.pos
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := exists_gpt_osc_bound_of_smooth_yau hσ hn hn0 hYau hp1 hptop hB
  obtain ⟨C_gpt, hC_gpt_nn, hgpt⟩ := gpt_sublevel_iteration hσ hn hn0 hYau hp1 hptop hBr_nn
  obtain ⟨C_bl, hC_bl_nn, hbl⟩ := blocki_l2_stability hσ hn hn0 hC₀_nn
  -- Choose `η ∈ (0, 1/2)` small enough so that `(6 * C₀ + 1) * η + C_gpt * √η ≤ ε / 2`.
  have hK_pos : 0 < 6 * C₀ + 1 + C_gpt := by positivity
  set η : ℝ := min (1 / 2) ((ε / (2 * (6 * C₀ + 1 + C_gpt))) ^ 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (sq_pos_of_pos (by positivity))
  have hη_lt1 : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_le1 : η ≤ 1 := hη_lt1.le
  have hη_bound : (6 * C₀ + 1) * η + C_gpt * Real.sqrt η ≤ ε / 2 := by
    have hsq : Real.sqrt η ≤ ε / (2 * (6 * C₀ + 1 + C_gpt)) := by
      have h1 : η ≤ (ε / (2 * (6 * C₀ + 1 + C_gpt))) ^ 2 := min_le_right _ _
      exact (Real.sqrt_le_sqrt h1).trans (le_of_eq (Real.sqrt_sq (by positivity)))
    have hη_le_sq : η ≤ Real.sqrt η := by
      conv_lhs => rw [← Real.sqrt_sq hη_pos.le]
      exact Real.sqrt_le_sqrt (by rw [sq]; exact mul_le_of_le_one_left hη_pos.le hη_le1)
    calc (6 * C₀ + 1) * η + C_gpt * Real.sqrt η
        ≤ (6 * C₀ + 1 + C_gpt) * Real.sqrt η := by nlinarith
      _ ≤ (6 * C₀ + 1 + C_gpt) * (ε / (2 * (6 * C₀ + 1 + C_gpt))) :=
            mul_le_mul_of_nonneg_left hsq hK_pos.le
      _ = ε / 2 := by field_simp [hK_pos.ne']
  -- Choose `L_req > 0` so that `(Br + 1) / V * (L_req / η) ^ (1 / q) ≤ η^n / 2`.
  set t_req : ℝ := V * η ^ n / (2 * (Br + 1))
  have ht_req_pos : 0 < t_req := by positivity
  set L_req : ℝ := η * t_req ^ q
  have hL_req_pos : 0 < L_req := by positivity
  -- Choose `I_req > 0` so that `V * (C_bl + 1) * max I_req (I_req ^ (1 / 2^(n-1))) ≤ L_req^2`.
  set γ : ℝ := 1 / (2 : ℝ) ^ (n - 1)
  have hγ_pos : 0 < γ := by positivity
  set U_req : ℝ := min 1 (L_req ^ 2 / (V * (C_bl + 1)))
  have hU_req_pos : 0 < U_req := lt_min one_pos (by positivity)
  set I_req : ℝ := min U_req (U_req ^ (1 / γ))
  have hI_req_pos : 0 < I_req := lt_min hU_req_pos (Real.rpow_pos_of_pos hU_req_pos _)
  -- Choose `δ > 0` so that `2 * (C₀ + 1) * V ^ (1 / q) * δ ≤ I_req`.
  set δ : ℝ := I_req / (2 * (C₀ + 1) * V ^ (1 / q))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun φ₁ φ₂ hφ₁ hφ₂ hsup₁ hsup₂ hnorm₁ hnorm₂ hdiff ↦ ?_⟩
  have hbd₁ : ∀ x, |φ₁ x| ≤ C₀ := fun x ↦
    abs_le.mpr ⟨(hC₀ φ₁ hφ₁ hsup₁ hnorm₁ x).1, (hC₀ φ₁ hφ₁ hsup₁ hnorm₁ x).2.trans hC₀_nn⟩
  have hbd₂ : ∀ x, |φ₂ x| ≤ C₀ := fun x ↦
    abs_le.mpr ⟨(hC₀ φ₂ hφ₂ hsup₂ hnorm₂ x).1, (hC₀ φ₂ hφ₂ hsup₂ hnorm₂ x).2.trans hC₀_nn⟩
  -- Bound Błocki energy `I` by `I_req`.
  have hω₁ : (σ.perturbedForm φ₁).IsKahler E := hσ.isKahler_perturbedForm_of_mem hφ₁
  have hω₂ : (σ.perturbedForm φ₂).IsKahler E := hσ.isKahler_perturbedForm_of_mem hφ₂
  set f₁ : M → ℝ := maRatio hσ (σ.perturbedForm φ₁) hn
  set f₂ : M → ℝ := maRatio hσ (σ.perturbedForm φ₂) hn
  have hf₁_cont : Continuous f₁ := (contMDiff_maRatio hσ (σ.perturbedForm φ₁) hn).continuous
  have hf₂_cont : Continuous f₂ := (contMDiff_maRatio hσ (σ.perturbedForm φ₂) hn).continuous
  have hbl_res := hbl φ₁ φ₂ hφ₁ hφ₂ hbd₁ hbd₂
  set I : ℝ := ∫ x, (φ₁ x - φ₂ x) ∂hω₂.kahlerVolMeasure -
      ∫ x, (φ₁ x - φ₂ x) ∂hω₁.kahlerVolMeasure
  have hI_nn : 0 ≤ I := hbl_res.1
  -- Rewrite `I = ∫ (φ₁ - φ₂) * (f₂ - f₁) dμ` via `kahlerVolMeasure_eq_withDensity_maRatio`.
  have hint_wd {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hω : (σ.perturbedForm φ).IsKahler E)
      (g : M → ℝ) :
      ∫ x, g x ∂hω.kahlerVolMeasure = ∫ x, g x * maRatio hσ (σ.perturbedForm φ) hn x ∂μ := by
    have hwd := hσ.kahlerVolMeasure_eq_withDensity_maRatio hω hn
    rw [hwd, integral_withDensity_eq_integral_toReal_smul
      ((contMDiff_maRatio hσ (σ.perturbedForm φ) hn).continuous.measurable.ennreal_ofReal)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (maRatio_pos hσ hω hn x).le, smul_eq_mul, mul_comm]
  have hI_eq : I = ∫ x, (φ₁ x - φ₂ x) * (f₂ x - f₁ x) ∂μ := by
    have hint2 : Integrable (fun x ↦ (φ₁ x - φ₂ x) * f₂ x) μ :=
      ((φ₁.contMDiff.continuous.sub φ₂.contMDiff.continuous).mul
        hf₂_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint1 : Integrable (fun x ↦ (φ₁ x - φ₂ x) * f₁ x) μ :=
      ((φ₁.contMDiff.continuous.sub φ₂.contMDiff.continuous).mul
        hf₁_cont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    dsimp only [I]
    rw [hint_wd hω₂ (fun x ↦ φ₁ x - φ₂ x), hint_wd hω₁ (fun x ↦ φ₁ x - φ₂ x),
      ← integral_sub hint2 hint1]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by ring)
  have hdiff_lp : (∫ x, |f₁ x - f₂ x| ^ pr ∂μ) ^ (1 / pr) ≤ δ := by
    refine integral_rpow_le_of_eLpNorm_le (hf₁_cont.sub hf₂_cont).abs (fun _ ↦ abs_nonneg _)
      hp1 hptop hδ_pos.le ?_
    have hnorm_abs : eLpNorm (fun x ↦ |f₁ x - f₂ x|) p μ = eLpNorm (fun x ↦ f₁ x - f₂ x) p μ :=
      eLpNorm_congr_norm_ae (hf₁_cont.sub hf₂_cont).abs.aestronglyMeasurable
        (hf₁_cont.sub hf₂_cont).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_abs])
    change eLpNorm (fun x ↦ |f₁ x - f₂ x|) p μ ≤ ENNReal.ofReal δ
    rwa [hnorm_abs]
  have hI_le : I ≤ I_req := by
    have hL1 : ∫ x, |f₁ x - f₂ x| ∂μ ≤ δ * V ^ (1 / q) := by
      have h1 := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
        (ae_of_all _ fun x ↦ abs_nonneg (f₁ x - f₂ x)) (ae_of_all _ fun _ ↦ zero_le_one)
        ((hf₁_cont.sub hf₂_cont).abs.memLp_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))
        (continuous_const.memLp_of_hasCompactSupport (μ := μ)
          (HasCompactSupport.of_compactSpace _))
      simp only [mul_one, Real.one_rpow, integral_const, measureReal_def, smul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right hdiff_lp (by positivity))
    have h2 : I ≤ 2 * C₀ * ∫ x, |f₁ x - f₂ x| ∂μ := by
      rw [hI_eq, ← integral_const_mul]
      refine integral_mono
        (((φ₁.contMDiff.continuous.sub φ₂.contMDiff.continuous).mul
          (hf₂_cont.sub hf₁_cont)).integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _))
        ((continuous_const.mul (hf₁_cont.sub hf₂_cont).abs).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)) fun x ↦ ?_
      have h1 : |φ₁ x - φ₂ x| ≤ 2 * C₀ :=
        (abs_sub _ _).trans (by linarith [hbd₁ x, hbd₂ x])
      calc (φ₁ x - φ₂ x) * (f₂ x - f₁ x)
          ≤ |(φ₁ x - φ₂ x) * (f₂ x - f₁ x)| := le_abs_self _
        _ = |φ₁ x - φ₂ x| * |f₁ x - f₂ x| := by rw [abs_mul, abs_sub_comm (f₂ x) (f₁ x)]
        _ ≤ 2 * C₀ * |f₁ x - f₂ x| := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    calc I ≤ 2 * C₀ * (δ * V ^ (1 / q)) := h2.trans (mul_le_mul_of_nonneg_left hL1 (by positivity))
      _ ≤ 2 * (C₀ + 1) * V ^ (1 / q) * δ := by
            have hnn : 0 ≤ δ * V ^ (1 / q) := by positivity
            nlinarith
      _ = I_req := by
            dsimp only [δ]
            field_simp [(by positivity : (2 * (C₀ + 1) * V ^ (1 / q)) ≠ 0)]
  -- Bound `L := ∫ |φ₁ - φ₂ - c| dμ ≤ L_req` via Cauchy–Schwarz + Błocki `L^2` stability.
  set c : ℝ := ⨍ y, (φ₁ y - φ₂ y) ∂μ
  have hc_abs : |c| ≤ 2 * C₀ := by
    have h1 : |∫ y, (φ₁ y - φ₂ y) ∂μ| ≤ 2 * C₀ * V := by
      calc |∫ y, (φ₁ y - φ₂ y) ∂μ|
          ≤ ∫ y, |φ₁ y - φ₂ y| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ _y, (2 * C₀) ∂μ := integral_mono
              ((φ₁.contMDiff.continuous.sub
                φ₂.contMDiff.continuous).abs.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))
              (integrable_const _) fun y ↦ (abs_sub _ _).trans (by linarith [hbd₁ y, hbd₂ y])
        _ = 2 * C₀ * V := by rw [integral_const, measureReal_def, smul_eq_mul]; ring
    dsimp only [c]
    rw [average_eq, measureReal_def, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hV_pos]
    exact (inv_mul_le_iff₀ hV_pos).mpr (by linarith)
  have hL2_le : ∫ x, (φ₁ x - φ₂ x - c) ^ 2 ∂μ ≤ L_req ^ 2 / V := by
    have hmax_le : max I (I ^ γ) ≤ U_req := max_le (hI_le.trans (min_le_left _ _)) (by
      have h1 : I ≤ U_req ^ (1 / γ) := hI_le.trans (min_le_right _ _)
      calc I ^ γ ≤ (U_req ^ (1 / γ)) ^ γ := Real.rpow_le_rpow hI_nn h1 hγ_pos.le
        _ = U_req := by rw [← Real.rpow_mul hU_req_pos.le, one_div_mul_cancel hγ_pos.ne',
              Real.rpow_one])
    have h1 : C_bl * max I (I ^ γ) ≤ (C_bl + 1) * U_req := by
      have hmn : 0 ≤ max I (I ^ γ) := le_trans hI_nn (le_max_left _ _)
      nlinarith
    have h2 : (C_bl + 1) * U_req ≤ L_req ^ 2 / V := by
      calc (C_bl + 1) * U_req ≤ (C_bl + 1) * (L_req ^ 2 / (V * (C_bl + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
        _ = L_req ^ 2 / V := by field_simp [hV_pos.ne', (by positivity : (C_bl + 1) ≠ 0)]
    exact hbl_res.2.trans (h1.trans h2)
  have hL1_le : ∫ x, |φ₁ x - φ₂ x - c| ∂μ ≤ L_req := by
    have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
      (ae_of_all _ fun x ↦ abs_nonneg (φ₁ x - φ₂ x - c)) (ae_of_all _ fun _ ↦ zero_le_one)
      (((φ₁.contMDiff.continuous.sub φ₂.contMDiff.continuous).sub
        continuous_const).abs.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (continuous_const.memLp_of_hasCompactSupport (μ := μ)
        (HasCompactSupport.of_compactSpace _))
    simp only [mul_one, Real.one_rpow, integral_const, measureReal_def, smul_eq_mul] at hcs
    have hsq_eq : (∫ x, |φ₁ x - φ₂ x - c| ^ (2 : ℝ) ∂μ) = ∫ x, (φ₁ x - φ₂ x - c) ^ 2 ∂μ :=
      integral_congr_ae (ae_of_all _ fun x ↦ by dsimp only; rw [Real.rpow_two, sq_abs])
    rw [hsq_eq] at hcs
    have h1 : (∫ x, (φ₁ x - φ₂ x - c) ^ 2 ∂μ) ^ (1 / (2 : ℝ)) * V ^ (1 / (2 : ℝ)) ≤
        (L_req ^ 2 / V) ^ (1 / (2 : ℝ)) * V ^ (1 / (2 : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (integral_nonneg fun _ ↦ sq_nonneg _) hL2_le (by positivity))
        (by positivity)
    have h2 : (L_req ^ 2 / V) ^ (1 / (2 : ℝ)) * V ^ (1 / (2 : ℝ)) = L_req := by
      rw [Real.div_rpow (sq_nonneg _) hV_pos.le, div_mul_cancel₀ _ (by positivity),
        ← Real.rpow_natCast L_req 2, ← Real.rpow_mul hL_req_pos.le]
      norm_num
    exact hcs.trans (h1.trans h2.le)
  -- Symmetric helper: for `u₁, u₂` with `‖uᵢ‖ ≤ 3 C₀` and `∫ |u₂ - u₁| ≤ L_req`, `u₂ - u₁ ≤ ε/2`.
  have honesided : ∀ (u₁ u₂ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯),
      u₁ ∈ σ.kahlerPotentials → u₂ ∈ σ.kahlerPotentials →
      eLpNorm (maRatio hσ (σ.perturbedForm u₁) hn) p μ ≤ B →
      (∀ x, |u₂ x| ≤ 3 * C₀) →
      (∫ x, |u₂ x - u₁ x| ∂μ ≤ L_req) →
      ∀ x : M, u₂ x - u₁ x ≤ ε / 2 := by
    intro u₁ u₂ hu₁ hu₂ hnu₁ hbu₂ hdiff_u
    set fu₁ : M → ℝ := maRatio hσ (σ.perturbedForm u₁) hn
    have hωu₁ : (σ.perturbedForm u₁).IsKahler E := hσ.isKahler_perturbedForm_of_mem hu₁
    have hfu₁_cont : Continuous fu₁ := (contMDiff_maRatio hσ (σ.perturbedForm u₁) hn).continuous
    have hfu₁_nn : ∀ y, 0 ≤ fu₁ y := fun y ↦ (maRatio_pos hσ hωu₁ hn y).le
    have hnu₁' : eLpNorm fu₁ p μ ≤ ENNReal.ofReal Br := hB_eq.symm ▸ hnu₁
    have hfu₁_lp : (∫ y, fu₁ y ^ pr ∂μ) ^ (1 / pr) ≤ Br :=
      integral_rpow_le_of_eLpNorm_le hfu₁_cont hfu₁_nn hp1 hptop hBr_nn hnu₁'
    set θ : ℝ := 1 - η
    have hθ0 : 0 ≤ θ := by dsimp only [θ]; linarith
    have hθ1 : θ < 1 := by dsimp only [θ]; linarith
    set s₀ : ℝ := 3 * η * C₀ + η
    let Ω : Set M := {y | s₀ < θ * u₂ y - u₁ y}
    have hΩ_meas : MeasurableSet Ω :=
      (isOpen_lt continuous_const ((continuous_const.mul u₂.contMDiff.continuous).sub
        u₁.contMDiff.continuous)).measurableSet
    -- On `Ω`, `η < u₂ y - u₁ y ≤ |u₂ y - u₁ y|`, so `μ.real Ω ≤ L_req / η = t_req^q`.
    have hμΩ : μ.real Ω ≤ L_req / η := by
      have h1 : η * μ.real Ω ≤ ∫ y, |u₂ y - u₁ y| ∂μ := by
        rw [mul_comm, ← smul_eq_mul, ← setIntegral_const, ← integral_indicator hΩ_meas]
        refine integral_mono
          ((integrable_const η).indicator hΩ_meas)
          ((u₂.contMDiff.continuous.sub u₁.contMDiff.continuous).abs.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) fun y ↦ ?_
        by_cases hy : y ∈ Ω
        · rw [indicator_of_mem hy]
          have hlt : 3 * η * C₀ + η < (1 - η) * u₂ y - u₁ y := hy
          have hbu := (abs_le.mp (hbu₂ y)).1
          have : η < u₂ y - u₁ y := by nlinarith
          exact this.le.trans (le_abs_self _)
        · rw [indicator_of_notMem hy]; exact abs_nonneg _
      exact (le_div_iff₀' hη_pos).mpr (h1.trans hdiff_u)
    -- Hölder `(pr, q)` gives `(∫_Ω fu₁ dμ) / V ≤ η^n / 2`.
    have hphi_le : (∫ y in Ω, fu₁ y ∂μ) / V ≤ (1 - θ) ^ n / 2 := by
      have h1 : ∫ y in Ω, fu₁ y ∂μ ≤ Br * (μ.real Ω) ^ (1 / q) := by
        have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hpq (ae_of_all _ hfu₁_nn)
          (ae_of_all _ fun y ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) y)
          (hfu₁_cont.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          ((continuous_const.memLp_of_hasCompactSupport (μ := μ)
            (HasCompactSupport.of_compactSpace _)).indicator hΩ_meas.nullMeasurableSet)
        have hind_eq : (fun y ↦ fu₁ y * Ω.indicator (fun _ ↦ (1 : ℝ)) y) =
            Ω.indicator fu₁ := funext fun y ↦ by
          by_cases hy : y ∈ Ω <;> simp [hy]
        have hpow_ind : (fun y ↦ (Ω.indicator (fun _ ↦ (1 : ℝ)) y) ^ q) =
            Ω.indicator (fun _ ↦ (1 : ℝ)) := funext fun y ↦ by
          by_cases hy : y ∈ Ω
          · simp [hy]
          · simp [hy, Real.zero_rpow hq_pos.ne']
        rw [hind_eq, hpow_ind, integral_indicator hΩ_meas, integral_indicator hΩ_meas,
          setIntegral_const, smul_eq_mul, mul_one] at hcs
        exact hcs.trans (mul_le_mul_of_nonneg_right hfu₁_lp (by positivity))
      have h2 : (μ.real Ω) ^ (1 / q) ≤ t_req := by
        have hle : μ.real Ω ≤ t_req ^ q := by
          calc μ.real Ω ≤ L_req / η := hμΩ
            _ = t_req ^ q := by dsimp only [L_req]; field_simp [hη_pos.ne']
        calc (μ.real Ω) ^ (1 / q) ≤ (t_req ^ q) ^ (1 / q) :=
              Real.rpow_le_rpow ENNReal.toReal_nonneg hle (by positivity)
          _ = t_req := by rw [← Real.rpow_mul ht_req_pos.le, mul_one_div_cancel hq_pos.ne',
                Real.rpow_one]
      have h3 : (∫ y in Ω, fu₁ y ∂μ) / V ≤ Br * t_req / V :=
        div_le_div_of_nonneg_right (h1.trans (mul_le_mul_of_nonneg_left h2 hBr_nn)) hV_pos.le
      have h4 : Br * t_req / V ≤ η ^ n / 2 := by
        dsimp only [t_req]
        have hle : Br / (Br + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        calc Br * (V * η ^ n / (2 * (Br + 1))) / V
            = (Br / (Br + 1)) * (η ^ n / 2) := by
                field_simp [hV_pos.ne', (by positivity : (Br + 1) ≠ 0)]
          _ ≤ 1 * (η ^ n / 2) := mul_le_mul_of_nonneg_right hle (by positivity)
          _ = η ^ n / 2 := one_mul _
      have h1θ : 1 - θ = η := by dsimp only [θ]; ring
      rw [h1θ]; exact h3.trans h4
    intro x
    have hbound := hgpt u₁ u₂ hu₁ hu₂ hnu₁' θ hθ0 hθ1 s₀ hphi_le x
    have hphi_nn : 0 ≤ (∫ y in Ω, fu₁ y ∂μ) / V :=
      div_nonneg (setIntegral_nonneg hΩ_meas fun y _ ↦ hfu₁_nn y) hV_pos.le
    have hpow_le : ((∫ y in Ω, fu₁ y ∂μ) / V) ^ (1 / (2 * (n : ℝ))) ≤ Real.sqrt η := by
      have h1 : (∫ y in Ω, fu₁ y ∂μ) / V ≤ η ^ n := by
        have h1θ : 1 - θ = η := by dsimp only [θ]; ring
        rw [h1θ] at hphi_le; linarith [pow_nonneg hη_pos.le n]
      calc ((∫ y in Ω, fu₁ y ∂μ) / V) ^ (1 / (2 * (n : ℝ)))
          ≤ (η ^ n) ^ (1 / (2 * (n : ℝ))) :=
            Real.rpow_le_rpow hphi_nn h1 (by positivity)
        _ = η ^ (1 / (2 : ℝ)) := by
            rw [← Real.rpow_natCast η n, ← Real.rpow_mul hη_pos.le]
            congr 1; field_simp [(Nat.cast_pos.mpr hn0).ne']
        _ = Real.sqrt η := (Real.sqrt_eq_rpow η).symm
    have hbu := (abs_le.mp (hbu₂ x)).2
    have hstep1 : u₂ x - u₁ x ≤ (θ * u₂ x - u₁ x) + 3 * η * C₀ := by
      dsimp only [θ]; nlinarith
    have hstep2 : (θ * u₂ x - u₁ x) ≤ s₀ + C_gpt * Real.sqrt η :=
      hbound.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow_le hC_gpt_nn))
    dsimp only [s₀] at hstep2
    linarith [hstep1, hstep2, hη_bound]
  -- Apply `honesided` to `(φ₁, φ₂ + c)` and `(φ₂, φ₁ - c)`!
  let φ₂c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ₂ + ContMDiffMap.const c
  let φ₁c : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ₁ + ContMDiffMap.const (-c)
  have hφ₂c_apply (x : M) : φ₂c x = φ₂ x + c := rfl
  have hφ₁c_apply (x : M) : φ₁c x = φ₁ x - c := by
    change φ₁ x + (-c) = φ₁ x - c; ring
  have hφ₂c : φ₂c ∈ σ.kahlerPotentials := by
    rw [← hσ.isKahler_perturbedForm_iff, SmoothTwoForm.perturbedForm_add_const]; exact hω₂
  have hφ₁c : φ₁c ∈ σ.kahlerPotentials := by
    rw [← hσ.isKahler_perturbedForm_iff, SmoothTwoForm.perturbedForm_add_const]; exact hω₁
  have hup1 : ∀ x, φ₂ x + c - φ₁ x ≤ ε / 2 := fun x ↦ by
    have h := honesided φ₁ φ₂c hφ₁ hφ₂c hnorm₁
      (fun y ↦ by rw [hφ₂c_apply]; exact (abs_add_le _ _).trans (by linarith [hbd₂ y, hc_abs]))
      (by
        have heq : (∫ y, |φ₂c y - φ₁ y| ∂μ) = ∫ y, |φ₁ y - φ₂ y - c| ∂μ :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only; rw [hφ₂c_apply, abs_sub_comm]; congr 1; ring)
        rw [heq]; exact hL1_le) x
    rwa [hφ₂c_apply] at h
  have hup2 : ∀ x, φ₁ x - c - φ₂ x ≤ ε / 2 := fun x ↦ by
    have h := honesided φ₂ φ₁c hφ₂ hφ₁c hnorm₂
      (fun y ↦ by rw [hφ₁c_apply]; exact (abs_sub _ _).trans (by linarith [hbd₁ y, hc_abs]))
      (by
        have heq : (∫ y, |φ₁c y - φ₂ y| ∂μ) = ∫ y, |φ₁ y - φ₂ y - c| ∂μ :=
          integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [hφ₁c_apply]; congr 1; ring)
        rw [heq]; exact hL1_le) x
    rwa [hφ₁c_apply] at h
  -- Kill `c` using `sSup (Set.range φ₁) = sSup (Set.range φ₂) = 0`.
  have hbdd₁ : BddAbove (Set.range φ₁) := by
    rw [← Set.image_univ]; exact (isCompact_univ.image φ₁.contMDiff.continuous).bddAbove
  have hbdd₂ : BddAbove (Set.range φ₂) := by
    rw [← Set.image_univ]; exact (isCompact_univ.image φ₂.contMDiff.continuous).bddAbove
  have hle₁ : ∀ x, φ₁ x ≤ 0 := fun x ↦ hsup₁ ▸ le_csSup hbdd₁ ⟨x, rfl⟩
  have hle₂ : ∀ x, φ₂ x ≤ 0 := fun x ↦ hsup₂ ▸ le_csSup hbdd₂ ⟨x, rfl⟩
  have hc_ge : -(ε / 2) ≤ c := by
    have h1 : ∀ y, φ₁ y ≤ c + ε / 2 := fun y ↦ by linarith [hup2 y, hle₂ y]
    have h2 : sSup (Set.range φ₁) ≤ c + ε / 2 :=
      csSup_le (range_nonempty φ₁) (by rintro _ ⟨y, rfl⟩; exact h1 y)
    linarith [hsup₁]
  have hc_le : c ≤ ε / 2 := by
    have h1 : ∀ y, φ₂ y ≤ -c + ε / 2 := fun y ↦ by linarith [hup1 y, hle₁ y]
    have h2 : sSup (Set.range φ₂) ≤ -c + ε / 2 :=
      csSup_le (range_nonempty φ₂) (by rintro _ ⟨y, rfl⟩; exact h1 y)
    linarith [hsup₂]
  intro x
  rw [abs_le]
  constructor <;> linarith [hup1 x, hup2 x, hc_ge, hc_le]

end GPTBounds

end SmoothTwoForm.IsKahler

end TauCeti
end
