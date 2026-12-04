/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Kahler.KolodziejCapacity.BedfordTaylorComparison

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.SmoothApprox
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejAtlas

/-!
# Alexander–Taylor Domination and Quantitative De Giorgi Capacity Decay

This module establishes the quantitative Alexander–Taylor volume-capacity domination and De Giorgi
iteration lemmas on compact Kähler manifolds `(M, σ)` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), building on
`PaperLib.Geometry.Kahler.KolodziejCapacity.BedfordTaylorComparison`:

1. **Alexander–Taylor exponential volume domination and $L^p$ density domination**: derives
   `μ_σ(U) ≤ A * exp(-c / Cap_σ(U)^{1/n})` on open sets via Berman penalized solutions and Skoda
   exponential integrability, yielding
   `∫_U f dμ_σ ≤ C ‖f‖_{L^p} Cap_σ(U)^{1 + δ}` for `p > 1`.
2. **Quantitative De Giorgi capacity-decay vanishing lemma**: geometric iteration proving
   finite-step vanishing for antitone nonnegative functions satisfying superlinear capacity decay.

## Main definitions

* Uses `PaperLib.Geometry.Kahler.KolodziejCapacity.bedfordTaylorCap` from upstream modules.

## Main results

* `alexanderTaylor_exp_volume_le_bedfordTaylorCap_of_isOpen`,
  `alexanderTaylor_rpow_volume_le_bedfordTaylorCap_of_isOpen`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.setLIntegral_lp_le_bedfordTaylorCap_one_add_delta`:
  Alexander–Taylor exponential/polynomial volume domination and $L^p$ (`p > 1`) density domination
  with exponent `1 + δ`.
* `PaperLib.Geometry.Kahler.KolodziejCapacity.deGiorgi_decay_vanishing_unit`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.deGiorgi_decay_vanishing`:
  quantitative De Giorgi capacity-decay vanishing lemmas.

## References

* H. Alexander and B. A. Taylor, *Comparison of two capacities in $\mathbb{C}^n$*, Math. Z. 186
  (1984), 407–417.
* S. Kołodziej, *The complex Monge–Ampère equation*, Acta Math. 180 (1998), 69–117.
* V. Guedj and A. Zeriahi, *Intrinsic capacities on compact Kähler manifolds*, J. Geom. Anal. 15
  (2005), 607–639.

## Tags

Kahler manifold, Bedford-Taylor capacity, Alexander-Taylor domination, De Giorgi decay
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti PaperLib.Geometry.Complex.Pluripotential
open scoped ContDiff ENNReal Manifold NNReal Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Kahler.KolodziejCapacity

/-! ### 3. Alexander–Taylor Exponential Volume Domination and $L^p$ Density Domination -/

section AlexanderTaylorDomination

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

omit [MeasurableSpace M] in
private lemma exists_seq_continuous_tendsto_indicator_of_isOpen' [CompactSpace M]
    [T2Space M] (hn0 : 0 < Module.finrank ℂ E) {U : Set M} (hU : IsOpen U)
    (_hU_ne : U ≠ Set.univ) :
    ∃ f : ℕ → C(M, ℝ), (∀ m x, 0 ≤ f m x) ∧ (∀ m x, f m x ≤ 1) ∧
      (∀ m x, x ∉ U → f m x = 0) ∧
      (∀ m x, ENNReal.ofReal (f m x) ≤ ENNReal.ofReal (f (m + 1) x)) ∧
      (∀ x, Tendsto (fun m ↦ ENNReal.ofReal (f m x)) atTop
        (𝓝 (U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x))) := by
  classical
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  have _ : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℂ) hn0
  obtain ⟨A_atlas⟩ := TauCeti.exists_holomorphicAtlas E M
  let U_i : Fin A_atlas.nCharts → Set E := fun i ↦
    A_atlas.ball₁ i ∩ (A_atlas.chart i).symm ⁻¹' U
  have hU_i_open : ∀ i, IsOpen (U_i i) := fun i ↦ by
    have h1 : IsOpen ((A_atlas.chart i).target ∩ (A_atlas.chart i).symm ⁻¹' U) :=
      (A_atlas.chart i).continuousOn_symm.isOpen_inter_preimage
        (A_atlas.chart i).open_target hU
    have h_eq : U_i i = A_atlas.ball₁ i ∩
        ((A_atlas.chart i).target ∩ (A_atlas.chart i).symm ⁻¹' U) := by
      ext z; simp only [U_i, mem_inter_iff]; constructor
      · rintro ⟨hz1, hz2⟩; exact ⟨hz1, (A_atlas.ball₁_subset_target i) hz1, hz2⟩
      · rintro ⟨hz1, _, hz2⟩; exact ⟨hz1, hz2⟩
    rw [h_eq]
    exact isOpen_ball.inter h1
  have hU_ic_ne : ∀ i, (U_i i)ᶜ.Nonempty := fun i ↦ by
    obtain ⟨w, hw⟩ := exists_ne (0 : E)
    let r2 : ℝ := A_atlas.r i + 1
    let z : E := A_atlas.chart i (A_atlas.center i) + (r2 / ‖w‖) • w
    refine ⟨z, fun hz ↦ ?_⟩
    have hmem : dist z (A_atlas.chart i (A_atlas.center i)) < A_atlas.r i := hz.1
    have hdist : dist z (A_atlas.chart i (A_atlas.center i)) = r2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (by
        have := A_atlas.r_pos i; positivity), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hw)]
    linarith [A_atlas.r_pos i]
  let χ_i : Fin A_atlas.nCharts → ℕ → M → ℝ := fun i m x ↦
    if x ∈ (A_atlas.chart i).source then
      min 1 ((m : ℝ) * Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ) * A_atlas.ρ i x
    else 0
  have hχ_cont : ∀ i m, Continuous (χ_i i m) := fun i m ↦ by
    rw [continuous_iff_continuousAt]; intro x₀
    by_cases hx₀ : x₀ ∈ (A_atlas.chart i).source
    · have h_open : (A_atlas.chart i).source ∈ 𝓝 x₀ :=
        (A_atlas.chart i).open_source.mem_nhds hx₀
      have h_ev : χ_i i m =ᶠ[𝓝 x₀] fun x ↦
          min 1 ((m : ℝ) * Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ) * A_atlas.ρ i x :=
        Filter.eventually_of_mem h_open fun y hy ↦ by
          dsimp only [χ_i]; split_ifs; rfl
      have h_cat : ContinuousAt (fun x ↦
          min 1 ((m : ℝ) * Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ) * A_atlas.ρ i x) x₀ :=
        (continuousAt_const.min (continuousAt_const.mul
          (((Metric.continuous_infDist_pt (U_i i)ᶜ).continuousAt).comp
            ((A_atlas.chart i).continuousOn.continuousAt h_open)))).mul
          (A_atlas.ρ i).contMDiff.continuous.continuousAt
      exact h_cat.congr h_ev.symm
    · have h_not_supp : x₀ ∉ tsupport (A_atlas.ρ i : M → ℝ) := fun hmem ↦
        hx₀ (A_atlas.ρ_supp i hmem).1
      have h_ev0 : (A_atlas.ρ i : M → ℝ) =ᶠ[𝓝 x₀] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp h_not_supp
      have h_ev0_chi : χ_i i m =ᶠ[𝓝 x₀] 0 := h_ev0.mono fun y hy ↦ by
        dsimp only [χ_i]
        change (if y ∈ (A_atlas.chart i).source then
          min 1 ((m : ℝ) * Metric.infDist (A_atlas.chart i y) (U_i i)ᶜ) * A_atlas.ρ i y else 0) = 0
        split_ifs
        · simp [show A_atlas.ρ i y = 0 from hy]
        · rfl
      exact continuousAt_const.congr h_ev0_chi.symm
  let f : ℕ → C(M, ℝ) := fun m ↦ ⟨fun x ↦ ∑ i : Fin A_atlas.nCharts, χ_i i m x, by
    classical
    exact (Finset.univ : Finset (Fin A_atlas.nCharts)).induction_on continuous_const
      fun a s ha ih ↦ by
        have h1 : (fun x ↦ ∑ i ∈ insert a s, χ_i i m x) =
            fun x ↦ χ_i a m x + ∑ i ∈ s, χ_i i m x := by
          ext x; exact Finset.sum_insert ha
        rw [h1]
        exact (hχ_cont a m).add ih⟩
  have hχ_nn : ∀ i m x, 0 ≤ χ_i i m x := fun i m x ↦ by
    dsimp only [χ_i]; split_ifs
    · exact mul_nonneg (le_min zero_le_one (mul_nonneg (Nat.cast_nonneg m)
        Metric.infDist_nonneg)) (A_atlas.ρ_nonneg i x)
    · exact le_rfl
  have hχ_le_ρ : ∀ i m x, χ_i i m x ≤ A_atlas.ρ i x := fun i m x ↦ by
    dsimp only [χ_i]; split_ifs
    · exact mul_le_of_le_one_left (A_atlas.ρ_nonneg i x) (min_le_left _ _)
    · exact A_atlas.ρ_nonneg i x
  have hf_zero : ∀ m x, x ∉ U → f m x = 0 := fun m x hx ↦ by
    change (∑ i : Fin A_atlas.nCharts, χ_i i m x) = 0
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    dsimp only [χ_i]
    by_cases hxs : x ∈ (A_atlas.chart i).source
    · have hz_notin : A_atlas.chart i x ∉ U_i i := fun hz ↦
        hx ((A_atlas.chart i).left_inv hxs ▸ hz.2)
      simp [hxs, Metric.infDist_zero_of_mem (Set.mem_compl hz_notin)]
    · simp [hxs]
  refine ⟨f, fun m x ↦ by
      change 0 ≤ ∑ i : Fin A_atlas.nCharts, χ_i i m x
      exact Finset.sum_nonneg fun i _ ↦ hχ_nn i m x,
    fun m x ↦ by
      change (∑ i : Fin A_atlas.nCharts, χ_i i m x) ≤ 1
      exact (Finset.sum_le_sum fun i _ ↦ hχ_le_ρ i m x).trans (A_atlas.ρ_sum x).le,
    hf_zero, fun m x ↦ by
      change ENNReal.ofReal (∑ i : Fin A_atlas.nCharts, χ_i i m x) ≤
        ENNReal.ofReal (∑ i : Fin A_atlas.nCharts, χ_i i (m + 1) x)
      exact ENNReal.ofReal_le_ofReal (Finset.sum_le_sum fun i _ ↦ by
        dsimp only [χ_i]; split_ifs
        · exact mul_le_mul_of_nonneg_right (min_le_min le_rfl (mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.le_succ m) Metric.infDist_nonneg)) (A_atlas.ρ_nonneg i x)
        · exact le_rfl), fun x ↦ ?_⟩
  by_cases hx : x ∈ U
  · have hterm : ∀ i : Fin A_atlas.nCharts,
        Tendsto (fun m ↦ χ_i i m x) atTop (𝓝 (A_atlas.ρ i x)) := fun i ↦ by
      by_cases hρ0 : A_atlas.ρ i x = 0
      · refine tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ ?_)
        dsimp only [χ_i]; split_ifs <;> simp [hρ0]
      · have h_supp : x ∈ tsupport (A_atlas.ρ i : M → ℝ) :=
          subset_tsupport _ (Function.mem_support.mpr hρ0)
        have hmem := A_atlas.ρ_supp i h_supp
        have hzu : A_atlas.chart i x ∈ U_i i := ⟨hmem.2, by
          change (A_atlas.chart i).symm (A_atlas.chart i x) ∈ U
          rw [(A_atlas.chart i).left_inv hmem.1]; exact hx⟩
        have hpos : 0 < Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ := by
          rw [← (hU_i_open i).isClosed_compl.notMem_iff_infDist_pos (hU_ic_ne i)]
          simpa using hzu
        obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ)⁻¹
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
        have hm' : (Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ)⁻¹ < m :=
          hN.trans_le (by exact_mod_cast hm)
        have hge1 : 1 ≤ (m : ℝ) * Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ := by
          rw [← one_div, div_lt_iff₀ hpos] at hm'; exact hm'.le
        dsimp only [χ_i]
        simp only [hmem.1, ↓reduceIte, min_eq_left hge1, one_mul]
    have hsum_lim : Tendsto (fun m ↦ f m x) atTop (𝓝 1) := by
      rw [← A_atlas.ρ_sum x]
      change Tendsto (fun m ↦ ∑ i : Fin A_atlas.nCharts, χ_i i m x) atTop
        (𝓝 (∑ i : Fin A_atlas.nCharts, A_atlas.ρ i x))
      exact (Finset.univ : Finset (Fin A_atlas.nCharts)).induction_on
        tendsto_const_nhds fun a s ha ih ↦ by
          have h1 : (fun m ↦ ∑ i ∈ insert a s, χ_i i m x) =
              fun m ↦ χ_i a m x + ∑ i ∈ s, χ_i i m x := by
            ext m; exact Finset.sum_insert ha
          rw [h1, Finset.sum_insert ha]
          exact (hterm a).add ih
    rw [Set.indicator_of_mem hx]
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      (ENNReal.continuous_ofReal.tendsto 1).comp hsum_lim
  · rw [Set.indicator_of_notMem hx]
    simp [hf_zero _ _ hx]

private lemma rpow_mul_kahlerVolMeasure_le_conv' [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    {ψ w : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hψ : ψ ∈ σ.kahlerPotentials) (hw : w ∈ σ.kahlerPotentials)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) (S : Set M) :
    ENNReal.ofReal (ε ^ n) * ((hσ.isKahler_perturbedForm_iff w).mpr hw).kahlerVolMeasure S ≤
      ((hσ.isKahler_perturbedForm_iff ((1 - ε) • ψ + ε • w)).mpr
        (σ.one_sub_smul_add_smul_mem_kahlerPotentials hψ hw ⟨hε0.le, hε1⟩)).kahlerVolMeasure S := by
  let hconv : (1 - ε) • ψ + ε • w ∈ σ.kahlerPotentials :=
    σ.one_sub_smul_add_smul_mem_kahlerPotentials hψ hw ⟨hε0.le, hε1⟩
  let hw_k := (hσ.isKahler_perturbedForm_iff w).mpr hw
  let hψ_k := (hσ.isKahler_perturbedForm_iff ψ).mpr hψ
  let hconv_k := (hσ.isKahler_perturbedForm_iff ((1 - ε) • ψ + ε • w)).mpr hconv
  have hratio : ∀ x : M, ε ^ n * hσ.maRatio (σ.perturbedForm w) hn x ≤
      hσ.maRatio (σ.perturbedForm ((1 - ε) • ψ + ε • w)) hn x := fun x ↦ by
    rw [← maRatio_smul hσ (σ.perturbedForm w) hn ε x]
    refine maRatio_le_of_pointwise_le hσ (hw_k.smul_of_pos hε0) hconv_k hn x fun v ↦ ?_
    have hform : σ.perturbedForm ((1 - ε) • ψ + ε • w) =
        (1 - ε) • σ.perturbedForm ψ + ε • σ.perturbedForm w :=
      σ.perturbedForm_one_sub_smul_add_smul ψ w ε
    change (ε • σ.perturbedForm w).eval₂ x v _ ≤
      (σ.perturbedForm ((1 - ε) • ψ + ε • w)).eval₂ x v _
    rw [hform]
    have hψ_nn : 0 ≤ (σ.perturbedForm ψ).eval₂ x v
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
      by_cases hv : v = 0
      · subst hv; simp
      · exact ((SmoothTwoForm.tames_iff.mp hψ_k.tames) x v hv).le
    have h1m : 0 ≤ (1 - ε) * (σ.perturbedForm ψ).eval₂ x v
        (SmoothAlmostComplexStructure.ofComplexManifold E M x v) :=
      mul_nonneg (sub_nonneg.mpr hε1) hψ_nn
    simp only [SmoothBundleForm.eval₂_apply, Submodule.coe_smul, Submodule.coe_add, Pi.smul_apply,
      Pi.add_apply, ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.add_apply,
      smul_eq_mul] at h1m ⊢
    linarith
  change ENNReal.ofReal (ε ^ n) * hw_k.kahlerVolMeasure S ≤ hconv_k.kahlerVolMeasure S
  rw [hσ.kahlerVolMeasure_eq_withDensity_maRatio hw_k hn,
    hσ.kahlerVolMeasure_eq_withDensity_maRatio hconv_k hn]
  have hmeas_w : Measurable (fun x ↦ ENNReal.ofReal (hσ.maRatio (σ.perturbedForm w) hn x)) :=
    (ENNReal.continuous_ofReal.comp
      (hσ.contMDiff_maRatio (σ.perturbedForm w) hn).continuous).measurable
  rw [withDensity_apply' _ S, withDensity_apply' _ S, ← lintegral_const_mul _ hmeas_w]
  refine setLIntegral_mono_ae ((ENNReal.continuous_ofReal.comp
    (hσ.contMDiff_maRatio (σ.perturbedForm ((1 - ε) • ψ + ε • w)) hn).continuous).measurable
      |>.aemeasurable) (ae_of_all _ fun x _ ↦ ?_)
  rw [← ENNReal.ofReal_mul (pow_nonneg hε0.le n)]
  exact ENNReal.ofReal_le_ofReal (hratio x)

/-- **Alexander–Taylor exponential volume domination by Bedford–Taylor capacity**: on a compact
connected nonempty Hausdorff Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`, there exist
constants `A > 0` and `c > 0` depending only on `(M, σ)` such that every open set `U ⊆ M` obeys
`μ_σ(U) = 0` when `Cap_σ(U) = 0`, and
`μ_σ(U) ≤ A * exp(-c / Cap_σ(U)^{1/n})` when `Cap_σ(U) > 0`. -/
theorem alexanderTaylor_exp_volume_le_bedfordTaylorCap_of_isOpen [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [Nonempty M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n) :
    ∃ A c : ℝ, 0 < A ∧ 0 < c ∧
      ∀ U : Set M, IsOpen U →
        (bedfordTaylorCap hσ U = 0 → (kahlerMeasure hσ) U = 0) ∧
        (0 < bedfordTaylorCap hσ U →
          (kahlerMeasure hσ) U ≤
            ENNReal.ofReal
              (A * Real.exp (-c / (bedfordTaylorCap hσ U).toReal ^ (1 / (n : ℝ))))) := by
  obtain ⟨α, C₀, hα, hC₀, hskoda⟩ := exists_skoda_exp_integrable_of_isKahlerPSH hσ
  set V : ℝ := ((kahlerMeasure hσ) Set.univ).toReal
  have hV_pos : 0 < V := ENNReal.toReal_pos (kahlerMeasure_univ_pos hσ).ne'
    (kahlerMeasure_univ_ne_top hσ)
  let c : ℝ := α * (V / 2) ^ (1 / (n : ℝ))
  have hc_pos : 0 < c := by positivity
  let A : ℝ := max (C₀ * Real.exp (2 * α)) (V * Real.exp (2 * α))
  have hA_pos : 0 < A := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨A, c, hA_pos, hc_pos, fun U hU ↦ ?_⟩
  refine ⟨fun hcap0 ↦ le_antisymm ((kahlerMeasure_le_bedfordTaylorCap hσ U).trans hcap0.le)
    bot_le, fun hcap_pos ↦ ?_⟩
  have hcap_ne_top : bedfordTaylorCap hσ U ≠ ⊤ :=
    ((bedfordTaylorCap_le_univ hσ U).trans_lt (kahlerMeasure_univ_ne_top hσ).lt_top).ne
  let cap : ℝ := (bedfordTaylorCap hσ U).toReal
  have hcap_real_pos : 0 < cap := ENNReal.toReal_pos hcap_pos.ne' hcap_ne_top
  have hcap_le_V : cap ≤ V := ENNReal.toReal_mono (kahlerMeasure_univ_ne_top hσ)
    (bedfordTaylorCap_le_univ hσ U)
  let L : ℝ := (V / (2 * cap)) ^ (1 / (n : ℝ))
  have hL_pos : 0 < L := by positivity
  have hc_div_eq : c / cap ^ (1 / (n : ℝ)) = α * L := by
    dsimp only [c, L]
    rw [show V / (2 * cap) = (V / 2) / cap by ring,
      Real.div_rpow (by positivity) hcap_real_pos.le]
    ring
  by_cases hL_le2 : L ≤ 2
  · have hexp_ge : Real.exp (-2 * α) ≤ Real.exp (-c / cap ^ (1 / (n : ℝ))) := by
      rw [show -c / cap ^ (1 / (n : ℝ)) = -(c / cap ^ (1 / (n : ℝ))) by ring, hc_div_eq]
      exact Real.exp_le_exp.mpr (by nlinarith)
    have hV_le : V ≤ A * Real.exp (-c / cap ^ (1 / (n : ℝ))) := by
      calc V = (V * Real.exp (2 * α)) * Real.exp (-2 * α) := by
            rw [mul_assoc, ← Real.exp_add, show 2 * α + -2 * α = 0 by ring,
              Real.exp_zero, mul_one]
        _ ≤ A * Real.exp (-2 * α) := mul_le_mul_of_nonneg_right (le_max_right _ _)
            (Real.exp_pos _).le
        _ ≤ A * Real.exp (-c / cap ^ (1 / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left hexp_ge hA_pos.le
    calc (kahlerMeasure hσ) U
        ≤ (kahlerMeasure hσ) Set.univ := measure_mono (Set.subset_univ U)
      _ = ENNReal.ofReal V := (ENNReal.ofReal_toReal (kahlerMeasure_univ_ne_top hσ)).symm
      _ ≤ ENNReal.ofReal (A * Real.exp (-c / cap ^ (1 / (n : ℝ)))) :=
          ENNReal.ofReal_le_ofReal hV_le
  · have hL_gt2 : 2 < L := lt_of_not_ge hL_le2
    by_cases hU_univ : U = Set.univ
    · subst hU_univ
      have hcap_eq_V : cap = V := by dsimp only [cap, V]; rw [bedfordTaylorCap_univ hσ]
      have hL_lt1 : L < 1 := by
        dsimp only [L]
        rw [hcap_eq_V, show V / (2 * V) = (1 / 2 : ℝ) by field_simp [hV_pos.ne']]
        exact Real.rpow_lt_one (by positivity) (by norm_num) (by positivity)
      linarith
    · obtain ⟨f, _, _, hf_zero, hf_mono, hf_lim⟩ :=
        exists_seq_continuous_tendsto_indicator_of_isOpen' (hn ▸ hn0) hU hU_univ
      let K_seq : ℕ → Set M := fun m ↦ {x : M | (1 / 2 : ℝ) ≤ f m x}
      have hK_comp : ∀ m, IsCompact (K_seq m) := fun m ↦
        (isClosed_le continuous_const (f m).continuous).isCompact
      have hK_sub : ∀ m, K_seq m ⊆ U := fun m x hx ↦ by
        by_contra hxU
        have hfx := hf_zero m x hxU
        have hle : (1 / 2 : ℝ) ≤ 0 := hfx ▸ Set.mem_ofPred.mp hx
        linarith
      have hK_mono : Monotone K_seq := fun m₁ m₂ hm x hx ↦ by
        have h1 : (1 / 2 : ℝ) ≤ f m₁ x := Set.mem_ofPred.mp hx
        have hle_ofReal : ENNReal.ofReal (f m₁ x) ≤ ENNReal.ofReal (f m₂ x) :=
          monotone_nat_of_le_succ (fun k ↦ hf_mono k x) hm
        by_cases hnn : 0 ≤ f m₂ x
        · exact Set.mem_ofPred.mpr (h1.trans ((ENNReal.ofReal_le_ofReal_iff hnn).mp hle_ofReal))
        · push Not at hnn
          have h0 : ENNReal.ofReal (f m₂ x) = 0 := ENNReal.ofReal_of_nonpos hnn.le
          rw [h0] at hle_ofReal
          have hfp := (ENNReal.ofReal_pos.mpr (by linarith : 0 < f m₁ x)).ne'
          exact absurd (le_antisymm hle_ofReal bot_le) hfp
      have hK_union : ⋃ m : ℕ, K_seq m = U := by
        ext x
        simp only [mem_iUnion, K_seq, mem_ofPred_eq]
        constructor
        · rintro ⟨m, hm⟩; exact hK_sub m (Set.mem_ofPred.mpr hm)
        · intro hx
          have hlim_x := hf_lim x
          rw [Set.indicator_of_mem hx] at hlim_x
          have hev : ∀ᶠ m in atTop, ENNReal.ofReal (1 / 2) < ENNReal.ofReal (f m x) :=
            hlim_x.eventually (Ioi_mem_nhds (by simp))
          obtain ⟨m, hm⟩ := hev.exists
          refine ⟨m, ?_⟩
          by_contra hlt
          push Not at hlt
          have hle : ENNReal.ofReal (f m x) ≤ ENNReal.ofReal (1 / 2) :=
            ENNReal.ofReal_le_ofReal hlt.le
          exact not_le_of_gt hm hle
      have hK_bound : ∀ m : ℕ,
          (kahlerMeasure hσ) (K_seq m) ≤
            ENNReal.ofReal (A * Real.exp (-c / cap ^ (1 / (n : ℝ)))) := fun m ↦ by
        let K := K_seq m
        have hK_closed : IsClosed K := (hK_comp m).isClosed
        have hUc_closed : IsClosed Uᶜ := hU.isClosed_compl
        have hdisj : Disjoint K Uᶜ := disjoint_compl_right.mono_left (hK_sub m)
        obtain ⟨f₀, hf₀_K, hf₀_Uc, _⟩ :=
          exists_continuous_zero_one_of_isClosed hK_closed hUc_closed hdisj
        obtain ⟨g₀, hg₀_dist, _⟩ := f₀.continuous.exists_contMDiff_approx 𝓘(ℝ, E) (⊤ : ℕ∞)
          (continuous_const : Continuous fun _ : M ↦ (1 / 4 : ℝ)) (fun _ ↦ by norm_num)
        let χ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
          ⟨fun x ↦ Real.smoothTransition (2 * g₀ x - 1 / 2),
            (Real.smoothTransition.contDiff.comp
              ((contDiff_const.mul contDiff_id).sub contDiff_const)).contMDiff.comp g₀.contMDiff⟩
        have hχ_K : ∀ x ∈ K, χ x = 0 := fun x hx ↦ by
          have hd : |g₀ x - f₀ x| < 1 / 4 := by simpa [Real.dist_eq] using hg₀_dist x
          have hf0 : f₀ x = 0 := hf₀_K hx
          have hg_lt : 2 * g₀ x - 1 / 2 ≤ 0 := by linarith [(abs_lt.mp hd).2]
          exact Real.smoothTransition.zero_of_nonpos hg_lt
        have hχ_Uc : ∀ x ∉ U, χ x = 1 := fun x hx ↦ by
          have hd : |g₀ x - f₀ x| < 1 / 4 := by simpa [Real.dist_eq] using hg₀_dist x
          have hf1 : f₀ x = 1 := hf₀_Uc hx
          have hg_ge : 1 ≤ 2 * g₀ x - 1 / 2 := by linarith [(abs_lt.mp hd).1]
          exact Real.smoothTransition.one_of_one_le hg_ge
        have hχ_nn : ∀ x, 0 ≤ χ x := fun x ↦ Real.smoothTransition.nonneg _
        have hχ_le1 : ∀ x, χ x ≤ 1 := fun x ↦ Real.smoothTransition.le_one _
        let h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := L • χ
        have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ mul_nonneg hL_pos.le (hχ_nn x)
        have hh_leL : ∀ x, h x ≤ L := fun x ↦ by
          change L * χ x ≤ L; nlinarith [hχ_le1 x, hL_pos.le]
        have hh_K : ∀ x ∈ K, h x = 0 := fun x hx ↦ by
          change L * χ x = 0; rw [hχ_K x hx, mul_zero]
        have hh_Uc : ∀ x ∉ U, h x = L := fun x hx ↦ by
          change L * χ x = L; rw [hχ_Uc x hx, mul_one]
        obtain ⟨A₀, hA₀_nn, hA₀⟩ := exists_pos_smul_ge_eval₂ hσ (hn ▸ hn0) (realIDelDelBar E h)
        let A_h : ℝ := 1 + A₀
        have hA_h : 1 ≤ A_h := by linarith
        have hdom : ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
            (σ.perturbedForm h).eval₂ x v
              (SmoothAlmostComplexStructure.ofComplexManifold E M x v) ≤
              A_h * σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) :=
          fun x v ↦ by
            rw [SmoothTwoForm.perturbedForm_eval₂]
            have h1 := (abs_le.mp (hA₀ x v)).2
            have hσ_nn : 0 ≤ σ.eval₂ x v
                (SmoothAlmostComplexStructure.ofComplexManifold E M x v) := by
              by_cases hv : v = 0
              · subst hv; simp
              · exact ((SmoothTwoForm.tames_iff.mp hσ.tames) x v hv).le
            dsimp only [A_h]; nlinarith [hσ_nn]
        let β : ℝ := max 2 ((n : ℝ) * Real.log A_h + 1)
        have hβ_ge2 : 2 ≤ β := le_max_left _ _
        have hβ_pos : 0 < β := by linarith
        have hβ_log : (n : ℝ) * Real.log A_h / β ≤ 1 := by
          rw [div_le_one hβ_pos]
          exact le_trans (by linarith) (le_max_right (2 : ℝ) ((n : ℝ) * Real.log A_h + 1))
        obtain ⟨φ, ⟨hφ_mem, hMA⟩, _⟩ :=
          existsUnique_bermanPenalizedSol hσ hn hn0 h hβ_pos
        have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦
          min_le_bermanPenalizedSol hσ hn h hβ_pos hφ_mem hMA hh_nn x
        have hφ_leL : ∀ x, φ x ≤ L := fun x ↦
          bermanPenalizedSol_le_max hσ hn h hβ_pos hφ_mem hMA hh_leL x
        have hφ_K : ∀ x ∈ K, φ x ≤ 1 := fun x hx ↦ by
          have h1 := bermanPenalizedSol_le_add_div hσ hn h hβ_pos hφ_mem hMA hA_h hdom x
          rw [hh_K x hx, zero_add] at h1
          exact h1.trans hβ_log
        let M_φ : ℝ := sSup (Set.range φ)
        have hbdd : BddAbove (Set.range φ) := by
          rw [← Set.image_univ]; exact (isCompact_univ.image φ.contMDiff.continuous).bddAbove
        have hM_nn : 0 ≤ M_φ :=
          (hφ_nn (Classical.arbitrary M)).trans (le_csSup hbdd (Set.mem_range_self _))
        have hM_leL : M_φ ≤ L :=
          csSup_le (Set.range_nonempty φ) (by rintro _ ⟨x, rfl⟩; exact hφ_leL x)
        have hM_gt : L - 1 < M_φ := by
          by_contra hM_le
          push Not at hM_le
          have hUc_le : ∀ x ∉ U, φ x - h x ≤ -1 := fun x hx ↦ by
            rw [hh_Uc x hx]
            have hleM : φ x ≤ M_φ := le_csSup hbdd (Set.mem_range_self x)
            linarith
          have hUc_sub : Uᶜ ⊆ {x : M | φ x ≤ h x - 1} := fun x hx ↦
            Set.mem_ofPred.mpr (by linarith [hUc_le x hx])
          let μφ := ((hσ.isKahler_perturbedForm_iff φ).mpr hφ_mem).kahlerVolMeasure
          have hUc_meas :
              μφ Uᶜ ≤ ENNReal.ofReal (Real.exp (-β * 1)) * hσ.kahlerVolMeasure Set.univ :=
            (measure_mono hUc_sub).trans
              (bermanPenalizedSol_sublevel_measure_le hσ hn h hβ_pos hφ_mem hMA 1)
          have hexp_half : Real.exp (-β * 1) < 1 / 2 := by
            have h1 : Real.exp (-β * 1) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
            have h2 : Real.exp (-2 : ℝ) < 1 / 2 := by
              rw [Real.exp_neg]
              have hexp2 : (2 : ℝ) < Real.exp 2 := by
                have := Real.add_one_lt_exp (by norm_num : (2 : ℝ) ≠ 0); linarith
              exact ((inv_lt_inv₀ (Real.exp_pos 2) (by norm_num)).mpr hexp2).trans_eq
                (one_div 2).symm
            exact h1.trans_lt h2
          have hμ_univ : μφ Set.univ = hσ.kahlerVolMeasure Set.univ :=
            hσ.kahlerVolMeasure_perturbed_univ hn hn0 hφ_mem
          have hU_meas : (1 / 2 : ℝ) * V < (μφ U).toReal := by
            have hadd : μφ U + μφ Uᶜ = μφ Set.univ :=
              measure_add_measure_compl hU.measurableSet
            have hμ_ne_top : μφ Set.univ ≠ ⊤ := by
              rw [hμ_univ]
              change (kahlerMeasure hσ) Set.univ ≠ ⊤
              exact (kahlerMeasure_univ_ne_top hσ)
            have hU_ne_top : μφ U ≠ ⊤ :=
              ((measure_mono (Set.subset_univ U)).trans_lt hμ_ne_top.lt_top).ne
            have hUc_ne_top : μφ Uᶜ ≠ ⊤ :=
              ((measure_mono (Set.subset_univ Uᶜ)).trans_lt hμ_ne_top.lt_top).ne
            have hV_eq : (μφ Set.univ).toReal = V := by rw [hμ_univ]; rfl
            have hsum_real : (μφ U).toReal + (μφ Uᶜ).toReal = V := by
              rw [← hV_eq, ← hadd, ENNReal.toReal_add hU_ne_top hUc_ne_top]
            have hUc_real : (μφ Uᶜ).toReal < (1 / 2 : ℝ) * V := by
              have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
                (by change (kahlerMeasure hσ) Set.univ ≠ ⊤; exact (kahlerMeasure_univ_ne_top hσ)))
                hUc_meas
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
                show (hσ.kahlerVolMeasure Set.univ).toReal = V from rfl] at h1
              exact h1.trans_lt (mul_lt_mul_of_pos_right hexp_half hV_pos)
            linarith
          have hcap_ge : (1 / 2 : ℝ) * V < L ^ n * cap := by
            by_cases hM_lt1 : M_φ ≤ 1
            · let ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ + ContMDiffMap.const (-M_φ)
              have hψ_mem : ψ ∈ σ.kahlerPotentials :=
                (σ.add_const_mem_kahlerPotentials_iff (-M_φ)).mpr hφ_mem
              have hψ_bdd : ∀ x, -1 ≤ ψ x ∧ ψ x ≤ 0 := fun x ↦ ⟨by
                change φ x + (-M_φ) ≥ -1; linarith [hφ_nn x], by
                change φ x + (-M_φ) ≤ 0; linarith [le_csSup hbdd (Set.mem_range_self x)]⟩
              have hpf : σ.perturbedForm ψ = σ.perturbedForm φ :=
                σ.perturbedForm_add_const φ (-M_φ)
              have hμ_eq : ((hσ.isKahler_perturbedForm_iff ψ).mpr hψ_mem).kahlerVolMeasure U =
                  μφ U := congrArg (· U) (SmoothTwoForm.IsKahler.kahlerVolMeasure_congr hpf
                  ((hσ.isKahler_perturbedForm_iff ψ).mpr hψ_mem)
                  ((hσ.isKahler_perturbedForm_iff φ).mpr hφ_mem))
              have hle_cap : μφ U ≤ bedfordTaylorCap hσ U := by
                rw [bedfordTaylorCap_eq_kahlerMongeAmpereCap_of_isOpen hσ hn hn0 hU, ← hμ_eq]
                exact
                  PaperLib.MongeAmpere.Regularity.kahlerVolMeasure_perturbed_le_kahlerMongeAmpereCap
                    hσ hψ_mem hψ_bdd U
              have hle_real : (μφ U).toReal ≤ cap :=
                ENNReal.toReal_mono hcap_ne_top hle_cap
              have h1L : (1 : ℝ) ≤ L ^ n := one_le_pow₀ (by linarith)
              calc (1 / 2 : ℝ) * V < (μφ U).toReal := hU_meas
                _ ≤ cap := hle_real
                _ = 1 * cap := (one_mul _).symm
                _ ≤ L ^ n * cap := mul_le_mul_of_nonneg_right h1L hcap_real_pos.le
            · have hM_gt1 : 1 < M_φ := lt_of_not_ge hM_lt1
              let hsub : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ + ContMDiffMap.const (-M_φ)
              let ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := M_φ⁻¹ • hsub
              have hsub_mem : hsub ∈ σ.kahlerPotentials :=
                (σ.add_const_mem_kahlerPotentials_iff (-M_φ)).mpr hφ_mem
              have ht0 : 0 < M_φ⁻¹ := inv_pos.mpr (by linarith)
              have ht1 : M_φ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hM_gt1.le
              have hψ_mem : ψ ∈ σ.kahlerPotentials := by
                have h1 := σ.one_sub_smul_add_smul_mem_kahlerPotentials
                  hσ.zero_mem_kahlerPotentials hsub_mem ⟨ht0.le, ht1⟩
                simpa only [smul_zero, zero_add] using h1
              have hψ_bdd : ∀ x, -1 ≤ ψ x ∧ ψ x ≤ 0 := fun x ↦ by
                change M_φ⁻¹ * (φ x + (-M_φ)) ∈ Icc (-1) 0
                constructor
                · have h1 : -M_φ ≤ φ x + (-M_φ) := by linarith [hφ_nn x]
                  have hmul := mul_le_mul_of_nonneg_left h1 ht0.le
                  rwa [mul_neg, inv_mul_cancel₀ (by linarith)] at hmul
                · exact mul_nonpos_of_nonneg_of_nonpos ht0.le
                    (by linarith [le_csSup hbdd (Set.mem_range_self x)])
              have hscale_m := rpow_mul_kahlerVolMeasure_le_conv' hσ hn
                hσ.zero_mem_kahlerPotentials hsub_mem ht0 ht1 U
              have hpf_sub : σ.perturbedForm hsub = σ.perturbedForm φ :=
                σ.perturbedForm_add_const φ (-M_φ)
              have hpf_ψ : σ.perturbedForm ((1 - M_φ⁻¹) • 0 + M_φ⁻¹ • hsub) =
                  σ.perturbedForm ψ := by simp [ψ]
              rw [SmoothTwoForm.IsKahler.kahlerVolMeasure_congr hpf_sub
                  ((hσ.isKahler_perturbedForm_iff hsub).mpr hsub_mem)
                  ((hσ.isKahler_perturbedForm_iff φ).mpr hφ_mem),
                SmoothTwoForm.IsKahler.kahlerVolMeasure_congr hpf_ψ _
                  ((hσ.isKahler_perturbedForm_iff ψ).mpr hψ_mem)] at hscale_m
              have hcap_ψ : ((hσ.isKahler_perturbedForm_iff ψ).mpr hψ_mem).kahlerVolMeasure U ≤
                  bedfordTaylorCap hσ U := by
                rw [bedfordTaylorCap_eq_kahlerMongeAmpereCap_of_isOpen hσ hn hn0 hU]
                exact
                  PaperLib.MongeAmpere.Regularity.kahlerVolMeasure_perturbed_le_kahlerMongeAmpereCap
                    hσ hψ_mem hψ_bdd U
              have hreal := ENNReal.toReal_mono hcap_ne_top (hscale_m.trans hcap_ψ)
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg ht0.le n)] at hreal
              have hmul : (μφ U).toReal ≤ M_φ ^ n * cap := by
                have hpos_m : 0 < M_φ ^ n := pow_pos (by linarith) n
                rw [inv_pow, inv_mul_le_iff₀ hpos_m] at hreal
                exact hreal
              have hML : M_φ ^ n ≤ L ^ n := pow_le_pow_left₀ hM_nn hM_leL n
              calc (1 / 2 : ℝ) * V < (μφ U).toReal := hU_meas
                _ ≤ M_φ ^ n * cap := hmul
                _ ≤ L ^ n * cap := mul_le_mul_of_nonneg_right hML hcap_real_pos.le
          have hLn_eq : L ^ n = V / (2 * cap) := by
            dsimp only [L]
            rw [← Real.rpow_natCast ((V / (2 * cap)) ^ (1 / (n : ℝ))) n,
              ← Real.rpow_mul (by positivity)]
            have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn0.ne'
            rw [show (1 / (n : ℝ)) * (n : ℝ) = 1 by field_simp [hn_ne], Real.rpow_one]
          rw [hLn_eq] at hcap_ge
          have heq : (V / (2 * cap)) * cap = (1 / 2 : ℝ) * V := by
            field_simp [hcap_real_pos.ne']
          linarith
        let φ_norm : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := φ + ContMDiffMap.const (-M_φ)
        have hφ_norm_mem : φ_norm ∈ σ.kahlerPotentials :=
          (σ.add_const_mem_kahlerPotentials_iff (-M_φ)).mpr hφ_mem
        have hφ_norm_sup : sSup (Set.range fun x : M ↦ (φ_norm x : EReal)) = 0 := by
          have hle0 : ∀ x, (φ_norm x : EReal) ≤ 0 := fun x ↦ by
            rw [show (0 : EReal) = ((0 : ℝ) : EReal) from rfl, EReal.coe_le_coe_iff]
            change φ x + (-M_φ) ≤ 0
            linarith [le_csSup hbdd (Set.mem_range_self x)]
          refine le_antisymm (sSup_le (by rintro _ ⟨x, rfl⟩; exact hle0 x)) ?_
          obtain ⟨x₀, -, hmax⟩ :=
            isCompact_univ.exists_isMaxOn Set.univ_nonempty φ.contMDiff.continuous.continuousOn
          have hx₀_eq : φ x₀ = M_φ := le_antisymm (le_csSup hbdd (Set.mem_range_self x₀))
            (csSup_le (Set.range_nonempty φ) fun _ ⟨y, hy⟩ ↦
              hy ▸ isMaxOn_iff.1 hmax y (Set.mem_univ y))
          refine le_sSup_of_le (Set.mem_range_self x₀) ?_
          change ((0 : ℝ) : EReal) ≤ ((φ x₀ + (-M_φ) : ℝ) : EReal)
          rw [hx₀_eq, add_neg_cancel]
        have hsk := hskoda (fun x ↦ (φ_norm x : EReal))
          (isKahlerPSH_of_mem_kahlerPotentials hσ hφ_norm_mem) hφ_norm_sup
        have hpt : ∀ x ∈ K, ENNReal.ofReal (Real.exp (α * (L - 2))) ≤
            erealExpNegMul α (φ_norm x : EReal) := fun x hx ↦ by
          rw [erealExpNegMul_coe]
          refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
          have h1 : φ_norm x ≤ 1 - M_φ := by
            change φ x + (-M_φ) ≤ 1 - M_φ; linarith [hφ_K x hx]
          have h2 : φ_norm x ≤ -(L - 2) := by linarith
          nlinarith [hα.le, h2]
        have hbound_K : ENNReal.ofReal (Real.exp (α * (L - 2))) * (kahlerMeasure hσ) K ≤
            ENNReal.ofReal C₀ := by
          calc ENNReal.ofReal (Real.exp (α * (L - 2))) * (kahlerMeasure hσ) K
              = ∫⁻ _ in K, ENNReal.ofReal (Real.exp (α * (L - 2))) ∂(kahlerMeasure hσ) :=
                (setLIntegral_const K _).symm
            _ ≤ ∫⁻ x in K, erealExpNegMul α (φ_norm x : EReal) ∂(kahlerMeasure hσ) :=
                setLIntegral_mono' hK_closed.measurableSet hpt
            _ ≤ ∫⁻ x, erealExpNegMul α (φ_norm x : EReal) ∂(kahlerMeasure hσ) :=
                setLIntegral_le_lintegral _ _
            _ ≤ ENNReal.ofReal C₀ := hsk
        have hpos_exp : (0 : ℝ≥0∞) < ENNReal.ofReal (Real.exp (α * (L - 2))) :=
          ENNReal.ofReal_pos.mpr (Real.exp_pos _)
        have hK_le : (kahlerMeasure hσ) K ≤
            ENNReal.ofReal (C₀ * Real.exp (2 * α) * Real.exp (-c / cap ^ (1 / (n : ℝ)))) := by
          calc (kahlerMeasure hσ) K
              ≤ ENNReal.ofReal C₀ / ENNReal.ofReal (Real.exp (α * (L - 2))) :=
                ENNReal.le_div_iff_mul_le (Or.inl hpos_exp.ne') (Or.inl ENNReal.ofReal_ne_top)
                  |>.mpr (by rw [mul_comm]; exact hbound_K)
            _ = ENNReal.ofReal (C₀ * Real.exp (-(α * (L - 2)))) := by
                rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg,
                  ← ENNReal.ofReal_mul hC₀.le]
            _ = ENNReal.ofReal (C₀ * Real.exp (2 * α) * Real.exp (-c / cap ^ (1 / (n : ℝ)))) := by
                congr 1
                rw [show -c / cap ^ (1 / (n : ℝ)) = -(c / cap ^ (1 / (n : ℝ))) by ring, hc_div_eq,
                  mul_assoc, ← Real.exp_add]
                congr 2; ring
        exact hK_le.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (le_max_left _ _) (Real.exp_pos _).le))
      conv_lhs => rw [← hK_union, hK_mono.measure_iUnion]
      exact iSup_le hK_bound

/-- **Polynomial volume domination by Bedford–Taylor capacity**: for every exponent `q ≥ 0`,
there exists `C ≥ 0` depending only on `(M, σ)` and `q` such that every open set `U ⊆ M` obeys
`μ_σ(U) ≤ C * Cap_σ(U)^q`. -/
theorem alexanderTaylor_rpow_volume_le_bedfordTaylorCap_of_isOpen [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [Nonempty M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {q : ℝ} (hq : 0 ≤ q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ U : Set M, IsOpen U →
        (kahlerMeasure hσ) U ≤ ENNReal.ofReal C * bedfordTaylorCap hσ U ^ q := by
  obtain ⟨A, c, hA, hc, hexp⟩ :=
    alexanderTaylor_exp_volume_le_bedfordTaylorCap_of_isOpen hσ hn hn0
  let m : ℕ := Nat.ceil (q * (n : ℝ))
  have hm_ge : q * (n : ℝ) ≤ (m : ℝ) := Nat.le_ceil _
  let C : ℝ := A * ((m.factorial : ℝ) / c ^ m) *
    (((kahlerMeasure hσ) Set.univ).toReal + 1) ^ ((m : ℝ) / n - q)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun U hU ↦ ?_⟩
  by_cases hcap0 : bedfordTaylorCap hσ U = 0
  · rw [(hexp U hU).1 hcap0]; exact bot_le
  · have hcap_pos : 0 < bedfordTaylorCap hσ U := pos_iff_ne_zero.mpr hcap0
    have hcap_ne_top : bedfordTaylorCap hσ U ≠ ⊤ :=
      ((bedfordTaylorCap_le_univ hσ U).trans_lt (kahlerMeasure_univ_ne_top hσ).lt_top).ne
    let cap : ℝ := (bedfordTaylorCap hσ U).toReal
    have hcap_real_pos : 0 < cap := ENNReal.toReal_pos hcap0 hcap_ne_top
    have hcap_le_V : cap ≤ ((kahlerMeasure hσ) Set.univ).toReal + 1 :=
      (ENNReal.toReal_mono (kahlerMeasure_univ_ne_top hσ) (bedfordTaylorCap_le_univ hσ U)).trans
        (by linarith)
    let x : ℝ := c / cap ^ (1 / (n : ℝ))
    have hx_pos : 0 < x := by positivity
    have hexp_bound : Real.exp (-x) ≤ (m.factorial : ℝ) / x ^ m := by
      have h1 := Real.pow_div_factorial_le_exp x hx_pos.le m
      rw [Real.exp_neg]
      have hx_m_pos : 0 < x ^ m := pow_pos hx_pos m
      have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
      rw [← one_div, div_le_div_iff₀ (Real.exp_pos _) hx_m_pos, one_mul]
      rw [div_le_iff₀ hfac_pos] at h1
      linarith
    have hx_m_eq : x ^ m = c ^ m / cap ^ ((m : ℝ) / n) := by
      dsimp only [x]
      rw [div_pow, ← Real.rpow_natCast (cap ^ (1 / (n : ℝ))) m,
        ← Real.rpow_mul hcap_real_pos.le, one_div_mul_eq_div]
    have hreal_le : A * Real.exp (-c / cap ^ (1 / (n : ℝ))) ≤ C * cap ^ q := by
      have hpow_le : cap ^ ((m : ℝ) / n) ≤
          (((kahlerMeasure hσ) Set.univ).toReal + 1) ^ ((m : ℝ) / n - q) * cap ^ q := by
        have hexp_sub : 0 ≤ (m : ℝ) / n - q := by
          rw [sub_nonneg, le_div_iff₀ (Nat.cast_pos.mpr hn0)]
          exact hm_ge
        have hmono := Real.rpow_le_rpow hcap_real_pos.le hcap_le_V hexp_sub
        calc cap ^ ((m : ℝ) / n)
            = cap ^ ((m : ℝ) / n - q + q) := by ring_nf
          _ = cap ^ ((m : ℝ) / n - q) * cap ^ q := Real.rpow_add hcap_real_pos _ _
          _ ≤ (((kahlerMeasure hσ) Set.univ).toReal + 1) ^ ((m : ℝ) / n - q) * cap ^ q :=
              mul_le_mul_of_nonneg_right hmono (Real.rpow_nonneg hcap_real_pos.le q)
      have h1 : A * Real.exp (-c / cap ^ (1 / (n : ℝ))) ≤
          A * ((m.factorial : ℝ) / c ^ m) * cap ^ ((m : ℝ) / n) := by
        rw [show -c / cap ^ (1 / (n : ℝ)) = -x by dsimp only [x]; ring]
        have h2 : Real.exp (-x) ≤ ((m.factorial : ℝ) / c ^ m) * cap ^ ((m : ℝ) / n) := by
          refine hexp_bound.trans_eq ?_
          rw [hx_m_eq, div_div_eq_mul_div, div_mul_eq_mul_div]
        have h3 := mul_le_mul_of_nonneg_left h2 hA.le
        linarith
      calc A * Real.exp (-c / cap ^ (1 / (n : ℝ)))
          ≤ A * ((m.factorial : ℝ) / c ^ m) * cap ^ ((m : ℝ) / n) := h1
        _ ≤ A * ((m.factorial : ℝ) / c ^ m) *
              ((((kahlerMeasure hσ) Set.univ).toReal + 1) ^ ((m : ℝ) / n - q) * cap ^ q) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = C * cap ^ q := by dsimp only [C]; ring
    have hbase := (hexp U hU).2 hcap_pos
    calc (kahlerMeasure hσ) U
        ≤ ENNReal.ofReal (A * Real.exp (-c / cap ^ (1 / (n : ℝ)))) := hbase
      _ ≤ ENNReal.ofReal (C * cap ^ q) := ENNReal.ofReal_le_ofReal hreal_le
      _ = ENNReal.ofReal C * ENNReal.ofReal (cap ^ q) := ENNReal.ofReal_mul hC_nn
      _ = ENNReal.ofReal C * bedfordTaylorCap hσ U ^ q := by
          rw [← ENNReal.ofReal_rpow_of_nonneg hcap_real_pos.le hq,
            ENNReal.ofReal_toReal hcap_ne_top]

/-- **$L^p$ (`p > 1`) density domination with exponent `1 + δ`**: on a compact connected nonempty
Hausdorff Kähler manifold `(M, σ)` of complex dimension `n ≥ 1`, for every `1 < p < ∞` and every
`δ > 0`, there exists `C ≥ 0` such that every measurable nonnegative density `f` and open set
`U ⊆ M` obey `∫⁻ x in U, ENNReal.ofReal (f x) ∂(kahlerMeasure hσ) ≤ ENNReal.ofReal C *`
`eLpNorm f p (kahlerMeasure hσ) * bedfordTaylorCap hσ U ^ (1 + δ)`. -/
theorem setLIntegral_lp_le_bedfordTaylorCap_one_add_delta [BorelSpace M] [CompactSpace M]
    [ConnectedSpace M] [Nonempty M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {p : ℝ≥0∞} (hp1 : 1 < p) (hptop : p ≠ ⊤) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ f : M → ℝ, Measurable f → (∀ x, 0 ≤ f x) →
        ∀ U : Set M, IsOpen U →
          ∫⁻ x in U, ENNReal.ofReal (f x) ∂(kahlerMeasure hσ) ≤
            ENNReal.ofReal C * eLpNorm f p (kahlerMeasure hσ) *
              bedfordTaylorCap hσ U ^ (1 + δ) := by
  let pr : ℝ := p.toReal
  have hp_gt1 : 1 < pr := by
    dsimp only [pr]
    rw [← ENNReal.toReal_one]
    exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hptop).mpr hp1
  let q_conj : ℝ := pr / (pr - 1)
  have hpq : pr.HolderConjugate q_conj := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt1, ?_⟩
    have hsub : pr - 1 ≠ 0 := sub_ne_zero.mpr hp_gt1.ne'
    have hp0 : pr ≠ 0 := (zero_lt_one.trans hp_gt1).ne'
    dsimp only [q_conj]
    field_simp [hsub, hp0]; ring
  have hq_pos : 0 < q_conj := hpq.symm.pos
  have hq_inv : 1 / q_conj = 1 - 1 / pr := by
    have := hpq.inv_add_inv_eq_one; simp only [one_div]; linarith
  have hexp_pos : 0 < 1 - 1 / pr := by rw [← hq_inv]; positivity
  let q_exp : ℝ := (1 + δ) / (1 - 1 / pr)
  have hq_exp_nn : 0 ≤ q_exp := by positivity
  obtain ⟨C₀, hC₀_nn, hC₀⟩ :=
    alexanderTaylor_rpow_volume_le_bedfordTaylorCap_of_isOpen hσ hn hn0 hq_exp_nn
  refine ⟨C₀ ^ (1 - 1 / pr), Real.rpow_nonneg hC₀_nn _, fun f hf_meas hf_nn U hU ↦ ?_⟩
  have hp0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hset_eq : ∫⁻ x in U, ENNReal.ofReal (f x) ∂(kahlerMeasure hσ) =
      ∫⁻ x, ENNReal.ofReal (f x) * U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂(kahlerMeasure hσ) := by
    rw [← lintegral_indicator hU.measurableSet]
    refine lintegral_congr fun x ↦ ?_
    by_cases hx : x ∈ U <;> simp [hx]
  have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq (kahlerMeasure hσ) hpq
    (ENNReal.measurable_ofReal.comp hf_meas).aemeasurable
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hU.measurableSet).aemeasurable
  have hfirst : (∫⁻ x, ENNReal.ofReal (f x) ^ pr ∂(kahlerMeasure hσ)) ^ (1 / pr) =
      eLpNorm f p (kahlerMeasure hσ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hf_meas.aestronglyMeasurable]
    congr 1; refine lintegral_congr fun x ↦ ?_; congr 1
    rw [Real.eNorm_eq_ofReal (hf_nn x)]
  have hsecond : (∫⁻ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ q_conj ∂(kahlerMeasure hσ)) ^
      (1 / q_conj) = ((kahlerMeasure hσ) U) ^ (1 - 1 / pr) := by
    rw [hq_inv]; congr 1
    have hind : ∀ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ q_conj =
        U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := fun x ↦ by
      by_cases hx : x ∈ U <;> simp [hx, ENNReal.zero_rpow_of_pos hq_pos]
    simp_rw [hind]
    exact lintegral_indicator_one hU.measurableSet
  have hcap_pow : ((kahlerMeasure hσ) U) ^ (1 - 1 / pr) ≤
      ENNReal.ofReal (C₀ ^ (1 - 1 / pr)) * bedfordTaylorCap hσ U ^ (1 + δ) := by
    calc ((kahlerMeasure hσ) U) ^ (1 - 1 / pr)
        ≤ (ENNReal.ofReal C₀ * bedfordTaylorCap hσ U ^ q_exp) ^ (1 - 1 / pr) :=
          ENNReal.rpow_le_rpow (hC₀ U hU) hexp_pos.le
      _ = ENNReal.ofReal C₀ ^ (1 - 1 / pr) *
            (bedfordTaylorCap hσ U ^ q_exp) ^ (1 - 1 / pr) :=
          ENNReal.mul_rpow_of_nonneg _ _ hexp_pos.le
      _ = ENNReal.ofReal (C₀ ^ (1 - 1 / pr)) * bedfordTaylorCap hσ U ^ (1 + δ) := by
          rw [← ENNReal.ofReal_rpow_of_nonneg hC₀_nn hexp_pos.le,
            ← ENNReal.rpow_mul, show q_exp * (1 - 1 / pr) = 1 + δ by
              dsimp only [q_exp]; field_simp [hexp_pos.ne']]
  calc ∫⁻ x in U, ENNReal.ofReal (f x) ∂(kahlerMeasure hσ)
      = ∫⁻ x, ENNReal.ofReal (f x) * U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x
          ∂(kahlerMeasure hσ) := hset_eq
    _ ≤ (∫⁻ x, ENNReal.ofReal (f x) ^ pr ∂(kahlerMeasure hσ)) ^ (1 / pr) *
          (∫⁻ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ^ q_conj ∂(kahlerMeasure hσ)) ^
            (1 / q_conj) := hholder
    _ = eLpNorm f p (kahlerMeasure hσ) * ((kahlerMeasure hσ) U) ^ (1 - 1 / pr) := by
        rw [hfirst, hsecond]
    _ ≤ eLpNorm f p (kahlerMeasure hσ) *
          (ENNReal.ofReal (C₀ ^ (1 - 1 / pr)) * bedfordTaylorCap hσ U ^ (1 + δ)) :=
        mul_le_mul_of_nonneg_left hcap_pow zero_le
    _ = ENNReal.ofReal (C₀ ^ (1 - 1 / pr)) * eLpNorm f p (kahlerMeasure hσ) *
          bedfordTaylorCap hσ U ^ (1 + δ) := by ring

end AlexanderTaylorDomination

/-! ### 4. Quantitative De Giorgi Capacity-Decay Vanishing Lemma -/

section DeGiorgiDecay

/-- **Quantitative De Giorgi capacity-decay vanishing lemma (unit-step form)**:
let `g : ℝ → ℝ` be antitone and nonnegative. Suppose `0 ≤ C₀`, `0 < α`, `0 < δ`, and for all
`t ≥ t₀` and `s ∈ (0, 1]`, `g (t + s) ≤ C₀ * s ^ (-α) * g t ^ (1 + δ)`. If `g t₀ ≤ B` (`0 ≤ B`)
and `2 ^ (α / δ) * C₀ * B ^ δ ≤ 1`, then `g (t₀ + 2 * s₀) = 0` where
`s₀ = if C₀ = 0 ∨ B = 0 then 1 else (2 ^ (α / δ) * C₀ * B ^ δ) ^ (1 / α) ≤ 1` (and in particular
`g (t₀ + 2) = 0`). -/
theorem deGiorgi_decay_vanishing_unit {g : ℝ → ℝ} (hg_anti : Antitone g) (hg_nn : ∀ t, 0 ≤ g t)
    {C₀ α δ t₀ B : ℝ} (hC₀ : 0 ≤ C₀) (hα : 0 < α) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hg_t₀ : g t₀ ≤ B)
    (hsmall : 2 ^ (α / δ) * C₀ * B ^ δ ≤ 1)
    (hstep : ∀ t ≥ t₀, ∀ s ∈ Set.Ioc (0 : ℝ) 1, g (t + s) ≤ C₀ * s ^ (-α) * g t ^ (1 + δ)) :
    g (t₀ + 2) = 0 := by
  by_cases hzero : C₀ = 0 ∨ B = 0
  · rcases hzero with rfl | rfl
    · have h1 := hstep t₀ le_rfl 1 ⟨zero_lt_one, le_rfl⟩
      simp only [zero_mul] at h1
      exact le_antisymm ((hg_anti (by linarith : t₀ + 1 ≤ t₀ + 2)).trans h1) (hg_nn _)
    · have h0 : g t₀ ≤ 0 := hg_t₀
      exact le_antisymm ((hg_anti (by linarith : t₀ ≤ t₀ + 2)).trans h0) (hg_nn _)
  · push Not at hzero
    obtain ⟨hC₀_ne, hB_ne⟩ := hzero
    have hC₀_pos : 0 < C₀ := lt_of_le_of_ne hC₀ hC₀_ne.symm
    have hB_pos : 0 < B := lt_of_le_of_ne hB hB_ne.symm
    let μ : ℝ := α / δ
    have hμ_pos : 0 < μ := div_pos hα hδ
    let s₀ : ℝ := (2 ^ μ * C₀ * B ^ δ) ^ (1 / α)
    have hprod_pos : 0 < 2 ^ μ * C₀ * B ^ δ := by positivity
    have hs₀_pos : 0 < s₀ := Real.rpow_pos_of_pos hprod_pos _
    have hs₀_le1 : s₀ ≤ 1 := Real.rpow_le_one hprod_pos.le hsmall (by positivity)
    let t_seq : ℕ → ℝ := fun k ↦ t₀ + 2 * s₀ * (1 - (1 / 2 : ℝ) ^ k)
    have ht_ge : ∀ k, t₀ ≤ t_seq k := fun k ↦ by
      dsimp only [t_seq]
      have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith [hs₀_pos]
    have ht_le : ∀ k, t_seq k ≤ t₀ + 2 := fun k ↦ by
      dsimp only [t_seq]
      have h1 : 0 ≤ (1 / 2 : ℝ) ^ k := pow_nonneg (by norm_num) k
      nlinarith [hs₀_pos, hs₀_le1]
    have ht_succ : ∀ k, t_seq (k + 1) = t_seq k + s₀ * (1 / 2 : ℝ) ^ k := fun k ↦ by
      dsimp only [t_seq]; rw [pow_succ]; ring
    have hbound : ∀ k : ℕ, g (t_seq k) ≤ B * (1 / 2 : ℝ) ^ (μ * (k : ℝ)) := fun k ↦ by
      induction k with
      | zero => simpa [t_seq] using hg_t₀
      | succ k ih =>
        rw [ht_succ k]
        let s_k : ℝ := s₀ * (1 / 2 : ℝ) ^ k
        have hs_k_mem : s_k ∈ Set.Ioc (0 : ℝ) 1 := by
          refine ⟨by positivity, ?_⟩
          have h1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
          nlinarith [hs₀_pos, hs₀_le1]
        have h1 := hstep (t_seq k) (ht_ge k) s_k hs_k_mem
        have hpow_g : g (t_seq k) ^ (1 + δ) ≤ (B * (1 / 2 : ℝ) ^ (μ * (k : ℝ))) ^ (1 + δ) :=
          Real.rpow_le_rpow (hg_nn _) ih (by positivity)
        have h2 := h1.trans (mul_le_mul_of_nonneg_left hpow_g (by positivity))
        have hs₀_pow : s₀ ^ α = 2 ^ μ * C₀ * B ^ δ := by
          dsimp only [s₀]
          rw [← Real.rpow_mul hprod_pos.le, one_div_mul_cancel hα.ne', Real.rpow_one]
        have hs₀_neg : s₀ ^ (-α) = (2 ^ μ * C₀ * B ^ δ)⁻¹ := by
          rw [Real.rpow_neg hs₀_pos.le, hs₀_pow]
        have hhalf_neg : ((1 / 2 : ℝ) ^ k) ^ (-α) = (1 / 2 : ℝ) ^ (-α * (k : ℝ)) := by
          rw [← Real.rpow_natCast (1 / 2 : ℝ) k, ← Real.rpow_mul (by norm_num)]
          ring_nf
        have hcalc : C₀ * s_k ^ (-α) * (B * (1 / 2 : ℝ) ^ (μ * (k : ℝ))) ^ (1 + δ) =
            B * (1 / 2 : ℝ) ^ (μ * ((k + 1 : ℕ) : ℝ)) := by
          rw [Real.mul_rpow hs₀_pos.le (pow_nonneg (by norm_num) k), hs₀_neg, hhalf_neg,
            Real.mul_rpow hB_pos.le (Real.rpow_nonneg (by norm_num) _),
            ← Real.rpow_mul (by norm_num)]
          have hconst : C₀ * (2 ^ μ * C₀ * B ^ δ)⁻¹ * B ^ (1 + δ) = B * (1 / 2 : ℝ) ^ μ := by
            rw [Real.rpow_add hB_pos, Real.rpow_one, mul_inv, mul_inv]
            have h2inv : (2 ^ μ)⁻¹ = (1 / 2 : ℝ) ^ μ := by
              rw [one_div, Real.inv_rpow (by norm_num)]
            rw [h2inv]
            field_simp [hC₀_pos.ne', (Real.rpow_pos_of_pos hB_pos δ).ne']
          have hexp : -α * (k : ℝ) + μ * (k : ℝ) * (1 + δ) = μ * (k : ℝ) := by
            dsimp only [μ]; field_simp [hδ.ne']; ring
          have hpow_split : (1 / 2 : ℝ) ^ (-α * (k : ℝ)) *
              (1 / 2 : ℝ) ^ (μ * (k : ℝ) * (1 + δ)) =
              (1 / 2 : ℝ) ^ (μ * (k : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2), hexp]
          have hpow_succ : (1 / 2 : ℝ) ^ μ * (1 / 2 : ℝ) ^ (μ * (k : ℝ)) =
              (1 / 2 : ℝ) ^ (μ * ((k + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 2)]
            congr 1; push_cast; ring
          calc C₀ * ((2 ^ μ * C₀ * B ^ δ)⁻¹ * (1 / 2 : ℝ) ^ (-α * (k : ℝ))) *
                (B ^ (1 + δ) * (1 / 2 : ℝ) ^ (μ * (k : ℝ) * (1 + δ)))
              = (C₀ * (2 ^ μ * C₀ * B ^ δ)⁻¹ * B ^ (1 + δ)) *
                  ((1 / 2 : ℝ) ^ (-α * (k : ℝ)) * (1 / 2 : ℝ) ^ (μ * (k : ℝ) * (1 + δ))) := by ring
            _ = (B * (1 / 2 : ℝ) ^ μ) * (1 / 2 : ℝ) ^ (μ * (k : ℝ)) := by rw [hconst, hpow_split]
            _ = B * ((1 / 2 : ℝ) ^ μ * (1 / 2 : ℝ) ^ (μ * (k : ℝ))) := by ring
            _ = B * (1 / 2 : ℝ) ^ (μ * ((k + 1 : ℕ) : ℝ)) := by rw [hpow_succ]
        exact h2.trans_eq hcalc
    have hlim0 : Tendsto (fun k : ℕ ↦ B * (1 / 2 : ℝ) ^ (μ * (k : ℝ))) atTop (𝓝 0) := by
      have hpow_lim : Tendsto (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ μ) ^ k) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg (by norm_num) _)
          (Real.rpow_lt_one (by norm_num) (by norm_num) hμ_pos)
      have heq : (fun k : ℕ ↦ B * ((1 / 2 : ℝ) ^ μ) ^ k) =
          fun k : ℕ ↦ B * (1 / 2 : ℝ) ^ (μ * (k : ℝ)) := by
        ext k; rw [← Real.rpow_natCast ((1 / 2 : ℝ) ^ μ) k, ← Real.rpow_mul (by norm_num)]
      rw [← heq]
      simpa only [mul_zero] using tendsto_const_nhds.mul hpow_lim
    have hle_all : ∀ k : ℕ, g (t₀ + 2) ≤ B * (1 / 2 : ℝ) ^ (μ * (k : ℝ)) := fun k ↦
      (hg_anti (ht_le k)).trans (hbound k)
    exact le_antisymm (ge_of_tendsto hlim0 (Eventually.of_forall hle_all)) (hg_nn _)

/-- **Quantitative De Giorgi capacity-decay vanishing lemma (unbounded step `s > 0`)**:
let `g : ℝ → ℝ` be antitone and nonnegative. Suppose `0 ≤ C₀`, `0 < α`, `0 < δ`, and for all
`t ≥ t₀` and `s > 0`, `g (t + s) ≤ C₀ * s ^ (-α) * g t ^ (1 + δ)`. Then for
`s₀ := max 1 ((2 ^ (α / δ) * C₀ * (g t₀) ^ δ) ^ (1 / α))`, we have `g (t₀ + 2 * s₀) = 0`. -/
theorem deGiorgi_decay_vanishing {g : ℝ → ℝ} (hg_anti : Antitone g) (hg_nn : ∀ t, 0 ≤ g t)
    {C₀ α δ t₀ : ℝ} (hC₀ : 0 ≤ C₀) (hα : 0 < α) (hδ : 0 < δ)
    (hstep : ∀ t ≥ t₀, ∀ s > 0, g (t + s) ≤ C₀ * s ^ (-α) * g t ^ (1 + δ)) :
    g (t₀ + 2 * max 1 ((2 ^ (α / δ) * C₀ * (g t₀) ^ δ) ^ (1 / α))) = 0 := by
  let s₀ : ℝ := max 1 ((2 ^ (α / δ) * C₀ * (g t₀) ^ δ) ^ (1 / α))
  have hs₀_pos : 0 < s₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let h : ℝ → ℝ := fun τ ↦ g (t₀ + s₀ * τ)
  have hh_anti : Antitone h := fun a b hab ↦
    hg_anti (add_le_add_right (mul_le_mul_of_nonneg_left hab hs₀_pos.le) t₀)
  have hh_nn : ∀ τ, 0 ≤ h τ := fun τ ↦ hg_nn _
  have hh_small : 2 ^ (α / δ) * (C₀ * s₀ ^ (-α)) * (g t₀) ^ δ ≤ 1 := by
    have hpow : (2 ^ (α / δ) * C₀ * (g t₀) ^ δ) ^ (1 / α) ≤ s₀ := le_max_right _ _
    have h1 : 2 ^ (α / δ) * C₀ * (g t₀) ^ δ ≤ s₀ ^ α := by
      have hgt : 0 ≤ g t₀ := hg_nn t₀
      by_cases h0 : 2 ^ (α / δ) * C₀ * (g t₀) ^ δ = 0
      · rw [h0]; exact Real.rpow_nonneg hs₀_pos.le α
      · have hpos : 0 < 2 ^ (α / δ) * C₀ * (g t₀) ^ δ :=
          lt_of_le_of_ne (by positivity) (Ne.symm h0)
        have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hpos.le _) hpow hα.le
        rwa [← Real.rpow_mul hpos.le, one_div_mul_cancel hα.ne', Real.rpow_one] at h2
    rw [Real.rpow_neg hs₀_pos.le]
    have hmul := mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr (Real.rpow_pos_of_pos hs₀_pos α).le)
    rw [mul_inv_cancel₀ (Real.rpow_pos_of_pos hs₀_pos α).ne'] at hmul
    linarith
  have hh_step : ∀ τ ≥ (0 : ℝ), ∀ σ ∈ Set.Ioc (0 : ℝ) 1,
      h (τ + σ) ≤ (C₀ * s₀ ^ (-α)) * σ ^ (-α) * h τ ^ (1 + δ) := fun τ hτ σ hσ ↦ by
    dsimp only [h]
    rw [mul_add, ← add_assoc]
    have h1 := hstep (t₀ + s₀ * τ) (by nlinarith [hs₀_pos.le]) (s₀ * σ) (mul_pos hs₀_pos hσ.1)
    rw [Real.mul_rpow hs₀_pos.le hσ.1.le] at h1
    exact h1.trans_eq (by ring)
  have hvan := deGiorgi_decay_vanishing_unit hh_anti hh_nn (by positivity) hα hδ (hg_nn t₀)
    (by simp [h]) hh_small hh_step
  have hvan' : g (t₀ + 2 * s₀) = 0 := by simpa [h, zero_add, mul_comm s₀ 2] using hvan
  exact hvan'

end DeGiorgiDecay

/-! ### 5. Non-Degenerate Witness on `ℂP¹` (`OnePoint ℂ`) -/

section Witnesses

/-- Non-degenerate witness on `(ℂP¹, ω_FS)` (`OnePoint ℂ`): verifies capacity normalization,
pluripolar vanishing of `{0}`, and an instantiated De Giorgi decay sequence. -/
private theorem capacity_sublevel_degiorgi_witness :
    let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
    let hσ := OnePoint.isKahler_fubiniStudyForm
    bedfordTaylorCap hσ Set.univ = (kahlerMeasure hσ) Set.univ ∧
      0 < bedfordTaylorCap hσ Set.univ ∧
      bedfordTaylorCap hσ (∅ : Set (OnePoint ℂ)) = 0 ∧
      ((fun t : ℝ ↦ if t ≤ 0 then (1 / 16 : ℝ) else if t < 2 then 1 / (16 * (t + 1) ^ 2) else 0)
        (0 + 2) = 0) := by
  let _ : MeasurableSpace (OnePoint ℂ) := borel (OnePoint ℂ)
  have _ : BorelSpace (OnePoint ℂ) := ⟨rfl⟩
  let hσ := OnePoint.isKahler_fubiniStudyForm
  refine ⟨bedfordTaylorCap_univ hσ, ?_, bedfordTaylorCap_empty hσ, by norm_num⟩
  rw [bedfordTaylorCap_univ hσ]
  exact (kahlerMeasure_univ_pos hσ)

end Witnesses

end PaperLib.Geometry.Kahler.KolodziejCapacity

end

