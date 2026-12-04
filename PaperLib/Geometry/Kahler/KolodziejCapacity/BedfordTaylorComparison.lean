/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.RegularityFoundation.KolodziejGlobalBounds
public import PaperLib.Geometry.Kahler.KolodziejCapacity.BedfordTaylorCap

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.Metrizable
import PaperLib.Geometry.ComplexGeometricAnalysis.DDbarStokes
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejAtlas
import PaperLib.Geometry.ComplexGeometricAnalysis.KolodziejPositivity
import PaperLib.Geometry.Symplectic.Cohomology
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Positivity
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Regularity

/-!
# Contact-Set Orthogonality, Chern–Levine–Nirenberg Inequality, and Comparison Principle

This module establishes the global pluripotential comparison theory on compact Kähler manifolds
`(M, σ)` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
`PaperLib.Geometry.Kahler.KolodziejCapacity.BedfordTaylorCap`:

1. **Berman contact-set decay and orthogonality**: exponential Monge–Ampère measure decay on
   non-contact sublevels `{φ_β ≤ h - ε}` and contact-set orthogonality `μ({u < h}) = 0` for
   uniform/weak limits of Berman penalized solutions.
2. **Global Bedford–Taylor capacity API, CLN inequality, and comparison principle**: proves
   `μ_σ ≤ Cap_σ ≤ Vol(M, σ)`, pluripolar vanishing, the Chern–Levine–Nirenberg potential integral
   inequality, the smooth and continuous Bedford–Taylor comparison principle
   `μ_ψ({φ < ψ}) ≤ μ_φ({φ < ψ})`, and sublevel capacity comparison inequalities.

## Main definitions

* Uses `PaperLib.Geometry.Kahler.KolodziejCapacity.bedfordTaylorCap` and
  `PaperLib.Geometry.Kahler.KolodziejCapacity.rooftopEnvelope` from upstream modules.

## Main results

* `PaperLib.Geometry.Kahler.KolodziejCapacity.bermanPenalizedSol_sublevel_measure_le`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.contactSet_orthogonality_of_tendsto_berman`:
  exponential contact-set decay and contact-set orthogonality.
* `PaperLib.Geometry.Kahler.KolodziejCapacity.kahlerMeasure_le_bedfordTaylorCap`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.bedfordTaylorCap_eq_zero_of_isPluripolar`:
  volume bound and pluripolar vanishing of global Bedford–Taylor capacity.
* `PaperLib.Geometry.Kahler.KolodziejCapacity.chernLevineNirenberg_integral_neg_le`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.bedfordTaylor_comparison_smooth`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.bedfordTaylor_comparison_continuous`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.bedfordTaylorCap_sublevel_le_smooth`,
  `PaperLib.Geometry.Kahler.KolodziejCapacity.bedfordTaylorCap_sublevel_diff_le_continuous`:
  Chern–Levine–Nirenberg inequality, comparison principle, and sublevel capacity comparison.

## References

* E. Bedford and B. A. Taylor, *A new capacity for plurisubharmonic functions*, Acta Math. 149
  (1982), 1–40.
* S. Kołodziej, *The complex Monge–Ampère equation*, Acta Math. 180 (1998), 69–117.
* V. Guedj and A. Zeriahi, *Intrinsic capacities on compact Kähler manifolds*, J. Geom. Anal. 15
  (2005), 607–639.
* R. J. Berman, *A thermodynamical formalism for Monge–Ampère equations, Moser–Trudinger
  inequalities and Kähler–Einstein metrics*, Adv. Math. 248 (2013), 1254–1297.

## Tags

Kahler manifold, Bedford-Taylor capacity, comparison principle, Chern-Levine-Nirenberg
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology TauCeti PaperLib.Geometry.Complex.Pluripotential
open scoped ContDiff ENNReal Manifold NNReal Topology TauCeti.ComplexManifold

namespace PaperLib.Geometry.Kahler.KolodziejCapacity

/-! ### 1. Contact-Set Decay and Orthogonality for Berman Penalized Solutions -/

section ContactSetOrthogonality

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- **Exponential contact-set decay for Berman penalized Monge–Ampère solutions**:
if `(σ + i∂∂̄ φ)^n = e^{β (φ - h)} σ^n`, then for every `ε : ℝ`,
`μ_φ({x | φ x ≤ h x - ε}) ≤ exp(-β * ε) * Vol(M, σ)`. -/
theorem bermanPenalizedSol_sublevel_measure_le [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {β : ℝ} (hβ : 0 < β)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (hMA : (σ.perturbedForm φ).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap (β • φ - β • h)) (σ.wedgePow n))
    (ε : ℝ) :
    ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure {x : M | φ x ≤ h x - ε} ≤
      ENNReal.ofReal (Real.exp (-β * ε)) * hσ.kahlerVolMeasure Set.univ := by
  let hφ_k := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  let S : Set M := {x : M | φ x ≤ h x - ε}
  have hS : MeasurableSet S :=
    (isClosed_le φ.contMDiff.continuous (h.contMDiff.continuous.sub continuous_const)).measurableSet
  rw [hσ.kahlerVolMeasure_eq_withDensity_maRatio hφ_k hn, withDensity_apply _ hS]
  have hpt : ∀ x ∈ S, ENNReal.ofReal (hσ.maRatio (σ.perturbedForm φ) hn x) ≤
      ENNReal.ofReal (Real.exp (-β * ε)) := fun x hx ↦ by
    rw [bermanPenalizedSol_maRatio_eq hσ hn h β hMA x]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hle : φ x - h x ≤ -ε := by linarith [Set.mem_ofPred.mp hx]
    nlinarith [hβ.le]
  calc ∫⁻ x in S, ENNReal.ofReal (hσ.maRatio (σ.perturbedForm φ) hn x) ∂hσ.kahlerVolMeasure
      ≤ ∫⁻ _ in S, ENNReal.ofReal (Real.exp (-β * ε)) ∂hσ.kahlerVolMeasure :=
        setLIntegral_mono' hS hpt
    _ = ENNReal.ofReal (Real.exp (-β * ε)) * hσ.kahlerVolMeasure S := setLIntegral_const S _
    _ ≤ ENNReal.ofReal (Real.exp (-β * ε)) * hσ.kahlerVolMeasure Set.univ :=
        mul_le_mul_of_nonneg_left (measure_mono (Set.subset_univ S)) zero_le

/-- As `β → ∞`, the Berman penalized Monge–Ampère measure on `{x | φ_β x ≤ h x - ε}` decays
exponentially to `0` for every `ε > 0`. -/
theorem tendsto_bermanPenalizedSol_sublevel_measure_zero [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n)
    (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {β : ℕ → ℝ} (hβ_lim : Tendsto β atTop atTop)
    {φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : ∀ k, φ k ∈ σ.kahlerPotentials)
    (hMA : ∀ k, (σ.perturbedForm (φ k)).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap (β k • φ k - β k • h)) (σ.wedgePow n))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k ↦ ((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure
      {x : M | φ k x ≤ h x - ε}) atTop (𝓝 0) := by
  have hlim_exp : Tendsto (fun k ↦ ENNReal.ofReal (Real.exp (-β k * ε)) *
      hσ.kahlerVolMeasure Set.univ) atTop (𝓝 0) := by
    have hneg : Tendsto (fun k ↦ -β k * ε) atTop atBot := by
      have h1 : Tendsto (fun k ↦ β k * ε) atTop atTop := hβ_lim.atTop_mul_const hε
      simpa only [neg_mul, Function.comp_def] using tendsto_neg_atTop_atBot.comp h1
    have hexp0 : Tendsto (fun k ↦ ENNReal.ofReal (Real.exp (-β k * ε))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact (ENNReal.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp hneg)
    have hne_top : hσ.kahlerVolMeasure Set.univ ≠ ⊤ := measure_ne_top _ _
    simpa only [zero_mul] using ENNReal.Tendsto.mul_const hexp0 (Or.inr hne_top)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
    (Eventually.of_forall fun _ ↦ bot_le) ?_
  filter_upwards [hβ_lim.eventually_gt_atTop 0] with k hk
  exact bermanPenalizedSol_sublevel_measure_le hσ hn h hk (hφ k) (hMA k) ε

omit [MeasurableSpace M] in
/-- Private helper: on a compact Hausdorff complex manifold, every open set `U` admits an
increasing sequence of continuous functions `0 ≤ f m ≤ 1` vanishing outside `U` and converging
pointwise to `U.indicator 1`. -/
private lemma exists_seq_continuous_tendsto_indicator_of_isOpen [CompactSpace M]
    [T2Space M] (hn0 : 0 < Module.finrank ℂ E) {U : Set M} (hU : IsOpen U)
    (_hU_ne : U ≠ Set.univ) :
    ∃ f : ℕ → C(M, ℝ), (∀ m x, 0 ≤ f m x) ∧ (∀ m x, f m x ≤ 1) ∧
      (∀ m x, x ∉ U → f m x = 0) ∧
      (∀ m x, ENNReal.ofReal (f m x) ≤ ENNReal.ofReal (f (m + 1) x)) ∧
      (∀ x, Tendsto (fun m ↦ ENNReal.ofReal (f m x)) atTop
        (𝓝 (U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x))) := by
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
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
    let z_out : E := A_atlas.chart i (A_atlas.center i) + ((A_atlas.r i + 1) / ‖v₀‖) • v₀
    refine ⟨z_out, fun hz ↦ ?_⟩
    have hdist : dist z_out (A_atlas.chart i (A_atlas.center i)) = A_atlas.r i + 1 := by
      have hr_nn : 0 ≤ A_atlas.r i + 1 := by linarith [A_atlas.r_pos i]
      simp [z_out, dist_eq_norm, norm_smul, hv₀, hr_nn]
    linarith [mem_ball.mp hz.1]
  classical
  let χ_i : Fin A_atlas.nCharts → ℕ → M → ℝ := fun i m x ↦
    if x ∈ (A_atlas.chart i).source then
      min 1 ((m : ℝ) * Metric.infDist (A_atlas.chart i x) (U_i i)ᶜ) * A_atlas.ρ i x
    else 0
  have hχ_cont : ∀ i m, Continuous (χ_i i m) := fun i m ↦ by
    rw [continuous_iff_continuousAt]
    intro x₀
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
      · exact tendsto_const_nhds.congr' (Eventually.of_forall fun m ↦ by
          dsimp only [χ_i]; split_ifs <;> simp [hρ0])
      · have hmem := A_atlas.ρ_supp i (subset_tsupport _ (Function.mem_support.mpr hρ0))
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

/-- **Monge–Ampère contact-set orthogonality**: if a sequence of Berman penalized solutions
`φ_k` (`β_k → ∞`) for a smooth obstacle `h` converges uniformly to `u : C(M, ℝ)` while their
Monge–Ampère measures converge weakly to `μ`, then `μ` assigns zero mass to the non-contact set
`{x : M | u x < h x}`. -/
theorem contactSet_orthogonality_of_tendsto_berman [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    (h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {β : ℕ → ℝ} (hβ_lim : Tendsto β atTop atTop)
    {φ : ℕ → C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : ∀ k, φ k ∈ σ.kahlerPotentials)
    (hMA : ∀ k, (σ.perturbedForm (φ k)).wedgePow n =
      SmoothForm.funSMulₗ (expContMDiffMap (β k • φ k - β k • h)) (σ.wedgePow n))
    {u : C(M, ℝ)}
    (hu_unif : ∀ δ : ℝ, 0 < δ → ∀ᶠ k in atTop, ∀ x : M, |φ k x - u x| ≤ δ)
    {μ : Measure M} [IsFiniteMeasure μ]
    (hweak : ∀ g : C(M, ℝ),
      Tendsto (fun k ↦ ∫ x, g x
          ∂((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure)
        atTop (𝓝 (∫ x, g x ∂μ))) :
    μ {x : M | u x < h x} = 0 := by
  let U : ℕ → Set M := fun m ↦ {x : M | u x < h x - 1 / ((m : ℝ) + 1)}
  have hU_eq : {x : M | u x < h x} = ⋃ m : ℕ, U m := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion, U]
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  rw [hU_eq]
  refine measure_iUnion_null fun m ↦ ?_
  have hUm_open : IsOpen (U m) :=
    isOpen_lt u.continuous (h.contMDiff.continuous.sub continuous_const)
  let ε : ℝ := 1 / ((m : ℝ) + 1)
  have hε_pos : 0 < ε := by positivity
  by_cases hUm_univ : U m = Set.univ
  · have hφ_sub : ∀ᶠ k in atTop, ∀ x : M, φ k x ≤ h x - ε / 2 := by
      filter_upwards [hu_unif (ε / 2) (half_pos hε_pos)] with k hk x
      have hxU : x ∈ U m := hUm_univ ▸ Set.mem_univ x
      have hxu : u x < h x - ε := Set.mem_ofPred.mp hxU
      have hfx : φ k x - u x ≤ ε / 2 := (abs_le.mp (hk x)).2
      linarith
    have hvol_le : ∀ᶠ k in atTop,
        ((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure Set.univ ≤
          ((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure
            {x : M | φ k x ≤ h x - ε / 2} := by
      filter_upwards [hφ_sub] with k hk
      refine measure_mono fun x _ ↦ Set.mem_ofPred.mpr (hk x)
    have htend0 : Tendsto (fun k ↦
        ((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure Set.univ)
        atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_bermanPenalizedSol_sublevel_measure_zero hσ hn h hβ_lim hφ hMA (half_pos hε_pos))
        (Eventually.of_forall fun _ ↦ bot_le) hvol_le
    have hconst : ∀ k, ((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure
        Set.univ = hσ.kahlerVolMeasure Set.univ := fun k ↦
      hσ.kahlerVolMeasure_perturbed_univ hn hn0 (hφ k)
    simp_rw [hconst] at htend0
    have h0 : hσ.kahlerVolMeasure Set.univ = 0 := by
      have hc : Tendsto (fun _ : ℕ ↦ hσ.kahlerVolMeasure Set.univ) atTop
          (𝓝 (hσ.kahlerVolMeasure Set.univ)) := tendsto_const_nhds
      exact tendsto_nhds_unique hc htend0
    have hμ0 : ∫ x, (1 : C(M, ℝ)) x ∂μ = 0 := by
      have hw1 := hweak 1
      have hzero : ∀ k, ∫ x, (1 : C(M, ℝ)) x
          ∂((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure = 0 := fun k ↦ by
        simp [integral_const, Measure.real, hconst k, h0]
      have hzero' : (fun k ↦ ∫ x, (1 : C(M, ℝ)) x
          ∂((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure) =
          fun _ ↦ 0 := funext hzero
      rw [hzero'] at hw1
      exact (tendsto_nhds_unique tendsto_const_nhds hw1).symm
    have hμ_univ : μ Set.univ = 0 := by
      simp only [ContinuousMap.coe_one, Pi.one_apply, integral_const, Measure.real,
        smul_eq_mul, mul_one] at hμ0
      exact (ENNReal.toReal_eq_zero_iff _).mp hμ0 |>.resolve_right (measure_ne_top μ _)
    rw [hUm_univ]
    exact hμ_univ
  · obtain ⟨f, hf_nn, hf_le1, hf_zero, hf_mono, hf_lim⟩ :=
      exists_seq_continuous_tendsto_indicator_of_isOpen (hn ▸ hn0) hUm_open hUm_univ
    have hf_int_eq0 : ∀ j : ℕ, ∫ x, f j x ∂μ = 0 := fun j ↦ by
      have hweak_j := hweak (f j)
      have hbound_j : Tendsto (fun k ↦ ∫ x, f j x
          ∂((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure) atTop (𝓝 0) := by
        have hle_meas : ∀ᶠ k in atTop,
            ∫ x, f j x ∂((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure ≤
              (((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure
                {x : M | φ k x ≤ h x - ε / 2}).toReal := by
          filter_upwards [hu_unif (ε / 2) (half_pos hε_pos)] with k hk
          let μk := ((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure
          have _ : IsFiniteMeasure μk :=
            ((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).isFiniteMeasure_kahlerVolMeasure
          let S_k : Set M := {x : M | φ k x ≤ h x - ε / 2}
          have hS_k : MeasurableSet S_k :=
            (isClosed_le (φ k).contMDiff.continuous
              (h.contMDiff.continuous.sub continuous_const)).measurableSet
          have hpt : ∀ x, f j x ≤ S_k.indicator (fun _ ↦ (1 : ℝ)) x := fun x ↦ by
            by_cases hxU : x ∈ U m
            · have hxS : x ∈ S_k := Set.mem_ofPred.mpr (by
                have hxu : u x < h x - ε := Set.mem_ofPred.mp hxU
                have hfx : φ k x - u x ≤ ε / 2 := (abs_le.mp (hk x)).2
                linarith)
              rw [Set.indicator_of_mem hxS]
              exact hf_le1 j x
            · rw [hf_zero j x hxU]
              exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x
          calc ∫ x, f j x ∂μk
              ≤ ∫ x, S_k.indicator (fun _ ↦ (1 : ℝ)) x ∂μk :=
                integral_mono ((f j).continuous.integrable_of_hasCompactSupport
                  (HasCompactSupport.of_compactSpace _))
                  ((integrable_indicator_iff hS_k).mpr (integrableOn_const (by simp))) hpt
            _ = (μk S_k).toReal := by
                rw [integral_indicator hS_k, setIntegral_const, smul_eq_mul, mul_one]; rfl
        have h0_rhs : Tendsto (fun k ↦
            (((hσ.isKahler_perturbedForm_iff (φ k)).mpr (hφ k)).kahlerVolMeasure
              {x : M | φ k x ≤ h x - ε / 2}).toReal) atTop (𝓝 0) :=
          (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
            (tendsto_bermanPenalizedSol_sublevel_measure_zero hσ hn h hβ_lim hφ hMA
              (half_pos hε_pos))
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0_rhs
          (Eventually.of_forall fun k ↦ integral_nonneg (hf_nn j)) hle_meas
      exact tendsto_nhds_unique hweak_j hbound_j
    have hl := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone (μ := μ)
      (fun j ↦ (ENNReal.continuous_ofReal.comp (f j).continuous).measurable.aemeasurable)
      (ae_of_all _ fun x j₁ j₂ hj ↦ monotone_nat_of_le_succ (fun k ↦ hf_mono k x) hj)
      (ae_of_all _ hf_lim)
    have h0_seq : ∀ j, ∫⁻ x, ENNReal.ofReal (f j x) ∂μ = 0 := fun j ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((f j).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (ae_of_all _ (hf_nn j)), hf_int_eq0 j, ENNReal.ofReal_zero]
    have h0_seq' : (fun j ↦ ∫⁻ x, (ENNReal.ofReal ∘ ⇑(f j)) x ∂μ) = fun _ ↦ 0 :=
      funext h0_seq
    rw [h0_seq'] at hl
    have h_ind_Um : (∫⁻ x, (U m).indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ) = μ (U m) := by
      change (∫⁻ x, (U m).indicator (1 : M → ℝ≥0∞) x ∂μ) = _
      exact lintegral_indicator_one hUm_open.measurableSet
    rw [h_ind_Um] at hl
    exact tendsto_nhds_unique hl tendsto_const_nhds

end ContactSetOrthogonality

/-! ### 2. Global Bedford–Taylor Capacity API, CLN, and Comparison Principle -/

section ComparisonAndCLN

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M] [MeasurableSpace M]
  {σ : SmoothTwoForm 𝓘(ℝ, E) M}

/-- The background Kähler measure is bounded above by `bedfordTaylorCap`. -/
theorem kahlerMeasure_le_bedfordTaylorCap [BorelSpace M] [CompactSpace M]
    (hσ : σ.IsKahler E) (S : Set M) :
    (kahlerMeasure hσ) S ≤ bedfordTaylorCap hσ S := by
  rw [bedfordTaylorCap_def]
  exact le_iSup_of_le 0 <| le_iSup_of_le (kahlerMeasure hσ) <|
    le_iSup_of_le (isFullMassMASolution_zero hσ) <|
      le_iSup_of_le (fun _ ↦ ⟨by norm_num, le_rfl⟩) le_rfl

/-- `bedfordTaylorCap hσ S` is bounded above by total Kähler volume. -/
theorem bedfordTaylorCap_le_univ [CompactSpace M]
    (hσ : σ.IsKahler E) (S : Set M) :
    bedfordTaylorCap hσ S ≤ (kahlerMeasure hσ) Set.univ := by
  rw [bedfordTaylorCap_def]
  refine iSup_le fun _ ↦ iSup_le fun μ ↦ iSup_le fun hsol ↦ iSup_le fun _ ↦ ?_
  exact (measure_mono (Set.subset_univ S)).trans hsol.2.2.1.le

/-- `bedfordTaylorCap hσ Set.univ = (kahlerMeasure hσ) Set.univ`. -/
@[simp, grind =]
theorem bedfordTaylorCap_univ [BorelSpace M] [CompactSpace M] (hσ : σ.IsKahler E) :
    bedfordTaylorCap hσ Set.univ = (kahlerMeasure hσ) Set.univ :=
  le_antisymm (bedfordTaylorCap_le_univ hσ Set.univ) (kahlerMeasure_le_bedfordTaylorCap hσ Set.univ)

/-- Every measurable `σ`-pluripolar set has zero global Bedford–Taylor capacity. -/
theorem bedfordTaylorCap_eq_zero_of_isPluripolar [LindelofSpace M] (hσ : σ.IsKahler E)
    {P : Set M} (hPm : MeasurableSet P) (hP : IsPluripolar hσ P) :
    bedfordTaylorCap hσ P = 0 := by
  refine le_antisymm ?_ bot_le
  rw [bedfordTaylorCap_def]
  exact iSup_le fun _ ↦ iSup_le fun μ ↦ iSup_le fun hsol ↦ iSup_le fun _ ↦
    (hsol.2.1 P hPm hP).le

omit [MeasurableSpace M] in
private theorem integralTopForm_sub_smooth' [CompactSpace M] {k : ℕ}
    (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin k))
    (α β : SmoothForm 𝓘(ℝ, E) M ℝ k) :
    integralTopForm o (α - β).1 = integralTopForm o α.1 - integralTopForm o β.1 := by
  have h : α.1 = β.1 + (α - β).1 := by rw [Submodule.coe_sub, add_sub_cancel]
  have hadd := integralTopForm_add_of_compactSpace o (β.isSmoothForm.of_le bot_le)
    ((α - β).isSmoothForm.of_le bot_le)
  rw [← h] at hadd; linarith

omit [MeasurableSpace M] in
private theorem integralTopForm_sum_smooth' [CompactSpace M] {k : ℕ}
    {ι : Type*} (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin k))
    (s : Finset ι) (f : ι → SmoothForm 𝓘(ℝ, E) M ℝ k) :
    integralTopForm o (∑ i ∈ s, f i).1 = ∑ i ∈ s, integralTopForm o (f i).1 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, Submodule.coe_zero]
    have h0 : (0 : RoughForm 𝓘(ℝ, E) M ℝ k) = (0 : ℝ) • 0 := by simp
    conv_lhs => rw [h0]
    rw [integralTopForm_smul, zero_mul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Submodule.coe_add,
      integralTopForm_add_of_compactSpace o ((f a).isSmoothForm.of_le bot_le)
        ((∑ i ∈ s, f i).isSmoothForm.of_le bot_le), ih]

omit [FiniteDimensional ℂ E] [MeasurableSpace M] in
private theorem wedgeProd_update_eq_cast_wedge' {m : ℕ}
    (τ : Fin (m + 1) → SmoothTwoForm 𝓘(ℝ, E) M) (k : Fin (m + 1))
    (δ : SmoothTwoForm 𝓘(ℝ, E) M) :
    SmoothTwoForm.wedgeProd (Function.update τ k δ) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) (by omega : 2 + 2 * m = 2 * (m + 1))
        (SmoothForm.wedge δ
          (SmoothTwoForm.wedgeProd (fun j : Fin m ↦ τ (Equiv.swap 0 k j.succ)))) := by
  rw [← SmoothTwoForm.wedgeProd_comp_perm (Function.update τ k δ) (Equiv.swap 0 k)]
  have hcomp : Function.update τ k δ ∘ Equiv.swap 0 k =
      Fin.cons δ (fun j : Fin m ↦ τ (Equiv.swap 0 k j.succ)) := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [Function.comp_apply, Equiv.swap_apply_left, Function.update_self, Fin.cons_zero]
    · intro j
      have hne : Equiv.swap (0 : Fin (m + 1)) k j.succ ≠ k := by
        intro h
        exact Fin.succ_ne_zero j ((Equiv.swap (0 : Fin (m + 1)) k).injective
          (by rw [h, Equiv.swap_apply_left]))
      simp only [Function.comp_apply, Function.update_of_ne hne, Fin.cons_succ]
  rw [hcomp, SmoothTwoForm.wedgeProd_cons]

omit [FiniteDimensional ℂ E] [MeasurableSpace M] in
private theorem wedgeProd_sub_eq_sum' {m : ℕ}
    (τ₁ τ₂ : Fin (m + 1) → SmoothTwoForm 𝓘(ℝ, E) M) :
    SmoothTwoForm.wedgeProd τ₁ - SmoothTwoForm.wedgeProd τ₂ =
      ∑ k : Fin (m + 1),
        SmoothTwoForm.wedgeProd
          (Function.update
            (fun j : Fin (m + 1) ↦ if j.val < k.val then τ₁ j else τ₂ j)
            k (τ₁ k - τ₂ k)) := by
  let A : ℕ → Fin (m + 1) → SmoothTwoForm 𝓘(ℝ, E) M :=
    fun r j ↦ if j.val < r then τ₁ j else τ₂ j
  have hA0 : A 0 = τ₂ := by ext j; simp [A]
  have hAn : A (m + 1) = τ₁ := by ext j; simp [A, j.isLt]
  have hstep : ∀ k : Fin (m + 1),
      SmoothTwoForm.wedgeProd (A (k.val + 1)) - SmoothTwoForm.wedgeProd (A k.val) =
        SmoothTwoForm.wedgeProd (Function.update (A k.val) k (τ₁ k - τ₂ k)) := by
    intro k
    have h1 : A (k.val + 1) = Function.update (A k.val) k (τ₂ k + (τ₁ k - τ₂ k)) := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [A]
      · rw [Function.update_of_ne hjk]
        have hval : j.val ≠ k.val := fun h ↦ hjk (Fin.ext h)
        dsimp only [A]; simp [show j.val < k.val + 1 ↔ j.val < k.val by omega]
    have h0 : A k.val = Function.update (A k.val) k (τ₂ k) := by
      ext j
      by_cases hjk : j = k
      · subst hjk; simp [A]
      · rw [Function.update_of_ne hjk]
    conv_lhs => rw [h1, SmoothTwoForm.wedgeProd_update_add, ← h0]
    abel
  have htele : ∀ r : ℕ, r ≤ m + 1 →
      SmoothTwoForm.wedgeProd (A r) - SmoothTwoForm.wedgeProd (A 0) =
        ∑ k ∈ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < r),
          (SmoothTwoForm.wedgeProd (A (k.val + 1)) - SmoothTwoForm.wedgeProd (A k.val)) := by
    intro r; induction r with
    | zero => intro _; simp
    | succ r ih =>
      intro hr
      let kr : Fin (m + 1) := ⟨r, hr⟩
      have hfilt : Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < r + 1) =
          insert kr (Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < r)) := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, kr]; omega
      have hnotmem : kr ∉ Finset.univ.filter (fun k : Fin (m + 1) ↦ k.val < r) := by simp [kr]
      rw [hfilt, Finset.sum_insert hnotmem, ← ih (Nat.le_of_succ_le hr)]
      change SmoothTwoForm.wedgeProd (A (r + 1)) - SmoothTwoForm.wedgeProd (A 0) =
        (SmoothTwoForm.wedgeProd (A (r + 1)) - SmoothTwoForm.wedgeProd (A r)) +
          (SmoothTwoForm.wedgeProd (A r) - SmoothTwoForm.wedgeProd (A 0))
      abel
  have hfull := htele (m + 1) le_rfl
  rw [hAn, hA0, Finset.filter_true_of_mem (fun k _ ↦ k.isLt)] at hfull
  rw [hfull]
  exact Finset.sum_congr rfl fun k _ ↦ hstep k

omit [FiniteDimensional ℂ E] [MeasurableSpace M] in
private theorem wedgeProd_sub_mem_exactForms' {m : ℕ}
    {τ₁ τ₂ : Fin (m + 1) → SmoothTwoForm 𝓘(ℝ, E) M}
    (h₁ : ∀ i, (τ₁ i).IsClosed) (h₂ : ∀ i, (τ₂ i).IsClosed)
    (hex : ∀ i, τ₁ i - τ₂ i ∈ exactForms 𝓘(ℝ, E) M 2) :
    SmoothTwoForm.wedgeProd τ₁ - SmoothTwoForm.wedgeProd τ₂ ∈
      exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
  rw [wedgeProd_sub_eq_sum']
  refine Submodule.sum_mem _ fun k _ ↦ ?_
  rw [wedgeProd_update_eq_cast_wedge']
  refine cast_mem_exactForms (by omega : 2 + 2 * m = 2 * (m + 1)) ?_
  refine SmoothForm.wedge_mem_exactForms_of_left_mem (hex k) ?_
  rw [mem_closedForms]
  exact (SmoothTwoForm.wedgeProd _).isClosed_def.mp <|
    SmoothTwoForm.wedgeProd_isClosed fun j ↦ by split_ifs <;> [exact h₁ _; exact h₂ _]

omit [FiniteDimensional ℂ E] [MeasurableSpace M] in
private theorem funSMulₗ_cast_wedge' {a b c : ℕ} (h : a + b = c)
    (u : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (α : SmoothForm 𝓘(ℝ, E) M ℝ a) (β : SmoothForm 𝓘(ℝ, E) M ℝ b) :
    SmoothForm.funSMulₗ u (LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h
        (SmoothForm.wedge α β)) =
      LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ) h
        (SmoothForm.wedge (SmoothForm.funSMulₗ u α) β) := by
  subst h
  ext x v
  change (SmoothForm.funSMulₗ u (SmoothForm.wedge α β)).1 x v =
    (SmoothForm.wedge (SmoothForm.funSMulₗ u α) β).1 x v
  simp only [SmoothForm.coe_funSMulₗ, SmoothForm.coe_wedge, ContinuousAlternatingMap.smul_apply,
    RoughForm.wedge_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  simp only [Units.smul_def, zsmul_eq_mul]
  ring

omit [MeasurableSpace M] in
private theorem integralTopForm_le_of_pointwise' [CompactSpace M]
    {k : ℕ} [NeZero k] (o : Manifold.Orientation 𝓘(ℝ, E) M (Fin k))
    {α β : SmoothForm 𝓘(ℝ, E) M ℝ k}
    (hle : ∀ x (c : Module.Basis (Fin k) ℝ (TangentSpace 𝓘(ℝ, E) x)),
      c.orientation = o.orientationAt x → α.1 x c ≤ β.1 x c) :
    integralTopForm o α.1 ≤ integralTopForm o β.1 := by
  have hnn : 0 ≤ integralTopForm o (β - α).1 := by
    refine integralTopForm_nonneg o fun x c hc ↦ ?_
    change 0 ≤ β.1 x c - α.1 x c
    linarith [hle x c hc]
  rw [integralTopForm_sub_smooth'] at hnn
  linarith

/-- **Chern–Levine–Nirenberg potential-integral inequality**: for smooth Kähler potentials
`φ, ψ ∈ σ.kahlerPotentials` with `-M₀ ≤ ψ ≤ 0` (`M₀ ≥ 0`),
`∫ (-φ) dμ_ψ ≤ ∫ (-φ) dμ_σ + n * M₀ * Vol(M, σ)`. -/
theorem chernLevineNirenberg_integral_neg_le [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) (hψ : ψ ∈ σ.kahlerPotentials)
    {M₀ : ℝ} (_hM₀ : 0 ≤ M₀) (hψ_bdd : ∀ x, -M₀ ≤ ψ x ∧ ψ x ≤ 0) :
    ∫ x, (-φ x) ∂((hσ.isKahler_perturbedForm_iff ψ).mpr hψ).kahlerVolMeasure ≤
      ∫ x, (-φ x) ∂(kahlerMeasure hσ) +
        (n : ℝ) * M₀ * ((kahlerMeasure hσ) Set.univ).toReal := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn0
  have _ : NeZero (2 * (m + 1)) := ⟨by omega⟩
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  set ωφ := σ.perturbedForm φ
  set ωψ := σ.perturbedForm ψ
  have hωφ : ωφ.IsKahler E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  have hωψ : ωψ.IsKahler E := (hσ.isKahler_perturbedForm_iff ψ).mpr hψ
  have hint_ψ : ∫ x, (-φ x) ∂hωψ.kahlerVolMeasure =
      (((m + 1).factorial : ℝ)⁻¹) *
        integralTopForm o (SmoothForm.funSMulₗ (-φ) (ωψ.wedgePow (m + 1))).1 := by
    rw [hωψ.integral_kahlerVolMeasure_eq_integralTopForm hn hn0 (f := fun x ↦ -φ x)
      φ.contMDiff.continuous.neg]
    have hfun : (fun x ↦ (-φ x) • (ωψ.volumeForm (m + 1)).1 x) =
        (((m + 1).factorial : ℝ)⁻¹) • (SmoothForm.funSMulₗ (-φ) (ωψ.wedgePow (m + 1))).1 := by
      funext x
      rw [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.coe_funSMulₗ]
      dsimp only; rw [SmoothForm.wedgePow_apply, smul_comm]; rfl
    rw [hfun, integralTopForm_smul]
  have hint_σ : ∫ x, (-φ x) ∂(kahlerMeasure hσ) =
      (((m + 1).factorial : ℝ)⁻¹) *
        integralTopForm o (SmoothForm.funSMulₗ (-φ) (σ.wedgePow (m + 1))).1 := by
    change ∫ x, (-φ x) ∂hσ.kahlerVolMeasure = _
    rw [hσ.integral_kahlerVolMeasure_eq_integralTopForm hn hn0 (f := fun x ↦ -φ x)
      φ.contMDiff.continuous.neg]
    have hfun : (fun x ↦ (-φ x) • (σ.volumeForm (m + 1)).1 x) =
        (((m + 1).factorial : ℝ)⁻¹) • (SmoothForm.funSMulₗ (-φ) (σ.wedgePow (m + 1))).1 := by
      funext x
      rw [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.coe_funSMulₗ]
      dsimp only; rw [SmoothForm.wedgePow_apply, smul_comm]; rfl
    rw [hfun, integralTopForm_smul]
  have hvol_σ : ((kahlerMeasure hσ) Set.univ).toReal =
      (((m + 1).factorial : ℝ)⁻¹) * integralTopForm o (σ.wedgePow (m + 1)).1 := by
    have h1 := hσ.integral_kahlerVolMeasure_eq_integralTopForm hn hn0
      (f := fun _ ↦ (1 : ℝ)) continuous_const
    simp only [integral_const, Measure.real, smul_eq_mul, mul_one, one_smul] at h1
    have hfun : (σ.volumeForm (m + 1)).1 =
        (((m + 1).factorial : ℝ)⁻¹) • (σ.wedgePow (m + 1)).1 := by
      funext x; rw [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.wedgePow_apply]
    change (hσ.kahlerVolMeasure Set.univ).toReal = _
    rw [h1, hfun, integralTopForm_smul]
  suffices hmain :
      integralTopForm o (SmoothForm.funSMulₗ (-φ) (ωψ.wedgePow (m + 1) - σ.wedgePow (m + 1))).1 ≤
        ((m + 1 : ℕ) : ℝ) * M₀ * integralTopForm o (σ.wedgePow (m + 1)).1 by
    have hfac_pos : (0 : ℝ) < (((m + 1).factorial : ℝ)⁻¹) := by positivity
    have hsub : ∫ x, (-φ x) ∂hωψ.kahlerVolMeasure - ∫ x, (-φ x) ∂(kahlerMeasure hσ) =
        (((m + 1).factorial : ℝ)⁻¹) *
          integralTopForm o (SmoothForm.funSMulₗ (-φ)
            (ωψ.wedgePow (m + 1) - σ.wedgePow (m + 1))).1 := by
      rw [hint_ψ, hint_σ, ← mul_sub, map_sub, integralTopForm_sub_smooth']
    have hmul : (((m + 1).factorial : ℝ)⁻¹) *
        integralTopForm o (SmoothForm.funSMulₗ (-φ)
          (ωψ.wedgePow (m + 1) - σ.wedgePow (m + 1))).1 ≤
        ((m + 1 : ℕ) : ℝ) * M₀ * ((kahlerMeasure hσ) Set.univ).toReal := by
      rw [hvol_σ]
      calc (((m + 1).factorial : ℝ)⁻¹) *
            integralTopForm o (SmoothForm.funSMulₗ (-φ)
              (ωψ.wedgePow (m + 1) - σ.wedgePow (m + 1))).1
          ≤ (((m + 1).factorial : ℝ)⁻¹) *
              (((m + 1 : ℕ) : ℝ) * M₀ * integralTopForm o (σ.wedgePow (m + 1)).1) :=
            mul_le_mul_of_nonneg_left hmain hfac_pos.le
        _ = ((m + 1 : ℕ) : ℝ) * M₀ *
              ((((m + 1).factorial : ℝ)⁻¹) * integralTopForm o (σ.wedgePow (m + 1)).1) := by ring
    linarith
  conv_lhs => rw [← SmoothTwoForm.wedgeProd_const ωψ (m + 1),
    ← SmoothTwoForm.wedgeProd_const σ (m + 1), wedgeProd_sub_eq_sum', map_sum,
    integralTopForm_sum_smooth']
  have hsum_bound : ∀ k : Fin (m + 1),
      integralTopForm o
        (SmoothForm.funSMulₗ (-φ)
          (SmoothTwoForm.wedgeProd
            (Function.update
              (fun j : Fin (m + 1) ↦ if j.val < k.val then ωψ else σ)
              k (ωψ - σ)))).1 ≤
        M₀ * integralTopForm o (σ.wedgePow (m + 1)).1 := by
    intro k
    let Bk : Fin m → SmoothTwoForm 𝓘(ℝ, E) M :=
      fun j ↦ if (Equiv.swap (0 : Fin (m + 1)) k j.succ).val < k.val then ωψ else σ
    have hBk_kahler : ∀ j, (Bk j).IsKahler E := fun j ↦ by
      dsimp only [Bk]; split_ifs <;> assumption
    have hBk_closed : (SmoothTwoForm.wedgeProd Bk).IsClosed :=
      SmoothTwoForm.wedgeProd_isClosed fun j ↦ (hBk_kahler j).isClosed
    have hBk_type : (SmoothForm.mapCoeff Complex.ofRealCLM (SmoothTwoForm.wedgeProd Bk)).IsOfType
        (SmoothAlmostComplexStructure.ofComplexManifold E M) m m :=
      SmoothTwoForm.wedgeProd_isOfType fun j ↦ (hBk_kahler j).invariant
    have hωψ_sub : ωψ - σ = realIDelDelBar E ψ := SmoothTwoForm.perturbedForm_sub_self σ ψ
    have hωφ_sub : ωφ - σ = realIDelDelBar E φ := SmoothTwoForm.perturbedForm_sub_self σ φ
    rw [wedgeProd_update_eq_cast_wedge', hωψ_sub, funSMulₗ_cast_wedge']
    rw [integralTopForm_funSMul_realIDelDelBar_wedge_eq_succ hn (-φ) ψ hBk_closed hBk_type]
    have hswap_neg : SmoothForm.funSMulₗ ψ (realIDelDelBar E (-φ)) =
        SmoothForm.funSMulₗ (-ψ) (ωφ - σ) := by
      rw [hωφ_sub, map_neg, map_neg]
      ext x v
      simp only [Submodule.coe_neg, Pi.neg_apply, ContinuousAlternatingMap.neg_apply,
        SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, ContMDiffMap.coe_neg,
        smul_eq_mul]
      ring
    rw [hswap_neg]
    set η₁ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) := SmoothTwoForm.wedgeProd (Fin.cons ωφ Bk)
    set η₂ : SmoothForm 𝓘(ℝ, E) M ℝ (2 * (m + 1)) := SmoothTwoForm.wedgeProd (Fin.cons σ Bk)
    have hexpand : LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
        (by omega : 2 + 2 * m = 2 * (m + 1))
        (SmoothForm.wedge (SmoothForm.funSMulₗ (-ψ) (ωφ - σ)) (SmoothTwoForm.wedgeProd Bk)) =
        SmoothForm.funSMulₗ (-ψ) η₁ - SmoothForm.funSMulₗ (-ψ) η₂ := by
      rw [← funSMulₗ_cast_wedge', ← map_sub, LinearMap.map_sub₂, map_sub]
      congr 1
      rw [show η₁ = _ from SmoothTwoForm.wedgeProd_cons ωφ Bk,
        show η₂ = _ from SmoothTwoForm.wedgeProd_cons σ Bk]
    rw [hexpand]
    have hle_η₁ : integralTopForm o (SmoothForm.funSMulₗ (-ψ) η₁ - SmoothForm.funSMulₗ (-ψ) η₂).1 ≤
        integralTopForm o (M₀ • η₁).1 := by
      refine integralTopForm_le_of_pointwise' o fun x c hc ↦ ?_
      have hη₁_nn : 0 ≤ η₁.1 x c := wedgeProd_apply_nonneg_of_isNonneg hσ hn (Fin.cons ωφ Bk)
        (Fin.cases hωφ.isNonneg fun j ↦ (hBk_kahler j).isNonneg) x c hc
      have hη₂_nn : 0 ≤ η₂.1 x c := wedgeProd_apply_nonneg_of_isNonneg hσ hn (Fin.cons σ Bk)
        (Fin.cases hσ.isNonneg fun j ↦ (hBk_kahler j).isNonneg) x c hc
      have hψ_nn : 0 ≤ -ψ x := neg_nonneg.mpr (hψ_bdd x).2
      have hψ_leM : -ψ x ≤ M₀ := by linarith [(hψ_bdd x).1]
      simp only [Submodule.coe_sub, Pi.sub_apply, ContinuousAlternatingMap.sub_apply,
        SmoothForm.coe_funSMulₗ, ContinuousAlternatingMap.smul_apply, ContMDiffMap.coe_neg,
        Pi.neg_apply, Submodule.coe_smul, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
        smul_eq_mul]
      nlinarith
    have hη₁_eq : integralTopForm o η₁.1 = integralTopForm o (σ.wedgePow (m + 1)).1 := by
      have hex : η₁ - SmoothTwoForm.wedgeProd (fun _ : Fin (m + 1) ↦ σ) ∈
          exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
        refine wedgeProd_sub_mem_exactForms'
          (Fin.cases hωφ.isClosed fun j ↦ (hBk_kahler j).isClosed)
          (fun _ ↦ hσ.isClosed)
          (Fin.cases (σ.perturbedForm_sub_mem_exactForms φ) fun j ↦ ?_)
        simp only [Fin.cons_succ]
        dsimp only [Bk]; split_ifs
        · exact σ.perturbedForm_sub_mem_exactForms ψ
        · rw [sub_self]; exact Submodule.zero_mem _
      have hzero := TauCeti.integralTopForm_eq_zero_of_mem_exactForms (by omega) o hex
      rw [integralTopForm_sub_smooth', SmoothTwoForm.wedgeProd_const] at hzero
      linarith
    have hsmul_eq : integralTopForm o (M₀ • η₁).1 = M₀ * integralTopForm o η₁.1 := by
      change integralTopForm o (M₀ • η₁.1) = _
      exact integralTopForm_smul o M₀ η₁.1
    rw [hsmul_eq, hη₁_eq] at hle_η₁
    exact hle_η₁
  calc ∑ k : Fin (m + 1), integralTopForm o
        (SmoothForm.funSMulₗ (-φ)
          (SmoothTwoForm.wedgeProd
            (Function.update
              (fun j : Fin (m + 1) ↦ if j.val < k.val then ωψ else σ)
              k (ωψ - σ)))).1
      ≤ ∑ _k : Fin (m + 1), M₀ * integralTopForm o (σ.wedgePow (m + 1)).1 :=
        Finset.sum_le_sum fun k _ ↦ hsum_bound k
    _ = ((m + 1 : ℕ) : ℝ) * M₀ * integralTopForm o (σ.wedgePow (m + 1)).1 := by
        simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-- **Smooth Bedford–Taylor comparison principle**: for any two smooth Kähler potentials
`φ, ψ ∈ σ.kahlerPotentials`, `μ_ψ({φ < ψ}) ≤ μ_φ({φ < ψ})`. -/
theorem bedfordTaylor_comparison_smooth [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {φ ψ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    (hφ : φ ∈ σ.kahlerPotentials) (hψ : ψ ∈ σ.kahlerPotentials) :
    ((hσ.isKahler_perturbedForm_iff ψ).mpr hψ).kahlerVolMeasure {x : M | φ x < ψ x} ≤
      ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure {x : M | φ x < ψ x} := by
  have : FiniteDimensional ℝ E := FiniteDimensional.trans ℝ ℂ E
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn0
  have _ : NeZero (2 * (m + 1)) := ⟨by omega⟩
  set o := (complexManifoldOrientation E M).reindex (finCongr (congrArg (2 * ·) hn))
  set ωφ := σ.perturbedForm φ
  set ωψ := σ.perturbedForm ψ
  have hωφ : ωφ.IsKahler E := (hσ.isKahler_perturbedForm_iff φ).mpr hφ
  have hωψ : ωψ.IsKahler E := (hσ.isKahler_perturbedForm_iff ψ).mpr hψ
  let w : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ψ - φ
  have hstep_smooth (k : ℕ) :
      let γ : ℝ → ℝ := fun t ↦ Real.smoothTransition (((k : ℝ) + 1) * t)
      let g : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
        ⟨fun x ↦ γ (w x),
          (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)).contMDiff.comp
            w.contMDiff⟩
      ∫ x, g x ∂hωψ.kahlerVolMeasure ≤ ∫ x, g x ∂hωφ.kahlerVolMeasure := by
    intro γ g
    have hγ_cd : ContDiff ℝ ∞ γ :=
      Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)
    let dg : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨fun x ↦ deriv γ (w x),
        ((by simpa using hγ_cd.iterate_deriv 1 : ContDiff ℝ ∞ (deriv γ)).contMDiff).comp
          w.contMDiff⟩
    have hdg_nn : ∀ x : M, 0 ≤ dg x := fun x ↦ by
      dsimp only [dg]
      exact Real.smoothTransition.monotone.comp (monotone_id.const_mul (by positivity :
        (0 : ℝ) ≤ (k : ℝ) + 1)) |>.deriv_nonneg
    have hint_ψ : ∫ x, g x ∂hωψ.kahlerVolMeasure =
        (((m + 1).factorial : ℝ)⁻¹) *
          integralTopForm o (SmoothForm.funSMulₗ g (ωψ.wedgePow (m + 1))).1 := by
      rw [hωψ.integral_kahlerVolMeasure_eq_integralTopForm hn hn0 g.contMDiff.continuous]
      have hfun : (fun x ↦ g x • (ωψ.volumeForm (m + 1)).1 x) =
          (((m + 1).factorial : ℝ)⁻¹) • (SmoothForm.funSMulₗ g (ωψ.wedgePow (m + 1))).1 := by
        funext x; rw [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.coe_funSMulₗ]
        dsimp only; rw [SmoothForm.wedgePow_apply, smul_comm]
      rw [hfun, integralTopForm_smul]
    have hint_φ : ∫ x, g x ∂hωφ.kahlerVolMeasure =
        (((m + 1).factorial : ℝ)⁻¹) *
          integralTopForm o (SmoothForm.funSMulₗ g (ωφ.wedgePow (m + 1))).1 := by
      rw [hωφ.integral_kahlerVolMeasure_eq_integralTopForm hn hn0 g.contMDiff.continuous]
      have hfun : (fun x ↦ g x • (ωφ.volumeForm (m + 1)).1 x) =
          (((m + 1).factorial : ℝ)⁻¹) • (SmoothForm.funSMulₗ g (ωφ.wedgePow (m + 1))).1 := by
        funext x; rw [SmoothTwoForm.volumeForm_apply, Pi.smul_apply, SmoothForm.coe_funSMulₗ]
        dsimp only; rw [SmoothForm.wedgePow_apply, smul_comm]
      rw [hfun, integralTopForm_smul]
    suffices hdiff :
        integralTopForm o (SmoothForm.funSMulₗ g (ωψ.wedgePow (m + 1) - ωφ.wedgePow (m + 1))).1 ≤
          0 by
      have hfac_pos : (0 : ℝ) < (((m + 1).factorial : ℝ)⁻¹) := by positivity
      have hsub : ∫ x, g x ∂hωψ.kahlerVolMeasure - ∫ x, g x ∂hωφ.kahlerVolMeasure =
          (((m + 1).factorial : ℝ)⁻¹) *
            integralTopForm o (SmoothForm.funSMulₗ g
              (ωψ.wedgePow (m + 1) - ωφ.wedgePow (m + 1))).1 := by
        rw [hint_ψ, hint_φ, ← mul_sub, map_sub, integralTopForm_sub_smooth']
      have hle0 : ∫ x, g x ∂hωψ.kahlerVolMeasure - ∫ x, g x ∂hωφ.kahlerVolMeasure ≤ 0 := by
        rw [hsub]; exact mul_nonpos_of_nonneg_of_nonpos hfac_pos.le hdiff
      linarith
    conv_lhs => rw [← SmoothTwoForm.wedgeProd_const ωψ (m + 1),
      ← SmoothTwoForm.wedgeProd_const ωφ (m + 1), wedgeProd_sub_eq_sum', map_sum,
      integralTopForm_sum_smooth']
    refine Finset.sum_nonpos fun j _ ↦ ?_
    let Bj : Fin m → SmoothTwoForm 𝓘(ℝ, E) M :=
      fun l ↦ if (Equiv.swap (0 : Fin (m + 1)) j l.succ).val < j.val then ωψ else ωφ
    have hBj_kahler : ∀ l, (Bj l).IsKahler E := fun l ↦ by
      dsimp only [Bj]; split_ifs <;> assumption
    have hBj_closed : (SmoothTwoForm.wedgeProd Bj).IsClosed :=
      SmoothTwoForm.wedgeProd_isClosed fun l ↦ (hBj_kahler l).isClosed
    have hω_sub : ωψ - ωφ = realIDelDelBar E w := by
      have h1 : ωψ - ωφ = (ωψ - σ) - (ωφ - σ) := by abel
      rw [h1, SmoothTwoForm.perturbedForm_sub_self, SmoothTwoForm.perturbedForm_sub_self,
        ← map_sub]
    rw [wedgeProd_update_eq_cast_wedge', hω_sub, funSMulₗ_cast_wedge']
    let L := LinearEquiv.cast (R := ℝ) (M := SmoothForm 𝓘(ℝ, E) M ℝ)
      (by omega : 2 + 2 * m = 2 * (m + 1))
    let A : SmoothForm 𝓘(ℝ, E) M ℝ (2 + 2 * m) :=
      SmoothForm.wedge
        (SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction g)) (realHalfDC E w))
        (SmoothTwoForm.wedgeProd Bj)
    let B : SmoothForm 𝓘(ℝ, E) M ℝ (2 + 2 * m) :=
      SmoothForm.wedge (SmoothForm.funSMulₗ g (realIDelDelBar E w)) (SmoothTwoForm.wedgeProd Bj)
    have hex_sum : L (A + B) ∈ exactForms 𝓘(ℝ, E) M (2 * (m + 1)) := by
      refine cast_mem_exactForms _ ?_
      have hAB := funSMul_realHalfDC_mextDeriv g w
      have hmem : mextDerivₗ 𝓘(ℝ, E) 1 (SmoothForm.funSMulₗ g (realHalfDC E w)) ∈
          exactForms 𝓘(ℝ, E) M 2 := by
        rw [exactForms_succ, LinearMap.mem_range]; exact ⟨_, rfl⟩
      have hwedge_ex : SmoothForm.wedge
          (mextDerivₗ 𝓘(ℝ, E) 1 (SmoothForm.funSMulₗ g (realHalfDC E w)))
          (SmoothTwoForm.wedgeProd Bj) ∈ exactForms 𝓘(ℝ, E) M (2 + 2 * m) :=
        SmoothForm.wedge_mem_exactForms_of_left_mem hmem
          ((mem_closedForms 𝓘(ℝ, E) _).mpr
            ((SmoothTwoForm.wedgeProd Bj).isClosed_def.mp hBj_closed))
      simpa only [hAB, LinearMap.map_add₂] using hwedge_ex
    have hzero := TauCeti.integralTopForm_eq_zero_of_mem_exactForms (by omega) o hex_sum
    have hsplit : (L A).1 + (L B).1 = (L (A + B)).1 := by rw [map_add]; rfl
    have hadd0 : integralTopForm o (L A).1 + integralTopForm o (L B).1 = 0 := by
      rw [← integralTopForm_add_of_compactSpace o ((L A).isSmoothForm.of_le bot_le)
        ((L B).isSmoothForm.of_le bot_le), hsplit, hzero]
    have hLA_nn : 0 ≤ integralTopForm o (L A).1 := by
      have hchain : SmoothForm.wedge (mextDerivₗ 𝓘(ℝ, E) 0 (SmoothForm.ofFunction g))
          (realHalfDC E w) = SmoothForm.funSMulₗ dg (dWedgeRealHalfDC w w) := by
        ext x v
        have hv : v = ![v 0, v 1] := (FinVec.etaExpand_eq v).symm
        rw [hv]
        simp only [SmoothForm.coe_wedge, SmoothForm.coe_funSMulₗ, RoughForm.wedge_apply_one_one,
          mextDerivₗ_apply, SmoothForm.coe_ofFunction, mextDeriv_ofFunction,
          ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.ofSubsingleton_apply_apply,
          dWedgeRealHalfDC_def, smul_eq_mul]
        have hg_deriv : ∀ u : TangentSpace 𝓘(ℝ, E) x,
            mvfderiv 𝓘(ℝ, E) g x u = dg x * mvfderiv 𝓘(ℝ, E) w x u := fun u ↦ by
          have hγ_diff : DifferentiableAt ℝ γ (w x) :=
            (hγ_cd.differentiable (by simp)).differentiableAt
          have hw_diff : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) w x :=
            w.contMDiff.mdifferentiableAt (by simp)
          change (mvfderiv 𝓘(ℝ, E) (γ ∘ w) x) u = _
          rw [mvfderiv_comp x hγ_diff.mdifferentiableAt hw_diff]
          simp only [ContinuousLinearMap.comp_apply, mvfderiv_eq_fderiv,
            ContinuousLinearEquiv.coe_coe]
          rw [hγ_diff.hasDerivAt.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply,
            smul_eq_mul, mul_comm]
          rfl
        simp only [hg_deriv]
        ring
      have hL_eq : L A = SmoothForm.funSMulₗ dg
          (SmoothTwoForm.wedgeProd (Fin.cons (dWedgeRealHalfDC w w) Bj)) := by
        dsimp only [A, L]
        rw [hchain, ← funSMulₗ_cast_wedge', SmoothTwoForm.wedgeProd_cons]
      rw [hL_eq]
      refine integralTopForm_nonneg o fun x c hc ↦ ?_
      rw [SmoothForm.coe_funSMulₗ]
      dsimp only
      rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul]
      have hpos_wp := wedgeProd_apply_nonneg_of_isNonneg hσ hn (Fin.cons (dWedgeRealHalfDC w w) Bj)
        (Fin.cases (dWedgeRealHalfDC_self_isNonneg w) fun l ↦ (hBj_kahler l).isNonneg) x c hc
      exact mul_nonneg (hdg_nn x) hpos_wp
    linarith
  let F : ℕ → M → ℝ≥0∞ := fun k x ↦ ENNReal.ofReal (Real.smoothTransition (((k : ℝ) + 1) * w x))
  have hF_mono : ∀ x, Monotone fun k ↦ F k x := fun x k₁ k₂ hk ↦ by
    refine ENNReal.ofReal_le_ofReal ?_
    by_cases hwx : 0 ≤ w x
    · exact Real.smoothTransition.monotone
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_right hk 1) hwx)
    · have hw_neg : w x ≤ 0 := (not_le.mp hwx).le
      have h1 : ((k₁ : ℝ) + 1) * w x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hw_neg
      have h2 : ((k₂ : ℝ) + 1) * w x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hw_neg
      rw [Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.zero_of_nonpos h2]
  have hF_lim : ∀ x, Tendsto (fun k ↦ F k x) atTop
      (𝓝 ({x : M | φ x < ψ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)) := fun x ↦ by
    by_cases hx : φ x < ψ x
    · have hwx : 0 < w x := sub_pos.mpr hx
      obtain ⟨N, hN⟩ := exists_nat_gt (w x)⁻¹
      have hev : (fun k ↦ F k x) =ᶠ[atTop] fun _ ↦ (1 : ℝ≥0∞) := by
        refine eventually_atTop.mpr ⟨N, fun k hk ↦ ?_⟩
        have hk1 : (w x)⁻¹ ≤ (k : ℝ) + 1 :=
          (hN.le.trans (Nat.cast_le.mpr hk)).trans (by linarith)
        have hge1 : 1 ≤ ((k : ℝ) + 1) * w x := by
          rw [← one_div, div_le_iff₀ hwx] at hk1; exact hk1
        dsimp only [F]
        rw [Real.smoothTransition.one_of_one_le hge1, ENNReal.ofReal_one]
      rw [Set.indicator_of_mem hx]
      exact tendsto_const_nhds.congr' hev.symm
    · have hwx : w x ≤ 0 := sub_nonpos.mpr (not_lt.mp hx)
      rw [Set.indicator_of_notMem hx]
      refine tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ ?_)
      dsimp only [F]
      rw [Real.smoothTransition.zero_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) hwx), ENNReal.ofReal_zero]
  have hF_meas : ∀ (k : ℕ), Measurable (F k) := fun k ↦
    (ENNReal.continuous_ofReal.comp
      ((Real.smoothTransition.continuous.comp
        (continuous_const.mul w.contMDiff.continuous)))).measurable
  have hl_ψ := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone (μ := hωψ.kahlerVolMeasure)
    (fun k ↦ (hF_meas k).aemeasurable) (ae_of_all _ hF_mono) (ae_of_all _ hF_lim)
  have hl_φ := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone (μ := hωφ.kahlerVolMeasure)
    (fun k ↦ (hF_meas k).aemeasurable) (ae_of_all _ hF_mono) (ae_of_all _ hF_lim)
  have hS_meas : MeasurableSet {x : M | φ x < ψ x} :=
    (isOpen_lt φ.contMDiff.continuous ψ.contMDiff.continuous).measurableSet
  have h_ind : ∀ μ' : Measure M,
      (∫⁻ x, {x : M | φ x < ψ x}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂μ') =
        μ' {x : M | φ x < ψ x} := fun μ' ↦ by
    change (∫⁻ x, {x : M | φ x < ψ x}.indicator (1 : M → ℝ≥0∞) x ∂μ') = _
    exact lintegral_indicator_one hS_meas
  rw [h_ind] at hl_ψ hl_φ
  refine le_of_tendsto_of_tendsto hl_ψ hl_φ (Eventually.of_forall fun k ↦ ?_)
  have hnn_k : ∀ x, 0 ≤ Real.smoothTransition (((k : ℝ) + 1) * w x) := fun _ ↦
    Real.smoothTransition.nonneg _
  have hcont_k : Continuous fun x ↦ Real.smoothTransition (((k : ℝ) + 1) * w x) :=
    Real.smoothTransition.continuous.comp (continuous_const.mul w.contMDiff.continuous)
  dsimp only [F]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (hcont_k.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ hnn_k),
    ← ofReal_integral_eq_lintegral_ofReal
      (hcont_k.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ hnn_k)]
  exact ENNReal.ofReal_le_ofReal (hstep_smooth k)

/-- **Continuous Bedford–Taylor comparison principle**: for any two continuous full-mass
Monge–Ampère solutions `(u, μ)` and `(v, ν)`, `ν {x | u x < v x} ≤ μ {x | u x < v x}`. -/
theorem bedfordTaylor_comparison_continuous [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {u v : C(M, ℝ)} {μ ν : Measure M}
    (hu : IsFullMassMASolution hσ (fun x ↦ (u x : EReal)) μ)
    (hv : IsFullMassMASolution hσ (fun x ↦ (v x : EReal)) ν) :
    ν {x : M | u x < v x} ≤ μ {x : M | u x < v x} := by
  obtain ⟨_, _, _, φ, hφ_k, hφ_mono, hφ_lim, _, hφ_weak⟩ := isFullMassMASolution_iff.mp hu
  obtain ⟨_, _, _, ψ, hψ_k, hψ_mono, hψ_lim, _, hψ_weak⟩ := isFullMassMASolution_iff.mp hv
  have hφ_mem : ∀ k, φ k ∈ σ.kahlerPotentials := fun k ↦
    (hσ.isKahler_perturbedForm_iff (φ k)).mp (hφ_k k)
  have hψ_mem : ∀ k, ψ k ∈ σ.kahlerPotentials := fun k ↦
    (hσ.isKahler_perturbedForm_iff (ψ k)).mp (hψ_k k)
  have hφ_unif : TendstoUniformly (fun k x ↦ φ k x) u atTop :=
    TauCeti.tendstoUniformly_of_antitone_compact
      (f := fun k ↦ ⟨φ k, (φ k).contMDiff.continuous⟩) hφ_mono
      (fun x ↦ EReal.tendsto_coe.mp (hφ_lim x))
  have hψ_unif : TendstoUniformly (fun k x ↦ ψ k x) v atTop :=
    TauCeti.tendstoUniformly_of_antitone_compact
      (f := fun k ↦ ⟨ψ k, (ψ k).contMDiff.continuous⟩) hψ_mono
      (fun x ↦ EReal.tendsto_coe.mp (hψ_lim x))
  have _ : IsFiniteMeasure μ := hu.isFiniteMeasure
  have _ : IsFiniteMeasure ν := hv.isFiniteMeasure
  have hshift : ∀ δ : ℝ, 0 < δ → ν {x : M | u x < v x - δ} ≤ μ {x : M | u x < v x} := by
    intro δ hδ
    let U : Set M := {x : M | u x < v x - δ}
    have hU_open : IsOpen U :=
      isOpen_lt u.continuous (v.continuous.sub continuous_const)
    have hU_le : ∀ g : C(M, ℝ), (∀ x, 0 ≤ g x) → (∀ x, g x ≤ 1) →
        (∀ x, x ∉ U → g x = 0) → ∫ x, g x ∂ν ≤ (μ {x : M | u x < v x}).toReal := by
      intro g hg_nn hg_le1 hg_zero
      let η : ℝ := δ / 8
      have hη_pos : 0 < η := by positivity
      have hφ_ev := Metric.tendstoUniformly_iff.mp hφ_unif η hη_pos
      have hψ_ev := Metric.tendstoUniformly_iff.mp hψ_unif η hη_pos
      obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hφ_ev.and hψ_ev)
      have hU_sub : ∀ k ≥ k₀, ∀ j ≥ k₀,
          U ⊆ {x : M | φ k x < ψ j x - 7 * η} := fun k hk j _ x hx ↦ by
        have h1 := (hk₀ k hk).1 x
        have hdu : |u x - φ k x| < η := by simpa [Real.dist_eq] using h1
        have hψ_ge : v x ≤ ψ j x := by
          have hant : Antitone fun i ↦ (ψ i x : EReal) :=
            antitone_nat_of_succ_le fun i ↦ EReal.coe_le_coe_iff.mpr (hψ_mono i x)
          exact EReal.coe_le_coe_iff.mp
            (le_of_tendsto (hψ_lim x) (eventually_atTop.mpr ⟨j, fun i hi ↦ hant hi⟩))
        have hux : u x < v x - δ := Set.mem_ofPred.mp hx
        have h8 : 8 * η = δ := by dsimp only [η]; ring
        exact Set.mem_ofPred.mpr (by linarith [(abs_lt.mp hdu).1])
      have hsub_closed : ∀ k ≥ k₀, ∀ j ≥ k₀,
          {x : M | φ k x < ψ j x - 7 * η} ⊆ {x : M | u x ≤ v x - δ / 2} := fun k hk j hj x hx ↦ by
        have h1 := (hk₀ k hk).1 x
        have h2 := (hk₀ k₀ le_rfl).2 x
        have hdu : |u x - φ k x| < η := by simpa [Real.dist_eq] using h1
        have hdv₀ : |v x - ψ k₀ x| < η := by simpa [Real.dist_eq] using h2
        have hψ_le : ψ j x ≤ ψ k₀ x := by
          have hant : Antitone fun i ↦ ψ i x := antitone_nat_of_succ_le fun i ↦ hψ_mono i x
          exact hant hj
        have hfx : φ k x < ψ j x - 7 * η := Set.mem_ofPred.mp hx
        have h8 : 8 * η = δ := by dsimp only [η]; ring
        exact Set.mem_ofPred.mpr (by linarith [(abs_lt.mp hdu).2, (abs_lt.mp hdv₀).1])
      let F_closed : Set M := {x : M | u x ≤ v x - δ / 2}
      let G_closed : Set M := {x : M | v x ≤ u x}
      have hF_closed : IsClosed F_closed :=
        isClosed_le u.continuous (v.continuous.sub continuous_const)
      have hG_closed : IsClosed G_closed := isClosed_le v.continuous u.continuous
      have hFG_disj : Disjoint G_closed F_closed := Set.disjoint_left.mpr fun x hxG hxF ↦ by
        have h1 : v x ≤ u x := Set.mem_ofPred.mp hxG
        have h2 : u x ≤ v x - δ / 2 := Set.mem_ofPred.mp hxF
        linarith
      obtain ⟨χ, hχ0, hχ1, hχ_range⟩ :=
        exists_continuous_zero_one_of_isClosed hG_closed hF_closed hFG_disj
      have hχ_bound : ∀ k ≥ k₀,
          ∫ x, g x ∂ν ≤ ∫ x, χ x ∂kahlerMeasure (hφ_k k) := by
        intro k hk
        let μφ := kahlerMeasure (hφ_k k)
        have _ : IsFiniteMeasure μφ := (hφ_k k).isFiniteMeasure_kahlerVolMeasure
        have hlim_j : Tendsto (fun j ↦ ∫ x, g x ∂kahlerMeasure (hψ_k j))
            atTop (𝓝 (∫ x, g x ∂ν)) := hψ_weak g
        have hle_j : ∀ᶠ j in atTop,
            ∫ x, g x ∂kahlerMeasure (hψ_k j) ≤ ∫ x, χ x ∂μφ := by
          filter_upwards [eventually_ge_atTop k₀] with j hj
          let μψ := kahlerMeasure (hψ_k j)
          have _ : IsFiniteMeasure μψ := (hψ_k j).isFiniteMeasure_kahlerVolMeasure
          let ψ' : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ψ j + ContMDiffMap.const (-(7 * η))
          have hψ'_mem : ψ' ∈ σ.kahlerPotentials :=
            (σ.add_const_mem_kahlerPotentials_iff (-(7 * η))).mpr (hψ_mem j)
          have hμψ'_eq :
              ((hσ.isKahler_perturbedForm_iff ψ').mpr hψ'_mem).kahlerVolMeasure = μψ := by
            have hpf : σ.perturbedForm ψ' = σ.perturbedForm (ψ j) :=
              σ.perturbedForm_add_const (ψ j) (-(7 * η))
            exact SmoothTwoForm.IsKahler.kahlerVolMeasure_congr hpf _ _
          have hcomp := bedfordTaylor_comparison_smooth hσ hn hn0 (hφ_mem k) hψ'_mem
          rw [hμψ'_eq] at hcomp
          have hcomp' : μψ {x : M | φ k x < ψ' x} ≤ μφ {x : M | φ k x < ψ' x} := hcomp
          have hS_eq : {x : M | φ k x < ψ' x} = {x : M | φ k x < ψ j x - 7 * η} := rfl
          rw [hS_eq] at hcomp'
          have h1 : ENNReal.ofReal (∫ x, g x ∂μψ) ≤ μψ {x : M | φ k x < ψ j x - 7 * η} := by
            rw [ofReal_integral_eq_lintegral_ofReal
              (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (ae_of_all _ hg_nn)]
            calc ∫⁻ x, ENNReal.ofReal (g x) ∂μψ
                ≤ ∫⁻ x, {x : M | φ k x < ψ j x - 7 * η}.indicator (1 : M → ℝ≥0∞) x ∂μψ := by
                  refine lintegral_mono fun x ↦ ?_
                  by_cases hxU : x ∈ U
                  · rw [Set.indicator_of_mem (hU_sub k hk j hj hxU), Pi.one_apply]
                    exact ENNReal.ofReal_le_one.mpr (hg_le1 x)
                  · rw [hg_zero x hxU, ENNReal.ofReal_zero]
                    exact bot_le
              _ = μψ {x : M | φ k x < ψ j x - 7 * η} :=
                  lintegral_indicator_one
                    (isOpen_lt (φ k).contMDiff.continuous
                      ((ψ j).contMDiff.continuous.sub continuous_const)).measurableSet
          have h2 : μφ {x : M | φ k x < ψ j x - 7 * η} ≤ ENNReal.ofReal (∫ x, χ x ∂μφ) := by
            rw [ofReal_integral_eq_lintegral_ofReal
              (χ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
              (ae_of_all _ fun x ↦ (hχ_range x).1)]
            calc μφ {x : M | φ k x < ψ j x - 7 * η}
                ≤ μφ F_closed := measure_mono (hsub_closed k hk j hj)
              _ = ∫⁻ x, F_closed.indicator (1 : M → ℝ≥0∞) x ∂μφ :=
                  (lintegral_indicator_one hF_closed.measurableSet).symm
              _ ≤ ∫⁻ x, ENNReal.ofReal (χ x) ∂μφ := by
                  refine lintegral_mono fun x ↦ ?_
                  by_cases hxF : x ∈ F_closed
                  · have hχ1' : χ x = 1 := hχ1 hxF
                    rw [Set.indicator_of_mem hxF, Pi.one_apply, hχ1', ENNReal.ofReal_one]
                  · rw [Set.indicator_of_notMem hxF]; exact bot_le
          have h12 := (h1.trans hcomp').trans h2
          exact (ENNReal.ofReal_le_ofReal_iff
            (integral_nonneg fun x ↦ (hχ_range x).1)).mp h12
        exact le_of_tendsto hlim_j hle_j
      have hχ_lim : Tendsto (fun k ↦ ∫ x, χ x ∂kahlerMeasure (hφ_k k))
          atTop (𝓝 (∫ x, χ x ∂μ)) := hφ_weak χ
      have hle_μ : ∫ x, g x ∂ν ≤ ∫ x, χ x ∂μ :=
        ge_of_tendsto hχ_lim (eventually_atTop.mpr ⟨k₀, hχ_bound⟩)
      have hχ_le_ind : ENNReal.ofReal (∫ x, χ x ∂μ) ≤ μ {x : M | u x < v x} := by
        rw [ofReal_integral_eq_lintegral_ofReal
          (χ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (ae_of_all _ fun x ↦ (hχ_range x).1)]
        calc ∫⁻ x, ENNReal.ofReal (χ x) ∂μ
            ≤ ∫⁻ x, {x : M | u x < v x}.indicator (1 : M → ℝ≥0∞) x ∂μ := by
              refine lintegral_mono fun x ↦ ?_
              by_cases hx : u x < v x
              · rw [Set.indicator_of_mem hx, Pi.one_apply]
                exact ENNReal.ofReal_le_one.mpr (hχ_range x).2
              · have hxG : x ∈ G_closed := Set.mem_ofPred.mpr (not_lt.mp hx)
                have hχ0' : χ x = 0 := hχ0 hxG
                rw [Set.indicator_of_notMem hx, hχ0', ENNReal.ofReal_zero]
          _ = μ {x : M | u x < v x} :=
              lintegral_indicator_one (isOpen_lt u.continuous v.continuous).measurableSet
      have hle_toReal : ∫ x, χ x ∂μ ≤ (μ {x : M | u x < v x}).toReal := by
        have h1 := ENNReal.toReal_mono (measure_ne_top μ _) hχ_le_ind
        rwa [ENNReal.toReal_ofReal (integral_nonneg fun x ↦ (hχ_range x).1)] at h1
      exact hle_μ.trans hle_toReal
    by_cases hU_univ : U = Set.univ
    · have h1 : ν Set.univ ≤ μ {x : M | u x < v x} := by
        have hg1 := hU_le 1 (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
          (fun x hx ↦ absurd (hU_univ ▸ Set.mem_univ x) hx)
        simp only [ContinuousMap.coe_one, Pi.one_apply, integral_const, Measure.real, smul_eq_mul,
          mul_one] at hg1
        rw [← ENNReal.ofReal_toReal (measure_ne_top ν _),
          ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
        exact ENNReal.ofReal_le_ofReal hg1
      change ν U ≤ _
      rw [hU_univ]
      exact h1
    · obtain ⟨f, hf_nn, hf_le1, hf_zero, hf_mono, hf_lim⟩ :=
        exists_seq_continuous_tendsto_indicator_of_isOpen (hn ▸ hn0) hU_open hU_univ
      have hl := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone (μ := ν)
        (fun m ↦ (ENNReal.continuous_ofReal.comp (f m).continuous).measurable.aemeasurable)
        (ae_of_all _ fun x m₁ m₂ hm ↦ monotone_nat_of_le_succ (fun k ↦ hf_mono k x) hm)
        (ae_of_all _ hf_lim)
      have h_ind_U : (∫⁻ x, U.indicator (fun _ ↦ (1 : ℝ≥0∞)) x ∂ν) = ν U := by
        change (∫⁻ x, U.indicator (1 : M → ℝ≥0∞) x ∂ν) = ν U
        exact lintegral_indicator_one hU_open.measurableSet
      rw [h_ind_U] at hl
      refine le_of_tendsto hl (Eventually.of_forall fun m ↦ ?_)
      simp only [Function.comp_apply]
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((f m).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (ae_of_all _ (hf_nn m)),
        ← ENNReal.ofReal_toReal (measure_ne_top μ _)]
      exact ENNReal.ofReal_le_ofReal (hU_le (f m) (hf_nn m) (hf_le1 m) (hf_zero m))
  have hunion : {x : M | u x < v x} = ⋃ m : ℕ, {x : M | u x < v x - 1 / ((m : ℝ) + 1)} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact ⟨m, by linarith⟩
    · rintro ⟨m, hm⟩
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
  have hmono_seq : Monotone fun m : ℕ ↦ {x : M | u x < v x - 1 / ((m : ℝ) + 1)} := by
    intro m₁ m₂ hm x hx
    have h1 : 1 / ((m₂ : ℝ) + 1) ≤ 1 / ((m₁ : ℝ) + 1) := by gcongr
    have h2 : u x < v x - 1 / ((m₁ : ℝ) + 1) := Set.mem_ofPred.mp hx
    exact Set.mem_ofPred.mpr (by linarith)
  conv_lhs => rw [hunion, hmono_seq.measure_iUnion]
  exact iSup_le fun m ↦ hshift (1 / ((m : ℝ) + 1)) (by positivity)

private lemma rpow_mul_kahlerVolMeasure_le_conv [BorelSpace M] [CompactSpace M]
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

/-- **Sublevel capacity comparison for smooth Kähler potentials**: for `φ ∈ σ.kahlerPotentials`,
`t : ℝ`, and `0 < s ≤ 1`,
`s ^ n * Cap_σ({φ < -t - s}) ≤ μ_φ({φ < -t})`. -/
theorem bedfordTaylorCap_sublevel_le_smooth [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {φ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯} (hφ : φ ∈ σ.kahlerPotentials)
    (t : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ENNReal.ofReal (s ^ n) * bedfordTaylorCap hσ {x : M | φ x < -t - s} ≤
      ((hσ.isKahler_perturbedForm_iff φ).mpr hφ).kahlerVolMeasure {x : M | φ x < -t} := by
  have hU_open : IsOpen {x : M | φ x < -t - s} :=
    isOpen_lt φ.contMDiff.continuous continuous_const
  rw [bedfordTaylorCap_eq_kahlerMongeAmpereCap_of_isOpen hσ hn hn0 hU_open,
    PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap_def, ENNReal.mul_iSup]
  refine iSup_le fun w ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_le fun hw ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_le fun hwbdd ↦ ?_
  let sw : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := s • w + ContMDiffMap.const (-t)
  have hsw0 : s • w ∈ σ.kahlerPotentials := by
    have h := σ.one_sub_smul_add_smul_mem_kahlerPotentials hσ.zero_mem_kahlerPotentials hw
      ⟨hs0.le, hs1⟩
    simpa only [smul_zero, zero_add] using h
  have hsw_mem : sw ∈ σ.kahlerPotentials :=
    (σ.add_const_mem_kahlerPotentials_iff (-t)).mpr hsw0
  have hscale : ENNReal.ofReal (s ^ n) *
      ((hσ.isKahler_perturbedForm_iff w).mpr hw).kahlerVolMeasure {x : M | φ x < -t - s} ≤
      ((hσ.isKahler_perturbedForm_iff sw).mpr hsw_mem).kahlerVolMeasure {x : M | φ x < -t - s} := by
    have h1 := rpow_mul_kahlerVolMeasure_le_conv hσ hn hσ.zero_mem_kahlerPotentials hw hs0 hs1
      {x : M | φ x < -t - s}
    have hpf : σ.perturbedForm sw = σ.perturbedForm ((1 - s) • 0 + s • w) := by
      simp only [sw, smul_zero, zero_add]
      exact σ.perturbedForm_add_const (s • w) (-t)
    rwa [SmoothTwoForm.IsKahler.kahlerVolMeasure_congr hpf _ _]
  have hsub1 : {x : M | φ x < -t - s} ⊆ {x : M | φ x < sw x} := fun x hx ↦ by
    have h1 : φ x < -t - s := Set.mem_ofPred.mp hx
    have h2 : -1 ≤ w x := (hwbdd x).1
    change φ x < s * w x + (-t)
    nlinarith [hs0.le]
  have hsub2 : {x : M | φ x < sw x} ⊆ {x : M | φ x < -t} := fun x hx ↦ by
    have h1 : φ x < s * w x + (-t) := Set.mem_ofPred.mp hx
    have h2 : w x ≤ 0 := (hwbdd x).2
    have hsw_le : s * w x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs0.le h2
    exact Set.mem_ofPred.mpr (by linarith)
  have hcomp := bedfordTaylor_comparison_smooth hσ hn hn0 hφ hsw_mem
  exact hscale.trans ((measure_mono hsub1).trans (hcomp.trans (measure_mono hsub2)))

/-- **Sublevel difference capacity comparison for continuous full-mass Monge–Ampère solutions**:
if `(u, μ)` and `(v, ν)` are continuous full-mass solutions with `-M₀ ≤ v ≤ 0` (`M₀ ≥ 0`), `t : ℝ`,
and `0 < s ≤ 1`, then for `ε := s / (4 * (M₀ + 1))`,
`ε ^ n * Cap_σ({u < v - t - s}) ≤ μ({u < v - t})`. -/
theorem bedfordTaylorCap_sublevel_diff_le_continuous [BorelSpace M] [CompactSpace M] [T2Space M]
    (hσ : σ.IsKahler E) {n : ℕ} (hn : Module.finrank ℂ E = n) (hn0 : 0 < n)
    {u v : C(M, ℝ)} {μ ν : Measure M}
    (hu : IsFullMassMASolution hσ (fun x ↦ (u x : EReal)) μ)
    (_hv : IsFullMassMASolution hσ (fun x ↦ (v x : EReal)) ν)
    {M₀ : ℝ} (hM₀ : 0 ≤ M₀) (hv_bdd : ∀ x : M, -M₀ ≤ v x ∧ v x ≤ 0)
    (t : ℝ) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ENNReal.ofReal ((s / (4 * (M₀ + 1))) ^ n) * bedfordTaylorCap hσ {x : M | u x < v x - t - s} ≤
      μ {x : M | u x < v x - t} := by
  let ε : ℝ := s / (4 * (M₀ + 1))
  have hε0 : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by
    dsimp only [ε]
    rw [div_le_one (by positivity)]
    linarith
  have hU_open : IsOpen {x : M | u x < v x - t - s} :=
    isOpen_lt u.continuous ((v.continuous.sub continuous_const).sub continuous_const)
  rw [bedfordTaylorCap_eq_kahlerMongeAmpereCap_of_isOpen hσ hn hn0 hU_open,
    PaperLib.MongeAmpere.Regularity.kahlerMongeAmpereCap_def, ENNReal.mul_iSup]
  refine iSup_le fun w ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_le fun hw ↦ ?_; rw [ENNReal.mul_iSup]
  refine iSup_le fun hwbdd ↦ ?_
  obtain ⟨_, _, _, φ, hφ_k, hφ_mono, hφ_lim, _, hφ_weak⟩ := isFullMassMASolution_iff.mp hu
  obtain ⟨_, _, _, ψ, hψ_k, hψ_mono, hψ_lim, _, _⟩ := isFullMassMASolution_iff.mp _hv
  have hφ_mem : ∀ k, φ k ∈ σ.kahlerPotentials := fun k ↦
    (hσ.isKahler_perturbedForm_iff (φ k)).mp (hφ_k k)
  have hψ_mem : ∀ k, ψ k ∈ σ.kahlerPotentials := fun k ↦
    (hσ.isKahler_perturbedForm_iff (ψ k)).mp (hψ_k k)
  have hφ_unif : TendstoUniformly (fun k x ↦ φ k x) u atTop :=
    TauCeti.tendstoUniformly_of_antitone_compact
      (f := fun k ↦ ⟨φ k, (φ k).contMDiff.continuous⟩) hφ_mono
      (fun x ↦ EReal.tendsto_coe.mp (hφ_lim x))
  have hψ_unif : TendstoUniformly (fun k x ↦ ψ k x) v atTop :=
    TauCeti.tendstoUniformly_of_antitone_compact
      (f := fun k ↦ ⟨ψ k, (ψ k).contMDiff.continuous⟩) hψ_mono
      (fun x ↦ EReal.tendsto_coe.mp (hψ_lim x))
  let η : ℝ := s / 16
  have hη_pos : 0 < η := by positivity
  have hφ_ev := Metric.tendstoUniformly_iff.mp hφ_unif η hη_pos
  have hψ_ev := Metric.tendstoUniformly_iff.mp hψ_unif η hη_pos
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (hφ_ev.and hψ_ev)
  let h_w : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ((1 - ε) • ψ k₀ + ε • w) + ContMDiffMap.const (-(t + s / 2))
  have h_w0 : (1 - ε) • ψ k₀ + ε • w ∈ σ.kahlerPotentials :=
    σ.one_sub_smul_add_smul_mem_kahlerPotentials (hψ_mem k₀) hw ⟨hε0.le, hε1⟩
  have h_w_mem : h_w ∈ σ.kahlerPotentials :=
    (σ.add_const_mem_kahlerPotentials_iff (-(t + s / 2))).mpr h_w0
  have hscale : ENNReal.ofReal (ε ^ n) *
      ((hσ.isKahler_perturbedForm_iff w).mpr hw).kahlerVolMeasure {x : M | u x < v x - t - s} ≤
      ((hσ.isKahler_perturbedForm_iff h_w).mpr h_w_mem).kahlerVolMeasure
        {x : M | u x < v x - t - s} := by
    have h1 := rpow_mul_kahlerVolMeasure_le_conv hσ hn (hψ_mem k₀) hw hε0 hε1
      {x : M | u x < v x - t - s}
    have hpf : σ.perturbedForm h_w = σ.perturbedForm ((1 - ε) • ψ k₀ + ε • w) :=
      σ.perturbedForm_add_const ((1 - ε) • ψ k₀ + ε • w) (-(t + s / 2))
    rwa [SmoothTwoForm.IsKahler.kahlerVolMeasure_congr hpf _ _]
  let F_closed : Set M := {x : M | u x ≤ v x - t - s / 8}
  let G_closed : Set M := {x : M | v x - t ≤ u x}
  have hF_closed : IsClosed F_closed :=
    isClosed_le u.continuous ((v.continuous.sub continuous_const).sub continuous_const)
  have hG_closed : IsClosed G_closed :=
    isClosed_le (v.continuous.sub continuous_const) u.continuous
  have hFG_disj : Disjoint G_closed F_closed := Set.disjoint_left.mpr fun x hxG hxF ↦ by
    have h1 : v x - t ≤ u x := Set.mem_ofPred.mp hxG
    have h2 : u x ≤ v x - t - s / 8 := Set.mem_ofPred.mp hxF
    linarith
  obtain ⟨χ, hχ0, hχ1, hχ_range⟩ :=
    exists_continuous_zero_one_of_isClosed hG_closed hF_closed hFG_disj
  have _ : IsFiniteMeasure μ := hu.isFiniteMeasure
  have h_le_χ : ∀ k ≥ k₀,
      ((hσ.isKahler_perturbedForm_iff h_w).mpr h_w_mem).kahlerVolMeasure
        {x : M | u x < v x - t - s} ≤
        ENNReal.ofReal (∫ x, χ x ∂kahlerMeasure (hφ_k k)) := by
    intro k hk
    let μφ := kahlerMeasure (hφ_k k)
    have _ : IsFiniteMeasure μφ := (hφ_k k).isFiniteMeasure_kahlerVolMeasure
    have hεM : ε * M₀ ≤ s / 4 := by
      dsimp only [ε]
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith [hs0.le, hM₀]
    have hεs : ε ≤ s / 4 := by
      dsimp only [ε]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      nlinarith [hs0.le, hM₀]
    have hsub1 : {x : M | u x < v x - t - s} ⊆ {x : M | φ k x < h_w x} := fun x hx ↦ by
      have hdu : |u x - φ k x| < η := by simpa [Real.dist_eq] using (hk₀ k hk).1 x
      have hψ_ge : v x ≤ ψ k₀ x := by
        have hant : Antitone fun i ↦ (ψ i x : EReal) :=
          antitone_nat_of_succ_le fun i ↦ EReal.coe_le_coe_iff.mpr (hψ_mono i x)
        exact EReal.coe_le_coe_iff.mp
          (le_of_tendsto (hψ_lim x) (eventually_atTop.mpr ⟨k₀, fun i hi ↦ hant hi⟩))
      have h1 : u x < v x - t - s := Set.mem_ofPred.mp hx
      have h2 : φ k x < u x + η := by linarith [(abs_lt.mp hdu).1]
      have h3 : (1 - ε) * ψ k₀ x + ε * w x + (-(t + s / 2)) ≥ v x - t - s / 4 - s / 2 := by
        have hv0 : 0 ≤ -ε * v x :=
          mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hε0.le) (hv_bdd x).2
        have hw1 : -ε ≤ ε * w x := by nlinarith [(hwbdd x).1, hε0.le]
        have hψ1 : (1 - ε) * v x ≤ (1 - ε) * ψ k₀ x :=
          mul_le_mul_of_nonneg_left hψ_ge (sub_nonneg.mpr hε1)
        linarith
      change φ k x < (1 - ε) * ψ k₀ x + ε * w x + (-(t + s / 2))
      have hη_s : η = s / 16 := rfl
      linarith
    have hsub2 : {x : M | φ k x < h_w x} ⊆ F_closed := fun x hx ↦ by
      have hdu : |u x - φ k x| < η := by simpa [Real.dist_eq] using (hk₀ k hk).1 x
      have hdv : |v x - ψ k₀ x| < η := by simpa [Real.dist_eq] using (hk₀ k₀ le_rfl).2 x
      have h1 : φ k x < (1 - ε) * ψ k₀ x + ε * w x + (-(t + s / 2)) := Set.mem_ofPred.mp hx
      have h2 : u x - η < φ k x := by linarith [(abs_lt.mp hdu).2]
      have h3 : ψ k₀ x < v x + η := by linarith [(abs_lt.mp hdv).1]
      have hw0 : ε * w x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hε0.le (hwbdd x).2
      have hv_lo : -ε * v x ≤ ε * M₀ := by nlinarith [(hv_bdd x).1, hε0.le]
      have h4 : (1 - ε) * ψ k₀ x ≤ v x + ε * M₀ + η := by
        have h5 : (1 - ε) * ψ k₀ x ≤ (1 - ε) * (v x + η) :=
          mul_le_mul_of_nonneg_left h3.le (sub_nonneg.mpr hε1)
        have h6 : (1 - ε) * η ≤ η := by nlinarith [hε0.le, hη_pos.le]
        linarith
      have hη_s : η = s / 16 := rfl
      exact Set.mem_ofPred.mpr (by linarith)
    have hcomp := bedfordTaylor_comparison_smooth hσ hn hn0 (hφ_mem k) h_w_mem
    have hcomp' : ((hσ.isKahler_perturbedForm_iff h_w).mpr h_w_mem).kahlerVolMeasure
        {x : M | φ k x < h_w x} ≤ μφ {x : M | φ k x < h_w x} := hcomp
    rw [ofReal_integral_eq_lintegral_ofReal
      (χ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun x ↦ (hχ_range x).1)]
    calc ((hσ.isKahler_perturbedForm_iff h_w).mpr h_w_mem).kahlerVolMeasure
          {x : M | u x < v x - t - s}
        ≤ ((hσ.isKahler_perturbedForm_iff h_w).mpr h_w_mem).kahlerVolMeasure
            {x : M | φ k x < h_w x} := measure_mono hsub1
      _ ≤ μφ {x : M | φ k x < h_w x} := hcomp'
      _ ≤ μφ F_closed := measure_mono hsub2
      _ = ∫⁻ x, F_closed.indicator (1 : M → ℝ≥0∞) x ∂μφ :=
          (lintegral_indicator_one hF_closed.measurableSet).symm
      _ ≤ ∫⁻ x, ENNReal.ofReal (χ x) ∂μφ := lintegral_mono fun x ↦ by
          by_cases hxF : x ∈ F_closed
          · have hχ1' : χ x = 1 := hχ1 hxF
            rw [Set.indicator_of_mem hxF, Pi.one_apply, hχ1', ENNReal.ofReal_one]
          · rw [Set.indicator_of_notMem hxF]; exact bot_le
  have hlim_χ : Tendsto (fun k ↦ ENNReal.ofReal (∫ x, χ x ∂kahlerMeasure (hφ_k k)))
      atTop (𝓝 (ENNReal.ofReal (∫ x, χ x ∂μ))) :=
    (ENNReal.continuous_ofReal.tendsto _).comp (hφ_weak χ)
  have hle_int : ((hσ.isKahler_perturbedForm_iff h_w).mpr h_w_mem).kahlerVolMeasure
      {x : M | u x < v x - t - s} ≤ ENNReal.ofReal (∫ x, χ x ∂μ) :=
    ge_of_tendsto hlim_χ (eventually_atTop.mpr ⟨k₀, h_le_χ⟩)
  have hχ_le_μ : ENNReal.ofReal (∫ x, χ x ∂μ) ≤ μ {x : M | u x < v x - t} := by
    rw [ofReal_integral_eq_lintegral_ofReal
      (χ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (ae_of_all _ fun x ↦ (hχ_range x).1)]
    calc ∫⁻ x, ENNReal.ofReal (χ x) ∂μ
        ≤ ∫⁻ x, {x : M | u x < v x - t}.indicator (1 : M → ℝ≥0∞) x ∂μ := by
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : u x < v x - t
          · rw [Set.indicator_of_mem hx, Pi.one_apply]
            exact ENNReal.ofReal_le_one.mpr (hχ_range x).2
          · have hxG : x ∈ G_closed := Set.mem_ofPred.mpr (not_lt.mp hx)
            have hχ0' : χ x = 0 := hχ0 hxG
            rw [Set.indicator_of_notMem hx, hχ0', ENNReal.ofReal_zero]
      _ = μ {x : M | u x < v x - t} :=
          lintegral_indicator_one
            (isOpen_lt u.continuous (v.continuous.sub continuous_const)).measurableSet
  exact hscale.trans (hle_int.trans hχ_le_μ)

end ComparisonAndCLN

end PaperLib.Geometry.Kahler.KolodziejCapacity

end
