/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.TimeShift

import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.MildUniqueness
import PaperLib.Probability.SingularSPDE.SheMildWellPosedness.PicardSubexp
import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.BarrierGeometry
import PaperLib.Probability.SingularSPDE.SheMuellerPositivity.DyadicChaining
import PaperLib.Probability.SingularSPDE.SheWalshCalculus.Realization

/-!
# Mueller Spreading and Persistence Barrier Chaining for the Whole-Line Mild SHE

Under standard Lean axioms, deterministic-plus-probabilistic barrier chaining infrastructure for
Mueller's strict
positivity theorem on the 1D whole-line multiplicative stochastic heat equation
$\partial_t Z = \frac{\alpha}{2}\partial_{xx} Z + \lambda Z\,\xi$ in `ProbabilityTheory.SheCore`:

1. **All-time sub-exponential $L^4$ moments**
   (`exists_L4_subexp_bound_of_isWholeLineMildSheSolution`): transfers the Picard $L^{2p}$ moment
   bounds from `exists_isWholeLineMildSheSolution` to any whole-line mild SHE solution via pathwise
   uniqueness `mildShe_ae_eq_of_isWholeLineMildSheSolution`.
2. **Spreading phase (`exists_mueller_spreading_event`)**: finite-step $M$-step Markov restart
   chaining across $[t_{\mathrm{start}}, t_{\mathrm{end}}] \subseteq [0, T]$ using
   `trapezoidBump x₀ a_k σ`, `muellerSpreadConst_le_lineHeatPropagator_trapezoidBump`, and the 1D
   $L^{24}$ supremum tail bound `exists_spatial_sup_tail_bound_mildShe` ($O(M^{-1}) \to 0$) to
   propagate a positive lower barrier from $[x_0 - a_0, x_0 + a_0]$ to any target interval
   $[x_0 - R_{\mathrm{target}}, x_0 + R_{\mathrm{target}}]$ with failure probability at most
   $\varepsilon$.
3. **Persistence phase (`exists_mueller_persistence_barrier`)**: finite-step $M'$-step Markov
   restart chaining across $[t_{\mathrm{start}}, t_{\mathrm{end}}] \subseteq [0, T]$ using
   `trapezoidBump 0 R_k σ'` ($R_k = 3B + k\sigma'$), both deterministic caloric bounds
   `muellerSpreadConst_le_caloricFlow_trapezoidBump` and
   `muellerSpreadConst_le_lineHeatPropagator_trapezoidBump`, and the 2D $L^{24}$ supremum tail
   bound `exists_spaceTime_sup_tail_bound_mildShe` ($O((M')^{-1}) \to 0$) to maintain a uniform
   strictly positive lower barrier on $[t_{\mathrm{start}}, t_{\mathrm{end}}] \times [-B, B]$
   with failure probability at most $\varepsilon$.
4. **Compact-box lower barrier and full strict positivity**: combines spreading and persistence
   into `exists_mueller_compact_lower_barrier_of_comparison` and countable exhaustion over
   $\delta_n = T / (n + 2)$ and $B_m = m + 1$ into
   `wholeLine_mildShe_strict_positivity_of_comparison`, parameterized cleanly by the random-init
   lower-barrier comparison principle.
5. **Witnesses (under standard Lean axioms)**: `[Nontrivial]` zero-coupling compact-bump witness
   `exists_wholeLine_mildShe_strict_positivity_nontrivial` (discharging the comparison hypothesis
   under standard Lean axioms at $\lambda = 0$) and zero-initial-datum sharpness witness
   `not_strictPositivePath_zero_init`.

## Main declarations

* `ProbabilityTheory.SheCore.exists_L4_subexp_bound_of_isWholeLineMildSheSolution`
* `ProbabilityTheory.SheCore.exists_mueller_spreading_event`
* `ProbabilityTheory.SheCore.exists_mueller_persistence_barrier`
* `ProbabilityTheory.SheCore.exists_mueller_compact_lower_barrier_of_comparison`
* `ProbabilityTheory.SheCore.wholeLine_mildShe_strict_positivity_of_comparison`
* `ProbabilityTheory.SheCore.exists_wholeLine_mildShe_strict_positivity_nontrivial`
* `ProbabilityTheory.SheCore.not_strictPositivePath_zero_init`
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal

namespace ProbabilityTheory.SheCore

/-! ### Private Deterministic Caloric, Algebraic, and Adapted-Event Helpers -/

section PrivateHelpers

private lemma muellerSpreadConst_div_two_le_one : muellerSpreadConst / 2 ≤ 1 := by
  rw [muellerSpreadConst_def]
  have hexp : Real.exp (-(9 / 2 : ℝ)) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  have hle : Real.exp (-(9 / 2 : ℝ)) / Real.sqrt (2 * Real.pi) ≤ 1 :=
    (div_le_one (by positivity)).mpr (hexp.trans hsqrt)
  linarith

private lemma integrable_lineHeatKernel_mul_trapezoidBump_aux {α s : ℝ} (hα : 0 < α) (hs : 0 < s)
    (x₀ a η x : ℝ) :
    Integrable (fun y : ℝ ↦ lineHeatKernel α s (x - y) * trapezoidBump x₀ a η y) := by
  have hint_k : Integrable (fun y : ℝ ↦ lineHeatKernel α s (x - y)) :=
    (integrable_lineHeatKernel hα hs).comp_sub_left x
  refine hint_k.mono' (hint_k.aestronglyMeasurable.mul
    (trapezoidBump x₀ a η).continuous.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (lineHeatKernel_nonneg _ _ _) (trapezoidBump_nonneg _ _ _ _))]
  exact mul_le_of_le_one_right (lineHeatKernel_nonneg _ _ _) (trapezoidBump_le_one _ _ _ _)

private lemma trapezoidBump_persistence_le {B R σ : ℝ} (hR : 3 * B ≤ R)
    (hσ : 0 < σ) (hσB : σ ≤ B / 2) (y : ℝ) :
    trapezoidBump 0 (2 * B) (B / 2) y ≤ trapezoidBump 0 R σ y := by
  by_cases hy : |y| ≤ 2 * B
  · rw [trapezoidBump_eq_one_of_abs_le hσ (by rw [sub_zero]; linarith)]
    exact trapezoidBump_le_one 0 (2 * B) (B / 2) y
  · rw [trapezoidBump_eq_zero_of_abs_ge (by rw [sub_zero]; linarith)]
    exact trapezoidBump_nonneg 0 R σ y

private lemma muellerSpreadConst_le_caloricFlow_trapezoidBump_wide {α B R s τ : ℝ}
    (hα : 0 < α) (hB : 0 < B) (hR : 3 * B ≤ R) (hs0 : 0 ≤ s) (hsτ : s ≤ τ) (hτ : 0 < τ)
    (hστ : Real.sqrt (α * τ) ≤ B / 2) {x : ℝ} (hx : x ∈ Icc (-B) B) :
    muellerSpreadConst ≤ caloricFlow α (trapezoidBump 0 R (Real.sqrt (α * τ))) s x := by
  set σ : ℝ := Real.sqrt (α * τ)
  have hσ : 0 < σ := Real.sqrt_pos.mpr (mul_pos hα hτ)
  refine (muellerSpreadConst_le_caloricFlow_trapezoidBump hα hB hs0 hsτ hστ hx).trans ?_
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · rw [caloricFlow_zero, caloricFlow_zero]
    exact trapezoidBump_persistence_le hR hσ hστ x
  · rw [caloricFlow_of_pos hs_pos, caloricFlow_of_pos hs_pos,
      lineHeatPropagator_def, lineHeatPropagator_def]
    refine integral_mono (integrable_lineHeatKernel_mul_trapezoidBump_aux hα hs_pos 0 (2 * B)
        (B / 2) x)
      (integrable_lineHeatKernel_mul_trapezoidBump_aux hα hs_pos 0 R σ x) fun y ↦
      mul_le_mul_of_nonneg_left (trapezoidBump_persistence_le hR hσ hστ y)
        (lineHeatKernel_nonneg _ _ _)

private lemma hasSubexpGrowth_smul {c : ℝ} {f : C(ℝ, ℝ)} (hf : HasSubexpGrowth f) :
    HasSubexpGrowth (c • f) := by
  obtain ⟨C, hC, κ, hκ, hbd⟩ := (hasSubexpGrowth_iff f).mp hf
  refine ⟨|c| * C, by positivity, κ, hκ, fun x ↦ ?_⟩
  change |c * f x| ≤ |c| * C * Real.exp (κ * |x|)
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd x) (abs_nonneg c)

private lemma mul_trapezoidBump_le_of_barrier {x₀ a σ c : ℝ} (hc : 0 < c) {g : ℝ → ℝ}
    (hg_nn : ∀ y, 0 ≤ g y) (hg_lb : ∀ y ∈ Icc (x₀ - a) (x₀ + a), c ≤ g y) (y : ℝ) :
    (c • trapezoidBump x₀ a σ) y ≤ g y := by
  change c * trapezoidBump x₀ a σ y ≤ g y
  by_cases hy : y ∈ Icc (x₀ - a) (x₀ + a)
  · exact (mul_le_of_le_one_right hc.le (trapezoidBump_le_one x₀ a σ y)).trans (hg_lb y hy)
  · have hge : a ≤ |y - x₀| := by
      by_contra hlt; push Not at hlt
      have habs := abs_le.mp hlt.le
      exact hy ⟨by linarith, by linarith⟩
    rw [trapezoidBump_eq_zero_of_abs_ge hge, mul_zero]
    exact hg_nn y

private lemma mul_sqrt_div_nat_eq {α Δ : ℝ} (hα : 0 < α) (hΔ : 0 < Δ) {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ) * Real.sqrt (α * (Δ / (M : ℝ))) = Real.sqrt ((M : ℝ) * (α * Δ)) := by
  have hMp : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  calc (M : ℝ) * Real.sqrt (α * (Δ / (M : ℝ)))
      = Real.sqrt ((M : ℝ) ^ 2) * Real.sqrt (α * (Δ / (M : ℝ))) := by rw [Real.sqrt_sq hMp.le]
    _ = Real.sqrt ((M : ℝ) ^ 2 * (α * (Δ / (M : ℝ)))) :=
        (Real.sqrt_mul (sq_nonneg _) _).symm
    _ = Real.sqrt ((M : ℝ) * (α * Δ)) := by congr 1; field_simp [hMp.ne']

private lemma step_tail_sum_le {C_const r₀ α Δ γ ε : ℝ} (hC : 0 ≤ C_const) (hr₀ : 0 ≤ r₀)
    (hα : 0 < α) (hΔ : 0 < Δ) (hγ : 0 < γ) (hε : 0 < ε) {M : ℕ} (hM : 1 ≤ M)
    (hM_err : C_const * (1 + r₀ + Real.sqrt (α * Δ)) * Δ ^ 3 / γ ^ 24 / ε ≤ (M : ℝ)) :
    (M : ℝ) * (C_const * (1 + (r₀ + (M : ℝ) * Real.sqrt (α * (Δ / (M : ℝ))))) *
      (Δ / (M : ℝ)) ^ 3 / γ ^ 24) ≤ ε := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hMp : (0 : ℝ) < (M : ℝ) := by positivity
  have hsqM : Real.sqrt (M : ℝ) ≤ (M : ℝ) := by
    calc Real.sqrt (M : ℝ) ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
      _ = (M : ℝ) := Real.sqrt_sq hMp.le
  have h1r : 1 + (r₀ + (M : ℝ) * Real.sqrt (α * (Δ / (M : ℝ)))) ≤
      (1 + r₀ + Real.sqrt (α * Δ)) * (M : ℝ) := by
    rw [mul_sqrt_div_nat_eq hα hΔ hM, Real.sqrt_mul hMp.le]
    have hmul : Real.sqrt (M : ℝ) * Real.sqrt (α * Δ) ≤ (M : ℝ) * Real.sqrt (α * Δ) :=
      mul_le_mul_of_nonneg_right hsqM (Real.sqrt_nonneg _)
    nlinarith
  have halg : (M : ℝ) * (C_const * ((1 + r₀ + Real.sqrt (α * Δ)) * (M : ℝ)) *
      (Δ / (M : ℝ)) ^ 3 / γ ^ 24) =
      (C_const * (1 + r₀ + Real.sqrt (α * Δ)) * Δ ^ 3 / γ ^ 24) / (M : ℝ) := by
    field_simp [hMp.ne', hγ.ne']
  calc (M : ℝ) * (C_const * (1 + (r₀ + (M : ℝ) * Real.sqrt (α * (Δ / (M : ℝ))))) *
        (Δ / (M : ℝ)) ^ 3 / γ ^ 24)
      ≤ (M : ℝ) * (C_const * ((1 + r₀ + Real.sqrt (α * Δ)) * (M : ℝ)) *
          (Δ / (M : ℝ)) ^ 3 / γ ^ 24) := by gcongr
    _ = (C_const * (1 + r₀ + Real.sqrt (α * Δ)) * Δ ^ 3 / γ ^ 24) / (M : ℝ) := halg
    _ ≤ ε := (div_le_iff₀ hMp).mpr (by have := (div_le_iff₀ hε).mp hM_err; linarith)

private lemma ennreal_eq_zero_of_forall_pos_le {x : ℝ≥0∞}
    (h : ∀ ε > (0 : ℝ), x ≤ ENNReal.ofReal ε) : x = 0 := by
  refine le_antisymm ?_ bot_le
  have htend : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend
    (Eventually.of_forall fun n ↦ h (1 / ((n : ℝ) + 1)) (by positivity))

private lemma extract_adapted_barrier_event {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} {ℱ : Filtration ℝ mΩ} {T t₀ : ℝ} {t₁ : Icc (0 : ℝ) T} (ht_le : t₀ ≤ t₁.1)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_ad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    {A Bad : Set Ω} (hA_meas : MeasurableSet[ℱ t₀] A) {lo hi c' : ℝ}
    (hgood : ∀ᵐ ω ∂μ, ω ∈ A → ω ∉ Bad → ∀ x ∈ Icc lo hi, c' ≤ Z ω t₁ x) :
    ∃ A' : Set Ω, A' ⊆ A ∧ MeasurableSet[ℱ t₁.1] A' ∧ μ A'ᶜ ≤ μ Aᶜ + μ Bad ∧
      ∀ᵐ ω ∂μ, ω ∈ A' → ∀ x ∈ Icc lo hi, c' ≤ Z ω t₁ x := by
  obtain ⟨Q, hQ_count, hQ_dense⟩ := TopologicalSpace.exists_countable_dense (Icc lo hi)
  have hQ_sub_count : Countable Q := hQ_count.to_subtype
  choose Y hY_meas hY_ae using fun p : Q ↦ hZ_ad t₁ p.1.1
  let A' : Set Ω := A ∩ ⋂ p : Q, {ω | c' ≤ Y p ω}
  have hA'_meas : MeasurableSet[ℱ t₁.1] A' :=
    (ℱ.mono ht_le A hA_meas).inter
      (MeasurableSet.iInter fun p : Q ↦ (hY_meas p) measurableSet_Ici)
  have hae_Q : ∀ᵐ ω ∂μ, ∀ p : Q, Z ω t₁ p.1.1 = Y p ω := ae_all_iff.mpr hY_ae
  let Null : Set Ω := {ω | ¬ ((ω ∈ A → ω ∉ Bad → ∀ x ∈ Icc lo hi, c' ≤ Z ω t₁ x) ∧
    (∀ p : Q, Z ω t₁ p.1.1 = Y p ω))}
  have hNull_zero : μ Null = 0 := ae_iff.mp (hgood.and hae_Q)
  have hdiff_sub : A \ A' ⊆ Bad ∪ Null := by
    intro ω ⟨hωA, hωA'⟩
    by_cases hN : (ω ∈ A → ω ∉ Bad → ∀ x ∈ Icc lo hi, c' ≤ Z ω t₁ x) ∧
        (∀ p : Q, Z ω t₁ p.1.1 = Y p ω)
    · refine Or.inl ?_
      by_contra hnotBad
      refine hωA' ⟨hωA, mem_iInter.mpr fun p ↦ ?_⟩
      change c' ≤ Y p ω
      rw [← hN.2 p]
      exact hN.1 hωA hnotBad p.1.1 p.1.2
    · exact Or.inr hN
  have hAc_sub : A'ᶜ ⊆ Aᶜ ∪ (A \ A') := fun ω hω ↦ by
    by_cases hA : ω ∈ A
    · exact Or.inr ⟨hA, hω⟩
    · exact Or.inl hA
  have hAc_le : μ A'ᶜ ≤ μ Aᶜ + μ Bad := by
    calc μ A'ᶜ ≤ μ (Aᶜ ∪ (A \ A')) := measure_mono hAc_sub
      _ ≤ μ Aᶜ + μ (A \ A') := measure_union_le _ _
      _ ≤ μ Aᶜ + μ (Bad ∪ Null) := add_le_add le_rfl (measure_mono hdiff_sub)
      _ ≤ μ Aᶜ + (μ Bad + μ Null) := add_le_add le_rfl (measure_union_le _ _)
      _ = μ Aᶜ + μ Bad := by rw [hNull_zero, add_zero]
  refine ⟨A', inter_subset_left, hA'_meas, hAc_le, ?_⟩
  filter_upwards [hae_Q] with ω hω_eq hωA' y hy
  let S : Set (Icc lo hi) := {p | c' ≤ Z ω t₁ p.1}
  have hS_closed : IsClosed S :=
    isClosed_le continuous_const ((Z ω t₁).continuous.comp continuous_subtype_val)
  have hQ_sub : Q ⊆ S := fun p hp ↦ by
    dsimp only [S, mem_ofPred_eq]
    rw [hω_eq ⟨p, hp⟩]
    exact mem_iInter.mp hωA'.2 ⟨p, hp⟩
  exact (hQ_dense.closure_eq ▸ hS_closed.closure_subset_iff.mpr hQ_sub)
    (mem_univ (⟨y, hy⟩ : Icc lo hi))

end PrivateHelpers

/-! ### Sub-Exponential $L^4$ Moments for Whole-Line Mild SHE Solutions -/

section L4Moments

/-- Every whole-line mild SHE solution `Z` with sub-exponential continuous initial datum `z₀`
satisfies a uniform-in-time sub-exponential $L^4(\mu)$ moment bound
$\mathbb{E}[Z(t, x)^4] \le C e^{a |x|}$ on $[0, T] \times \mathbb{R}$. -/
theorem exists_L4_subexp_bound_of_isWholeLineMildSheSolution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} (hT : 0 ≤ T) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) {α : ℝ} (hα : 0 < α) (lam : ℝ)
    {z₀ : C(ℝ, ℝ)} (hz₀ : HasSubexpGrowth z₀) {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z) :
    ∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ (t : Icc (0 : ℝ) T) (x : ℝ),
      MemLp (fun ω ↦ Z ω t x) 4 μ ∧ ∫ ω, (Z ω t x) ^ 4 ∂μ ≤ C * Real.exp (a * |x|) := by
  obtain ⟨Z_pic, hZ_pic, κ, hκ, hmom⟩ := exists_isWholeLineMildSheSolution hT hJ hα lam hz₀
  obtain ⟨C₂, hC₂, hbd₂⟩ := hmom 2 (by norm_num)
  have hae : Z =ᵐ[μ] Z_pic := mildShe_ae_eq_of_isWholeLineMildSheSolution hα hJ hZ hZ_pic
  refine ⟨C₂, hC₂, 4 * κ, by positivity, fun t x ↦ ?_⟩
  obtain ⟨hmem_pic, hint_pic⟩ := hbd₂ t x
  have hae_tx : (fun ω ↦ Z ω t x) =ᵐ[μ] fun ω ↦ Z_pic ω t x :=
    hae.mono fun ω hω ↦ by dsimp only; rw [hω]
  refine ⟨?_, ?_⟩
  · have h4 : ((2 * 2 : ℕ) : ℝ≥0∞) = 4 := by norm_num
    rw [h4] at hmem_pic
    exact hmem_pic.ae_eq hae_tx.symm
  · have hcongr : ∫ ω, (Z ω t x) ^ 4 ∂μ = ∫ ω, |Z_pic ω t x| ^ (2 * 2) ∂μ :=
      integral_congr_ae (hae_tx.mono fun ω hω ↦ by
        dsimp only at hω ⊢
        rw [hω, show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs])
    rw [hcongr]
    exact hint_pic.trans_eq (by congr 2; push_cast; ring)

end L4Moments

/-! ### Single-Step Spreading and Persistence Lemmas -/

section SingleStepEngines

private lemma mueller_spreading_step.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_ad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (ht₀τ : t₀ + τ ≤ T)
    (hZ_restart : IsWholeLineMildSheSolutionRandomInit μ (shiftedFiltration ℱ t₀) τ
      (shiftedWalshIntegral J t₀) α lam (fun ω ↦ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩)
      (fun ω ↦ shiftIccPath ht₀ ht₀τ (Z ω)))
    (hZ_L4_t₀ : ∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
      MemLp (fun ω ↦ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ y) 4 μ ∧
      ∫ ω, (Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|))
    (hZ_nn_t₀ : ∀ᵐ ω ∂μ, ∀ y : ℝ, 0 ≤ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ y)
    (hcmp : ∀ {ℱ' : Filtration ℝ mΩ} {τ' : ℝ}
      {W' : (ℝ × ℝ → ℝ) → Ω → ℝ} {J' : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ' τ' W' J' → 0 < τ' →
      ∀ {u₀ : C(ℝ, ℝ)}, HasSubexpGrowth u₀ → (∀ x, 0 ≤ u₀ x) →
      ∀ {U : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
        IsWholeLineMildSheSolution μ ℱ' τ' J' α lam u₀ U →
      ∀ {Z₀ : Ω → C(ℝ, ℝ)} {Z' : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
        IsWholeLineMildSheSolutionRandomInit μ ℱ' τ' J' α lam Z₀ Z' →
        (∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
          MemLp (fun ω ↦ Z₀ ω y) 4 μ ∧ ∫ ω, (Z₀ ω y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|)) →
        (∀ᵐ ω ∂μ, ∀ y : ℝ, 0 ≤ Z₀ ω y) →
        ∀ {A : Set Ω}, MeasurableSet[ℱ' 0] A →
        (∀ᵐ ω ∂μ, ω ∈ A → ∀ y : ℝ, u₀ y ≤ Z₀ ω y) →
        ∀ᵐ ω ∂μ, ω ∈ A → ∀ (t : Icc (0 : ℝ) τ') (x : ℝ), U ω t x ≤ Z' ω t x)
    {C_sup : ℝ}
    (htail : ∀ {ℱ' : Filtration ℝ mΩ} {τ' : ℝ} (hτ' : 0 < τ'), τ' ≤ T →
      ∀ {W' : (ℝ × ℝ → ℝ) → Ω → ℝ} {J' : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ' τ' W' J' →
      ∀ {u₀ : C(ℝ, ℝ)}, (∀ x, |u₀ x| ≤ 1) →
      ∀ {U : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
      IsWholeLineMildSheSolution μ ℱ' τ' J' α lam u₀ U →
      ∀ (x₀ : ℝ) {L η : ℝ}, 0 < L → 0 < η →
      μ {ω | ∃ x ∈ Icc (x₀ - L) (x₀ + L),
        η ≤ |U ω ⟨τ', right_mem_Icc.mpr hτ'.le⟩ x - caloricFlow α u₀ τ' x|} ≤
        ENNReal.ofReal (C_sup * (1 + L) * τ' ^ 3 / η ^ 24))
    {A : Set Ω} (hA_meas : MeasurableSet[ℱ t₀] A)
    {x₀ a c : ℝ} (hc : 0 < c) (ha : 2 * Real.sqrt (α * τ) ≤ a)
    (hA_lb : ∀ᵐ ω ∂μ, ω ∈ A → ∀ y ∈ Icc (x₀ - a) (x₀ + a),
      c ≤ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ y) :
    let σ : ℝ := Real.sqrt (α * τ)
    let γ : ℝ := muellerSpreadConst / 2
    let a' : ℝ := a + σ
    let c' : ℝ := γ * c
    ∃ A' : Set Ω, A' ⊆ A ∧ MeasurableSet[ℱ (t₀ + τ)] A' ∧
      μ A'ᶜ ≤ μ Aᶜ + ENNReal.ofReal (C_sup * (1 + a') * τ ^ 3 / γ ^ 24) ∧
      ∀ᵐ ω ∂μ, ω ∈ A' → ∀ y ∈ Icc (x₀ - a') (x₀ + a'),
        c' ≤ Z ω ⟨t₀ + τ, ⟨by linarith, ht₀τ⟩⟩ y := by
  intro σ γ a' c'
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hα hτ)
  have hγ_pos : 0 < γ := half_pos muellerSpreadConst_pos
  have ha'_pos : 0 < a' := by dsimp only [a']; linarith
  have hJ_shift := IsLineWalshIntegralFor.shift_restrict hJ ht₀ ht₀τ
  let u₀ : C(ℝ, ℝ) := trapezoidBump x₀ a σ
  obtain ⟨U, hU, _⟩ := exists_isWholeLineMildSheSolution hτ.le hJ_shift hα lam
    (hasSubexpGrowth_trapezoidBump x₀ a σ)
  have hA_shift : MeasurableSet[shiftedFiltration ℱ t₀ 0] A := by
    change MeasurableSet[ℱ (t₀ + 0)] A; rwa [add_zero]
  have hlower : ∀ᵐ ω ∂μ, ω ∈ A → ∀ y : ℝ, (c • u₀) y ≤ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ y := by
    filter_upwards [hZ_nn_t₀, hA_lb] with ω hnn hlb hωA y
    exact mul_trapezoidBump_le_of_barrier hc hnn (hlb hωA) y
  have hdom := hcmp hJ_shift hτ (hasSubexpGrowth_smul (hasSubexpGrowth_trapezoidBump x₀ a σ))
    (fun y ↦ mul_nonneg hc.le (trapezoidBump_nonneg x₀ a σ y))
    (IsWholeLineMildSheSolution.smul hJ_shift c hU)
    hZ_restart hZ_L4_t₀ hZ_nn_t₀ hA_shift hlower
  let Bad : Set Ω := {ω | ∃ x ∈ Icc (x₀ - a') (x₀ + a'),
    γ ≤ |U ω ⟨τ, right_mem_Icc.mpr hτ.le⟩ x - caloricFlow α u₀ τ x|}
  have hBad_le : μ Bad ≤ ENNReal.ofReal (C_sup * (1 + a') * τ ^ 3 / γ ^ 24) :=
    htail hτ (by linarith) hJ_shift (abs_trapezoidBump_le_one x₀ a σ) hU x₀ ha'_pos hγ_pos
  have hgood : ∀ᵐ ω ∂μ, ω ∈ A → ω ∉ Bad → ∀ x ∈ Icc (x₀ - a') (x₀ + a'),
      c' ≤ Z ω ⟨t₀ + τ, ⟨by linarith, ht₀τ⟩⟩ x := by
    filter_upwards [hdom] with ω hdom_ω hωA hωBad x hx
    have hfluct : |U ω ⟨τ, right_mem_Icc.mpr hτ.le⟩ x - caloricFlow α u₀ τ x| < γ := by
      by_contra hge; push Not at hge; exact hωBad ⟨x, hx, hge⟩
    have hcal : 2 * γ ≤ caloricFlow α u₀ τ x := by
      rw [caloricFlow_of_pos hτ]
      have hsp := muellerSpreadConst_le_lineHeatPropagator_trapezoidBump hα hτ ha x₀ hx
      dsimp only [γ, u₀, σ]; linarith
    have hU_ge : γ ≤ U ω ⟨τ, right_mem_Icc.mpr hτ.le⟩ x := by linarith [(abs_le.mp hfluct.le).1]
    have hle := hdom_ω hωA ⟨τ, right_mem_Icc.mpr hτ.le⟩ x
    change c * U ω ⟨τ, right_mem_Icc.mpr hτ.le⟩ x ≤
      Z ω ⟨t₀ + τ, ⟨by linarith, ht₀τ⟩⟩ x at hle
    calc c' = c * γ := by dsimp only [c']; ring
      _ ≤ c * U ω ⟨τ, right_mem_Icc.mpr hτ.le⟩ x := mul_le_mul_of_nonneg_left hU_ge hc.le
      _ ≤ Z ω ⟨t₀ + τ, ⟨by linarith, ht₀τ⟩⟩ x := hle
  obtain ⟨A', hA'_sub, hA'_meas, hA'_compl, hA'_lb⟩ :=
    extract_adapted_barrier_event (t₁ := ⟨t₀ + τ, ⟨by linarith, ht₀τ⟩⟩) (by linarith)
      hZ_ad hA_meas hgood
  exact ⟨A', hA'_sub, hA'_meas, hA'_compl.trans (add_le_add le_rfl hBad_le), hA'_lb⟩

private lemma mueller_persistence_step.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_ad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (ht₀τ : t₀ + τ ≤ T)
    (hZ_restart : IsWholeLineMildSheSolutionRandomInit μ (shiftedFiltration ℱ t₀) τ
      (shiftedWalshIntegral J t₀) α lam (fun ω ↦ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩)
      (fun ω ↦ shiftIccPath ht₀ ht₀τ (Z ω)))
    (hZ_L4_t₀ : ∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
      MemLp (fun ω ↦ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ y) 4 μ ∧
      ∫ ω, (Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|))
    (hZ_nn_t₀ : ∀ᵐ ω ∂μ, ∀ y : ℝ, 0 ≤ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ y)
    (hcmp : ∀ {ℱ' : Filtration ℝ mΩ} {τ' : ℝ}
      {W' : (ℝ × ℝ → ℝ) → Ω → ℝ} {J' : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ' τ' W' J' → 0 < τ' →
      ∀ {u₀ : C(ℝ, ℝ)}, HasSubexpGrowth u₀ → (∀ x, 0 ≤ u₀ x) →
      ∀ {U : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
        IsWholeLineMildSheSolution μ ℱ' τ' J' α lam u₀ U →
      ∀ {Z₀ : Ω → C(ℝ, ℝ)} {Z' : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
        IsWholeLineMildSheSolutionRandomInit μ ℱ' τ' J' α lam Z₀ Z' →
        (∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
          MemLp (fun ω ↦ Z₀ ω y) 4 μ ∧ ∫ ω, (Z₀ ω y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|)) →
        (∀ᵐ ω ∂μ, ∀ y : ℝ, 0 ≤ Z₀ ω y) →
        ∀ {A : Set Ω}, MeasurableSet[ℱ' 0] A →
        (∀ᵐ ω ∂μ, ω ∈ A → ∀ y : ℝ, u₀ y ≤ Z₀ ω y) →
        ∀ᵐ ω ∂μ, ω ∈ A → ∀ (t : Icc (0 : ℝ) τ') (x : ℝ), U ω t x ≤ Z' ω t x)
    {C_st : ℝ}
    (htail : ∀ {ℱ' : Filtration ℝ mΩ} {τ' : ℝ}, 0 < τ' → τ' ≤ T →
      ∀ {W' : (ℝ × ℝ → ℝ) → Ω → ℝ} {J' : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ' τ' W' J' →
      ∀ {u₀ : C(ℝ, ℝ)}, (∀ x, |u₀ x| ≤ 1) →
      ∀ {U : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
      IsWholeLineMildSheSolution μ ℱ' τ' J' α lam u₀ U →
      ∀ {L η : ℝ}, 0 < L → 0 < η →
      μ {ω | ∃ (t : Icc (0 : ℝ) τ'), ∃ x ∈ Icc (-L) L,
        η ≤ |U ω t x - caloricFlow α u₀ t.1 x|} ≤
        ENNReal.ofReal (C_st * (1 + L) * τ' ^ 3 / η ^ 24))
    {A : Set Ω} (hA_meas : MeasurableSet[ℱ t₀] A)
    {B R c : ℝ} (hB : 0 < B) (hR : 3 * B ≤ R) (hc : 0 < c)
    (hστ : Real.sqrt (α * τ) ≤ B / 2)
    (hA_lb : ∀ᵐ ω ∂μ, ω ∈ A → ∀ y ∈ Icc (-R) R, c ≤ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ y) :
    let σ : ℝ := Real.sqrt (α * τ)
    let γ : ℝ := muellerSpreadConst / 2
    let R' : ℝ := R + σ
    let c' : ℝ := γ * c
    ∃ (A' Bad : Set Ω),
      A' ⊆ A ∧ MeasurableSet[ℱ (t₀ + τ)] A' ∧
      μ A'ᶜ ≤ μ Aᶜ + ENNReal.ofReal (C_st * (1 + R') * τ ^ 3 / γ ^ 24) ∧
      μ Bad ≤ ENNReal.ofReal (C_st * (1 + R') * τ ^ 3 / γ ^ 24) ∧
      (∀ᵐ ω ∂μ, ω ∈ A' → ∀ y ∈ Icc (-R') R',
        c' ≤ Z ω ⟨t₀ + τ, ⟨by linarith, ht₀τ⟩⟩ y) ∧
      (∀ ω, ω ∉ Bad → ω ∈ A → ∀ (s : Icc (0 : ℝ) τ), ∀ x ∈ Icc (-B) B,
        c' ≤ Z ω ⟨t₀ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ x) := by
  intro σ γ R' c'
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hα hτ)
  have hγ_pos : 0 < γ := half_pos muellerSpreadConst_pos
  have h2σR : 2 * σ ≤ R := by linarith
  have hR'_pos : 0 < R' := by dsimp only [R']; linarith
  have hJ_shift := IsLineWalshIntegralFor.shift_restrict hJ ht₀ ht₀τ
  let u₀ : C(ℝ, ℝ) := trapezoidBump 0 R σ
  obtain ⟨U, hU, _⟩ := exists_isWholeLineMildSheSolution hτ.le hJ_shift hα lam
    (hasSubexpGrowth_trapezoidBump 0 R σ)
  have hA_shift : MeasurableSet[shiftedFiltration ℱ t₀ 0] A := by
    change MeasurableSet[ℱ (t₀ + 0)] A; rwa [add_zero]
  have hlower : ∀ᵐ ω ∂μ, ω ∈ A → ∀ y : ℝ, (c • u₀) y ≤ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩ y := by
    filter_upwards [hZ_nn_t₀, hA_lb] with ω hnn hlb hωA y
    exact mul_trapezoidBump_le_of_barrier hc hnn
      (fun z hz ↦ hlb hωA z (by simpa only [zero_sub, zero_add] using hz)) y
  have hdom : ∀ᵐ ω ∂μ, ω ∈ A → ∀ (s : Icc (0 : ℝ) τ) (x : ℝ),
      c * U ω s x ≤ Z ω ⟨t₀ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ x :=
    hcmp hJ_shift hτ (hasSubexpGrowth_smul (hasSubexpGrowth_trapezoidBump 0 R σ))
      (fun y ↦ mul_nonneg hc.le (trapezoidBump_nonneg 0 R σ y))
      (IsWholeLineMildSheSolution.smul hJ_shift c hU)
      hZ_restart hZ_L4_t₀ hZ_nn_t₀ hA_shift hlower
  let Bad_st : Set Ω := {ω | ∃ (s : Icc (0 : ℝ) τ), ∃ x ∈ Icc (-R') R',
    γ ≤ |U ω s x - caloricFlow α u₀ s.1 x|}
  let Null_dom : Set Ω := {ω | ¬ (ω ∈ A → ∀ (s : Icc (0 : ℝ) τ) (x : ℝ),
    c * U ω s x ≤ Z ω ⟨t₀ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ x)}
  have hNull_dom_zero : μ Null_dom = 0 := ae_iff.mp hdom
  let Bad : Set Ω := Bad_st ∪ Null_dom
  have hBad_st_le : μ Bad_st ≤ ENNReal.ofReal (C_st * (1 + R') * τ ^ 3 / γ ^ 24) :=
    htail hτ (by linarith) hJ_shift (abs_trapezoidBump_le_one 0 R σ) hU hR'_pos hγ_pos
  have hBad_le : μ Bad ≤ ENNReal.ofReal (C_st * (1 + R') * τ ^ 3 / γ ^ 24) := by
    calc μ Bad ≤ μ Bad_st + μ Null_dom := measure_union_le _ _
      _ = μ Bad_st := by rw [hNull_dom_zero, add_zero]
      _ ≤ ENNReal.ofReal (C_st * (1 + R') * τ ^ 3 / γ ^ 24) := hBad_st_le
  have hgood_term : ∀ᵐ ω ∂μ, ω ∈ A → ω ∉ Bad → ∀ y ∈ Icc (-R') R',
      c' ≤ Z ω ⟨t₀ + τ, ⟨by linarith, ht₀τ⟩⟩ y := .of_forall fun ω hωA hωBad y hy ↦ by
    have hnot_st : ω ∉ Bad_st := fun h ↦ hωBad (Or.inl h)
    have hnot_dom : ω ∉ Null_dom := fun h ↦ hωBad (Or.inr h)
    have hfluct : |U ω ⟨τ, right_mem_Icc.mpr hτ.le⟩ y - caloricFlow α u₀ τ y| < γ := by
      by_contra hge; push Not at hge
      exact hnot_st ⟨⟨τ, right_mem_Icc.mpr hτ.le⟩, y, hy, hge⟩
    have hcal : 2 * γ ≤ caloricFlow α u₀ τ y := by
      rw [caloricFlow_of_pos hτ]
      have hsp := muellerSpreadConst_le_lineHeatPropagator_trapezoidBump hα hτ h2σR 0
        (x := y) (by simpa only [zero_sub, zero_add] using hy)
      dsimp only [γ, u₀, σ]; linarith
    have hU_ge : γ ≤ U ω ⟨τ, right_mem_Icc.mpr hτ.le⟩ y := by linarith [(abs_le.mp hfluct.le).1]
    calc c' = c * γ := by dsimp only [c']; ring
      _ ≤ c * U ω ⟨τ, right_mem_Icc.mpr hτ.le⟩ y := mul_le_mul_of_nonneg_left hU_ge hc.le
      _ ≤ Z ω ⟨t₀ + τ, ⟨by linarith, ht₀τ⟩⟩ y :=
          (not_not.mp hnot_dom) hωA ⟨τ, right_mem_Icc.mpr hτ.le⟩ y
  obtain ⟨A', hA'_sub, hA'_meas, hA'_compl, hA'_lb⟩ :=
    extract_adapted_barrier_event (t₁ := ⟨t₀ + τ, ⟨by linarith, ht₀τ⟩⟩) (by linarith)
      hZ_ad hA_meas hgood_term
  refine ⟨A', Bad, hA'_sub, hA'_meas, hA'_compl.trans (add_le_add le_rfl hBad_le), hBad_le,
    hA'_lb, fun ω hωBad hωA s x hx ↦ ?_⟩
  have hnot_st : ω ∉ Bad_st := fun h ↦ hωBad (Or.inl h)
  have hnot_dom : ω ∉ Null_dom := fun h ↦ hωBad (Or.inr h)
  have hxR' : x ∈ Icc (-R') R' := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfluct : |U ω s x - caloricFlow α u₀ s.1 x| < γ := by
    by_contra hge; push Not at hge; exact hnot_st ⟨s, x, hxR', hge⟩
  have hcal : 2 * γ ≤ caloricFlow α u₀ s.1 x := by
    have hsp := muellerSpreadConst_le_caloricFlow_trapezoidBump_wide hα hB hR s.2.1 s.2.2 hτ
      hστ hx
    dsimp only [γ, u₀, σ]; linarith
  have hU_ge : γ ≤ U ω s x := by linarith [(abs_le.mp hfluct.le).1]
  calc c' = c * γ := by dsimp only [c']; ring
    _ ≤ c * U ω s x := mul_le_mul_of_nonneg_left hU_ge hc.le
    _ ≤ Z ω ⟨t₀ + s.1, ⟨by linarith [s.2.1], by linarith [s.2.2]⟩⟩ x :=
        (not_not.mp hnot_dom) hωA s x

end SingleStepEngines

/-! ### Finite-Step Mueller Spreading and Persistence Chaining -/

section BarrierChaining

/-- **Mueller Finite-Step Spreading Phase**: given a process `Z` on `[0, T]` with Markov mild
restarts, uniform sub-exponential $L^4$ moments, almost-sure nonnegativity, and the random-init
lower-barrier comparison principle, any $\mathcal{F}_{t_{\mathrm{start}}}$-measurable event `A₀`
supporting a positive lower barrier $c_0$ on $[x_0 - a_0, x_0 + a_0]$ propagates across
$[t_{\mathrm{start}}, t_{\mathrm{end}}]$ to an $\mathcal{F}_{t_{\mathrm{end}}}$-measurable
event $E \subseteq A_0$ with $\mu(E^c) \le \mu(A_0^c) + \mathrm{ENNReal.ofReal}(\varepsilon)$
supporting a strictly positive lower barrier $c_1 > 0$ on any target interval
$[x_0 - R_{\mathrm{target}}, x_0 + R_{\mathrm{target}}]$. -/
theorem exists_mueller_spreading_event.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_ad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    (hZ_restart : ∀ {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (ht₀τ : t₀ + τ ≤ T),
      IsWholeLineMildSheSolutionRandomInit μ (shiftedFiltration ℱ t₀) τ
        (shiftedWalshIntegral J t₀) α lam (fun ω ↦ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩)
        (fun ω ↦ shiftIccPath ht₀ ht₀τ (Z ω)))
    (hZ_L4 : ∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ (t : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun ω ↦ Z ω t y) 4 μ ∧ ∫ ω, (Z ω t y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|))
    (hZ_nn : ∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (y : ℝ), 0 ≤ Z ω t y)
    (hcmp : ∀ {ℱ' : Filtration ℝ mΩ} {τ' : ℝ}
      {W' : (ℝ × ℝ → ℝ) → Ω → ℝ} {J' : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ' τ' W' J' → 0 < τ' →
      ∀ {u₀ : C(ℝ, ℝ)}, HasSubexpGrowth u₀ → (∀ x, 0 ≤ u₀ x) →
      ∀ {U : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
        IsWholeLineMildSheSolution μ ℱ' τ' J' α lam u₀ U →
      ∀ {Z₀ : Ω → C(ℝ, ℝ)} {Z' : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
        IsWholeLineMildSheSolutionRandomInit μ ℱ' τ' J' α lam Z₀ Z' →
        (∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
          MemLp (fun ω ↦ Z₀ ω y) 4 μ ∧ ∫ ω, (Z₀ ω y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|)) →
        (∀ᵐ ω ∂μ, ∀ y : ℝ, 0 ≤ Z₀ ω y) →
        ∀ {A : Set Ω}, MeasurableSet[ℱ' 0] A →
        (∀ᵐ ω ∂μ, ω ∈ A → ∀ y : ℝ, u₀ y ≤ Z₀ ω y) →
        ∀ᵐ ω ∂μ, ω ∈ A → ∀ (t : Icc (0 : ℝ) τ') (x : ℝ), U ω t x ≤ Z' ω t x)
    {t_start t_end : ℝ} (ht_start : 0 ≤ t_start) (ht_lt : t_start < t_end) (ht_end : t_end ≤ T)
    {A₀ : Set Ω} (hA₀_meas : MeasurableSet[ℱ t_start] A₀)
    {x₀ a₀ c₀ R_target ε : ℝ} (ha₀ : 0 < a₀) (hc₀ : 0 < c₀) (hR_target : 0 < R_target)
    (hε : 0 < ε)
    (hA₀_lb : ∀ᵐ ω ∂μ, ω ∈ A₀ → ∀ y ∈ Icc (x₀ - a₀) (x₀ + a₀),
      c₀ ≤ Z ω ⟨t_start, ⟨ht_start, ht_lt.le.trans ht_end⟩⟩ y) :
    ∃ c₁ > (0 : ℝ), ∃ E : Set Ω, E ⊆ A₀ ∧ MeasurableSet[ℱ t_end] E ∧
      μ Eᶜ ≤ μ A₀ᶜ + ENNReal.ofReal ε ∧
      ∀ᵐ ω ∂μ, ω ∈ E → ∀ y ∈ Icc (x₀ - R_target) (x₀ + R_target),
        c₁ ≤ Z ω ⟨t_end, ⟨ht_start.trans ht_lt.le, ht_end⟩⟩ y := by
  obtain ⟨C_sup, hC_sup, htail⟩ := exists_spatial_sup_tail_bound_mildShe.{u} hα lam hT
  obtain ⟨CL4, hCL4, aL4, haL4, hL4_all⟩ := hZ_L4
  let Δ : ℝ := t_end - t_start
  have hΔ : 0 < Δ := sub_pos.mpr ht_lt
  let γ : ℝ := muellerSpreadConst / 2
  have hγ : 0 < γ := half_pos muellerSpreadConst_pos
  let K_err : ℝ := C_sup * (1 + a₀ + Real.sqrt (α * Δ)) * Δ ^ 3 / γ ^ 24
  let M_req : ℝ := max (max 1 (4 * α * Δ / a₀ ^ 2)) (max (R_target ^ 2 / (α * Δ)) (K_err / ε))
  obtain ⟨M, hM_gt⟩ := exists_nat_gt M_req
  have hM_nat : 1 ≤ M := by
    exact_mod_cast ((le_max_left 1 _).trans (le_max_left _ _)).trans hM_gt.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_nat
  have hM_small : 4 * α * Δ / a₀ ^ 2 ≤ (M : ℝ) :=
    ((le_max_right 1 _).trans (le_max_left _ _)).trans hM_gt.le
  have hM_spread : R_target ^ 2 / (α * Δ) ≤ (M : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hM_gt.le
  have hM_err : K_err / ε ≤ (M : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hM_gt.le
  let τ : ℝ := Δ / (M : ℝ)
  have hτ : 0 < τ := div_pos hΔ hM_pos
  let σ : ℝ := Real.sqrt (α * τ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hα hτ)
  have h2σ_le : 2 * σ ≤ a₀ := by
    have h4 : 4 * (α * τ) ≤ a₀ ^ 2 := by
      dsimp only [τ]
      have hmul : 4 * α * Δ ≤ (M : ℝ) * a₀ ^ 2 := (div_le_iff₀ (sq_pos_of_pos ha₀)).mp hM_small
      rw [show 4 * (α * (Δ / (M : ℝ))) = (4 * α * Δ) / (M : ℝ) by ring, div_le_iff₀ hM_pos]
      linarith
    calc 2 * σ = Real.sqrt (4 * (α * τ)) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      _ ≤ Real.sqrt (a₀ ^ 2) := Real.sqrt_le_sqrt h4
      _ = a₀ := Real.sqrt_sq ha₀.le
  let a : ℕ → ℝ := fun k ↦ a₀ + (k : ℝ) * σ
  let c : ℕ → ℝ := fun k ↦ γ ^ k * c₀
  let t : ℕ → ℝ := fun k ↦ t_start + (k : ℝ) * τ
  have ht_mem : ∀ {k : ℕ}, k ≤ M → t k ∈ Icc (0 : ℝ) T := fun {k} hk ↦ by
    have hk_le : (k : ℝ) * τ ≤ Δ := by
      dsimp only [τ]
      rw [show (k : ℝ) * (Δ / (M : ℝ)) = ((k : ℝ) / (M : ℝ)) * Δ by ring]
      exact mul_le_of_le_one_left hΔ.le ((div_le_one hM_pos).mpr (by exact_mod_cast hk))
    exact ⟨by dsimp only [t]; positivity, by dsimp only [t, Δ] at *; linarith⟩
  let B_step : ℝ := C_sup * (1 + a M) * τ ^ 3 / γ ^ 24
  have hB_step_nn : 0 ≤ B_step := by
    have haM : 0 ≤ a M := by dsimp only [a]; positivity
    positivity
  have hind : ∀ (k : ℕ) (hk : k ≤ M),
      ∃ A : Set Ω, A ⊆ A₀ ∧ MeasurableSet[ℱ (t k)] A ∧
        μ Aᶜ ≤ μ A₀ᶜ + ENNReal.ofReal ((k : ℝ) * B_step) ∧
        ∀ᵐ ω ∂μ, ω ∈ A → ∀ y ∈ Icc (x₀ - a k) (x₀ + a k),
          c k ≤ Z ω ⟨t k, ht_mem hk⟩ y := by
    intro k
    induction k with
    | zero =>
      intro _
      have ht0 : t 0 = t_start := by simp [t]
      refine ⟨A₀, Subset.rfl, ht0.symm ▸ hA₀_meas, by simp, ?_⟩
      simpa only [a, c, t, Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul] using hA₀_lb
    | succ k ih =>
      intro hk1
      have hk : k ≤ M := Nat.le_of_succ_le hk1
      obtain ⟨A_k, hA_k_sub, hA_k_meas, hA_k_compl, hA_k_lb⟩ := ih hk
      have htk_nn : 0 ≤ t k := (ht_mem hk).1
      have htk_next : t k + τ = t (k + 1) := by dsimp only [t]; push_cast; ring
      have htk_le : t k + τ ≤ T := htk_next.symm ▸ (ht_mem hk1).2
      have hkσ : 0 ≤ (k : ℝ) * σ := mul_nonneg (Nat.cast_nonneg k) hσ_pos.le
      have ha_k : 2 * σ ≤ a k := h2σ_le.trans (by dsimp only [a]; linarith)
      have hZ_nn_k : ∀ᵐ ω ∂μ, ∀ y : ℝ, 0 ≤ Z ω ⟨t k, ⟨htk_nn, by linarith⟩⟩ y :=
        hZ_nn.mono fun ω hω y ↦ hω ⟨t k, ⟨htk_nn, by linarith⟩⟩ y
      obtain ⟨A_next, hA_next_sub, hA_next_meas, hA_next_compl, hA_next_lb⟩ :=
        mueller_spreading_step.{u} hα hJ hZ_ad htk_nn hτ htk_le
          (hZ_restart htk_nn hτ htk_le)
          ⟨CL4, hCL4, aL4, haL4, fun y ↦ hL4_all ⟨t k, ⟨htk_nn, by linarith⟩⟩ y⟩
          hZ_nn_k hcmp (fun {ℱ' τ'} hτ' hτ'T {W' J'} hJ' {u₀} hu₀ {U} hU x₀' {L η} hL hη ↦
            htail hτ' hτ'T hJ' hu₀ hU x₀' hL hη)
          hA_k_meas (mul_pos (pow_pos hγ k) hc₀) ha_k hA_k_lb
      have ha_next_eq : a k + σ = a (k + 1) := by dsimp only [a]; push_cast; ring
      have hc_next_eq : γ * c k = c (k + 1) := by dsimp only [c]; rw [pow_succ']; ring
      have ha_le_aM : a k + σ ≤ a M := by
        rw [ha_next_eq]; dsimp only [a]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ)) hσ_pos.le)
      have hstep_le : C_sup * (1 + (a k + σ)) * τ ^ 3 / γ ^ 24 ≤ B_step := by
        dsimp only [B_step]; gcongr
      refine ⟨A_next, hA_next_sub.trans hA_k_sub, htk_next ▸ hA_next_meas, ?_, ?_⟩
      · calc μ A_nextᶜ
            ≤ μ A_kᶜ + ENNReal.ofReal (C_sup * (1 + (a k + σ)) * τ ^ 3 / γ ^ 24) := hA_next_compl
          _ ≤ (μ A₀ᶜ + ENNReal.ofReal ((k : ℝ) * B_step)) + ENNReal.ofReal B_step :=
              add_le_add hA_k_compl (ENNReal.ofReal_le_ofReal hstep_le)
          _ = μ A₀ᶜ + (ENNReal.ofReal ((k : ℝ) * B_step) + ENNReal.ofReal B_step) := add_assoc _ _ _
          _ = μ A₀ᶜ + ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * B_step) := by
              rw [← ENNReal.ofReal_add (by positivity) hB_step_nn]; congr 2; push_cast; ring
      · filter_upwards [hA_next_lb] with ω hω hωA' y hy
        rw [← hc_next_eq]
        have hy' : y ∈ Icc (x₀ - (a k + σ)) (x₀ + (a k + σ)) := by rwa [ha_next_eq]
        simpa only [htk_next] using hω hωA' y hy'
  obtain ⟨E, hE_sub, hE_meas, hE_compl, hE_lb⟩ := hind M le_rfl
  have htM : t M = t_end := by dsimp only [t, τ, Δ]; field_simp [hM_pos.ne']; ring
  have haM_ge : R_target ≤ a M := by
    have haM_eq : a M = a₀ + Real.sqrt ((M : ℝ) * (α * Δ)) := by
      dsimp only [a, σ, τ]; rw [mul_sqrt_div_nat_eq hα hΔ hM_nat]
    rw [haM_eq]
    have hsq : R_target ^ 2 ≤ (M : ℝ) * (α * Δ) := (div_le_iff₀ (mul_pos hα hΔ)).mp hM_spread
    have hrt : R_target ≤ Real.sqrt ((M : ℝ) * (α * Δ)) := by
      calc R_target = Real.sqrt (R_target ^ 2) := (Real.sqrt_sq hR_target.le).symm
        _ ≤ Real.sqrt ((M : ℝ) * (α * Δ)) := Real.sqrt_le_sqrt hsq
    linarith
  have hMB_le : (M : ℝ) * B_step ≤ ε :=
    step_tail_sum_le hC_sup.le ha₀.le hα hΔ hγ hε hM_nat hM_err
  refine ⟨c M, mul_pos (pow_pos hγ M) hc₀, E, hE_sub, htM ▸ hE_meas,
    hE_compl.trans (add_le_add le_rfl (ENNReal.ofReal_le_ofReal hMB_le)), ?_⟩
  filter_upwards [hE_lb] with ω hω hωE y hy
  have hy' : y ∈ Icc (x₀ - a M) (x₀ + a M) := ⟨by linarith [hy.1], by linarith [hy.2]⟩
  simpa only [htM] using hω hωE y hy'

/-- **Mueller Finite-Step Persistence Phase**: given a process `Z` on `[0, T]` with Markov mild
restarts, uniform sub-exponential $L^4$ moments, almost-sure nonnegativity, and the random-init
lower-barrier comparison principle, any $\mathcal{F}_{t_{\mathrm{start}}}$-measurable event `A₀`
supporting a positive lower barrier $c_0$ on $[-3B, 3B]$ persists across
$[t_{\mathrm{start}}, t_{\mathrm{end}}] \times [-B, B]$ at a strictly positive level $c_1 > 0$
outside a set of measure at most $\mu(A_0^c) + \mathrm{ENNReal.ofReal}(\varepsilon)$. -/
theorem exists_mueller_persistence_barrier.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ_ad : ∀ (t : Icc (0 : ℝ) T) (x : ℝ), ∃ Y, Measurable[ℱ t.1] Y ∧ (fun ω ↦ Z ω t x) =ᵐ[μ] Y)
    (hZ_restart : ∀ {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (ht₀τ : t₀ + τ ≤ T),
      IsWholeLineMildSheSolutionRandomInit μ (shiftedFiltration ℱ t₀) τ
        (shiftedWalshIntegral J t₀) α lam (fun ω ↦ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩)
        (fun ω ↦ shiftIccPath ht₀ ht₀τ (Z ω)))
    (hZ_L4 : ∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ (t : Icc (0 : ℝ) T) (y : ℝ),
      MemLp (fun ω ↦ Z ω t y) 4 μ ∧ ∫ ω, (Z ω t y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|))
    (hZ_nn : ∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (y : ℝ), 0 ≤ Z ω t y)
    (hcmp : ∀ {ℱ' : Filtration ℝ mΩ} {τ' : ℝ}
      {W' : (ℝ × ℝ → ℝ) → Ω → ℝ} {J' : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ' τ' W' J' → 0 < τ' →
      ∀ {u₀ : C(ℝ, ℝ)}, HasSubexpGrowth u₀ → (∀ x, 0 ≤ u₀ x) →
      ∀ {U : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
        IsWholeLineMildSheSolution μ ℱ' τ' J' α lam u₀ U →
      ∀ {Z₀ : Ω → C(ℝ, ℝ)} {Z' : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
        IsWholeLineMildSheSolutionRandomInit μ ℱ' τ' J' α lam Z₀ Z' →
        (∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
          MemLp (fun ω ↦ Z₀ ω y) 4 μ ∧ ∫ ω, (Z₀ ω y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|)) →
        (∀ᵐ ω ∂μ, ∀ y : ℝ, 0 ≤ Z₀ ω y) →
        ∀ {A : Set Ω}, MeasurableSet[ℱ' 0] A →
        (∀ᵐ ω ∂μ, ω ∈ A → ∀ y : ℝ, u₀ y ≤ Z₀ ω y) →
        ∀ᵐ ω ∂μ, ω ∈ A → ∀ (t : Icc (0 : ℝ) τ') (x : ℝ), U ω t x ≤ Z' ω t x)
    {t_start t_end : ℝ} (ht_start : 0 ≤ t_start) (ht_lt : t_start < t_end) (ht_end : t_end ≤ T)
    {A₀ : Set Ω} (hA₀_meas : MeasurableSet[ℱ t_start] A₀)
    {B c₀ ε : ℝ} (hB : 0 < B) (hc₀ : 0 < c₀) (hε : 0 < ε)
    (hA₀_lb : ∀ᵐ ω ∂μ, ω ∈ A₀ → ∀ y ∈ Icc (-(3 * B)) (3 * B),
      c₀ ≤ Z ω ⟨t_start, ⟨ht_start, ht_lt.le.trans ht_end⟩⟩ y) :
    ∃ c₁ > (0 : ℝ),
      μ {ω | ¬ ∀ (t : Icc (0 : ℝ) T), t_start ≤ t.1 → t.1 ≤ t_end →
        ∀ x ∈ Icc (-B) B, c₁ ≤ Z ω t x} ≤ μ A₀ᶜ + ENNReal.ofReal ε := by
  obtain ⟨C_st, hC_st, htail⟩ := exists_spaceTime_sup_tail_bound_mildShe.{u} hα lam hT
  obtain ⟨CL4, hCL4, aL4, haL4, hL4_all⟩ := hZ_L4
  let Δ : ℝ := t_end - t_start
  have hΔ : 0 < Δ := sub_pos.mpr ht_lt
  let γ : ℝ := muellerSpreadConst / 2
  have hγ : 0 < γ := half_pos muellerSpreadConst_pos
  have hγ_le_one : γ ≤ 1 := muellerSpreadConst_div_two_le_one
  let K_err : ℝ := (2 * C_st) * (1 + 3 * B + Real.sqrt (α * Δ)) * Δ ^ 3 / γ ^ 24
  let M_req : ℝ := max (max 1 (4 * α * Δ / B ^ 2)) (K_err / ε)
  obtain ⟨M, hM_gt⟩ := exists_nat_gt M_req
  have hM_nat : 1 ≤ M := by
    exact_mod_cast ((le_max_left 1 _).trans (le_max_left _ _)).trans hM_gt.le
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_nat
  have hM_small : 4 * α * Δ / B ^ 2 ≤ (M : ℝ) :=
    ((le_max_right 1 _).trans (le_max_left _ _)).trans hM_gt.le
  have hM_err : K_err / ε ≤ (M : ℝ) := (le_max_right _ _).trans hM_gt.le
  let τ : ℝ := Δ / (M : ℝ)
  have hτ : 0 < τ := div_pos hΔ hM_pos
  let σ : ℝ := Real.sqrt (α * τ)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hα hτ)
  have hσ_le : σ ≤ B / 2 := by
    have hsq : α * τ ≤ (B / 2) ^ 2 := by
      dsimp only [τ]
      have hmul : 4 * α * Δ ≤ (M : ℝ) * B ^ 2 := (div_le_iff₀ (sq_pos_of_pos hB)).mp hM_small
      rw [show α * (Δ / (M : ℝ)) = (α * Δ) / (M : ℝ) by ring, div_le_iff₀ hM_pos]
      nlinarith
    calc σ = Real.sqrt (α * τ) := rfl
      _ ≤ Real.sqrt ((B / 2) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = B / 2 := Real.sqrt_sq (by positivity)
  let R : ℕ → ℝ := fun k ↦ 3 * B + (k : ℝ) * σ
  let c : ℕ → ℝ := fun k ↦ γ ^ k * c₀
  let t : ℕ → ℝ := fun k ↦ t_start + (k : ℝ) * τ
  have ht_mem : ∀ {k : ℕ}, k ≤ M → t k ∈ Icc (0 : ℝ) T := fun {k} hk ↦ by
    have hk_le : (k : ℝ) * τ ≤ Δ := by
      dsimp only [τ]
      rw [show (k : ℝ) * (Δ / (M : ℝ)) = ((k : ℝ) / (M : ℝ)) * Δ by ring]
      exact mul_le_of_le_one_left hΔ.le ((div_le_one hM_pos).mpr (by exact_mod_cast hk))
    exact ⟨by dsimp only [t]; positivity, by dsimp only [t, Δ] at *; linarith⟩
  let B_step : ℝ := C_st * (1 + R M) * τ ^ 3 / γ ^ 24
  have hB_step_nn : 0 ≤ B_step := by
    have hRM : 0 ≤ R M := by dsimp only [R]; positivity
    positivity
  have hind : ∀ (k : ℕ) (hk : k ≤ M),
      ∃ (A F : Set Ω), A ⊆ A₀ ∧ MeasurableSet[ℱ (t k)] A ∧
        μ Aᶜ ≤ μ A₀ᶜ + ENNReal.ofReal ((k : ℝ) * B_step) ∧
        μ F ≤ ENNReal.ofReal ((k : ℝ) * B_step) ∧
        (∀ᵐ ω ∂μ, ω ∈ A → ∀ y ∈ Icc (-(R k)) (R k), c k ≤ Z ω ⟨t k, ht_mem hk⟩ y) ∧
        (∀ ω, ω ∉ F → ω ∈ A → ∀ (s : Icc (0 : ℝ) T), t_start ≤ s.1 → s.1 ≤ t k →
          ∀ x ∈ Icc (-B) B, c k ≤ Z ω s x) := by
    intro k
    induction k with
    | zero =>
      intro _
      have ht0 : t 0 = t_start := by simp [t]
      let F₀ : Set Ω := {ω | ¬ (ω ∈ A₀ → ∀ y ∈ Icc (-(3 * B)) (3 * B),
        c₀ ≤ Z ω ⟨t_start, ⟨ht_start, ht_lt.le.trans ht_end⟩⟩ y)}
      have hF₀_zero : μ F₀ = 0 := ae_iff.mp hA₀_lb
      refine ⟨A₀, F₀, Subset.rfl, ht0.symm ▸ hA₀_meas, by simp, by simp [hF₀_zero],
        by simpa only [R, c, t, Nat.cast_zero, zero_mul, add_zero, pow_zero, one_mul] using hA₀_lb,
        fun ω hωF hωA s hs1 hs2 x hx ↦ ?_⟩
      have hs_eq : s = ⟨t_start, ⟨ht_start, ht_lt.le.trans ht_end⟩⟩ := by
        apply Subtype.ext; rw [ht0] at hs2; linarith
      have hx3 : x ∈ Icc (-(3 * B)) (3 * B) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      simpa only [c, pow_zero, one_mul, hs_eq] using (not_not.mp hωF) hωA x hx3
    | succ k ih =>
      intro hk1
      have hk : k ≤ M := Nat.le_of_succ_le hk1
      obtain ⟨A_k, F_k, hA_k_sub, hA_k_meas, hA_k_compl, hF_k_le, hA_k_lb, hF_k_good⟩ := ih hk
      have htk_nn : 0 ≤ t k := (ht_mem hk).1
      have htk_next : t k + τ = t (k + 1) := by dsimp only [t]; push_cast; ring
      have htk_le : t k + τ ≤ T := htk_next.symm ▸ (ht_mem hk1).2
      have hkσ : 0 ≤ (k : ℝ) * σ := mul_nonneg (Nat.cast_nonneg k) hσ_pos.le
      have hRk_ge : 3 * B ≤ R k := by dsimp only [R]; linarith
      have hZ_nn_k : ∀ᵐ ω ∂μ, ∀ y : ℝ, 0 ≤ Z ω ⟨t k, ⟨htk_nn, by linarith⟩⟩ y :=
        hZ_nn.mono fun ω hω y ↦ hω ⟨t k, ⟨htk_nn, by linarith⟩⟩ y
      obtain ⟨A_next, Bad_k, hA_next_sub, hA_next_meas, hA_next_compl, hBad_k_le, hA_next_lb,
          hBad_k_good⟩ :=
        mueller_persistence_step.{u} hα hJ hZ_ad htk_nn hτ htk_le
          (hZ_restart htk_nn hτ htk_le)
          ⟨CL4, hCL4, aL4, haL4, fun y ↦ hL4_all ⟨t k, ⟨htk_nn, by linarith⟩⟩ y⟩
          hZ_nn_k hcmp (fun {ℱ' τ'} hτ' hτ'T {W' J'} hJ' {u₀} hu₀ {U} hU {L η} hL hη ↦
            htail hτ' hτ'T hJ' hu₀ hU hL hη)
          hA_k_meas hB hRk_ge (mul_pos (pow_pos hγ k) hc₀) hσ_le hA_k_lb
      have hR_next_eq : R k + σ = R (k + 1) := by dsimp only [R]; push_cast; ring
      have hc_next_eq : γ * c k = c (k + 1) := by dsimp only [c]; rw [pow_succ']; ring
      have hR_le_RM : R k + σ ≤ R M := by
        rw [hR_next_eq]; dsimp only [R]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
          (by exact_mod_cast hk1 : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ)) hσ_pos.le)
      have hstep_le : C_st * (1 + (R k + σ)) * τ ^ 3 / γ ^ 24 ≤ B_step := by
        dsimp only [B_step]; gcongr
      refine ⟨A_next, F_k ∪ Bad_k, hA_next_sub.trans hA_k_sub, htk_next ▸ hA_next_meas, ?_, ?_,
        ?_, ?_⟩
      · calc μ A_nextᶜ
            ≤ μ A_kᶜ + ENNReal.ofReal (C_st * (1 + (R k + σ)) * τ ^ 3 / γ ^ 24) := hA_next_compl
          _ ≤ (μ A₀ᶜ + ENNReal.ofReal ((k : ℝ) * B_step)) + ENNReal.ofReal B_step :=
              add_le_add hA_k_compl (ENNReal.ofReal_le_ofReal hstep_le)
          _ = μ A₀ᶜ + (ENNReal.ofReal ((k : ℝ) * B_step) + ENNReal.ofReal B_step) := add_assoc _ _ _
          _ = μ A₀ᶜ + ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * B_step) := by
              rw [← ENNReal.ofReal_add (by positivity) hB_step_nn]; congr 2; push_cast; ring
      · calc μ (F_k ∪ Bad_k)
            ≤ μ F_k + μ Bad_k := measure_union_le _ _
          _ ≤ ENNReal.ofReal ((k : ℝ) * B_step) + ENNReal.ofReal B_step :=
              add_le_add hF_k_le (hBad_k_le.trans (ENNReal.ofReal_le_ofReal hstep_le))
          _ = ENNReal.ofReal (((k + 1 : ℕ) : ℝ) * B_step) := by
              rw [← ENNReal.ofReal_add (by positivity) hB_step_nn]; congr 1; push_cast; ring
      · filter_upwards [hA_next_lb] with ω hω hωA' y hy
        rw [← hc_next_eq]
        have hy' : y ∈ Icc (-(R k + σ)) (R k + σ) := by rwa [hR_next_eq]
        simpa only [htk_next] using hω hωA' y hy'
      · intro ω hωF hωA' s hs1 hs2 x hx
        have hωFk : ω ∉ F_k := fun h ↦ hωF (Or.inl h)
        have hωBad : ω ∉ Bad_k := fun h ↦ hωF (Or.inr h)
        have hωAk : ω ∈ A_k := hA_next_sub hωA'
        by_cases hle : s.1 ≤ t k
        · have hck := hF_k_good ω hωFk hωAk s hs1 hle x hx
          have hck_pos : 0 < c k := mul_pos (pow_pos hγ k) hc₀
          rw [← hc_next_eq]
          exact (mul_le_of_le_one_left hck_pos.le hγ_le_one).trans hck
        · push Not at hle
          let u : Icc (0 : ℝ) τ := ⟨s.1 - t k, ⟨by linarith, by linarith⟩⟩
          have hu_eq : (⟨t k + u.1, ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩ : Icc (0 : ℝ) T) =
              s := Subtype.ext (by dsimp only [u]; ring)
          rw [← hc_next_eq, ← hu_eq]
          exact hBad_k_good ω hωBad hωAk u x hx
  obtain ⟨A_M, F_M, _, _, hAM_compl, hFM_le, _, hFM_good⟩ := hind M le_rfl
  have htM : t M = t_end := by dsimp only [t, τ, Δ]; field_simp [hM_pos.ne']; ring
  have h2MB_le : 2 * ((M : ℝ) * B_step) ≤ ε := by
    have hst := step_tail_sum_le (C_const := 2 * C_st) (r₀ := 3 * B) (by positivity)
      (by positivity) hα hΔ hγ hε hM_nat hM_err
    refine le_trans (le_of_eq ?_) hst
    dsimp only [B_step, R, σ, τ]; ring
  refine ⟨c M, mul_pos (pow_pos hγ M) hc₀, ?_⟩
  have hsub : {ω | ¬ ∀ (s : Icc (0 : ℝ) T), t_start ≤ s.1 → s.1 ≤ t_end →
      ∀ x ∈ Icc (-B) B, c M ≤ Z ω s x} ⊆ A_Mᶜ ∪ F_M := by
    intro ω hω
    by_contra hnot
    rw [mem_union, not_or, mem_compl_iff, not_not] at hnot
    exact hω (fun s hs1 hs2 x hx ↦ hFM_good ω hnot.2 hnot.1 s hs1 (htM.symm ▸ hs2) x hx)
  calc μ {ω | ¬ ∀ (s : Icc (0 : ℝ) T), t_start ≤ s.1 → s.1 ≤ t_end →
        ∀ x ∈ Icc (-B) B, c M ≤ Z ω s x}
      ≤ μ (A_Mᶜ ∪ F_M) := measure_mono hsub
    _ ≤ μ A_Mᶜ + μ F_M := measure_union_le _ _
    _ ≤ (μ A₀ᶜ + ENNReal.ofReal ((M : ℝ) * B_step)) + ENNReal.ofReal ((M : ℝ) * B_step) :=
        add_le_add hAM_compl hFM_le
    _ = μ A₀ᶜ + ENNReal.ofReal (2 * ((M : ℝ) * B_step)) := by
        rw [add_assoc, ← ENNReal.ofReal_add (by positivity) (by positivity), two_mul]
    _ ≤ μ A₀ᶜ + ENNReal.ofReal ε := add_le_add le_rfl (ENNReal.ofReal_le_ofReal h2MB_le)

/-- **Compact-Box Positive Lower Barrier from Lower-Barrier Comparison**: for any whole-line mild
SHE solution `Z` with nonnegative, not identically zero, continuous sub-exponential initial datum
`z₀`, assuming the random-init lower-barrier comparison principle `hcmp`, every compact box
$[\delta, T] \times [-B, B]$ ($0 < \delta \le T$, $B > 0$) admits for every $\varepsilon > 0$ a
level $c > 0$ such that $\mu\{\neg\forall t \in [\delta, T], \forall x \in [-B, B], c \le
Z(t, x)\} \le \mathrm{ENNReal.ofReal}(\varepsilon)$. -/
theorem exists_mueller_compact_lower_barrier_of_comparison.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀_sub : HasSubexpGrowth z₀) (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x)
    (hz₀_pos : ∃ x₀ : ℝ, 0 < z₀ x₀)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    (hcmp : ∀ {ℱ' : Filtration ℝ mΩ} {τ' : ℝ}
      {W' : (ℝ × ℝ → ℝ) → Ω → ℝ} {J' : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ' τ' W' J' → 0 < τ' →
      ∀ {u₀ : C(ℝ, ℝ)}, HasSubexpGrowth u₀ → (∀ x, 0 ≤ u₀ x) →
      ∀ {U : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
        IsWholeLineMildSheSolution μ ℱ' τ' J' α lam u₀ U →
      ∀ {Z₀ : Ω → C(ℝ, ℝ)} {Z' : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
        IsWholeLineMildSheSolutionRandomInit μ ℱ' τ' J' α lam Z₀ Z' →
        (∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
          MemLp (fun ω ↦ Z₀ ω y) 4 μ ∧ ∫ ω, (Z₀ ω y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|)) →
        (∀ᵐ ω ∂μ, ∀ y : ℝ, 0 ≤ Z₀ ω y) →
        ∀ {A : Set Ω}, MeasurableSet[ℱ' 0] A →
        (∀ᵐ ω ∂μ, ω ∈ A → ∀ y : ℝ, u₀ y ≤ Z₀ ω y) →
        ∀ᵐ ω ∂μ, ω ∈ A → ∀ (t : Icc (0 : ℝ) τ') (x : ℝ), U ω t x ≤ Z' ω t x)
    {δ B ε : ℝ} (hδ : 0 < δ) (hδT : δ ≤ T) (hB : 0 < B) (hε : 0 < ε) :
    ∃ c > (0 : ℝ),
      μ {ω | ¬ ∀ (t : Icc (0 : ℝ) T), δ ≤ t.1 → ∀ x ∈ Icc (-B) B, c ≤ Z ω t x} ≤
        ENNReal.ofReal ε := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  have hZ_L4 := exists_L4_subexp_bound_of_isWholeLineMildSheSolution hT.le hJ hα lam hz₀_sub hZ
  have hZ_nn : ∀ᵐ ω ∂μ, ∀ (t : Icc (0 : ℝ) T) (y : ℝ), 0 ≤ Z ω t y := by
    obtain ⟨C₀, hC₀, κ, hκ, hbd₀⟩ := (hasSubexpGrowth_iff z₀).mp hz₀_sub
    have hL4_z₀ : ∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
        MemLp (fun _ : Ω ↦ z₀ y) 4 μ ∧ ∫ _ : Ω, (z₀ y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|) := by
      refine ⟨C₀ ^ 4, by positivity, 4 * κ, by positivity, fun y ↦ ⟨memLp_const _, ?_⟩⟩
      rw [integral_const, probReal_univ, smul_eq_mul, one_mul]
      have hpow := pow_le_pow_left₀ (abs_nonneg _) (hbd₀ y) 4
      rw [mul_pow, ← Real.exp_nat_mul] at hpow
      have h4 : |z₀ y| ^ 4 = (z₀ y) ^ 4 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]
      rw [h4] at hpow
      exact hpow.trans_eq (by congr 2; push_cast; ring)
    have h0 := hcmp hJ hT (u₀ := 0) hasSubexpGrowth_zero (fun _ ↦ le_rfl)
      (isWholeLineMildSheSolution_zero_init hJ) (IsWholeLineMildSheSolution.toRandomInit hZ)
      hL4_z₀ (.of_forall fun _ ↦ hz₀_nn)
      (A := univ) MeasurableSet.univ (.of_forall fun _ _ y ↦ hz₀_nn y)
    filter_upwards [h0] with ω hω t y
    exact hω (mem_univ ω) t y
  have hZ_restart : ∀ {t₀ τ : ℝ} (ht₀ : 0 ≤ t₀) (hτ : 0 < τ) (ht₀τ : t₀ + τ ≤ T),
      IsWholeLineMildSheSolutionRandomInit μ (shiftedFiltration ℱ t₀) τ
        (shiftedWalshIntegral J t₀) α lam (fun ω ↦ Z ω ⟨t₀, ⟨ht₀, by linarith⟩⟩)
        (fun ω ↦ shiftIccPath ht₀ ht₀τ (Z ω)) := fun ht₀ hτ ht₀τ ↦
    IsWholeLineMildSheSolution.markov_restart hJ hα hz₀_sub hZ ht₀ hτ.le ht₀τ
  obtain ⟨x₀, hx₀⟩ := hz₀_pos
  let c₀ : ℝ := z₀ x₀ / 2
  have hc₀ : 0 < c₀ := half_pos hx₀
  obtain ⟨r₀, hr₀_pos, hr₀⟩ :=
    Metric.continuousAt_iff.mp (z₀.continuous.continuousAt (x := x₀)) c₀ hc₀
  let a₀ : ℝ := r₀ / 2
  have ha₀ : 0 < a₀ := half_pos hr₀_pos
  have hA₀_lb : ∀ᵐ ω ∂μ, ω ∈ (univ : Set Ω) → ∀ y ∈ Icc (x₀ - a₀) (x₀ + a₀),
      c₀ ≤ Z ω ⟨0, ⟨le_rfl, hδ.le.trans hδT⟩⟩ y := .of_forall fun ω _ y hy ↦ by
    rw [hZ.init ⟨le_rfl, hδ.le.trans hδT⟩ ω y]
    have hdist : dist y x₀ < r₀ := by
      rw [Real.dist_eq]
      have habs : |y - x₀| ≤ a₀ := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      dsimp only [a₀] at habs; linarith
    have hz := hr₀ hdist
    rw [Real.dist_eq] at hz
    have h1 := (abs_le.mp hz.le).1
    dsimp only [c₀] at h1 ⊢; linarith
  rcases eq_or_lt_of_le hδT with rfl | hδ_lt
  · obtain ⟨c₁, hc₁, E, _, _, hE_compl, hE_lb⟩ :=
      exists_mueller_spreading_event.{u} hα hT hJ hZ.adapted hZ_restart hZ_L4 hZ_nn hcmp
        le_rfl hδ le_rfl MeasurableSet.univ ha₀ hc₀ (by positivity : 0 < B + |x₀|) hε hA₀_lb
    refine ⟨c₁, hc₁, ?_⟩
    let Null : Set Ω := {ω | ¬ (ω ∈ E → ∀ y ∈ Icc (x₀ - (B + |x₀|)) (x₀ + (B + |x₀|)),
      c₁ ≤ Z ω ⟨δ, ⟨hδ.le, le_rfl⟩⟩ y)}
    have hNull_zero : μ Null = 0 := ae_iff.mp hE_lb
    have hsub : {ω | ¬ ∀ (t : Icc (0 : ℝ) δ), δ ≤ t.1 → ∀ x ∈ Icc (-B) B, c₁ ≤ Z ω t x} ⊆
        Eᶜ ∪ Null := by
      intro ω hω
      by_contra hnot
      rw [mem_union, not_or, mem_compl_iff, not_not] at hnot
      refine hω fun t ht x hx ↦ ?_
      have ht_eq : t = ⟨δ, ⟨hδ.le, le_rfl⟩⟩ := Subtype.ext (le_antisymm t.2.2 ht)
      rw [ht_eq]
      have hx' : x ∈ Icc (x₀ - (B + |x₀|)) (x₀ + (B + |x₀|)) :=
        ⟨by linarith [hx.1, le_abs_self x₀], by linarith [hx.2, neg_le_abs x₀]⟩
      exact (not_not.mp hnot.2) hnot.1 x hx'
    calc μ {ω | ¬ ∀ (t : Icc (0 : ℝ) δ), δ ≤ t.1 → ∀ x ∈ Icc (-B) B, c₁ ≤ Z ω t x}
        ≤ μ (Eᶜ ∪ Null) := measure_mono hsub
      _ ≤ μ Eᶜ + μ Null := measure_union_le _ _
      _ = μ Eᶜ := by rw [hNull_zero, add_zero]
      _ ≤ μ (univ : Set Ω)ᶜ + ENNReal.ofReal ε := hE_compl
      _ = ENNReal.ofReal ε := by simp
  · obtain ⟨c_δ, hc_δ, E, _, hE_meas, hE_compl, hE_lb⟩ :=
      exists_mueller_spreading_event.{u} hα hT hJ hZ.adapted hZ_restart hZ_L4 hZ_nn hcmp
        le_rfl hδ hδ_lt.le MeasurableSet.univ ha₀ hc₀ (by positivity : 0 < 3 * B + |x₀|)
        (half_pos hε) hA₀_lb
    have hE_lb3 : ∀ᵐ ω ∂μ, ω ∈ E → ∀ y ∈ Icc (-(3 * B)) (3 * B),
        c_δ ≤ Z ω ⟨δ, ⟨hδ.le, hδ_lt.le.trans le_rfl⟩⟩ y :=
      hE_lb.mono fun ω hω hωE y hy ↦ hω hωE y
        ⟨by linarith [hy.1, le_abs_self x₀], by linarith [hy.2, neg_le_abs x₀]⟩
    obtain ⟨c₁, hc₁, hpers⟩ :=
      exists_mueller_persistence_barrier.{u} hα hT hJ hZ.adapted hZ_restart hZ_L4 hZ_nn hcmp
        hδ.le hδ_lt le_rfl hE_meas hB hc_δ (half_pos hε) hE_lb3
    refine ⟨c₁, hc₁, ?_⟩
    have heq : {ω | ¬ ∀ (t : Icc (0 : ℝ) T), δ ≤ t.1 → ∀ x ∈ Icc (-B) B, c₁ ≤ Z ω t x} =
        {ω | ¬ ∀ (t : Icc (0 : ℝ) T), δ ≤ t.1 → t.1 ≤ T → ∀ x ∈ Icc (-B) B, c₁ ≤ Z ω t x} :=
      Set.ext fun ω ↦ by
        simp only [mem_ofPred_eq]
        exact not_congr ⟨fun h t ht _ x hx ↦ h t ht x hx, fun h t ht x hx ↦ h t ht t.2.2 x hx⟩
    rw [heq]
    calc μ {ω | ¬ ∀ (t : Icc (0 : ℝ) T), δ ≤ t.1 → t.1 ≤ T → ∀ x ∈ Icc (-B) B, c₁ ≤ Z ω t x}
        ≤ μ Eᶜ + ENNReal.ofReal (ε / 2) := hpers
      _ ≤ (μ (univ : Set Ω)ᶜ + ENNReal.ofReal (ε / 2)) + ENNReal.ofReal (ε / 2) :=
          add_le_add hE_compl le_rfl
      _ = ENNReal.ofReal ε := by
          simp only [compl_univ, measure_empty, zero_add]
          rw [← ENNReal.ofReal_add (half_pos hε).le (half_pos hε).le, add_halves]

/-- **Mueller Strict Positivity for Whole-Line Mild SHE (Conditional on Comparison)**: for any
diffusivity $\alpha > 0$, horizon $T > 0$, causal space-time Walsh integral $J$, coupling
$\lambda \in \mathbb{R}$, nonnegative not identically zero continuous sub-exponential initial datum
$z_0$, and whole-line mild SHE solution `Z`, the random-init lower-barrier comparison principle
`hcmp` implies that `restrictContinuousToPos T (Z ω)` is almost surely strictly positive on
$(0, T] \times \mathbb{R}$ (`IsStrictPositivePath`). -/
theorem wholeLine_mildShe_strict_positivity_of_comparison.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T α lam : ℝ} (hα : 0 < α) (hT : 0 < T)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J)
    {z₀ : C(ℝ, ℝ)} (hz₀_sub : HasSubexpGrowth z₀) (hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x)
    (hz₀_pos : ∃ x₀ : ℝ, 0 < z₀ x₀)
    {Z : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))}
    (hZ : IsWholeLineMildSheSolution μ ℱ T J α lam z₀ Z)
    (hcmp : ∀ {ℱ' : Filtration ℝ mΩ} {τ' : ℝ}
      {W' : (ℝ × ℝ → ℝ) → Ω → ℝ} {J' : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ},
      IsLineWalshIntegralFor μ ℱ' τ' W' J' → 0 < τ' →
      ∀ {u₀ : C(ℝ, ℝ)}, HasSubexpGrowth u₀ → (∀ x, 0 ≤ u₀ x) →
      ∀ {U : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
        IsWholeLineMildSheSolution μ ℱ' τ' J' α lam u₀ U →
      ∀ {Z₀ : Ω → C(ℝ, ℝ)} {Z' : Ω → C(Icc (0 : ℝ) τ', C(ℝ, ℝ))},
        IsWholeLineMildSheSolutionRandomInit μ ℱ' τ' J' α lam Z₀ Z' →
        (∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
          MemLp (fun ω ↦ Z₀ ω y) 4 μ ∧ ∫ ω, (Z₀ ω y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|)) →
        (∀ᵐ ω ∂μ, ∀ y : ℝ, 0 ≤ Z₀ ω y) →
        ∀ {A : Set Ω}, MeasurableSet[ℱ' 0] A →
        (∀ᵐ ω ∂μ, ω ∈ A → ∀ y : ℝ, u₀ y ≤ Z₀ ω y) →
        ∀ᵐ ω ∂μ, ω ∈ A → ∀ (t : Icc (0 : ℝ) τ') (x : ℝ), U ω t x ≤ Z' ω t x) :
    ∀ᵐ ω ∂μ, IsStrictPositivePath (restrictContinuousToPos T (Z ω)) := by
  have hbox : ∀ (n m : ℕ), ∀ᵐ ω ∂μ,
      ∀ (t : Icc (0 : ℝ) T), T / ((n : ℝ) + 2) ≤ t.1 →
        ∀ x ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), 0 < Z ω t x := fun n m ↦ by
    rw [ae_iff]
    refine ennreal_eq_zero_of_forall_pos_le fun ε hε ↦ ?_
    have hδ_pos : 0 < T / ((n : ℝ) + 2) := by positivity
    have hδ_le : T / ((n : ℝ) + 2) ≤ T := div_le_self hT.le (by linarith)
    have hB_pos : 0 < (m : ℝ) + 1 := by positivity
    obtain ⟨c, hc, hle⟩ := exists_mueller_compact_lower_barrier_of_comparison.{u} hα hT hJ
      hz₀_sub hz₀_nn hz₀_pos hZ hcmp hδ_pos hδ_le hB_pos hε
    refine (measure_mono ?_).trans hle
    intro ω hω hgood
    exact hω fun t ht x hx ↦ hc.trans_le (hgood t ht x hx)
  have hall : ∀ᵐ ω ∂μ, ∀ (n m : ℕ) (t : Icc (0 : ℝ) T), T / ((n : ℝ) + 2) ≤ t.1 →
      ∀ x ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1), 0 < Z ω t x :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun m ↦ hbox n m
  filter_upwards [hall] with ω hω
  rw [isStrictPositivePath_iff_forall_pos]
  intro t x
  let n : ℕ := ⌈T / t.1⌉₊
  have hn : T / ((n : ℝ) + 2) ≤ t.1 := by
    rw [div_le_iff₀ (by positivity)]
    have hmul : T ≤ (n : ℝ) * t.1 := (div_le_iff₀ t.2.1).mp (Nat.le_ceil _)
    nlinarith [t.2.1]
  let m : ℕ := ⌊|x|⌋₊
  have hm : x ∈ Icc (-((m : ℝ) + 1)) ((m : ℝ) + 1) := abs_le.mp (Nat.lt_floor_add_one |x|).le
  exact hω n m ⟨t.1, ⟨t.2.1.le, t.2.2⟩⟩ hn x hm

end BarrierChaining

/-! ### standard Lean axioms Non-Vacuity and Sharpness Witnesses -/

section StandardAxiomsWitnesses

private lemma zero_coupling_lower_barrier_comparison.{u}
    {Ω : Type u} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {τ α : ℝ} (hα : 0 < α) (hτ : 0 < τ)
    {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ τ W J)
    {u₀ : C(ℝ, ℝ)} (hu₀_sub : HasSubexpGrowth u₀)
    {U : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))}
    (hU : IsWholeLineMildSheSolution μ ℱ τ J α 0 u₀ U)
    {Z₀ : Ω → C(ℝ, ℝ)} {Z' : Ω → C(Icc (0 : ℝ) τ, C(ℝ, ℝ))}
    (hZ' : IsWholeLineMildSheSolutionRandomInit μ ℱ τ J α 0 Z₀ Z')
    (hL4_Z₀ : ∃ C ≥ (0 : ℝ), ∃ a ≥ (0 : ℝ), ∀ y : ℝ,
      MemLp (fun ω ↦ Z₀ ω y) 4 μ ∧ ∫ ω, (Z₀ ω y) ^ 4 ∂μ ≤ C * Real.exp (a * |y|))
    {A : Set Ω} (hlower : ∀ᵐ ω ∂μ, ω ∈ A → ∀ y : ℝ, u₀ y ≤ Z₀ ω y) :
    ∀ᵐ ω ∂μ, ω ∈ A → ∀ (t : Icc (0 : ℝ) τ) (x : ℝ), U ω t x ≤ Z' ω t x := by
  have : IsProbabilityMeasure μ := hJ.whiteNoise.isProbabilityMeasure
  obtain ⟨St, hSt_count, hSt_dense⟩ := TopologicalSpace.exists_countable_dense (Ioc (0 : ℝ) τ)
  obtain ⟨Sx, hSx_count, hSx_dense⟩ := TopologicalSpace.exists_countable_dense ℝ
  have : Countable St := hSt_count.to_subtype
  have : Countable Sx := hSx_count.to_subtype
  obtain ⟨Cu, _, κu, _, hu_bd⟩ := (hasSubexpGrowth_iff u₀).mp hu₀_sub
  obtain ⟨C₄, _, a₄, ha₄, hZ₀_bd⟩ := hL4_Z₀
  have hZ₀_m : Measurable Z₀ := by
    have heq : Z₀ = fun ω ↦ Z' ω ⟨0, left_mem_Icc.mpr hτ.le⟩ :=
      funext fun ω ↦ ContinuousMap.ext fun y ↦ (hZ'.init (left_mem_Icc.mpr hτ.le) ω y).symm
    rw [heq]
    exact (continuous_eval_const (⟨0, left_mem_Icc.mpr hτ.le⟩ : Icc (0 : ℝ) τ)).measurable.comp
      hZ'.measurable
  have hpt : ∀ (t : St) (x : Sx), ∀ᵐ ω ∂μ, ω ∈ A →
      U ω ⟨t.1.1, ⟨t.1.2.1.le, t.1.2.2⟩⟩ x.1 ≤ Z' ω ⟨t.1.1, ⟨t.1.2.1.le, t.1.2.2⟩⟩ x.1 := by
    intro t x
    let tI : Icc (0 : ℝ) τ := ⟨t.1.1, ⟨t.1.2.1.le, t.1.2.2⟩⟩
    have ht_pos : 0 < tI.1 := t.1.2.1
    have hU_eq := (hU.mild_eq tI ht_pos x.1).2
    have hZ'_eq := (hZ'.mild_eq tI ht_pos x.1).2
    rw [lineSheMildIntegrand_zero_coupling] at hU_eq hZ'_eq
    have hker_m : Measurable (fun y : ℝ ↦ lineHeatKernel α tI.1 (x.1 - y)) := by
      simp_rw [lineHeatKernel_of_pos hα ht_pos]; fun_prop
    have hint_u : Integrable (fun y : ℝ ↦ lineHeatKernel α tI.1 (x.1 - y) * u₀ y) := by
      refine ((integrable_lineHeatKernel_mul_exp_abs hα ht_pos κu x.1).const_mul Cu).mono'
        (hker_m.mul u₀.continuous.measurable).aestronglyMeasurable (.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)]
      exact (mul_le_mul_of_nonneg_left (hu_bd y) (lineHeatKernel_nonneg _ _ _)).trans_eq (by ring)
    have hint_Z₀ : ∀ᵐ ω ∂μ, Integrable (fun y : ℝ ↦ lineHeatKernel α tI.1 (x.1 - y) * Z₀ ω y) := by
      let F : ℝ × Ω → ℝ := fun p ↦ lineHeatKernel α tI.1 (x.1 - p.1) * Z₀ p.2 p.1
      have hF_m : Measurable F := (hker_m.comp measurable_fst).mul
        (continuous_eval.measurable.comp ((hZ₀_m.comp measurable_snd).prodMk measurable_fst))
      refine ((integrable_prod_iff hF_m.aestronglyMeasurable).mpr
        ⟨.of_forall fun y ↦
            ((hZ₀_bd y).1.integrable (by norm_num)).const_mul (lineHeatKernel α tI.1 (x.1 - y)),
          ((integrable_lineHeatKernel_mul_exp_abs hα ht_pos a₄ x.1).const_mul (C₄ + 1)).mono'
            hF_m.aestronglyMeasurable.norm.integral_prod_right' (.of_forall fun y ↦ ?_)⟩
        ).prod_left_ae
      rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _),
        show ∫ ω, ‖F (y, ω)‖ ∂μ = lineHeatKernel α tI.1 (x.1 - y) * ∫ ω, |Z₀ ω y| ∂μ by
          rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun ω ↦ by
            simp [F, abs_of_nonneg (lineHeatKernel_nonneg _ _ _)])]
      have h4_int : Integrable (fun ω ↦ (Z₀ ω y) ^ 4) μ := by
        simpa only [ENNReal.toReal_ofNat, Real.rpow_ofNat, Real.norm_eq_abs,
          show ∀ r : ℝ, |r| ^ 4 = r ^ 4 from fun r ↦ by
            rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_abs, ← pow_mul]] using
          (integrable_norm_rpow_iff (hZ₀_bd y).1.aestronglyMeasurable (by norm_num)
            (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)).mpr (hZ₀_bd y).1
      have h1 : ∫ ω, |Z₀ ω y| ∂μ ≤ ∫ ω, ((Z₀ ω y) ^ 4 + 1) ∂μ :=
        integral_mono ((hZ₀_bd y).1.integrable (by norm_num)).abs
          (h4_int.add (integrable_const 1)) fun ω ↦ by
            nlinarith [sq_abs (Z₀ ω y), sq_nonneg (|Z₀ ω y| - 1), sq_nonneg ((Z₀ ω y) ^ 2 - 1)]
      rw [integral_add h4_int (integrable_const 1), integral_const, probReal_univ,
        smul_eq_mul, one_mul] at h1
      exact (mul_le_mul_of_nonneg_left
        (show ∫ ω, |Z₀ ω y| ∂μ ≤ (C₄ + 1) * Real.exp (a₄ * |y|) by
          linarith [(hZ₀_bd y).2, Real.one_le_exp (mul_nonneg ha₄ (abs_nonneg y))])
        (lineHeatKernel_nonneg _ _ _)).trans_eq (by ring)
    filter_upwards [hU_eq, hZ'_eq, hJ.map_zero_ae_eq, hlower, hint_Z₀] with
        ω h1 h2 h0 hlow hIZ hωA
    change U ω tI x.1 = lineHeatPropagator α tI.1 u₀ x.1 + J 0 ω at h1
    change Z' ω tI x.1 = lineHeatPropagator α tI.1 (Z₀ ω) x.1 + J 0 ω at h2
    rw [h1, h2, h0, Pi.zero_apply, add_zero, add_zero,
      lineHeatPropagator_def, lineHeatPropagator_def]
    exact integral_mono hint_u hIZ fun y ↦
      mul_le_mul_of_nonneg_left (hlow hωA y) (lineHeatKernel_nonneg _ _ _)
  have hae_grid : ∀ᵐ ω ∂μ, ∀ (t : St) (x : Sx), ω ∈ A →
      U ω ⟨t.1.1, ⟨t.1.2.1.le, t.1.2.2⟩⟩ x.1 ≤ Z' ω ⟨t.1.1, ⟨t.1.2.1.le, t.1.2.2⟩⟩ x.1 :=
    ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun x ↦ hpt t x
  filter_upwards [hae_grid] with ω hgrid hωA t x
  let ι : Ioc (0 : ℝ) τ → Icc (0 : ℝ) τ := fun s ↦ ⟨s.1, ⟨s.2.1.le, s.2.2⟩⟩
  have hι_dense : DenseRange ι := by
    intro s
    rcases eq_or_lt_of_le s.2.1 with hs0 | hs_pos
    · rw [Metric.mem_closure_iff]
      intro ε hε
      let r : ℝ := min (ε / 2) τ
      have hr_pos : 0 < r := lt_min (half_pos hε) hτ
      refine ⟨ι ⟨r, ⟨hr_pos, min_le_right _ _⟩⟩, mem_range_self _, ?_⟩
      change dist s.1 r < ε
      rw [← hs0, Real.dist_eq, zero_sub, abs_neg, abs_of_pos hr_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · exact subset_closure ⟨⟨s.1, ⟨hs_pos, s.2.2⟩⟩, Subtype.ext rfl⟩
  have hS_dense : Dense ((ι '' St) ×ˢ Sx) :=
    (hι_dense.dense_image (by fun_prop) hSt_dense).prod hSx_dense
  let G : Set (Icc (0 : ℝ) τ × ℝ) := {p | (U ω).uncurry p ≤ (Z' ω).uncurry p}
  have hG_closed : IsClosed G := isClosed_le (U ω).uncurry.continuous (Z' ω).uncurry.continuous
  have hsub : (ι '' St) ×ˢ Sx ⊆ G := by
    rintro ⟨_, _⟩ ⟨⟨s, hs, rfl⟩, hx⟩
    exact hgrid ⟨s, hs⟩ ⟨_, hx⟩ hωA
  exact (hS_dense.closure_eq ▸ hG_closed.closure_subset_iff.mpr hsub) (mem_univ (t, x))

/-- **standard Lean axioms Non-Vacuity Witness**: on the canonical `[Nontrivial]` space-time
white-noise
probability space at $\alpha = T = 1$ and $\lambda = 0$, there exists a nonnegative continuous
compactly supported initial datum `z₀` (vanishing outside $(-1, 1)$ yet positive at $0$) such that
`wholeLine_mildShe_strict_positivity_of_comparison` proves almost-sure strict positivity of the
resulting mild SHE solution on $(0, 1] \times \mathbb{R}$. -/
theorem exists_wholeLine_mildShe_strict_positivity_nontrivial :
    ∃ (Ω : Type) (_ : Nontrivial Ω) (mΩ : MeasurableSpace Ω) (μ : Measure Ω)
      (ℱ : Filtration ℝ mΩ) (W : (ℝ × ℝ → ℝ) → Ω → ℝ) (J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ)
      (z₀ : C(ℝ, ℝ)) (Z : Ω → C(Icc (0 : ℝ) 1, C(ℝ, ℝ))),
      HasSubexpGrowth z₀ ∧ (∀ x : ℝ, 0 ≤ z₀ x) ∧ (∃ x₀ : ℝ, 0 < z₀ x₀) ∧ (∃ x₁ : ℝ, z₀ x₁ = 0) ∧
      IsLineWalshIntegralFor μ ℱ 1 W J ∧
      IsWholeLineMildSheSolution μ ℱ 1 J 1 0 z₀ Z ∧
      ∀ᵐ ω ∂μ, IsStrictPositivePath (restrictContinuousToPos 1 (Z ω)) := by
  obtain ⟨Ω, hnt, mΩ, μ, ℱ, W, J, hJ⟩ := exists_canonical_isLineWalshIntegralFor.{0} 1
  let z₀ : C(ℝ, ℝ) := trapezoidBump 0 1 (1 / 2)
  have hz₀_sub : HasSubexpGrowth z₀ := hasSubexpGrowth_trapezoidBump 0 1 (1 / 2)
  have hz₀_nn : ∀ x : ℝ, 0 ≤ z₀ x := trapezoidBump_nonneg 0 1 (1 / 2)
  have hz₀_pos : ∃ x₀ : ℝ, 0 < z₀ x₀ := ⟨0, by
    rw [show z₀ 0 = 1 from trapezoidBump_eq_one_of_abs_le (by norm_num) (by norm_num)]
    exact zero_lt_one⟩
  have hz₀_zero : ∃ x₁ : ℝ, z₀ x₁ = 0 := ⟨2, trapezoidBump_eq_zero_of_abs_ge (by norm_num)⟩
  let Z : Ω → C(Icc (0 : ℝ) 1, C(ℝ, ℝ)) := fun _ ↦ caloricFlowPath zero_lt_one hz₀_sub
  have hZ : IsWholeLineMildSheSolution μ ℱ 1 J 1 0 z₀ Z :=
    isWholeLineMildSheSolution_zero_coupling_caloric hJ zero_lt_one hz₀_sub
  have hpos := wholeLine_mildShe_strict_positivity_of_comparison.{0} zero_lt_one zero_lt_one hJ
    hz₀_sub hz₀_nn hz₀_pos hZ
    (fun {_ _ _ _} hJ' hτ' {_} hu₀_sub _ {_} hU {_ _} hZ' hL4 _ {_} _ hlower ↦
      zero_coupling_lower_barrier_comparison.{0} zero_lt_one hτ' hJ' hu₀_sub hU hZ' hL4 hlower)
  exact ⟨Ω, hnt, mΩ, μ, ℱ, W, J, z₀, Z, hz₀_sub, hz₀_nn, hz₀_pos, hz₀_zero, hJ, hZ, hpos⟩

/-- **Sharpness (under standard Lean axioms) Witness**: dropping the nontriviality hypothesis `∃ x₀,
0 < z₀ x₀` to
$z_0 \equiv 0$ yields the zero mild SHE solution $Z \equiv 0$, which satisfies
`IsWholeLineMildSheSolution`, `HasSubexpGrowth`, and nonnegativity, yet violates
`IsStrictPositivePath` on every sample path for every $T > 0$. -/
theorem not_strictPositivePath_zero_init
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} {ℱ : Filtration ℝ mΩ}
    {T : ℝ} (hT : 0 < T) {W : (ℝ × ℝ → ℝ) → Ω → ℝ} {J : (ℝ × ℝ → Ω → ℝ) → Ω → ℝ}
    (hJ : IsLineWalshIntegralFor μ ℱ T W J) (α lam : ℝ) :
    IsWholeLineMildSheSolution μ ℱ T J α lam 0 0 ∧
      HasSubexpGrowth (0 : C(ℝ, ℝ)) ∧
      (∀ x : ℝ, 0 ≤ (0 : C(ℝ, ℝ)) x) ∧
      ∀ ω : Ω, ¬ IsStrictPositivePath
        (restrictContinuousToPos T ((0 : Ω → C(Icc (0 : ℝ) T, C(ℝ, ℝ))) ω)) :=
  ⟨isWholeLineMildSheSolution_zero_init hJ, hasSubexpGrowth_zero, fun _ ↦ le_rfl,
    fun _ hpos ↦ lt_irrefl (0 : ℝ) (hpos.1 ⟨T, hT, le_rfl⟩ 0)⟩

end StandardAxiomsWitnesses

end ProbabilityTheory.SheCore
