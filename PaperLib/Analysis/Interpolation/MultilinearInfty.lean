module

public import PaperLib.Analysis.Interpolation.MultilinearWeightedSup

import PaperLib.Analysis.Interpolation.StripLogPoisson
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Unweighted Multilinear Complex Interpolation with `∞` Endpoints

Unweighted multilinear complex interpolation and countable maximal extensions allowing `∞`
(`⊤ : ℝ≥0∞`) endpoints in input and output exponents, for `p₀ j, p₁ j, P₀, P₁ ∈ (0, ∞]`
(including `0 < P < 1`) and arbitrary complex normed targets `B`, under standard Lean axioms.

## Main declarations

- `MeasureTheory.interpExponentInfty`, `MeasureTheory.ennrealELpNorm` (`_def` and `simp` APIs)
- `MeasureTheory.multilinear_interpolation_infty` and `_compactSupport`
- `MeasureTheory.multisublinear_sup_interpolation_infty` and `_compactSupport`
- `MeasureTheory.multilinear_infty_witness`, `MeasureTheory.multilinear_infty_sharp_const`
-/

@[expose] public noncomputable section

open Complex Complex.HadamardThreeLines Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace MeasureTheory

/-! ### 1. Extended Interpolation Exponent `interpExponentInfty` -/

section InterpExponentInfty

/-- The Calderón–Riesz–Thorin interpolated exponent on `[0, ∞]`, given by
`(ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)⁻¹`. -/
def interpExponentInfty (p₀ p₁ : ℝ≥0∞) (θ : ℝ) : ℝ≥0∞ :=
  (ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)⁻¹

/-- Definitional expansion of `MeasureTheory.interpExponentInfty`. -/
theorem interpExponentInfty_def (p₀ p₁ : ℝ≥0∞) (θ : ℝ) : interpExponentInfty p₀ p₁ θ =
    (ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)⁻¹ := rfl

/-- Reciprocal formula for `MeasureTheory.interpExponentInfty`. -/
@[simp, grind =] theorem inv_interpExponentInfty (p₀ p₁ : ℝ≥0∞) (θ : ℝ) :
    (interpExponentInfty p₀ p₁ θ)⁻¹ =
      ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹ := by
  rw [interpExponentInfty_def, inv_inv]

/-- Symmetry under swapping endpoints and replacing `θ` with `1 - θ`. -/
theorem interpExponentInfty_symm (p₀ p₁ : ℝ≥0∞) (θ : ℝ) :
    interpExponentInfty p₁ p₀ (1 - θ) = interpExponentInfty p₀ p₁ θ := by
  simp only [interpExponentInfty_def, sub_sub_cancel, add_comm]

/-- Endpoint value at `θ = 0`. -/
@[simp, grind =] theorem interpExponentInfty_zero (p₀ p₁ : ℝ≥0∞) :
    interpExponentInfty p₀ p₁ 0 = p₀ := by simp [interpExponentInfty_def]

/-- Endpoint value at `θ = 1`. -/
@[simp, grind =] theorem interpExponentInfty_one (p₀ p₁ : ℝ≥0∞) :
    interpExponentInfty p₀ p₁ 1 = p₁ := by simp [interpExponentInfty_def]

/-- Both `⊤` endpoints interpolate to `⊤`. -/
@[simp, grind =] theorem interpExponentInfty_top_top (θ : ℝ) :
    interpExponentInfty ⊤ ⊤ θ = ⊤ := by simp [interpExponentInfty_def]

/-- Left `⊤` endpoint interpolation formula for `θ > 0`. -/
@[simp, grind =] theorem interpExponentInfty_top_left (p₁ : ℝ≥0∞) {θ : ℝ} (hθ : 0 < θ) :
    interpExponentInfty ⊤ p₁ θ = (ENNReal.ofReal θ)⁻¹ * p₁ := by
  rw [interpExponentInfty_def, ENNReal.inv_top, mul_zero, zero_add, ENNReal.mul_inv
    (Or.inl (ENNReal.ofReal_pos.2 hθ).ne') (Or.inl ENNReal.ofReal_ne_top), inv_inv, mul_comm]

/-- Right `⊤` endpoint interpolation formula for `θ < 1`. -/
@[simp, grind =] theorem interpExponentInfty_top_right (p₀ : ℝ≥0∞) {θ : ℝ} (hθ : θ < 1) :
    interpExponentInfty p₀ ⊤ θ = (ENNReal.ofReal (1 - θ))⁻¹ * p₀ := by
  rw [← interpExponentInfty_symm, interpExponentInfty_top_left p₀ (sub_pos.2 hθ)]

/-- Positive `p₀, p₁ ∈ (0, ∞]` and `θ ∈ [0, 1]` give a positive interpolated exponent. -/
theorem interpExponentInfty_pos {p₀ p₁ : ℝ≥0∞} {θ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    (_hθ : θ ∈ Icc 0 1) : 0 < interpExponentInfty p₀ p₁ θ :=
  ENNReal.inv_pos.2 <| ENNReal.add_ne_top.2
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_lt_top.2 hp₀).ne,
     ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_lt_top.2 hp₁).ne⟩

/-- If `p₀ < ⊤` and `θ < 1`, then `interpExponentInfty p₀ p₁ θ < ⊤`. -/
theorem interpExponentInfty_lt_top_of_left {p₀ p₁ : ℝ≥0∞} {θ : ℝ} (hp₀ : p₀ < ⊤) (hθ : θ < 1) :
    interpExponentInfty p₀ p₁ θ < ⊤ := ENNReal.inv_lt_top.2 <| (ENNReal.mul_pos
  (ENNReal.ofReal_pos.2 (sub_pos.2 hθ)).ne' (ENNReal.inv_pos.2 hp₀.ne).ne').trans_le le_self_add

/-- If `p₁ < ⊤` and `0 < θ`, then `interpExponentInfty p₀ p₁ θ < ⊤`. -/
theorem interpExponentInfty_lt_top_of_right {p₀ p₁ : ℝ≥0∞} {θ : ℝ} (hp₁ : p₁ < ⊤) (hθ : 0 < θ) :
    interpExponentInfty p₀ p₁ θ < ⊤ := by
  rw [← interpExponentInfty_symm]; exact interpExponentInfty_lt_top_of_left hp₁ (by linarith)

/-- For `θ ∈ (0, 1)`, `interpExponentInfty p₀ p₁ θ = ⊤` iff both endpoints are `⊤`. -/
theorem interpExponentInfty_eq_top_iff {p₀ p₁ : ℝ≥0∞} {θ : ℝ} (hθ : θ ∈ Ioo 0 1) :
    interpExponentInfty p₀ p₁ θ = ⊤ ↔ p₀ = ⊤ ∧ p₁ = ⊤ :=
  ⟨fun htop ↦ ⟨by_contra fun h0 ↦ (interpExponentInfty_lt_top_of_left (lt_top_iff_ne_top.2 h0)
      hθ.2).ne htop, by_contra fun h1 ↦ (interpExponentInfty_lt_top_of_right
      (lt_top_iff_ne_top.2 h1) hθ.1).ne htop⟩, fun ⟨h0, h1⟩ ↦ by subst h0; subst h1; simp⟩

/-- For finite positive exponents and `θ ∈ [0, 1]`, `interpExponentInfty` matches
`interpExponent`. -/
theorem interpExponentInfty_eq_interpExponent {p₀ p₁ : ℝ≥0∞} {θ : ℝ} (hp₀ : 0 < p₀)
    (hp₀_top : p₀ < ⊤) (hp₁ : 0 < p₁) (hp₁_top : p₁ < ⊤) (hθ : θ ∈ Icc 0 1) :
    interpExponentInfty p₀ p₁ θ = ENNReal.ofReal (interpExponent p₀.toReal p₁.toReal θ) := by
  have hp₀r := ENNReal.toReal_pos hp₀.ne' hp₀_top.ne
  have hp₁r := ENNReal.toReal_pos hp₁.ne' hp₁_top.ne
  have hinv : 0 < (1 - θ) / p₀.toReal + θ / p₁.toReal := (inv_interpExponent p₀.toReal p₁.toReal
    θ).symm ▸ inv_pos.2 (interpExponent_pos hp₀r hp₁r hθ)
  conv_lhs => rw [interpExponentInfty_def, ← ENNReal.ofReal_toReal hp₀_top.ne,
    ← ENNReal.ofReal_toReal hp₁_top.ne, ← ENNReal.ofReal_inv_of_pos hp₀r,
    ← ENNReal.ofReal_inv_of_pos hp₁r, ← ENNReal.ofReal_mul (sub_nonneg.2 hθ.2),
    ← ENNReal.ofReal_mul hθ.1, ← ENNReal.ofReal_add (mul_nonneg (sub_nonneg.2 hθ.2)
      (by positivity)) (mul_nonneg hθ.1 (by positivity)),
    ← div_eq_mul_inv, ← div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hinv]
  rw [interpExponent_def]

end InterpExponentInfty

/-! ### 2. Extended `ℝ≥0∞`-Valued `L^p` Norm `ennrealELpNorm` -/

section ENNRealELpNorm

/-- Extended `L^p` norm of `u : β → ℝ≥0∞`, unifying `L^p` (`0 < p < ∞`) and `essSup`. -/
def ennrealELpNorm {β : Type*} [MeasurableSpace β] (u : β → ℝ≥0∞) (p : ℝ≥0∞) (ν : Measure β) :
    ℝ≥0∞ :=
  if p = 0 then 0 else if p = ⊤ then essSup u ν else (∫⁻ y, u y ^ p.toReal ∂ν) ^ (1 / p.toReal)

/-- Definitional expansion of `MeasureTheory.ennrealELpNorm`. -/
theorem ennrealELpNorm_def {β : Type*} [MeasurableSpace β] (u : β → ℝ≥0∞) (p : ℝ≥0∞)
    (ν : Measure β) : ennrealELpNorm u p ν = if p = 0 then 0 else
      if p = ⊤ then essSup u ν else (∫⁻ y, u y ^ p.toReal ∂ν) ^ (1 / p.toReal) := rfl

/-- At `p = 0`, `ennrealELpNorm` is `0`. -/
@[simp, grind =] theorem ennrealELpNorm_zero {β : Type*} [MeasurableSpace β] (u : β → ℝ≥0∞)
    (ν : Measure β) : ennrealELpNorm u 0 ν = 0 := by simp [ennrealELpNorm_def]

/-- At `p = ⊤`, `ennrealELpNorm` is `essSup`. -/
@[simp, grind =] theorem ennrealELpNorm_top {β : Type*} [MeasurableSpace β] (u : β → ℝ≥0∞)
    (ν : Measure β) : ennrealELpNorm u ⊤ ν = essSup u ν := by simp [ennrealELpNorm_def]

/-- Formula for `ennrealELpNorm` when `p ≠ 0` and `p ≠ ⊤`. -/
theorem ennrealELpNorm_of_ne_zero_ne_top {β : Type*} [MeasurableSpace β] (u : β → ℝ≥0∞)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (ν : Measure β) :
    ennrealELpNorm u p ν = (∫⁻ y, u y ^ p.toReal ∂ν) ^ (1 / p.toReal) := by
  simp [ennrealELpNorm_def, hp0, hptop]

/-- For `AEStronglyMeasurable` `g`, `ennrealELpNorm (‖g ·‖ₑ) p ν = eLpNorm g p ν`. -/
theorem ennrealELpNorm_enorm_eq_eLpNorm {β B : Type*} [MeasurableSpace β] [NormedAddCommGroup B]
    {ν : Measure β} {g : β → B} (hg : AEStronglyMeasurable g ν) (p : ℝ≥0∞) :
    ennrealELpNorm (fun y ↦ ‖g y‖ₑ) p ν = eLpNorm g p ν := by
  rcases eq_or_ne p 0 with rfl | hp0; · rw [ennrealELpNorm_zero, eLpNorm_exponent_zero]; exact hg
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [ennrealELpNorm_top, eLpNorm_exponent_top hg]; rfl
  · rw [ennrealELpNorm_of_ne_zero_ne_top _ hp0 hptop,
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hptop hg]

/-- Pointwise `a.e.` monotonicity of `ennrealELpNorm`. -/
theorem ennrealELpNorm_mono_ae {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {u v : β → ℝ≥0∞} (huv : ∀ᵐ y ∂ν, u y ≤ v y) (p : ℝ≥0∞) :
    ennrealELpNorm u p ν ≤ ennrealELpNorm v p ν := by
  rcases eq_or_ne p 0 with rfl | hp0; · simp
  rcases eq_or_ne p ⊤ with rfl | hptop
  · simp [essSup_mono_ae huv]
  · simp only [ennrealELpNorm_of_ne_zero_ne_top _ hp0 hptop]
    exact ENNReal.rpow_le_rpow (lintegral_mono_ae (huv.mono fun y hy ↦ ENNReal.rpow_le_rpow hy
      ENNReal.toReal_nonneg)) (one_div_nonneg.2 ENNReal.toReal_nonneg)

/-- `ennrealELpNorm u ⊤ ν` bounds `u` a.e. -/
theorem ae_le_ennrealELpNorm_top {β : Type*} [MeasurableSpace β] {ν : Measure β}
    (u : β → ℝ≥0∞) : ∀ᵐ y ∂ν, u y ≤ ennrealELpNorm u ⊤ ν :=
  ennrealELpNorm_top u ν ▸ ae_le_essSup

/-- An `a.e.` constant bound `u ≤ C` yields `ennrealELpNorm u ⊤ ν ≤ C`. -/
theorem ennrealELpNorm_top_le_of_ae_le {β : Type*} [MeasurableSpace β] {ν : Measure β}
    {u : β → ℝ≥0∞} {C : ℝ≥0∞} (h : ∀ᵐ y ∂ν, u y ≤ C) :
    ennrealELpNorm u ⊤ ν ≤ C := by rw [ennrealELpNorm_top]; exact essSup_le_of_ae_le C h

end ENNRealELpNorm

/-! ### 3. Holomorphic Simple-Function Interpolation and Telescoping Limit -/

section MultilinearInftyCore

private lemma eLpNorm_simple_eq_sum_rpow {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Finset κ} {A : κ → Set α} (c : κ → ℂ) (hA_meas : ∀ k ∈ S, MeasurableSet (A k))
    (hA_disj : (S : Set κ).PairwiseDisjoint A) {p : ℝ} (hp : 0 < p) :
    eLpNorm (fun x ↦ ∑ k ∈ S, (A k).indicator (fun _ ↦ c k) x) (ENNReal.ofReal p) μ =
      (∑ k ∈ S, ENNReal.ofReal (‖c k‖ ^ p) * μ (A k)) ^ (1 / p) := by
  classical
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne' ENNReal.ofReal_ne_top
    (Finset.measurable_sum S fun k hk ↦ measurable_const.indicator
      (hA_meas k hk)).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]; congr 1
  have hpt (x : α) : ‖∑ k ∈ S, (A k).indicator (fun _ ↦ c k) x‖ₑ ^ p =
      ∑ k ∈ S, (A k).indicator (fun _ ↦ ENNReal.ofReal (‖c k‖ ^ p)) x := by
    by_cases hex : ∃ k ∈ S, x ∈ A k
    · obtain ⟨k, hk, hxk⟩ := hex
      have ho (k' : κ) (hk' : k' ∈ S) (hne : k' ≠ k) : x ∉ A k' := fun hx' ↦
        (hA_disj hk' hk hne).le_bot ⟨hx', hxk⟩
      rw [Finset.sum_eq_single k (fun k' hk' hne ↦ indicator_of_notMem (ho k' hk' hne) _)
          (fun h ↦ absurd hk h), Finset.sum_eq_single k (fun k' hk' hne ↦
          indicator_of_notMem (ho k' hk' hne) _) (fun h ↦ absurd hk h), indicator_of_mem hxk,
        indicator_of_mem hxk, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
    · push Not at hex; simp [Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (hex k hk) _,
        ENNReal.zero_rpow_of_pos hp]
  rw [lintegral_congr hpt, lintegral_finsetSum S fun k hk ↦ measurable_const.indicator
    (hA_meas k hk)]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [lintegral_indicator (hA_meas k hk),
    lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter]

private lemma eLpNorm_simple_le_of_bound {α κ : Type*} [MeasurableSpace α] {μ : Measure α}
    {S : Finset κ} {A : κ → Set α} {c : κ → ℂ} (hA_meas : ∀ k ∈ S, MeasurableSet (A k))
    (hA_disj : (S : Set κ).PairwiseDisjoint A) {p : ℝ≥0∞} (hp : 0 < p) {N : ℝ} (hN : 0 ≤ N)
    (hbd : p = ⊤ → ∀ k ∈ S, ‖c k‖ ≤ N) (hbd_fin : p ≠ ⊤ →
      ∑ k ∈ S, ENNReal.ofReal (‖c k‖ ^ p.toReal) * μ (A k) ≤ ENNReal.ofReal (N ^ p.toReal)) :
    eLpNorm (fun x ↦ ∑ k ∈ S, (A k).indicator (fun _ ↦ c k) x) p μ ≤ ENNReal.ofReal N := by
  classical
  rcases eq_or_ne p ⊤ with rfl | hptop
  · rw [eLpNorm_exponent_top (Finset.measurable_sum S fun k hk ↦
      measurable_const.indicator (hA_meas k hk)).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x ↦ ?_)
    by_cases hex : ∃ k ∈ S, x ∈ A k
    · obtain ⟨k, hk, hxk⟩ := hex
      rw [Finset.sum_eq_single k (fun k' hk' hne ↦ indicator_of_notMem (fun hx' ↦
        (hA_disj hk' hk hne).le_bot ⟨hx', hxk⟩) _) (fun h ↦ absurd hk h), indicator_of_mem hxk]
      exact hbd rfl k hk
    · push Not at hex
      simpa [Finset.sum_eq_zero fun k hk ↦ indicator_of_notMem (hex k hk) _] using hN
  · have hpr := ENNReal.toReal_pos hp.ne' hptop
    rw [← ENNReal.ofReal_toReal hptop, eLpNorm_simple_eq_sum_rpow c hA_meas hA_disj hpr]
    refine (ENNReal.rpow_le_rpow (hbd_fin hptop) (one_div_nonneg.2 hpr.le)).trans_eq ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hN _) (one_div_nonneg.2 hpr.le),
      ← Real.rpow_mul hN, mul_one_div_cancel hpr.ne', Real.rpow_one]

private lemma lintegral_rpow_poisson_unweighted_le {β B ι : Type*} [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {ν : Measure β} (F : Finset ι) (ψ_c : ι → ℂ → ℂ)
    (g : ι → β → B) (hψ_diff : ∀ i ∈ F, Differentiable ℂ (ψ_c i))
    (hg : ∀ i ∈ F, AEStronglyMeasurable (g i) ν) {K : ℝ → ℝ} (hK_nn : ∀ t, 0 ≤ K t)
    (hK_int : Integrable K volume) (hK_mass : ∫ t, K t = 1) (s : ℝ) {Pe : ℝ≥0∞} (hPe : 0 < Pe)
    (hPe_top : Pe ≠ ⊤) {r : ℝ} (hr : 0 < r) (hrP : r < Pe.toReal)
    (hg_fin : ∀ i ∈ F, ∫⁻ y, ‖g i y‖ₑ ^ Pe.toReal ∂ν < ⊤) {Xe : ℝ≥0∞}
    (hbd : ∀ t : ℝ, eLpNorm (fun y ↦ ∑ i ∈ F, ψ_c i ((s : ℂ) + (t : ℂ) * I) • g i y) Pe ν ≤ Xe) :
    AEMeasurable (fun y ↦ (∫⁻ t : ℝ, ‖∑ i ∈ F, ψ_c i ((s : ℂ) + (t : ℂ) * I) • g i y‖ₑ ^ r *
      ENNReal.ofReal (K t)) ^ (Pe.toReal / r)) ν ∧
    ∫⁻ y, (∫⁻ t : ℝ, ‖∑ i ∈ F, ψ_c i ((s : ℂ) + (t : ℂ) * I) • g i y‖ₑ ^ r *
      ENNReal.ofReal (K t)) ^ (Pe.toReal / r) ∂ν ≤ Xe ^ Pe.toReal := by
  classical
  let ψ : ι → ℝ → ℂ := fun i t ↦ ψ_c i ((s : ℂ) + (t : ℂ) * I)
  have hψ (i : ι) (hi : i ∈ F) : Continuous (ψ i) := (hψ_diff i hi).continuous.comp (by fun_prop)
  have hPer := ENNReal.toReal_pos hPe.ne' hPe_top; have hP := hr.trans hrP
  have hC (t : ℝ) : ∫⁻ y, ‖∑ i ∈ F, ψ i t • g i y‖ₑ ^ Pe.toReal ∂ν ≤ Xe ^ Pe.toReal := by
    have hm : AEStronglyMeasurable (fun y ↦ ∑ i ∈ F, ψ i t • g i y) ν :=
      Finset.aestronglyMeasurable_fun_sum F fun i hi ↦ ((hg i hi).const_smul _ :
        AEStronglyMeasurable (fun y ↦ ψ i t • g i y) ν)
    have h := hbd t; rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hPe.ne' hPe_top hm] at h
    have h1 := ENNReal.rpow_le_rpow h hPer.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hPer.ne', ENNReal.rpow_one] at h1
  let g' (i : ι) := if hi : i ∈ F then (hg i hi).mk (g i) else 0
  have hg'_sm (i : ι) : StronglyMeasurable (g' i) := by
    by_cases hi : i ∈ F <;> simp only [g', hi, ↓reduceDIte]
    exacts [(hg i hi).stronglyMeasurable_mk, stronglyMeasurable_zero]
  have hg'_ae : ∀ᵐ y ∂ν, ∀ i ∈ F, g i y = g' i y :=
    (eventually_all_finset F).2 fun i hi ↦ (hg i hi).ae_eq_mk.mono fun y hy ↦ by simp [g', hi, hy]
  let h (y : β) := ∑ i ∈ F, ‖g' i y‖ₑ ^ Pe.toReal
  have hh_meas : Measurable h :=
    Finset.measurable_sum F fun i _ ↦ (hg'_sm i).eNorm.pow_const Pe.toReal
  have hh_fin : ∫⁻ y, h y ∂ν < ⊤ := by
    rw [show h = fun y ↦ ∑ i ∈ F, ‖g' i y‖ₑ ^ Pe.toReal from rfl, lintegral_congr_ae
      (hg'_ae.mono fun y hy ↦ Finset.sum_congr rfl fun i hi ↦ by rw [← hy i hi]),
      lintegral_finsetSum' F fun i hi ↦ (hg i hi).eNorm.pow_const Pe.toReal]
    exact ENNReal.sum_lt_top.2 hg_fin
  let Y := {y | 0 < h y}
  have hY_meas : MeasurableSet Y := measurableSet_lt measurable_const hh_meas
  have hY_sigma : SigmaFinite (ν.restrict Y) := ⟨⟨{
    set := fun n ↦ {y | (n + 1 : ℝ≥0∞)⁻¹ ≤ h y} ∪ Yᶜ, set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [Measure.restrict_apply
          ((measurableSet_le measurable_const hh_meas).union hY_meas.compl),
        union_inter_distrib_right, compl_inter_self, union_empty, inter_eq_self_of_subset_left
        fun y hy ↦ lt_of_lt_of_le (ENNReal.inv_pos.2 (by simp)) hy]
      exact (meas_ge_le_lintegral_div hh_meas.aemeasurable (ENNReal.inv_ne_zero.2 (by simp))
        (ENNReal.inv_ne_top.2 (by simp))).trans_lt
        (ENNReal.div_lt_top hh_fin.ne (ENNReal.inv_ne_zero.2 (by simp)))
    spanning := iUnion_eq_univ_iff.2 fun y ↦ by
      by_cases hy : y ∈ Y
      · rcases eq_or_ne (h y) ⊤ with htop | hntop
        · exact ⟨0, Or.inl (by simp [htop])⟩
        · obtain ⟨n, hn⟩ := exists_nat_gt (h y).toReal⁻¹; refine ⟨n, Or.inl ?_⟩
          change (n + 1 : ℝ≥0∞)⁻¹ ≤ h y
          rw [← ENNReal.ofReal_toReal hntop, ← show ENNReal.ofReal ((n + 1 : ℝ)⁻¹) =
            (n + 1 : ℝ≥0∞)⁻¹ by rw [ENNReal.ofReal_inv_of_pos (by positivity)]; norm_cast]
          exact ENNReal.ofReal_le_ofReal ((inv_le_comm₀ (by positivity)
            (ENNReal.toReal_pos (Set.mem_ofPred.1 hy).ne' hntop)).2 (hn.le.trans (by linarith)))
      · exact ⟨0, Or.inr hy⟩ }⟩⟩
  let K' (t : ℝ) := ENNReal.ofReal (K t)
  have hK'_meas : AEMeasurable K' volume :=
    hK_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  let K'' := hK'_meas.mk K'
  let H : β × ℝ → B := ∑ i ∈ F, fun p ↦ (if i ∈ F then ψ i p.2 else 0) • g' i p.1
  have hH_apply (y : β) (t : ℝ) : H (y, t) =
      ∑ i ∈ F, (if i ∈ F then ψ i t else 0) • g' i y := by simp [H, Finset.sum_apply]
  have hH_sm : StronglyMeasurable H := Finset.stronglyMeasurable_sum F fun i hi ↦ by
    simp only [hi, ↓reduceIte]; exact ((hψ i hi).stronglyMeasurable.comp_measurable
      measurable_snd).smul ((hg'_sm i).comp_measurable measurable_fst)
  let Ir (y : β) := ∫⁻ t : ℝ, ‖H (y, t)‖ₑ ^ r * K'' t
  have hIr_meas : Measurable Ir := ((hH_sm.eNorm.pow_const r).mul
    (hK'_meas.measurable_mk.comp measurable_snd)).lintegral_prod_right'
  have hIr_ae : (fun y ↦ (∫⁻ t : ℝ, ‖∑ i ∈ F, ψ i t • g i y‖ₑ ^ r * K' t) ^
        (Pe.toReal / r)) =ᵐ[ν] fun y ↦ Y.indicator (fun y ↦ Ir y ^ (Pe.toReal / r)) y := by
    filter_upwards [hg'_ae] with y hy
    rw [lintegral_congr_ae (hK'_meas.ae_eq_mk.mono fun t ht ↦ by
      rw [show (∑ i ∈ F, ψ i t • g i y) = H (y, t) from by
        rw [hH_apply]; exact Finset.sum_congr rfl fun i hi ↦ by simp [hi, hy i hi], ht])]
    by_cases hyY : y ∈ Y
    · rw [indicator_of_mem hyY]
    · rw [indicator_of_notMem hyY]
      have hg0 (i : ι) (hi : i ∈ F) : g' i y = 0 := eNorm_eq_zero.1 (((ENNReal.rpow_eq_zero_iff.1
        (le_antisymm ((Finset.single_le_sum (f := fun j ↦ ‖g' j y‖ₑ ^ Pe.toReal)
          (fun _ _ ↦ zero_le) hi).trans (not_lt.1 hyY)) zero_le)).resolve_right
          fun hc ↦ not_lt_of_gt hP hc.2).1)
      have hIr0 : Ir y = 0 := by simp [Ir, fun t ↦ show H (y, t) = 0 from by
        rw [hH_apply]; exact Finset.sum_eq_zero fun i hi ↦ by simp [hi, hg0 i hi],
        ENNReal.zero_rpow_of_pos hr]
      change Ir y ^ (Pe.toReal / r) = 0; rw [hIr0, ENNReal.zero_rpow_of_pos (div_pos hP hr)]
  refine ⟨((hIr_meas.pow_const _).indicator hY_meas).aemeasurable.congr hIr_ae.symm, ?_⟩
  rw [lintegral_congr_ae hIr_ae, lintegral_indicator hY_meas]
  let πK := volume.withDensity K'; have hπK_m : πK univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall hK_nn), hK_mass,
      ENNReal.ofReal_one]
  let q := Pe.toReal / r; have hq : 1 < q := (one_lt_div hr).2 hrP
  have hjensen (y : β) : Ir y ^ q ≤ ∫⁻ t : ℝ, ‖H (y, t)‖ₑ ^ Pe.toReal * K'' t := by
    have hm_r : Measurable fun t : ℝ ↦ ‖H (y, t)‖ₑ ^ r := (by
      have hc : Continuous fun t ↦ H (y, t) := by
        simp_rw [hH_apply]; exact continuous_finsetSum F fun i hi ↦ by
          simp only [hi, ↓reduceIte]; exact (hψ i hi).smul continuous_const
      exact hc.stronglyMeasurable.eNorm.pow_const r)
    have hIr_eq : Ir y = ∫⁻ t : ℝ, ‖H (y, t)‖ₑ ^ r ∂πK := by
      rw [lintegral_withDensity_eq_lintegral_mul₀' hK'_meas hm_r.aemeasurable]
      exact lintegral_congr_ae (hK'_meas.ae_eq_mk.mono fun t ht ↦ by
        simp only [Pi.mul_apply]; dsimp only [K'']; rw [← ht, mul_comm])
    have hq_conj : q.HolderConjugate (q / (q - 1)) := (Real.holderConjugate_iff).2 ⟨hq, by
      have : q - 1 ≠ 0 := sub_ne_zero.2 hq.ne'; have : q ≠ 0 := (zero_lt_one.trans hq).ne'
      field_simp; ring⟩
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq πK hq_conj
      (g := fun _ : ℝ ↦ (1 : ℝ≥0∞)) hm_r.aemeasurable aemeasurable_const
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, hπK_m] at hholder
    have hrpow := ENNReal.rpow_le_rpow (hIr_eq ▸ hholder) (zero_lt_one.trans hq).le
    rw [← ENNReal.rpow_mul, one_div_mul_cancel (zero_lt_one.trans hq).ne',
      ENNReal.rpow_one] at hrpow
    refine hrpow.trans_eq ((lintegral_withDensity_eq_lintegral_mul₀' hK'_meas
      (hm_r.pow_const q).aemeasurable).trans (lintegral_congr_ae (hK'_meas.ae_eq_mk.mono
        fun t ht ↦ by simp only [Pi.mul_apply]; rw [← ENNReal.rpow_mul,
          mul_div_cancel₀ Pe.toReal hr.ne', ht, mul_comm])))
  calc ∫⁻ y in Y, Ir y ^ q ∂ν
      ≤ ∫⁻ y in Y, (∫⁻ t : ℝ, ‖H (y, t)‖ₑ ^ Pe.toReal * K'' t) ∂ν := lintegral_mono hjensen
    _ = ∫⁻ t : ℝ, (∫⁻ y in Y, ‖H (y, t)‖ₑ ^ Pe.toReal ∂ν) * K'' t := by
        rw [lintegral_lintegral_swap ((hH_sm.eNorm.pow_const Pe.toReal).mul
          (hK'_meas.measurable_mk.comp measurable_snd)).aemeasurable]
        exact lintegral_congr fun t ↦ lintegral_mul_const (K'' t)
          ((hH_sm.comp_measurable measurable_prodMk_right).eNorm.pow_const Pe.toReal)
    _ ≤ ∫⁻ t : ℝ, Xe ^ Pe.toReal * K' t := lintegral_mono_ae (hK'_meas.ae_eq_mk.mono fun t ht ↦ by
        dsimp only [K'']; rw [← ht]; refine mul_le_mul' ((setLIntegral_le_lintegral Y _).trans ?_)
          le_rfl
        rw [lintegral_congr_ae (hg'_ae.mono fun y hy ↦ by
          rw [show H (y, t) = ∑ i ∈ F, ψ i t • g i y from by
            rw [hH_apply]; exact Finset.sum_congr rfl fun i hi ↦
              (ite_eq_left_iff.mpr fun h ↦ absurd hi h) ▸
                congrArg (ψ i t • ·) (hy i hi).symm])]; exact hC t)
    _ = Xe ^ Pe.toReal := by rw [lintegral_const_mul'' (Xe ^ Pe.toReal) hK'_meas,
        ← ofReal_integral_eq_lintegral_ofReal hK_int (Eventually.of_forall hK_nn), hK_mass,
        ENNReal.ofReal_one, mul_one]

private lemma isBounded_strip_sum {β B ι : Type*} [NormedAddCommGroup B] [NormedSpace ℂ B]
    (F : Finset ι) (ψ : ι → ℂ → ℂ) (g : ι → β → B)
    (hψ_bd : ∀ i ∈ F, ∃ M_i : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖ψ i z‖ ≤ M_i)
    (y : β) : Bornology.IsBounded
      ((fun z ↦ ∑ i ∈ F, ψ i z • g i y) '' verticalClosedStrip 0 1) := by
  choose Mi hMi using fun i : F ↦ hψ_bd i.1 i.2
  refine isBounded_iff_forall_norm_le.2 ⟨∑ i : F, Mi i * ‖g i.1 y‖, by
    rintro _ ⟨z, hz, rfl⟩; refine (norm_sum_le F _).trans ?_
    simp_rw [norm_smul]; rw [← Finset.sum_coe_sort F]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hMi i z hz) (norm_nonneg _)⟩

private lemma strip_poisson_top_line_ae {β B ι : Type*} [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {ν : Measure β} (F : Finset ι) (ψ : ι → ℂ → ℂ)
    (g : ι → β → B) (hψ_diff : ∀ i ∈ F, Differentiable ℂ (ψ i))
    (hg_meas : ∀ i ∈ F, AEStronglyMeasurable (g i) ν) (a : ℂ) {X : ℝ≥0∞}
    (hbd : ∀ t : ℝ, eLpNorm (fun y ↦ ∑ i ∈ F, ψ i (a + (t : ℂ) * I) • g i y) ⊤ ν ≤ X) :
    ∀ᵐ y ∂ν, ∀ t : ℝ, ‖∑ i ∈ F, ψ i (a + (t : ℂ) * I) • g i y‖ₑ ≤ X := by
  have hq (q : ℚ) : ∀ᵐ y ∂ν, ‖∑ i ∈ F, ψ i (a + (q : ℂ) * I) • g i y‖ₑ ≤ X := by
    have hm : AEStronglyMeasurable (fun y ↦ ∑ i ∈ F, ψ i (a + (q : ℂ) * I) • g i y) ν :=
      Finset.aestronglyMeasurable_fun_sum F fun i hi ↦ ((hg_meas i hi).const_smul _ :
        AEStronglyMeasurable (fun y ↦ ψ i (a + (q : ℂ) * I) • g i y) ν)
    have h : eLpNorm (fun y ↦ ∑ i ∈ F, ψ i (a + (q : ℂ) * I) • g i y) ⊤ ν ≤ X := by
      simpa using hbd (q : ℝ)
    rw [eLpNorm_exponent_top hm] at h; exact ae_le_eLpNormEssSup.mono fun y hy ↦ hy.trans h
  refine (ae_all_iff.2 hq).mono fun y hy t ↦ ?_
  have hcont : Continuous fun s : ℝ ↦ ‖∑ i ∈ F, ψ i (a + (s : ℂ) * I) • g i y‖ₑ := by
    simp_rw [← ofReal_norm]; exact ENNReal.continuous_ofReal.comp
      (continuous_finsetSum F fun i hi ↦ ((hψ_diff i hi).continuous.comp
        (by fun_prop)).smul continuous_const).norm
  exact ((isClosed_Iic.preimage hcont).closure_subset_iff.2 (Set.range_subset_iff.2 hy))
    ((Rat.denseRange_cast : DenseRange ((↑) : ℚ → ℝ)).closure_range ▸ mem_univ t)

private lemma strip_poisson_top_left_le {β B ι : Type*} [MeasurableSpace β] [NormedAddCommGroup B]
    [NormedSpace ℂ B] {ν : Measure β} {P₁ : ℝ≥0∞} (hP₁ : 0 < P₁) (hP₁_top : P₁ ≠ ⊤) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 1) (F : Finset ι) (ψ : ι → ℂ → ℂ) (g : ι → β → B)
    (hψ_diff : ∀ i ∈ F, Differentiable ℂ (ψ i))
    (hψ_bd : ∀ i ∈ F, ∃ M_i : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖ψ i z‖ ≤ M_i)
    (hg_meas : ∀ i ∈ F, AEStronglyMeasurable (g i) ν) {X₀ X₁ : ℝ≥0∞}
    (hg_fin₁ : ∀ i ∈ F, ∫⁻ y, ‖g i y‖ₑ ^ P₁.toReal ∂ν < ⊤)
    (hbd₀ : ∀ t : ℝ, eLpNorm (fun y ↦ ∑ i ∈ F, ψ i ((t : ℂ) * I) • g i y) ⊤ ν ≤ X₀)
    (hbd₁ : ∀ t : ℝ, eLpNorm (fun y ↦ ∑ i ∈ F, ψ i (1 + (t : ℂ) * I) • g i y) P₁ ν ≤ X₁) :
    eLpNorm (fun y ↦ ∑ i ∈ F, ψ i (θ : ℂ) • g i y) (interpExponentInfty ⊤ P₁ θ) ν ≤
      X₀ ^ (1 - θ) * X₁ ^ θ := by
  classical
  have h1θ := sub_pos.2 hθ.2
  have hP := interpExponentInfty_pos (by simp : (0 : ℝ≥0∞) < ⊤) hP₁ (Ioo_subset_Icc_self hθ)
  have hG_meas (z : ℂ) : AEStronglyMeasurable (fun y ↦ ∑ i ∈ F, ψ i z • g i y) ν :=
    Finset.aestronglyMeasurable_fun_sum F fun i hi ↦ ((hg_meas i hi).const_smul (ψ i z) :
      AEStronglyMeasurable (fun y ↦ ψ i z • g i y) ν)
  have hline_top₀ := strip_poisson_top_line_ae F ψ g hψ_diff hg_meas 0 (by simpa using hbd₀)
  have hP₁r := ENNReal.toReal_pos hP₁.ne' hP₁_top
  have hPtop := interpExponentInfty_lt_top_of_right (p₀ := ⊤) (lt_top_iff_ne_top.2 hP₁_top) hθ.1
  let P_r := (interpExponentInfty ⊤ P₁ θ).toReal
  have hPr : 0 < P_r := ENNReal.toReal_pos hP.ne' hPtop.ne
  have hP_eq : P_r = P₁.toReal / θ := by
    simp [P_r, hθ.1, ENNReal.toReal_mul, hθ.1.le, inv_mul_eq_div]
  let r := P₁.toReal / 2; have hr : 0 < r := half_pos hP₁r
  have hl := lintegral_rpow_poisson_unweighted_le F ψ g hψ_diff hg_meas
    (fun t ↦ div_nonneg (stripPoissonKernel₁_pos hθ t).le hθ.1.le)
    ((integrable_stripPoissonKernel₁ hθ).div_const θ)
    (by rw [integral_div, integral_stripPoissonKernel₁ hθ, div_self hθ.1.ne'])
    1 hP₁ hP₁_top hr (half_lt_self hP₁r) hg_fin₁ (by simpa using hbd₁)
  have hpt : ∀ᵐ y ∂ν, ‖∑ i ∈ F, ψ i (θ : ℂ) • g i y‖ₑ ^ P_r ≤
      X₀ ^ ((1 - θ) * P_r) * (∫⁻ t : ℝ, ‖∑ i ∈ F, ψ i (1 + (t : ℂ) * I) • g i y‖ₑ ^ r *
        ENNReal.ofReal (stripPoissonKernel₁ θ t / θ)) ^ (P₁.toReal / r) := by
    filter_upwards [hline_top₀] with y hy0
    have hp := enorm_rpow_le_strip_poisson_lintegral ((Differentiable.fun_sum fun i hi ↦
      (hψ_diff i hi).smul_const (g i y)).differentiableOn.diffContOnCl)
      (isBounded_strip_sum F ψ g hψ_bd y) hθ hr hPr
    have hI₀ : (∫⁻ t : ℝ, ‖∑ i ∈ F, ψ i ((t : ℂ) * I) • g i y‖ₑ ^ r *
        ENNReal.ofReal (stripPoissonKernel₀ θ t / (1 - θ))) ^ ((1 - θ) * P_r / r) ≤
        X₀ ^ ((1 - θ) * P_r) := (ENNReal.rpow_le_rpow ((lintegral_mono fun t ↦
      mul_le_mul_left (ENNReal.rpow_le_rpow (by simpa using hy0 t) hr.le) _).trans_eq (by
        rw [lintegral_const_mul'' _ ((continuous_stripPoissonKernel₀ hθ).div_const
          (1 - θ)).aemeasurable.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal
          ((integrable_stripPoissonKernel₀ hθ).div_const (1 - θ)) (Eventually.of_forall fun t ↦
            div_nonneg (stripPoissonKernel₀_pos hθ t).le h1θ.le), integral_div,
          integral_stripPoissonKernel₀ hθ, div_self h1θ.ne', ENNReal.ofReal_one, mul_one]))
      (div_nonneg (mul_nonneg h1θ.le hPr.le) hr.le)).trans_eq
      (by rw [← ENNReal.rpow_mul, mul_div_cancel₀ _ hr.ne'])
    rw [show θ * P_r / r = P₁.toReal / r by rw [hP_eq, mul_div_cancel₀ _ hθ.1.ne']] at hp
    exact hp.trans (mul_le_mul' hI₀ le_rfl)
  have hlint : ∫⁻ y, ‖∑ i ∈ F, ψ i (θ : ℂ) • g i y‖ₑ ^ P_r ∂ν ≤ X₀ ^ ((1 - θ) * P_r) *
      X₁ ^ P₁.toReal := (lintegral_mono_ae hpt).trans (by
    rw [lintegral_const_mul'' _ (by simpa only [Complex.ofReal_one] using hl.1)]
    exact mul_le_mul_right (by simpa only [Complex.ofReal_one] using hl.2) _)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP.ne' hPtop.ne (hG_meas _)]
  refine (ENNReal.rpow_le_rpow hlint (one_div_nonneg.2 hPr.le)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hPr.le), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_assoc (1 - θ), mul_one_div_cancel hPr.ne', mul_one, hP_eq,
    show P₁.toReal * (1 / (P₁.toReal / θ)) = θ by have := hP₁r.ne'; have := hθ.1.ne'; field_simp]

private lemma strip_poisson_infty_le {β B ι : Type*} [MeasurableSpace β] [NormedAddCommGroup B]
    [NormedSpace ℂ B] {ν : Measure β} {P₀ P₁ : ℝ≥0∞} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) {θ : ℝ}
    (hθ : θ ∈ Ioo 0 1) (F : Finset ι) (ψ : ι → ℂ → ℂ) (g : ι → β → B)
    (hψ_diff : ∀ i ∈ F, Differentiable ℂ (ψ i))
    (hψ_bd : ∀ i ∈ F, ∃ M_i : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖ψ i z‖ ≤ M_i)
    (hg_meas : ∀ i ∈ F, AEStronglyMeasurable (g i) ν) {X₀ X₁ : ℝ≥0∞}
    (hg_fin₀ : P₀ < ⊤ → ∀ i ∈ F, ∫⁻ y, ‖g i y‖ₑ ^ P₀.toReal ∂ν < ⊤)
    (hg_fin₁ : P₁ < ⊤ → ∀ i ∈ F, ∫⁻ y, ‖g i y‖ₑ ^ P₁.toReal ∂ν < ⊤)
    (hbd₀ : ∀ t : ℝ, eLpNorm (fun y ↦ ∑ i ∈ F, ψ i ((t : ℂ) * I) • g i y) P₀ ν ≤ X₀)
    (hbd₁ : ∀ t : ℝ, eLpNorm (fun y ↦ ∑ i ∈ F, ψ i (1 + (t : ℂ) * I) • g i y) P₁ ν ≤ X₁) :
    eLpNorm (fun y ↦ ∑ i ∈ F, ψ i (θ : ℂ) • g i y) (interpExponentInfty P₀ P₁ θ) ν ≤
      X₀ ^ (1 - θ) * X₁ ^ θ := by
  classical
  have h1θ := sub_pos.2 hθ.2; have hP := interpExponentInfty_pos hP₀ hP₁ (Ioo_subset_Icc_self hθ)
  have hG_meas (z : ℂ) : AEStronglyMeasurable (fun y ↦ ∑ i ∈ F, ψ i z • g i y) ν :=
    Finset.aestronglyMeasurable_fun_sum F fun i hi ↦ ((hg_meas i hi).const_smul (ψ i z) :
      AEStronglyMeasurable (fun y ↦ ψ i z • g i y) ν)
  let K₀ (t : ℝ) := stripPoissonKernel₀ θ t / (1 - θ)
  let K₁ (t : ℝ) := stripPoissonKernel₁ θ t / θ
  have hK₀_m : ∫ t, K₀ t = 1 := by
    simp [K₀, integral_div, integral_stripPoissonKernel₀ hθ, h1θ.ne']
  have hK₁_m : ∫ t, K₁ t = 1 := by
    simp [K₁, integral_div, integral_stripPoissonKernel₁ hθ, hθ.1.ne']
  have hK_em {K : ℝ → ℝ} (hKnn : ∀ t, 0 ≤ K t) (hKi : Integrable K volume) (hKm : ∫ t, K t = 1) :
      ∫⁻ t : ℝ, ENNReal.ofReal (K t) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hKi (Eventually.of_forall hKnn), hKm,
      ENNReal.ofReal_one]
  rcases eq_or_ne P₀ ⊤ with rfl | hP₀_top <;> rcases eq_or_ne P₁ ⊤ with rfl | hP₁_top
  · rw [interpExponentInfty_top_top, eLpNorm_exponent_top (hG_meas _)]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    filter_upwards [strip_poisson_top_line_ae F ψ g hψ_diff hg_meas 0 (by simpa using hbd₀),
      strip_poisson_top_line_ae F ψ g hψ_diff hg_meas 1 hbd₁] with y hy0 hy1
    have hpt := enorm_rpow_le_strip_poisson_lintegral ((Differentiable.fun_sum fun i hi ↦
      (hψ_diff i hi).smul_const (g i y)).differentiableOn.diffContOnCl)
      (isBounded_strip_sum F ψ g hψ_bd y) hθ one_pos one_pos
    simp only [ENNReal.rpow_one, mul_one, div_one, zero_add] at hpt hy0
    have hK₀_em := hK_em (fun t ↦ div_nonneg (stripPoissonKernel₀_pos hθ t).le h1θ.le)
      ((integrable_stripPoissonKernel₀ hθ).div_const (1 - θ)) hK₀_m
    have hK₁_em := hK_em (fun t ↦ div_nonneg (stripPoissonKernel₁_pos hθ t).le hθ.1.le)
      ((integrable_stripPoissonKernel₁ hθ).div_const θ) hK₁_m
    refine hpt.trans (mul_le_mul' (ENNReal.rpow_le_rpow ((lintegral_mono fun t ↦
      mul_le_mul_left (hy0 t) _).trans_eq (by rw [lintegral_const_mul'' _
        ((continuous_stripPoissonKernel₀ hθ).div_const (1 - θ)).aemeasurable.ennreal_ofReal,
        hK₀_em, mul_one])) h1θ.le) (ENNReal.rpow_le_rpow ((lintegral_mono fun t ↦
      mul_le_mul_left (hy1 t) _).trans_eq (by rw [lintegral_const_mul'' _
        ((continuous_stripPoissonKernel₁ hθ).div_const θ).aemeasurable.ennreal_ofReal,
        hK₁_em, mul_one])) hθ.1.le))
  · exact strip_poisson_top_left_le hP₁ hP₁_top hθ F ψ g hψ_diff hψ_bd hg_meas
      (hg_fin₁ (lt_top_iff_ne_top.2 hP₁_top)) hbd₀ hbd₁
  · have h0_eq (t : ℝ) : (1 : ℂ) - (t : ℂ) * I = 1 + ((-t : ℝ) : ℂ) * I := by push_cast; ring
    have h1_eq (t : ℝ) : (1 : ℂ) - (1 + (t : ℂ) * I) = ((-t : ℝ) : ℂ) * I := by push_cast; ring
    rw [mul_comm]; simpa only [interpExponentInfty_symm P₀ ⊤ θ, show (1 : ℂ) - ((1 - θ : ℝ) : ℂ) =
        θ from by push_cast; ring, sub_sub_cancel] using
      strip_poisson_top_left_le hP₀ hP₀_top ⟨sub_pos.2 hθ.2, sub_lt_self _ hθ.1⟩ F
        (fun i z ↦ ψ i (1 - z)) g (fun i hi ↦ (hψ_diff i hi).comp (by fun_prop))
        (fun i hi ↦ let ⟨M, hM⟩ := hψ_bd i hi; ⟨M, fun z hz ↦ hM (1 - z)
          ⟨by simp [sub_nonneg.2 hz.2], by simp [hz.1]⟩⟩)
        hg_meas (hg_fin₀ (lt_top_iff_ne_top.2 hP₀_top))
        (fun t ↦ by simpa [h0_eq t] using hbd₁ (-t)) (fun t ↦ by simpa [h1_eq t] using hbd₀ (-t))
  · have hP₀r := ENNReal.toReal_pos hP₀.ne' hP₀_top
    have hP₁r := ENNReal.toReal_pos hP₁.ne' hP₁_top
    have hPtop := interpExponentInfty_lt_top_of_left (p₁ := P₁) (lt_top_iff_ne_top.2 hP₀_top) hθ.2
    let P_r := (interpExponentInfty P₀ P₁ θ).toReal
    have hPr : 0 < P_r := ENNReal.toReal_pos hP.ne' hPtop.ne
    have hPr_eq : P_r = interpExponent P₀.toReal P₁.toReal θ := by
      simp only [P_r, interpExponentInfty_eq_interpExponent hP₀ (lt_top_iff_ne_top.2 hP₀_top) hP₁
        (lt_top_iff_ne_top.2 hP₁_top) (Ioo_subset_Icc_self hθ), ENNReal.toReal_ofReal
        (interpExponent_pos hP₀r hP₁r (Ioo_subset_Icc_self hθ)).le]
    let r := min P₀.toReal P₁.toReal / 2; have hr : 0 < r := half_pos (lt_min hP₀r hP₁r)
    have hl₀ := lintegral_rpow_poisson_unweighted_le F ψ g hψ_diff hg_meas (fun t ↦ div_nonneg
        (stripPoissonKernel₀_pos hθ t).le h1θ.le) ((integrable_stripPoissonKernel₀ hθ).div_const
        (1 - θ)) hK₀_m 0 hP₀ hP₀_top hr ((half_lt_self (lt_min hP₀r hP₁r)).trans_le
        (min_le_left _ _)) (hg_fin₀ (lt_top_iff_ne_top.2 hP₀_top)) (by simpa using hbd₀)
    have hl₁ := lintegral_rpow_poisson_unweighted_le F ψ g hψ_diff hg_meas (fun t ↦ div_nonneg
        (stripPoissonKernel₁_pos hθ t).le hθ.1.le) ((integrable_stripPoissonKernel₁ hθ).div_const
        θ) hK₁_m 1 hP₁ hP₁_top hr ((half_lt_self (lt_min hP₀r hP₁r)).trans_le
        (min_le_right _ _)) (hg_fin₁ (lt_top_iff_ne_top.2 hP₁_top)) (by simpa using hbd₁)
    let q₀ := P₀.toReal / ((1 - θ) * P_r); let q₁ := P₁.toReal / (θ * P_r)
    have hq₀_pos := div_pos hP₀r (mul_pos h1θ hPr)
    have hq₁_pos := div_pos hP₁r (mul_pos hθ.1 hPr)
    have hinv : q₀⁻¹ + q₁⁻¹ = 1 := by
      dsimp only [q₀, q₁]; rw [inv_div, inv_div, mul_div_right_comm, mul_div_right_comm,
        ← add_mul, ← inv_interpExponent P₀.toReal P₁.toReal θ, ← hPr_eq, inv_mul_cancel₀ hPr.ne']
    have hconj : q₀.HolderConjugate q₁ := (Real.holderConjugate_iff).2
      ⟨(inv_lt_one_iff₀.1 (by linarith [inv_pos.2 hq₁_pos])).resolve_left hq₀_pos.not_ge, hinv⟩
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq ν hconj
      (hl₀.1.pow_const (1 / q₀)) (hl₁.1.pow_const (1 / q₁))
    have hf0 := hP₀r.ne'; have hf1 := hP₁r.ne'; have hf1θ := h1θ.ne'; have hfθ := hθ.1.ne'
    have hfP := hPr.ne'; have hfr := hr.ne'
    simp only [← ENNReal.rpow_mul, show P₀.toReal / r * (1 / q₀) = (1 - θ) * P_r / r by
        dsimp only [q₀]; field_simp, show P₁.toReal / r * (1 / q₁) = θ * P_r / r by
        dsimp only [q₁]; field_simp, show (1 - θ) * P_r / r * q₀ = P₀.toReal / r by
        dsimp only [q₀]; field_simp, show θ * P_r / r * q₁ = P₁.toReal / r by
        dsimp only [q₁]; field_simp, Complex.ofReal_zero, zero_add, Complex.ofReal_one] at hholder
    have hlint : ∫⁻ y, ‖∑ i ∈ F, ψ i (θ : ℂ) • g i y‖ₑ ^ P_r ∂ν ≤
        (X₀ ^ P₀.toReal) ^ (1 / q₀) * (X₁ ^ P₁.toReal) ^ (1 / q₁) :=
      (lintegral_mono fun y ↦ enorm_rpow_le_strip_poisson_lintegral ((Differentiable.fun_sum
        fun i hi ↦ (hψ_diff i hi).smul_const (g i y)).differentiableOn.diffContOnCl)
        (isBounded_strip_sum F ψ g hψ_bd y) hθ hr hPr).trans (hholder.trans (mul_le_mul'
        (ENNReal.rpow_le_rpow (by simpa using hl₀.2) (one_div_nonneg.2 hq₀_pos.le))
        (ENNReal.rpow_le_rpow (by simpa using hl₁.2) (one_div_nonneg.2 hq₁_pos.le))))
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hP.ne' hPtop.ne (hG_meas _)]
    refine (ENNReal.rpow_le_rpow hlint (one_div_nonneg.2 hPr.le)).trans_eq ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hPr.le), ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show P₀.toReal * (1 / q₀ * (1 / P_r)) = 1 - θ by simp only [q₀]; field_simp,
      show P₁.toReal * (1 / q₁ * (1 / P_r)) = θ by simp only [q₁]; field_simp]

private lemma eLpNorm_multilinear_simple_infty_le {m : ℕ} {α β B : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup B] [NormedSpace ℂ B] {μ : Fin m → Measure α}
    {ν : Measure β} {W : Fin m → Submodule ℂ (α → ℂ)}
    (T : MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ W j) (β → B)) {p₀ p₁ : Fin m → ℝ≥0∞}
    {P₀ P₁ : ℝ≥0∞} {θ M₀ M₁ : ℝ} (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hT_meas : ∀ g, AEStronglyMeasurable (T g) ν)
    (hbound₀ : ∀ g,
      eLpNorm (T g) P₀ ν ≤ ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (p₀ j) (μ j))
    (hbound₁ : ∀ g,
      eLpNorm (T g) P₁ ν ≤ ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (p₁ j) (μ j))
    {κ : Fin m → Type*} (S : ∀ j, Finset (κ j)) (A : ∀ j, κ j → Set α)
    (hA_meas : ∀ j k, k ∈ S j → MeasurableSet (A j k))
    (hA_fin : ∀ j k, k ∈ S j → (μ j) (A j k) < ⊤)
    (hA_pos : ∀ j k, k ∈ S j → 0 < (μ j) (A j k))
    (hA_disj : ∀ j, (S j : Set (κ j)).PairwiseDisjoint (A j))
    (hA_memW : ∀ j k, k ∈ S j → (A j k).indicator (1 : α → ℂ) ∈ W j) (c : ∀ j, κ j → ℂ) :
    let p := fun j ↦ interpExponentInfty (p₀ j) (p₁ j) θ; let P := interpExponentInfty P₀ P₁ θ
    let sW : ∀ j : Fin m, W j := fun j ↦
      ∑ k ∈ (S j).attach, c j k.1 • ⟨(A j k.1).indicator 1, hA_memW j k.1 k.2⟩
    eLpNorm (T sW) P ν ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ∏ j, eLpNorm (sW j : α → ℂ) (p j) (μ j) := by
  classical
  intro p P sW
  have h1θ := sub_pos.2 hθ.2; have hP := interpExponentInfty_pos hP₀ hP₁ (Ioo_subset_Icc_self hθ)
  have hp (j : Fin m) := interpExponentInfty_pos (hp₀ j) (hp₁ j) (Ioo_subset_Icc_self hθ)
  let indW (j : Fin m) (k : {k // k ∈ S j}) : W j := ⟨(A j k.1).indicator 1, hA_memW j k.1 k.2⟩
  have hs_coe (d : ∀ j, κ j → ℂ) (j : Fin m) :
      ((∑ k ∈ (S j).attach, d j k.1 • indW j k : W j) : α → ℂ) =
        fun x ↦ ∑ k ∈ S j, (A j k).indicator (fun _ ↦ d j k) x := by
    ext x; rw [show ((∑ k ∈ (S j).attach, d j k.1 • indW j k : W j) : α → ℂ) =
        ∑ k ∈ (S j).attach, d j k.1 • (A j k.1).indicator (1 : α → ℂ) by simp [indW],
      Finset.sum_apply, Finset.sum_attach (S j) fun k ↦ (d j k • (A j k).indicator 1) x]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hxk : x ∈ A j k <;> simp [hxk]
  have hsW_coe (j : Fin m) :
      (sW j : α → ℂ) = fun x ↦ ∑ k ∈ S j, (A j k).indicator (fun _ ↦ c j k) x := hs_coe c j
  have hsW_meas (j : Fin m) : AEStronglyMeasurable (sW j : α → ℂ) (μ j) :=
    hsW_coe j ▸ (Finset.measurable_sum (S j) fun k hk ↦
      measurable_const.indicator (hA_meas j k hk)).aestronglyMeasurable
  by_cases hzero : ∃ j : Fin m, eLpNorm (sW j : α → ℂ) (p j) (μ j) = 0
  · obtain ⟨j₀, hj₀⟩ := hzero
    have h0 := (eLpNorm_eq_zero_iff (hp₀ j₀).ne').2 ((eLpNorm_eq_zero_iff (hp j₀).ne').1 hj₀)
    rw [(eLpNorm_eq_zero_iff hP.ne').2 ((eLpNorm_eq_zero_iff hP₀.ne').1 (le_antisymm
      ((hbound₀ sW).trans (by rw [Finset.prod_eq_zero (Finset.mem_univ j₀) h0, mul_zero]))
      zero_le))]; exact zero_le
  push Not at hzero; have hsW_lt_top (j : Fin m) : eLpNorm (sW j : α → ℂ) (p j) (μ j) < ⊤ := by
    rw [hsW_coe j]; rcases eq_or_ne (p j) ⊤ with hptop | hptop
    · rw [hptop]; exact (eLpNorm_simple_le_of_bound (hA_meas j) (hA_disj j) (hptop ▸ hp j)
        (Finset.sum_nonneg fun k _ ↦ norm_nonneg _)
        (fun _ k hk ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) hk)
        (fun h ↦ absurd rfl h)).trans_lt ENNReal.ofReal_lt_top
    · have hpr := ENNReal.toReal_pos (hp j).ne' hptop
      rw [← ENNReal.ofReal_toReal hptop, eLpNorm_simple_eq_sum_rpow (c j) (hA_meas j) (hA_disj j)
        hpr]; exact ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 hpr.le) (ENNReal.sum_lt_top.2
          fun k hk ↦ ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hA_fin j k hk)).ne
  let N (j : Fin m) := (eLpNorm (sW j : α → ℂ) (p j) (μ j)).toReal
  have hN_eq (j : Fin m) := ENNReal.ofReal_toReal (hsW_lt_top j).ne
  have hN_pos (j : Fin m) : 0 < N j := ENNReal.toReal_pos (hzero j) (hsW_lt_top j).ne
  have hc_le_N_top (j : Fin m) (htop : p j = ⊤) (k : κ j) (hk : k ∈ S j) : ‖c j k‖ ≤ N j := by
    have hae := ae_le_eLpNormEssSup (f := (sW j : α → ℂ)) (μ := μ j)
    rw [← eLpNorm_exponent_top (hsW_meas j), ← htop, ← hN_eq j] at hae
    obtain ⟨x, hxk, hxbd⟩ := nonempty_of_measure_ne_zero
      (((measure_sdiff_null (ae_iff.1 hae)).symm ▸ hA_pos j k hk).trans_le (measure_mono
        (t := A j k ∩ {x | ‖(sW j : α → ℂ) x‖ₑ ≤ ENNReal.ofReal (N j)}) fun x hx ↦
          ⟨hx.1, not_not.1 hx.2⟩)).ne'
    have hval : (sW j : α → ℂ) x = c j k := by
      rw [hsW_coe j]; exact (Finset.sum_eq_single k (fun k' hk' hne ↦ indicator_of_notMem
        (fun hx' ↦ (hA_disj j hk' hk hne).le_bot ⟨hx', hxk⟩) _) (fun h ↦ absurd hk h)).trans
        (indicator_of_mem hxk _)
    change ‖(sW j : α → ℂ) x‖ₑ ≤ ENNReal.ofReal (N j) at hxbd
    rw [hval, ← ofReal_norm] at hxbd; exact (ENNReal.ofReal_le_ofReal_iff (hN_pos j).le).1 hxbd
  have hsum_eq_fin (j : Fin m) (hntop : p j ≠ ⊤) :
      ∑ k ∈ S j, ENNReal.ofReal (‖c j k‖ ^ (p j).toReal) * (μ j) (A j k) =
        ENNReal.ofReal (N j ^ (p j).toReal) := by
    have hpr := ENNReal.toReal_pos (hp j).ne' hntop
    have h1 := eLpNorm_simple_eq_sum_rpow (μ := μ j) (c j) (hA_meas j) (hA_disj j) hpr
    rw [ENNReal.ofReal_toReal hntop, ← hsW_coe j, ← hN_eq j] at h1
    have h2 := congrArg (· ^ (p j).toReal) h1.symm
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one,
      ENNReal.ofReal_rpow_of_nonneg (hN_pos j).le hpr.le] at h2
  let q₀ (j : Fin m) := (p₀ j)⁻¹.toReal; let q₁ (j : Fin m) := (p₁ j)⁻¹.toReal
  have hq_convex (j : Fin m) (hnot : ¬(p₀ j = ⊤ ∧ p₁ j = ⊤)) :
      (p j).toReal * ((1 - θ) * q₀ j + θ * q₁ j) = 1 := by
    have hpr := ENNReal.toReal_pos (hp j).ne' fun htop ↦
      hnot ((interpExponentInfty_eq_top_iff hθ).1 htop)
    rw [← show (p j)⁻¹.toReal = (1 - θ) * q₀ j + θ * q₁ j from by
      dsimp only [p, q₀, q₁]; rw [inv_interpExponentInfty, ENNReal.toReal_add
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_lt_top.2 (hp₀ j)).ne)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_lt_top.2 (hp₁ j)).ne),
        ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal h1θ.le,
        ENNReal.toReal_ofReal hθ.1.le], ENNReal.toReal_inv, mul_inv_cancel₀ hpr.ne']
  let φ (j : Fin m) (k : κ j) (z : ℂ) : ℂ :=
    if p₀ j = ⊤ ∧ p₁ j = ⊤ then c j k else if c j k = 0 then 0
    else (c j k / (‖c j k‖ : ℂ)) * (N j : ℂ) * Complex.exp (((((p j).toReal * q₀ j : ℝ) : ℂ) *
      (1 - z) + (((p j).toReal * q₁ j : ℝ) : ℂ) * z) * (Real.log (‖c j k‖ / N j) : ℂ))
  have hφ_diff (j : Fin m) (k : κ j) : Differentiable ℂ (φ j k) := by
    by_cases htop : p₀ j = ⊤ ∧ p₁ j = ⊤ <;> [simp [φ, htop]; skip]
    by_cases hc0 : c j k = 0 <;> simp only [φ, htop, hc0, ↓reduceIte]
    exacts [differentiable_const 0, by fun_prop]
  have hφ_bd (j : Fin m) (k : κ j) :
      ∃ M_jk : ℝ, ∀ z ∈ verticalClosedStrip 0 1, ‖φ j k z‖ ≤ M_jk := by
    by_cases htop : p₀ j = ⊤ ∧ p₁ j = ⊤; · exact ⟨‖c j k‖, fun z _ ↦ by simp [φ, htop]⟩
    by_cases hc0 : c j k = 0; · exact ⟨0, fun z _ ↦ by simp [φ, htop, hc0]⟩
    refine ⟨N j * Real.exp (((p j).toReal * q₀ j + (p j).toReal * q₁ j) *
      |Real.log (‖c j k‖ / N j)|), fun z hz ↦ ?_⟩
    simp only [φ, htop, hc0, ↓reduceIte, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (norm_pos_iff.2 hc0), div_self (norm_pos_iff.2 hc0).ne', one_mul,
      abs_of_pos (hN_pos j), Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hN_pos j).le
    have hpq0 : 0 ≤ (p j).toReal * q₀ j := by positivity
    have hpq1 : 0 ≤ (p j).toReal * q₁ j := by positivity
    rw [show (((((p j).toReal * q₀ j : ℝ) : ℂ) * (1 - z) + (((p j).toReal * q₁ j : ℝ) : ℂ) * z) *
        (Real.log (‖c j k‖ / N j) : ℂ)).re = ((p j).toReal * q₀ j * (1 - z.re) +
        (p j).toReal * q₁ j * z.re) * Real.log (‖c j k‖ / N j) by
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re]]
    refine (le_abs_self _).trans ?_
    rw [abs_mul, abs_of_nonneg (add_nonneg (mul_nonneg hpq0 (sub_nonneg.2 hz.2))
      (mul_nonneg hpq1 hz.1))]
    exact mul_le_mul_of_nonneg_right (add_le_add (mul_le_of_le_one_right hpq0
      (sub_le_self 1 hz.1)) (mul_le_of_le_one_right hpq1 hz.2)) (abs_nonneg _)
  have hφ_theta (j : Fin m) (k : κ j) : φ j k (θ : ℂ) = c j k := by
    by_cases htop : p₀ j = ⊤ ∧ p₁ j = ⊤; · simp [φ, htop]
    by_cases hc0 : c j k = 0; · simp [φ, htop, hc0]
    simp only [φ, htop, hc0, ↓reduceIte]
    rw [show (((((p j).toReal * q₀ j : ℝ) : ℂ) * (1 - (θ : ℂ)) +
        (((p j).toReal * q₁ j : ℝ) : ℂ) * (θ : ℂ))) = (1 : ℂ) from by
        have := hq_convex j htop; exact_mod_cast (by linear_combination this :
          (p j).toReal * q₀ j * (1 - θ) + (p j).toReal * q₁ j * θ = 1),
      one_mul, Complex.ofReal_log (div_pos (norm_pos_iff.2 hc0) (hN_pos j)).le,
      Complex.exp_log (Complex.ofReal_ne_zero.2 (div_pos (norm_pos_iff.2 hc0) (hN_pos j)).ne')]
    have : (‖c j k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_pos_iff.2 hc0).ne'
    have : (N j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (hN_pos j).ne'; push_cast; field_simp
  let FW (z : ℂ) (j : Fin m) : W j := ∑ k ∈ (S j).attach, φ j k.1 z • indW j k
  have hFW_θ : FW (θ : ℂ) = sW :=
    funext fun j ↦ Finset.sum_congr rfl fun k _ ↦ congrArg (· • _) (hφ_theta j k.1)
  let F_idx : Finset (∀ j : Fin m, {k // k ∈ S j}) := Fintype.piFinset fun j ↦ (S j).attach
  let ψ (idx : ∀ j : Fin m, {k // k ∈ S j}) (z : ℂ) := ∏ j : Fin m, φ j (idx j).1 z
  let g_idx (idx : ∀ j : Fin m, {k // k ∈ S j}) := T (fun j ↦ indW j (idx j))
  have hT_exp (z : ℂ) : T (FW z) = fun y ↦ ∑ idx ∈ F_idx, ψ idx z • g_idx idx y := by
    have hmap : T (FW z) = ∑ idx ∈ F_idx, ψ idx z • g_idx idx := by
      dsimp only [FW, F_idx, ψ, g_idx]; rw [T.map_sum_finset]; exact Finset.sum_congr rfl
        fun idx _ ↦ by simpa using T.map_smul_univ (fun j ↦ φ j (idx j).1 z) _
    ext y; rw [hmap, Finset.sum_apply]; rfl
  have hFW_bd (s : ℝ) (hs : s = 0 ∨ s = 1) (pe : Fin m → ℝ≥0∞) (qe : Fin m → ℝ)
      (hpe_pos : ∀ j, 0 < pe j) (hqe : ∀ j, qe j = (pe j)⁻¹.toReal)
      (hp_ntop_of : ∀ j, pe j ≠ ⊤ → p j ≠ ⊤)
      (hqs : ∀ j, (if s = 0 then q₀ j else q₁ j) = qe j) (t : ℝ) (j : Fin m) :
      eLpNorm (FW ((s : ℂ) + (t : ℂ) * I) j : α → ℂ) (pe j) (μ j) ≤ ENNReal.ofReal (N j) := by
    rw [hs_coe (fun j k ↦ φ j k ((s : ℂ) + (t : ℂ) * I)) j]
    refine eLpNorm_simple_le_of_bound (hA_meas j) (hA_disj j) (hpe_pos j) (hN_pos j).le
      (fun htop_pe k hk ↦ ?_) fun hntop_pe ↦ ?_
    · by_cases htop : p₀ j = ⊤ ∧ p₁ j = ⊤
      · simpa [φ, htop] using hc_le_N_top j ((interpExponentInfty_eq_top_iff hθ).2 htop) k hk
      · by_cases hc0 : c j k = 0; · simpa [φ, htop, hc0] using (hN_pos j).le
        have hre : (((((p j).toReal * q₀ j : ℝ) : ℂ) * (1 - ((s : ℂ) + (t : ℂ) * I)) +
            (((p j).toReal * q₁ j : ℝ) : ℂ) * ((s : ℂ) + (t : ℂ) * I)) *
            (Real.log (‖c j k‖ / N j) : ℂ)).re = 0 := by
          rcases hs with rfl | rfl <;> have hq0 := hqs j <;> simp_all [hqe j, Complex.mul_re]
        simp only [φ, htop, hc0, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (norm_pos_iff.2 hc0), div_self (norm_pos_iff.2 hc0).ne',
          one_mul, abs_of_pos (hN_pos j), Complex.norm_exp, hre, Real.exp_zero, mul_one, le_refl]
    · have hntop_p := hp_ntop_of j hntop_pe; have hpr := ENNReal.toReal_pos (hp j).ne' hntop_p
      have hper := ENNReal.toReal_pos (hpe_pos j).ne' hntop_pe
      have htop_not : ¬(p₀ j = ⊤ ∧ p₁ j = ⊤) := fun h ↦
        hntop_p ((interpExponentInfty_eq_top_iff hθ).2 h)
      have hnorm_pow (k : κ j) : ‖φ j k ((s : ℂ) + (t : ℂ) * I)‖ ^ (pe j).toReal =
          N j ^ ((pe j).toReal - (p j).toReal) * ‖c j k‖ ^ (p j).toReal := by
        by_cases hc0 : c j k = 0
        · simp only [φ, htop_not, hc0, ↓reduceIte, norm_zero, Real.zero_rpow hper.ne']
          rw [Real.zero_rpow hpr.ne', mul_zero]
        · have hratio : 0 < ‖c j k‖ / N j := div_pos (norm_pos_iff.2 hc0) (hN_pos j)
          have hre : (((((p j).toReal * q₀ j : ℝ) : ℂ) * (1 - ((s : ℂ) + (t : ℂ) * I)) +
              (((p j).toReal * q₁ j : ℝ) : ℂ) * ((s : ℂ) + (t : ℂ) * I)) *
              (Real.log (‖c j k‖ / N j) : ℂ)).re =
              (p j).toReal * qe j * Real.log (‖c j k‖ / N j) := by
            rcases hs with rfl | rfl <;> have hq0 := hqs j <;> simp_all [Complex.mul_re]
          have hnv : ‖φ j k ((s : ℂ) + (t : ℂ) * I)‖ =
              N j * (‖c j k‖ / N j) ^ ((p j).toReal / (pe j).toReal) := by
            simp only [φ, htop_not, hc0, ↓reduceIte, norm_mul, norm_div, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (norm_pos_iff.2 hc0),
              div_self (norm_pos_iff.2 hc0).ne', one_mul, abs_of_pos (hN_pos j), Complex.norm_exp,
              hre, hqe j, ENNReal.toReal_inv]
            rw [← div_eq_mul_inv, Real.rpow_def_of_pos hratio, mul_comm (Real.log _)]
          rw [hnv, Real.mul_rpow (hN_pos j).le (Real.rpow_nonneg hratio.le _),
            ← Real.rpow_mul hratio.le, div_mul_cancel₀ _ hper.ne',
            Real.div_rpow (norm_nonneg _) (hN_pos j).le, mul_div_left_comm,
            ← Real.rpow_sub (hN_pos j), mul_comm]
      refine le_of_eq ?_
      rw [show (∑ k ∈ S j, ENNReal.ofReal (‖φ j k ((s : ℂ) + (t : ℂ) * I)‖ ^ (pe j).toReal) *
          (μ j) (A j k)) = ENNReal.ofReal (N j ^ ((pe j).toReal - (p j).toReal)) *
          ∑ k ∈ S j, ENNReal.ofReal (‖c j k‖ ^ (p j).toReal) * (μ j) (A j k) from by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by
          rw [hnorm_pow k, ENNReal.ofReal_mul (Real.rpow_nonneg (hN_pos j).le _), mul_assoc],
        hsum_eq_fin j hntop_p, ← ENNReal.ofReal_mul (Real.rpow_nonneg (hN_pos j).le _),
        ← Real.rpow_add (hN_pos j), sub_add_cancel]
  have hind_fin {Pe : ℝ≥0∞} {pe : Fin m → ℝ≥0∞} {Me : ℝ} (hPe : 0 < Pe) (hPe_lt : Pe < ⊤)
      (hpe : ∀ j, 0 < pe j)
      (hb : ∀ g, eLpNorm (T g) Pe ν ≤ ENNReal.ofReal Me * ∏ j, eLpNorm (g j : α → ℂ) (pe j) (μ j))
      (idx : ∀ j : Fin m, {k // k ∈ S j}) : ∫⁻ y, ‖g_idx idx y‖ₑ ^ Pe.toReal ∂ν < ⊤ :=
    (ENNReal.rpow_lt_top_iff_of_pos (one_div_pos.2 (ENNReal.toReal_pos hPe.ne' hPe_lt.ne))).1 <|
      (eLpNorm_eq_lintegral_rpow_eNorm_toReal hPe.ne' hPe_lt.ne (hT_meas _)) ▸ (hb _).trans_lt <|
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top <| ENNReal.prod_lt_top fun j _ ↦ by
          rw [show (indW j (idx j) : α → ℂ) = (A j (idx j).1).indicator fun _ ↦ (1 : ℂ) from rfl]
          rcases eq_or_ne (pe j) ⊤ with htop | hntop
          · rw [htop, eLpNorm_exponent_top (aestronglyMeasurable_const.indicator
              (hA_meas j (idx j).1 (idx j).2))]
            exact (eLpNormEssSup_le_of_ae_bound (C := 1) (Eventually.of_forall fun x ↦ by
              by_cases hx : x ∈ A j (idx j).1 <;> simp [hx])).trans_lt ENNReal.ofReal_lt_top
          · rw [eLpNorm_indicator_const (hA_meas j (idx j).1 (idx j).2).nullMeasurableSet
              (hpe j).ne' hntop, eNorm_one, one_mul]
            exact ENNReal.rpow_lt_top_of_nonneg (by positivity) (hA_fin j (idx j).1 (idx j).2).ne
  have hstrip := strip_poisson_infty_le hP₀ hP₁ hθ F_idx ψ g_idx
    (fun idx _ ↦ by rw [show (ψ idx) = ∏ j : Fin m, φ j (idx j).1 from funext fun z ↦ by
                      simp [ψ]]
                    exact Differentiable.finsetProd fun j _ ↦ hφ_diff j (idx j).1)
    (fun idx _ ↦ by choose Mj hMj using fun j : Fin m ↦ hφ_bd j (idx j).1
                    exact ⟨∏ j : Fin m, Mj j, fun z hz ↦ (norm_prod _ _).le.trans
                      (by gcongr with j _; exact hMj j z hz)⟩)
    (fun idx _ ↦ hT_meas _) (fun h idx _ ↦ hind_fin hP₀ h hp₀ hbound₀ idx)
    (fun h idx _ ↦ hind_fin hP₁ h hp₁ hbound₁ idx)
    (fun t ↦ (hT_exp _).symm ▸ (hbound₀ _).trans (mul_le_mul_right (Finset.prod_le_prod
      fun j _ ↦ by simpa using hFW_bd 0 (Or.inl rfl) p₀ q₀ hp₀ (fun _ ↦ rfl) (fun j h htop ↦
        h ((interpExponentInfty_eq_top_iff hθ).1 htop).1) (fun _ ↦ by simp) t j) _))
    (fun t ↦ (hT_exp _).symm ▸ (hbound₁ _).trans (mul_le_mul_right (Finset.prod_le_prod
      fun j _ ↦ by simpa using hFW_bd 1 (Or.inr rfl) p₁ q₁ hp₁ (fun _ ↦ rfl) (fun j h htop ↦
        h ((interpExponentInfty_eq_top_iff hθ).1 htop).2) (fun _ ↦ by simp) t j) _))
  rw [← hT_exp, hFW_θ] at hstrip
  refine hstrip.trans_eq ?_; rw [← Finset.prod_congr rfl fun j _ ↦ hN_eq j]
  rw [ENNReal.mul_rpow_of_nonneg _ _ h1θ.le, ENNReal.mul_rpow_of_nonneg _ _ hθ.1.le,
    mul_mul_mul_comm, ← ENNReal.rpow_add _ _ (Finset.prod_ne_zero_iff.2 fun j _ ↦
      (ENNReal.ofReal_pos.2 (hN_pos j)).ne') (ENNReal.prod_lt_top fun _ _ ↦
        ENNReal.ofReal_lt_top).ne, show (1 - θ) + θ = 1 by ring, ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hM₀ h1θ.le, ENNReal.ofReal_rpow_of_nonneg hM₁ hθ.1.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hM₀ _)]

private lemma exists_simple_approx_bounded_finMeas {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} (hf_meas : AEStronglyMeasurable f μ)
    {U : Set α} (hU_meas : MeasurableSet U) (hU_fin : μ U < ⊤) (hf_supp : ∀ x ∉ U, f x = 0)
    {B : ℝ} (hB : 0 ≤ B) (hf_bd : ∀ x, ‖f x‖ ≤ B) (n : ℕ) :
    ∃ (S : Finset (ℤ × ℤ)) (A : ℤ × ℤ → Set α) (c : ℤ × ℤ → ℂ),
      (∀ k ∈ S, MeasurableSet (A k) ∧ μ (A k) < ⊤ ∧ 0 < μ (A k) ∧ A k ⊆ U) ∧
      (S : Set (ℤ × ℤ)).PairwiseDisjoint A ∧
      (∀ᵐ x ∂μ, ‖∑ k ∈ S, (A k).indicator (fun _ ↦ c k) x‖ ≤ ‖f x‖) ∧
      (∀ᵐ x ∂μ, ‖f x - ∑ k ∈ S, (A k).indicator (fun _ ↦ c k) x‖ ≤ 2 * B / ((n : ℝ) + 1)) := by
  classical
  rcases eq_or_lt_of_le hB with rfl | hBpos
  · exact ⟨∅, fun _ ↦ ∅, fun _ ↦ 0, fun _ hk ↦ by simp at hk, by simp,
      Eventually.of_forall fun _ ↦ by simp,
      Eventually.of_forall fun x ↦ by simp [norm_le_zero_iff.1 (hf_bd x)]⟩
  let δ : ℝ := B / ((n : ℝ) + 1); have hδ : 0 < δ := by positivity
  let step (y : ℝ) : ℤ := if 0 ≤ y then ⌊y / δ⌋ else -⌊(-y) / δ⌋
  have hstep_bd (y : ℝ) : |(step y : ℝ) * δ| ≤ |y| ∧ |y - (step y : ℝ) * δ| ≤ δ := by
    dsimp only [step]; split_ifs with hy
    · have h1 := (le_div_iff₀ hδ).1 (Int.floor_le (y / δ))
      have h2 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one (y / δ))
      rw [abs_of_nonneg (mul_nonneg (Int.cast_nonneg (Int.floor_nonneg.2 (div_nonneg hy hδ.le)))
        hδ.le), abs_of_nonneg hy, abs_of_nonneg (sub_nonneg.2 h1)]; exact ⟨h1, by linarith⟩
    · push Not at hy; have h1 := (le_div_iff₀ hδ).1 (Int.floor_le ((-y) / δ))
      have h2 := (div_lt_iff₀ hδ).1 (Int.lt_floor_add_one ((-y) / δ))
      rw [Int.cast_neg, neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (Int.cast_nonneg
        (Int.floor_nonneg.2 (div_nonneg (neg_nonneg.2 hy.le) hδ.le))) hδ.le),
        abs_of_neg hy, abs_of_nonpos (by linarith)]; exact ⟨h1, by linarith⟩
  have hstep_mem (y : ℝ) (hy : |y| ≤ B) : step y ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ) := by
    have hfl (t : ℝ) (ht : t ≤ B) : ⌊t / δ⌋ ≤ (n + 1 : ℤ) := Int.floor_le_iff.2 (by
      rw [Int.cast_add, Int.cast_natCast, Int.cast_one, ← show B / δ = (n : ℝ) + 1 by
        dsimp [δ]; field_simp]
      exact ((div_le_div_iff_of_pos_right hδ).2 ht).trans_lt (by linarith))
    dsimp only [step]; split_ifs with h
    · exact Finset.mem_Icc.2 ⟨le_trans (by omega) (Int.floor_nonneg.2 (div_nonneg h hδ.le)),
        hfl y (abs_le.1 hy).2⟩
    · exact Finset.mem_Icc.2 ⟨neg_le_neg (hfl (-y) (by linarith [(abs_le.1 hy).1])),
        (neg_nonpos.2 (Int.floor_nonneg.2 (div_nonneg (neg_nonneg.2 (not_le.1 h).le)
          hδ.le))).trans (by omega)⟩
  let f₀ := hf_meas.mk f; have hf₀_meas := hf_meas.stronglyMeasurable_mk.measurable
  let sm {g : α → ℝ} (hg : Measurable g) : Measurable (fun x ↦ step (g x)) := Measurable.ite
    (measurableSet_le measurable_const hg) (hg.div_const δ).floor (hg.neg.div_const δ).floor.neg
  let S₀ := Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ) ×ˢ Finset.Icc (-(n + 1 : ℤ)) (n + 1 : ℤ)
  let A (k : ℤ × ℤ) := (U ∩ {x | ‖f₀ x‖ ≤ B}) ∩ {x | step (f₀ x).re = k.1 ∧ step (f₀ x).im = k.2}
  let c (k : ℤ × ℤ) : ℂ := ((k.1 : ℝ) * δ : ℂ) + ((k.2 : ℝ) * δ : ℂ) * I
  let S := S₀.filter fun k ↦ 0 < μ (A k)
  refine ⟨S, A, c, fun k hk ↦ ⟨(hU_meas.inter
        (measurableSet_le hf₀_meas.norm measurable_const)).inter
      (((sm (Complex.continuous_re.measurable.comp hf₀_meas)) (measurableSet_singleton k.1)).inter
        ((sm (Complex.continuous_im.measurable.comp hf₀_meas)) (measurableSet_singleton k.2))),
      (measure_mono (inter_subset_left.trans inter_subset_left)).trans_lt hU_fin,
      (Finset.mem_filter.1 hk).2, fun _ hx ↦ hx.1.1⟩, fun _ _ _ _ hne ↦ Set.disjoint_left.2
      fun _ h₁ h₂ ↦ hne (Prod.ext (h₁.2.1.symm.trans h₂.2.1) (h₁.2.2.symm.trans h₂.2.2)), ?_⟩
  have hae_not : ∀ᵐ x ∂μ, x ∉ ⋃ k ∈ S₀ \ S, A k := by
    rw [ae_iff]; convert (measure_biUnion_null_iff (S₀ \ S).countable_toSet).2 fun k hk ↦
      nonpos_iff_eq_zero.1 (not_lt.1 fun hpos ↦ (Finset.mem_sdiff.1 hk).2
        (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hk).1, hpos⟩)) using 2
    ext x; simp [and_assoc]
  have hsum_val : ∀ᵐ x ∂μ, (x ∉ U → ∑ k ∈ S, (A k).indicator (fun _ ↦ c k) x = 0) ∧
      (x ∈ U → ∑ k ∈ S, (A k).indicator (fun _ ↦ c k) x =
        c (step (f₀ x).re, step (f₀ x).im)) := by
    filter_upwards [hf_meas.ae_eq_mk, hae_not] with x hx_eq hx_not
    refine ⟨fun hxU ↦ Finset.sum_eq_zero fun k _ ↦ indicator_of_notMem
      (fun hxA ↦ by dsimp only [A] at hxA; exact hxU hxA.1.1) _, fun hxU ↦ ?_⟩
    have hbd0 : ‖f₀ x‖ ≤ B := by dsimp only [f₀]; rw [← hx_eq]; exact hf_bd x
    let k₀ : ℤ × ℤ := (step (f₀ x).re, step (f₀ x).im)
    have hkS : k₀ ∈ S := by_contra fun hnot ↦ hx_not (mem_biUnion (Finset.mem_sdiff.2
      ⟨Finset.mem_product.2 ⟨hstep_mem _ ((Complex.abs_re_le_norm _).trans hbd0),
        hstep_mem _ ((Complex.abs_im_le_norm _).trans hbd0)⟩, hnot⟩) ⟨⟨hxU, hbd0⟩, rfl, rfl⟩)
    exact (Finset.sum_eq_single k₀ (fun k' _ hne ↦ indicator_of_notMem (fun hx' ↦ by
      dsimp only [A] at hx'; exact hne (Prod.ext hx'.2.1.symm hx'.2.2.symm)) _)
      (fun h ↦ absurd hkS h)).trans (indicator_of_mem (by dsimp only [A]; exact ⟨⟨hxU, hbd0⟩,
        rfl, rfl⟩) _)
  have hc_re (x : α) : (c (step (f₀ x).re, step (f₀ x).im)).re = step (f₀ x).re * δ := by
    simp [c]
  have hc_im (x : α) : (c (step (f₀ x).re, step (f₀ x).im)).im = step (f₀ x).im * δ := by
    simp [c]
  refine ⟨?_, ?_⟩ <;> filter_upwards [hf_meas.ae_eq_mk, hsum_val] with x hx_eq ⟨h0, h1⟩
  · by_cases hxU : x ∈ U
    · rw [h1 hxU, hx_eq, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
        Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply, hc_re, hc_im]
      linarith [sq_le_sq.2 (hstep_bd (f₀ x).re).1, sq_le_sq.2 (hstep_bd (f₀ x).im).1]
    · rw [h0 hxU, hf_supp x hxU, norm_zero]
  · by_cases hxU : x ∈ U
    · rw [h1 hxU, hx_eq]; refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [Complex.sub_re, Complex.sub_im, hc_re, hc_im]
      exact (add_le_add (hstep_bd (f₀ x).re).2 (hstep_bd (f₀ x).im).2).trans_eq
        (by dsimp [δ]; ring)
    · rw [h0 hxU, hf_supp x hxU, sub_zero, norm_zero]; positivity

private lemma multilinear_sub_eq_sum_update {m : ℕ} {E : Fin m → Type*} {F : Type*}
    [∀ j, AddCommGroup (E j)] [∀ j, Module ℂ (E j)] [AddCommGroup F] [Module ℂ F]
    (T : MultilinearMap (RingHom.id ℂ) E F) (f g : ∀ j, E j) : T f - T g = ∑ r : Fin m,
      T (Function.update (fun j ↦ if j.1 < r.1 then f j else g j) r (f r - g r)) := by
  classical
  let mix (k : ℕ) : ∀ j : Fin m, E j := fun j ↦ if j.1 < k then f j else g j
  have hstep (r : Fin m) : T (mix (r.1 + 1)) - T (mix r.1) =
      T (Function.update (mix r.1) r (f r - g r)) := by
    have h1 : mix (r.1 + 1) = Function.update (mix r.1) r (f r) := by
      ext j; by_cases hj : j = r
      · subst hj; simp [mix]
      · simp [mix, hj, show j.1 < r.1 + 1 ↔ j.1 < r.1 by have := Fin.val_ne_of_ne hj; omega]
    have h2 : mix r.1 = Function.update (mix r.1) r (g r) := by
      ext j; by_cases hj : j = r <;> [subst hj; skip] <;> simp [mix, *]
    rw [h1]; nth_rw 2 [h2]; rw [← T.map_update_sub]
  rw [show T f - T g = T (mix m) - T (mix 0) by
      rw [show mix m = f from funext fun j ↦ ite_eq_left_iff.mpr fun h ↦ absurd j.2 h,
        show mix 0 = g from funext fun j ↦ ite_eq_right_iff.mpr fun h ↦
          absurd h (Nat.not_lt_zero _)],
    ← Finset.sum_range_sub (fun k ↦ T (mix k)) m,
    ← Fin.sum_univ_eq_sum_range (fun k ↦ T (mix (k + 1)) - T (mix k)) m]
  exact Finset.sum_congr rfl fun r _ ↦ hstep r

private lemma eLpNorm_le_of_ae_bd_on_set {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → ℂ} (hg : AEStronglyMeasurable g μ) {U : Set α} (hU_meas : MeasurableSet U)
    (hsupp : ∀ x ∉ U, g x = 0) {δ : ℝ} (_hδ : 0 ≤ δ) (hbd : ∀ᵐ x ∂μ, ‖g x‖ ≤ δ)
    {q : ℝ≥0∞} (hq : 0 < q) : eLpNorm g q μ ≤ ENNReal.ofReal δ * μ U ^ (1 / q.toReal) := by
  rcases eq_or_ne q ⊤ with rfl | hq_top
  · simp only [ENNReal.toReal_top, div_zero, ENNReal.rpow_zero, mul_one, eLpNorm_exponent_top hg]
    exact eLpNormEssSup_le_of_ae_bound hbd
  · have hqr := ENNReal.toReal_pos hq.ne' hq_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq.ne' hq_top hg]
    refine (ENNReal.rpow_le_rpow (lintegral_mono_ae
        (g := U.indicator fun _ ↦ ENNReal.ofReal δ ^ q.toReal) (hbd.mono fun x hx ↦ by
      by_cases hxU : x ∈ U
      · rw [indicator_of_mem hxU]; exact ENNReal.rpow_le_rpow
          (ofReal_norm (x := g x) ▸ ENNReal.ofReal_le_ofReal hx) hqr.le
      · rw [indicator_of_notMem hxU, hsupp x hxU, eNorm_zero, ENNReal.zero_rpow_of_pos hqr]))
      (one_div_nonneg.2 hqr.le)).trans_eq ?_
    rw [lintegral_indicator hU_meas, lintegral_const, Measure.restrict_apply MeasurableSet.univ,
      univ_inter, ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hqr.le), ← ENNReal.rpow_mul,
      mul_one_div_cancel hqr.ne', ENNReal.rpow_one]

private theorem eLpNorm_multilinear_infty_le_of_carrier {m : ℕ} {α β B : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup B] [NormedSpace ℂ B]
    {μ : Fin m → Measure α} {ν : Measure β} {W : Fin m → Submodule ℂ (α → ℂ)}
    (T : MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ W j) (β → B)) {p₀ p₁ : Fin m → ℝ≥0∞}
    {P₀ P₁ : ℝ≥0∞} {θ M₀ M₁ : ℝ} (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j)
    (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (hT_meas : ∀ g, AEStronglyMeasurable (T g) ν)
    (hbound₀ : ∀ g,
      eLpNorm (T g) P₀ ν ≤ ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (p₀ j) (μ j))
    (hbound₁ : ∀ g,
      eLpNorm (T g) P₁ ν ≤ ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (p₁ j) (μ j))
    (f : ∀ j, W j) (hf_meas : ∀ j, AEStronglyMeasurable (f j : α → ℂ) (μ j))
    (hf_bd : ∀ j, ∃ B_j : ℝ, ∀ x, ‖(f j : α → ℂ) x‖ ≤ B_j) (U : Fin m → Set α)
    (hU_meas : ∀ j, MeasurableSet (U j)) (hU_fin : ∀ j, (μ j) (U j) < ⊤)
    (hf_supp : ∀ j x, x ∉ U j → (f j : α → ℂ) x = 0)
    (hA_memW : ∀ j (A : Set α), MeasurableSet A → A ⊆ U j → A.indicator (1 : α → ℂ) ∈ W j) :
    let p := fun j ↦ interpExponentInfty (p₀ j) (p₁ j) θ; let P := interpExponentInfty P₀ P₁ θ
    eLpNorm (T f) P ν ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ∏ j, eLpNorm (f j : α → ℂ) (p j) (μ j) := by
  classical
  let p := fun j ↦ interpExponentInfty (p₀ j) (p₁ j) θ; let P := interpExponentInfty P₀ P₁ θ
  rcases Nat.eq_zero_or_pos m with rfl | _
  · rw [show f = fun j ↦ ∑ k ∈ (∅ : Finset Empty).attach, (0 : Empty → ℂ) k.1 •
      ⟨(∅ : Set α).indicator 1, hA_memW j ∅ MeasurableSet.empty (empty_subset _)⟩ from
      funext fun j ↦ j.elim0]
    exact eLpNorm_multilinear_simple_infty_le T hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hT_meas hbound₀
      hbound₁ (fun _ ↦ ∅) (fun _ _ ↦ ∅) (fun _ _ h ↦ by simp at h) (fun _ _ h ↦ by simp at h)
      (fun _ _ h ↦ by simp at h) (fun _ ↦ by simp) (fun j _ h ↦ by simp at h) (fun _ _ ↦ 0)
  choose Bj_raw hBj_raw using hf_bd; let Bj (j : Fin m) : ℝ := max (Bj_raw j) 0
  have hBj_bd (j : Fin m) (x : α) : ‖(f j : α → ℂ) x‖ ≤ Bj j :=
    (hBj_raw j x).trans (le_max_left _ _)
  choose S A c hprop using fun (n : ℕ) (j : Fin m) ↦ exists_simple_approx_bounded_finMeas
    (hf_meas j) (hU_meas j) (hU_fin j) (hf_supp j) (le_max_right (Bj_raw j) 0) (hBj_bd j) n
  let sW (n : ℕ) (j : Fin m) : W j := ∑ k ∈ (S n j).attach, c n j k.1 •
    ⟨(A n j k.1).indicator 1, hA_memW j (A n j k.1) ((hprop n j).1 k.1 k.2).1
      ((hprop n j).1 k.1 k.2).2.2.2⟩
  have hsW_coe (n : ℕ) (j : Fin m) (x : α) :
      (sW n j : α → ℂ) x = ∑ k ∈ S n j, (A n j k).indicator (fun _ ↦ c n j k) x := by
    rw [show (sW n j : α → ℂ) = ∑ k ∈ (S n j).attach,
        c n j k.1 • (A n j k.1).indicator (1 : α → ℂ) by simp [sW], Finset.sum_apply,
      Finset.sum_attach (S n j) fun k ↦ (c n j k • (A n j k).indicator 1) x]
    exact Finset.sum_congr rfl fun k _ ↦ by by_cases hxk : x ∈ A n j k <;> simp [hxk]
  have hsW_meas (n : ℕ) (j : Fin m) : AEStronglyMeasurable (sW n j : α → ℂ) (μ j) :=
    (funext (hsW_coe n j)) ▸ (Finset.measurable_sum (S n j) fun k hk ↦
      measurable_const.indicator ((hprop n j).1 k hk).1).aestronglyMeasurable
  have hsW_le_f (n : ℕ) (j : Fin m) (q : ℝ≥0∞) :
      eLpNorm (sW n j : α → ℂ) q (μ j) ≤ eLpNorm (f j : α → ℂ) q (μ j) :=
    eLpNorm_mono_ae (hsW_meas n j) ((hprop n j).2.2.1.mono fun x hx ↦ hsW_coe n j x ▸ hx)
  have hsW_bd (n : ℕ) : eLpNorm (T (sW n)) P ν ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ∏ j, eLpNorm (f j : α → ℂ) (p j) (μ j) :=
    (eLpNorm_multilinear_simple_infty_le T hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hT_meas hbound₀ hbound₁
      (S n) (A n) (fun j k hk ↦ ((hprop n j).1 k hk).1) (fun j k hk ↦ ((hprop n j).1 k hk).2.1)
      (fun j k hk ↦ ((hprop n j).1 k hk).2.2.1) (fun j ↦ (hprop n j).2.1)
      (fun j k hk ↦ hA_memW j (A n j k) ((hprop n j).1 k hk).1 ((hprop n j).1 k hk).2.2.2)
      (c n)).trans (mul_le_mul_right (Finset.prod_le_prod fun j _ ↦ hsW_le_f n j (p j)) _)
  have hdiff_tendsto (j : Fin m) :
      Tendsto (fun n ↦ eLpNorm ((f j : α → ℂ) - (sW n j : α → ℂ)) (p₀ j) (μ j)) atTop (𝓝 0) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 0).comp (by
      simpa using (tendsto_const_nhds (x := 2 * Bj j)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds) :
      Tendsto (fun n : ℕ ↦ 2 * Bj j / ((n : ℝ) + 1)) atTop (𝓝 0))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by
      simpa [ENNReal.ofReal_zero] using ENNReal.Tendsto.mul_const h1 (Or.inr
        (ENNReal.rpow_lt_top_of_nonneg (one_div_nonneg.2 ENNReal.toReal_nonneg)
          (hU_fin j).ne).ne)) (fun _ ↦ zero_le) fun n ↦ eLpNorm_le_of_ae_bd_on_set
        ((hf_meas j).sub (hsW_meas n j)) (hU_meas j) (fun x hx ↦ by
          rw [Pi.sub_apply, hf_supp j x hx, hsW_coe n j, Finset.sum_eq_zero fun k hk ↦
            indicator_of_notMem (fun hxA ↦ hx (((hprop n j).1 k hk).2.2.2 hxA)) _, sub_zero])
        (by positivity) ((hprop n j).2.2.2.mono fun x hx ↦ by dsimp; rw [hsW_coe]; exact hx)
        (hp₀ j)
  have hsub_term (r : Fin m) : Tendsto (fun n ↦ eLpNorm (T (Function.update
      (fun j ↦ if j.1 < r.1 then f j else sW n j) r (f r - sW n r))) P₀ ν) atTop (𝓝 0) := by
    have hCr_ne : ENNReal.ofReal M₀ * ∏ j ∈ Finset.univ.erase r,
        eLpNorm (f j : α → ℂ) (p₀ j) (μ j) ≠ ⊤ :=
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.prod_lt_top fun j _ ↦
        (eLpNorm_le_of_ae_bd_on_set (hf_meas j) (hU_meas j) (hf_supp j)
          (le_max_right (Bj_raw j) 0) (Eventually.of_forall (hBj_bd j)) (hp₀ j)).trans_lt
          (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.rpow_lt_top_of_nonneg
            (one_div_nonneg.2 ENNReal.toReal_nonneg) (hU_fin j).ne)))).ne
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const (hdiff_tendsto r) (Or.inr hCr_ne))
      (fun _ ↦ zero_le) fun n ↦ (hbound₀ _).trans ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), Function.update_self,
      mul_left_comm]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod fun j hj ↦ ?_) zero_le) zero_le
    rw [Function.update_of_ne (Finset.mem_erase.1 hj).1]
    split_ifs <;> [exact le_rfl; exact hsW_le_f n j _]
  have hsum_eLp (s : Finset (Fin m)) : Tendsto (fun n ↦ eLpNorm (∑ r ∈ s, T (Function.update
      (fun j ↦ if j.1 < r.1 then f j else sW n j) r (f r - sW n r))) P₀ ν) atTop (𝓝 0) := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have hcm := ENNReal.Tendsto.const_mul (a := ENNReal.LpAddConst P₀)
        ((hsub_term a).add ih) (Or.inr (ENNReal.LpAddConst_lt_top P₀).ne)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using hcm) (fun _ ↦ zero_le) fun n ↦ eLpNorm_add_le' P₀
  obtain ⟨φ, _, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hP₀.ne' (by
    simpa only [eLpNorm_sub_comm, multilinear_sub_eq_sum_update T f] using
      hsum_eLp Finset.univ : Tendsto (fun n ↦ eLpNorm (T (sW n) - T f) P₀ ν) atTop (𝓝 0))
    ).exists_seq_tendsto_ae
  exact (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun k ↦ hT_meas (sW (φ k))) (T f) (hT_meas f)
    hφ_ae).trans (liminf_le_of_frequently_le' (Eventually.of_forall fun k ↦
      hsW_bd (φ k)).frequently)

end MultilinearInftyCore

/-! ### 4. Multilinear Complex Interpolation with `∞` Endpoints -/

section MultilinearInftyPublic

/-- **Unweighted multilinear complex interpolation with `∞` endpoints** on
`boundedFiniteSupportSubmodule`, valid for all `p₀ j, p₁ j, P₀, P₁ ∈ (0, ∞]` and `θ ∈ (0, 1)`. -/
theorem multilinear_interpolation_infty {m : ℕ} {α β B : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup B] [NormedSpace ℂ B] {μ : Fin m → Measure α}
    {ν : Measure β}
    (T : MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ boundedFiniteSupportSubmodule (μ j))
      (β → B))
    {p₀ p₁ : Fin m → ℝ≥0∞} {P₀ P₁ : ℝ≥0∞} {θ M₀ M₁ : ℝ} (hp₀ : ∀ j, 0 < p₀ j)
    (hp₁ : ∀ j, 0 < p₁ j) (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hT_meas : ∀ g, AEStronglyMeasurable (T g) ν)
    (hbound₀ : ∀ g,
      eLpNorm (T g) P₀ ν ≤ ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (p₀ j) (μ j))
    (hbound₁ : ∀ g,
      eLpNorm (T g) P₁ ν ≤ ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (p₁ j) (μ j))
    (f : ∀ j, boundedFiniteSupportSubmodule (μ j)) :
    let p := fun j ↦ interpExponentInfty (p₀ j) (p₁ j) θ; let P := interpExponentInfty P₀ P₁ θ
    eLpNorm (T f) P ν ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ∏ j, eLpNorm (f j : α → ℂ) (p j) (μ j) := by
  have hmem (j : Fin m) := (mem_boundedFiniteSupportSubmodule_iff (μ := μ j)).1 (f j).2
  choose U hU_meas hU_fin hf_supp using fun j ↦ (hmem j).2.1
  exact eLpNorm_multilinear_infty_le_of_carrier T hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hT_meas hbound₀
    hbound₁ f (fun j ↦ (hmem j).1) (fun j ↦ (hmem j).2.2) U hU_meas hU_fin hf_supp fun j A hA
    hAU ↦ (mem_boundedFiniteSupportSubmodule_iff (μ := μ j)).2
      ⟨aestronglyMeasurable_const.indicator hA, ⟨U j, hU_meas j, hU_fin j, fun x hx ↦
        indicator_of_notMem (fun hxA ↦ hx (hAU hxA)) _⟩, 1, fun x ↦ by
          by_cases hx : x ∈ A <;> simp [hx]⟩

/-- **Unweighted multilinear complex interpolation with `∞` endpoints** on
`boundedCompactSupportSubmodule` for locally finite Borel spaces. -/
theorem multilinear_interpolation_infty_compactSupport {m : ℕ} {α β B : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {μ : Fin m → Measure α}
    [∀ j, IsLocallyFiniteMeasure (μ j)] {ν : Measure β}
    (T : MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ boundedCompactSupportSubmodule (μ j))
      (β → B))
    {p₀ p₁ : Fin m → ℝ≥0∞} {P₀ P₁ : ℝ≥0∞} {θ M₀ M₁ : ℝ} (hp₀ : ∀ j, 0 < p₀ j)
    (hp₁ : ∀ j, 0 < p₁ j) (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1)
    (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (hT_meas : ∀ g, AEStronglyMeasurable (T g) ν)
    (hbound₀ : ∀ g,
      eLpNorm (T g) P₀ ν ≤ ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (p₀ j) (μ j))
    (hbound₁ : ∀ g,
      eLpNorm (T g) P₁ ν ≤ ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (p₁ j) (μ j))
    (f : ∀ j, boundedCompactSupportSubmodule (μ j)) :
    let p := fun j ↦ interpExponentInfty (p₀ j) (p₁ j) θ; let P := interpExponentInfty P₀ P₁ θ
    eLpNorm (T f) P ν ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ∏ j, eLpNorm (f j : α → ℂ) (p j) (μ j) := by
  have hmem (j : Fin m) := (mem_boundedCompactSupportSubmodule_iff (μ := μ j)).1 (f j).2
  exact eLpNorm_multilinear_infty_le_of_carrier T hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hT_meas hbound₀
    hbound₁ f (fun j ↦ (hmem j).1) (fun j ↦ (hmem j).2.2) (fun j ↦ tsupport (f j : α → ℂ))
    (fun j ↦ (isClosed_tsupport _).measurableSet) (fun j ↦ (hmem j).2.1.isCompact.measure_lt_top)
    (fun j _ hx ↦ image_eq_zero_of_notMem_tsupport hx) fun j A hA hAU ↦
      (mem_boundedCompactSupportSubmodule_iff (μ := μ j)).2
        ⟨aestronglyMeasurable_const.indicator hA, (hmem j).2.1.isCompact.of_isClosed_subset
          isClosed_closure (closure_minimal (support_indicator_subset.trans hAU)
            (isClosed_tsupport _)), 1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩

end MultilinearInftyPublic

/-! ### 5. Countable Maximal Multilinear Interpolation with `∞` Endpoints -/

section MultisublinearSupInfty

private def finsetEvalMultilinear {m : ℕ} {E : Fin m → Type*} {β B ι : Type*}
    [∀ j, AddCommMonoid (E j)] [∀ j, Module ℂ (E j)] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : ι → MultilinearMap (RingHom.id ℂ) E (β → B)) (F : Finset ι) :
    MultilinearMap (RingHom.id ℂ) E (β → PiLp ⊤ fun _ : F ↦ B) where
  toFun g y := WithLp.toLp ⊤ (fun i : F ↦ T i.1 g y)
  map_update_add' := by classical intro _ g j x x'; ext y i; simp [MultilinearMap.map_update_add]
  map_update_smul' := by classical intro _ g j c x; ext y i; simp [MultilinearMap.map_update_smul]

private lemma enorm_finsetEvalMultilinear {m : ℕ} {E : Fin m → Type*} {β B ι : Type*}
    [∀ j, AddCommMonoid (E j)] [∀ j, Module ℂ (E j)] [NormedAddCommGroup B] [NormedSpace ℂ B]
    (T : ι → MultilinearMap (RingHom.id ℂ) E (β → B)) (F : Finset ι) (g : ∀ j, E j) (y : β) :
    ‖finsetEvalMultilinear T F g y‖ₑ = ⨆ i ∈ F, ‖T i g y‖ₑ := by
  change ‖WithLp.toLp ⊤ (fun i : F ↦ T i.1 g y)‖ₑ = ⨆ i ∈ F, ‖T i g y‖ₑ
  rw [← ofReal_norm, PiLp.norm_eq_ciSup]; dsimp only [WithLp.ofLp_toLp]
  have h1 : ENNReal.ofReal (⨆ i : F, ‖T i.1 g y‖) = ⨆ i : F, ENNReal.ofReal ‖T i.1 g y‖ := by
    rcases F.eq_empty_or_nonempty with rfl | hF
    · simp
    · obtain ⟨i₀, hi₀⟩ := have : Nonempty F := hF.coe_sort
        exists_eq_ciSup_of_finite (f := fun i : F ↦ ‖T i.1 g y‖)
      exact le_antisymm (hi₀ ▸ le_iSup (fun i : F ↦ ENNReal.ofReal ‖T i.1 g y‖) i₀)
        (iSup_le fun i ↦ ENNReal.ofReal_le_ofReal
          (le_ciSup (Finite.bddAbove_range fun j : F ↦ ‖T j.1 g y‖) i))
  rw [h1]; simp only [ofReal_norm, iSup_subtype]

private lemma aestronglyMeasurable_finsetEvalMultilinear {m : ℕ} {E : Fin m → Type*}
    {β B ι : Type*} [MeasurableSpace β] [∀ j, AddCommMonoid (E j)] [∀ j, Module ℂ (E j)]
    [NormedAddCommGroup B] [NormedSpace ℂ B] {ν : Measure β}
    (T : ι → MultilinearMap (RingHom.id ℂ) E (β → B)) (F : Finset ι) (g : ∀ j, E j)
    (hT : ∀ i : ι, AEStronglyMeasurable (T i g) ν) :
    AEStronglyMeasurable (finsetEvalMultilinear T F g) ν :=
  (PiLp.continuous_toLp ⊤ (fun _ : F ↦ B)).comp_aestronglyMeasurable <| by
    classical
    rw [show (fun y (i : F) ↦ T i.1 g y) = fun y ↦ ∑ i : F, Pi.single i (T i.1 g y) by ext; simp]
    exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun (i : F) _ ↦
      (Isometry.single i).lipschitzWith.continuous.comp_aestronglyMeasurable (hT i.1)

private theorem eLpNorm_multisublinear_sup_infty_le_of_carrier {m : ℕ} {α β B ι : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup B] [NormedSpace ℂ B]
    [Countable ι] {μ : Fin m → Measure α} {ν : Measure β} {W : Fin m → Submodule ℂ (α → ℂ)}
    (T : ι → MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ W j) (β → B)) {p₀ p₁ : Fin m → ℝ≥0∞}
    {P₀ P₁ : ℝ≥0∞} {θ M₀ M₁ : ℝ} (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1)
    (hT_meas : ∀ i g, AEStronglyMeasurable (T i g) ν)
    (hbound₀ : ∀ g, ennrealELpNorm (fun y ↦ ⨆ i : ι, ‖T i g y‖ₑ) P₀ ν ≤
      ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (p₀ j) (μ j))
    (hbound₁ : ∀ g, ennrealELpNorm (fun y ↦ ⨆ i : ι, ‖T i g y‖ₑ) P₁ ν ≤
      ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (p₁ j) (μ j)) (f : ∀ j, W j)
    (hinterp : ∀ F : Finset ι,
      (∀ g, AEStronglyMeasurable (finsetEvalMultilinear T F g) ν) →
      (∀ g, eLpNorm (finsetEvalMultilinear T F g) P₀ ν ≤
        ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (p₀ j) (μ j)) →
      (∀ g, eLpNorm (finsetEvalMultilinear T F g) P₁ ν ≤
        ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (p₁ j) (μ j)) →
      eLpNorm (finsetEvalMultilinear T F f) (interpExponentInfty P₀ P₁ θ) ν ≤
        ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) *
          ∏ j, eLpNorm (f j : α → ℂ) (interpExponentInfty (p₀ j) (p₁ j) θ) (μ j)) :
    let p := fun j ↦ interpExponentInfty (p₀ j) (p₁ j) θ; let P := interpExponentInfty P₀ P₁ θ
    ennrealELpNorm (fun y ↦ ⨆ i : ι, ‖T i f y‖ₑ) P ν ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ∏ j, eLpNorm (f j : α → ℂ) (p j) (μ j) := by
  classical
  intro p P
  let R := ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ∏ j, eLpNorm (f j : α → ℂ) (p j) (μ j)
  have hP := interpExponentInfty_pos hP₀ hP₁ (Ioo_subset_Icc_self hθ)
  have hF_bd (F : Finset ι) : eLpNorm (finsetEvalMultilinear T F f) P ν ≤ R := by
    have hmeas (g : ∀ j, W j) :=
      aestronglyMeasurable_finsetEvalMultilinear T F g fun i ↦ hT_meas i g
    have hend {Pe : ℝ≥0∞} {pe : Fin m → ℝ≥0∞} {Me : ℝ} (hPe : 0 < Pe)
        (hb : ∀ g, ennrealELpNorm (fun y ↦ ⨆ i : ι, ‖T i g y‖ₑ) Pe ν ≤
          ENNReal.ofReal Me * ∏ j, eLpNorm (g j : α → ℂ) (pe j) (μ j)) (g : ∀ j, W j) :
        eLpNorm (finsetEvalMultilinear T F g) Pe ν ≤
          ENNReal.ofReal Me * ∏ j, eLpNorm (g j : α → ℂ) (pe j) (μ j) := by
      have hle (y : β) : ‖finsetEvalMultilinear T F g y‖ₑ ≤ ⨆ i : ι, ‖T i g y‖ₑ :=
        (enorm_finsetEvalMultilinear T F g y).symm ▸ iSup₂_le fun i _ ↦
          le_iSup (fun j ↦ ‖T j g y‖ₑ) i
      rcases eq_or_ne Pe ⊤ with rfl | hPe_top
      · exact (eLpNorm_exponent_top (hmeas g)).symm ▸ eLpNormEssSup_le_of_ae_eNorm_bound
          ((ae_le_ennrealELpNorm_top _).mono fun y hy ↦ (hle y).trans (hy.trans (hb g)))
      · have hPer := ENNReal.toReal_pos hPe.ne' hPe_top
        rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hPe.ne' hPe_top (hmeas g)]
        refine (ENNReal.rpow_le_rpow (lintegral_mono fun y ↦ ENNReal.rpow_le_rpow (hle y) hPer.le)
          (one_div_nonneg.2 hPer.le)).trans ?_
        rw [← ennrealELpNorm_of_ne_zero_ne_top _ hPe.ne' hPe_top ν]; exact hb g
    exact hinterp F hmeas (hend hP₀ hbound₀) (hend hP₁ hbound₁)
  rcases eq_or_ne P ⊤ with hP_top | hP_top
  · rw [hP_top]; refine ennrealELpNorm_top_le_of_ae_le ((ae_all_iff.2 fun i ↦ ?_).mono
      fun y hy ↦ iSup_le hy)
    have hsi := hF_bd {i}; rw [hP_top, eLpNorm_exponent_top
      (aestronglyMeasurable_finsetEvalMultilinear T {i} f fun j ↦ hT_meas j f)] at hsi
    exact ae_le_eLpNormEssSup.mono fun y hy ↦ (le_biSup (fun j ↦ ‖T j f y‖ₑ)
      (Finset.mem_singleton_self i)).trans (enorm_finsetEvalMultilinear T {i} f y ▸ hy.trans hsi)
  · have hPr := ENNReal.toReal_pos hP.ne' hP_top
    rw [ennrealELpNorm_of_ne_zero_ne_top _ hP.ne' hP_top]
    rcases isEmpty_or_nonempty ι with _ | _
    · simp [ENNReal.zero_rpow_of_pos hPr, ENNReal.zero_rpow_of_pos (inv_pos.2 hPr)]
    · obtain ⟨e, he⟩ := exists_surjective_nat ι
      let F (n : ℕ) := (Finset.range (n + 1)).image e
      let supF (n : ℕ) (y : β) := ⨆ i ∈ F n, ‖T i f y‖ₑ
      have hsupF_mono (y : β) : Monotone (fun n ↦ supF n y) := fun a b hab ↦
        iSup₂_le fun i hi ↦ le_biSup (fun j ↦ ‖T j f y‖ₑ)
          (Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ hab)) hi)
      have hpt (y : β) : (⨆ i : ι, ‖T i f y‖ₑ) ^ P.toReal = ⨆ n : ℕ, supF n y ^ P.toReal := by
        rw [show (⨆ i : ι, ‖T i f y‖ₑ) = ⨆ n : ℕ, supF n y from le_antisymm (iSup_le fun i ↦ by
            obtain ⟨n, rfl⟩ := he i; exact le_iSup_of_le n (le_biSup (fun j ↦ ‖T j f y‖ₑ)
              (Finset.mem_image_of_mem e (Finset.mem_range.2 (Nat.lt_succ_self n)))))
            (iSup_le fun n ↦ iSup₂_le fun i _ ↦ le_iSup (fun j ↦ ‖T j f y‖ₑ) i)]
        refine le_antisymm ((ENNReal.rpow_le_rpow_iff (one_div_pos.2 hPr)).1 (by
          rw [← ENNReal.rpow_mul, mul_one_div_cancel hPr.ne', ENNReal.rpow_one]
          exact iSup_le fun n ↦ (le_of_eq (by
            rw [← ENNReal.rpow_mul, mul_one_div_cancel hPr.ne', ENNReal.rpow_one])).trans
            (ENNReal.rpow_le_rpow (le_iSup (fun m ↦ supF m y ^ P.toReal) n)
              (one_div_nonneg.2 hPr.le))))
          (iSup_le fun n ↦ ENNReal.rpow_le_rpow (le_iSup (fun m ↦ supF m y) n) hPr.le)
      have hlint : ∫⁻ y, (⨆ i : ι, ‖T i f y‖ₑ) ^ P.toReal ∂ν ≤ R ^ P.toReal := by
        rw [lintegral_congr hpt, lintegral_iSup' (fun n ↦ (AEMeasurable.iSup fun i ↦
            AEMeasurable.iSup fun _ ↦ (hT_meas i f).eNorm).pow_const P.toReal)
          (Eventually.of_forall fun y a b hab ↦ ENNReal.rpow_le_rpow (hsupF_mono y hab) hPr.le)]
        refine iSup_le fun n ↦ ?_
        have hn := ENNReal.rpow_le_rpow (eLpNorm_eq_lintegral_rpow_eNorm_toReal hP.ne' hP_top
          (aestronglyMeasurable_finsetEvalMultilinear T (F n) f fun i ↦ hT_meas i f) ▸
          hF_bd (F n)) hPr.le
        rw [← ENNReal.rpow_mul, one_div_mul_cancel hPr.ne', ENNReal.rpow_one] at hn
        simpa only [enorm_finsetEvalMultilinear] using hn
      exact (ENNReal.rpow_le_rpow hlint (one_div_nonneg.2 hPr.le)).trans_eq
        (by rw [← ENNReal.rpow_mul, mul_one_div_cancel hPr.ne', ENNReal.rpow_one])

/-- **Countable maximal unweighted multilinear complex interpolation with `∞` endpoints** on
`boundedFiniteSupportSubmodule`. -/
theorem multisublinear_sup_interpolation_infty {m : ℕ} {α β B ι : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [NormedAddCommGroup B] [NormedSpace ℂ B] [Countable ι]
    {μ : Fin m → Measure α} {ν : Measure β}
    (T : ι → MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ boundedFiniteSupportSubmodule (μ j))
      (β → B))
    {p₀ p₁ : Fin m → ℝ≥0∞} {P₀ P₁ : ℝ≥0∞} {θ M₀ M₁ : ℝ} (hp₀ : ∀ j, 0 < p₀ j)
    (hp₁ : ∀ j, 0 < p₁ j) (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) (hT_meas : ∀ i g, AEStronglyMeasurable (T i g) ν)
    (hbound₀ : ∀ g, ennrealELpNorm (fun y ↦ ⨆ i : ι, ‖T i g y‖ₑ) P₀ ν ≤
      ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (p₀ j) (μ j))
    (hbound₁ : ∀ g, ennrealELpNorm (fun y ↦ ⨆ i : ι, ‖T i g y‖ₑ) P₁ ν ≤
      ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (p₁ j) (μ j))
    (f : ∀ j, boundedFiniteSupportSubmodule (μ j)) :
    let p := fun j ↦ interpExponentInfty (p₀ j) (p₁ j) θ; let P := interpExponentInfty P₀ P₁ θ
    ennrealELpNorm (fun y ↦ ⨆ i : ι, ‖T i f y‖ₑ) P ν ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ∏ j, eLpNorm (f j : α → ℂ) (p j) (μ j) :=
  eLpNorm_multisublinear_sup_infty_le_of_carrier T hP₀ hP₁ hθ hT_meas hbound₀ hbound₁ f
    fun F hmeas hb₀ hb₁ ↦ multilinear_interpolation_infty (finsetEvalMultilinear T F)
      hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hmeas hb₀ hb₁ f

/-- **Countable maximal unweighted multilinear complex interpolation with `∞` endpoints** on
`boundedCompactSupportSubmodule` for locally finite Borel spaces. -/
theorem multisublinear_sup_interpolation_infty_compactSupport {m : ℕ} {α β B ι : Type*}
    [MeasurableSpace α] [TopologicalSpace α] [OpensMeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [Countable ι] {μ : Fin m → Measure α}
    [∀ j, IsLocallyFiniteMeasure (μ j)] {ν : Measure β}
    (T : ι → MultilinearMap (RingHom.id ℂ) (fun j : Fin m ↦ boundedCompactSupportSubmodule (μ j))
      (β → B))
    {p₀ p₁ : Fin m → ℝ≥0∞} {P₀ P₁ : ℝ≥0∞} {θ M₀ M₁ : ℝ} (hp₀ : ∀ j, 0 < p₀ j)
    (hp₁ : ∀ j, 0 < p₁ j) (hP₀ : 0 < P₀) (hP₁ : 0 < P₁) (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 ≤ M₀)
    (hM₁ : 0 ≤ M₁) (hT_meas : ∀ i g, AEStronglyMeasurable (T i g) ν)
    (hbound₀ : ∀ g, ennrealELpNorm (fun y ↦ ⨆ i : ι, ‖T i g y‖ₑ) P₀ ν ≤
      ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : α → ℂ) (p₀ j) (μ j))
    (hbound₁ : ∀ g, ennrealELpNorm (fun y ↦ ⨆ i : ι, ‖T i g y‖ₑ) P₁ ν ≤
      ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : α → ℂ) (p₁ j) (μ j))
    (f : ∀ j, boundedCompactSupportSubmodule (μ j)) :
    let p := fun j ↦ interpExponentInfty (p₀ j) (p₁ j) θ; let P := interpExponentInfty P₀ P₁ θ
    ennrealELpNorm (fun y ↦ ⨆ i : ι, ‖T i f y‖ₑ) P ν ≤
      ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ∏ j, eLpNorm (f j : α → ℂ) (p j) (μ j) :=
  eLpNorm_multisublinear_sup_infty_le_of_carrier T hP₀ hP₁ hθ hT_meas hbound₀ hbound₁ f
    fun F hmeas hb₀ hb₁ ↦ multilinear_interpolation_infty_compactSupport
      (finsetEvalMultilinear T F) hp₀ hp₁ hP₀ hP₁ hθ hM₀ hM₁ hmeas hb₀ hb₁ f

end MultisublinearSupInfty

/-! ### 6. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private noncomputable def realAvgIccBilinear : MultilinearMap (RingHom.id ℂ)
    (fun _ : Fin 2 ↦ boundedCompactSupportSubmodule (volume : Measure ℝ)) (ℝ → ℂ) where
  toFun f := (Icc (0 : ℝ) 1).indicator fun _ ↦
    ∫ y in Icc (0 : ℝ) 1, (f 0 : ℝ → ℂ) y * (f 1 : ℝ → ℂ) y
  map_update_add' := by
    classical
    have : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
    have hint (g₀ g₁ : boundedCompactSupportSubmodule (volume : Measure ℝ)) :
        IntegrableOn (fun s ↦ (g₀ : ℝ → ℂ) s * (g₁ : ℝ → ℂ) s) (Icc 0 1) volume := by
      obtain ⟨hm₀, _, B₀, hB₀⟩ := (mem_boundedCompactSupportSubmodule_iff volume).1 g₀.2
      obtain ⟨hm₁, _, B₁, hB₁⟩ := (mem_boundedCompactSupportSubmodule_iff volume).1 g₁.2
      exact Integrable.of_bound (hm₀.mul hm₁).restrict (max B₀ 0 * max B₁ 0) (Eventually.of_forall
        fun s ↦ (norm_mul _ _).trans_le (mul_le_mul ((hB₀ s).trans (le_max_left _ _))
          ((hB₁ s).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)))
    intro _ f j x y; ext t; by_cases ht : t ∈ Icc (0 : ℝ) 1; swap; · simp [ht]
    fin_cases j <;> simp only [indicator_of_mem ht, Fin.isValue, update_self, Submodule.coe_add,
        Pi.add_apply, ne_eq, one_ne_zero, zero_ne_one, not_false_eq_true, update_of_ne,
        Fin.zero_eta, Fin.mk_one]
    · simp_rw [add_mul]; exact integral_add (hint x (f 1)) (hint y (f 1))
    · simp_rw [mul_add]; exact integral_add (hint (f 0) x) (hint (f 0) y)
  map_update_smul' := by
    classical intro _ f j c x; ext t; fin_cases j <;> by_cases ht : t ∈ Icc (0 : ℝ) 1 <;>
      simp [ht, mul_assoc, mul_left_comm _ c, integral_const_mul]

private lemma realAvgIccBilinear_apply (f) (x : ℝ) : realAvgIccBilinear f x =
    (Icc (0 : ℝ) 1).indicator
      (fun _ ↦ ∫ y in Icc (0 : ℝ) 1, (f 0 : ℝ → ℂ) y * (f 1 : ℝ → ℂ) y) x := rfl

/-- **Non-vacuous `∞`-endpoint witness**: interpolating
`T(f₀, f₁)(x) = 1_{[0, 1]}(x) ∫_{[0, 1]} f₀ f₁` from `L^∞ × L^∞ → L^1` and `L^2 × L^2 → L^∞`
at `θ = 1/2` yields `L^4 × L^4 → L^2`, attained nontrivially with norm `1` on `1_{[0, 1]}`. -/
theorem multilinear_infty_witness :
    let p₀ : Fin 2 → ℝ≥0∞ := fun _ ↦ ⊤; let p₁ : Fin 2 → ℝ≥0∞ := fun _ ↦ 2
    let P₀ : ℝ≥0∞ := 1; let P₁ : ℝ≥0∞ := ⊤; let θ : ℝ := 1 / 2
    interpExponentInfty (p₀ 0) (p₁ 0) θ = 4 ∧ interpExponentInfty P₀ P₁ θ = 2 ∧
    (∃ T : MultilinearMap (RingHom.id ℂ)
        (fun _ : Fin 2 ↦ boundedCompactSupportSubmodule (volume : Measure ℝ)) (ℝ → ℂ),
      (∀ f : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ),
        eLpNorm (T f) 2 volume ≤ ∏ j : Fin 2, eLpNorm (f j : ℝ → ℂ) 4 volume) ∧
      (∃ f : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ),
        eLpNorm (T f) 2 volume = 1)) := by
  intro p₀ p₁ P₀ P₁ θ
  have hp_eq : interpExponentInfty (p₀ 0) (p₁ 0) θ = 4 := by
    simp only [p₀, p₁, θ, interpExponentInfty_top_left _ (by norm_num : (0 : ℝ) < 1 / 2)]
    rw [← ENNReal.ofReal_inv_of_pos (by norm_num), show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num)]; norm_num
  have hP_eq : interpExponentInfty P₀ P₁ θ = 2 := by
    simp only [P₀, P₁, θ, interpExponentInfty_top_right _ (by norm_num : (1 : ℝ) / 2 < 1)]
    rw [mul_one, ← ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num
  have hTm (g : _) : AEStronglyMeasurable (realAvgIccBilinear g) volume :=
    aestronglyMeasurable_const.indicator measurableSet_Icc
  have hint_le (g : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ)) :
      ‖∫ y in Icc (0 : ℝ) 1, (g 0 : ℝ → ℂ) y * (g 1 : ℝ → ℂ) y‖ₑ ≤
        ∫⁻ y in Icc (0 : ℝ) 1, ‖(g 0 : ℝ → ℂ) y‖ₑ * ‖(g 1 : ℝ → ℂ) y‖ₑ ∂volume :=
    (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y ↦ by rw [eNorm_mul])
  refine ⟨hp_eq, hP_eq, realAvgIccBilinear, fun f ↦ ?_, ?_⟩
  · have hvol : (volume.restrict (Icc (0 : ℝ) 1)) univ = 1 := by simp [Real.volume_Icc]
    have hb₀ (g : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ)) :
        eLpNorm (realAvgIccBilinear g) P₀ volume ≤
          ENNReal.ofReal 1 * ∏ j, eLpNorm (g j : ℝ → ℂ) (p₀ j) volume := by
      have hae (j : Fin 2) := (eLpNorm_exponent_top ((mem_boundedCompactSupportSubmodule_iff
        volume).1 (g j).2).1) ▸ ae_restrict_of_ae (s := Icc (0 : ℝ) 1)
          (ae_le_eLpNormEssSup (f := (g j : ℝ → ℂ)) (μ := volume))
      simp only [P₀, ENNReal.ofReal_one, one_mul, Fin.prod_univ_two, p₀]
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.one_ne_top (hTm g)]
      simp_rw [realAvgIccBilinear_apply, eNorm_indicator_eq_indicator_eNorm]
      simpa [ENNReal.toReal_one, lintegral_indicator measurableSet_Icc, hvol] using
        (hint_le g).trans ((lintegral_mono_ae ((hae 0).and (hae 1) |>.mono fun _ h ↦
          mul_le_mul' h.1 h.2)).trans_eq (by rw [lintegral_const, hvol, mul_one]))
    have hb₁ (g : Fin 2 → boundedCompactSupportSubmodule (volume : Measure ℝ)) :
        eLpNorm (realAvgIccBilinear g) P₁ volume ≤
          ENNReal.ofReal 1 * ∏ j, eLpNorm (g j : ℝ → ℂ) (p₁ j) volume := by
      have hm (j : Fin 2) := ((mem_boundedCompactSupportSubmodule_iff volume).1 (g j).2).1
      have hL2 (j : Fin 2) := (eLpNorm_eq_lintegral_rpow_eNorm_toReal (p := (2 : ℝ≥0∞))
        (by norm_num) (by norm_num) (hm j)) ▸ ENNReal.rpow_le_rpow
          (setLIntegral_le_lintegral (Icc (0 : ℝ) 1) fun y ↦ ‖(g j : ℝ → ℂ) y‖ₑ ^ (2 : ℝ))
          (by norm_num : (0 : ℝ) ≤ 1 / 2)
      simp only [P₁, ENNReal.ofReal_one, one_mul, Fin.prod_univ_two, p₁,
        eLpNorm_exponent_top (hTm g)]
      refine eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun x ↦ ?_)
      rw [realAvgIccBilinear_apply]; by_cases hx : x ∈ Icc (0 : ℝ) 1
      · simpa [hx] using (hint_le g).trans ((ENNReal.lintegral_mul_le_Lp_mul_Lq
          (volume.restrict (Icc (0 : ℝ) 1)) Real.HolderConjugate.two_two (hm 0).eNorm.restrict
          (hm 1).eNorm.restrict).trans (mul_le_mul' (hL2 0) (hL2 1)))
      · simp [hx]
    simpa [show interpExponentInfty 1 P₁ θ = 2 from hP_eq,
      show ∀ j : Fin 2, interpExponentInfty (p₀ j) (p₁ j) θ = 4 from fun _ ↦ hp_eq] using
        multilinear_interpolation_infty_compactSupport realAvgIccBilinear (θ := θ) (fun _ ↦ by
          simp [p₀]) (fun _ ↦ by norm_num [p₁]) one_pos (by simp [P₁]) ⟨by norm_num [θ], by
            norm_num [θ]⟩ zero_le_one zero_le_one hTm hb₀ hb₁ f
  · let χ : boundedCompactSupportSubmodule (volume : Measure ℝ) :=
      ⟨(Icc (0 : ℝ) 1).indicator 1, (mem_boundedCompactSupportSubmodule_iff volume).2
        ⟨aestronglyMeasurable_const.indicator measurableSet_Icc,
          HasCompactSupport.of_support_subset_isCompact isCompact_Icc fun _ ↦
            (support_indicator_subset ·), 1, fun _ ↦ (norm_indicator_le_norm_self _ _).trans
              (by simp)⟩⟩
    refine ⟨fun _ ↦ χ, ?_⟩
    rw [show realAvgIccBilinear (fun _ ↦ χ) = (Icc (0 : ℝ) 1).indicator (fun _ ↦ (1 : ℂ)) from by
        ext x; rw [realAvgIccBilinear_apply, show (fun y : ℝ ↦ (χ : ℝ → ℂ) y * (χ : ℝ → ℂ) y) =
            (Icc (0 : ℝ) 1).indicator fun _ ↦ (1 : ℂ) from funext fun y ↦ by
              dsimp [χ]; simp [indicator_apply], setIntegral_indicator measurableSet_Icc,
          inter_self, setIntegral_const, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal zero_le_one, one_smul], eLpNorm_indicator_const
      measurableSet_Icc.nullMeasurableSet (by norm_num) (by norm_num)]
    simp [Real.volume_Icc]

/-- **Sharpness of `M₀^(1-θ) * M₁^θ` with `∞` endpoints** on Dirac spaces for all
`0 < M₀, M₁`, `θ ∈ (0, 1)`, and `p₀, p₁, P₀, P₁ ∈ (0, ∞]` (`P₀ ≠ P₁ ∨ M₀ = M₁`). -/
theorem multilinear_infty_sharp_const {m : ℕ} {p₀ p₁ : Fin m → ℝ≥0∞} {P₀ P₁ : ℝ≥0∞}
    {θ M₀ M₁ : ℝ} (hp₀ : ∀ j, 0 < p₀ j) (hp₁ : ∀ j, 0 < p₁ j) (hP₀ : 0 < P₀) (hP₁ : 0 < P₁)
    (hθ : θ ∈ Ioo 0 1) (hM₀ : 0 < M₀) (hM₁ : 0 < M₁) (hP_compat : P₀ ≠ P₁ ∨ M₀ = M₁) :
    let μ : Fin m → Measure Unit := fun _ ↦ Measure.dirac ()
    let p := fun j ↦ interpExponentInfty (p₀ j) (p₁ j) θ; let P := interpExponentInfty P₀ P₁ θ
    ∃ (ν : Measure Unit) (T : MultilinearMap (RingHom.id ℂ)
        (fun j : Fin m ↦ boundedFiniteSupportSubmodule (μ j)) (Unit → ℂ))
      (f : ∀ j : Fin m, boundedFiniteSupportSubmodule (μ j)),
      (∀ g, eLpNorm (T g) P₀ ν ≤ ENNReal.ofReal M₀ * ∏ j, eLpNorm (g j : Unit → ℂ) (p₀ j) (μ j)) ∧
      (∀ g, eLpNorm (T g) P₁ ν ≤ ENNReal.ofReal M₁ * ∏ j, eLpNorm (g j : Unit → ℂ) (p₁ j) (μ j)) ∧
      eLpNorm (T f) P ν =
        ENNReal.ofReal (M₀ ^ (1 - θ) * M₁ ^ θ) * ∏ j, eLpNorm (f j : Unit → ℂ) (p j) (μ j) := by
  intro μ p P
  have hP := interpExponentInfty_pos hP₀ hP₁ (Ioo_subset_Icc_self hθ)
  have hp (j : Fin m) := interpExponentInfty_pos (hp₀ j) (hp₁ j) (Ioo_subset_Icc_self hθ)
  let evalUnit (j : Fin m) : boundedFiniteSupportSubmodule (μ j) →ₗ[ℂ] ℂ :=
    { toFun := fun h ↦ (h : Unit → ℂ) (), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let mkOp (C : ℝ) :=
    (MultilinearMap.mkPiRing ℂ (Fin m) ((C : ℂ) • (1 : Unit → ℂ))).compLinearMap evalUnit
  have hOp_enorm {C : ℝ} (hC : 0 < C) (g : ∀ j : Fin m, boundedFiniteSupportSubmodule (μ j)) :
      ‖mkOp C g ()‖ₑ = ENNReal.ofReal C * ∏ j : Fin m, ‖(g j : Unit → ℂ) ()‖ₑ := by
    rw [show mkOp C g () = (C : ℂ) * ∏ j : Fin m, (g j : Unit → ℂ) () by simp [mkOp, evalUnit,
        MultilinearMap.mkPiRing_apply, mul_comm], eNorm_mul, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg hC.le, ← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦
        norm_nonneg _]; simp only [ofReal_norm]
  let f1 (j : Fin m) : boundedFiniteSupportSubmodule (μ j) := ⟨1,
    (mem_boundedFiniteSupportSubmodule_iff (μ j)).2 ⟨aestronglyMeasurable_const, ⟨univ,
      MeasurableSet.univ, by simp [μ], fun _ h ↦ absurd (mem_univ _) h⟩, 1, fun _ ↦ by simp⟩⟩
  have hdirac_smul {q : ℝ≥0∞} (hq : 0 < q) {a : ℝ} (ha : 0 < a) (h : Unit → ℂ) :
      eLpNorm h q (ENNReal.ofReal a • Measure.dirac ()) =
        ‖h ()‖ₑ * ENNReal.ofReal (a ^ (q⁻¹.toReal)) := by
    have hm : AEStronglyMeasurable h (ENNReal.ofReal a • Measure.dirac ()) :=
      (show h = fun _ ↦ h () by ext ⟨⟩; rfl) ▸ aestronglyMeasurable_const
    rcases eq_or_ne q ⊤ with rfl | hq_top
    · simp only [ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero, ENNReal.ofReal_one,
        mul_one, eLpNorm_exponent_top hm]
      refine le_antisymm (eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun ⟨⟩ ↦
        le_rfl)) (by_contra fun hlt ↦ ?_)
      have hm0 := ae_iff.1 (ae_le_eLpNormEssSup (f := h)
        (μ := ENNReal.ofReal a • Measure.dirac ()))
      rw [show {x | ¬‖h x‖ₑ ≤ eLpNormEssSup h _} = univ from Set.eq_univ_iff_forall.2 fun ⟨⟩ ↦
        not_le.2 (lt_of_not_ge hlt)] at hm0; simp at hm0; linarith
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq.ne' hq_top hm, lintegral_smul_measure,
        lintegral_dirac' _ (by fun_prop), smul_eq_mul, mul_comm, ENNReal.mul_rpow_of_nonneg _ _
        (one_div_nonneg.2 ENNReal.toReal_nonneg), ← ENNReal.rpow_mul, mul_one_div_cancel
        (ENNReal.toReal_pos hq.ne' hq_top).ne', ENNReal.rpow_one, ENNReal.ofReal_rpow_of_pos ha,
        ENNReal.toReal_inv, one_div]
  have h1θ : 0 < 1 - θ := sub_pos.2 hθ.2
  let a : ℝ := if P₀ = P₁ then 1 else (M₀ / M₁) ^ (P₀⁻¹.toReal - P₁⁻¹.toReal)⁻¹
  have ha : 0 < a := by dsimp only [a]; split_ifs <;> positivity
  let C := M₀ * a ^ (-P₀⁻¹.toReal); have hC : 0 < C := mul_pos hM₀ (Real.rpow_pos_of_pos ha _)
  have h0 : C * a ^ P₀⁻¹.toReal = M₀ := by simp [C, mul_assoc, ← Real.rpow_add ha]
  have h1 : C * a ^ P₁⁻¹.toReal = M₁ := by
    by_cases hPe : P₀ = P₁; · simp [C, a, hPe, hP_compat.resolve_left (not_not.2 hPe)]
    have hq_ne : P₀⁻¹.toReal ≠ P₁⁻¹.toReal := fun heq ↦ hPe <| inv_inj.1 (by
      rw [← ENNReal.ofReal_toReal (ENNReal.inv_lt_top.2 hP₀).ne,
        ← ENNReal.ofReal_toReal (ENNReal.inv_lt_top.2 hP₁).ne, heq])
    dsimp only [C]; rw [mul_assoc, ← Real.rpow_add ha]; dsimp only [a]
    rw [ite_eq_right hPe, ← Real.rpow_mul (div_nonneg hM₀.le hM₁.le), show (P₀⁻¹.toReal -
        P₁⁻¹.toReal)⁻¹ * (-P₀⁻¹.toReal + P₁⁻¹.toReal) = -1 by
        have := sub_ne_zero.2 hq_ne; field_simp; ring, Real.rpow_neg_one, inv_div,
      mul_div_cancel₀ _ hM₀.ne']
  have hPinv : P⁻¹.toReal = (1 - θ) * P₀⁻¹.toReal + θ * P₁⁻¹.toReal := by
    simp [P, h1θ.le, hθ.1.le, ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_lt_top.2 hP₀).ne) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.inv_lt_top.2 hP₁).ne), ENNReal.toReal_mul]
  have hbdP : C * a ^ P⁻¹.toReal = M₀ ^ (1 - θ) * M₁ ^ θ := by
    rw [hPinv, Real.rpow_add ha, mul_comm (1 - θ), mul_comm θ, Real.rpow_mul ha.le,
      Real.rpow_mul ha.le, show C * ((a ^ P₀⁻¹.toReal) ^ (1 - θ) * (a ^ P₁⁻¹.toReal) ^ θ) =
        (C ^ (1 - θ) * C ^ θ) * ((a ^ P₀⁻¹.toReal) ^ (1 - θ) * (a ^ P₁⁻¹.toReal) ^ θ) by
          simp [← Real.rpow_add hC], mul_mul_mul_comm, ← Real.mul_rpow hC.le
        (Real.rpow_nonneg ha.le _), ← Real.mul_rpow hC.le (Real.rpow_nonneg ha.le _), h0, h1]
  have hbd {Q} {q : Fin m → ℝ≥0∞} {M : ℝ} (hQ : 0 < Q) (hq : ∀ j, 0 < q j)
      (heq : C * a ^ Q⁻¹.toReal = M) (g : ∀ j, boundedFiniteSupportSubmodule (μ j)) : eLpNorm
        (mkOp C g) Q (ENNReal.ofReal a • Measure.dirac ()) = ENNReal.ofReal M * ∏ j, eLpNorm
          (g j : Unit → ℂ) (q j) (μ j) := by
    rw [hdirac_smul hQ ha, Finset.prod_congr rfl fun j _ ↦ (by
        simpa using hdirac_smul (hq j) (one_pos : (0 : ℝ) < 1) (g j : Unit → ℂ)),
      hOp_enorm hC g, mul_right_comm, ← ENNReal.ofReal_mul hC.le, heq]
  exact ⟨ENNReal.ofReal a • Measure.dirac (), mkOp C, f1, fun g ↦ (hbd hP₀ hp₀ h0 g).le,
    fun g ↦ (hbd hP₁ hp₁ h1 g).le, hbd hP hp hbdP f1⟩

end Witnesses

end MeasureTheory
