/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.MeasureTheory.Function.PreciseRepresentative

import TauCeti.Analysis.Sobolev.W1p.InteriorMorrey
import TauCeti.Analysis.Sobolev.W1p.PreciseRepresentative
import TauCeti.Data.ENNReal.Inv
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Calderón's Differentiability Theorem for `W^{1,p}` Functions

This file proves the `Lᵖ`-Lebesgue point theorem for `Lᵖ` functions into a second-countable normed
group and Calderón's theorem on almost everywhere Fréchet differentiability of Sobolev functions
`u ∈ W^{1,p}(Ω)` for `p > finrank ℝ E`, under standard Lean axioms.

## Main results

* `PaperLib.Sobolev.ae_tendsto_average_norm_sub_pow_of_memLp`: almost every point is an
  `Lᵖ`-Lebesgue point of a function in `Lᵖ(μ)` (`1 ≤ p < ∞`), in the sense that
  `⨍_{closedBall x r} ‖f y - f x‖^p dμ → 0` as `r → 0⁺`.
* `PaperLib.Sobolev.ae_hasFDerivAt_preciseRepresentative_of_finrank_lt`: for `p > dim E`, the
  precise representative of `u ∈ W^{1,p}(Ω)` is Fréchet differentiable almost everywhere on `Ω`,
  with derivative `innerSL ℝ (W1p.gradient u x)`.
* `PaperLib.Sobolev.ae_hasFDerivAt_of_continuousOn_of_finrank_lt`: any continuous representative on
  `Ω` of `u ∈ W^{1,p}(Ω)` (`p > dim E`) has the same almost everywhere Fréchet derivative.
* `PaperLib.Sobolev.ae_differentiableAt_of_continuousOn_of_finrank_lt`: any continuous
  representative on `Ω` of `u ∈ W^{1,p}(Ω)` (`p > dim E`) is differentiable almost everywhere on
  `Ω`.

## References

* A. P. Calderón, *Lebesgue spaces of differentiable functions and distributions*, Proc. Sympos.
  Pure Math., Vol. IV, Amer. Math. Soc., 1961, pp. 33–49.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  Amer. Math. Soc., 2010, §5.8.3.
* L. C. Evans and R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, Revised ed.,
  CRC Press, 2015, §6.2.
* W. P. Ziemer, *Weakly Differentiable Functions*, Graduate Texts in Mathematics 120, Springer,
  1989, §3.4.
-/

public section

noncomputable section

open Filter Metric MeasureTheory Module TopologicalSpace TauCeti TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace PaperLib.Sobolev

section LpLebesguePoints

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

private lemma rpow_add_le_two_rpow_mul {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : 0 ≤ p) :
    (a + b) ^ p ≤ 2 ^ p * (a ^ p + b ^ p) := by
  have hmax : (max a b) ^ p ≤ a ^ p + b ^ p := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; exact le_add_of_nonneg_left (Real.rpow_nonneg ha _)
    · rw [max_eq_left h]; exact le_add_of_nonneg_right (Real.rpow_nonneg hb _)
  calc (a + b) ^ p ≤ (2 * max a b) ^ p :=
        Real.rpow_le_rpow (add_nonneg ha hb) (by linarith [le_max_left a b, le_max_right a b]) hp
    _ = 2 ^ p * (max a b) ^ p := Real.mul_rpow zero_le_two (le_max_of_le_left ha)
    _ ≤ 2 ^ p * (a ^ p + b ^ p) := by gcongr

omit [BorelSpace E] in
private lemma integrableOn_norm_sub_rpow_closedBall {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0} (hp1 : 1 ≤ (p : ℝ)) {f : E → F} (hf : MemLp f (p : ℝ≥0∞) mu) (x : E) (r : ℝ)
    (q : F) :
    IntegrableOn (fun y ↦ ‖f y - q‖ ^ (p : ℝ)) (closedBall x r) mu := by
  have : IsFiniteMeasure (mu.restrict (closedBall x r)) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by
    intro h0
    have : (p : ℝ) = 0 := by exact_mod_cast h0
    linarith
  have hmem : MemLp (fun y ↦ f y - q) (p : ℝ≥0∞) (mu.restrict (closedBall x r)) :=
    (hf.restrict (closedBall x r)).sub (memLp_const q)
  have hint := hmem.integrable_norm_rpow hp0 ENNReal.coe_ne_top
  change Integrable (fun y ↦ ‖f y - q‖ ^ (p : ℝ)) (mu.restrict (closedBall x r))
  simpa only [ENNReal.coe_toReal] using hint

omit [BorelSpace E] in
private lemma locallyIntegrable_norm_sub_rpow {F : Type*} [NormedAddCommGroup F]
    {p : ℝ≥0} (hp1 : 1 ≤ (p : ℝ)) {f : E → F} (hf : MemLp f (p : ℝ≥0∞) mu) (q : F) :
    LocallyIntegrable (fun y ↦ ‖f y - q‖ ^ (p : ℝ)) mu :=
  fun x ↦ ⟨closedBall x 1, closedBall_mem_nhds x one_pos,
    integrableOn_norm_sub_rpow_closedBall hp1 hf x 1 q⟩

/-- **Lᵖ-Lebesgue differentiation theorem.** For an additive Haar measure `mu` on a
finite-dimensional real normed space `E` and `f ∈ Lᵖ(mu)` with `1 ≤ p < ∞` taking values in a
second-countable normed additive commutative group `F`, almost every `x : E` satisfies
`⨍ y in closedBall x r, ‖f y - f x‖ ^ p ∂mu → 0` as `r → 0⁺`. -/
theorem ae_tendsto_average_norm_sub_pow_of_memLp
    {F : Type*} [NormedAddCommGroup F] [SecondCountableTopology F]
    {p : ℝ≥0} (hp1 : 1 ≤ (p : ℝ)) {f : E → F} (hf : MemLp f (p : ℝ≥0∞) mu) :
    ∀ᵐ x ∂mu, Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r, ‖f y - f x‖ ^ (p : ℝ) ∂mu)
      (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense F
  have : Countable D := hDc.to_subtype
  have hae : ∀ᵐ x ∂mu, ∀ q : D,
      Tendsto (fun r : ℝ ↦ ⨍ y in closedBall x r, ‖f y - (q : F)‖ ^ (p : ℝ) ∂mu)
        (𝓝[>] 0) (𝓝 (‖f x - (q : F)‖ ^ (p : ℝ))) := by
    rw [ae_all_iff]
    intro q
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average mu
      (locallyIntegrable_norm_sub_rpow hp1 hf (q : F)) 1] with x hx
    exact hx (fun _ ↦ x) id tendsto_id (eventually_mem_nhdsWithin.mono fun r hr ↦ by
      rw [one_mul, id]
      exact mem_closedBall_self (le_of_lt (Set.mem_Ioi.mp hr)))
  filter_upwards [hae] with x hx
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp1
  set C0 : ℝ := 3 * 2 ^ (p : ℝ)
  have hC0 : 0 < C0 := by positivity
  set δ : ℝ := (ε / C0) ^ (p : ℝ)⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos (div_pos hε hC0) _
  obtain ⟨q, hqD, hqx⟩ := hDd.exists_mem_open isOpen_ball ⟨f x, mem_ball_self hδ⟩
  have hqx_norm : ‖f x - q‖ < δ := by
    simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using hqx
  have hqx_pow : ‖f x - q‖ ^ (p : ℝ) ≤ ε / C0 := by
    calc ‖f x - q‖ ^ (p : ℝ) ≤ δ ^ (p : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) hqx_norm.le hp_pos.le
      _ = ε / C0 := Real.rpow_inv_rpow (div_pos hε hC0).le hp_pos.ne'
  have hq_tend := hx ⟨q, hqD⟩
  have h_ev := hq_tend.eventually (gt_mem_nhds (lt_add_of_pos_right _ (div_pos hε hC0)))
  filter_upwards [self_mem_nhdsWithin, h_ev] with r hr hr_lt
  have hpos_r : (0 : ℝ) < r := Set.mem_Ioi.mp hr
  have h_nonneg : 0 ≤ ⨍ y in closedBall x r, ‖f y - f x‖ ^ (p : ℝ) ∂mu :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  have hmu_ne0 : mu (closedBall x r) ≠ 0 := (measure_closedBall_pos mu x hpos_r).ne'
  have hmu_top : mu (closedBall x r) ≠ ⊤ := measure_closedBall_lt_top.ne
  have h_le : ⨍ y in closedBall x r, ‖f y - f x‖ ^ (p : ℝ) ∂mu ≤
      2 ^ (p : ℝ) * (⨍ y in closedBall x r, ‖f y - q‖ ^ (p : ℝ) ∂mu + ‖f x - q‖ ^ (p : ℝ)) := by
    have hint1 := integrableOn_norm_sub_rpow_closedBall hp1 hf x r (f x)
    have hint2 := integrableOn_norm_sub_rpow_closedBall hp1 hf x r q
    have hintc : IntegrableOn (fun _ : E ↦ ‖f x - q‖ ^ (p : ℝ)) (closedBall x r) mu :=
      integrableOn_const hmu_top
    have hpt : ∀ y, ‖f y - f x‖ ^ (p : ℝ) ≤
        2 ^ (p : ℝ) * (‖f y - q‖ ^ (p : ℝ) + ‖f x - q‖ ^ (p : ℝ)) := fun y ↦ by
      have htri : ‖f y - f x‖ ≤ ‖f y - q‖ + ‖f x - q‖ := by
        calc ‖f y - f x‖ = ‖(f y - q) + (q - f x)‖ := by rw [sub_add_sub_cancel]
          _ ≤ ‖f y - q‖ + ‖q - f x‖ := norm_add_le _ _
          _ = ‖f y - q‖ + ‖f x - q‖ := by rw [norm_sub_rev q (f x)]
      calc ‖f y - f x‖ ^ (p : ℝ) ≤ (‖f y - q‖ + ‖f x - q‖) ^ (p : ℝ) :=
            Real.rpow_le_rpow (norm_nonneg _) htri hp_pos.le
        _ ≤ 2 ^ (p : ℝ) * (‖f y - q‖ ^ (p : ℝ) + ‖f x - q‖ ^ (p : ℝ)) :=
            rpow_add_le_two_rpow_mul (norm_nonneg _) (norm_nonneg _) hp_pos.le
    calc ⨍ y in closedBall x r, ‖f y - f x‖ ^ (p : ℝ) ∂mu
        ≤ ⨍ y in closedBall x r,
            2 ^ (p : ℝ) * (‖f y - q‖ ^ (p : ℝ) + ‖f x - q‖ ^ (p : ℝ)) ∂mu := by
          rw [setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul]
          refine mul_le_mul_of_nonneg_left (setIntegral_mono hint1 ((hint2.add hintc).const_mul _)
            hpt) (inv_nonneg.2 measureReal_nonneg)
      _ = 2 ^ (p : ℝ) * (⨍ y in closedBall x r, ‖f y - q‖ ^ (p : ℝ) ∂mu +
            ⨍ _ in closedBall x r, ‖f x - q‖ ^ (p : ℝ) ∂mu) := by
          rw [average_const_mul, setAverage_fun_add hint2 hintc]
      _ = 2 ^ (p : ℝ) * (⨍ y in closedBall x r, ‖f y - q‖ ^ (p : ℝ) ∂mu +
            ‖f x - q‖ ^ (p : ℝ)) := by
          rw [setAverage_const hmu_ne0 hmu_top]
  have h_lt : ⨍ y in closedBall x r, ‖f y - f x‖ ^ (p : ℝ) ∂mu < ε := by
    calc ⨍ y in closedBall x r, ‖f y - f x‖ ^ (p : ℝ) ∂mu
        ≤ 2 ^ (p : ℝ) * (⨍ y in closedBall x r, ‖f y - q‖ ^ (p : ℝ) ∂mu +
            ‖f x - q‖ ^ (p : ℝ)) := h_le
      _ < 2 ^ (p : ℝ) * ((‖f x - q‖ ^ (p : ℝ) + ε / C0) + ‖f x - q‖ ^ (p : ℝ)) := by
          gcongr
      _ ≤ 2 ^ (p : ℝ) * ((ε / C0 + ε / C0) + ε / C0) := by gcongr
      _ = ε := by
          simp only [C0]
          field_simp
          ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h_nonneg]
  exact h_lt

end LpLebesguePoints

section CalderonDifferentiability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

private lemma toReal_eLpNorm_gradient_sub_le {Omega : Opens E} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (u : W1p mu Omega (p : ℝ≥0∞)) {x : E} {r₀ : ℝ}
    (hsub : closedBall x r₀ ⊆ (Omega : Set E)) {B₀ : Opens E} (hB₀ : B₀ ≤ Omega)
    (v : W1p mu B₀ (p : ℝ≥0∞))
    (hv_grad : W1p.gradient v =ᵐ[mu.restrict B₀] fun _ ↦ W1p.gradient u x)
    {r : ℝ} (hr : 0 < r) (hr₀ : 2 * r < r₀) (hball_B₀ : ball x (2 * r) ⊆ (B₀ : Set E)) :
    let w := W1p.restrictL hB₀ u - v
    let G_ext := Set.indicator (Omega : Set E) (W1p.gradient u)
    (eLpNorm (W1p.gradient w) (p : ℝ≥0∞) (mu.restrict (ball x (2 * r)))).toReal ≤
      (2 ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / (p : ℝ)) *
        r ^ ((finrank ℝ E : ℝ) / (p : ℝ)) *
        (⨍ z in closedBall x (2 * r), ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu) ^ (1 / (p : ℝ)) := by
  intro w G_ext
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp1
  have hp0 : (p : ℝ≥0∞) ≠ 0 := by
    intro h0
    have : (p : ℝ) = 0 := by exact_mod_cast h0
    linarith
  have hxΩ : x ∈ (Omega : Set E) := hsub (mem_closedBall_self (by linarith))
  have h2r_sub : closedBall x (2 * r) ⊆ (Omega : Set E) :=
    (closedBall_subset_closedBall hr₀.le).trans hsub
  have hG : MemLp G_ext (p : ℝ≥0∞) mu :=
    (memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
      (Lp.memLp (W1p.gradient u))
  have hgrad_ae : W1p.gradient w =ᵐ[mu.restrict (ball x (2 * r))]
      fun z ↦ G_ext z - G_ext x := by
    have hres := ae_restrict_of_ae_restrict_of_subset hball_B₀
      (W1p.gradient_restrictL_ae hB₀ u)
    have hv' := ae_restrict_of_ae_restrict_of_subset hball_B₀ hv_grad
    have hw_sub : W1p.gradient w =ᵐ[mu.restrict (ball x (2 * r))]
        fun z ↦ W1p.gradient (W1p.restrictL hB₀ u) z - W1p.gradient v z := by
      rw [show w = W1p.restrictL hB₀ u - v from rfl, W1p.gradient_sub]
      exact ae_restrict_of_ae_restrict_of_subset hball_B₀
        (Lp.coeFn_sub (W1p.gradient (W1p.restrictL hB₀ u)) (W1p.gradient v))
    filter_upwards [hw_sub, hres, hv', ae_restrict_mem measurableSet_ball] with z hzw hzr hzv hzB
    have hzΩ : z ∈ (Omega : Set E) := h2r_sub (ball_subset_closedBall hzB)
    rw [hzw, hzr, hzv]
    simp only [G_ext, Set.indicator_of_mem hzΩ, Set.indicator_of_mem hxΩ]
  have : IsFiniteMeasure (mu.restrict (closedBall x (2 * r))) :=
    isFiniteMeasure_restrict.2 measure_closedBall_lt_top.ne
  have hφ : MemLp (fun z ↦ G_ext z - G_ext x) (p : ℝ≥0∞) (mu.restrict (closedBall x (2 * r))) :=
    (hG.restrict (closedBall x (2 * r))).sub (memLp_const (G_ext x))
  have heLp_le : eLpNorm (W1p.gradient w) (p : ℝ≥0∞) (mu.restrict (ball x (2 * r))) ≤
      eLpNorm (fun z ↦ G_ext z - G_ext x) (p : ℝ≥0∞) (mu.restrict (closedBall x (2 * r))) := by
    rw [eLpNorm_congr_ae hgrad_ae]
    exact eLpNorm_mono_measure _ (Measure.restrict_mono ball_subset_closedBall le_rfl)
  have htoReal : (eLpNorm (W1p.gradient w) (p : ℝ≥0∞) (mu.restrict (ball x (2 * r)))).toReal ≤
      (eLpNorm (fun z ↦ G_ext z - G_ext x) (p : ℝ≥0∞)
        (mu.restrict (closedBall x (2 * r)))).toReal :=
    ENNReal.toReal_mono hφ.eLpNorm_ne_top heLp_le
  have heq : (eLpNorm (fun z ↦ G_ext z - G_ext x) (p : ℝ≥0∞)
      (mu.restrict (closedBall x (2 * r)))).toReal =
      (∫ z in closedBall x (2 * r), ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu) ^ (1 / (p : ℝ)) := by
    rw [hφ.eLpNorm_eq_integral_rpow_norm hp0 ENNReal.coe_ne_top, ENNReal.coe_toReal, one_div,
      ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦
        Real.rpow_nonneg (norm_nonneg _) _) _)]
  have hint_eq : ∫ z in closedBall x (2 * r), ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu =
      mu.real (closedBall x (2 * r)) *
        ⨍ z in closedBall x (2 * r), ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu := by
    rw [← measure_smul_setAverage _ measure_closedBall_lt_top.ne, smul_eq_mul]
  have hvol : mu.real (closedBall x (2 * r)) ^ (1 / (p : ℝ)) =
      (2 ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / (p : ℝ)) *
        r ^ ((finrank ℝ E : ℝ) / (p : ℝ)) := by
    rw [mu.addHaar_real_closedBall x (by positivity), mul_pow, mul_right_comm,
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast r,
      ← Real.rpow_mul hr.le, mul_one_div]
  have havg_nn : 0 ≤ ⨍ z in closedBall x (2 * r), ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  refine htoReal.trans_eq ?_
  rw [heq, hint_eq, Real.mul_rpow measureReal_nonneg havg_nn, hvol]

/-- **Calderón's differentiability theorem (precise representative).** For an additive Haar measure
`mu` on a finite-dimensional real inner product space `E`, an open set `Omega`, and
`finrank ℝ E < p < ∞`, the precise representative of any `u ∈ W^{1,p}(Omega)` is Fréchet
differentiable almost everywhere on `Omega`, with derivative `innerSL ℝ (W1p.gradient u x)`. -/
theorem ae_hasFDerivAt_preciseRepresentative_of_finrank_lt
    {Omega : Opens E} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ E : ℝ≥0) < p) (u : W1p mu Omega (p : ℝ≥0∞)) :
    ∀ᵐ x ∂mu.restrict (Omega : Set E),
      HasFDerivAt (preciseRepresentative mu (W1p.value u))
        (innerSL ℝ (W1p.gradient u x)) x := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : (1 : ℝ≥0∞) ≤ p)
  have hp_pos : (0 : ℝ) < (p : ℝ) := lt_of_lt_of_le zero_lt_one hp1
  have hp_lt : (finrank ℝ E : ℝ≥0∞) < (p : ℝ≥0∞) := ENNReal.coe_lt_coe.2 hp
  have hexp : (((1 : ℝ≥0∞) - finrank ℝ E / (p : ℝ≥0∞)).toNNReal : ℝ) =
      1 - (finrank ℝ E : ℝ) / (p : ℝ) := by
    rw [ENNReal.coe_toNNReal_eq_toReal, ENNReal.toReal_one_sub_div hp_lt.le,
      ENNReal.toReal_natCast, ENNReal.coe_toReal]
  obtain ⟨C, hC, hdist⟩ := W1p.exists_dist_preciseRepresentative_le (mu := mu) hp_lt
  set G_ext : E → E := Set.indicator (Omega : Set E) (W1p.gradient u)
  have hG : MemLp G_ext (p : ℝ≥0∞) mu :=
    (memLp_indicator_iff_restrict Omega.isOpen.measurableSet.nullMeasurableSet).2
      (Lp.memLp (W1p.gradient u))
  have hae_avg := ae_restrict_of_ae (s := (Omega : Set E))
    (ae_tendsto_average_norm_sub_pow_of_memLp hp1 hG)
  filter_upwards [hae_avg, ae_restrict_mem Omega.isOpen.measurableSet] with x htend hxΩ
  obtain ⟨r₀, hr₀, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (Omega.isOpen.mem_nhds hxΩ)
  let B₀ : Opens E := ⟨ball x r₀, isOpen_ball⟩
  have hB₀ : B₀ ≤ Omega := ball_subset_closedBall.trans hsub
  let u₀ : W1p mu B₀ (p : ℝ≥0∞) := W1p.restrictL hB₀ u
  obtain ⟨v, hv_val, hv_grad⟩ := W1p.exists_value_gradient_ae_eq_continuousLinearMap
    (mu := mu) (Omega := B₀) (p := (p : ℝ≥0∞)) isBounded_ball
    (innerSL ℝ (W1p.gradient u x))
  have hv_grad' : W1p.gradient v =ᵐ[mu.restrict B₀] fun _ ↦ W1p.gradient u x := by
    filter_upwards [hv_grad] with z hz
    rw [hz]
    exact ext_inner_right ℝ fun y ↦ by
      rw [InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
  let w : W1p mu B₀ (p : ℝ≥0∞) := u₀ - v
  have hw_ae : W1p.value w =ᵐ[mu.restrict B₀]
      fun y ↦ preciseRepresentative mu (W1p.value u) y - innerSL ℝ (W1p.gradient u x) y := by
    have hu_rep := ae_restrict_of_ae_restrict_of_subset hB₀ (W1p.ae_eq_preciseRepresentative u)
    filter_upwards [W1p.value_sub_ae u₀ v, W1p.value_restrictL_ae hB₀ u, hu_rep, hv_val]
      with y hsub_y hres_y hrep_y hv_y
    rw [hsub_y, Pi.sub_apply, hres_y, hrep_y, hv_y]
  have hw_cont : ContinuousOn
      (fun y ↦ preciseRepresentative mu (W1p.value u) y - innerSL ℝ (W1p.gradient u x) y)
      (B₀ : Set E) :=
    ((W1p.continuousOn_preciseRepresentative hp_lt u).mono hB₀).sub
      (innerSL ℝ (W1p.gradient u x)).continuous.continuousOn
  have hw_eqOn : Set.EqOn (preciseRepresentative mu (W1p.value w))
      (fun y ↦ preciseRepresentative mu (W1p.value u) y - innerSL ℝ (W1p.gradient u x) y)
      (B₀ : Set E) :=
    eqOn_preciseRepresentative_of_continuousOn B₀.isOpen
      (W1p.hasWeakFDerivOn w).locallyIntegrableOn hw_ae hw_cont
  set K : ℝ := C * (2 ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / (p : ℝ))
  have hK : 0 ≤ K := by positivity
  have hbound : ∀ y ∈ ball x (r₀ / 2), y ≠ x →
      ‖y - x‖⁻¹ * ‖preciseRepresentative mu (W1p.value u) y -
        preciseRepresentative mu (W1p.value u) x -
        innerSL ℝ (W1p.gradient u x) (y - x)‖ ≤
      K * (⨍ z in closedBall x (2 * dist x y), ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu) ^
        (1 / (p : ℝ)) := by
    intro y hyB hyne
    have hyx : 0 < dist x y := dist_pos.2 hyne.symm
    have h2r : 2 * dist x y < r₀ := by
      rw [mem_ball, dist_comm] at hyB
      linarith
    have hball_B₀ : ball x (2 * dist x y) ⊆ (B₀ : Set E) := ball_subset_ball h2r.le
    have hcb_B₀ : closedBall x (2 * dist x y) ⊆ (B₀ : Set E) := closedBall_subset_ball h2r
    have hyB₀ : y ∈ (B₀ : Set E) := by
      change dist y x < r₀
      rw [mem_ball] at hyB
      linarith
    have hxB₀ : x ∈ (B₀ : Set E) := mem_ball_self hr₀
    have hdiff_eq : ‖preciseRepresentative mu (W1p.value u) y -
        preciseRepresentative mu (W1p.value u) x -
        innerSL ℝ (W1p.gradient u x) (y - x)‖ =
        dist (preciseRepresentative mu (W1p.value w) x)
          (preciseRepresentative mu (W1p.value w) y) := by
      rw [dist_comm, Real.dist_eq, hw_eqOn hxB₀, hw_eqOn hyB₀, map_sub]
      congr 1
      ring
    have hm := hdist w hcb_B₀
    rw [hexp] at hm
    have hg := toReal_eLpNorm_gradient_sub_le u hsub hB₀ v hv_grad' hyx h2r hball_B₀
    have hrpow : dist x y ^ ((finrank ℝ E : ℝ) / (p : ℝ)) *
        dist x y ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) = ‖y - x‖ := by
      rw [← Real.rpow_add hyx, add_sub_cancel, Real.rpow_one, dist_eq_norm, norm_sub_rev]
    have hmul_le : ‖preciseRepresentative mu (W1p.value u) y -
        preciseRepresentative mu (W1p.value u) x -
        innerSL ℝ (W1p.gradient u x) (y - x)‖ ≤
        K * (⨍ z in closedBall x (2 * dist x y), ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu) ^
          (1 / (p : ℝ)) * ‖y - x‖ := by
      calc ‖preciseRepresentative mu (W1p.value u) y -
              preciseRepresentative mu (W1p.value u) x -
              innerSL ℝ (W1p.gradient u x) (y - x)‖
          = dist (preciseRepresentative mu (W1p.value w) x)
              (preciseRepresentative mu (W1p.value w) y) := hdiff_eq
        _ ≤ C * (eLpNorm (W1p.gradient w) (p : ℝ≥0∞)
              (mu.restrict (ball x (2 * dist x y)))).toReal *
              dist x y ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) := hm
        _ ≤ C * ((2 ^ finrank ℝ E * mu.real (ball (0 : E) 1)) ^ (1 / (p : ℝ)) *
              dist x y ^ ((finrank ℝ E : ℝ) / (p : ℝ)) *
              (⨍ z in closedBall x (2 * dist x y), ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu) ^
                (1 / (p : ℝ))) *
              dist x y ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ)) := by
            gcongr
        _ = K * (⨍ z in closedBall x (2 * dist x y), ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu) ^
              (1 / (p : ℝ)) *
              (dist x y ^ ((finrank ℝ E : ℝ) / (p : ℝ)) *
                dist x y ^ (1 - (finrank ℝ E : ℝ) / (p : ℝ))) := by
            simp only [K]
            ring
        _ = K * (⨍ z in closedBall x (2 * dist x y), ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu) ^
              (1 / (p : ℝ)) * ‖y - x‖ := by
            rw [hrpow]
    have hnorm_pos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyne)
    calc ‖y - x‖⁻¹ * ‖preciseRepresentative mu (W1p.value u) y -
            preciseRepresentative mu (W1p.value u) x -
            innerSL ℝ (W1p.gradient u x) (y - x)‖
        ≤ ‖y - x‖⁻¹ * (K * (⨍ z in closedBall x (2 * dist x y),
            ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu) ^ (1 / (p : ℝ)) * ‖y - x‖) := by
          gcongr
      _ = K * (⨍ z in closedBall x (2 * dist x y), ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu) ^
            (1 / (p : ℝ)) := by
          rw [mul_left_comm, inv_mul_cancel₀ hnorm_pos.ne', mul_one]
  rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds]
  intro ε hε
  have hrpow_tend : Tendsto (fun r : ℝ ↦
      K * (⨍ z in closedBall x r, ‖G_ext z - G_ext x‖ ^ (p : ℝ) ∂mu) ^ (1 / (p : ℝ)))
      (𝓝[>] 0) (𝓝 0) := by
    have hpow := (Real.continuous_rpow_const (one_div_nonneg.2 hp_pos.le)).tendsto 0
    rw [Real.zero_rpow (one_div_ne_zero hp_pos.ne')] at hpow
    simpa only [mul_zero, Function.comp_def] using (hpow.comp htend).const_mul K
  have h_ev := hrpow_tend.eventually (gt_mem_nhds hε)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
  obtain ⟨δ₁, hδ₁, hδ₁_ev⟩ := h_ev
  refine Metric.eventually_nhds_iff.2 ⟨min (r₀ / 2) (δ₁ / 2), by positivity, fun {y} hy ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  rcases eq_or_ne y x with rfl | hyne
  · rw [sub_self, norm_zero, inv_zero, zero_mul]
    exact hε
  · have hyB : y ∈ ball x (r₀ / 2) := (mem_ball.mp hy).trans_le (min_le_left _ _)
    have hyδ : 2 * dist x y < δ₁ := by
      have h1 : dist y x < δ₁ / 2 := (mem_ball.mp hy).trans_le (min_le_right _ _)
      rw [dist_comm] at h1
      linarith
    have hmem_ball : 2 * dist x y ∈ ball (0 : ℝ) δ₁ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
      exact hyδ
    have hmem_Ioi : (2 * dist x y) ∈ Set.Ioi (0 : ℝ) := by
      exact Set.mem_Ioi.2 (mul_pos zero_lt_two (dist_pos.2 hyne.symm))
    exact (hbound y hyB hyne).trans_lt (hδ₁_ev hmem_ball hmem_Ioi)

/-- **Calderón's differentiability theorem (continuous representative).** Under the hypotheses of
`PaperLib.Sobolev.ae_hasFDerivAt_preciseRepresentative_of_finrank_lt`, any function `f : E → ℝ`
that is continuous on `Omega` and agrees almost everywhere on `Omega` with `W1p.value u` is
Fréchet differentiable almost everywhere on `Omega` with derivative
`innerSL ℝ (W1p.gradient u x)`. -/
theorem ae_hasFDerivAt_of_continuousOn_of_finrank_lt
    {Omega : Opens E} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ E : ℝ≥0) < p) (u : W1p mu Omega (p : ℝ≥0∞))
    {f : E → ℝ} (hf_cont : ContinuousOn f (Omega : Set E))
    (hf_ae : (W1p.value u : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] f) :
    ∀ᵐ x ∂mu.restrict (Omega : Set E),
      HasFDerivAt f (innerSL ℝ (W1p.gradient u x)) x := by
  have heqOn : Set.EqOn (preciseRepresentative mu (W1p.value u)) f (Omega : Set E) :=
    eqOn_preciseRepresentative_of_continuousOn Omega.isOpen
      (W1p.hasWeakFDerivOn u).locallyIntegrableOn hf_ae hf_cont
  filter_upwards [ae_hasFDerivAt_preciseRepresentative_of_finrank_lt hp u,
    ae_restrict_mem Omega.isOpen.measurableSet] with x hx hxΩ
  exact hx.congr_of_eventuallyEq
    ((Filter.eventuallyEq_of_mem (Omega.isOpen.mem_nhds hxΩ) heqOn).symm)

/-- Almost everywhere differentiability on `Omega` for any continuous representative of
`u ∈ W^{1,p}(Omega)` when `finrank ℝ E < p < ∞`. -/
theorem ae_differentiableAt_of_continuousOn_of_finrank_lt
    {Omega : Opens E} {p : ℝ≥0} [Fact (1 ≤ (p : ℝ≥0∞))]
    (hp : (finrank ℝ E : ℝ≥0) < p) (u : W1p mu Omega (p : ℝ≥0∞))
    {f : E → ℝ} (hf_cont : ContinuousOn f (Omega : Set E))
    (hf_ae : (W1p.value u : E → ℝ) =ᵐ[mu.restrict (Omega : Set E)] f) :
    ∀ᵐ x ∂mu.restrict (Omega : Set E), DifferentiableAt ℝ f x :=
  (ae_hasFDerivAt_of_continuousOn_of_finrank_lt hp u hf_cont hf_ae).mono fun _ hx ↦
    hx.differentiableAt

end CalderonDifferentiability

end PaperLib.Sobolev
