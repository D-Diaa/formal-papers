/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import TauCeti.MeasureTheory.Function.Lp.Translation

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Difference-Quotient Product Rule in `W^{1,4} × W^{1,4} → W^{1,2}`

This module establishes the `L⁴ × L⁴ → L²` Hölder multiplication estimate and a general
difference-quotient product rule in `L²` for functions with `L⁴` values and uniformly `L⁴`-bounded
difference quotients, proved entirely under standard Lean axioms.

## Main results

* `PaperLib.Sobolev.memLp_mul_two_of_memLp_four`: if `f₁, f₂ ∈ L⁴(μ)`, then `f₁ * f₂ ∈ L²(μ)` and
  `‖f₁ * f₂‖_{L²(μ)} ≤ ‖f₁‖_{L⁴(μ)} * ‖f₂‖_{L⁴(μ)}`.
* `PaperLib.Sobolev.tendsto_diffQuot_mul_memLp_four`: if `f₁, f₂, df₁, df₂ ∈ L⁴(μ) ∩ L²(μ)` and
  scaled translation difference quotients `c k • (μ.translateLp 2 (v k) fᵢ - fᵢ)` converge to
  `dfᵢ` in `L²(μ)` while remaining uniformly bounded in `L⁴(μ)` as `v k → 0`, then the difference
  quotients of `f₁ * f₂` converge to `df₁ * f₂ + f₁ * df₂` in `L²(μ)`.

## References

* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Universitext, Springer, 2010, §9.1–9.2.
* V. Maz'ya, *Sobolev Spaces with Applications to Elliptic Partial Differential Equations*,
  2nd ed., Grundlehren der mathematischen Wissenschaften 342, Springer, 2011, §1.1.
-/

public section

noncomputable section

open Filter MeasureTheory TopologicalSpace
open scoped ENNReal Topology

namespace PaperLib.Sobolev

section HolderProduct

private lemma holderTriple_four_four_two : ENNReal.HolderTriple 4 4 2 :=
  .of_toReal (by norm_num [Real.holderTriple_iff])

/-- **Hölder `L⁴ × L⁴ → L²` product bound.** If `f₁, f₂ : α → ℝ` belong to `L⁴(μ)`, then their
pointwise product `fun x ↦ f₁ x * f₂ x` belongs to `L²(μ)` with
`(eLpNorm (fun x ↦ f₁ x * f₂ x) 2 μ).toReal ≤ (eLpNorm f₁ 4 μ).toReal * (eLpNorm f₂ 4 μ).toReal`.
-/
theorem memLp_mul_two_of_memLp_four {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f₁ f₂ : α → ℝ} (hf₁ : MemLp f₁ 4 μ) (hf₂ : MemLp f₂ 4 μ) :
    MemLp (fun x ↦ f₁ x * f₂ x) 2 μ ∧
      (eLpNorm (fun x ↦ f₁ x * f₂ x) 2 μ).toReal ≤
        (eLpNorm f₁ 4 μ).toReal * (eLpNorm f₂ 4 μ).toReal := by
  have _ : ENNReal.HolderTriple 4 4 2 := holderTriple_four_four_two
  have hmul : MemLp (fun x ↦ f₁ x * f₂ x) 2 μ := hf₁.mul hf₂
  have hle_enn : eLpNorm (fun x ↦ f₁ x * f₂ x) 2 μ ≤ eLpNorm f₁ 4 μ * eLpNorm f₂ 4 μ := by
    simpa [one_mul] using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm (μ := μ) (p := 4) (q := 4)
      (r := 2) (fun a b : ℝ ↦ a * b) 1 continuous_mul hf₁.aestronglyMeasurable
      hf₂.aestronglyMeasurable (Eventually.of_forall fun x ↦ by simp)
  refine ⟨hmul, ?_⟩
  have hne : eLpNorm f₁ 4 μ * eLpNorm f₂ 4 μ ≠ ⊤ :=
    ENNReal.mul_ne_top hf₁.eLpNorm_ne_top hf₂.eLpNorm_ne_top
  exact (ENNReal.toReal_mono hne hle_enn).trans_eq ENNReal.toReal_mul

end HolderProduct

section DiffQuotProduct

private lemma tendsto_eLpNorm_mul_two_zero_of_tendsto_two_of_le_four
    {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {ι : Type*} {l : Filter ι} {g : ι → α → ℝ} {f : α → ℝ} {M : ℝ}
    (hf : MemLp f 4 μ)
    (hg_ev : ∀ᶠ k in l, MemLp (g k) 2 μ ∧ MemLp (g k) 4 μ ∧
      (eLpNorm (g k) 4 μ).toReal ≤ M)
    (hg_two : Tendsto (fun k ↦ (eLpNorm (g k) 2 μ).toReal) l (𝓝 0)) :
    Tendsto (fun k ↦ (eLpNorm (fun x ↦ g k x * f x) 2 μ).toReal) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M₁ : ℝ := max M 1
  have hM₁ : 0 < M₁ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let f₀ : α → ℝ := hf.aestronglyMeasurable.mk f
  have hf₀_sm : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hf_ae : f =ᵐ[μ] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  have hf₀ : MemLp f₀ 4 μ := hf.ae_eq hf_ae
  let tail : ℕ → α → ℝ := fun n x ↦ if (n : ℝ) < |f₀ x| then f₀ x else 0
  have htail_sm : ∀ n : ℕ, StronglyMeasurable (tail n) := fun n ↦
    StronglyMeasurable.ite (measurableSet_lt measurable_const hf₀_sm.measurable.norm)
      hf₀_sm stronglyMeasurable_const
  have htail_mem : ∀ n : ℕ, MemLp (tail n) 4 μ := by
    intro n
    refine hf₀.mono (htail_sm n).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : (n : ℝ) < |f₀ x|
    · simp [tail, hx]
    · simp [tail, hx]
  have htail_int : Tendsto (fun n : ℕ ↦ ∫ x, ‖tail n x‖ ^ (4 : ℝ) ∂μ) atTop (𝓝 0) := by
    have hf4 : Integrable (fun x ↦ ‖f₀ x‖ ^ (4 : ℝ)) μ :=
      hf₀.integrable_norm_rpow (by norm_num) (by norm_num)
    have h0 : Tendsto (fun n : ℕ ↦ ∫ x, ‖tail n x‖ ^ (4 : ℝ) ∂μ) atTop
        (𝓝 (∫ _ : α, (0 : ℝ) ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖f₀ x‖ ^ (4 : ℝ))
        (fun n ↦ ((htail_mem n).integrable_norm_rpow (by norm_num) (by norm_num)).1)
        hf4 (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      · rw [Real.norm_of_nonneg (by positivity)]
        by_cases hx : (n : ℝ) < |f₀ x|
        · simp [tail, hx]
        · simp [tail, hx]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (Nat.floor |f₀ x|)] with n hn
        have hlt : |f₀ x| < (n : ℝ) := by
          have : (Nat.floor |f₀ x| : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
          linarith [Nat.lt_floor_add_one |f₀ x|]
        simp [tail, not_lt.mpr hlt.le]
    simpa using h0
  have htail_eLp : Tendsto (fun n : ℕ ↦ (eLpNorm (tail n) 4 μ).toReal) atTop (𝓝 0) := by
    have hr : Tendsto (fun n : ℕ ↦ (∫ x, ‖tail n x‖ ^ (4 : ℝ) ∂μ) ^ (1 / 4 : ℝ))
        atTop (𝓝 ((0 : ℝ) ^ (1 / 4 : ℝ))) :=
      htail_int.rpow_const (Or.inr (by norm_num))
    rw [Real.zero_rpow (by norm_num)] at hr
    refine hr.congr' (Eventually.of_forall fun n ↦ ?_)
    have hnorm := (htail_mem n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    have hto := congrArg ENNReal.toReal hnorm
    have hint_nn : 0 ≤ ∫ x, ‖tail n x‖ ^ (4 : ℝ) ∂μ := integral_nonneg fun _ ↦ by positivity
    simp only [ENNReal.toReal_ofNat] at hto
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)] at hto
    simpa [one_div] using hto.symm
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp (htail_eLp.const_mul M₁)) (ε / 2) (by positivity))
  have hN_lt : M₁ * (eLpNorm (tail N) 4 μ).toReal < ε / 2 := by
    have hN' := hN N le_rfl
    rw [Real.dist_eq, mul_zero, sub_zero, abs_mul, abs_of_pos hM₁,
      abs_of_nonneg ENNReal.toReal_nonneg] at hN'
    exact hN'
  have hN_nonneg : 0 < (N : ℝ) + 1 := by positivity
  have hg_small : ∀ᶠ k in l, ((N : ℝ) + 1) * (eLpNorm (g k) 2 μ).toReal < ε / 2 := by
    have hmul := hg_two.const_mul ((N : ℝ) + 1)
    rw [mul_zero] at hmul
    exact (Metric.tendsto_nhds.mp hmul) (ε / 2) (by positivity) |>.mono fun k hk ↦ by
      rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos hN_nonneg,
        abs_of_nonneg ENNReal.toReal_nonneg] at hk
      exact hk
  filter_upwards [hg_ev, hg_small] with k ⟨hg2, hg4, hgM⟩ hgk_small
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  let head : α → ℝ := fun x ↦ if |f₀ x| ≤ N then f₀ x else 0
  have hf_split : (fun x ↦ g k x * f₀ x) =
      (fun x ↦ g k x * head x) + (fun x ↦ g k x * tail N x) := by
    ext x
    simp only [Pi.add_apply, head, tail]
    by_cases hx : |f₀ x| ≤ (N : ℝ)
    · simp [hx, not_lt.mpr hx]
    · have hx' : (N : ℝ) < |f₀ x| := lt_of_not_ge hx
      simp [hx, hx']
  have hhead_sm : StronglyMeasurable head :=
    StronglyMeasurable.ite (measurableSet_le hf₀_sm.measurable.norm measurable_const)
      hf₀_sm stronglyMeasurable_const
  have hhead_am : AEStronglyMeasurable (fun x ↦ g k x * head x) μ :=
    hg2.aestronglyMeasurable.mul hhead_sm.aestronglyMeasurable
  have hhead_pt : ∀ x, ‖g k x * head x‖ ≤ ‖(N : ℝ) * g k x‖ := by
    intro x
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    by_cases hx : |f₀ x| ≤ (N : ℝ)
    · simp only [head, hx, ↓reduceIte]
      rw [mul_comm (N : ℝ) _]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    · simp only [head, hx, ↓reduceIte, abs_zero, mul_zero]; positivity
  have hhead_mem : MemLp (fun x ↦ g k x * head x) 2 μ :=
    (hg2.const_mul (N : ℝ)).mono hhead_am (Eventually.of_forall hhead_pt)
  have hhead_le : (eLpNorm (fun x ↦ g k x * head x) 2 μ).toReal ≤
      (N : ℝ) * (eLpNorm (g k) 2 μ).toReal := by
    have h1 : eLpNorm (fun x ↦ g k x * head x) 2 μ ≤ eLpNorm (fun x ↦ (N : ℝ) * g k x) 2 μ :=
      eLpNorm_mono_ae hhead_am (Eventually.of_forall hhead_pt)
    have h2 : eLpNorm (fun x ↦ (N : ℝ) * g k x) 2 μ =
        ENNReal.ofReal (N : ℝ) * eLpNorm (g k) 2 μ := by
      have hsm : (fun x ↦ (N : ℝ) * g k x) = (N : ℝ) • g k := rfl
      rw [hsm, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
    have h3 : (eLpNorm (fun x ↦ g k x * head x) 2 μ).toReal ≤
        (ENNReal.ofReal (N : ℝ) * eLpNorm (g k) 2 μ).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg2.eLpNorm_ne_top)
        (h1.trans_eq h2)
    simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Nat.cast_nonneg (α := ℝ) N)] using h3
  have htail_prod := memLp_mul_two_of_memLp_four hg4 (htail_mem N)
  have he_eq : eLpNorm (fun x ↦ g k x * f x) 2 μ = eLpNorm (fun x ↦ g k x * f₀ x) 2 μ :=
    eLpNorm_congr_ae (hf_ae.mono fun x hx ↦ by simp [hx])
  have htri : eLpNorm (fun x ↦ g k x * f₀ x) 2 μ ≤
      eLpNorm (fun x ↦ g k x * head x) 2 μ + eLpNorm (fun x ↦ g k x * tail N x) 2 μ := by
    rw [hf_split]
    exact eLpNorm_add_le (by norm_num)
  have htri_real : (eLpNorm (fun x ↦ g k x * f x) 2 μ).toReal ≤
      (eLpNorm (fun x ↦ g k x * head x) 2 μ).toReal +
        (eLpNorm (fun x ↦ g k x * tail N x) 2 μ).toReal := by
    have hne : eLpNorm (fun x ↦ g k x * head x) 2 μ +
        eLpNorm (fun x ↦ g k x * tail N x) 2 μ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hhead_mem.eLpNorm_ne_top, htail_prod.1.eLpNorm_ne_top⟩
    rw [he_eq]
    simpa [ENNReal.toReal_add hhead_mem.eLpNorm_ne_top htail_prod.1.eLpNorm_ne_top] using
      ENNReal.toReal_mono hne htri
  have hhead_lt : (eLpNorm (fun x ↦ g k x * head x) 2 μ).toReal < ε / 2 := by
    have hle1 : (N : ℝ) * (eLpNorm (g k) 2 μ).toReal ≤
        ((N : ℝ) + 1) * (eLpNorm (g k) 2 μ).toReal :=
      mul_le_mul_of_nonneg_right (by linarith) ENNReal.toReal_nonneg
    exact (hhead_le.trans hle1).trans_lt hgk_small
  have htail_lt : (eLpNorm (fun x ↦ g k x * tail N x) 2 μ).toReal < ε / 2 := by
    have hle1 : (eLpNorm (g k) 4 μ).toReal * (eLpNorm (tail N) 4 μ).toReal ≤
        M₁ * (eLpNorm (tail N) 4 μ).toReal :=
      mul_le_mul_of_nonneg_right (hgM.trans (le_max_left M 1)) ENNReal.toReal_nonneg
    exact (htail_prod.2.trans hle1).trans_lt hN_lt
  linarith

/-- **Difference-quotient product rule in `W^{1,4} × W^{1,4} → W^{1,2}`.** Let `E` be a
normed additive commutative group with Borel `σ`-algebra and a locally finite,
inner-regular-by-compacts, right-translation-invariant measure `μ`. If `f₁, f₂, df₁, df₂ ∈ L⁴(μ)`
lie in `L²(μ)`, `hprod = f₁ * f₂` and `hsum = df₁ * f₂ + f₁ * df₂` almost everywhere, and the
scaled difference quotients `c k • (μ.translateLp 2 (v k) fᵢ - fᵢ)` converge to `dfᵢ` in `L²(μ)`
along `l` (as `v k → 0`) while remaining eventually bounded in `L⁴(μ)`, then the difference
quotients of `hprod` converge to `hsum` in `L²(μ)`. -/
theorem tendsto_diffQuot_mul_memLp_four
    {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddRightInvariant] [IsLocallyFiniteMeasure μ]
    [μ.InnerRegularCompactLTTop]
    {ι : Type*} {l : Filter ι} {v : ι → E} (hv : Tendsto v l (𝓝 0)) (c : ι → ℝ)
    {f₁ f₂ df₁ df₂ hprod hsum : Lp ℝ 2 μ} {C₁ C₂ : ℝ}
    (hf₁_4 : MemLp (f₁ : E → ℝ) 4 μ) (hf₂_4 : MemLp (f₂ : E → ℝ) 4 μ)
    (hdf₁_4 : MemLp (df₁ : E → ℝ) 4 μ) (hdf₂_4 : MemLp (df₂ : E → ℝ) 4 μ)
    (hprod_ae : (hprod : E → ℝ) =ᵐ[μ] fun x ↦ (f₁ : E → ℝ) x * (f₂ : E → ℝ) x)
    (hsum_ae : (hsum : E → ℝ) =ᵐ[μ] fun x ↦
      (df₁ : E → ℝ) x * (f₂ : E → ℝ) x + (f₁ : E → ℝ) x * (df₂ : E → ℝ) x)
    (hd₁ : Tendsto (fun k ↦ c k • (μ.translateLp 2 (v k) f₁ - f₁)) l (𝓝 df₁))
    (hd₂ : Tendsto (fun k ↦ c k • (μ.translateLp 2 (v k) f₂ - f₂)) l (𝓝 df₂))
    (hd₁_4 : ∀ᶠ k in l,
      MemLp ((c k • (μ.translateLp 2 (v k) f₁ - f₁) : Lp ℝ 2 μ) : E → ℝ) 4 μ ∧
        (eLpNorm ((c k • (μ.translateLp 2 (v k) f₁ - f₁) : Lp ℝ 2 μ) : E → ℝ) 4 μ).toReal ≤ C₁)
    (hd₂_4 : ∀ᶠ k in l,
      MemLp ((c k • (μ.translateLp 2 (v k) f₂ - f₂) : Lp ℝ 2 μ) : E → ℝ) 4 μ ∧
        (eLpNorm ((c k • (μ.translateLp 2 (v k) f₂ - f₂) : Lp ℝ 2 μ) : E → ℝ) 4 μ).toReal ≤ C₂) :
    Tendsto (fun k ↦ c k • (μ.translateLp 2 (v k) hprod - hprod)) l (𝓝 hsum) := by
  let _ : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  let D₁ : ι → Lp ℝ 2 μ := fun k ↦ c k • (μ.translateLp 2 (v k) f₁ - f₁)
  let D₂ : ι → Lp ℝ 2 μ := fun k ↦ c k • (μ.translateLp 2 (v k) f₂ - f₂)
  let Dp : ι → Lp ℝ 2 μ := fun k ↦ c k • (μ.translateLp 2 (v k) hprod - hprod)
  let A : ι → E → ℝ := fun k x ↦ ((D₁ k : E → ℝ) x - (df₁ : E → ℝ) x) * (f₂ : E → ℝ) x
  let B : ι → E → ℝ := fun k x ↦ (D₁ k : E → ℝ) x * ((f₂ : E → ℝ) (x + v k) - (f₂ : E → ℝ) x)
  let C : ι → E → ℝ := fun k x ↦ ((D₂ k : E → ℝ) x - (df₂ : E → ℝ) x) * (f₁ : E → ℝ) x
  have hdecomp : ∀ k : ι,
      ((Dp k - hsum : Lp ℝ 2 μ) : E → ℝ) =ᵐ[μ] fun x ↦ A k x + B k x + C k x := by
    intro k
    have hshift_prod : (fun x ↦ (hprod : E → ℝ) (x + v k)) =ᵐ[μ]
        fun x ↦ (f₁ : E → ℝ) (x + v k) * (f₂ : E → ℝ) (x + v k) :=
      (measurePreserving_add_right μ (v k)).quasiMeasurePreserving.ae_eq_comp hprod_ae
    filter_upwards [Lp.coeFn_sub (Dp k) hsum,
      Lp.coeFn_smul (c k) (μ.translateLp 2 (v k) hprod - hprod),
      Lp.coeFn_sub (μ.translateLp 2 (v k) hprod) hprod,
      μ.coeFn_translateLp (p := 2) (v k) hprod,
      Lp.coeFn_smul (c k) (μ.translateLp 2 (v k) f₁ - f₁),
      Lp.coeFn_sub (μ.translateLp 2 (v k) f₁) f₁,
      μ.coeFn_translateLp (p := 2) (v k) f₁,
      Lp.coeFn_smul (c k) (μ.translateLp 2 (v k) f₂ - f₂),
      Lp.coeFn_sub (μ.translateLp 2 (v k) f₂) f₂,
      μ.coeFn_translateLp (p := 2) (v k) f₂,
      hprod_ae, hsum_ae, hshift_prod] with x
      hsub_p hsmul_p hsub_tr_p htr_p
      hsmul_1 hsub_tr_1 htr_1
      hsmul_2 hsub_tr_2 htr_2
      hp hs hsp
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply] at *
    have hD₁x : (D₁ k : E → ℝ) x = c k * ((f₁ : E → ℝ) (x + v k) - (f₁ : E → ℝ) x) := by
      rw [hsmul_1, hsub_tr_1, htr_1]
    have hD₂x : (D₂ k : E → ℝ) x = c k * ((f₂ : E → ℝ) (x + v k) - (f₂ : E → ℝ) x) := by
      rw [hsmul_2, hsub_tr_2, htr_2]
    have hDpx : (Dp k : E → ℝ) x =
        c k * ((f₁ : E → ℝ) (x + v k) * (f₂ : E → ℝ) (x + v k) -
          (f₁ : E → ℝ) x * (f₂ : E → ℝ) x) := by
      rw [hsmul_p, hsub_tr_p, htr_p, hsp, hp]
    rw [hsub_p, hDpx, hs]
    simp only [A, B, C, hD₁x, hD₂x]
    ring
  have hD₁_diff_ev : ∀ᶠ k in l,
      MemLp (fun x ↦ (D₁ k : E → ℝ) x - (df₁ : E → ℝ) x) 2 μ ∧
      MemLp (fun x ↦ (D₁ k : E → ℝ) x - (df₁ : E → ℝ) x) 4 μ ∧
      (eLpNorm (fun x ↦ (D₁ k : E → ℝ) x - (df₁ : E → ℝ) x) 4 μ).toReal ≤
        C₁ + (eLpNorm (df₁ : E → ℝ) 4 μ).toReal := by
    filter_upwards [hd₁_4] with k ⟨hk4, hkC₁⟩
    refine ⟨(Lp.memLp (D₁ k - df₁)).ae_eq (Lp.coeFn_sub (D₁ k) df₁), hk4.sub hdf₁_4, ?_⟩
    have htri : eLpNorm (fun x ↦ (D₁ k : E → ℝ) x - (df₁ : E → ℝ) x) 4 μ ≤
        eLpNorm (D₁ k : E → ℝ) 4 μ + eLpNorm (df₁ : E → ℝ) 4 μ :=
      eLpNorm_sub_le (by norm_num)
    have hne : eLpNorm (D₁ k : E → ℝ) 4 μ + eLpNorm (df₁ : E → ℝ) 4 μ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hk4.eLpNorm_ne_top, hdf₁_4.eLpNorm_ne_top⟩
    have hreal : (eLpNorm (fun x ↦ (D₁ k : E → ℝ) x - (df₁ : E → ℝ) x) 4 μ).toReal ≤
        (eLpNorm (D₁ k : E → ℝ) 4 μ).toReal + (eLpNorm (df₁ : E → ℝ) 4 μ).toReal :=
      (ENNReal.toReal_mono hne htri).trans_eq
        (ENNReal.toReal_add hk4.eLpNorm_ne_top hdf₁_4.eLpNorm_ne_top)
    linarith
  have hD₂_diff_ev : ∀ᶠ k in l,
      MemLp (fun x ↦ (D₂ k : E → ℝ) x - (df₂ : E → ℝ) x) 2 μ ∧
      MemLp (fun x ↦ (D₂ k : E → ℝ) x - (df₂ : E → ℝ) x) 4 μ ∧
      (eLpNorm (fun x ↦ (D₂ k : E → ℝ) x - (df₂ : E → ℝ) x) 4 μ).toReal ≤
        C₂ + (eLpNorm (df₂ : E → ℝ) 4 μ).toReal := by
    filter_upwards [hd₂_4] with k ⟨hk4, hkC₂⟩
    refine ⟨(Lp.memLp (D₂ k - df₂)).ae_eq (Lp.coeFn_sub (D₂ k) df₂), hk4.sub hdf₂_4, ?_⟩
    have htri : eLpNorm (fun x ↦ (D₂ k : E → ℝ) x - (df₂ : E → ℝ) x) 4 μ ≤
        eLpNorm (D₂ k : E → ℝ) 4 μ + eLpNorm (df₂ : E → ℝ) 4 μ :=
      eLpNorm_sub_le (by norm_num)
    have hne : eLpNorm (D₂ k : E → ℝ) 4 μ + eLpNorm (df₂ : E → ℝ) 4 μ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hk4.eLpNorm_ne_top, hdf₂_4.eLpNorm_ne_top⟩
    have hreal : (eLpNorm (fun x ↦ (D₂ k : E → ℝ) x - (df₂ : E → ℝ) x) 4 μ).toReal ≤
        (eLpNorm (D₂ k : E → ℝ) 4 μ).toReal + (eLpNorm (df₂ : E → ℝ) 4 μ).toReal :=
      (ENNReal.toReal_mono hne htri).trans_eq
        (ENNReal.toReal_add hk4.eLpNorm_ne_top hdf₂_4.eLpNorm_ne_top)
    linarith
  have hD₁_two : Tendsto
      (fun k ↦ (eLpNorm (fun x ↦ (D₁ k : E → ℝ) x - (df₁ : E → ℝ) x) 2 μ).toReal) l (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ ‖D₁ k - df₁‖) l (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hd₁
    refine hlim.congr fun k ↦ ?_
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub (D₁ k) df₁))
  have hD₂_two : Tendsto
      (fun k ↦ (eLpNorm (fun x ↦ (D₂ k : E → ℝ) x - (df₂ : E → ℝ) x) 2 μ).toReal) l (𝓝 0) := by
    have hlim : Tendsto (fun k ↦ ‖D₂ k - df₂‖) l (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp hd₂
    refine hlim.congr fun k ↦ ?_
    rw [Lp.norm_def]
    exact congrArg ENNReal.toReal (eLpNorm_congr_ae (Lp.coeFn_sub (D₂ k) df₂))
  have hA_tend : Tendsto (fun k ↦ (eLpNorm (A k) 2 μ).toReal) l (𝓝 0) :=
    tendsto_eLpNorm_mul_two_zero_of_tendsto_two_of_le_four hf₂_4 hD₁_diff_ev hD₁_two
  have hC_tend : Tendsto (fun k ↦ (eLpNorm (C k) 2 μ).toReal) l (𝓝 0) :=
    tendsto_eLpNorm_mul_two_zero_of_tendsto_two_of_le_four hf₁_4 hD₂_diff_ev hD₂_two
  have hf₂_shift_mem : ∀ k : ι,
      MemLp (fun x ↦ (f₂ : E → ℝ) (x + v k) - (f₂ : E → ℝ) x) 4 μ := by
    intro k
    have htr : MemLp (fun x ↦ (f₂ : E → ℝ) (x + v k)) 4 μ :=
      hf₂_4.comp_measurePreserving (measurePreserving_add_right μ (v k))
    exact htr.sub hf₂_4
  have hf₂_shift_tend :
      Tendsto (fun k ↦ (eLpNorm (fun x ↦ (f₂ : E → ℝ) (x + v k) - (f₂ : E → ℝ) x) 4 μ).toReal)
        l (𝓝 0) := by
    let g₂ : Lp ℝ 4 μ := hf₂_4.toLp (f₂ : E → ℝ)
    have hcont : Continuous (fun h : E ↦ μ.translateLp 4 h g₂) :=
      Measure.continuous_translateLp (by norm_num) g₂
    have hlim : Tendsto (fun k ↦ ‖μ.translateLp 4 (v k) g₂ - g₂‖) l (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ μ.translateLp 4 (v k) g₂) l (𝓝 g₂) := by
        simpa [Function.comp_def, Measure.translateLp_zero] using (hcont.tendsto 0).comp hv
      exact tendsto_iff_norm_sub_tendsto_zero.mp h0
    refine hlim.congr fun k ↦ ?_
    rw [Lp.norm_def]
    refine congrArg ENNReal.toReal (eLpNorm_congr_ae ?_)
    have h1 : (fun x ↦ (f₂ : E → ℝ) (x + v k)) =ᵐ[μ] fun x ↦ (g₂ : E → ℝ) (x + v k) :=
      (measurePreserving_add_right μ (v k)).quasiMeasurePreserving.ae_eq_comp
        hf₂_4.coeFn_toLp.symm
    filter_upwards [Lp.coeFn_sub (μ.translateLp 4 (v k) g₂) g₂,
      μ.coeFn_translateLp (p := 4) (v k) g₂, h1, hf₂_4.coeFn_toLp] with x hs htr hx1 hx2
    simp only [Pi.sub_apply, Function.comp_apply] at *
    rw [hs, htr, hx1, hx2]
  have hB_tend : Tendsto (fun k ↦ (eLpNorm (B k) 2 μ).toReal) l (𝓝 0) := by
    have hbd : ∀ᶠ k in l, 0 ≤ (eLpNorm (B k) 2 μ).toReal ∧
        (eLpNorm (B k) 2 μ).toReal ≤
          max C₁ 0 *
            (eLpNorm (fun x ↦ (f₂ : E → ℝ) (x + v k) - (f₂ : E → ℝ) x) 4 μ).toReal := by
      filter_upwards [hd₁_4] with k ⟨hk4, hkC₁⟩
      have hmul := memLp_mul_two_of_memLp_four hk4 (hf₂_shift_mem k)
      refine ⟨ENNReal.toReal_nonneg, hmul.2.trans ?_⟩
      exact mul_le_mul_of_nonneg_right (hkC₁.trans (le_max_left C₁ 0)) ENNReal.toReal_nonneg
    have hmul_tend : Tendsto (fun k ↦ max C₁ 0 *
        (eLpNorm (fun x ↦ (f₂ : E → ℝ) (x + v k) - (f₂ : E → ℝ) x) 4 μ).toReal) l (𝓝 0) := by
      simpa [mul_zero] using hf₂_shift_tend.const_mul (max C₁ 0)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hmul_tend
      (hbd.mono fun k hk ↦ hk.1) (hbd.mono fun k hk ↦ hk.2)
  have hnorm_le : ∀ᶠ k in l, 0 ≤ ‖Dp k - hsum‖ ∧
      ‖Dp k - hsum‖ ≤ (eLpNorm (A k) 2 μ).toReal + (eLpNorm (B k) 2 μ).toReal +
        (eLpNorm (C k) 2 μ).toReal := by
    filter_upwards [hd₁_4, hd₂_4] with k ⟨hk1_4, _⟩ ⟨hk2_4, _⟩
    have hAm : MemLp (A k) 2 μ := (memLp_mul_two_of_memLp_four (hk1_4.sub hdf₁_4) hf₂_4).1
    have hBm : MemLp (B k) 2 μ := (memLp_mul_two_of_memLp_four hk1_4 (hf₂_shift_mem k)).1
    have hCm : MemLp (C k) 2 μ := (memLp_mul_two_of_memLp_four (hk2_4.sub hdf₂_4) hf₁_4).1
    have he1 : eLpNorm ((Dp k - hsum : Lp ℝ 2 μ) : E → ℝ) 2 μ =
        eLpNorm (fun x ↦ A k x + B k x + C k x) 2 μ :=
      eLpNorm_congr_ae (hdecomp k)
    have he2 : eLpNorm (fun x ↦ A k x + B k x + C k x) 2 μ ≤
        eLpNorm (fun x ↦ A k x + B k x) 2 μ + eLpNorm (C k) 2 μ :=
      eLpNorm_add_le (by norm_num)
    have he3 : eLpNorm (fun x ↦ A k x + B k x) 2 μ ≤ eLpNorm (A k) 2 μ + eLpNorm (B k) 2 μ :=
      eLpNorm_add_le (by norm_num)
    have hsum_ne : eLpNorm (A k) 2 μ + eLpNorm (B k) 2 μ + eLpNorm (C k) 2 μ ≠ ⊤ :=
      ENNReal.add_ne_top.mpr
        ⟨ENNReal.add_ne_top.mpr ⟨hAm.eLpNorm_ne_top, hBm.eLpNorm_ne_top⟩, hCm.eLpNorm_ne_top⟩
    refine ⟨norm_nonneg _, ?_⟩
    rw [Lp.norm_def, he1]
    have hr := ENNReal.toReal_mono hsum_ne (he2.trans (add_le_add_left he3 _))
    rwa [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hAm.eLpNorm_ne_top, hBm.eLpNorm_ne_top⟩)
      hCm.eLpNorm_ne_top, ENNReal.toReal_add hAm.eLpNorm_ne_top hBm.eLpNorm_ne_top] at hr
  have hsum_tend : Tendsto (fun k ↦ (eLpNorm (A k) 2 μ).toReal + (eLpNorm (B k) 2 μ).toReal +
      (eLpNorm (C k) 2 μ).toReal) l (𝓝 0) := by
    simpa using (hA_tend.add hB_tend).add hC_tend
  exact tendsto_iff_norm_sub_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_tend
      (hnorm_le.mono fun k hk ↦ hk.1) (hnorm_le.mono fun k hk ↦ hk.2))

end DiffQuotProduct

section Witness

private lemma memLp_const_mul_exp_neg_mul_sq (c a : ℝ) (ha : 0 < a) (p : ℝ≥0∞)
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    MemLp (fun x : ℝ ↦ c * Real.exp (-a * x ^ 2)) p volume := by
  have hc : Continuous (fun x : ℝ ↦ c * Real.exp (-a * x ^ 2)) := by fun_prop
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ c * Real.exp (-a * x ^ 2)) volume :=
    hc.aestronglyMeasurable
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top hm]
  have hint : Integrable (fun x : ℝ ↦ |c| ^ p.toReal * Real.exp (-(p.toReal * a) * x ^ 2))
      volume :=
    (integrable_exp_neg_mul_sq (mul_pos hp_pos ha)).const_mul _
  have heq : (fun x : ℝ ↦ ‖c * Real.exp (-a * x ^ 2)‖ₑ ^ p.toReal) =
      fun x : ℝ ↦ ENNReal.ofReal (|c| ^ p.toReal * Real.exp (-(p.toReal * a) * x ^ 2)) := by
    ext x
    have hnn : 0 ≤ |c| * Real.exp (-a * x ^ 2) := mul_nonneg (abs_nonneg c) (Real.exp_pos _).le
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      ENNReal.ofReal_rpow_of_nonneg hnn hp_pos.le,
      Real.mul_rpow (abs_nonneg c) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2; ring_nf
  rw [heq]
  exact hint.lintegral_lt_top

private lemma memLp_linear_mul_exp_neg_mul_sq (c a : ℝ) (ha : 0 < a) (p : ℝ≥0∞)
    (hp0 : p ≠ 0) (hp_top : p ≠ ∞) :
    MemLp (fun x : ℝ ↦ c * x * Real.exp (-a * x ^ 2)) p volume := by
  have hc : Continuous (fun x : ℝ ↦ c * x * Real.exp (-a * x ^ 2)) := by fun_prop
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ c * x * Real.exp (-a * x ^ 2)) volume :=
    hc.aestronglyMeasurable
  let C : ℝ := |c| * (Real.sqrt a)⁻¹ * Real.exp (1 / 2)
  refine (memLp_const_mul_exp_neg_mul_sq C (a / 2) (half_pos ha) p hp0 hp_top).mono' hm
    (Eventually.of_forall fun x ↦ ?_)
  have hsq : Real.sqrt a * |x| ≤ a * x ^ 2 / 2 + 1 / 2 := by
    have h0 : 0 ≤ (Real.sqrt a * |x| - 1) ^ 2 := sq_nonneg _
    have hsq_a : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    nlinarith [sq_abs x]
  have hexp : Real.sqrt a * |x| ≤ Real.exp (a * x ^ 2 / 2 + 1 / 2) := by
    have h1 := Real.add_one_le_exp (a * x ^ 2 / 2 + 1 / 2)
    linarith
  have hx_bound : |x| ≤ (Real.sqrt a)⁻¹ * Real.exp (1 / 2) * Real.exp (a * x ^ 2 / 2) := by
    have hrt : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
    calc |x| = (Real.sqrt a)⁻¹ * (Real.sqrt a * |x|) := by field_simp [hrt.ne']
      _ ≤ (Real.sqrt a)⁻¹ * Real.exp (a * x ^ 2 / 2 + 1 / 2) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
      _ = (Real.sqrt a)⁻¹ * Real.exp (1 / 2) * Real.exp (a * x ^ 2 / 2) := by
        rw [Real.exp_add]; ring
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc |c| * |x| * Real.exp (-a * x ^ 2)
      ≤ |c| * ((Real.sqrt a)⁻¹ * Real.exp (1 / 2) * Real.exp (a * x ^ 2 / 2)) *
          Real.exp (-a * x ^ 2) := by
        gcongr
    _ = C * Real.exp (-(a / 2) * x ^ 2) := by
        rw [mul_assoc, mul_assoc, mul_assoc, ← Real.exp_add]
        simp only [C]
        ring_nf

private lemma hasDerivAt_exp_neg_mul_sq (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) ((-2 * a) * x * Real.exp (-a * x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ -a * t ^ 2) (-2 * a * x) x := by
    convert (hasDerivAt_pow 2 x).const_mul (-a) using 1
    ring
  convert h1.exp using 1
  ring

private lemma gaussian_diffQuot_bound (a : ℝ) (ha : 0 < a) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (k : ℕ) (x : ℝ),
      |((k : ℝ) + 1) * (Real.exp (-a * (x + ((k : ℝ) + 1)⁻¹) ^ 2) - Real.exp (-a * x ^ 2))| ≤
        B * Real.exp (-(a / 4) * x ^ 2) := by
  let B₀ : ℝ := 2 * a * Real.exp a * ((Real.sqrt (a / 2))⁻¹ * Real.exp (1 / 2) + 1)
  refine ⟨B₀, by positivity, fun k x ↦ ?_⟩
  let h : ℝ := ((k : ℝ) + 1)⁻¹
  have hh0 : 0 < h := by positivity
  have hh1 : h ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hc : Continuous (fun t : ℝ ↦ Real.exp (-a * t ^ 2)) := by fun_prop
  have hderiv : ∀ t ∈ Set.Ioo x (x + h),
      HasDerivAt (fun s : ℝ ↦ Real.exp (-a * s ^ 2)) ((-2 * a) * t * Real.exp (-a * t ^ 2)) t :=
    fun t _ ↦ hasDerivAt_exp_neg_mul_sq a t
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t ↦ Real.exp (-a * t ^ 2))
    (fun t ↦ (-2 * a) * t * Real.exp (-a * t ^ 2)) (by linarith) hc.continuousOn hderiv
  have hinv_eq : ((k : ℝ) + 1) = h⁻¹ := by simp [h]
  have hdiff_eq : ((k : ℝ) + 1) * (Real.exp (-a * (x + h) ^ 2) - Real.exp (-a * x ^ 2)) =
      (-2 * a) * ξ * Real.exp (-a * ξ ^ 2) := by
    rw [hinv_eq, ← div_eq_inv_mul]
    rw [show x + h - x = h by ring] at hslope
    rw [hslope]
  have h2a : |-2 * a| = 2 * a := by
    rw [abs_mul, abs_neg, abs_two, abs_of_pos ha]
  rw [hdiff_eq, abs_mul, abs_mul, h2a, abs_of_pos (Real.exp_pos _)]
  have hξ_abs : |ξ| ≤ |x| + 1 := by
    have h1 : x < ξ := hξ.1
    have h2 : ξ < x + h := hξ.2
    rw [abs_le]
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  have hξ_sq : x ^ 2 / 2 - 1 ≤ ξ ^ 2 := by
    have hd1 : 0 ≤ ξ - x := by linarith [hξ.1]
    have hd2 : ξ - x ≤ 1 := by linarith [hξ.2]
    have hdsq : (ξ - x) ^ 2 ≤ 1 := by nlinarith
    have hnonneg : 0 ≤ (x + 2 * (ξ - x)) ^ 2 := sq_nonneg _
    nlinarith
  have hexp_ξ : Real.exp (-a * ξ ^ 2) ≤ Real.exp a * Real.exp (-(a / 2) * x ^ 2) := by
    have hle : -a * ξ ^ 2 ≤ a + -(a / 2) * x ^ 2 := by nlinarith
    calc Real.exp (-a * ξ ^ 2) ≤ Real.exp (a + -(a / 2) * x ^ 2) := Real.exp_le_exp.mpr hle
      _ = Real.exp a * Real.exp (-(a / 2) * x ^ 2) := Real.exp_add _ _
  have hx_exp : |x| + 1 ≤
      ((Real.sqrt (a / 2))⁻¹ * Real.exp (1 / 2) + 1) * Real.exp ((a / 4) * x ^ 2) := by
    have h0 : 0 ≤ (Real.sqrt (a / 2) * |x| - 1) ^ 2 := sq_nonneg _
    have hsq_rt : Real.sqrt (a / 2) ^ 2 = a / 2 := Real.sq_sqrt (half_pos ha).le
    have hlin : Real.sqrt (a / 2) * |x| ≤ a / 4 * x ^ 2 + 1 / 2 := by nlinarith [sq_abs x]
    have hexp1 : Real.sqrt (a / 2) * |x| ≤ Real.exp (a / 4 * x ^ 2 + 1 / 2) :=
      hlin.trans (by linarith [Real.add_one_le_exp (a / 4 * x ^ 2 + 1 / 2)])
    have hrt : 0 < Real.sqrt (a / 2) := Real.sqrt_pos.mpr (half_pos ha)
    have hx1 : |x| ≤ (Real.sqrt (a / 2))⁻¹ * Real.exp (1 / 2) * Real.exp (a / 4 * x ^ 2) := by
      calc |x| = (Real.sqrt (a / 2))⁻¹ * (Real.sqrt (a / 2) * |x|) := by field_simp [hrt.ne']
        _ ≤ (Real.sqrt (a / 2))⁻¹ * Real.exp (a / 4 * x ^ 2 + 1 / 2) :=
          mul_le_mul_of_nonneg_left hexp1 (by positivity)
        _ = (Real.sqrt (a / 2))⁻¹ * Real.exp (1 / 2) * Real.exp (a / 4 * x ^ 2) := by
          rw [Real.exp_add]; ring
    have h1_le : (1 : ℝ) ≤ Real.exp (a / 4 * x ^ 2) := by
      rw [Real.one_le_exp_iff]; positivity
    nlinarith [hx1, h1_le]
  calc 2 * a * |ξ| * Real.exp (-a * ξ ^ 2)
      ≤ 2 * a * (|x| + 1) * (Real.exp a * Real.exp (-(a / 2) * x ^ 2)) := by
        gcongr
    _ ≤ 2 * a * (((Real.sqrt (a / 2))⁻¹ * Real.exp (1 / 2) + 1) * Real.exp ((a / 4) * x ^ 2)) *
          (Real.exp a * Real.exp (-(a / 2) * x ^ 2)) := by
        gcongr
    _ = B₀ * Real.exp (-(a / 4) * x ^ 2) := by
        have hmul_exp : Real.exp (a / 4 * x ^ 2) * Real.exp (-(a / 2) * x ^ 2) =
            Real.exp (-(a / 4) * x ^ 2) := by
          rw [← Real.exp_add]; congr 1; ring
        calc 2 * a * (((Real.sqrt (a / 2))⁻¹ * Real.exp (1 / 2) + 1) *
                Real.exp (a / 4 * x ^ 2)) * (Real.exp a * Real.exp (-(a / 2) * x ^ 2))
            = B₀ * (Real.exp (a / 4 * x ^ 2) * Real.exp (-(a / 2) * x ^ 2)) := by
              simp only [B₀]; ring
          _ = B₀ * Real.exp (-(a / 4) * x ^ 2) := by rw [hmul_exp]

private lemma gaussian_diffQuot_tendsto (a : ℝ) (ha : 0 < a) :
    let f_a : Lp ℝ 2 (volume : Measure ℝ) :=
      (memLp_const_mul_exp_neg_mul_sq 1 a ha 2 (by norm_num) (by norm_num)).toLp
        (fun x ↦ 1 * Real.exp (-a * x ^ 2))
    let df_a : Lp ℝ 2 (volume : Measure ℝ) :=
      (memLp_linear_mul_exp_neg_mul_sq (-2 * a) a ha 2 (by norm_num) (by norm_num)).toLp
        (fun x ↦ (-2 * a) * x * Real.exp (-a * x ^ 2))
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) •
        ((volume : Measure ℝ).translateLp 2 (((k : ℝ) + 1)⁻¹) f_a - f_a)) atTop (𝓝 df_a) ∧
      ∃ C : ℝ, ∀ k : ℕ,
        MemLp ((((k : ℝ) + 1) •
          ((volume : Measure ℝ).translateLp 2 (((k : ℝ) + 1)⁻¹) f_a - f_a) :
            Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) 4 volume ∧
        (eLpNorm ((((k : ℝ) + 1) •
          ((volume : Measure ℝ).translateLp 2 (((k : ℝ) + 1)⁻¹) f_a - f_a) :
            Lp ℝ 2 (volume : Measure ℝ)) : ℝ → ℝ) 4 volume).toReal ≤ C := by
  intro f_a df_a
  obtain ⟨B, hB0, hB⟩ := gaussian_diffQuot_bound a ha
  have hdom4 : MemLp (fun x : ℝ ↦ B * Real.exp (-(a / 4) * x ^ 2)) 4 volume :=
    memLp_const_mul_exp_neg_mul_sq B (a / 4) (by linarith) 4 (by norm_num) (by norm_num)
  have hdom2 : MemLp (fun x : ℝ ↦ B * Real.exp (-(a / 4) * x ^ 2)) 2 volume :=
    memLp_const_mul_exp_neg_mul_sq B (a / 4) (by linarith) 2 (by norm_num) (by norm_num)
  let D : ℕ → Lp ℝ 2 (volume : Measure ℝ) := fun k ↦
    ((k : ℝ) + 1) • ((volume : Measure ℝ).translateLp 2 (((k : ℝ) + 1)⁻¹) f_a - f_a)
  have hD_ae : ∀ k : ℕ, (D k : ℝ → ℝ) =ᵐ[volume] fun x ↦
      ((k : ℝ) + 1) * (Real.exp (-a * (x + ((k : ℝ) + 1)⁻¹) ^ 2) - Real.exp (-a * x ^ 2)) := by
    intro k
    have hf_ae := (memLp_const_mul_exp_neg_mul_sq 1 a ha 2 (by norm_num) (by norm_num)).coeFn_toLp
    have htr_ae : (fun x ↦ (f_a : ℝ → ℝ) (x + ((k : ℝ) + 1)⁻¹)) =ᵐ[volume]
        fun x ↦ 1 * Real.exp (-a * (x + ((k : ℝ) + 1)⁻¹) ^ 2) :=
      (measurePreserving_add_right volume (((k : ℝ) + 1)⁻¹)).quasiMeasurePreserving.ae_eq_comp
        hf_ae
    filter_upwards [Lp.coeFn_smul ((k : ℝ) + 1)
      ((volume : Measure ℝ).translateLp 2 (((k : ℝ) + 1)⁻¹) f_a - f_a),
      Lp.coeFn_sub ((volume : Measure ℝ).translateLp 2 (((k : ℝ) + 1)⁻¹) f_a) f_a,
      (volume : Measure ℝ).coeFn_translateLp (p := 2) (((k : ℝ) + 1)⁻¹) f_a,
      htr_ae, hf_ae] with x h1 h2 h3 h4 h5
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Function.comp_apply] at h1 h2 h3 h4 h5
    rw [h1, h2, h3, h4, h5]
    ring
  have h4_bound : ∀ k : ℕ, MemLp (D k : ℝ → ℝ) 4 volume ∧
      (eLpNorm (D k : ℝ → ℝ) 4 volume).toReal ≤
        (eLpNorm (fun x : ℝ ↦ B * Real.exp (-(a / 4) * x ^ 2)) 4 volume).toReal := by
    intro k
    have hm : MemLp (D k : ℝ → ℝ) 4 volume := by
      refine hdom4.mono' (Lp.aestronglyMeasurable (D k)) ?_
      filter_upwards [hD_ae k] with x hx
      rw [Real.norm_eq_abs, hx]
      exact hB k x
    refine ⟨hm, ?_⟩
    have he : eLpNorm (D k : ℝ → ℝ) 4 volume ≤
        eLpNorm (fun x : ℝ ↦ B * Real.exp (-(a / 4) * x ^ 2)) 4 volume := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable (D k)) ?_
      filter_upwards [hD_ae k] with x hx
      rw [Real.norm_eq_abs, Real.norm_eq_abs, hx,
        abs_of_nonneg (mul_nonneg hB0 (Real.exp_pos _).le)]
      exact hB k x
    exact ENNReal.toReal_mono hdom4.eLpNorm_ne_top he
  have h2_tend : Tendsto (fun k : ℕ ↦ D k) atTop (𝓝 df_a) := by
    have hsq_tend : Tendsto (fun k : ℕ ↦ ∫ x : ℝ, ‖(D k : ℝ → ℝ) x - (df_a : ℝ → ℝ) x‖ ^ 2)
        atTop (𝓝 0) := by
      have hdom_sq : Integrable (fun x : ℝ ↦
          (B * Real.exp (-(a / 4) * x ^ 2) + |(-2 * a) * x * Real.exp (-a * x ^ 2)|) ^ 2)
          volume := by
        have hsum_mem : MemLp (fun x : ℝ ↦
            B * Real.exp (-(a / 4) * x ^ 2) + |(-2 * a) * x * Real.exp (-a * x ^ 2)|) 2 volume :=
          hdom2.add
            (memLp_linear_mul_exp_neg_mul_sq (-2 * a) a ha 2 (by norm_num) (by norm_num)).abs
        simpa using hsum_mem.integrable_norm_rpow (by norm_num) (by norm_num)
      have hdf_ae :=
        (memLp_linear_mul_exp_neg_mul_sq (-2 * a) a ha 2 (by norm_num) (by norm_num)).coeFn_toLp
      have h_int_eq : ∀ k : ℕ,
          ∫ x : ℝ, ‖(D k : ℝ → ℝ) x - (df_a : ℝ → ℝ) x‖ ^ 2 =
            ∫ x : ℝ, (((k : ℝ) + 1) *
              (Real.exp (-a * (x + ((k : ℝ) + 1)⁻¹) ^ 2) - Real.exp (-a * x ^ 2)) -
              (-2 * a) * x * Real.exp (-a * x ^ 2)) ^ 2 := by
        intro k
        refine integral_congr_ae ?_
        filter_upwards [hD_ae k, hdf_ae] with x h1 h2
        rw [h1, h2, Real.norm_eq_abs, sq_abs]
      simp_rw [h_int_eq]
      have h0 : Tendsto (fun k : ℕ ↦ ∫ x : ℝ, (((k : ℝ) + 1) *
            (Real.exp (-a * (x + ((k : ℝ) + 1)⁻¹) ^ 2) - Real.exp (-a * x ^ 2)) -
            (-2 * a) * x * Real.exp (-a * x ^ 2)) ^ 2)
          atTop (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
        refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦
            (B * Real.exp (-(a / 4) * x ^ 2) + |(-2 * a) * x * Real.exp (-a * x ^ 2)|) ^ 2)
          (fun k ↦ ?_) hdom_sq (fun k ↦ Eventually.of_forall fun x ↦ ?_)
          (Eventually.of_forall fun x ↦ ?_)
        · have hc : Continuous (fun x : ℝ ↦ (((k : ℝ) + 1) *
              (Real.exp (-a * (x + ((k : ℝ) + 1)⁻¹) ^ 2) - Real.exp (-a * x ^ 2)) -
              (-2 * a) * x * Real.exp (-a * x ^ 2)) ^ 2) := by fun_prop
          exact hc.aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_sq]
          have hsub_le : |((k : ℝ) + 1) *
              (Real.exp (-a * (x + ((k : ℝ) + 1)⁻¹) ^ 2) - Real.exp (-a * x ^ 2)) -
              (-2 * a) * x * Real.exp (-a * x ^ 2)| ≤
              B * Real.exp (-(a / 4) * x ^ 2) + |(-2 * a) * x * Real.exp (-a * x ^ 2)| := by
            have := abs_sub (((k : ℝ) + 1) *
              (Real.exp (-a * (x + ((k : ℝ) + 1)⁻¹) ^ 2) - Real.exp (-a * x ^ 2)))
              ((-2 * a) * x * Real.exp (-a * x ^ 2))
            linarith [hB k x]
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hsub_le 2
        · have hderiv := (hasDerivAt_exp_neg_mul_sq a x).tendsto_slope_zero_right
          have hinv_nat : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
          have hinv_t : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝[>] 0) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hinv_nat
              (Eventually.of_forall fun k ↦ by simp only [Set.mem_Ioi]; positivity)
          have hslope_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) *
              (Real.exp (-a * (x + ((k : ℝ) + 1)⁻¹) ^ 2) - Real.exp (-a * x ^ 2)))
              atTop (𝓝 ((-2 * a) * x * Real.exp (-a * x ^ 2))) := by
            refine (hderiv.comp hinv_t).congr fun k ↦ ?_
            simp [smul_eq_mul]
          have hsub_lim := hslope_lim.sub_const ((-2 * a) * x * Real.exp (-a * x ^ 2))
          rw [sub_self] at hsub_lim
          simpa using hsub_lim.pow 2
      simpa using h0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm_eq : ∀ k : ℕ, ‖D k - df_a‖ =
        Real.sqrt (∫ x : ℝ, ‖(D k : ℝ → ℝ) x - (df_a : ℝ → ℝ) x‖ ^ 2) := by
      intro k
      have hmem := Lp.memLp (D k - df_a)
      have h := hmem.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
      have hto := congrArg ENNReal.toReal h
      have hint_nn : 0 ≤ ∫ x : ℝ, ‖(D k - df_a : Lp ℝ 2 (volume : Measure ℝ)) x‖ ^ (2 : ℝ) :=
        integral_nonneg fun _ ↦ by positivity
      simp only [ENNReal.toReal_ofNat] at hto
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hint_nn _)] at hto
      have hnorm : ‖D k - df_a‖ =
          (∫ x : ℝ, ‖(D k - df_a : Lp ℝ 2 (volume : Measure ℝ)) x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        simpa [Lp.norm_def, one_div] using hto
      have hsq : ‖D k - df_a‖ ^ 2 =
          ∫ x : ℝ, ‖(D k - df_a : Lp ℝ 2 (volume : Measure ℝ)) x‖ ^ 2 := by
        rw [hnorm, ← Real.rpow_two, ← Real.rpow_mul hint_nn]
        norm_num
      have hcongr : ∫ x : ℝ, ‖(D k - df_a : Lp ℝ 2 (volume : Measure ℝ)) x‖ ^ 2 =
          ∫ x : ℝ, ‖(D k : ℝ → ℝ) x - (df_a : ℝ → ℝ) x‖ ^ 2 := by
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (D k) df_a] with x hx
        simp only [Pi.sub_apply] at hx
        rw [hx]
      rw [← hcongr, ← hsq, Real.sqrt_sq (norm_nonneg _)]
    simp_rw [hnorm_eq]
    simpa using hsq_tend.sqrt
  exact ⟨h2_tend, _, h4_bound⟩

/-- Unconditional non-vacuity witness on `(ℝ, volume)` applying
`PaperLib.Sobolev.tendsto_diffQuot_mul_memLp_four` to `f₁(x) = exp (-x ^ 2)` and
`f₂(x) = exp (-2 * x ^ 2)` with `v k = (k + 1 : ℝ)⁻¹` and `c k = (k : ℝ) + 1`. -/
example :
    let hprod : Lp ℝ 2 (volume : Measure ℝ) :=
      (memLp_const_mul_exp_neg_mul_sq 1 3 (by norm_num) 2 (by norm_num) (by norm_num)).toLp
        (fun x ↦ 1 * Real.exp (-3 * x ^ 2))
    let hsum : Lp ℝ 2 (volume : Measure ℝ) :=
      (memLp_linear_mul_exp_neg_mul_sq (-6) 3 (by norm_num) 2 (by norm_num) (by norm_num)).toLp
        (fun x ↦ (-6) * x * Real.exp (-3 * x ^ 2))
    Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) •
      ((volume : Measure ℝ).translateLp 2 (((k : ℝ) + 1)⁻¹) hprod - hprod)) atTop (𝓝 hsum) := by
  intro hprod hsum
  let f₁ : Lp ℝ 2 (volume : Measure ℝ) :=
    (memLp_const_mul_exp_neg_mul_sq 1 1 one_pos 2 (by norm_num) (by norm_num)).toLp
      (fun x ↦ 1 * Real.exp (-1 * x ^ 2))
  let f₂ : Lp ℝ 2 (volume : Measure ℝ) :=
    (memLp_const_mul_exp_neg_mul_sq 1 2 (by norm_num) 2 (by norm_num) (by norm_num)).toLp
      (fun x ↦ 1 * Real.exp (-2 * x ^ 2))
  obtain ⟨hd₁, C₁, hd₁_4⟩ := gaussian_diffQuot_tendsto 1 one_pos
  obtain ⟨hd₂, C₂, hd₂_4⟩ := gaussian_diffQuot_tendsto 2 (by norm_num)
  have hf₁_4 : MemLp (f₁ : ℝ → ℝ) 4 volume :=
    (memLp_const_mul_exp_neg_mul_sq 1 1 one_pos 4 (by norm_num) (by norm_num)).ae_eq
      (memLp_const_mul_exp_neg_mul_sq 1 1 one_pos 2 (by norm_num) (by norm_num)).coeFn_toLp.symm
  have hf₂_4 : MemLp (f₂ : ℝ → ℝ) 4 volume :=
    (memLp_const_mul_exp_neg_mul_sq 1 2 (by norm_num) 4 (by norm_num) (by norm_num)).ae_eq
      (memLp_const_mul_exp_neg_mul_sq 1 2 (by norm_num) 2 (by norm_num)
        (by norm_num)).coeFn_toLp.symm
  have hdf₁_4 : MemLp
      ((memLp_linear_mul_exp_neg_mul_sq (-2 * 1) 1 one_pos 2 (by norm_num) (by norm_num)).toLp
        (fun x ↦ (-2 * 1) * x * Real.exp (-1 * x ^ 2)) : ℝ → ℝ) 4 volume :=
    (memLp_linear_mul_exp_neg_mul_sq (-2 * 1) 1 one_pos 4 (by norm_num) (by norm_num)).ae_eq
      (memLp_linear_mul_exp_neg_mul_sq (-2 * 1) 1 one_pos 2
        (by norm_num) (by norm_num)).coeFn_toLp.symm
  have hdf₂_4 : MemLp
      ((memLp_linear_mul_exp_neg_mul_sq (-2 * 2) 2 (by norm_num) 2 (by norm_num) (by norm_num)).toLp
        (fun x ↦ (-2 * 2) * x * Real.exp (-2 * x ^ 2)) : ℝ → ℝ) 4 volume :=
    (memLp_linear_mul_exp_neg_mul_sq (-2 * 2) 2 (by norm_num) 4 (by norm_num) (by norm_num)).ae_eq
      (memLp_linear_mul_exp_neg_mul_sq (-2 * 2) 2 (by norm_num) 2
        (by norm_num) (by norm_num)).coeFn_toLp.symm
  have hprod_ae : (hprod : ℝ → ℝ) =ᵐ[volume] fun x ↦ (f₁ : ℝ → ℝ) x * (f₂ : ℝ → ℝ) x := by
    filter_upwards [(memLp_const_mul_exp_neg_mul_sq 1 3 (by norm_num) 2
        (by norm_num) (by norm_num)).coeFn_toLp,
      (memLp_const_mul_exp_neg_mul_sq 1 1 one_pos 2 (by norm_num) (by norm_num)).coeFn_toLp,
      (memLp_const_mul_exp_neg_mul_sq 1 2 (by norm_num) 2 (by norm_num) (by norm_num)).coeFn_toLp]
      with x hp h1 h2
    rw [hp, h1, h2, one_mul, one_mul, one_mul, ← Real.exp_add]
    congr 1; ring
  have hsum_ae : (hsum : ℝ → ℝ) =ᵐ[volume] fun x ↦
      ((memLp_linear_mul_exp_neg_mul_sq (-2 * 1) 1 one_pos 2 (by norm_num) (by norm_num)).toLp
        (fun x ↦ (-2 * 1) * x * Real.exp (-1 * x ^ 2)) : ℝ → ℝ) x * (f₂ : ℝ → ℝ) x +
      (f₁ : ℝ → ℝ) x *
        ((memLp_linear_mul_exp_neg_mul_sq (-2 * 2) 2 (by norm_num) 2
          (by norm_num) (by norm_num)).toLp
          (fun x ↦ (-2 * 2) * x * Real.exp (-2 * x ^ 2)) : ℝ → ℝ) x := by
    filter_upwards [(memLp_linear_mul_exp_neg_mul_sq (-6) 3 (by norm_num) 2
        (by norm_num) (by norm_num)).coeFn_toLp,
      (memLp_linear_mul_exp_neg_mul_sq (-2 * 1) 1 one_pos 2
        (by norm_num) (by norm_num)).coeFn_toLp,
      (memLp_linear_mul_exp_neg_mul_sq (-2 * 2) 2 (by norm_num) 2
        (by norm_num) (by norm_num)).coeFn_toLp,
      (memLp_const_mul_exp_neg_mul_sq 1 1 one_pos 2 (by norm_num) (by norm_num)).coeFn_toLp,
      (memLp_const_mul_exp_neg_mul_sq 1 2 (by norm_num) 2 (by norm_num) (by norm_num)).coeFn_toLp]
      with x hs hd1 hd2 h1 h2
    rw [hs, hd1, hd2, h1, h2]
    have hexp : Real.exp (-1 * x ^ 2) * Real.exp (-2 * x ^ 2) = Real.exp (-3 * x ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (-6) * x * Real.exp (-3 * x ^ 2)
        = (-6) * x * (Real.exp (-1 * x ^ 2) * Real.exp (-2 * x ^ 2)) := by rw [hexp]
      _ = (-2 * 1 * x * Real.exp (-1 * x ^ 2)) * (1 * Real.exp (-2 * x ^ 2)) +
          (1 * Real.exp (-1 * x ^ 2)) * (-2 * 2 * x * Real.exp (-2 * x ^ 2)) := by ring
  have hv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  exact tendsto_diffQuot_mul_memLp_four hv (fun k : ℕ ↦ (k : ℝ) + 1)
    hf₁_4 hf₂_4 hdf₁_4 hdf₂_4 hprod_ae hsum_ae hd₁ hd₂
    (Eventually.of_forall hd₁_4) (Eventually.of_forall hd₂_4)

end Witness

end PaperLib.Sobolev
