/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.ExteriorCutoff
public import TauCeti.Analysis.Sobolev.W1p.Basic
public import TauCeti.Analysis.Sobolev.W1p.Restriction
public import TauCeti.Analysis.Sobolev.W1p.Translation
public import TauCeti.Analysis.Sobolev.W1p.Zero

import Mathlib.Analysis.Calculus.MeanValue
import PaperLib.Analysis.StokesOseenExterior.BoundaryFlattening
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Multiplication
import TauCeti.MeasureTheory.Function.Lp.Translation

/-!
# $W^{1, p}_0$ Smooth Approximation via Zero-Extension and $C^{1, 1}$ Boundary Flattening

This module establishes canonical real-valued $W^{1, p}$ translation continuity, indicator
zero-extension from $W^{1, q}_0$ approximants, and $C^{1, 1}$-boundary smooth compactly supported
approximation on open subdomains $\Omega \cap B \subseteq \mathbb{R}^3$ ($1 \le q < \infty$,
$1 \le p < \infty$), together with the 3D complex radial-cutoff corollary for exterior Stokes and
Oseen velocity fields:

1. **Whole-space translation continuity & $W^{1,p}_0$ test-function sequences**:
   `tendsto_W1p_translate_top` proves $h \mapsto \tau_h w$ is continuous at $0$ in
   $W^{1,p}(E)$ for any finite-dimensional real inner product space $E$ and
   $1 \le p < \infty$; `exists_test_seq_of_mem_w1p0Submodule` extracts
   $C_c^\infty(U; \mathbb{R})$ sequences from membership in `w1p0Submodule volume U p`.
2. **Global zero-extension from $W^{1,q}$ smooth approximants**:
   `hasWeakFDerivOn_top_indicator_of_W1q_approx` extends $(u, g) \in W^{1,q}(U)$
   approximated by $C_c^\infty(U; \mathbb{R})$ functions on a finite-measure open set
   $U \subseteq E$ ($1 \le q < \infty$) by zero to a genuine global weak derivative on $E$.
3. **$C^{1,1}$ boundary localization and $W^{1,p}_0(\Omega \cap B)$ membership**:
   `restrictL_mem_w1p0Submodule_of_vanishes_outside` covers $\overline{\Omega} \cap K_0$
   ($K_0 \subseteq B$ compact) by interior balls and $C^{1,1}$ boundary flattening balls,
   pushes boundary pieces strictly into $\Omega \cap B$ along inward-normal translations,
   and deduces membership in $W^{1,p}_0(\Omega \cap B)$ for every $1 \le p < \infty$.
4. **Canonical real-valued and complex radial-cutoff approximation theorems**:
   `exists_smoothCompact_W1p_approx_of_W1q_approx` upgrades $W^{1,q}$ smooth compactly supported
   approximation of a compactly supported-in-$B$ field $(u, g) \in W^{1,p}(\Omega \cap B)$ to
   $W^{1,p}(\Omega \cap B)$ smooth compactly supported approximation;
   `exists_smoothCompact_W12_approx_radialCutoff` deduces the complex 3D radial-cutoff corollary.
-/

noncomputable section

namespace PaperLib.Analysis.StokesOseenExterior

open Filter _root_.MeasureTheory Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace

section ZeroTraceW1pApprox

private lemma memLp_piLp_comp {α ι E : Type*} [MeasurableSpace α] [Fintype ι]
    [NormedAddCommGroup E] {μ : Measure α} {p : ℝ≥0∞} {f : α → PiLp 2 (fun _ : ι ↦ E)}
    (hf : MemLp f p μ) (i : ι) : MemLp (fun x ↦ f x i) p μ :=
  hf.mono ((PiLp.continuous_apply 2 (fun _ : ι ↦ E) i).comp_aestronglyMeasurable
    hf.aestronglyMeasurable) (ae_of_all _ fun x ↦ PiLp.norm_apply_le (f x) i)

private lemma piLp2_norm_le_sum {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    (x : PiLp 2 (fun _ : ι ↦ E)) : ‖x‖ ≤ ∑ i : ι, ‖x i‖ := by
  rw [PiLp.norm_eq_of_L2]
  refine Real.sqrt_le_iff.2 ⟨Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, ?_⟩
  have hsq : ∀ s : Finset ι,
      ∑ i ∈ s, ‖x i‖ ^ 2 ≤ (∑ i ∈ s, ‖x i‖) ^ 2 := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha]
        have hnn : 0 ≤ ∑ i ∈ s, ‖x i‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        have ha0 : 0 ≤ ‖x a‖ := norm_nonneg _
        nlinarith
  exact hsq Finset.univ

private lemma tendsto_finset_sum_zero {ι : Type*} (s : Finset ι) {f : ι → ℕ → ℝ}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 0) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : Tendsto (fun n ↦ f a n + ∑ i ∈ s, f i n) atTop (𝓝 (0 + 0)) :=
        (hf a (Finset.mem_insert_self a s)).add
          (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simpa only [Finset.sum_insert ha, add_zero] using h1

private lemma eLpNorm_sum_add_norm_le {α ι : Type*} [MeasurableSpace α] [Fintype ι]
    {μ : Measure α} {a b : ι → α → ℝ}
    (ha : ∀ i, AEStronglyMeasurable (a i) μ) (hb : ∀ i, AEStronglyMeasurable (b i) μ) :
    eLpNorm (fun x ↦ ∑ i : ι, (‖a i x‖ + ‖b i x‖)) 2 μ ≤
      ∑ i : ι, (eLpNorm (a i) 2 μ + eLpNorm (b i) 2 μ) := by
  have hsum : (fun x ↦ ∑ i : ι, (‖a i x‖ + ‖b i x‖)) =
      ∑ i : ι, (fun x ↦ ‖a i x‖ + ‖b i x‖) := by
    ext x; simp [Finset.sum_apply]
  rw [hsum]
  refine (eLpNorm_sum_le one_le_two).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  have hadd : (fun x ↦ ‖a i x‖ + ‖b i x‖) =
      (fun x ↦ ‖a i x‖) + (fun x ↦ ‖b i x‖) := rfl
  rw [hadd]
  have h := eLpNorm_add_le (f := fun x ↦ ‖a i x‖)
    (g := fun x ↦ ‖b i x‖) (p := 2) (μ := μ) one_le_two
  rw [eLpNorm_norm (a i) (ha i), eLpNorm_norm (b i) (hb i)] at h
  exact h

/-- On a finite measure space, `lpNorm (f n) q μ → 0` (`1 ≤ q`) implies
`∫ ‖f n‖ ∂μ → 0`. -/
private lemma tendsto_integral_norm_zero_of_lpNorm
    {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} [IsFiniteMeasure μ] {q : ℝ} (hq1 : 1 ≤ q)
    {f : ℕ → α → F} (hf : ∀ n, MemLp (f n) (ENNReal.ofReal q) μ)
    (hlim : Tendsto (fun n ↦ lpNorm (f n) (ENNReal.ofReal q) μ) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖f n x‖ ∂μ) atTop (𝓝 0) := by
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq1
  let C : ℝ := (μ Set.univ).toReal ^ (1 - q⁻¹)
  have hle : ∀ n, ∫ x, ‖f n x‖ ∂μ ≤
      C * lpNorm (f n) (ENNReal.ofReal q) μ := fun n ↦ by
    have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hq_ge1 (hf n).aestronglyMeasurable
    have hfin_q : eLpNorm (f n) (ENNReal.ofReal q) μ ≠ (∞ : ℝ≥0∞) :=
      (hf n).eLpNorm_lt_top.ne
    have hfin_u :
        μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / (ENNReal.ofReal q).toReal) ≠
          (∞ : ℝ≥0∞) :=
      ENNReal.rpow_ne_top_of_nonneg (by
        rw [ENNReal.toReal_one, ENNReal.toReal_ofReal (by linarith), div_one, one_div]
        have : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
        linarith) (measure_ne_top μ Set.univ)
    have hto := ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_q hfin_u) h1
    have hf1 : Integrable (f n) μ := (hf n).integrable hq_ge1
    rw [eLpNorm_one_eq_lintegral_eNorm (hf n).aestronglyMeasurable,
      ← ofReal_integral_norm_eq_lintegral_eNorm hf1,
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _),
      ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.toReal_one,
      ENNReal.toReal_ofReal (by linarith), div_one, one_div, mul_comm] at hto
    exact hto
  have htop : Tendsto (fun n ↦ C * lpNorm (f n) (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
    simpa [mul_zero] using hlim.const_mul C
  exact squeeze_zero (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle htop

/-- Whole-space translations converge continuously in `W^{1, p}(E)` for every `1 ≤ p < ∞`. -/
public theorem tendsto_W1p_translate_top
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞)) (w : W1p volume (⊤ : Opens E) p) :
    Tendsto (fun h : E ↦
      W1p.translate (Omega := ⊤) (V := ⊤) (mapsTo_univ (· + h) _) w) (𝓝 0) (𝓝 w) := by
  rw [W1p.tendsto_iff_value_gradient]
  have hval : MemLp (W1p.value w) p volume := by
    simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.value w)
  have hgrd : MemLp (W1p.gradient w) p volume := by
    simpa [Opens.coe_top, Measure.restrict_univ] using Lp.memLp (W1p.gradient w)
  have hp1 : (1 : ℝ≥0∞) ≤ p := Fact.out
  constructor
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have ht := hval.tendsto_eLpNorm_comp_add_sub hp1 hp
    simpa only [Opens.coe_top, Measure.restrict_univ] using ht.congr fun h ↦ by
      refine eLpNorm_congr_ae ?_
      have hae : W1p.value (W1p.translate (Omega := ⊤) (V := ⊤) (mapsTo_univ (· + h) _) w)
          =ᵐ[volume] fun x ↦ W1p.value w (x + h) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          W1p.value_translate_ae (Omega := ⊤) (V := ⊤) (mapsTo_univ (· + h) _) w
      filter_upwards [hae] with x hx
      simp only [Pi.sub_apply]
      rw [hx]
  · rw [Lp.tendsto_Lp_iff_tendsto_eLpNorm']
    have ht := hgrd.tendsto_eLpNorm_comp_add_sub hp1 hp
    simpa only [Opens.coe_top, Measure.restrict_univ] using ht.congr fun h ↦ by
      refine eLpNorm_congr_ae ?_
      have hae : W1p.gradient (W1p.translate (Omega := ⊤) (V := ⊤) (mapsTo_univ (· + h) _) w)
          =ᵐ[volume] fun x ↦ W1p.gradient w (x + h) := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          W1p.gradient_translate_ae (Omega := ⊤) (V := ⊤) (mapsTo_univ (· + h) _) w
      filter_upwards [hae] with x hx
      simp only [Pi.sub_apply]
      rw [hx]

/-- Any element `w ∈ W^{1, p}_0(U)` (`1 ≤ p ≤ ∞`) is approximated in value and gradient norms by
a sequence of smooth compactly supported test functions in `𝓓(U, ℝ)`. -/
public theorem exists_test_seq_of_mem_w1p0Submodule
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (U : Opens E)
    (w : W1p volume U p) (hmem : w ∈ w1p0Submodule volume U p) :
    ∃ φseq : ℕ → 𝓓(U, ℝ),
      Tendsto (fun n ↦ ‖W1p.value w - W1p.value (W1p.ofTestFunctionₗ volume U p (φseq n))‖)
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦
        ‖W1p.gradient w - W1p.gradient (W1p.ofTestFunctionₗ volume U p (φseq n))‖)
        atTop (𝓝 0) := by
  rw [← SetLike.mem_coe, coe_w1p0Submodule, Metric.mem_closure_iff] at hmem
  have hex : ∀ n : ℕ, ∃ φ : 𝓓(U, ℝ),
      dist w (W1p.ofTestFunctionₗ volume U p φ) < 1 / ((n : ℝ) + 1) := fun n ↦ by
    obtain ⟨y, ⟨φ, rfl⟩, hdist⟩ := hmem (1 / ((n : ℝ) + 1)) (by positivity)
    exact ⟨φ, hdist⟩
  choose φseq hφdist using hex
  have hW1p_lim :
      Tendsto (fun n ↦ W1p.ofTestFunctionₗ volume U p (φseq n)) atTop (𝓝 w) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_comm]
    have h1 : 1 / ((n : ℝ) + 1) < ε := by
      rw [div_lt_iff₀ (by positivity)]
      have hn' : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.2 hn
      have h1' : 1 < ε * (N : ℝ) := by
        have := (div_lt_iff₀ hε).1 hN; linarith
      nlinarith
    exact (hφdist n).trans h1
  refine ⟨φseq, ?_, ?_⟩
  · have h1 := ((W1p.valueL (mu := volume) (Omega := U) (p := p)).continuous.tendsto _).comp
      hW1p_lim
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1
    refine h1.congr fun n ↦ ?_
    change ‖W1p.valueL (W1p.ofTestFunctionₗ volume U p (φseq n)) - W1p.valueL w‖ = _
    rw [norm_sub_rev, W1p.valueL_apply, W1p.valueL_apply]
  · have h1 := ((W1p.gradientL (mu := volume) (Omega := U) (p := p)).continuous.tendsto _).comp
      hW1p_lim
    rw [tendsto_iff_norm_sub_tendsto_zero] at h1
    refine h1.congr fun n ↦ ?_
    change ‖W1p.gradientL (W1p.ofTestFunctionₗ volume U p (φseq n)) - W1p.gradientL w‖ = _
    rw [norm_sub_rev, W1p.gradientL_apply, W1p.gradientL_apply]

/-- Extending a pair `(u, g) ∈ W^{1, q}(U)` (`1 ≤ q < ∞`) that is approximated in `W^{1, q}(U)` by
smooth compactly supported test functions `ψ_n ∈ 𝓓(U, ℝ)` by zero outside the finite-measure open
set `U` produces a genuine whole-space weak derivative on `E`. -/
public theorem hasWeakFDerivOn_top_indicator_of_W1q_approx
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {U : Opens E} (hU_fin : volume (U : Set E) < (∞ : ℝ≥0∞))
    {q : ℝ} (hq1 : 1 ≤ q) {u : E → ℝ} {g : E → E}
    (hu_q : MemLp u (ENNReal.ofReal q) (volume.restrict (U : Set E)))
    (hg_q : MemLp g (ENNReal.ofReal q) (volume.restrict (U : Set E)))
    (ψseq : ℕ → 𝓓(U, ℝ))
    (hlim_u : Tendsto (fun n ↦ lpNorm (fun x ↦ u x - ψseq n x) (ENNReal.ofReal q)
        (volume.restrict (U : Set E))) atTop (𝓝 0))
    (hlim_g : Tendsto (fun n ↦ lpNorm (fun x ↦ g x - ∇ (ψseq n : E → ℝ) x) (ENNReal.ofReal q)
        (volume.restrict (U : Set E))) atTop (𝓝 0)) :
    HasWeakFDerivOn volume (⊤ : Opens E) ((U : Set E).indicator u)
      (fun x ↦ innerSL ℝ ((U : Set E).indicator g x)) := by
  set μ := volume.restrict (U : Set E)
  have hfin : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hU_fin⟩
  have hq_ge1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal q := ENNReal.one_le_ofReal.2 hq1
  have hu_ind : MemLp ((U : Set E).indicator u) (ENNReal.ofReal q) volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2 hu_q
  have hg_ind : MemLp ((U : Set E).indicator g) (ENNReal.ofReal q) volume :=
    (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2 hg_q
  have herr_u_mem : ∀ n, MemLp (fun x ↦ u x - ψseq n x) (ENNReal.ofReal q) μ := fun n ↦
    hu_q.sub (((ψseq n).continuous.memLp_of_hasCompactSupport
      (ψseq n).hasCompactSupport).mono_measure Measure.restrict_le_self)
  have herr_g_mem : ∀ n,
      MemLp (fun x ↦ g x - ∇ (ψseq n : E → ℝ) x) (ENNReal.ofReal q) μ := fun n ↦ by
    have hgrad_cs : HasCompactSupport (∇ (ψseq n : E → ℝ)) := by
      refine HasCompactSupport.of_support_subset_isCompact (ψseq n).hasCompactSupport.isCompact
        fun x hx ↦ ?_
      by_contra hnot
      have hev : (ψseq n : E → ℝ) =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport (ψseq n : E → ℝ)).isOpen_compl.mem_nhds hnot] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      exact hx (hev.gradient_eq.trans (gradient_fun_const x (0 : ℝ)))
    have hgrad_cont : Continuous (∇ (ψseq n : E → ℝ)) :=
      ContDiff.continuous_gradient (ψseq n).contDiff (by simp)
    exact hg_q.sub
      ((hgrad_cont.memLp_of_hasCompactSupport hgrad_cs).mono_measure Measure.restrict_le_self)
  have hint_u := tendsto_integral_norm_zero_of_lpNorm hq1 herr_u_mem hlim_u
  have hint_g := tendsto_integral_norm_zero_of_lpNorm hq1 herr_g_mem hlim_g
  rw [hasWeakFDerivOn_iff]
  intro v
  rw [hasWeakLineDerivOn_iff_testFunction]
  have hgv_ind : MemLp (fun x ↦ innerSL ℝ ((U : Set E).indicator g x) v)
      (ENNReal.ofReal q) volume := by
    refine ((innerSL ℝ v).comp_memLp' hg_ind).ae_eq (ae_of_all _ fun x ↦ ?_)
    exact real_inner_comm ((U : Set E).indicator g x) v
  refine ⟨inferInstance, (hu_ind.locallyIntegrable hq_ge1).locallyIntegrableOn _,
    (hgv_ind.locallyIntegrable hq_ge1).locallyIntegrableOn _, fun φ ↦ ?_⟩
  have hφ_d : Differentiable ℝ (φ : E → ℝ) := φ.contDiff.differentiable (by simp)
  have hld_cont : Continuous (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) := by
    have heq : (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) =
        fun x ↦ fderiv ℝ (φ : E → ℝ) x v :=
      funext fun x ↦ (hφ_d x).lineDeriv_eq_fderiv
    rw [heq]
    exact (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hld_cs : HasCompactSupport (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v) :=
    HasCompactSupport.of_support_subset_isCompact φ.hasCompactSupport.isCompact fun x hx ↦ by
      by_contra hnot
      exact hx (lineDeriv_of_notMem_tsupport hnot v)
  obtain ⟨Mφ, hMφ⟩ := φ.contDiff.continuous.bounded_above_of_compact_support φ.hasCompactSupport
  obtain ⟨Mdφ, hMdφ⟩ := hld_cont.bounded_above_of_compact_support hld_cs
  have hibp_n : ∀ n : ℕ,
      ∫ x in (U : Set E), lineDeriv ℝ (φ : E → ℝ) x v • (ψseq n : E → ℝ) x =
        -∫ x in (U : Set E), (φ : E → ℝ) x • ⟪∇ (ψseq n : E → ℝ) x, v⟫_ℝ := fun n ↦ by
    have hψ_wfd : HasWeakFDerivOn volume (⊤ : Opens E) (ψseq n : E → ℝ)
        (fun x ↦ fderiv ℝ (ψseq n : E → ℝ) x) :=
      hasWeakFDerivOn_of_differentiableOn
        (((ψseq n).contDiff.continuous_fderiv (by simp)).continuousOn.locallyIntegrableOn
          isOpen_univ.measurableSet)
        fun x _ ↦ (ψseq n).contDiff.differentiable (by simp) x
    have hψ_wld := hψ_wfd.hasWeakLineDerivOn v
    have hid := hψ_wld.integral_lineDeriv_smul_eq_neg_integral_smul φ
    have hsupp1 : ∀ x ∉ (U : Set E),
        lineDeriv ℝ (φ : E → ℝ) x v • (ψseq n : E → ℝ) x = 0 := fun x hx ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun hm ↦ hx ((ψseq n).tsupport_subset hm), smul_zero]
    have hsupp2 : ∀ x ∉ (U : Set E),
        (φ : E → ℝ) x • ⟪∇ (ψseq n : E → ℝ) x, v⟫_ℝ = 0 := fun x hx ↦ by
      have hev : (ψseq n : E → ℝ) =ᶠ[𝓝 x] 0 := by
        filter_upwards
          [(isClosed_tsupport (ψseq n : E → ℝ)).isOpen_compl.mem_nhds
            fun hm ↦ hx ((ψseq n).tsupport_subset hm)] with y hy
        exact image_eq_zero_of_notMem_tsupport hy
      have hgrad0 : ∇ (ψseq n : E → ℝ) x = 0 :=
        hev.gradient_eq.trans (gradient_fun_const x (0 : ℝ))
      rw [hgrad0, inner_zero_left, smul_zero]
    have hgrad_eq : ∀ x, fderiv ℝ (ψseq n : E → ℝ) x v = ⟪∇ (ψseq n : E → ℝ) x, v⟫_ℝ :=
      fun x ↦ by rw [inner_gradient_left]
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero hsupp1,
      setIntegral_eq_integral_of_forall_compl_eq_zero hsupp2]
    simpa only [hgrad_eq] using hid
  have hlim_lhs :
      Tendsto (fun n ↦ ∫ x in (U : Set E), lineDeriv ℝ (φ : E → ℝ) x v • (ψseq n : E → ℝ) x)
        atTop (𝓝 (∫ x, lineDeriv ℝ (φ : E → ℝ) x v • (U : Set E).indicator u x)) := by
    have hlhs_eq : (∫ x, lineDeriv ℝ (φ : E → ℝ) x v • (U : Set E).indicator u x) =
        ∫ x in (U : Set E), lineDeriv ℝ (φ : E → ℝ) x v • u x := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set E)) fun x hx ↦ by
        simp [hx]]
      exact setIntegral_congr_fun U.isOpen.measurableSet fun x hx ↦ by simp [hx]
    rw [hlhs_eq, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa [mul_zero] using hint_u.const_mul Mdφ)
    have h1 : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v • (ψseq n : E → ℝ) x) μ :=
      (hld_cont.smul (ψseq n).continuous |>.integrable_of_hasCompactSupport
        (ψseq n).hasCompactSupport.smul_left).integrableOn
    have h2 : Integrable (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v • u x) μ :=
      ((hu_q.integrable hq_ge1).norm.const_mul Mdφ).mono'
        (hld_cont.aestronglyMeasurable.smul hu_q.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [smul_eq_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (hMdφ x) (norm_nonneg _))
    have hdiff_int : Integrable
        (fun x ↦ lineDeriv ℝ (φ : E → ℝ) x v • (ψseq n x - u x)) μ :=
      (h1.sub h2).congr (ae_of_all _ fun x ↦ by simp only [Pi.sub_apply, smul_sub])
    have hsub_int : (∫ x in (U : Set E), lineDeriv ℝ (φ : E → ℝ) x v • (ψseq n : E → ℝ) x) -
        (∫ x in (U : Set E), lineDeriv ℝ (φ : E → ℝ) x v • u x) =
        ∫ x in (U : Set E), lineDeriv ℝ (φ : E → ℝ) x v • (ψseq n x - u x) := by
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ by simp only [smul_sub])
    rw [hsub_int]
    calc ‖∫ x in (U : Set E), lineDeriv ℝ (φ : E → ℝ) x v • (ψseq n x - u x)‖
        ≤ ∫ x in (U : Set E), ‖lineDeriv ℝ (φ : E → ℝ) x v • (ψseq n x - u x)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in (U : Set E), Mdφ * ‖u x - ψseq n x‖ := by
          refine integral_mono hdiff_int.norm
            (((herr_u_mem n).integrable hq_ge1).norm.const_mul Mdφ) fun x ↦ ?_
          rw [smul_eq_mul, norm_mul, norm_sub_rev]
          exact mul_le_mul (hMdφ x) le_rfl (norm_nonneg _) ((norm_nonneg _).trans (hMdφ x))
      _ = Mdφ * ∫ x in (U : Set E), ‖u x - ψseq n x‖ := integral_const_mul _ _
  have hlim_rhs :
      Tendsto (fun n ↦ -∫ x in (U : Set E), (φ : E → ℝ) x • ⟪∇ (ψseq n : E → ℝ) x, v⟫_ℝ)
        atTop (𝓝 (-∫ x, (φ : E → ℝ) x • innerSL ℝ ((U : Set E).indicator g x) v)) := by
    refine Tendsto.neg ?_
    have hrhs_eq : (∫ x, (φ : E → ℝ) x • innerSL ℝ ((U : Set E).indicator g x) v) =
        ∫ x in (U : Set E), (φ : E → ℝ) x • ⟪g x, v⟫_ℝ := by
      rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (U : Set E)) fun x hx ↦ by
        simp [hx]]
      exact setIntegral_congr_fun U.isOpen.measurableSet fun x hx ↦ by simp [hx]
    rw [hrhs_eq, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa [mul_zero] using hint_g.const_mul (Mφ * ‖v‖))
    have h1 : Integrable (fun x ↦ (φ : E → ℝ) x • ⟪∇ (ψseq n : E → ℝ) x, v⟫_ℝ) μ :=
      ((φ.contDiff.continuous.smul
        ((ContDiff.continuous_gradient (ψseq n).contDiff (by simp)).inner continuous_const))
        |>.integrable_of_hasCompactSupport φ.hasCompactSupport.smul_right).integrableOn
    have hgv_mem : MemLp (fun x ↦ ⟪g x, v⟫_ℝ) (ENNReal.ofReal q) μ :=
      ((innerSL ℝ v).comp_memLp' hg_q).ae_eq (ae_of_all _ fun x ↦ by
        simp [real_inner_comm])
    have h2 : Integrable (fun x ↦ (φ : E → ℝ) x • ⟪g x, v⟫_ℝ) μ :=
      ((hgv_mem.integrable hq_ge1).norm.const_mul Mφ).mono'
        (φ.contDiff.continuous.aestronglyMeasurable.smul hgv_mem.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [smul_eq_mul, norm_mul]
          exact mul_le_mul_of_nonneg_right (hMφ x) (norm_nonneg _))
    have hdiff_int : Integrable
        (fun x ↦ (φ : E → ℝ) x • ⟪∇ (ψseq n : E → ℝ) x - g x, v⟫_ℝ) μ :=
      (h1.sub h2).congr (ae_of_all _ fun x ↦ by
        simp only [Pi.sub_apply, inner_sub_left, smul_sub])
    have hsub_int : (∫ x in (U : Set E), (φ : E → ℝ) x • ⟪∇ (ψseq n : E → ℝ) x, v⟫_ℝ) -
        (∫ x in (U : Set E), (φ : E → ℝ) x • ⟪g x, v⟫_ℝ) =
        ∫ x in (U : Set E), (φ : E → ℝ) x • ⟪∇ (ψseq n : E → ℝ) x - g x, v⟫_ℝ := by
      rw [← integral_sub h1 h2]
      refine integral_congr_ae (ae_of_all _ fun x ↦ by
        simp only [inner_sub_left, smul_sub])
    rw [hsub_int]
    calc ‖∫ x in (U : Set E), (φ : E → ℝ) x • ⟪∇ (ψseq n : E → ℝ) x - g x, v⟫_ℝ‖
        ≤ ∫ x in (U : Set E), ‖(φ : E → ℝ) x • ⟪∇ (ψseq n : E → ℝ) x - g x, v⟫_ℝ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x in (U : Set E), (Mφ * ‖v‖) * ‖g x - ∇ (ψseq n : E → ℝ) x‖ := by
          refine integral_mono hdiff_int.norm
            (((herr_g_mem n).integrable hq_ge1).norm.const_mul (Mφ * ‖v‖)) fun x ↦ ?_
          have hin : ‖⟪∇ (ψseq n : E → ℝ) x - g x, v⟫_ℝ‖ ≤
              ‖g x - ∇ (ψseq n : E → ℝ) x‖ * ‖v‖ := by
            rw [← norm_sub_rev]
            simpa only [Real.norm_eq_abs] using abs_real_inner_le_norm _ _
          have hMφ_nn : 0 ≤ Mφ := (norm_nonneg _).trans (hMφ x)
          calc ‖(φ : E → ℝ) x • ⟪∇ (ψseq n : E → ℝ) x - g x, v⟫_ℝ‖
              = ‖(φ : E → ℝ) x‖ * ‖⟪∇ (ψseq n : E → ℝ) x - g x, v⟫_ℝ‖ := by
                  rw [smul_eq_mul, norm_mul]
            _ ≤ Mφ * (‖g x - ∇ (ψseq n : E → ℝ) x‖ * ‖v‖) :=
                  mul_le_mul (hMφ x) hin (norm_nonneg _) hMφ_nn
            _ = (Mφ * ‖v‖) * ‖g x - ∇ (ψseq n : E → ℝ) x‖ := by ring
      _ = (Mφ * ‖v‖) * ∫ x in (U : Set E), ‖g x - ∇ (ψseq n : E → ℝ) x‖ :=
          integral_const_mul _ _
  exact tendsto_nhds_unique (hlim_lhs.congr fun n ↦ hibp_n n) hlim_rhs

/-- Continuous linear map projecting `Half3` onto its normal (first) coordinate. -/
private noncomputable def half3FstCLM : Half3 →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).comp splitEquiv.toContinuousLinearMap

private lemma half3FstCLM_apply (p : Half3) : half3FstCLM p = p.fst := by
  simp [half3FstCLM, splitEquiv_apply]

/-- Restriction of a whole-space translate to `U` evaluates a.e. to the translated value. -/
private lemma value_restrictL_translate_top_ae
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (U : Opens Euclid3) (h : Euclid3)
    (w : W1p volume (⊤ : Opens Euclid3) p) :
    ∀ᵐ x ∂volume.restrict (U : Set Euclid3),
      W1p.value (W1p.restrictL (Omega := ⊤) (U := U) le_top
        (W1p.translate (Omega := ⊤) (V := ⊤) (mapsTo_univ (· + h) _) w)) x =
      W1p.value w (x + h) := by
  have h1 := W1p.value_restrictL_ae (mu := volume) (p := p) (Omega := ⊤) (U := U) le_top
    (W1p.translate (Omega := ⊤) (V := ⊤) (mapsTo_univ (· + h) _) w)
  have h2 := ae_restrict_of_ae_restrict_of_subset
    (show (U : Set Euclid3) ⊆ ((⊤ : Opens Euclid3) : Set Euclid3) by simp)
    (W1p.value_translate_ae (Omega := ⊤) (V := ⊤) (mapsTo_univ (· + h) _) w)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2]

/-- A finite sum of `W1p.contDiffSMul` pieces has value equal a.e. to the sum of cutoffs times
the value of `w`. -/
private lemma value_sum_contDiffSMul_ae {ι : Type*} (s : Finset ι)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (θ : ι → Euclid3 → ℝ) (hθ_cd : ∀ z, ContDiff ℝ ∞ (θ z))
    (Mθ : ι → ℝ) (hMθ0 : ∀ z, 0 ≤ Mθ z)
    (hθM : ∀ z, ∀ x ∈ (⊤ : Opens Euclid3), |θ z x| ≤ Mθ z)
    (hdθM : ∀ z, ∀ x ∈ (⊤ : Opens Euclid3), ‖∇ (θ z) x‖ ≤ Mθ z)
    (w : W1p volume (⊤ : Opens Euclid3) p) :
    W1p.value (∑ z ∈ s, W1p.contDiffSMul (θ z) (hθ_cd z) (hMθ0 z) (hθM z) (hdθM z) w)
      =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
    fun x ↦ (∑ z ∈ s, θ z x) • W1p.value w x := by
  let f : ι → W1p volume (⊤ : Opens Euclid3) p := fun z ↦
    W1p.contDiffSMul (θ z) (hθ_cd z) (hMθ0 z) (hθM z) (hdθM z) w
  have hf_ae : ∀ z, W1p.value (f z)
      =ᵐ[volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)]
      fun x ↦ θ z x • W1p.value w x := fun z ↦
    W1p.value_contDiffSMul_ae (hθ_cd z) (hMθ0 z) (hθM z) (hdθM z) w
  change W1p.value (∑ z ∈ s, f z) =ᵐ[_] _
  classical
  induction s using Finset.induction_on with
  | empty =>
      have h0 : W1p.value (0 : W1p volume (⊤ : Opens Euclid3) p) = 0 := by
        rw [← W1p.valueL_apply, map_zero]
      rw [Finset.sum_empty, h0]
      filter_upwards [Lp.coeFn_zero ℝ p
        (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3))] with x hx
      rw [hx]
      simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have hadd : W1p.value (f a + ∑ z ∈ s, f z) =
          W1p.value (f a) + W1p.value (∑ z ∈ s, f z) := by
        rw [← W1p.valueL_apply, map_add, W1p.valueL_apply, W1p.valueL_apply]
      rw [hadd]
      filter_upwards [Lp.coeFn_add (W1p.value (f a)) (W1p.value (∑ z ∈ s, f z)),
        hf_ae a, ih] with x h1 h2 h3
      rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha, add_smul]

/-- Equivalence between `∀ᵐ x ∂volume` and `∀ᵐ x ∂(volume.restrict ↑⊤)` without
rewriting dependent types inside predicates involving `W1p volume ⊤ p`. -/
private lemma ae_volume_iff_ae_top {P : Euclid3 → Prop} :
    (∀ᵐ x ∂volume, P x) ↔
      (∀ᵐ x ∂(volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)), P x) := by
  simp only [Opens.coe_top, Measure.restrict_univ]

/-- Any `W^{1, p}(ℝ³)` function (`1 ≤ p < ∞`) vanishing a.e. outside `Ω` and localized inside
a small ball around a $C^{1, 1}$ boundary point `z ∈ frontier Ω` restricts to an element of
`W^{1, p}_0(Ω ∩ B)` whenever `ball z (3 * δ) ⊆ B`. -/
private lemma restrictL_contDiffSMul_mem_w1p0Submodule_boundary
    {Ω B : Set Euclid3} (hΩ : IsOpen Ω) (hB : IsOpen B)
    {z : Euclid3} (_hz : z ∈ frontier Ω) (fc : FlatBoundaryChart Ω z)
    {δ : ℝ} (hδ : 0 < δ)
    (hball_B : ball z (3 * δ) ⊆ B)
    (hmap_sub : ∀ y ∈ ball z (3 * δ), fc.map.symm y ∈ ball (0 : Half3) fc.radius)
    {ν : Euclid3}
    (hderiv_ge : ∀ y ∈ ball z (3 * δ),
      (1 / 2 : ℝ) ≤ fderiv ℝ (fun x ↦ half3FstCLM (fc.map.symm x)) y ν)
    {θ : Euclid3 → ℝ} (hθ_cd : ContDiff ℝ ∞ θ) (hθ_cs : HasCompactSupport θ)
    (hθ_ts : tsupport θ ⊆ ball z δ)
    {M : ℝ} (hM : 0 ≤ M) (hθM : ∀ x ∈ (⊤ : Opens Euclid3), |θ x| ≤ M)
    (hdθM : ∀ x ∈ (⊤ : Opens Euclid3), ‖∇ θ x‖ ≤ M)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    {w_top : W1p volume (⊤ : Opens Euclid3) p}
    (hw_zero : ∀ᵐ x ∂volume, x ∉ Ω → W1p.value w_top x = 0) :
    W1p.restrictL (Omega := ⊤) (U := ⟨Ω ∩ B, hΩ.inter hB⟩) le_top
      (W1p.contDiffSMul θ hθ_cd hM hθM hdθM w_top) ∈
      w1p0Submodule volume ⟨Ω ∩ B, hΩ.inter hB⟩ p := by
  let U : Opens Euclid3 := ⟨Ω ∩ B, hΩ.inter hB⟩
  let wθ : W1p volume (⊤ : Opens Euclid3) p := W1p.contDiffSMul θ hθ_cd hM hθM hdθM w_top
  let F : Euclid3 → ℝ := fun x ↦ half3FstCLM (fc.map.symm x)
  have hF_cd : ContDiff ℝ 1 F := half3FstCLM.contDiff.comp fc.contDiff_symm
  have hlim_top : Tendsto
      (fun ε : ℝ ↦
        W1p.translate (Omega := ⊤) (V := ⊤) (mapsTo_univ (· + (-(ε • ν))) _) wθ)
      (𝓝[>] 0) (𝓝 wθ) := by
    have hcont : Continuous (fun ε : ℝ ↦ -(ε • ν)) :=
      (continuous_id.smul continuous_const).neg
    have h0 : Tendsto (fun ε : ℝ ↦ -(ε • ν)) (𝓝[>] 0) (𝓝 (0 : Euclid3)) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (tendsto_W1p_translate_top hp wθ).comp h0
  have hlim_U : Tendsto
      (fun ε : ℝ ↦ W1p.restrictL (U := U) le_top
        (W1p.translate (Omega := ⊤) (V := ⊤) (mapsTo_univ (· + (-(ε • ν))) _) wθ))
      (𝓝[>] 0) (𝓝 (W1p.restrictL (U := U) le_top wθ)) :=
    ((W1p.restrictL (mu := volume) (Omega := ⊤) (U := U) (p := p) le_top).continuous.tendsto _)
      |>.comp hlim_top
  refine (w1p0Submodule volume U p).isClosed.mem_of_tendsto hlim_U ?_
  have hε0 : 0 < δ / (‖ν‖ + 1) := div_pos hδ (by positivity)
  filter_upwards [Ioo_mem_nhdsGT hε0] with ε ⟨hε_pos, hε_lt⟩
  have hεν_lt : ‖ε • ν‖ < δ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    have h1 : ε * (‖ν‖ + 1) < δ := (lt_div_iff₀ (by positivity)).1 hε_lt
    nlinarith [norm_nonneg ν]
  let Kε : Set Euclid3 := (· + ε • ν) '' (closure Ω ∩ tsupport θ)
  have hKε_cpt : IsCompact Kε :=
    (hθ_cs.isCompact.of_isClosed_subset (isClosed_closure.inter (isClosed_tsupport θ))
      inter_subset_right).image (continuous_id.add continuous_const)
  have hKε_sub : Kε ⊆ (U : Set Euclid3) := by
    rintro x ⟨y, ⟨hy_cl, hy_ts⟩, rfl⟩
    have hy_ball : y ∈ ball z δ := hθ_ts hy_ts
    have hseg : ∀ t ∈ Icc (0 : ℝ) ε, y + t • ν ∈ ball z (3 * δ) := fun t ht ↦ by
      rw [mem_ball, dist_eq_norm]
      have h1 : ‖y - z‖ < δ := by simpa [mem_ball, dist_eq_norm] using hy_ball
      have h2 : ‖t • ν‖ ≤ ‖ε • ν‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg ht.1, abs_of_pos hε_pos]
        exact mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      calc ‖(y + t • ν) - z‖ = ‖(y - z) + t • ν‖ := by abel_nf
        _ ≤ ‖y - z‖ + ‖t • ν‖ := norm_add_le _ _
        _ < 3 * δ := by linarith
    have hx_ball3 : y + ε • ν ∈ ball z (3 * δ) := hseg ε ⟨hε_pos.le, le_rfl⟩
    have hy_ball3 : y ∈ ball z (3 * δ) := by
      simpa using hseg 0 ⟨le_rfl, hε_pos.le⟩
    have hFy_nonneg : 0 ≤ F y := by
      by_contra hlt
      push Not at hlt
      have hopen : IsOpen {w : Euclid3 |
          F w < 0 ∧ fc.map.symm w ∈ ball (0 : Half3) fc.radius} :=
        (isOpen_lt hF_cd.continuous continuous_const).inter
          (isOpen_ball.preimage fc.map.symm.continuous)
      have hmem : y ∈ {w : Euclid3 | F w < 0 ∧ fc.map.symm w ∈ ball (0 : Half3) fc.radius} :=
        ⟨hlt, hmap_sub y hy_ball3⟩
      obtain ⟨w, ⟨hwF, hwb⟩, hwΩ⟩ := mem_closure_iff.1 hy_cl _ hopen hmem
      have hpos : 0 < F w := by
        dsimp only [F]
        rw [half3FstCLM_apply]
        exact (fc.mem_iff (fc.map.symm w) hwb).1 (by simpa using hwΩ)
      linarith
    let φ : ℝ → ℝ := fun t ↦ F (y + t • ν)
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) ε,
        HasDerivAt φ (fderiv ℝ F (y + t • ν) ν) t := fun t _ ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ y + s • ν) ν t := by
        simpa using (hasDerivAt_id t).smul_const ν |>.const_add y
      exact (hF_cd.differentiable one_ne_zero (y + t • ν)).hasFDerivAt.comp_hasDerivAt t hline
    have hφ_cont : ContinuousOn φ (Icc 0 ε) := fun t ht ↦
      (hφ_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ
      (fun t ↦ fderiv ℝ F (y + t • ν) ν)
      hε_pos hφ_cont (fun t ht ↦ hφ_deriv t (Ioo_subset_Icc_self ht))
    have hc_ge : (1 / 2 : ℝ) ≤ fderiv ℝ F (y + c • ν) ν :=
      hderiv_ge _ (hseg c (Ioo_subset_Icc_self hc))
    have hF_x_pos : 0 < F (y + ε • ν) := by
      have hmul : (φ ε - φ 0) = fderiv ℝ F (y + c • ν) ν * (ε - 0) := by
        rw [hslope, div_mul_cancel₀ _ (sub_ne_zero.2 hε_pos.ne')]
      have hφ0 : φ 0 = F y := by simp [φ]
      have hφε : φ ε = F (y + ε • ν) := rfl
      nlinarith
    have hx_Ω : y + ε • ν ∈ Ω := by
      have hfst_pos : 0 < (fc.map.symm (y + ε • ν)).fst := by
        simpa [F, half3FstCLM_apply] using hF_x_pos
      have := (fc.mem_iff (fc.map.symm (y + ε • ν)) (hmap_sub _ hx_ball3)).2 hfst_pos
      simpa using this
    exact ⟨hx_Ω, hball_B hx_ball3⟩
  refine W1p.mem_w1p0Submodule_of_isCompact hp hKε_cpt hKε_sub ?_
  have hwθ_ae : ∀ᵐ y ∂volume, W1p.value wθ y = θ y • W1p.value w_top y :=
    ae_volume_iff_ae_top.2 (W1p.value_contDiffSMul_ae hθ_cd hM hθM hdθM w_top)
  have hshift_ae : ∀ᵐ x ∂volume,
      W1p.value wθ (x + -(ε • ν)) =
          θ (x + -(ε • ν)) • W1p.value w_top (x + -(ε • ν)) ∧
        (x + -(ε • ν) ∉ Ω → W1p.value w_top (x + -(ε • ν)) = 0) :=
    (measurePreserving_add_right volume (-(ε • ν))).quasiMeasurePreserving.ae
      (hwθ_ae.and hw_zero)
  have htr_ae := value_restrictL_translate_top_ae U (-(ε • ν)) wθ
  filter_upwards [htr_ae, ae_restrict_of_ae hshift_ae] with x hxtr ⟨hxwθ, hxw0⟩ hxK
  rw [hxtr, hxwθ]
  have hy_not : x + -(ε • ν) ∉ closure Ω ∩ tsupport θ := fun hy ↦
    hxK ⟨x + -(ε • ν), hy, by abel_nf⟩
  by_cases hts : x + -(ε • ν) ∈ tsupport θ
  · have hnot_cl : x + -(ε • ν) ∉ closure Ω := fun hcl ↦ hy_not ⟨hcl, hts⟩
    rw [hxw0 (fun hΩx ↦ hnot_cl (subset_closure hΩx)), smul_zero]
  · rw [image_eq_zero_of_notMem_tsupport hts, zero_smul]

/-- Every `w_top ∈ W^{1, p}(ℝ³)` (`1 ≤ p < ∞`) vanishing a.e. outside a $C^{1, 1}$ exterior domain
`Ω` and outside a compact subset `K₀` of an open set `B` restricts to an element of
`W^{1, p}_0(Ω ∩ B)`. -/
public theorem restrictL_mem_w1p0Submodule_of_vanishes_outside
    {Ω B K₀ : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    (hB : IsOpen B) (hK₀_cpt : IsCompact K₀) (hK₀_sub : K₀ ⊆ B)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    {w_top : W1p volume (⊤ : Opens Euclid3) p}
    (hw_zero_Ω : ∀ᵐ x ∂volume, x ∉ Ω → W1p.value w_top x = 0)
    (hw_zero_K : ∀ᵐ x ∂volume, x ∉ K₀ → W1p.value w_top x = 0) :
    W1p.restrictL (Omega := ⊤) (U := ⟨Ω ∩ B, hΩ.isOpen.inter hB⟩) le_top w_top ∈
      w1p0Submodule volume ⟨Ω ∩ B, hΩ.isOpen.inter hB⟩ p := by
  let U : Opens Euclid3 := ⟨Ω ∩ B, hΩ.isOpen.inter hB⟩
  let K : Set Euclid3 := closure Ω ∩ K₀
  have hK_cpt : IsCompact K :=
    hK₀_cpt.of_isClosed_subset (isClosed_closure.inter hK₀_cpt.isClosed) inter_subset_right
  have hlocal : ∀ z ∈ K, ∃ δ : ℝ, 0 < δ ∧
      ∀ (θ : Euclid3 → ℝ) (hθ_cd : ContDiff ℝ ∞ θ) (hθ_cs : HasCompactSupport θ)
        (_ : tsupport θ ⊆ ball z δ) {M : ℝ} (hM : 0 ≤ M)
        (hθM : ∀ x ∈ (⊤ : Opens Euclid3), |θ x| ≤ M)
        (hdθM : ∀ x ∈ (⊤ : Opens Euclid3), ‖∇ θ x‖ ≤ M),
        W1p.restrictL (Omega := ⊤) (U := U) le_top
          (W1p.contDiffSMul θ hθ_cd hM hθM hdθM w_top) ∈ w1p0Submodule volume U p := by
    intro z hz
    have hz_B : z ∈ B := hK₀_sub hz.2
    by_cases hzΩ : z ∈ Ω
    · obtain ⟨δ, hδ, hBall⟩ := Metric.isOpen_iff.1 U.isOpen z ⟨hzΩ, hz_B⟩
      refine ⟨δ, hδ, fun θ hθ_cd hθ_cs hθ_ts M hM hθM hdθM ↦ ?_⟩
      refine W1p.mem_w1p0Submodule_of_isCompact hp hθ_cs.isCompact (hθ_ts.trans hBall) ?_
      have h1 := W1p.value_restrictL_ae (mu := volume) (p := p) (U := U) le_top
        (W1p.contDiffSMul θ hθ_cd hM hθM hdθM w_top)
      have h2 := ae_restrict_of_ae_restrict_of_subset
        (show (U : Set Euclid3) ⊆ ((⊤ : Opens Euclid3) : Set Euclid3) by simp)
        (W1p.value_contDiffSMul_ae hθ_cd hM hθM hdθM w_top)
      filter_upwards [h1, h2] with x hx1 hx2 hxts
      rw [hx1, hx2, image_eq_zero_of_notMem_tsupport hxts, zero_smul]
    · have hz_fr : z ∈ frontier Ω := ⟨hz.1, by rwa [hΩ.isOpen.interior_eq]⟩
      obtain ⟨fc, _, _, _, _, _⟩ := exists_flatBoundaryChart_c11 hΩ hz_fr
      let e1 : Half3 := WithLp.toLp 2 ((1 : ℝ), (0 : Euclid2))
      let ν : Euclid3 := fc.deriv 0 e1
      let F : Euclid3 → ℝ := fun x ↦ half3FstCLM (fc.map.symm x)
      have hF_cd : ContDiff ℝ 1 F := half3FstCLM.contDiff.comp fc.contDiff_symm
      have hF_deriv_z : fderiv ℝ F z ν = 1 := by
        have hcomp : HasFDerivAt (fun w : Half3 ↦ F (fc.map w))
            ((fderiv ℝ F z).comp (fc.deriv 0 : Half3 →L[ℝ] Euclid3)) 0 := by
          have h1 : HasFDerivAt F (fderiv ℝ F z) (fc.map 0) := by
            rw [fc.map_zero]
            exact (hF_cd.differentiable one_ne_zero z).hasFDerivAt
          exact h1.comp 0 (fc.hasFDerivAt_map 0)
        have hEq : (fun w : Half3 ↦ F (fc.map w)) = half3FstCLM := by
          funext w; simp [F]
        have hfst : HasFDerivAt (fun w : Half3 ↦ F (fc.map w)) half3FstCLM 0 := by
          rw [hEq]; exact half3FstCLM.hasFDerivAt
        have heq_clm := hcomp.unique hfst
        have happ := congrArg (fun L : Half3 →L[ℝ] ℝ ↦ L e1) heq_clm
        simpa [ν, e1, half3FstCLM_apply] using happ
      have hcont_d : Continuous (fun y : Euclid3 ↦ fderiv ℝ F y ν) :=
        ((ContinuousLinearMap.apply ℝ ℝ ν).continuous).comp
          (hF_cd.continuous_fderiv one_ne_zero)
      have hopen_good : IsOpen {y : Euclid3 |
          y ∈ B ∧
          fc.map.symm y ∈ ball (0 : Half3) fc.radius ∧
          (1 / 2 : ℝ) < fderiv ℝ F y ν} :=
        hB.inter ((isOpen_ball.preimage fc.map.symm.continuous).inter
          (isOpen_lt continuous_const hcont_d))
      have hz_good : z ∈ {y : Euclid3 |
          y ∈ B ∧
          fc.map.symm y ∈ ball (0 : Half3) fc.radius ∧
          (1 / 2 : ℝ) < fderiv ℝ F y ν} := by
        refine ⟨hz_B, ?_, by rw [hF_deriv_z]; norm_num⟩
        have hsymm0 : fc.map.symm z = 0 := by
          simpa [fc.map_zero] using fc.map.symm_apply_apply (0 : Half3)
        rw [hsymm0]; exact mem_ball_self fc.radius_pos
      obtain ⟨r, hr, hBr⟩ := Metric.isOpen_iff.1 hopen_good z hz_good
      refine ⟨r / 3, by positivity, fun θ hθ_cd hθ_cs hθ_ts M hM hθM hdθM ↦ ?_⟩
      have h3r : ball z (3 * (r / 3)) = ball z r := by congr 1; ring
      exact restrictL_contDiffSMul_mem_w1p0Submodule_boundary hΩ.isOpen hB hz_fr fc
        (by positivity)
        (fun y hy ↦ (hBr (h3r ▸ hy)).1)
        (fun y hy ↦ (hBr (h3r ▸ hy)).2.1)
        (fun y hy ↦ (hBr (h3r ▸ hy)).2.2.le)
        hθ_cd hθ_cs hθ_ts hM hθM hdθM hp hw_zero_Ω
  choose δ hδ_pos hδ_prop using fun z : K ↦ hlocal z.1 z.2
  obtain ⟨t, ht⟩ := hK_cpt.elim_finite_subcover (fun z : K ↦ ball z.1 (δ z / 2))
    (fun _ ↦ isOpen_ball) (fun z hz ↦ mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (by
      have := hδ_pos ⟨z, hz⟩; positivity)⟩)
  let b : K → ContDiffBump (0 : Euclid3) := fun z ↦
    ⟨δ z / 2, 3 * δ z / 4, by have := hδ_pos z; positivity, by have := hδ_pos z; linarith⟩
  let bump : K → Euclid3 → ℝ := fun z x ↦ b z (x - z.1)
  have hbump_cd : ∀ z : K, ContDiff ℝ ∞ (bump z) := fun z ↦
    (b z).contDiff.comp (contDiff_id.sub contDiff_const)
  have hbump_nonneg : ∀ (z : K) (x : Euclid3), 0 ≤ bump z x := fun z x ↦ (b z).nonneg
  have hbump_ts_cb : ∀ z : K, tsupport (bump z) ⊆ closedBall z.1 (3 * δ z / 4) := fun z ↦
    closure_minimal (fun x hx ↦ by
      rw [mem_closedBall, dist_eq_norm]
      by_contra hlt
      push Not at hlt
      have hge : (b z).rOut ≤ dist (x - z.1) (0 : Euclid3) := by
        simpa [b, dist_eq_norm] using hlt.le
      exact hx ((b z).zero_of_le_dist hge))
      isClosed_closedBall
  have hbump_ts : ∀ z : K, tsupport (bump z) ⊆ ball z.1 (δ z) := fun z ↦
    (hbump_ts_cb z).trans (closedBall_subset_ball (by have := hδ_pos z; linarith))
  have hbump_cs : ∀ z : K, HasCompactSupport (bump z) := fun z ↦
    (isCompact_closedBall z.1 (3 * δ z / 4)).of_isClosed_subset (isClosed_tsupport _)
      (hbump_ts_cb z)
  let S : Euclid3 → ℝ := fun x ↦ ∑ z ∈ t, bump z x
  have hS_cd : ContDiff ℝ ∞ S := ContDiff.sum fun z _ ↦ hbump_cd z
  have hS_pos_on_K : ∀ x ∈ K, 0 < S x := fun x hx ↦ by
    obtain ⟨z, hzt, hxz⟩ := mem_iUnion₂.1 (ht hx)
    have h1 : bump z x = 1 := (b z).one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]
      exact (mem_ball.1 hxz).le)
    have hle : bump z x ≤ S x :=
      Finset.single_le_sum (fun w _ ↦ hbump_nonneg w x) hzt
    linarith
  let V : Set Euclid3 := {x : Euclid3 | 0 < S x}
  have hV_open : IsOpen V := isOpen_lt continuous_const hS_cd.continuous
  obtain ⟨η, _, hη_cd, _, hη_one_nhds, hη_cs, hη_ts, _, _, _⟩ :=
    hK_cpt.exists_contDiff_cutoff_with_bounds hV_open hS_pos_on_K
  let θ : K → Euclid3 → ℝ := fun z x ↦ η x * bump z x / S x
  have hθ_cd : ∀ z : K, ContDiff ℝ ∞ (θ z) := fun z ↦ by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hxV : x ∈ V
    · exact ((hη_cd.contDiffAt.mul (hbump_cd z).contDiffAt).div hS_cd.contDiffAt
        (ne_of_gt hxV))
    · have hnot : x ∉ tsupport η := fun hm ↦ hxV (hη_ts hm)
      have hev : θ z =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport η).isOpen_compl.mem_nhds hnot] with y hy
        simp [θ, image_eq_zero_of_notMem_tsupport hy]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  have hθ_ts : ∀ z : K, tsupport (θ z) ⊆ ball z.1 (δ z) := fun z ↦ by
    have hsub : tsupport (θ z) ⊆ tsupport (bump z) :=
      closure_minimal (fun x hx ↦ subset_closure fun hb0 ↦ hx (by simp [θ, hb0]))
        (isClosed_tsupport _)
    exact hsub.trans (hbump_ts z)
  have hθ_cs : ∀ z : K, HasCompactSupport (θ z) := fun z ↦ by
    have hsub : tsupport (θ z) ⊆ tsupport (bump z) :=
      closure_minimal (fun x hx ↦ subset_closure fun hb0 ↦ hx (by simp [θ, hb0]))
        (isClosed_tsupport _)
    exact (hbump_cs z).isCompact.of_isClosed_subset (isClosed_tsupport _) hsub
  have hθ_grad_cs : ∀ z : K, HasCompactSupport (∇ (θ z)) := fun z ↦ by
    refine HasCompactSupport.of_support_subset_isCompact (hθ_cs z).isCompact fun x hx ↦ ?_
    by_contra hnot
    have hev : θ z =ᶠ[𝓝 x] 0 := by
      filter_upwards [(isClosed_tsupport (θ z)).isOpen_compl.mem_nhds hnot] with y hy
      exact image_eq_zero_of_notMem_tsupport hy
    exact hx (hev.gradient_eq.trans (gradient_fun_const x (0 : ℝ)))
  have hθ_bounds : ∀ z : K, ∃ M : ℝ, 0 ≤ M ∧
      (∀ x ∈ (⊤ : Opens Euclid3), |θ z x| ≤ M) ∧
      (∀ x ∈ (⊤ : Opens Euclid3), ‖∇ (θ z) x‖ ≤ M) := fun z ↦ by
    obtain ⟨M₁, hM₁⟩ := (hθ_cd z).continuous.bounded_above_of_compact_support (hθ_cs z)
    obtain ⟨M₂, hM₂⟩ := (ContDiff.continuous_gradient (hθ_cd z) (by simp))
      |>.bounded_above_of_compact_support (hθ_grad_cs z)
    refine ⟨max (max M₁ M₂) 0, le_max_right _ _, fun x _ ↦ ?_, fun x _ ↦ ?_⟩
    · have h1 := hM₁ x; rw [Real.norm_eq_abs] at h1
      exact h1.trans ((le_max_left M₁ M₂).trans (le_max_left _ 0))
    · exact (hM₂ x).trans ((le_max_right M₁ M₂).trans (le_max_left _ 0))
  choose Mθ hMθ0 hθM hdθM using hθ_bounds
  have hsum_top : w_top = ∑ z ∈ t, W1p.contDiffSMul (θ z) (hθ_cd z) (hMθ0 z)
      (hθM z) (hdθM z) w_top := by
    refine W1p.ext_value (Lp.ext ?_)
    have hval_sum := value_sum_contDiffSMul_ae t θ hθ_cd Mθ hMθ0 hθM hdθM w_top
    have hw_zero_Ω' : ∀ᵐ x ∂volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3),
        x ∉ Ω → W1p.value w_top x = 0 :=
      ae_volume_iff_ae_top.1 hw_zero_Ω
    have hw_zero_K' : ∀ᵐ x ∂volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3),
        x ∉ K₀ → W1p.value w_top x = 0 :=
      ae_volume_iff_ae_top.1 hw_zero_K
    filter_upwards [hval_sum, hw_zero_Ω', hw_zero_K'] with x hsum hΩ0 hK0
    rw [hsum]
    by_cases hxK : x ∈ K
    · have hη1 : η x = 1 := interior_subset (hη_one_nhds hxK)
      have hSpos : 0 < S x := hS_pos_on_K x hxK
      have hsum1 : ∑ z ∈ t, θ z x = 1 := by
        simp only [θ, ← Finset.sum_div, hη1, one_mul]
        exact div_self hSpos.ne'
      rw [hsum1, one_smul]
    · by_cases hxK₀ : x ∈ K₀
      · have hnot_Ω : x ∉ Ω := fun hΩx ↦ hxK ⟨subset_closure hΩx, hxK₀⟩
        rw [hΩ0 hnot_Ω, smul_zero]
      · rw [hK0 hxK₀, smul_zero]
  rw [hsum_top, map_sum]
  exact (w1p0Submodule volume U p).toSubmodule.sum_mem fun z _ ↦
    hδ_prop z (θ z) (hθ_cd z) (hθ_cs z) (hθ_ts z) (hMθ0 z) (hθM z) (hdθM z)

/-- **Canonical real-valued $W^{1, p}_0$ smooth approximation on $C^{1, 1}$ domains**: given a
$C^{1, 1}$ exterior domain $\Omega \subset \mathbb{R}^3$, an open set $B$ with
$|\Omega \cap B| < \infty$, a compact subset $K_0 \subseteq B$, and a real-valued field
$(u, g) \in W^{1, p}(\Omega \cap B)$ ($1 \le p < \infty$) vanishing a.e. outside $K_0$ that is
approximated in $W^{1, q}(\Omega \cap B)$ ($1 \le q < \infty$) by smooth compactly supported
functions in $C_c^\infty(\Omega \cap B; \mathbb{R})$, there exists a sequence
$\varphi_n \in C_c^\infty(\Omega \cap B; \mathbb{R})$ converging to $(u, g)$ in
$W^{1, p}(\Omega \cap B)$. -/
public theorem exists_smoothCompact_W1p_approx_of_W1q_approx
    {Ω B K₀ : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    (hB : IsOpen B) (hU_fin : volume (Ω ∩ B) < (∞ : ℝ≥0∞))
    (hK₀_cpt : IsCompact K₀) (hK₀_sub : K₀ ⊆ B)
    {q : ℝ} (hq1 : 1 ≤ q) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    {u : Euclid3 → ℝ} {g : Euclid3 → Euclid3}
    (hu_p : MemLp u p (volume.restrict (Ω ∩ B)))
    (hg_p : MemLp g p (volume.restrict (Ω ∩ B)))
    (hu_zero : ∀ᵐ x ∂volume.restrict (Ω ∩ B), x ∉ K₀ → u x = 0)
    (hu_q : MemLp u (ENNReal.ofReal q) (volume.restrict (Ω ∩ B)))
    (hg_q : MemLp g (ENNReal.ofReal q) (volume.restrict (Ω ∩ B)))
    (ψseq : ℕ → 𝓓(⟨Ω ∩ B, hΩ.isOpen.inter hB⟩, ℝ))
    (hlim_u : Tendsto (fun n ↦ lpNorm (fun x ↦ u x - ψseq n x) (ENNReal.ofReal q)
        (volume.restrict (Ω ∩ B))) atTop (𝓝 0))
    (hlim_g : Tendsto (fun n ↦ lpNorm (fun x ↦ g x - ∇ (ψseq n : Euclid3 → ℝ) x)
        (ENNReal.ofReal q) (volume.restrict (Ω ∩ B))) atTop (𝓝 0)) :
    ∃ φseq : ℕ → 𝓓(⟨Ω ∩ B, hΩ.isOpen.inter hB⟩, ℝ),
      Tendsto (fun n ↦ lpNorm (fun x ↦ u x - φseq n x) p (volume.restrict (Ω ∩ B)))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ g x - ∇ (φseq n : Euclid3 → ℝ) x) p
        (volume.restrict (Ω ∩ B))) atTop (𝓝 0) := by
  let U : Opens Euclid3 := ⟨Ω ∩ B, hΩ.isOpen.inter hB⟩
  set μ := volume.restrict (Ω ∩ B)
  have hweak := hasWeakFDerivOn_top_indicator_of_W1q_approx (U := U) hU_fin hq1 hu_q hg_q
    ψseq hlim_u hlim_g
  let u_ind : Euclid3 → ℝ := (Ω ∩ B).indicator u
  let g_ind : Euclid3 → Euclid3 := (Ω ∩ B).indicator g
  have hu_top : MemLp u_ind p (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2 hu_p
  have hg_top : MemLp g_ind p (volume.restrict ((⊤ : Opens Euclid3) : Set Euclid3)) := by
    rw [Opens.coe_top, Measure.restrict_univ]
    exact (memLp_indicator_iff_restrict U.isOpen.measurableSet.nullMeasurableSet).2 hg_p
  have hweak_lp : HasWeakFDerivOn volume (⊤ : Opens Euclid3) (hu_top.toLp u_ind)
      (fun x ↦ innerSL ℝ ((hg_top.toLp g_ind) x)) :=
    (hweak.congr_ae hu_top.coeFn_toLp.symm).congr_ae_deriv
      (hg_top.coeFn_toLp.symm.mono fun x hx ↦ by
        change innerSL ℝ (g_ind x) = innerSL ℝ ((hg_top.toLp g_ind) x)
        rw [hx])
  let w_top : W1p volume (⊤ : Opens Euclid3) p :=
    W1p.mk (hu_top.toLp u_ind) (hg_top.toLp g_ind) hweak_lp
  have hw_val_ae : W1p.value w_top =ᵐ[volume] u_ind := by
    simpa only [w_top, W1p.value_mk, Opens.coe_top, Measure.restrict_univ] using
      hu_top.coeFn_toLp
  have hw_zero_Ω : ∀ᵐ x ∂volume, x ∉ Ω → W1p.value w_top x = 0 := by
    filter_upwards [hw_val_ae] with x hx hxΩ
    rw [hx]
    dsimp only [u_ind]
    exact indicator_of_notMem (s := Ω ∩ B) (fun hxU ↦ hxΩ hxU.1) _
  have hw_zero_K : ∀ᵐ x ∂volume, x ∉ K₀ → W1p.value w_top x = 0 := by
    have hu_zero_ae : ∀ᵐ x ∂volume, x ∈ Ω ∩ B → x ∉ K₀ → u x = 0 :=
      (ae_restrict_iff' U.isOpen.measurableSet).1 hu_zero
    filter_upwards [hw_val_ae, hu_zero_ae] with x hx hx_u hxK
    rw [hx]
    dsimp only [u_ind]
    by_cases hxU : x ∈ Ω ∩ B
    · rw [indicator_of_mem hxU, hx_u hxU hxK]
    · rw [indicator_of_notMem hxU]
  have hmem : W1p.restrictL (Omega := ⊤) (U := U) le_top w_top ∈ w1p0Submodule volume U p :=
    restrictL_mem_w1p0Submodule_of_vanishes_outside hΩ hB hK₀_cpt hK₀_sub hp hw_zero_Ω hw_zero_K
  obtain ⟨φseq, hval_lim, hgrd_lim⟩ :=
    exists_test_seq_of_mem_w1p0Submodule U
      (W1p.restrictL (Omega := ⊤) (U := U) le_top w_top) hmem
  have hwU_val_ae : W1p.value (W1p.restrictL (Omega := ⊤) (U := U) le_top w_top) =ᵐ[μ] u := by
    have h1 := W1p.value_restrictL_ae (mu := volume) (p := p) (U := U) le_top w_top
    filter_upwards [h1, ae_restrict_of_ae hw_val_ae,
      ae_restrict_mem U.isOpen.measurableSet] with x hx1 hx2 hxU
    rw [hx1, hx2]; dsimp only [u_ind]; rw [indicator_of_mem hxU]
  have hwU_grd_ae : W1p.gradient (W1p.restrictL (Omega := ⊤) (U := U) le_top w_top) =ᵐ[μ] g := by
    have h1 := W1p.gradient_restrictL_ae (mu := volume) (p := p) (U := U) le_top w_top
    have h2 : W1p.gradient w_top =ᵐ[volume] g_ind := by
      simpa only [w_top, W1p.gradient_mk, Opens.coe_top, Measure.restrict_univ] using
        hg_top.coeFn_toLp
    filter_upwards [h1, ae_restrict_of_ae h2, ae_restrict_mem U.isOpen.measurableSet] with
      x hx1 hx2 hxU
    rw [hx1, hx2]; dsimp only [g_ind]; rw [indicator_of_mem hxU]
  refine ⟨φseq, ?_, ?_⟩
  · refine hval_lim.congr fun n ↦ ?_
    rw [Lp.norm_def, lpNorm]
    congr 1
    refine eLpNorm_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        (W1p.value (W1p.restrictL (Omega := ⊤) (U := U) le_top w_top))
        (W1p.value (W1p.ofTestFunctionₗ volume U p (φseq n))),
      hwU_val_ae,
      W1p.value_ofTestFunctionₗ_ae (mu := volume) (Omega := U) (p := p) (φseq n)] with
      x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]
  · refine hgrd_lim.congr fun n ↦ ?_
    rw [Lp.norm_def, lpNorm]
    congr 1
    refine eLpNorm_congr_ae ?_
    have hgrad_phi : W1p.gradient (W1p.ofTestFunctionₗ volume U p (φseq n)) =ᵐ[μ]
        _root_.gradient (φseq n : Euclid3 → ℝ) := by
      rw [W1p.gradient_ofTestFunctionₗ]
      exact gradientTestFunctionLp_apply_ae (mu := volume) (Omega := U) p (φseq n)
    filter_upwards [Lp.coeFn_sub
        (W1p.gradient (W1p.restrictL (Omega := ⊤) (U := U) le_top w_top))
        (W1p.gradient (W1p.ofTestFunctionₗ volume U p (φseq n))),
      hwU_grd_ae, hgrad_phi] with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]

end ZeroTraceW1pApprox

section ComplexRadialCutoffCorollary

private lemma partialDerivReal_eq_gradient_inner (φ : Euclid3 → ℝ) (k : Fin 3) (x : Euclid3) :
    partialDerivReal k φ x = _root_.gradient φ x k := by
  have hinner : @inner ℝ Euclid3 _ (_root_.gradient φ x)
      (EuclideanSpace.single k (1 : ℝ)) = partialDerivReal k φ x := by
    rw [partialDerivReal_apply, inner_gradient_left]
  rw [EuclideanSpace.inner_single_right] at hinner
  simpa only [one_mul, mul_one, starRingEnd_apply, star_trivial] using hinner.symm

/-- Projecting a 3D complex velocity field with zero Dirichlet trace in `W^{1, q}` and `W^{1, 2}`
local regularity along any real-linear functional `L : ℂ →L[ℝ] ℝ` yields a real-valued
`W^{1, 2}_0(Ω_{3R})` approximating sequence for `χ_R * L (v · j)`. -/
private lemma exists_test_seq_linear_proj
    {Ω : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    {q R : ℝ} (hq1 : 1 < q) (hR : 0 < R)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (hv2 : MemLp v 2 (volume.restrict (truncatedDomain Ω (3 * R))))
    (hDv2 : MemLp Dv 2 (volume.restrict (truncatedDomain Ω (3 * R))))
    (j : Fin 3) (L : ℂ →L[ℝ] ℝ)
    (hL_test : ∀ Φ : Euclid3 → Vec3C,
      IsSmoothCompactVec3TestOn (truncatedDomain Ω (3 * R)) Φ →
      IsSmoothCompactSupportedOn (truncatedDomain Ω (3 * R)) (fun x ↦ L (Φ x j)) ∧
      ∀ k : Fin 3, ∀ x : Euclid3,
        partialDerivReal k (fun y ↦ L (Φ y j)) x = L (classicalGradVec3C Φ x (j, k))) :
    let Ω3R := truncatedDomain Ω (3 * R)
    let U : Opens Euclid3 := ⟨Ω3R, isOpen_truncatedDomain hΩ.isOpen (3 * R)⟩
    let μ := volume.restrict Ω3R
    let χ : Euclid3 → ℝ := radialCutoff R
    ∃ φseq : ℕ → 𝓓(U, ℝ),
      Tendsto (fun n ↦ lpNorm (fun x ↦ χ x * L (v x j) - φseq n x) 2 μ)
        atTop (𝓝 0) ∧
      ∀ k : Fin 3, Tendsto (fun n ↦ lpNorm (fun x ↦
        (L (v x j) * partialDerivReal k χ x + χ x * L (Dv x (j, k))) -
          partialDerivReal k (φseq n : Euclid3 → ℝ) x) 2 μ) atTop (𝓝 0) := by
  let Ω3R : Set Euclid3 := truncatedDomain Ω (3 * R)
  let B : Set Euclid3 := ball (0 : Euclid3) (3 * R)
  have hB : IsOpen B := isOpen_ball
  have hΩ3R_eq : Ω ∩ B = Ω3R := by
    ext x; simp [Ω3R, B, mem_truncatedDomain]
  let U : Opens Euclid3 := ⟨Ω ∩ B, hΩ.isOpen.inter hB⟩
  set μ := volume.restrict Ω3R
  let χ : Euclid3 → ℝ := radialCutoff R
  have hU_fin : volume (Ω ∩ B) < (∞ : ℝ≥0∞) := by
    rw [hΩ3R_eq]; exact volume_truncatedDomain_lt_top Ω (3 * R)
  have hχ_scs : IsSmoothCompactSupportedOn B χ :=
    ⟨hasCompactSupport_radialCutoff hR, contDiff_radialCutoff R,
      (tsupport_radialCutoff_subset hR).trans (closedBall_subset_ball (by linarith))⟩
  obtain ⟨C₁, _, _, _, hχ_db⟩ := exists_deriv_bounds_radialCutoff
  let u : Euclid3 → ℝ := fun x ↦ χ x * L (v x j)
  let g : Euclid3 → Euclid3 := fun x ↦ WithLp.toLp 2 fun k : Fin 3 ↦
    L (v x j) * partialDerivReal k χ x + χ x * L (Dv x (j, k))
  have hproj_memLp : ∀ {p : ℝ≥0∞},
      MemLp v p μ → MemLp Dv p μ → MemLp u p μ ∧ MemLp g p μ := fun {p} hv_p hDv_p ↦ by
    have hvL : MemLp (fun x ↦ L (v x j)) p μ := L.comp_memLp' (memLp_piLp_comp hv_p j)
    have hDvL (k : Fin 3) : MemLp (fun x ↦ L (Dv x (j, k))) p μ :=
      L.comp_memLp' (memLp_piLp_comp hDv_p (j, k))
    have hu_mem : MemLp u p μ :=
      hvL.mono (hχ_scs.2.1.continuous.aestronglyMeasurable.mul hvL.aestronglyMeasurable)
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
            abs_of_nonneg (radialCutoff_nonneg R x)]
          exact mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one R x))
    have hg_comp (k : Fin 3) : MemLp (fun x ↦ g x k) p μ := by
      have h1 : MemLp (fun x ↦ L (v x j) * partialDerivReal k χ x) p μ :=
        (hvL.const_mul (C₁ / R)).mono
          (hvL.aestronglyMeasurable.mul
            (hχ_scs.partialDerivReal k).2.1.continuous.aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ C₁ / R), mul_comm (C₁ / R)]
            exact mul_le_mul_of_nonneg_left ((hχ_db hR x).1 k) (abs_nonneg _))
      have h2 : MemLp (fun x ↦ χ x * L (Dv x (j, k))) p μ :=
        (hDvL k).mono
          (hχ_scs.2.1.continuous.aestronglyMeasurable.mul (hDvL k).aestronglyMeasurable)
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
              abs_of_nonneg (radialCutoff_nonneg R x)]
            exact mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one R x))
      exact h1.add h2
    have hmeas : AEStronglyMeasurable g μ :=
      (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
        (aestronglyMeasurable_iff_aemeasurable.2
          (AEMeasurable.of_eval fun k ↦ (hg_comp k).aestronglyMeasurable.aemeasurable))
    have hsum : MemLp (fun x ↦ ∑ k : Fin 3, ‖g x k‖) p μ :=
      memLp_finsetSum Finset.univ fun k _ ↦ (hg_comp k).norm
    exact ⟨hu_mem, hsum.mono' hmeas (ae_of_all _ fun x ↦ piLp2_norm_le_sum (g x))⟩
  obtain ⟨hu_2, hg_2⟩ := hproj_memLp hv2 hDv2
  obtain ⟨hv_q, hDv_q, happrox⟩ := htrace (3 * R) (by positivity)
  obtain ⟨hu_q, hg_q⟩ := hproj_memLp hv_q hDv_q
  obtain ⟨Φseq, hΦ_test, hlim⟩ := happrox χ hχ_scs
  let ψseq : ℕ → 𝓓(U, ℝ) := fun n ↦
    let hL := (hL_test (Φseq n) (hΦ_test n)).1
    ⟨fun x ↦ L (Φseq n x j), hL.2.1, hL.1, hL.2.2.trans hΩ3R_eq.symm.subset⟩
  have hlimV : Tendsto (fun n ↦ lpNorm (fun x ↦ (χ x : ℂ) • v x - Φseq n x)
      (ENNReal.ofReal q) μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun _ ↦ le_add_of_nonneg_right lpNorm_nonneg) hlim
  have hlimG : Tendsto (fun n ↦ lpNorm (fun x ↦
      WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
        v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
      classicalGradVec3C (Φseq n) x) (ENNReal.ofReal q) μ) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun _ ↦ le_add_of_nonneg_left lpNorm_nonneg) hlim
  have hlim_u : Tendsto (fun n ↦ lpNorm (fun x ↦ u x - ψseq n x)
      (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_)
      (by simpa [mul_zero] using hlimV.const_mul ‖L‖)
    have hL_diff : ∀ x, u x - ψseq n x = L (((χ x : ℂ) • v x - Φseq n x) j) := fun x ↦ by
      change χ x * L (v x j) - L (Φseq n x j) = L (((χ x : ℂ) • v x - Φseq n x) j)
      rw [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, ← Complex.real_smul, map_sub, map_smul,
        smul_eq_mul]
    have hmeas : AEStronglyMeasurable (fun x ↦ u x - ψseq n x) μ :=
      hu_q.aestronglyMeasurable.sub (ψseq n).continuous.aestronglyMeasurable
    have hmem_err : MemLp (fun x ↦ (χ x : ℂ) • v x - Φseq n x) (ENNReal.ofReal q) μ :=
      (hv_q.mono ((Complex.continuous_ofReal.comp hχ_scs.2.1.continuous).aestronglyMeasurable.smul
        hv_q.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
          change ‖(χ x : ℂ) • v x‖ ≤ ‖v x‖
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (radialCutoff_nonneg R x)]
          exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one R x))).sub
        (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) (ENNReal.ofReal q)).1
    have hle : eLpNorm (fun x ↦ u x - ψseq n x) (ENNReal.ofReal q) μ ≤
        eLpNorm (fun x ↦ ‖L‖ * ‖(χ x : ℂ) • v x - Φseq n x‖) (ENNReal.ofReal q) μ :=
      eLpNorm_mono_ae hmeas (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, hL_diff x]
        exact ((L.le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ j) (norm_nonneg L))).trans
          (Real.le_norm_self _))
    have hle_smul : eLpNorm (fun x ↦ ‖L‖ * ‖(χ x : ℂ) • v x - Φseq n x‖)
        (ENNReal.ofReal q) μ =
        ENNReal.ofReal ‖L‖ *
          eLpNorm (fun x ↦ (χ x : ℂ) • v x - Φseq n x) (ENNReal.ofReal q) μ := by
      have h1 : (fun x ↦ ‖L‖ * ‖(χ x : ℂ) • v x - Φseq n x‖) =
          ‖L‖ • fun x ↦ ‖(χ x : ℂ) • v x - Φseq n x‖ := rfl
      rw [h1, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (norm_nonneg L),
        eLpNorm_norm _ hmem_err.aestronglyMeasurable]
    rw [hle_smul] at hle
    have hfin_rhs : ENNReal.ofReal ‖L‖ *
        eLpNorm (fun x ↦ (χ x : ℂ) • v x - Φseq n x) (ENNReal.ofReal q) μ ≠ (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem_err.eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono hfin_rhs hle
    simpa [lpNorm, ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg L)] using hto
  have hlim_g : Tendsto (fun n ↦ lpNorm (fun x ↦ g x - ∇ (ψseq n : Euclid3 → ℝ) x)
      (ENNReal.ofReal q) μ) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_)
      (by simpa [mul_zero] using hlimG.const_mul (3 * ‖L‖))
    have hmeas : AEStronglyMeasurable (fun x ↦ g x - ∇ (ψseq n : Euclid3 → ℝ) x) μ :=
      hg_q.aestronglyMeasurable.sub
        (ContDiff.continuous_gradient (ψseq n).contDiff (by simp)).aestronglyMeasurable
    have hmem_err : MemLp (fun x ↦
        WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
        classicalGradVec3C (Φseq n) x) (ENNReal.ofReal q) μ := by
      have hcomp (p : Fin 3 × Fin 3) : MemLp (fun x ↦
          v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p)
          (ENNReal.ofReal q) μ := by
        have ha : MemLp (fun x ↦ v x p.1 * (partialDerivReal p.2 χ x : ℂ))
            (ENNReal.ofReal q) μ :=
          ((memLp_piLp_comp hv_q p.1).norm.const_mul (C₁ / R)).mono'
            ((memLp_piLp_comp hv_q p.1).aestronglyMeasurable.mul
              (Complex.continuous_ofReal.comp
                (hχ_scs.partialDerivReal p.2).2.1.continuous).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_comm (C₁ / R)]
              exact mul_le_mul_of_nonneg_left ((hχ_db hR x).1 p.2) (norm_nonneg _))
        have hb : MemLp (fun x ↦ (χ x : ℂ) * Dv x p) (ENNReal.ofReal q) μ :=
          (memLp_piLp_comp hDv_q p).mono
            ((Complex.continuous_ofReal.comp hχ_scs.2.1.continuous).aestronglyMeasurable.mul
              (memLp_piLp_comp hDv_q p).aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
                abs_of_nonneg (radialCutoff_nonneg R x)]
              exact mul_le_of_le_one_left (norm_nonneg _) (radialCutoff_le_one R x))
        exact ha.add hb
      have hmeas_g : AEStronglyMeasurable (fun x ↦ WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) μ :=
        (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
          (aestronglyMeasurable_iff_aemeasurable.2
            (AEMeasurable.of_eval fun p ↦ (hcomp p).aestronglyMeasurable.aemeasurable))
      have h1 := (memLp_finsetSum Finset.univ fun p _ ↦ (hcomp p).norm).mono' hmeas_g
        (ae_of_all _ fun x ↦ piLp2_norm_le_sum (WithLp.toLp 2 fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p))
      exact h1.sub (memLp_of_isSmoothCompactVec3TestOn_lp (hΦ_test n) (ENNReal.ofReal q)).2.1
    have hpt : ∀ x, ‖g x - ∇ (ψseq n : Euclid3 → ℝ) x‖ ≤
        (3 * ‖L‖) * ‖WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
          classicalGradVec3C (Φseq n) x‖ := fun x ↦ by
      have hψ_coe : (ψseq n : Euclid3 → ℝ) = fun y ↦ L (Φseq n y j) := rfl
      have hpd_diff : ∀ k : Fin 3, (g x - ∇ (ψseq n : Euclid3 → ℝ) x) k =
          L ((WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
            v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
            classicalGradVec3C (Φseq n) x) (j, k)) := fun k ↦ by
        rw [PiLp.sub_apply, WithLp.ofLp_toLp, ← partialDerivReal_eq_gradient_inner, hψ_coe,
          (hL_test (Φseq n) (hΦ_test n)).2 k x, PiLp.sub_apply, WithLp.ofLp_toLp, map_sub,
          map_add, mul_comm (v x j), ← Complex.real_smul, map_smul, smul_eq_mul,
          mul_comm (L (v x j)), ← Complex.real_smul, map_smul, smul_eq_mul]
      calc ‖g x - ∇ (ψseq n : Euclid3 → ℝ) x‖
          ≤ ∑ k : Fin 3, ‖(g x - ∇ (ψseq n : Euclid3 → ℝ) x) k‖ := piLp2_norm_le_sum _
        _ ≤ ∑ _k : Fin 3, ‖L‖ * ‖WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
              v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
              classicalGradVec3C (Φseq n) x‖ :=
            Finset.sum_le_sum fun k _ ↦ by
              rw [hpd_diff k, Real.norm_eq_abs]
              exact (L.le_opNorm _).trans
                (mul_le_mul_of_nonneg_left (PiLp.norm_apply_le _ (j, k)) (norm_nonneg L))
        _ = (3 * ‖L‖) * ‖WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
              v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
              classicalGradVec3C (Φseq n) x‖ := by
            simp [Finset.sum_const]; ring
    have hle : eLpNorm (fun x ↦ g x - ∇ (ψseq n : Euclid3 → ℝ) x) (ENNReal.ofReal q) μ ≤
        ENNReal.ofReal (3 * ‖L‖) * eLpNorm (fun x ↦
          WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
            v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
          classicalGradVec3C (Φseq n) x) (ENNReal.ofReal q) μ := by
      have h1 := eLpNorm_mono_ae (p := ENNReal.ofReal q) hmeas
        (ae_of_all _ fun x ↦ (hpt x).trans (Real.le_norm_self _))
      have h2 : (fun x ↦ (3 * ‖L‖) * ‖WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
            v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
          classicalGradVec3C (Φseq n) x‖) =
          (3 * ‖L‖) • fun x ↦ ‖WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
            v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
          classicalGradVec3C (Φseq n) x‖ := rfl
      rw [h2, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (by positivity : 0 ≤ 3 * ‖L‖),
        eLpNorm_norm _ hmem_err.aestronglyMeasurable] at h1
      exact h1
    have hfin_rhs : ENNReal.ofReal (3 * ‖L‖) * eLpNorm (fun x ↦
        WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
        classicalGradVec3C (Φseq n) x) (ENNReal.ofReal q) μ ≠ (∞ : ℝ≥0∞) :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmem_err.eLpNorm_lt_top.ne
    have hto := ENNReal.toReal_mono hfin_rhs hle
    simpa [lpNorm, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * ‖L‖)] using hto
  have hu_zero : ∀ᵐ x ∂volume.restrict (Ω ∩ B),
      x ∉ closedBall (0 : Euclid3) (2 * R) → u x = 0 := by
    filter_upwards with x hxB
    dsimp only [u, χ]
    have hnot_ts : x ∉ tsupport (radialCutoff R) :=
      fun hm ↦ hxB (tsupport_radialCutoff_subset hR hm)
    rw [image_eq_zero_of_notMem_tsupport hnot_ts, zero_mul]
  have hμ_eq : volume.restrict (Ω ∩ B) = μ := by rw [hΩ3R_eq]
  obtain ⟨φseq_inter, hval_lim, hgrd_lim⟩ :=
    exists_smoothCompact_W1p_approx_of_W1q_approx hΩ hB hU_fin
      (isCompact_closedBall (0 : Euclid3) (2 * R))
      (closedBall_subset_ball (by linarith)) hq1.le
      (ENNReal.ofNat_ne_top (n := 2)) (by rwa [hμ_eq]) (by rwa [hμ_eq])
      hu_zero (by rwa [hμ_eq]) (by rwa [hμ_eq]) ψseq
      (by simpa only [hμ_eq] using hlim_u) (by simpa only [hμ_eq] using hlim_g)
  let φseq : ℕ → 𝓓(⟨Ω3R, isOpen_truncatedDomain hΩ.isOpen (3 * R)⟩, ℝ) := fun n ↦
    ⟨(φseq_inter n : Euclid3 → ℝ), (φseq_inter n).contDiff, (φseq_inter n).hasCompactSupport,
      (φseq_inter n).tsupport_subset.trans hΩ3R_eq.subset⟩
  have hφ_eq : ∀ n, (φseq n : Euclid3 → ℝ) = (φseq_inter n : Euclid3 → ℝ) := fun _ ↦ rfl
  have hval_lim' : Tendsto (fun n ↦ lpNorm (fun x ↦ χ x * L (v x j) - φseq n x) 2 μ)
      atTop (𝓝 0) := by
    simpa only [u, hμ_eq, hφ_eq] using hval_lim
  have hgrd_lim' : Tendsto (fun n ↦ lpNorm (fun x ↦ g x - ∇ (φseq n : Euclid3 → ℝ) x) 2 μ)
      atTop (𝓝 0) := by
    simpa only [hμ_eq, hφ_eq] using hgrd_lim
  refine ⟨φseq, hval_lim', fun k ↦ ?_⟩
  refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hgrd_lim'
  have hcomp_eq : (fun x ↦ (L (v x j) * partialDerivReal k χ x + χ x * L (Dv x (j, k))) -
        partialDerivReal k (φseq n : Euclid3 → ℝ) x) =
      fun x ↦ (g x - ∇ (φseq n : Euclid3 → ℝ) x) k := by
    ext x
    dsimp only [g]
    rw [PiLp.sub_apply, WithLp.ofLp_toLp,
      partialDerivReal_eq_gradient_inner (φseq n : Euclid3 → ℝ) k x]
  rw [hcomp_eq]
  have hmeas_g : AEStronglyMeasurable (fun x ↦ g x - ∇ (φseq n : Euclid3 → ℝ) x) μ :=
    hg_2.aestronglyMeasurable.sub
      (ContDiff.continuous_gradient (φseq n).contDiff (by simp)).aestronglyMeasurable
  have hmeas_k : AEStronglyMeasurable (fun x ↦ (g x - ∇ (φseq n : Euclid3 → ℝ) x) k) μ :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) k).comp_aestronglyMeasurable hmeas_g
  have hgrad_mem : MemLp (∇ (φseq n : Euclid3 → ℝ)) 2 μ :=
    ((ContDiff.continuous_gradient (φseq n).contDiff (by simp)).memLp_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (φseq n).hasCompactSupport.isCompact
        fun x hx ↦ by
          by_contra hnot
          have hev : (φseq n : Euclid3 → ℝ) =ᶠ[𝓝 x] 0 := by
            filter_upwards
              [(isClosed_tsupport (φseq n : Euclid3 → ℝ)).isOpen_compl.mem_nhds hnot] with
                y hy
            exact image_eq_zero_of_notMem_tsupport hy
          exact hx (hev.gradient_eq.trans (gradient_fun_const x (0 : ℝ)))))
    |>.mono_measure Measure.restrict_le_self
  exact ENNReal.toReal_mono (hg_2.sub hgrad_mem).eLpNorm_lt_top.ne
    (eLpNorm_mono_ae hmeas_k (ae_of_all _ fun x ↦ PiLp.norm_apply_le _ k))

/-- **Smooth $W^{1, 2}_0(\Omega_{3R})$ approximation of radial cutoffs**: for any $C^{1, 1}$
exterior domain $\Omega \subset \mathbb{R}^3$, any $q > 1$, any $R > 0$, and any field
$(v, Dv)$ having zero Dirichlet trace in $W^{1, q}$ on $\Omega$ and belonging to
$W^{1, 2}(\Omega_{3R})$, there is a sequence of smooth compactly supported test fields
$\Phi_n \in C_c^\infty(\Omega_{3R}; \mathbb{C}^3)$ converging in $W^{1, 2}(\Omega_{3R})$ to
$\chi_R v$ (where $\chi_R = \mathrm{radialCutoff}\,R$). -/
public theorem exists_smoothCompact_W12_approx_radialCutoff
    {Ω : Set Euclid3} (hΩ : IsExteriorCkHolderDomain 1 1 Ω)
    {q R : ℝ} (hq1 : 1 < q) (hR : 0 < R)
    {v : Euclid3 → Vec3C} {Dv : Euclid3 → Mat3C}
    (htrace : HasZeroDirichletTraceOn Ω q v Dv)
    (hv2 : MemLp v 2 (volume.restrict (truncatedDomain Ω (3 * R))))
    (hDv2 : MemLp Dv 2 (volume.restrict (truncatedDomain Ω (3 * R)))) :
    ∃ Φseq : ℕ → Euclid3 → Vec3C,
      (∀ n, IsSmoothCompactVec3TestOn (truncatedDomain Ω (3 * R)) (Φseq n)) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦ (radialCutoff R x : ℂ) • v x - Φseq n x) 2
          (volume.restrict (truncatedDomain Ω (3 * R))))
        atTop (𝓝 0) ∧
      Tendsto (fun n ↦ lpNorm (fun x ↦
        WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 (radialCutoff R) x : ℂ) +
            (radialCutoff R x : ℂ) * Dv x p) -
        classicalGradVec3C (Φseq n) x) 2 (volume.restrict (truncatedDomain Ω (3 * R))))
        atTop (𝓝 0) := by
  let Ω3R : Set Euclid3 := truncatedDomain Ω (3 * R)
  set μ := volume.restrict Ω3R
  let χ : Euclid3 → ℝ := radialCutoff R
  have hre : ∀ j : Fin 3,
      ∃ φseq : ℕ → 𝓓(⟨Ω3R, isOpen_truncatedDomain hΩ.isOpen (3 * R)⟩, ℝ),
        Tendsto (fun n ↦ lpNorm (fun x ↦ χ x * (v x j).re - φseq n x) 2 μ) atTop (𝓝 0) ∧
        ∀ k : Fin 3, Tendsto (fun n ↦ lpNorm (fun x ↦
          ((v x j).re * partialDerivReal k χ x + χ x * (Dv x (j, k)).re) -
            partialDerivReal k (φseq n : Euclid3 → ℝ) x) 2 μ) atTop (𝓝 0) := fun j ↦
    exists_test_seq_linear_proj hΩ hq1 hR htrace hv2 hDv2 j Complex.reCLM
      fun Φ hΦ ↦ ⟨(hΦ j).1, fun k x ↦ by simp [classicalGradVec3C_apply]⟩
  have him : ∀ j : Fin 3,
      ∃ φseq : ℕ → 𝓓(⟨Ω3R, isOpen_truncatedDomain hΩ.isOpen (3 * R)⟩, ℝ),
        Tendsto (fun n ↦ lpNorm (fun x ↦ χ x * (v x j).im - φseq n x) 2 μ) atTop (𝓝 0) ∧
        ∀ k : Fin 3, Tendsto (fun n ↦ lpNorm (fun x ↦
          ((v x j).im * partialDerivReal k χ x + χ x * (Dv x (j, k)).im) -
            partialDerivReal k (φseq n : Euclid3 → ℝ) x) 2 μ) atTop (𝓝 0) := fun j ↦
    exists_test_seq_linear_proj hΩ hq1 hR htrace hv2 hDv2 j Complex.imCLM
      fun Φ hΦ ↦ ⟨(hΦ j).2, fun k x ↦ by simp [classicalGradVec3C_apply]⟩
  choose φ_re hre_val hre_grd using hre
  choose φ_im him_val him_grd using him
  let Φseq : ℕ → Euclid3 → Vec3C := fun n x ↦
    WithLp.toLp 2 fun j : Fin 3 ↦ (⟨φ_re j n x, φ_im j n x⟩ : ℂ)
  refine ⟨Φseq, fun n j ↦ ?_, ?_, ?_⟩
  · refine ⟨⟨(φ_re j n).hasCompactSupport, (φ_re j n).contDiff, (φ_re j n).tsupport_subset⟩,
      ⟨(φ_im j n).hasCompactSupport, (φ_im j n).contDiff, (φ_im j n).tsupport_subset⟩⟩
  · have hsum_lim : Tendsto (fun n ↦ ∑ j : Fin 3,
        (lpNorm (fun x ↦ χ x * (v x j).re - φ_re j n x) 2 μ +
          lpNorm (fun x ↦ χ x * (v x j).im - φ_im j n x) 2 μ)) atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun j _ ↦ by
        simpa only [add_zero] using (hre_val j).add (him_val j)
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hsum_lim
    have hmem_re (j : Fin 3) :
        MemLp (fun x ↦ χ x * (v x j).re - φ_re j n x) 2 μ := by
      have h1 : MemLp (fun x ↦ χ x * (v x j).re) 2 μ :=
        (Complex.reCLM.comp_memLp' (memLp_piLp_comp hv2 j)).mono
          ((contDiff_radialCutoff R).continuous.aestronglyMeasurable.mul
            (Complex.continuous_re.comp_aestronglyMeasurable
              (memLp_piLp_comp hv2 j).aestronglyMeasurable))
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
              abs_of_nonneg (radialCutoff_nonneg R x)]
            exact mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one R x))
      have h2 : MemLp (fun x ↦ (φ_re j n : Euclid3 → ℝ) x) 2 μ :=
        (φ_re j n).continuous.memLp_of_hasCompactSupport (φ_re j n).hasCompactSupport
          |>.mono_measure Measure.restrict_le_self
      exact h1.sub h2
    have hmem_im (j : Fin 3) :
        MemLp (fun x ↦ χ x * (v x j).im - φ_im j n x) 2 μ := by
      have h1 : MemLp (fun x ↦ χ x * (v x j).im) 2 μ :=
        (Complex.imCLM.comp_memLp' (memLp_piLp_comp hv2 j)).mono
          ((contDiff_radialCutoff R).continuous.aestronglyMeasurable.mul
            (Complex.continuous_im.comp_aestronglyMeasurable
              (memLp_piLp_comp hv2 j).aestronglyMeasurable))
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
              abs_of_nonneg (radialCutoff_nonneg R x)]
            exact mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one R x))
      have h2 : MemLp (fun x ↦ (φ_im j n : Euclid3 → ℝ) x) 2 μ :=
        (φ_im j n).continuous.memLp_of_hasCompactSupport (φ_im j n).hasCompactSupport
          |>.mono_measure Measure.restrict_le_self
      exact h1.sub h2
    have hpt : ∀ x : Euclid3, ‖(χ x : ℂ) • v x - Φseq n x‖ ≤
        ∑ j : Fin 3, (‖χ x * (v x j).re - φ_re j n x‖ +
          ‖χ x * (v x j).im - φ_im j n x‖) := fun x ↦ by
      calc ‖(χ x : ℂ) • v x - Φseq n x‖
          ≤ ∑ j : Fin 3, ‖((χ x : ℂ) • v x - Φseq n x) j‖ := piLp2_norm_le_sum _
        _ ≤ ∑ j : Fin 3, (‖χ x * (v x j).re - φ_re j n x‖ +
              ‖χ x * (v x j).im - φ_im j n x‖) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hz : ((χ x : ℂ) • v x - Φseq n x) j =
                (((χ x * (v x j).re - φ_re j n x : ℝ) : ℂ) +
                  Complex.I * ((χ x * (v x j).im - φ_im j n x : ℝ) : ℂ)) := by
              apply Complex.ext <;> simp [Φseq]
            rw [hz]
            calc ‖((χ x * (v x j).re - φ_re j n x : ℝ) : ℂ) +
                    Complex.I * ((χ x * (v x j).im - φ_im j n x : ℝ) : ℂ)‖
                ≤ ‖((χ x * (v x j).re - φ_re j n x : ℝ) : ℂ)‖ +
                    ‖Complex.I * ((χ x * (v x j).im - φ_im j n x : ℝ) : ℂ)‖ :=
                  norm_add_le _ _
              _ = ‖χ x * (v x j).re - φ_re j n x‖ +
                    ‖χ x * (v x j).im - φ_im j n x‖ := by
                  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
    have hmeas_v : AEStronglyMeasurable (fun x ↦ (χ x : ℂ) • v x - Φseq n x) μ := by
      have h1 : AEStronglyMeasurable (fun x ↦ (χ x : ℂ) • v x) μ :=
        (Complex.continuous_ofReal.comp
          (contDiff_radialCutoff R).continuous).aestronglyMeasurable.smul
          hv2.aestronglyMeasurable
      have h2 : Continuous (Φseq n) :=
        (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j ↦
          (Complex.continuous_ofReal.comp (φ_re j n).continuous).add
            ((continuous_const (y := Complex.I)).mul
              (Complex.continuous_ofReal.comp (φ_im j n).continuous))
            |>.congr fun x ↦ by apply Complex.ext <;> simp)
      exact h1.sub h2.aestronglyMeasurable
    have hnorm_sum_le : eLpNorm (fun x ↦ (χ x : ℂ) • v x - Φseq n x) 2 μ ≤
        ∑ j : Fin 3, (eLpNorm (fun x ↦ χ x * (v x j).re - φ_re j n x) 2 μ +
          eLpNorm (fun x ↦ χ x * (v x j).im - φ_im j n x) 2 μ) :=
      (eLpNorm_mono_ae hmeas_v (ae_of_all _ fun x ↦ (hpt x).trans (le_abs_self _))).trans
        (eLpNorm_sum_add_norm_le
          (fun j ↦ (hmem_re j).aestronglyMeasurable)
          (fun j ↦ (hmem_im j).aestronglyMeasurable))
    have hfin_rhs : ∑ j : Fin 3, (eLpNorm (fun x ↦ χ x * (v x j).re - φ_re j n x) 2 μ +
        eLpNorm (fun x ↦ χ x * (v x j).im - φ_im j n x) 2 μ) ≠ (∞ : ℝ≥0∞) :=
      ENNReal.sum_ne_top.2 fun j _ ↦
        ENNReal.add_ne_top.2 ⟨(hmem_re j).eLpNorm_lt_top.ne, (hmem_im j).eLpNorm_lt_top.ne⟩
    have hto := ENNReal.toReal_mono hfin_rhs hnorm_sum_le
    rw [ENNReal.toReal_sum fun j _ ↦ ENNReal.add_ne_top.2
      ⟨(hmem_re j).eLpNorm_lt_top.ne, (hmem_im j).eLpNorm_lt_top.ne⟩] at hto
    simpa only [lpNorm, ENNReal.toReal_add (hmem_re _).eLpNorm_lt_top.ne
      (hmem_im _).eLpNorm_lt_top.ne] using hto
  · obtain ⟨C₁, _, _, _, hχ_db⟩ := exists_deriv_bounds_radialCutoff
    have hsum_lim : Tendsto (fun n ↦ ∑ p : Fin 3 × Fin 3,
        (lpNorm (fun x ↦ ((v x p.1).re * partialDerivReal p.2 χ x +
            χ x * (Dv x p).re) -
              partialDerivReal p.2 (φ_re p.1 n : Euclid3 → ℝ) x) 2 μ +
          lpNorm (fun x ↦ ((v x p.1).im * partialDerivReal p.2 χ x +
            χ x * (Dv x p).im) -
              partialDerivReal p.2 (φ_im p.1 n : Euclid3 → ℝ) x) 2 μ))
        atTop (𝓝 0) :=
      tendsto_finset_sum_zero Finset.univ fun p _ ↦ by
        simpa only [add_zero] using (hre_grd p.1 p.2).add (him_grd p.1 p.2)
    refine squeeze_zero (fun _ ↦ lpNorm_nonneg) (fun n ↦ ?_) hsum_lim
    have hmem_part (p : Fin 3 × Fin 3) (L : ℂ →L[ℝ] ℝ)
        (φ : 𝓓(⟨Ω3R, isOpen_truncatedDomain hΩ.isOpen (3 * R)⟩, ℝ)) :
        MemLp (fun x ↦ (L (v x p.1) * partialDerivReal p.2 χ x +
            χ x * L (Dv x p)) - partialDerivReal p.2 (φ : Euclid3 → ℝ) x) 2 μ := by
      have hv_p : MemLp (fun x ↦ L (v x p.1)) 2 μ :=
        L.comp_memLp' (memLp_piLp_comp hv2 p.1)
      have hDv_p : MemLp (fun x ↦ L (Dv x p)) 2 μ :=
        L.comp_memLp' (memLp_piLp_comp hDv2 p)
      have h1 : MemLp (fun x ↦ L (v x p.1) * partialDerivReal p.2 χ x) 2 μ :=
        (hv_p.const_mul (C₁ / R)).mono
          (hv_p.aestronglyMeasurable.mul
            ((contDiff_partialDerivReal p.2 (contDiff_radialCutoff R)).continuous
              |>.aestronglyMeasurable))
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, abs_mul,
              abs_of_nonneg (by positivity : 0 ≤ C₁ / R), mul_comm (C₁ / R)]
            exact mul_le_mul_of_nonneg_left ((hχ_db hR x).1 p.2) (abs_nonneg _))
      have h2 : MemLp (fun x ↦ χ x * L (Dv x p)) 2 μ :=
        hDv_p.mono ((contDiff_radialCutoff R).continuous.aestronglyMeasurable.mul
          hDv_p.aestronglyMeasurable) (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
              abs_of_nonneg (radialCutoff_nonneg R x)]
            exact mul_le_of_le_one_left (abs_nonneg _) (radialCutoff_le_one R x))
      have h3_scs : IsSmoothCompactSupportedOn Ω3R (φ : Euclid3 → ℝ) :=
        ⟨φ.hasCompactSupport, φ.contDiff, φ.tsupport_subset⟩
      have h3 : MemLp (partialDerivReal p.2 (φ : Euclid3 → ℝ)) 2 μ :=
        ((h3_scs.partialDerivReal p.2).2.1.continuous.memLp_of_hasCompactSupport
          (h3_scs.partialDerivReal p.2).1).mono_measure Measure.restrict_le_self
      exact (h1.add h2).sub h3
    have hpt : ∀ x : Euclid3,
        ‖WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
            v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
          classicalGradVec3C (Φseq n) x‖ ≤
        ∑ p : Fin 3 × Fin 3,
          (‖((v x p.1).re * partialDerivReal p.2 χ x + χ x * (Dv x p).re) -
              partialDerivReal p.2 (φ_re p.1 n : Euclid3 → ℝ) x‖ +
            ‖((v x p.1).im * partialDerivReal p.2 χ x + χ x * (Dv x p).im) -
              partialDerivReal p.2 (φ_im p.1 n : Euclid3 → ℝ) x‖) := fun x ↦ by
      calc ‖WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
              v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
            classicalGradVec3C (Φseq n) x‖
          ≤ ∑ p : Fin 3 × Fin 3,
              ‖(WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
                v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
                classicalGradVec3C (Φseq n) x) p‖ := piLp2_norm_le_sum _
        _ ≤ ∑ p : Fin 3 × Fin 3,
              (‖((v x p.1).re * partialDerivReal p.2 χ x + χ x * (Dv x p).re) -
                  partialDerivReal p.2 (φ_re p.1 n : Euclid3 → ℝ) x‖ +
                ‖((v x p.1).im * partialDerivReal p.2 χ x + χ x * (Dv x p).im) -
                  partialDerivReal p.2 (φ_im p.1 n : Euclid3 → ℝ) x‖) := by
            refine Finset.sum_le_sum fun p _ ↦ ?_
            set reE : ℝ := ((v x p.1).re * partialDerivReal p.2 χ x + χ x * (Dv x p).re) -
              partialDerivReal p.2 (φ_re p.1 n : Euclid3 → ℝ) x
            set imE : ℝ := ((v x p.1).im * partialDerivReal p.2 χ x + χ x * (Dv x p).im) -
              partialDerivReal p.2 (φ_im p.1 n : Euclid3 → ℝ) x
            have hz : (WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
                  v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
                  classicalGradVec3C (Φseq n) x) p =
                ((reE : ℂ) + Complex.I * (imE : ℂ)) := by
              apply Complex.ext <;> simp [reE, imE, Φseq, classicalGradVec3C_apply]
            rw [hz]
            calc ‖(reE : ℂ) + Complex.I * (imE : ℂ)‖
                ≤ ‖(reE : ℂ)‖ + ‖Complex.I * (imE : ℂ)‖ := norm_add_le _ _
              _ = ‖reE‖ + ‖imE‖ := by
                  rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real]
    have hmem_re (p : Fin 3 × Fin 3) :
        MemLp (fun x ↦ ((v x p.1).re * partialDerivReal p.2 χ x + χ x * (Dv x p).re) -
          partialDerivReal p.2 (φ_re p.1 n : Euclid3 → ℝ) x) 2 μ :=
      hmem_part p Complex.reCLM (φ_re p.1 n)
    have hmem_im (p : Fin 3 × Fin 3) :
        MemLp (fun x ↦ ((v x p.1).im * partialDerivReal p.2 χ x + χ x * (Dv x p).im) -
          partialDerivReal p.2 (φ_im p.1 n : Euclid3 → ℝ) x) 2 μ :=
      hmem_part p Complex.imCLM (φ_im p.1 n)
    have hmeas_g : AEStronglyMeasurable (fun x ↦
        WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
          v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
        classicalGradVec3C (Φseq n) x) μ := by
      have hmeas_p (p : Fin 3 × Fin 3) : AEStronglyMeasurable (fun x ↦
          (WithLp.toLp 2 (fun q : Fin 3 × Fin 3 ↦
            v x q.1 * (partialDerivReal q.2 χ x : ℂ) + (χ x : ℂ) * Dv x q) -
            classicalGradVec3C (Φseq n) x) p) μ := by
        have heq : (fun x ↦ (WithLp.toLp 2 (fun q : Fin 3 × Fin 3 ↦
              v x q.1 * (partialDerivReal q.2 χ x : ℂ) + (χ x : ℂ) * Dv x q) -
              classicalGradVec3C (Φseq n) x) p) = fun x ↦
            (((((v x p.1).re * partialDerivReal p.2 χ x + χ x * (Dv x p).re) -
                partialDerivReal p.2 (φ_re p.1 n : Euclid3 → ℝ) x : ℝ) : ℂ) +
              Complex.I * ((((v x p.1).im * partialDerivReal p.2 χ x + χ x * (Dv x p).im) -
                partialDerivReal p.2 (φ_im p.1 n : Euclid3 → ℝ) x : ℝ) : ℂ)) := by
          funext x; apply Complex.ext <;> simp [Φseq, classicalGradVec3C_apply]
        rw [heq]
        exact (Complex.continuous_ofReal.comp_aestronglyMeasurable
            (hmem_re p).aestronglyMeasurable).add
          (aestronglyMeasurable_const.mul
            (Complex.continuous_ofReal.comp_aestronglyMeasurable
              (hmem_im p).aestronglyMeasurable))
      exact (PiLp.continuous_toLp 2 _).comp_aestronglyMeasurable
        (aestronglyMeasurable_iff_aemeasurable.2
          (AEMeasurable.of_eval fun p ↦ (hmeas_p p).aemeasurable))
    have hnorm_sum_le : eLpNorm (fun x ↦
          WithLp.toLp 2 (fun p : Fin 3 × Fin 3 ↦
            v x p.1 * (partialDerivReal p.2 χ x : ℂ) + (χ x : ℂ) * Dv x p) -
          classicalGradVec3C (Φseq n) x) 2 μ ≤
        ∑ p : Fin 3 × Fin 3,
          (eLpNorm (fun x ↦ ((v x p.1).re * partialDerivReal p.2 χ x + χ x * (Dv x p).re) -
              partialDerivReal p.2 (φ_re p.1 n : Euclid3 → ℝ) x) 2 μ +
            eLpNorm (fun x ↦ ((v x p.1).im * partialDerivReal p.2 χ x + χ x * (Dv x p).im) -
              partialDerivReal p.2 (φ_im p.1 n : Euclid3 → ℝ) x) 2 μ) :=
      (eLpNorm_mono_ae hmeas_g (ae_of_all _ fun x ↦ (hpt x).trans (le_abs_self _))).trans
        (eLpNorm_sum_add_norm_le
          (fun p ↦ (hmem_re p).aestronglyMeasurable)
          (fun p ↦ (hmem_im p).aestronglyMeasurable))
    have hfin_rhs : ∑ p : Fin 3 × Fin 3,
        (eLpNorm (fun x ↦ ((v x p.1).re * partialDerivReal p.2 χ x + χ x * (Dv x p).re) -
            partialDerivReal p.2 (φ_re p.1 n : Euclid3 → ℝ) x) 2 μ +
          eLpNorm (fun x ↦ ((v x p.1).im * partialDerivReal p.2 χ x + χ x * (Dv x p).im) -
            partialDerivReal p.2 (φ_im p.1 n : Euclid3 → ℝ) x) 2 μ) ≠
          (∞ : ℝ≥0∞) :=
      ENNReal.sum_ne_top.2 fun p _ ↦
        ENNReal.add_ne_top.2
          ⟨(hmem_re p).eLpNorm_lt_top.ne, (hmem_im p).eLpNorm_lt_top.ne⟩
    have hto := ENNReal.toReal_mono hfin_rhs hnorm_sum_le
    rw [ENNReal.toReal_sum (fun p _ ↦ ENNReal.add_ne_top.2
      ⟨(hmem_re p).eLpNorm_lt_top.ne, (hmem_im p).eLpNorm_lt_top.ne⟩)] at hto
    simpa only [lpNorm, ENNReal.toReal_add (hmem_re _).eLpNorm_lt_top.ne
      (hmem_im _).eLpNorm_lt_top.ne] using hto

end ComplexRadialCutoffCorollary

end PaperLib.Analysis.StokesOseenExterior
