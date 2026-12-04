/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Gabor.Moyal
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.Gabor.Symmetry
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.MeasureTheory.Measure.ContinuousPreimage
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Amrein–Berthier / Benedicks Qualitative Uncertainty Principle

This module establishes the qualitative finite-measure uncertainty principle of Amrein–Berthier
(1977) and Benedicks (1985) on nontrivial finite-dimensional real inner product spaces $E$
(`[Nontrivial E]`), together with its corollary for the multidimensional short-time Fourier
transform (STFT):

1. **Fourier finite-measure uncertainty (`L²` and `L¹ ∩ L²` forms)**: if $f \in L^2(E, \mathbb{C})$
   and its unitary Fourier transform $\mathcal{F}f$ are both supported on sets of finite Lebesgue
   measure (`volume {x | f x ≠ 0} < ∞` and `volume {ξ | 𝓕 f ξ ≠ 0} < ∞`), then $f = 0$.
   The proof follows the Hilbert-space projection method (Amrein–Berthier 1977):
   - Fix a nonzero direction $v_0 \in E$ and choose decreasing positive steps
     $(\delta_n)_{n \in \mathbb{N}}$ inductively so that
     $\widetilde{S} = S \cup \bigcup_{n \in \mathbb{N}} (S - \delta_n v_0)$ has finite measure
     (via translation continuity in measure for finite-measure sets).
   - Along distinct steps $(\delta_k)_{k \le N}$, the translates $T_{\delta_k v_0} f$ of a
     nonzero $f \in L^2(E, \mathbb{C})$ are linearly independent (shown by taking $\mathcal{F}$
     and applying the identity theorem for entire exponential sums along complex lines).
   - Gram–Schmidt orthonormalization produces an orthonormal family $(e_k)_{k \le N}$ supported
     in $\widetilde{S}$ whose Fourier transforms vanish a.e. outside $B$; Bessel's inequality
     against the projections $P_B P_{\widetilde{S}}$ / Plancherel bounds the dimension of any
     such subspace by $\mathrm{vol}(\widetilde{S})\,\mathrm{vol}(B) < \infty$, contradiction.
2. **Benedicks uncertainty principle for the multidimensional STFT**: if
   `volume {p : E × E | Gabor.Euclidean.stft g f p.1 p.2 ≠ 0} < ∞` on a nontrivial
   finite-dimensional real inner product space $E$, then $f = 0$ or $g = 0$ (Jaming 1998,
   Janssen 1998, Gröchenig–Zimmermann 2001, Wilczok 2000). The proof uses the same Gram–Schmidt
   dimension-bound strategy directly on phase space $E \times E$: translating $f$ along decreasing
   steps $\delta_n v_0$ shifts the STFT support within a finite-measure union $\widetilde{S}$, and
   Bessel's inequality combined with Moyal's Plancherel identity (`integral_norm_stft_sq`) bounds
   the dimension of any orthonormal family with STFT supported in $\widetilde{S}$ by
   $\mathrm{vol}(\widetilde{S}) < \infty$.
3. **Sharpness / non-vacuity witnesses**: explicit indicator functions (on the open unit ball of
   any finite-dimensional real inner product space $E$, and on `[0, 1]` in
   `EuclideanSpace ℝ (Fin 1)`) showing that single-sided finite-measure support admits nonzero
   $L^2$ functions.

## Main declarations

* `MeasureTheory.eq_zero_of_measure_support_lt_top_of_fourierTransform`
* `MeasureTheory.ae_eq_zero_of_measure_support_lt_top_of_fourierTransform`
* `MeasureTheory.ae_eq_zero_of_measure_support_lt_top_of_fourier`
* `Gabor.Euclidean.eq_zero_or_eq_zero_of_measure_support_stft_lt_top`
* `MeasureTheory.exists_nonzero_measure_support_lt_top`
* `MeasureTheory.exists_nonzero_measure_support_lt_top_fin_one`
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology Complex
open scoped ENNReal FourierTransform InnerProductSpace RealInnerProductSpace symmDiff SchwartzMap

namespace MeasureTheory

section FourierBenedicks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Translation Continuity in Measure and Iterative Union Construction -/

private lemma measure_translate_sdiff_tendsto {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [(volume : Measure F).IsAddRightInvariant] [IsFiniteMeasureOnCompacts (volume : Measure F)]
    {S : Set F} (hS_meas : MeasurableSet S) (hS_fin : volume S < ∞) (v : F) :
    Tendsto (fun t : ℝ ↦ volume (((fun x : F ↦ x - t • v) ⁻¹' S) \ S)) (𝓝 0) (𝓝 0) := by
  let T : ℝ → C(F, F) := fun t ↦ ⟨fun x ↦ x - t • v, by fun_prop⟩
  have hT_cont : Continuous T := ContinuousMap.continuous_of_continuous_uncurry T <|
    continuous_snd.sub (continuous_fst.smul continuous_const)
  have hmp : ∀ t : ℝ, MeasurePreserving (T t) volume volume := fun t ↦ by
    simpa [T, sub_eq_add_neg] using measurePreserving_add_right (volume : Measure F) (-(t • v))
  have hsymm : Tendsto (fun t : ℝ ↦ volume ((T t ⁻¹' S) ∆ (T 0 ⁻¹' S))) (𝓝 0) (𝓝 0) :=
    tendsto_measure_symmDiff_preimage_nhds_zero (hT_cont.tendsto 0)
      (Eventually.of_forall hmp) (hmp 0) hS_meas.nullMeasurableSet hS_fin.ne
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsymm
    (fun _ ↦ bot_le) fun t ↦ measure_mono fun x hx ↦ ?_
  have hT0 : T 0 ⁻¹' S = S := by ext y; simp [T]
  rw [hT0]
  exact Set.mem_symmDiff.mpr (Or.inl hx)

private lemma exists_distinct_step_union_measure_lt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasureSpace F] [BorelSpace F]
    [(volume : Measure F).IsAddRightInvariant] [IsFiniteMeasureOnCompacts (volume : Measure F)]
    (S : Set F) (hS_meas : MeasurableSet S) (hS_fin : volume S < ∞) (v : F) :
    ∃ (δ : ℕ → ℝ), StrictAnti δ ∧ (∀ n, 0 < δ n) ∧
      volume (S ∪ ⋃ n : ℕ, ((fun x : F ↦ x - δ n • v) ⁻¹' S)) < ∞ := by
  have hlim := measure_translate_sdiff_tendsto hS_meas hS_fin v
  have hbound : ∀ (n : ℕ) (u : ℝ), 0 < u → ∃ d : ℝ, 0 < d ∧ d < u ∧
      volume (((fun x : F ↦ x - d • v) ⁻¹' S) \ S) ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) := by
    intro n u hu
    have hpow_pos : (0 : ℝ≥0∞) < (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
      ENNReal.pow_pos (ENNReal.inv_pos.mpr ENNReal.ofNat_ne_top) _
    have hev : ∀ᶠ d in 𝓝 (0 : ℝ),
        volume (((fun x : F ↦ x - d • v) ⁻¹' S) \ S) ≤ (2 : ℝ≥0∞)⁻¹ ^ (n + 1) :=
      hlim.eventually (Iic_mem_nhds hpow_pos)
    obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨min (u / 2) (r / 2), lt_min (half_pos hu) (half_pos hr_pos),
      (min_le_left _ _).trans_lt (half_lt_self hu), hr ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (lt_min (half_pos hu) (half_pos hr_pos))]
    exact (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  have hstep : ∃ δ : ℕ → {d : ℝ // 0 < d},
      (∀ n, (δ (n + 1)).1 < (δ n).1) ∧
      (∀ n, volume (((fun x : F ↦ x - (δ n).1 • v) ⁻¹' S) \ S) ≤
        (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) := by
    choose step hstep_pos hstep_lt hstep_vol using hbound
    let next : ∀ n : ℕ, {d : ℝ // 0 < d} → {d : ℝ // 0 < d} := fun n x ↦
      ⟨step (n + 1) x.1 x.2, hstep_pos (n + 1) x.1 x.2⟩
    let δ : ℕ → {d : ℝ // 0 < d} :=
      Nat.rec ⟨step 0 1 zero_lt_one, hstep_pos 0 1 zero_lt_one⟩ next
    refine ⟨δ, fun n ↦ hstep_lt (n + 1) (δ n).1 (δ n).2, fun n ↦ ?_⟩
    cases n with
    | zero => exact hstep_vol 0 1 zero_lt_one
    | succ k => exact hstep_vol (k + 1) (δ k).1 (δ k).2
  obtain ⟨δ, hδ_succ, hδ_vol⟩ := hstep
  refine ⟨fun n ↦ (δ n).1, strictAnti_nat_of_succ_lt hδ_succ, fun n ↦ (δ n).2, ?_⟩
  have hsub : S ∪ ⋃ n : ℕ, ((fun x : F ↦ x - (δ n).1 • v) ⁻¹' S) =
      S ∪ ⋃ n : ℕ, (((fun x : F ↦ x - (δ n).1 • v) ⁻¹' S) \ S) := by
    ext x
    simp only [mem_union, mem_iUnion, Set.mem_sdiff, mem_preimage]
    tauto
  rw [hsub]
  have hsum : (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1)) ≤ 1 := by
    have hsub_half : (1 : ℝ≥0∞) - (2 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
      rw [← ENNReal.inv_two_add_inv_two, ENNReal.add_sub_cancel_left (by simp)]
    have hgeom : (∑' n : ℕ, ((2 : ℝ≥0∞)⁻¹) ^ n) = 2 := by
      rw [ENNReal.tsum_geometric, hsub_half, inv_inv]
    calc (∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ (n + 1))
        = (2 : ℝ≥0∞)⁻¹ * ∑' n : ℕ, (2 : ℝ≥0∞)⁻¹ ^ n := by
          simp_rw [pow_succ', ENNReal.tsum_mul_left]
      _ = (2 : ℝ≥0∞)⁻¹ * 2 := by rw [hgeom]
      _ = 1 := ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
      _ ≤ 1 := le_rfl
  have hvol_le : volume (S ∪ ⋃ n : ℕ, (((fun x : F ↦ x - (δ n).1 • v) ⁻¹' S) \ S)) ≤
      volume S + ∑' n : ℕ, volume (((fun x : F ↦ x - (δ n).1 • v) ⁻¹' S) \ S) :=
    (measure_union_le _ _).trans (add_le_add le_rfl (measure_iUnion_le _))
  exact hvol_le.trans_lt (lt_of_le_of_lt
    (add_le_add le_rfl ((tsum_le_tsum hδ_vol).trans hsum))
    (ENNReal.add_lt_top.mpr ⟨hS_fin, ENNReal.one_lt_top⟩))

/-! ### 2. Entire Exponential-Sum Vanishing and Linear Independence of `L²` Translates -/

private lemma countable_zeros_of_differentiable_ne_zero {H : ℂ → ℂ} (hH : Differentiable ℂ H)
    (hne : H ≠ 0) : ({ζ : ℂ | H ζ = 0}).Countable := by
  have hA : AnalyticOnNhd ℂ H univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr hH
  have hisol : ∀ z ∈ {ζ : ℂ | H ζ = 0}, ∃ U : Set ℂ, IsOpen U ∧ z ∈ U ∧
      ∀ w ∈ U, H w = 0 → w = z := by
    intro z _
    rcases (hA z trivial).eventually_eq_zero_or_eventually_ne_zero with hzero | hne_loc
    · exact False.elim (hne (funext fun w ↦
        hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hzero
          (mem_univ w)))
    · rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hne_loc
      obtain ⟨r, hr, hball⟩ := hne_loc
      refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr, fun w hw hHw ↦ ?_⟩
      by_contra hne_wz
      exact hball (Metric.mem_ball.mp hw) hne_wz hHw
  rw [show ({ζ : ℂ | H ζ = 0}) = ⋃ k : ℕ, ({ζ : ℂ | H ζ = 0} ∩ Metric.closedBall 0 k) by
    ext ζ
    simp only [Set.mem_ofPred_eq, mem_iUnion, mem_inter_iff, Metric.mem_closedBall, dist_zero_right]
    exact ⟨fun h ↦ ⟨Nat.ceil ‖ζ‖, h, Nat.le_ceil ‖ζ‖⟩, fun ⟨_, h, _⟩ ↦ h⟩]
  refine Set.countable_iUnion fun k ↦ ?_
  have hK_comp : IsCompact ({ζ : ℂ | H ζ = 0} ∩ Metric.closedBall 0 k) :=
    (isCompact_closedBall (0 : ℂ) k).inter_left (isClosed_eq hH.continuous continuous_const)
  choose U hU_open hzU hU_uniq using hisol
  obtain ⟨t, ht⟩ := hK_comp.elim_finite_subcover (fun z : {ζ : ℂ | H ζ = 0} ↦ U z.1 z.2)
    (fun z ↦ hU_open z.1 z.2) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz.1⟩, hzU z hz.1⟩)
  exact ((t.finite_toSet.image Subtype.val).subset fun w hw ↦ by
    obtain ⟨z, hz_mem, hwU⟩ := mem_iUnion₂.mp (ht hw)
    exact ⟨z, hz_mem, (hU_uniq z.1 z.2 w hwU hw.1).symm⟩).countable

private lemma exp_trig_sum_ne_zero {s : Finset ℝ} (hs : s.Nonempty) {c : ℝ → ℂ}
    (hc : ∀ a ∈ s, c a ≠ 0) :
    (fun z : ℂ ↦ ∑ a ∈ s, c a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * z)) ≠ 0 := by
  let aMax : ℝ := s.max' hs
  have haMax_mem : aMax ∈ s := Finset.max'_mem s hs
  have hlim : Tendsto (fun y : ℝ ↦
      Complex.exp (-(2 * Real.pi * aMax * y : ℝ)) *
        ∑ a ∈ s, c a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (Complex.I * (y : ℂ))))
      atTop (𝓝 (c aMax)) := by
    have hrewrite : ∀ y : ℝ,
        Complex.exp (-(2 * Real.pi * aMax * y : ℝ)) *
          ∑ a ∈ s,
            c a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (Complex.I * (y : ℂ))) =
        c aMax + ∑ a ∈ s.erase aMax,
          c a * Complex.exp ((2 * Real.pi * (a - aMax) * y : ℝ) : ℂ) := fun y ↦ by
      rw [Finset.mul_sum, ← Finset.add_sum_erase s _ haMax_mem]
      congr 1
      · rw [mul_left_comm, ← Complex.exp_add,
          show (-(2 * Real.pi * aMax * y : ℝ) : ℂ) +
              (-2 * Real.pi * Complex.I * (aMax : ℂ) * (Complex.I * (y : ℂ))) = 0 by
            push_cast
            linear_combination -2 * (Real.pi : ℂ) * (aMax : ℂ) * (y : ℂ) * Complex.I_sq,
          Complex.exp_zero, mul_one]
      · refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [mul_left_comm, ← Complex.exp_add]
        congr 2
        push_cast
        linear_combination -2 * (Real.pi : ℂ) * (a : ℂ) * (y : ℂ) * Complex.I_sq
    simp_rw [hrewrite]
    rw [show 𝓝 (c aMax) = 𝓝 (c aMax + ∑ _ ∈ s.erase aMax, (0 : ℂ)) by simp]
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun a ha ↦ ?_)
    have ha_lt : a < aMax :=
      lt_of_le_of_ne (Finset.le_max' s a (Finset.mem_of_mem_erase ha))
        (Finset.ne_of_mem_erase ha)
    have hcoeff_neg : 2 * Real.pi * (a - aMax) < 0 := by nlinarith [Real.pi_pos]
    have hexp_real : Tendsto (fun y : ℝ ↦ Real.exp (2 * Real.pi * (a - aMax) * y)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        (Tendsto.const_mul_atTop_of_neg hcoeff_neg tendsto_id)
    have hexp_c : Tendsto (fun y : ℝ ↦ Complex.exp ((2 * Real.pi * (a - aMax) * y : ℝ) : ℂ))
        atTop (𝓝 0) :=
      ((Complex.continuous_ofReal.tendsto 0).comp hexp_real).congr (fun y ↦ by
        simp only [Function.comp_apply, Complex.ofReal_exp]) |>.trans (by simp)
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp_c
  obtain ⟨y, hy⟩ := (hlim.eventually_ne (hc aMax haMax_mem)).exists
  intro hzero
  have hval := congrFun hzero (Complex.I * (y : ℂ))
  simp only [Pi.zero_apply] at hval
  rw [hval, mul_zero] at hy
  exact hy rfl

private lemma linearIndependent_translateLp_dir
    (v₀ : E) (hv₀ : v₀ ≠ 0) (f : Lp ℂ 2 (volume : Measure E)) (hf : f ≠ 0) :
    LinearIndependent ℂ (fun a : ℝ ↦ Gabor.Euclidean.translateLp (a • v₀) f) := by
  classical
  rw [linearIndependent_iff]
  intro l hl
  by_contra hl_ne
  have hsupp : l.support.Nonempty := Finsupp.support_nonempty_iff.mpr hl_ne
  have hl_sum : ∑ a ∈ l.support, l a • Gabor.Euclidean.translateLp (a • v₀) f = 0 := by
    simpa only [Finsupp.linearCombination_apply, Finsupp.sum] using hl
  have hF_sum : ∑ a ∈ l.support,
      l a • Gabor.Euclidean.modulateLp (-(a • v₀)) (Lp.fourierTransformₗᵢ E ℂ f) = 0 := by
    have h := congrArg (Lp.fourierTransformₗᵢ E ℂ) hl_sum
    rw [map_sum, map_zero] at h
    refine Eq.trans (Finset.sum_congr rfl fun a _ ↦ ?_) h
    rw [map_smul, Gabor.Euclidean.fourierTransform_translateLp]
  let P : E → ℂ := fun ξ ↦
    ∑ a ∈ l.support, l a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (⟪ξ, v₀⟫_ℝ : ℂ))
  have hP_ae_prod : ∀ᵐ ξ : E ∂volume,
      P ξ * (Lp.fourierTransformₗᵢ E ℂ f : E → ℂ) ξ = 0 := by
    have hsum_ae : ∀ (s : Finset ℝ),
        (⇑(∑ a ∈ s, l a • Gabor.Euclidean.modulateLp (-(a • v₀))
          (Lp.fourierTransformₗᵢ E ℂ f)) : E → ℂ) =ᵐ[volume]
          fun ξ : E ↦
            (∑ a ∈ s,
              l a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (⟪ξ, v₀⟫_ℝ : ℂ))) *
            (Lp.fourierTransformₗᵢ E ℂ f : E → ℂ) ξ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty =>
        simp only [Finset.sum_empty, zero_mul]
        exact Lp.coeFn_zero ℂ 2 (volume : Measure E)
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards
          [Lp.coeFn_add (l a • Gabor.Euclidean.modulateLp (-(a • v₀))
            (Lp.fourierTransformₗᵢ E ℂ f))
            (∑ b ∈ s, l b • Gabor.Euclidean.modulateLp (-(b • v₀))
              (Lp.fourierTransformₗᵢ E ℂ f)),
          Lp.coeFn_smul (l a)
            (Gabor.Euclidean.modulateLp (-(a • v₀)) (Lp.fourierTransformₗᵢ E ℂ f)),
          Gabor.Euclidean.coeFn_modulateLp (-(a • v₀)) (Lp.fourierTransformₗᵢ E ℂ f), ih]
          with ξ hadd hsmul hmod hsum
        rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hmod,
          Gabor.Euclidean.modulateFun_apply, hsum, Finset.sum_insert ha, add_mul]
        rw [show Complex.exp (2 * Real.pi * Complex.I * (⟪ξ, -(a • v₀)⟫_ℝ : ℂ)) =
            Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * (⟪ξ, v₀⟫_ℝ : ℂ)) by
          congr 1; simp only [inner_neg_right, real_inner_smul_right]; push_cast; ring]
        ring
    have h0 : (⇑(∑ a ∈ l.support,
        l a • Gabor.Euclidean.modulateLp (-(a • v₀))
          (Lp.fourierTransformₗᵢ E ℂ f)) : E → ℂ) =ᵐ[volume]
        (0 : E → ℂ) := by
      rw [hF_sum]
      exact Lp.coeFn_zero ℂ 2 (volume : Measure E)
    filter_upwards [hsum_ae l.support, h0] with ξ h1 h2
    simpa only [P, Pi.zero_apply] using h1.symm.trans h2
  let H : ℂ → ℂ := fun z ↦
    ∑ a ∈ l.support, l a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * z)
  have hH_diff : Differentiable ℂ H := by
    change Differentiable ℂ (fun z : ℂ ↦
      ∑ a ∈ l.support, l a * Complex.exp (-2 * Real.pi * Complex.I * (a : ℂ) * z))
    fun_prop
  have hH_ne : H ≠ 0 :=
    exp_trig_sum_ne_zero hsupp fun a ha ↦ Finsupp.mem_support_iff.mp ha
  have hzeros_count : ({t : ℝ | H (t : ℂ) = 0}).Countable :=
    (countable_zeros_of_differentiable_ne_zero hH_diff hH_ne).preimage Complex.ofReal_injective
  have hL_surj : Function.Surjective (fun ξ : E ↦ ⟪ξ, v₀⟫_ℝ) := fun t ↦ by
    refine ⟨(t / ‖v₀‖ ^ 2) • v₀, ?_⟩
    dsimp only
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    exact div_mul_cancel₀ t (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv₀))
  have hpre_zero : volume {ξ : E | P ξ = 0} = 0 := by
    have hP_eq : {ξ : E | P ξ = 0} =
        ((fun ξ : E ↦ ⟪ξ, v₀⟫_ℝ) ⁻¹' {t : ℝ | H (t : ℂ) = 0}) := by
      ext ξ; simp [P, H]
    rw [hP_eq]
    have hnull : ∀ t : ℝ, volume ((fun ξ : E ↦ ⟪ξ, v₀⟫_ℝ) ⁻¹' {t}) = 0 := fun t ↦ by
      let L : E →ₗ[ℝ] ℝ := innerₗ E v₀
      obtain ⟨ξ₀, hξ₀⟩ := hL_surj t
      dsimp only at hξ₀
      have hker_eq : (fun ξ : E ↦ ⟪ξ, v₀⟫_ℝ) ⁻¹' {t} = (ξ₀ + ·) '' (LinearMap.ker L : Set E) := by
        ext ξ
        simp only [mem_preimage, mem_singleton_iff, mem_image, SetLike.mem_coe, LinearMap.mem_ker,
          L, innerₗ_apply_apply]
        constructor
        · intro h
          refine ⟨ξ - ξ₀, ?_, add_sub_cancel ξ₀ ξ⟩
          rw [real_inner_comm, inner_sub_left, h, hξ₀, sub_self]
        · rintro ⟨y, hy, rfl⟩
          rw [inner_add_left, hξ₀, real_inner_comm, hy, add_zero]
      rw [hker_eq]
      have hsub_ne : (LinearMap.ker L : Submodule ℝ E) ≠ ⊤ := by
        intro htop
        obtain ⟨u, hu⟩ := hL_surj 1
        dsimp only at hu
        have hu_mem : u ∈ LinearMap.ker L := htop ▸ trivial
        rw [LinearMap.mem_ker, innerₗ_apply_apply, real_inner_comm] at hu_mem
        linarith
      have hker_meas : MeasurableSet (LinearMap.ker L : Set E) := by
        have hker_pre : (LinearMap.ker L : Set E) = (fun ξ : E ↦ ⟪ξ, v₀⟫_ℝ) ⁻¹' {0} := by
          ext ξ; simp [L, LinearMap.mem_ker, real_inner_comm]
        rw [hker_pre]
        exact (continuous_id.inner continuous_const).measurable (measurableSet_singleton 0)
      have hmeas_trans : volume ((ξ₀ + ·) '' (LinearMap.ker L : Set E)) =
          volume (LinearMap.ker L : Set E) := by
        rw [show (ξ₀ + ·) '' (LinearMap.ker L : Set E) =
            (fun y ↦ -ξ₀ + y) ⁻¹' (LinearMap.ker L : Set E) by
          ext y
          simp only [mem_image, SetLike.mem_coe, mem_preimage]
          exact ⟨fun ⟨w, hw, hy⟩ ↦ by simpa [← hy] using hw,
            fun h ↦ ⟨-ξ₀ + y, h, add_neg_cancel_left ξ₀ y⟩⟩]
        exact (measurePreserving_add_left (volume : Measure E) (-ξ₀)).measure_preimage
          hker_meas.nullMeasurableSet
      rw [hmeas_trans]
      exact (volume : Measure E).addHaar_submodule (LinearMap.ker L) hsub_ne
    have hbiUnion : (fun ξ : E ↦ ⟪ξ, v₀⟫_ℝ) ⁻¹' {t : ℝ | H (t : ℂ) = 0} =
        ⋃ t ∈ {t : ℝ | H (t : ℂ) = 0}, (fun ξ : E ↦ ⟪ξ, v₀⟫_ℝ) ⁻¹' {t} := by
      ext ξ; simp
    rw [hbiUnion]
    exact (measure_biUnion_null_iff hzeros_count).mpr (fun t _ ↦ hnull t)
  have hP_ae_ne : ∀ᵐ ξ : E ∂volume, P ξ ≠ 0 := by
    rw [ae_iff]
    simpa only [not_not] using hpre_zero
  have hfHat_zero : Lp.fourierTransformₗᵢ E ℂ f = 0 := Lp.ext (by
    filter_upwards [hP_ae_prod, hP_ae_ne, Lp.coeFn_zero ℂ 2 (volume : Measure E)]
      with ξ hprod hne h0
    rw [h0]
    exact (mul_eq_zero.mp hprod).resolve_left hne)
  exact hf ((Lp.fourierTransformₗᵢ E ℂ).injective (by simpa only [map_zero] using hfHat_zero))

/-! ### 3. Main Amrein–Berthier / Benedicks Projection Argument -/

private lemma lintegral_enorm_sq_eq_ofReal_norm_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℂ} (hf : MemLp f 2 μ) :
    ∫⁻ a : α, ‖f a‖ₑ ^ (2 : ℝ) ∂μ = ENNReal.ofReal (‖hf.toLp f‖ ^ 2) := by
  have h2 : eLpNorm f 2 μ = ENNReal.ofReal ‖hf.toLp f‖ := by
    rw [Lp.norm_toLp, ENNReal.ofReal_toReal hf.eLpNorm_lt_top.ne]
  have heq : (eLpNorm f 2 μ) ^ (2 : ℝ) = ∫⁻ a : α, ‖f a‖ₑ ^ (2 : ℝ) ∂μ := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
      hf.aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one]
  rw [← heq, h2, ENNReal.rpow_two, ENNReal.ofReal_pow (norm_nonneg _)]

private lemma lp_norm_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (u : Lp ℂ 2 μ) : ‖u‖ ^ 2 = ∫ a : α, ‖(u : α → ℂ) a‖ ^ 2 ∂μ := by
  have hu : MemLp (u : α → ℂ) 2 μ := Lp.memLp u
  have hint : Integrable (fun a : α ↦ ‖(u : α → ℂ) a‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable u)).mp hu
  have h_eq : ENNReal.ofReal (‖u‖ ^ 2) = ENNReal.ofReal (∫ a : α, ‖(u : α → ℂ) a‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ sq_nonneg _)]
    have h1 := lintegral_enorm_sq_eq_ofReal_norm_sq hu
    rw [show hu.toLp (u : α → ℂ) = u from Lp.ext hu.coeFn_toLp] at h1
    rw [← h1]
    refine lintegral_congr fun a ↦ ?_
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two, Real.rpow_two]
  exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
    (integral_nonneg fun _ ↦ sq_nonneg _)).mp h_eq

private lemma fourierTransform_subspace_dimension_bound
    {S B : Set E} (hS_meas : MeasurableSet S) (hS_fin : volume S < ∞)
    (hB_meas : MeasurableSet B) (hB_fin : volume B < ∞)
    {N : ℕ} (e : Fin N → Lp ℂ 2 (volume : Measure E))
    (he_ortho : Orthonormal ℂ e)
    (he_supp : ∀ k, ∀ᵐ x ∂volume, x ∉ S → (e k : E → ℂ) x = 0)
    (he_hat : ∀ k, ∀ᵐ ξ ∂volume, ξ ∉ B → (Lp.fourierTransformₗᵢ E ℂ (e k) : E → ℂ) ξ = 0) :
    (N : ℝ) ≤ volume.real S * volume.real B := by
  let F : Fin N → Lp ℂ 2 (volume : Measure E) := fun k ↦ Lp.fourierTransformₗᵢ E ℂ (e k)
  have hF_ortho : Orthonormal ℂ F :=
    he_ortho.comp_linearIsometry (Lp.fourierTransformₗᵢ E ℂ).toLinearIsometry
  let χB_fun : E → ℂ := B.indicator fun _ ↦ 1
  have hχB_mem : MemLp χB_fun 2 volume :=
    memLp_indicator_const 2 hB_meas.nullMeasurableSet 1 (Or.inr hB_fin.ne)
  have hFk_int : ∀ k, Integrable (F k : E → ℂ) volume := by
    intro k
    have hprod : Integrable (fun ξ : E ↦ χB_fun ξ * (F k : E → ℂ) ξ) volume :=
      hχB_mem.integrable_mul (Lp.memLp (F k))
    refine hprod.congr ?_
    filter_upwards [he_hat k] with ξ hξ
    by_cases hξB : ξ ∈ B
    · simp [χB_fun, hξB]
    · simpa [χB_fun, hξB, F] using (hξ hξB).symm
  have hek_ae_inv : ∀ k, (e k : E → ℂ) =ᵐ[volume] 𝓕⁻ (F k : E → ℂ) := by
    intro k
    have hFk_mem1 : MemLp (F k : E → ℂ) 1 volume := memLp_one_iff_integrable.mpr (hFk_int k)
    let vk : Lp ℂ 1 (volume : Measure E) := hFk_mem1.toLp (F k : E → ℂ)
    have hdist : 𝓕 ((e k : Lp ℂ 2 volume) : 𝓢'(E, ℂ)) = (vk : 𝓢'(E, ℂ)) := by
      rw [Lp.fourier_toTemperedDistribution_eq]
      ext φ
      rw [Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply]
      refine integral_congr_ae ?_
      filter_upwards [hFk_mem1.coeFn_toLp] with ξ hξ
      rw [hξ]
      rfl
    have hinv := Lp.ae_eq_fourierInv_of_fourier_eq hdist
    have hF_inv_eq : 𝓕⁻ (vk : E → ℂ) = 𝓕⁻ (F k : E → ℂ) := by
      funext x
      rw [Real.fourierInv_eq, Real.fourierInv_eq]
      refine integral_congr_ae ?_
      filter_upwards [hFk_mem1.coeFn_toLp] with ξ hξ
      rw [hξ]
    rwa [hF_inv_eq] at hinv
  let ψfun : E → E → ℂ := fun x ξ ↦
    B.indicator (fun ξ ↦ Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ))) ξ
  have hψ_mem : ∀ x : E, MemLp (ψfun x) 2 volume := fun x ↦ by
    refine MemLp.mono hχB_mem ?_ ?_
    · exact ((Complex.continuous_exp.comp (continuous_const.mul
        (Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)))).aestronglyMeasurable).indicator hB_meas
    · refine Eventually.of_forall fun ξ ↦ ?_
      change ‖ψfun x ξ‖ ≤ ‖χB_fun ξ‖
      by_cases hξB : ξ ∈ B
      · have hnorm : ‖Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ = 1 := by
          rw [show -2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, x⟫_ℝ : ℂ) =
              ((-2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        simp only [ψfun, χB_fun, indicator_of_mem hξB, hnorm, norm_one, le_rfl]
      · simp [ψfun, χB_fun, hξB]
  let ψ : E → Lp ℂ 2 (volume : Measure E) := fun x ↦ (hψ_mem x).toLp (ψfun x)
  have hψ_norm_sq : ∀ x : E, ‖ψ x‖ ^ 2 = volume.real B := by
    intro x
    rw [lp_norm_sq_eq_integral_sq]
    have hae : (fun ξ : E ↦ ‖(ψ x : E → ℂ) ξ‖ ^ 2) =ᵐ[volume] B.indicator (fun _ ↦ (1 : ℝ)) := by
      filter_upwards [(hψ_mem x).coeFn_toLp] with ξ hξ
      rw [hξ]
      by_cases hξB : ξ ∈ B
      · have hnorm : ‖Complex.exp (-2 * Real.pi * Complex.I * (⟪ξ, x⟫_ℝ : ℂ))‖ = 1 := by
          rw [show -2 * (Real.pi : ℂ) * Complex.I * (⟪ξ, x⟫_ℝ : ℂ) =
              ((-2 * Real.pi * ⟪ξ, x⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        simp only [ψfun, indicator_of_mem hξB]
        rw [hnorm, one_pow]
      · simp [ψfun, hξB]
    rw [integral_congr_ae hae, integral_indicator hB_meas, setIntegral_const, smul_eq_mul, mul_one]
  have hinner_eq : ∀ (x : E) (k : Fin N), ⟪ψ x, F k⟫_ℂ = 𝓕⁻ (F k : E → ℂ) x := by
    intro x k
    rw [L2.inner_def, Real.fourierInv_eq']
    refine integral_congr_ae ?_
    filter_upwards [(hψ_mem x).coeFn_toLp, he_hat k] with ξ hξ hF0
    rw [hξ, RCLike.inner_apply, starRingEnd_apply]
    by_cases hξB : ξ ∈ B
    · simp only [ψfun, hξB, indicator_of_mem, smul_eq_mul]
      rw [Complex.star_def, ← Complex.exp_conj, mul_comm]
      congr 2
      simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      push_cast; ring
    · have hFk0 : (F k : E → ℂ) ξ = 0 := hF0 hξB
      dsimp only [ψfun]
      rw [indicator_of_notMem hξB, star_zero, mul_zero, smul_eq_mul, hFk0, mul_zero]
  have hsum_ae : ∀ᵐ x : E ∂volume, ∑ k : Fin N, ‖(e k : E → ℂ) x‖ ^ 2 ≤ volume.real B := by
    have hall : ∀ᵐ x : E ∂volume, ∀ k : Fin N, (e k : E → ℂ) x = 𝓕⁻ (F k : E → ℂ) x :=
      ae_all_iff.mpr hek_ae_inv
    filter_upwards [hall] with x hx
    calc ∑ k : Fin N, ‖(e k : E → ℂ) x‖ ^ 2
        = ∑ k : Fin N, ‖⟪F k, ψ x⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [norm_inner_symm, hinner_eq x k, ← hx k]
      _ ≤ ‖ψ x‖ ^ 2 := hF_ortho.sum_inner_products_le (ψ x)
      _ = volume.real B := hψ_norm_sq x
  have hnorm_e : ∀ k : Fin N, ∫ x in S, ‖(e k : E → ℂ) x‖ ^ 2 = 1 := by
    intro k
    have h1 : ‖e k‖ ^ 2 = 1 := by rw [he_ortho.norm_eq_one]; norm_num
    rw [← h1, lp_norm_sq_eq_integral_sq, ← integral_indicator hS_meas]
    refine integral_congr_ae ?_
    filter_upwards [he_supp k] with x hx
    by_cases hxS : x ∈ S
    · simp [hxS]
    · simp [hxS, hx hxS]
  have hint_k : ∀ k : Fin N, IntegrableOn (fun x : E ↦ ‖(e k : E → ℂ) x‖ ^ 2) S volume := fun k ↦
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (e k))).mp
      (Lp.memLp (e k))).integrableOn
  have hN_eq : (N : ℝ) = ∫ x in S, ∑ k : Fin N, ‖(e k : E → ℂ) x‖ ^ 2 ∂volume := by
    rw [integral_finsetSum _ fun k _ ↦ hint_k k]
    simp only [hnorm_e, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rw [hN_eq]
  have hint_const : IntegrableOn (fun _ : E ↦ volume.real B) S volume :=
    integrableOn_const hS_fin.ne
  calc ∫ x in S, ∑ k : Fin N, ‖(e k : E → ℂ) x‖ ^ 2 ∂volume
      ≤ ∫ _ in S, volume.real B ∂volume :=
        integral_mono_ae (integrable_finsetSum _ fun k _ ↦ hint_k k) hint_const
          (ae_restrict_of_ae hsum_ae)
    _ = volume.real S * volume.real B := by
        rw [setIntegral_const, smul_eq_mul]

/-- **Amrein–Berthier / Benedicks finite-measure uncertainty principle (`L²` form)**: on a
nontrivial finite-dimensional real inner product space `E`, if `f ∈ L²(E, ℂ)` and its `L²` Fourier
transform `Lp.fourierTransformₗᵢ E ℂ f` are both supported on sets of finite Lebesgue measure, then
`f = 0`. -/
theorem ae_eq_zero_of_measure_support_lt_top_of_fourierTransform [Nontrivial E]
    (f : Lp ℂ 2 (volume : Measure E))
    (hf_supp : volume {x : E | (f : E → ℂ) x ≠ 0} < ∞)
    (hFf_supp : volume {ξ : E | (Lp.fourierTransformₗᵢ E ℂ f : E → ℂ) ξ ≠ 0} < ∞) :
    f = 0 := by
  by_contra hf_ne
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let S : Set E := {x : E | (f : E → ℂ) x ≠ 0}
  let B : Set E := {ξ : E | (Lp.fourierTransformₗᵢ E ℂ f : E → ℂ) ξ ≠ 0}
  have hS_meas : MeasurableSet S :=
    (Lp.stronglyMeasurable f).measurable (measurableSet_singleton 0).compl
  have hB_meas : MeasurableSet B :=
    (Lp.stronglyMeasurable (Lp.fourierTransformₗᵢ E ℂ f)).measurable
      (measurableSet_singleton 0).compl
  obtain ⟨δ, hδ_anti, -, hStilde_fin⟩ := exists_distinct_step_union_measure_lt S hS_meas hf_supp v₀
  let S_tilde : Set E := S ∪ ⋃ n : ℕ, ((fun x : E ↦ x - δ n • v₀) ⁻¹' S)
  have hStilde_meas : MeasurableSet S_tilde :=
    hS_meas.union (MeasurableSet.iUnion fun n ↦ hS_meas.preimage (by fun_prop))
  have hlin : LinearIndependent ℂ (fun n : ℕ ↦ Gabor.Euclidean.translateLp (δ n • v₀) f) :=
    (linearIndependent_translateLp_dir v₀ hv₀ f hf_ne).comp δ hδ_anti.injective
  have hsupp_trans : ∀ n : ℕ, ∀ᵐ x ∂volume,
      x ∉ S_tilde → (Gabor.Euclidean.translateLp (δ n • v₀) f : E → ℂ) x = 0 := by
    intro n
    filter_upwards [Gabor.Euclidean.coeFn_translateLp (δ n • v₀) f] with x hx hx_not
    rw [hx, Gabor.Euclidean.translateFun_apply]
    by_contra hne0
    exact hx_not (Set.mem_union_right S (Set.mem_iUnion.mpr ⟨n, hne0⟩))
  have hhat_trans : ∀ n : ℕ, ∀ᵐ ξ ∂volume,
      ξ ∉ B → (Lp.fourierTransformₗᵢ E ℂ
        (Gabor.Euclidean.translateLp (δ n • v₀) f) : E → ℂ) ξ = 0 := by
    intro n
    rw [Gabor.Euclidean.fourierTransform_translateLp]
    filter_upwards [Gabor.Euclidean.coeFn_modulateLp (-(δ n • v₀))
      (Lp.fourierTransformₗᵢ E ℂ f)] with ξ hξ hξ_not
    rw [hξ, Gabor.Euclidean.modulateFun_apply]
    have h0 : (Lp.fourierTransformₗᵢ E ℂ f : E → ℂ) ξ = 0 := by
      by_contra hne0
      exact hξ_not hne0
    rw [h0, mul_zero]
  obtain ⟨N, hN⟩ := exists_nat_gt (volume.real S_tilde * volume.real B)
  let g : Fin N → Lp ℂ 2 (volume : Measure E) :=
    fun k ↦ Gabor.Euclidean.translateLp (δ k.1 • v₀) f
  have hg_lin : LinearIndependent ℂ g := hlin.comp Fin.val Fin.val_injective
  let e : Fin N → Lp ℂ 2 (volume : Measure E) := InnerProductSpace.gramSchmidtNormed ℂ g
  have he_ortho : Orthonormal ℂ e := InnerProductSpace.gramSchmidtNormed_orthonormal hg_lin
  have he_span : ∀ k : Fin N, e k ∈ Submodule.span ℂ (Set.range g) := fun k ↦ by
    have hmem : e k ∈ Submodule.span ℂ (Set.range (InnerProductSpace.gramSchmidtNormed ℂ g)) :=
      Submodule.subset_span ⟨k, rfl⟩
    rw [InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℂ) (f := g),
      InnerProductSpace.span_gramSchmidt (𝕜 := ℂ) (f := g)] at hmem
    exact hmem
  have he_supp : ∀ k : Fin N, ∀ᵐ x ∂volume, x ∉ S_tilde → (e k : E → ℂ) x = 0 := by
    intro k
    have hsub : ∀ v ∈ Submodule.span ℂ (Set.range g),
        ∀ᵐ x ∂volume, x ∉ S_tilde → (v : E → ℂ) x = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩
        exact hsupp_trans j.1
      · filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with x hx _
        rw [hx]; rfl
      · intro u₁ u₂ _ _ h₁ h₂
        filter_upwards [Lp.coeFn_add u₁ u₂, h₁, h₂] with x hadd hu₁ hu₂ hx
        rw [hadd, Pi.add_apply, hu₁ hx, hu₂ hx, add_zero]
      · intro c u _ hu
        filter_upwards [Lp.coeFn_smul c u, hu] with x hsmul hux hx
        rw [hsmul, Pi.smul_apply, smul_eq_mul, hux hx, mul_zero]
    exact hsub (e k) (he_span k)
  have he_hat : ∀ k : Fin N, ∀ᵐ ξ ∂volume,
      ξ ∉ B → (Lp.fourierTransformₗᵢ E ℂ (e k) : E → ℂ) ξ = 0 := by
    intro k
    have hsub : ∀ v ∈ Submodule.span ℂ (Set.range g),
        ∀ᵐ ξ ∂volume, ξ ∉ B → (Lp.fourierTransformₗᵢ E ℂ v : E → ℂ) ξ = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩
        exact hhat_trans j.1
      · rw [map_zero]
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure E)] with ξ hξ _
        rw [hξ]; rfl
      · intro u₁ u₂ _ _ h₁ h₂
        rw [map_add]
        filter_upwards [Lp.coeFn_add (Lp.fourierTransformₗᵢ E ℂ u₁) (Lp.fourierTransformₗᵢ E ℂ u₂),
          h₁, h₂] with ξ hadd hu₁ hu₂ hξ
        rw [hadd, Pi.add_apply, hu₁ hξ, hu₂ hξ, add_zero]
      · intro c u _ hu
        rw [map_smul]
        filter_upwards [Lp.coeFn_smul c (Lp.fourierTransformₗᵢ E ℂ u), hu] with ξ hsmul hux hξ
        rw [hsmul, Pi.smul_apply, smul_eq_mul, hux hξ, mul_zero]
    exact hsub (e k) (he_span k)
  have hbound := fourierTransform_subspace_dimension_bound hStilde_meas hStilde_fin hB_meas hFf_supp
    e he_ortho he_supp he_hat
  linarith

/-- **Amrein–Berthier / Benedicks finite-measure uncertainty principle (`L²` form)**: on a
nontrivial finite-dimensional real inner product space `E`, if `f ∈ L²(E, ℂ)` and its `L²` Fourier
transform `Lp.fourierTransformₗᵢ E ℂ f` are both supported on sets of finite Lebesgue measure, then
`f = 0`. -/
theorem eq_zero_of_measure_support_lt_top_of_fourierTransform [Nontrivial E]
    (f : Lp ℂ 2 (volume : Measure E))
    (hf_supp : volume {x : E | (f : E → ℂ) x ≠ 0} < ∞)
    (hFf_supp : volume {ξ : E | (Lp.fourierTransformₗᵢ E ℂ f : E → ℂ) ξ ≠ 0} < ∞) :
    f = 0 :=
  ae_eq_zero_of_measure_support_lt_top_of_fourierTransform f hf_supp hFf_supp

/-- **Amrein–Berthier / Benedicks finite-measure uncertainty principle (`L¹ ∩ L²` pointwise form)**:
on a nontrivial finite-dimensional real inner product space `E`, if `f ∈ L¹(E, ℂ) ∩ L²(E, ℂ)` and
its Fourier transform `𝓕 f` are both supported on sets of finite Lebesgue measure, then `f = 0`
almost everywhere. -/
theorem ae_eq_zero_of_measure_support_lt_top_of_fourier [Nontrivial E] {f : E → ℂ}
    (hf₁ : Integrable f volume) (hf₂ : MemLp f 2 volume)
    (hf_supp : volume {x : E | f x ≠ 0} < ∞)
    (hFf_supp : volume {ξ : E | 𝓕 f ξ ≠ 0} < ∞) :
    f =ᵐ[volume] 0 := by
  let fLp : Lp ℂ 2 (volume : Measure E) := hf₂.toLp f
  have hS : volume {x : E | (fLp : E → ℂ) x ≠ 0} ≤ volume {x : E | f x ≠ 0} := by
    refine measure_mono_ae ?_
    filter_upwards [hf₂.coeFn_toLp] with x hx hfx hfx0
    exact hfx (hx.trans hfx0)
  have hB : volume {ξ : E | (Lp.fourierTransformₗᵢ E ℂ fLp : E → ℂ) ξ ≠ 0} ≤
      volume {ξ : E | 𝓕 f ξ ≠ 0} := by
    refine measure_mono_ae ?_
    filter_upwards [hf₁.coeFn_fourier_toLp hf₂] with ξ hξ hFξ hFξ0
    exact hFξ (hξ.trans hFξ0)
  have hfLp_zero : fLp = 0 := ae_eq_zero_of_measure_support_lt_top_of_fourierTransform fLp
    (hS.trans_lt hf_supp) (hB.trans_lt hFf_supp)
  have h0 : (fLp : E → ℂ) =ᵐ[volume] (0 : E → ℂ) := by
    rw [hfLp_zero]; exact Lp.coeFn_zero ℂ 2 (volume : Measure E)
  exact hf₂.coeFn_toLp.symm.trans h0

end FourierBenedicks

section SharpnessWitness

/-- **Single-sided sharpness witness**: on any finite-dimensional real inner product space `E`,
the indicator function of the open unit ball defines a nonzero `L²` function whose spatial support
has finite Lebesgue measure (showing that the finite-measure assumption on both `f` and `𝓕 f` is
essential). -/
theorem exists_nonzero_measure_support_lt_top (E : Type*)
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ f : Lp ℂ 2 (volume : Measure E),
      f ≠ 0 ∧ volume {x : E | (f : E → ℂ) x ≠ 0} < ∞ := by
  let S : Set E := Metric.ball 0 1
  have hS_meas : MeasurableSet S := Metric.isOpen_ball.measurableSet
  have hS_fin : volume S < ∞ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : E) 1).measure_lt_top
  let fFun : E → ℂ := S.indicator fun _ ↦ 1
  have hf_mem : MemLp fFun 2 volume :=
    memLp_indicator_const 2 hS_meas.nullMeasurableSet 1 (Or.inr hS_fin.ne)
  let f : Lp ℂ 2 (volume : Measure E) := hf_mem.toLp fFun
  refine ⟨f, ?_, ?_⟩
  · intro hf0
    have hae : fFun =ᵐ[volume] (0 : E → ℂ) := by
      refine hf_mem.coeFn_toLp.symm.trans ?_
      change (f : E → ℂ) =ᵐ[volume] 0
      rw [hf0]
      exact Lp.coeFn_zero ℂ 2 (volume : Measure E)
    have hvol0 : volume {x : E | fFun x ≠ 0} = 0 := by
      simpa only [EventuallyEq, ae_iff, Pi.zero_apply, not_not] using hae
    have hball_pos : (0 : ℝ≥0∞) < volume S :=
      Metric.measure_ball_pos (volume : Measure E) 0 zero_lt_one
    have hS_sub : S ⊆ {x : E | fFun x ≠ 0} := fun x hx ↦ by
      simp [fFun, hx]
    exact hball_pos.not_ge ((measure_mono hS_sub).trans hvol0.le)
  · refine (measure_mono_ae ?_).trans_lt hS_fin
    filter_upwards [hf_mem.coeFn_toLp] with x hx
    intro hfx
    by_contra hxS
    exact hfx (hx.trans (by simp [fFun, hxS]))

/-- **Single-sided sharpness witness**: on `EuclideanSpace ℝ (Fin 1)`, the indicator function of
the unit interval `[0, 1]` defines a nonzero `L²` function whose spatial support has finite Lebesgue
measure (showing that the finite-measure assumption on both `f` and `𝓕 f` is essential). -/
theorem exists_nonzero_measure_support_lt_top_fin_one :
    ∃ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))),
      f ≠ 0 ∧ volume {x : EuclideanSpace ℝ (Fin 1) |
        (f : EuclideanSpace ℝ (Fin 1) → ℂ) x ≠ 0} < ∞ := by
  let S : Set (EuclideanSpace ℝ (Fin 1)) := {x | x 0 ∈ Set.Icc (0 : ℝ) 1}
  have hS_meas : MeasurableSet S :=
    measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).measurable
  have hS_fin : volume S < ∞ := by
    let B : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
    have hsub : S ⊆ B := fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Real.norm_eq_abs,
        sq_abs]
      have h0 : 0 ≤ x 0 := hx.1
      have h1 : x 0 ≤ 1 := hx.2
      rw [Real.sqrt_sq_eq_abs, abs_of_nonneg h0]
      exact h1
    exact (measure_mono hsub).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 1)) 1).measure_lt_top
  let fFun : EuclideanSpace ℝ (Fin 1) → ℂ := S.indicator fun _ ↦ 1
  have hf_mem : MemLp fFun 2 volume :=
    memLp_indicator_const 2 hS_meas.nullMeasurableSet 1 (Or.inr hS_fin.ne)
  let f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 1))) := hf_mem.toLp fFun
  refine ⟨f, ?_, ?_⟩
  · intro hf0
    have hae : fFun =ᵐ[volume] (0 : EuclideanSpace ℝ (Fin 1) → ℂ) := by
      refine hf_mem.coeFn_toLp.symm.trans ?_
      change (f : EuclideanSpace ℝ (Fin 1) → ℂ) =ᵐ[volume] 0
      rw [hf0]
      exact Lp.coeFn_zero ℂ 2 (volume : Measure _)
    have hvol0 : volume {x : EuclideanSpace ℝ (Fin 1) | fFun x ≠ 0} = 0 := by
      simpa only [EventuallyEq, ae_iff, Pi.zero_apply, not_not] using hae
    let c₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
    have hball_pos : (0 : ℝ≥0∞) < volume (Metric.ball c₀ (1 / 4 : ℝ)) :=
      Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin 1))) c₀ (by norm_num)
    have hball_sub : Metric.ball c₀ (1 / 4 : ℝ) ⊆ S := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hcoord : ‖x 0 - 1 / 2‖ ≤ ‖x - c₀‖ := by
        have hle := PiLp.norm_apply_le (x - c₀) (0 : Fin 1)
        simpa [c₀, PiLp.sub_apply, PiLp.single_apply] using hle
      have habs : |x 0 - 1 / 2| < 1 / 4 :=
        lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hcoord) hx
      obtain ⟨hl, hr⟩ := abs_lt.mp habs
      exact ⟨by linarith, by linarith⟩
    have hS_sub : S ⊆ {x : EuclideanSpace ℝ (Fin 1) | fFun x ≠ 0} := fun x hx ↦ by
      simp [fFun, hx]
    have hle : volume (Metric.ball c₀ (1 / 4 : ℝ)) ≤ 0 :=
      (measure_mono (hball_sub.trans hS_sub)).trans hvol0.le
    exact hball_pos.not_ge hle
  · refine (measure_mono_ae ?_).trans_lt hS_fin
    filter_upwards [hf_mem.coeFn_toLp] with x hx
    intro hfx
    by_contra hxS
    exact hfx (hx.trans (by simp [fFun, hxS]))

end SharpnessWitness

end MeasureTheory

namespace Gabor.Euclidean

section STFTBenedicks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma stft_subspace_dimension_bound
    {S : Set (E × E)} (hS_meas : MeasurableSet S) (hS_fin : volume S < ∞)
    (g : Lp ℂ 2 (volume : Measure E)) (hg : g ≠ 0)
    {N : ℕ} (e : Fin N → Lp ℂ 2 (volume : Measure E))
    (he_ortho : Orthonormal ℂ e)
    (he_stft : ∀ k, ∀ p : E × E, p ∉ S → stft g (e k) p.1 p.2 = 0) :
    (N : ℝ) ≤ volume.real S := by
  have hg_pos : 0 < ‖g‖ ^ 2 := pow_pos (norm_pos_iff.mpr hg) 2
  have hsum_pt : ∀ p : E × E, ∑ k : Fin N, ‖stft g (e k) p.1 p.2‖ ^ 2 ≤ ‖g‖ ^ 2 := fun p ↦ by
    calc ∑ k : Fin N, ‖stft g (e k) p.1 p.2‖ ^ 2
        = ∑ k : Fin N, ‖⟪e k, timeFreqShiftLp p.1 p.2 g⟫_ℂ‖ ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [stft_apply, norm_inner_symm]
      _ ≤ ‖timeFreqShiftLp p.1 p.2 g‖ ^ 2 := he_ortho.sum_inner_products_le _
      _ = ‖g‖ ^ 2 := by rw [(timeFreqShiftLp p.1 p.2).norm_map]
  have hnorm_stft : ∀ k : Fin N, ∫ p in S, ‖stft g (e k) p.1 p.2‖ ^ 2 = ‖g‖ ^ 2 := fun k ↦ by
    have he1 : ‖e k‖ = 1 := he_ortho.norm_eq_one k
    have htot := integral_norm_stft_sq g (e k)
    have hind : (fun p : E × E ↦ ‖stft g (e k) p.1 p.2‖ ^ 2) =
        S.indicator (fun p : E × E ↦ ‖stft g (e k) p.1 p.2‖ ^ 2) := by
      ext p
      by_cases hpS : p ∈ S
      · simp [hpS]
      · simp only [indicator_of_notMem hpS, he_stft k p hpS, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    rw [hind, integral_indicator hS_meas] at htot
    rw [htot, he1, one_pow, one_mul]
  have hint_k : ∀ k : Fin N, IntegrableOn (fun p : E × E ↦ ‖stft g (e k) p.1 p.2‖ ^ 2) S volume :=
    fun k ↦ (integrable_norm_stft_sq g (e k)).integrableOn
  have hN_eq : (N : ℝ) * ‖g‖ ^ 2 = ∫ p in S, ∑ k : Fin N, ‖stft g (e k) p.1 p.2‖ ^ 2 ∂volume := by
    rw [integral_finsetSum _ fun k _ ↦ hint_k k]
    simp only [hnorm_stft, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hint_const : IntegrableOn (fun _ : E × E ↦ ‖g‖ ^ 2) S volume := integrableOn_const hS_fin.ne
  have hle : (N : ℝ) * ‖g‖ ^ 2 ≤ volume.real S * ‖g‖ ^ 2 := by
    calc (N : ℝ) * ‖g‖ ^ 2
        = ∫ p in S, ∑ k : Fin N, ‖stft g (e k) p.1 p.2‖ ^ 2 ∂volume := hN_eq
      _ ≤ ∫ _ in S, ‖g‖ ^ 2 ∂volume :=
          integral_mono (integrable_finsetSum _ fun k _ ↦ hint_k k) hint_const hsum_pt
      _ = volume.real S * ‖g‖ ^ 2 := by rw [setIntegral_const, smul_eq_mul]
  exact le_of_mul_le_mul_right hle hg_pos

/-- **Benedicks uncertainty principle for the multidimensional short-time Fourier transform**: on a
nontrivial finite-dimensional real inner product space `E`, if `stft g f` is supported on a set of
finite Lebesgue measure on `E × E`, then `f = 0` or `g = 0`. -/
theorem eq_zero_or_eq_zero_of_measure_support_stft_lt_top [Nontrivial E]
    (g f : Lp ℂ 2 (volume : Measure E))
    (h_supp : volume {p : E × E | stft g f p.1 p.2 ≠ 0} < ∞) :
    f = 0 ∨ g = 0 := by
  by_contra hne
  push Not at hne
  rcases hne with ⟨hf_ne, hg_ne⟩
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  let S : Set (E × E) := {p : E × E | stft g f p.1 p.2 ≠ 0}
  have hS_meas : MeasurableSet S :=
    (continuous_stft g f).measurable (measurableSet_singleton 0).compl
  have : (volume : Measure (E × E)).IsAddRightInvariant := by
    rw [show (volume : Measure (E × E)) = (volume : Measure E).prod (volume : Measure E) from rfl]
    infer_instance
  obtain ⟨δ, hδ_anti, -, hStilde_fin⟩ :=
    MeasureTheory.exists_distinct_step_union_measure_lt S hS_meas h_supp (v₀, (0 : E))
  let S_tilde : Set (E × E) :=
    S ∪ ⋃ n : ℕ, ((fun p : E × E ↦ p - δ n • (v₀, (0 : E))) ⁻¹' S)
  have hStilde_meas : MeasurableSet S_tilde :=
    hS_meas.union (MeasurableSet.iUnion fun n ↦ hS_meas.preimage (by fun_prop))
  have hlin : LinearIndependent ℂ (fun n : ℕ ↦ translateLp (δ n • v₀) f) :=
    (MeasureTheory.linearIndependent_translateLp_dir v₀ hv₀ f hf_ne).comp δ hδ_anti.injective
  have hstft_trans : ∀ n : ℕ, ∀ p : E × E,
      p ∉ S_tilde → stft g (translateLp (δ n • v₀) f) p.1 p.2 = 0 := by
    intro n p hp_not
    have hnorm := norm_stft_timeFreqShiftLp_right g f (δ n • v₀) 0 p.1 p.2
    have htf : timeFreqShiftLp (δ n • v₀) 0 f = translateLp (δ n • v₀) f := by
      simp [timeFreqShiftLp_apply]
    rw [htf] at hnorm
    by_contra hne0
    have hne' : stft g f (p.1 - δ n • v₀) (p.2 - 0) ≠ 0 := by
      rw [← norm_ne_zero_iff, ← hnorm, norm_ne_zero_iff]
      exact hne0
    have hp_mem : p - δ n • (v₀, (0 : E)) ∈ S := by
      simpa [S] using hne'
    exact hp_not (Set.mem_union_right S (Set.mem_iUnion.mpr ⟨n, hp_mem⟩))
  obtain ⟨N, hN⟩ := exists_nat_gt (volume.real S_tilde)
  let h : Fin N → Lp ℂ 2 (volume : Measure E) := fun k ↦ translateLp (δ k.1 • v₀) f
  have hh_lin : LinearIndependent ℂ h := hlin.comp Fin.val Fin.val_injective
  let e : Fin N → Lp ℂ 2 (volume : Measure E) := InnerProductSpace.gramSchmidtNormed ℂ h
  have he_ortho : Orthonormal ℂ e := InnerProductSpace.gramSchmidtNormed_orthonormal hh_lin
  have he_span : ∀ k : Fin N, e k ∈ Submodule.span ℂ (Set.range h) := fun k ↦ by
    have hmem : e k ∈ Submodule.span ℂ (Set.range (InnerProductSpace.gramSchmidtNormed ℂ h)) :=
      Submodule.subset_span ⟨k, rfl⟩
    rw [InnerProductSpace.span_gramSchmidtNormed_range (𝕜 := ℂ) (f := h),
      InnerProductSpace.span_gramSchmidt (𝕜 := ℂ) (f := h)] at hmem
    exact hmem
  have he_stft : ∀ k : Fin N, ∀ p : E × E, p ∉ S_tilde → stft g (e k) p.1 p.2 = 0 := by
    intro k p hp_not
    have hsub : ∀ v ∈ Submodule.span ℂ (Set.range h), stft g v p.1 p.2 = 0 := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩
        exact hstft_trans j.1 p hp_not
      · exact stft_zero_right g p.1 p.2
      · intro u₁ u₂ _ _ h₁ h₂
        rw [stft_add_right, h₁, h₂, add_zero]
      · intro c u _ hu
        rw [stft_smul_right, hu, mul_zero]
    exact hsub (e k) (he_span k)
  have hbound := stft_subspace_dimension_bound hStilde_meas hStilde_fin g hg_ne e he_ortho he_stft
  linarith

end STFTBenedicks

end Gabor.Euclidean
