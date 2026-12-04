/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.TrilinearTree.StoppingTime

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Normalized Local Trilinear Bound and Sharpness

Base-case vanishing, exponent sharpness, and stopping-time consequences of the normalized local
trilinear tree bound on $b$-adic interval lattices. All results in this module are proved
unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.MeasureTheory.NormalizedLocalTrilinearBoundHypothesis`:
  predicate asserting the normalized local trilinear bound on binary rooted dyadic subtrees for an
  interval of exponents `(2, q_star)` with `q_star ∈ (2, 3)`.

## Main results

* `PaperLib.MeasureTheory.hasNormalizedLocalTrilinearBound_of_half_lt_margin`:
  boundary-margin vanishing case `1 / 2 < c₀`.
* `PaperLib.MeasureTheory.localTreeConst_zero_eq_top_of_lt_two`:
  exponent sharpness showing `localTreeConst 2 (1 / 4) C₀ q 0 = ⊤` for `0 < q < 2`.
* `PaperLib.MeasureTheory.normalizedLocalTrilinearBoundHypothesis_iff`:
  unfolding characterization of `NormalizedLocalTrilinearBoundHypothesis`.
* `PaperLib.MeasureTheory.uniform_local_trilinear_bound_of_hypothesis`:
  scale-spread-independent local tree constant bound via stopping-time absorption.
* `PaperLib.MeasureTheory.local_sparse_domination_of_hypothesis`,
  `PaperLib.MeasureTheory.local_sparse_domination_finset_of_hypothesis`:
  dyadic local `3 / 4`-sparse domination on finite rooted subtrees and finite dyadic collections.

## References

* M. T. Lacey and C. M. Thiele, *L^p estimates on the bilinear Hilbert transform for 2 < p < ∞*,
  Ann. of Math. **146** (1997), `doi:10.2307/2952458`.
* A. K. Lerner, *A simple proof of the A₂ conjecture*, Int. Math. Res. Not. IMRN (2013),
  `doi:10.1093/imrn/rns145`.
* C. Muscalu and W. Schlag, *Classical and Multilinear Harmonic Analysis*, Cambridge University
  Press, 2013, `doi:10.1017/cbo9781139047081`.
* L. Grafakos, *Modern Fourier Analysis*, 3rd ed., Springer, 2014,
  `doi:10.1007/978-1-4939-1230-8`.

## Tags

trilinear form, dyadic tree, sparse domination, stopping time, sharpness
-/

open Filter Function MeasureTheory Metric Set
open scoped ENNReal NNReal Topology

public section

namespace PaperLib.MeasureTheory

/-! ### 1. Base-Case Vanishing and Exponent Sharpness -/

section BaseCaseAndSharpness

private lemma eq_zero_of_isAdmissibleTrilinearKernel_of_half_lt {c₀ C₀ a c : ℝ}
    (hc₀ : 1 / 2 < c₀) (hac : a < c) {K : ℝ × ℝ → ℝ}
    (hK : IsAdmissibleTrilinearKernel c₀ C₀ (Ico a c) K) : K = 0 := by
  rw [isAdmissibleTrilinearKernel_iff] at hK
  ext p
  by_contra hp
  have hm := hK.2.2.1 p (subset_tsupport K hp) 0
  simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero] at hm
  rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith), frontier_Ico hac] at hm
  have hd_a := Metric.infDist_le_dist_of_mem (x := p.1) (s := {a, c}) (Or.inl rfl)
  have hd_c := Metric.infDist_le_dist_of_mem (x := p.1) (s := {a, c}) (Or.inr (mem_singleton c))
  rw [Real.dist_eq, abs_of_nonneg (by linarith [hm.1.1])] at hd_a
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hm.1.2])] at hd_c
  nlinarith [hm.2]

private lemma isAdmissibleTrilinearKernel_mono_const {c₀ C₀ C₀' : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₀' : 1 ≤ C₀') (hle : C₀ ≤ C₀') {I : Set ℝ} {K : ℝ × ℝ → ℝ}
    (hK : IsAdmissibleTrilinearKernel c₀ C₀ I K) :
    IsAdmissibleTrilinearKernel c₀ C₀' I K := by
  rw [isAdmissibleTrilinearKernel_iff] at hK ⊢
  refine ⟨hK.1, hK.2.1, hK.2.2.1, hK.2.2.2.1, fun α β p ↦ (hK.2.2.2.2 α β p).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg ENNReal.toReal_nonneg _)
  set m : ℝ := (α : ℝ) + (β : ℝ) + 2
  have hm : 2 ≤ m := by dsimp [m]; linarith [Nat.cast_nonneg (α := ℝ) α, Nat.cast_nonneg (α := ℝ) β]
  have hx0 : 0 ≤ C₀ * m := by positivity
  have hxy : C₀ * m ≤ C₀' * m := mul_le_mul_of_nonneg_right hle (by linarith)
  have hy1 : 1 ≤ C₀' * m := by nlinarith
  have hy0 : 0 ≤ C₀' * m := by linarith
  by_cases hx1 : C₀ * m ≤ 1
  · exact (Real.rpow_le_one hx0 hx1 hx0).trans (Real.one_le_rpow hy1 hy0)
  · push Not at hx1
    exact (Real.rpow_le_rpow_of_exponent_le hx1.le hxy).trans (Real.rpow_le_rpow hx0 hxy hy0)

/-- Boundary-margin vanishing case: whenever `1 / 2 < c₀`, every admissible trilinear kernel on
any non-degenerate interval `[a, c)` vanishes identically because no point in `[a, c)` lies at
distance at least `c₀ (c - a) > (c - a) / 2` from `{a, c}`. Consequently,
`HasNormalizedLocalTrilinearBound b c₀ C₀ q` holds unconditionally for all `b : ℕ` and
`c₀, C₀, q : ℝ` with `1 / 2 < c₀`. -/
theorem hasNormalizedLocalTrilinearBound_of_half_lt_margin {b : ℕ} {c₀ C₀ q : ℝ}
    (hc₀ : 1 / 2 < c₀) : HasNormalizedLocalTrilinearBound b c₀ C₀ q := by
  rw [hasNormalizedLocalTrilinearBound_iff]
  refine ⟨1, zero_lt_one, fun _ _ _ ↦ ⟨1, zero_lt_one, fun _ _ _ _ 𝒟 _ 𝒯 h𝒯 _ ker hker
      _ _ _ _ _ _ ↦ ?_⟩⟩
  have hzero : ∀ I ∈ 𝒯, ker I = 0 := fun I hI ↦ by
    obtain ⟨a, c, hac, rfl⟩ := 𝒟.exists_Ico_of_mem_intervals (h𝒯.2.1 I hI).1
    exact eq_zero_of_isAdmissibleTrilinearKernel_of_half_lt hc₀ hac (hker _ hI)
  rw [Finset.sum_eq_zero fun I hI ↦ by simp [hzero I hI]]
  exact zero_le

private lemma exists_off_diagonal_nonzero_admissible_kernel :
    ∃ (C₀' : ℝ) (K : ℝ × ℝ → ℝ) (x₀ t₁ η : ℝ),
      1 ≤ C₀' ∧ IsAdmissibleTrilinearKernel (1 / 4) C₀' (Ico 0 64) K ∧
      K (x₀, t₁) ≠ 0 ∧ 0 < η ∧
      (∀ p ∈ Metric.ball (x₀, t₁) η, |K p - K (x₀, t₁)| < |K (x₀, t₁)| / 2) ∧
      (∀ k : Fin 4, 16 ≤ x₀ + (k.val : ℝ) * t₁ ∧ x₀ + (k.val : ℝ) * t₁ ≤ 48) := by
  obtain ⟨C₀, K, hC₀, hp₀, hK⟩ := exists_nonzero_isAdmissibleTrilinearKernel
  let C₀' : ℝ := max C₀ 1
  have hC₀'_ge : 1 ≤ C₀' := le_max_right C₀ 1
  have hK' : IsAdmissibleTrilinearKernel (1 / 4) C₀' (Ico 0 64) K :=
    isAdmissibleTrilinearKernel_mono_const hC₀ hC₀'_ge (le_max_left C₀ 1) hK
  have hcont : Continuous K := (isAdmissibleTrilinearKernel_iff.mp hK').1.continuous
  obtain ⟨⟨x₀, t₀⟩, hK₀⟩ := hp₀
  obtain ⟨t₁, _, hK₁⟩ : ∃ t₁ : ℝ, t₁ ≠ 0 ∧ K (x₀, t₁) ≠ 0 := by
    by_cases ht₀ : t₀ ≠ 0
    · exact ⟨t₀, ht₀, hK₀⟩
    · push Not at ht₀; subst ht₀
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp
        (isOpen_ne.preimage (hcont.comp (continuous_const.prodMk continuous_id))) 0 hK₀
      exact ⟨r / 2, by positivity, hsub <| by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith⟩
  have hc_pos : 0 < |K (x₀, t₁)| / 2 := half_pos (abs_pos.mpr hK₁)
  obtain ⟨η, hη_pos, hball⟩ := Metric.isOpen_iff.mp
    ((Metric.isOpen_ball (x := K (x₀, t₁)) (ε := |K (x₀, t₁)| / 2)).preimage hcont)
    (x₀, t₁) (by simp [hc_pos])
  refine ⟨C₀', K, x₀, t₁, η, hC₀'_ge, hK', hK₁, hη_pos,
    fun p hp ↦ by simpa only [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] using hball hp,
    fun k ↦ ?_⟩
  have hm := (isAdmissibleTrilinearKernel_iff.mp hK').2.2.1 (x₀, t₁) (subset_tsupport K hK₁) k
  rw [Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by norm_num),
    frontier_Ico (by norm_num : (0 : ℝ) < 64)] at hm
  have hd0 := Metric.infDist_le_dist_of_mem
    (x := x₀ + (k.val : ℝ) * t₁) (s := {(0 : ℝ), 64}) (Or.inl rfl)
  have hd64 := Metric.infDist_le_dist_of_mem
    (x := x₀ + (k.val : ℝ) * t₁) (s := {(0 : ℝ), 64}) (Or.inr (mem_singleton 64))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hm.1.1] at hd0
  rw [Real.dist_eq, abs_of_nonpos (by linarith [hm.1.2])] at hd64
  exact ⟨by linarith [hm.2], by linarith [hm.2]⟩

private lemma admissibleTrilinearForm_indicator_lower_bound {K : ℝ × ℝ → ℝ}
    (hcont : Continuous K) {x₀ t₁ η δ : ℝ} (hK₁ : K (x₀, t₁) ≠ 0) (hδ_pos : 0 < δ)
    (hδ_eta : δ ≤ η / 8)
    (hball : ∀ p ∈ Metric.ball (x₀, t₁) η, |K p - K (x₀, t₁)| < |K (x₀, t₁)| / 2) :
    let U : ℕ → Set ℝ := fun k ↦ Ioo (x₀ + (k : ℝ) * t₁ - δ) (x₀ + (k : ℝ) * t₁ + δ)
    let hfn : ℕ → ℝ → ℝ := fun k ↦ (U k).indicator (fun _ ↦ 1)
    (|K (x₀, t₁)| / 2) * (δ ^ 2 / 4) ≤
      |admissibleTrilinearForm K (hfn 0) (hfn 1) (hfn 2) (hfn 3)| := by
  intro U hfn
  let c : ℝ := |K (x₀, t₁)| / 2
  have hc_pos : 0 < c := half_pos (abs_pos.mpr hK₁)
  let S : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ U 0 ∧ p.1 + p.2 ∈ U 1 ∧ p.1 + 2 * p.2 ∈ U 2 ∧ p.1 + 3 * p.2 ∈ U 3}
  have hS_sub_ball : S ⊆ Metric.ball (x₀, t₁) η := fun p ⟨h0, h1, _, _⟩ ↦ by
    simp only [U, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul, mem_Ioo] at h0 h1
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hbox_sub_S : Ioo (x₀ - δ / 4) (x₀ + δ / 4) ×ˢ Ioo (t₁ - δ / 4) (t₁ + δ / 4) ⊆ S :=
    fun _ ⟨hx, ht⟩ ↦ by
      rw [mem_Ioo] at hx ht; simp only [S, U, Set.mem_ofPred_eq, mem_Ioo]; norm_num
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
        ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hlin : ∀ m : ℝ, Measurable (fun p : ℝ × ℝ ↦ p.1 + m * p.2) :=
    fun _ ↦ measurable_fst.add (measurable_const.mul measurable_snd)
  have hS_meas : MeasurableSet S :=
    (measurableSet_Ioo.preimage measurable_fst).inter
      ((measurableSet_Ioo.preimage (measurable_fst.add measurable_snd)).inter
        ((measurableSet_Ioo.preimage (hlin 2)).inter (measurableSet_Ioo.preimage (hlin 3))))
  have hS_vol_lt : volume S < ⊤ := (measure_mono hS_sub_ball).trans_lt measure_ball_lt_top
  have hS_vol_real : δ ^ 2 / 4 ≤ volume.real S := by
    have hbox : ENNReal.ofReal (δ ^ 2 / 4) ≤ volume S :=
      calc ENNReal.ofReal (δ ^ 2 / 4)
          = ENNReal.ofReal (δ / 2) * ENNReal.ofReal (δ / 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
        _ = volume (Ioo (x₀ - δ / 4) (x₀ + δ / 4) ×ˢ Ioo (t₁ - δ / 4) (t₁ + δ / 4)) := by
            rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
            congr 2 <;> ring
        _ ≤ volume S := measure_mono hbox_sub_S
    rw [measureReal_def]
    exact (ENNReal.ofReal_le_iff_le_toReal hS_vol_lt.ne).mp hbox
  have hprod_ind : (fun p : ℝ × ℝ ↦
      K p * hfn 0 p.1 * hfn 1 (p.1 + p.2) * hfn 2 (p.1 + 2 * p.2) * hfn 3 (p.1 + 3 * p.2)) =
      S.indicator K := by
    ext p
    by_cases hp : p ∈ S
    · rw [Set.indicator_of_mem hp]; obtain ⟨h0, h1, h2, h3⟩ := hp; simp [hfn, h0, h1, h2, h3]
    · rw [Set.indicator_of_notMem hp]; simp only [S, Set.mem_ofPred_eq, not_and] at hp
      by_cases h0 : p.1 ∈ U 0
      · by_cases h1 : p.1 + p.2 ∈ U 1
        · by_cases h2 : p.1 + 2 * p.2 ∈ U 2
          · simp [hfn, h0, h1, h2, hp h0 h1 h2]
          · simp [hfn, h2]
        · simp [hfn, h1]
      · simp [hfn, h0]
  have hint_S : IntegrableOn K S volume :=
    (hcont.continuousOn.integrableOn_compact (isCompact_closedBall (x₀, t₁) η)).mono_set
      (hS_sub_ball.trans Metric.ball_subset_closedBall)
  rw [admissibleTrilinearForm_def, hprod_ind, integral_indicator hS_meas]
  have hbd_c : c * volume.real S ≤ |∫ p in S, K p| := by
    rcases lt_trichotomy (K (x₀, t₁)) 0 with hneg | hzero | hpos
    · have hupper : ∀ p ∈ S, K p ≤ -c := fun p hp ↦ by
        have h1 := (abs_lt.mp (hball p (hS_sub_ball hp))).2
        have habs : |K (x₀, t₁)| = -K (x₀, t₁) := abs_of_neg hneg
        dsimp only [c]; linarith
      have hint_le := setIntegral_mono_on hint_S (integrableOn_const hS_vol_lt.ne) hS_meas hupper
      rw [setIntegral_const, smul_eq_mul] at hint_le
      rw [abs_of_nonpos (hint_le.trans (mul_nonpos_of_nonneg_of_nonpos
        ENNReal.toReal_nonneg (neg_nonpos.mpr hc_pos.le)))]
      linarith
    · exact absurd hzero hK₁
    · have hlower : ∀ p ∈ S, c ≤ K p := fun p hp ↦ by
        have h1 := (abs_lt.mp (hball p (hS_sub_ball hp))).1
        have habs : |K (x₀, t₁)| = K (x₀, t₁) := abs_of_pos hpos
        dsimp only [c]; linarith
      have hint_ge := setIntegral_mono_on (integrableOn_const hS_vol_lt.ne) hint_S hS_meas hlower
      rw [setIntegral_const, smul_eq_mul] at hint_ge
      rw [abs_of_nonneg ((mul_nonneg ENNReal.toReal_nonneg hc_pos.le).trans hint_ge)]
      linarith
  exact (mul_le_mul_of_nonneg_left hS_vol_real hc_pos.le).trans hbd_c

/-- Exponent sharpness counterexample: for every subcritical averaging exponent `0 < q < 2`,
there exists an admissibility constant `C₀ ≥ 1` such that `localTreeConst 2 (1 / 4) C₀ q 0 = ⊤`.
Concentrating the four normalized inputs on shrinking `δ`-neighborhoods of a nonvanishing point
`(x₀, t₁)` with amplitude `(32 / δ) ^ (1 / q)` yields `‖H_K‖ₑ ≳ δ ^ (2 - 4 / q) → ∞` as
`δ → 0+`, showing why the local tree bound fails below `q = 2`. -/
theorem localTreeConst_zero_eq_top_of_lt_two {q : ℝ} (hq0 : 0 < q) (hq2 : q < 2) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ localTreeConst 2 (1 / 4) C₀ q 0 = ⊤ := by
  obtain ⟨C₀', K, x₀, t₁, η, hC₀'_ge, hK', hK₁, hη_pos, hball, hcenter⟩ :=
    exists_off_diagonal_nonzero_admissible_kernel
  have hcont : Continuous K := (isAdmissibleTrilinearKernel_iff.mp hK').1.continuous
  let c : ℝ := |K (x₀, t₁)| / 2
  have hc_pos : 0 < c := half_pos (abs_pos.mpr hK₁)
  let 𝒟 := standardDyadicLattice 2 le_rfl
  let J : Set ℝ := Ico (0 : ℝ) 64
  have hI60 : 𝒟.interval 6 0 = J := by
    simp [𝒟, J, DyadicLattice.interval_def, DyadicLattice.left_def, DyadicLattice.right_def,
      DyadicLattice.len_def]; norm_num
  have hroot : IsFiniteRootedSubtree 𝒟 J {J} :=
    ⟨Finset.mem_singleton_self J, fun I hI ↦ by
      rw [Finset.mem_singleton.mp hI]; exact ⟨hI60 ▸ 𝒟.interval_mem_intervals 6 0, Subset.rfl⟩,
      fun I hI _ _ hIQ hQJ ↦ by
        rw [Finset.mem_singleton.mp hI] at hIQ
        exact Finset.mem_singleton.mpr (Subset.antisymm hQJ hIQ)⟩
  have hspread : HasScaleSpread 2 0 {J} := fun I hI I' hI' ↦ by
    rw [Finset.mem_singleton.mp hI, Finset.mem_singleton.mp hI', pow_zero, one_mul]
  have hlow : ∀ M : ℝ, 0 < M → ENNReal.ofReal M ≤ localTreeConst 2 (1 / 4) C₀' q 0 := by
    intro M hM
    let α : ℝ := 4 / q - 2
    have hα_pos : 0 < α := sub_pos.mpr ((lt_div_iff₀ hq0).mpr (by linarith))
    let κ : ℝ := c * (32 : ℝ) ^ (4 / q) / 4
    have hκ_pos : 0 < κ := by positivity
    let δ : ℝ := min (min (η / 8) 8) ((κ / M) ^ (1 / α))
    have hδ_pos : 0 < δ := lt_min (lt_min (by positivity) (by norm_num))
      (Real.rpow_pos_of_pos (div_pos hκ_pos hM) _)
    let a : ℝ := (32 / δ) ^ (1 / q)
    have ha_pos : 0 < a := Real.rpow_pos_of_pos (div_pos (by norm_num) hδ_pos) _
    let U : ℕ → Set ℝ := fun k ↦ Ioo (x₀ + (k : ℝ) * t₁ - δ) (x₀ + (k : ℝ) * t₁ + δ)
    let hfn : ℕ → ℝ → ℝ := fun k ↦ (U k).indicator (fun _ ↦ 1)
    let g : ℕ → ℝ → ℝ := fun k ↦ a • hfn k
    have hU_sub : ∀ k ≤ 3, U k ⊆ J := fun k hk z hz ↦ by
      have hc := hcenter ⟨k, by omega⟩; rw [mem_Ioo] at hz
      have h8 : δ ≤ 8 := (min_le_left _ _).trans (min_le_right _ _)
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hmeas : ∀ k, AEMeasurable (g k) volume :=
      fun _ ↦ ((measurable_const.indicator measurableSet_Ioo).const_smul a).aemeasurable
    have hnorm : ∀ k ≤ 3, intervalLpAvg q (g k) J ≤ 1 := fun k hk ↦ by
      have haq : a ^ q = 32 / δ := by
        dsimp [a]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hq0.ne', Real.rpow_one]
      have hfn_eq : (fun x : ℝ ↦ ‖g k x‖ₑ ^ q) =
          (U k).indicator (fun _ ↦ ENNReal.ofReal (32 / δ)) := by
        ext x; by_cases hx : x ∈ U k
        · simp only [g, hfn, Pi.smul_apply, smul_eq_mul, Set.indicator_of_mem hx, mul_one,
            Real.eNorm_eq_ofReal_abs, abs_of_pos ha_pos]
          rw [ENNReal.ofReal_rpow_of_pos ha_pos, haq]
        · simp [g, hfn, hx, ENNReal.zero_rpow_of_pos hq0]
      have hvolJ : volume J = ENNReal.ofReal 64 := by simp [J]
      have hint : ∫⁻ x in J, ‖g k x‖ₑ ^ q ∂volume = volume J := by
        rw [hfn_eq, setLIntegral_indicator measurableSet_Ioo, setLIntegral_const,
          Set.inter_eq_self_of_subset_left (hU_sub k hk), Real.volume_Ioo]
        have hvolU : 2 * δ = x₀ + (k : ℝ) * t₁ + δ - (x₀ + (k : ℝ) * t₁ - δ) := by ring
        have hvolProd : 2 * δ * (32 / δ) = 64 := by
          rw [mul_assoc, mul_div_cancel₀ _ hδ_pos.ne']; norm_num
        rw [← hvolU, mul_comm, ← ENNReal.ofReal_mul (by positivity), hvolProd, hvolJ]
      rw [intervalLpAvg_def, setLAverage_eq, hint, ENNReal.div_self
        (by rw [hvolJ]; exact (ENNReal.ofReal_pos.mpr (by norm_num)).ne')
        (by rw [hvolJ]; exact ENNReal.ofReal_ne_top), ENNReal.one_rpow]
    have htree := sum_admissibleTrilinearForm_le_localTreeConst (c₀ := 1 / 4) (C₀ := C₀')
      (ker := fun _ ↦ K) hroot hspread
      (fun I hI ↦ by rw [Finset.mem_singleton.mp hI]; exact hK')
      ⟨hmeas 0, hmeas 1, hmeas 2, hmeas 3⟩
      (fun I hI ↦ by
        rw [Finset.mem_singleton.mp hI]
        exact ⟨hnorm 0 (by norm_num), hnorm 1 (by norm_num),
          hnorm 2 (by norm_num), hnorm 3 (by norm_num)⟩)
    simp only [Finset.sum_singleton] at htree
    have hvolJ_ne_zero : volume J ≠ 0 := by simp [J]
    have hvolJ_ne_top : volume J ≠ ⊤ := by simp [J]
    have hform_le : ‖admissibleTrilinearForm K (g 0) (g 1) (g 2) (g 3)‖ₑ ≤
        localTreeConst 2 (1 / 4) C₀' q 0 :=
      (ENNReal.mul_le_mul_iff_right hvolJ_ne_zero hvolJ_ne_top).mp <| by
        simpa only [mul_comm (localTreeConst 2 (1 / 4) C₀' q 0) (volume J)] using htree
    have hh_abs := admissibleTrilinearForm_indicator_lower_bound hcont hK₁ hδ_pos
      ((min_le_left _ _).trans (min_le_left _ _)) hball
    have hsmul : admissibleTrilinearForm K (g 0) (g 1) (g 2) (g 3) =
        a ^ 4 * admissibleTrilinearForm K (hfn 0) (hfn 1) (hfn 2) (hfn 3) := by
      simpa only [show a * a * a * a = a ^ 4 by ring] using
        admissibleTrilinearForm_const_smul K a a a a (hfn 0) (hfn 1) (hfn 2) (hfn 3)
    have ha4 : a ^ 4 = (32 : ℝ) ^ (4 / q) / (δ ^ 2 * δ ^ α) :=
      calc a ^ 4 = ((32 / δ) ^ (1 / q)) ^ (4 : ℝ) := by norm_cast
        _ = (32 / δ) ^ (4 / q) := by
          rw [← Real.rpow_mul (by positivity), show (1 / q) * 4 = 4 / q by ring]
        _ = (32 : ℝ) ^ (4 / q) / δ ^ (4 / q) := Real.div_rpow (by norm_num) hδ_pos.le _
        _ = (32 : ℝ) ^ (4 / q) / (δ ^ 2 * δ ^ α) := by
          rw [show (4 : ℝ) / q = 2 + α by dsimp [α]; ring, Real.rpow_add hδ_pos, Real.rpow_two]
    have hδα : δ ^ α ≤ κ / M :=
      (Real.rpow_le_rpow hδ_pos.le (min_le_right _ _) hα_pos.le).trans_eq <| by
        rw [← Real.rpow_mul (div_pos hκ_pos hM).le, one_div_mul_cancel hα_pos.ne', Real.rpow_one]
    have hg_abs : M ≤ |admissibleTrilinearForm K (g 0) (g 1) (g 2) (g 3)| := by
      rw [hsmul, abs_mul, abs_of_pos (pow_pos ha_pos 4)]
      calc M = κ / (κ / M) := by field_simp [hM.ne', hκ_pos.ne']
        _ ≤ κ / δ ^ α :=
          div_le_div_of_nonneg_left hκ_pos.le (Real.rpow_pos_of_pos hδ_pos _) hδα
        _ = a ^ 4 * (c * (δ ^ 2 / 4)) := by rw [ha4]; dsimp [κ]; field_simp [hδ_pos.ne']
        _ ≤ a ^ 4 * |admissibleTrilinearForm K (hfn 0) (hfn 1) (hfn 2) (hfn 3)| :=
          mul_le_mul_of_nonneg_left hh_abs (pow_pos ha_pos 4).le
    rw [Real.eNorm_eq_ofReal_abs] at hform_le
    exact (ENNReal.ofReal_le_ofReal hg_abs).trans hform_le
  refine ⟨C₀', hC₀'_ge, ?_⟩
  by_contra hne
  have hle := (ENNReal.ofReal_le_iff_le_toReal hne).mp
    (hlow ((localTreeConst 2 (1 / 4) C₀' q 0).toReal + 1) (by positivity))
  linarith

end BaseCaseAndSharpness

/-! ### 2. Normalized Local Trilinear Bound Hypothesis -/

section NormalizedLocalBoundHypothesis

/-- Normalized local trilinear tree bound hypothesis: asserts that for every support margin `c₀ > 0`
and admissibility constant `C₀ ≥ 1`, there exists an upper exponent `q_star ∈ (2, 3)` such that
`HasNormalizedLocalTrilinearBound 2 c₀ C₀ q` holds for every `q ∈ (2, q_star)`. -/
@[expose] def NormalizedLocalTrilinearBoundHypothesis : Prop :=
  ∀ ⦃c₀ C₀ : ℝ⦄, 0 < c₀ → 1 ≤ C₀ →
    ∃ q_star ∈ Set.Ioo (2 : ℝ) 3,
      ∀ q ∈ Set.Ioo (2 : ℝ) q_star, HasNormalizedLocalTrilinearBound 2 c₀ C₀ q

/-- Unfolding characterization of `NormalizedLocalTrilinearBoundHypothesis`. -/
theorem normalizedLocalTrilinearBoundHypothesis_iff :
    NormalizedLocalTrilinearBoundHypothesis ↔
      ∀ ⦃c₀ C₀ : ℝ⦄, 0 < c₀ → 1 ≤ C₀ →
        ∃ q_star ∈ Set.Ioo (2 : ℝ) 3,
          ∀ q ∈ Set.Ioo (2 : ℝ) q_star, HasNormalizedLocalTrilinearBound 2 c₀ C₀ q :=
  Iff.rfl

end NormalizedLocalBoundHypothesis

/-! ### 3. Conditional Consequences via Stopping-Time Absorption -/

section NormalizedLocalBoundCorollaries

/-- Uniform-in-scale local tree constant bound deduced from
`NormalizedLocalTrilinearBoundHypothesis` via stopping-time absorption: for every `c₀ > 0` and
`C₀ ≥ 1`, there exists `q_star ∈ (2, 3)` such that for every `q ∈ (2, q_star)`, there is a finite
constant `B > 0` with `localTreeConst 2 c₀ C₀ q N ≤ ENNReal.ofReal B` uniformly over all
`N : ℕ`. -/
theorem uniform_local_trilinear_bound_of_hypothesis
    (hNLB : NormalizedLocalTrilinearBoundHypothesis) {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 1 ≤ C₀) :
    ∃ q_star ∈ Set.Ioo (2 : ℝ) 3, ∀ q ∈ Set.Ioo (2 : ℝ) q_star,
      ∃ B > 0, ∀ N : ℕ, localTreeConst 2 c₀ C₀ q N ≤ ENNReal.ofReal B := by
  obtain ⟨q_star, hq_star, hbound⟩ := hNLB hc₀ hC₀
  exact ⟨q_star, hq_star, fun q hq ↦
    uniform_local_trilinear_bound_of_normalized (by linarith) hq.1.le (hbound q hq)⟩

/-- Dyadic local `3 / 4`-sparse domination on finite rooted subtrees deduced from
`NormalizedLocalTrilinearBoundHypothesis` via stopping-time absorption. -/
theorem local_sparse_domination_of_hypothesis
    (hNLB : NormalizedLocalTrilinearBoundHypothesis) {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 1 ≤ C₀) :
    ∃ q_star ∈ Set.Ioo (2 : ℝ) 3, ∀ q ∈ Set.Ioo (2 : ℝ) q_star,
      ∃ C > 0, ∀ (𝒟 : DyadicLattice 2) (J : Set ℝ) (𝒯 : Finset (Set ℝ)),
        IsFiniteRootedSubtree 𝒟 J 𝒯 →
        ∀ (ker : Set ℝ → ℝ × ℝ → ℝ), (∀ I ∈ 𝒯, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) →
        ∀ (f₁ f₂ f₃ f₄ : ℝ → ℝ),
          (AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
           AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume) →
          (intervalLpAvg q f₁ J ≠ ⊤ ∧ intervalLpAvg q f₂ J ≠ ⊤ ∧
           intervalLpAvg q f₃ J ≠ ⊤ ∧ intervalLpAvg q f₄ J ≠ ⊤) →
          ∃ 𝒮 : Finset (Set ℝ), 𝒮 ⊆ 𝒯 ∧ IsSparseIntervalFamily (3 / 4) (𝒮 : Set (Set ℝ)) ∧
            ∑ I ∈ 𝒯, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
              ENNReal.ofReal C * quadSparseForm q (𝒮 : Set (Set ℝ)) f₁ f₂ f₃ f₄ := by
  obtain ⟨q_star, hq_star, hbound⟩ := hNLB hc₀ hC₀
  exact ⟨q_star, hq_star, fun q hq ↦
    local_sparse_domination_of_normalized (by linarith) hq.1.le (hbound q hq)⟩

/-- Dyadic local `3 / 4`-sparse domination on arbitrary finite dyadic collections deduced from
`NormalizedLocalTrilinearBoundHypothesis` via stopping-time absorption. -/
theorem local_sparse_domination_finset_of_hypothesis
    (hNLB : NormalizedLocalTrilinearBoundHypothesis) {c₀ C₀ : ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 1 ≤ C₀) :
    ∃ q_star ∈ Set.Ioo (2 : ℝ) 3, ∀ q ∈ Set.Ioo (2 : ℝ) q_star,
      ∃ C > 0, ∀ (𝒟 : DyadicLattice 2) (ℱ : Finset (Set ℝ)), (∀ I ∈ ℱ, I ∈ 𝒟.intervals) →
        ∀ (ker : Set ℝ → ℝ × ℝ → ℝ), (∀ I ∈ ℱ, IsAdmissibleTrilinearKernel c₀ C₀ I (ker I)) →
        ∀ (f₁ f₂ f₃ f₄ : ℝ → ℝ),
          (AEMeasurable f₁ volume ∧ AEMeasurable f₂ volume ∧
           AEMeasurable f₃ volume ∧ AEMeasurable f₄ volume) →
          (∀ Q ∈ 𝒟.intervals, intervalLpAvg q f₁ Q ≠ ⊤ ∧ intervalLpAvg q f₂ Q ≠ ⊤ ∧
            intervalLpAvg q f₃ Q ≠ ⊤ ∧ intervalLpAvg q f₄ Q ≠ ⊤) →
          ∃ 𝒮 : Finset (Set ℝ), (∀ Q ∈ 𝒮, Q ∈ 𝒟.intervals) ∧
            IsSparseIntervalFamily (3 / 4) (𝒮 : Set (Set ℝ)) ∧
            ∑ I ∈ ℱ, volume I * ‖admissibleTrilinearForm (ker I) f₁ f₂ f₃ f₄‖ₑ ≤
              ENNReal.ofReal C * quadSparseForm q (𝒮 : Set (Set ℝ)) f₁ f₂ f₃ f₄ := by
  obtain ⟨q_star, hq_star, hbound⟩ := hNLB hc₀ hC₀
  exact ⟨q_star, hq_star, fun q hq ↦
    local_sparse_domination_finset_of_normalized (by linarith) hq.1.le (hbound q hq)⟩

end NormalizedLocalBoundCorollaries

end PaperLib.MeasureTheory
