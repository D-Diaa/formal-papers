/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.DiscreteGaussian
public import PaperLib.Probability.CentralLimitTheorem.LatticeLocal.Gnedenko

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi

/-!
# Asymptotic Shannon Entropy of Lattice Sums

This module proves asymptotic Shannon entropy convergence under the shifted lattice local central
limit theorem and the Gavalakis–Kontoyiannis / Takano asymptotic Shannon entropy expansion for
i.i.d. lattice-supported real random variables:

1. **Asymptotic Shannon entropy under `SatisfiesShiftedLatticeLocalCLTWith`
   (`InformationTheory.tendsto_shannonEntropyRV_of_satisfiesShiftedLatticeLocalCLTWith`)**:
   proves `(shannonEntropyRV (S N) P).toReal - (1 / 2) * log (2 π e N v) → 0` for any sequence
   `S : ℕ → Ω → ℤ` satisfying the shifted lattice local CLT with variance `v > 0` and
   `𝔼[(S_N - N m)^2] = N v` eventually.
2. **Gavalakis–Kontoyiannis / Takano lattice sum asymptotic Shannon entropy
   (`InformationTheory.tendsto_shannonEntropyRV_sum_lattice`)**: for i.i.d. square-integrable
   real random variables `X_k` supported on `a + h ℤ` (`h > 0`) with maximal span `h`, proves
   `0 < Var(X_0)`, `H_P(∑_{k < N} X_k) < ∞` for all `N`, and
   `H_P(∑_{k < N} X_k) - ((1 / 2) * log N + (1 / 2) * log (2 π e Var(X_0) / h^2)) → 0`.
3. **Concrete `[Nontrivial]` witness (`InformationTheory.lattice_clt_entropy_witness`)**:
   instantiates `tendsto_shannonEntropyRV_sum_lattice` on `ℕ → Fin 3` with step `h = 2`,
   shift `a = 1 / 3`, and nonuniform probabilities `(1 / 2, 1 / 4, 1 / 4)`.

## Main declarations

- `InformationTheory.tendsto_shannonEntropyRV_of_satisfiesShiftedLatticeLocalCLTWith`:
  asymptotic Shannon entropy convergence under `SatisfiesShiftedLatticeLocalCLTWith`.
- `InformationTheory.tendsto_shannonEntropyRV_sum_lattice`: Gavalakis–Kontoyiannis / Takano
  asymptotic Shannon entropy theorem for i.i.d. lattice-supported random variables.
- `InformationTheory.lattice_clt_entropy_witness`: concrete `[Nontrivial]` witness on `ℕ → Fin 3`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace InformationTheory

/-! ### 1. Riemann-Sum Approximation for the Second-Moment Gaussian Integral -/

section GaussianRiemannApproximation

private def gaussSqDensity (x : ℝ) : ℝ :=
  (x ^ 2 / (2 * √(2 * Real.pi))) * Real.exp (-x ^ 2 / 2)

private lemma gaussSqDensity_neg (x : ℝ) : gaussSqDensity (-x) = gaussSqDensity x := by
  dsimp only [gaussSqDensity]; rw [neg_sq]

private lemma gaussSqDensity_nonneg (x : ℝ) : 0 ≤ gaussSqDensity x := by
  dsimp only [gaussSqDensity]; positivity

private lemma gaussSqDensity_le_one (x : ℝ) : gaussSqDensity x ≤ 1 := by
  have h1 : x ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
    have h := Real.add_one_le_exp (x ^ 2 / 2 - 1)
    linarith [Real.exp_le_exp.mpr (by linarith : x ^ 2 / 2 - 1 ≤ x ^ 2 / 2)]
  have h2 : (x ^ 2 / 2) * Real.exp (-x ^ 2 / 2) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (-x ^ 2 / 2)).le
    rwa [← Real.exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring, Real.exp_zero] at hmul
  have hpi : 1 ≤ √(2 * Real.pi) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith [Real.two_le_pi])
  dsimp only [gaussSqDensity]
  calc (x ^ 2 / (2 * √(2 * Real.pi))) * Real.exp (-x ^ 2 / 2)
    _ = ((x ^ 2 / 2) * Real.exp (-x ^ 2 / 2)) / √(2 * Real.pi) := by ring
    _ ≤ 1 / 1 := div_le_div₀ zero_le_one h2 zero_lt_one hpi
    _ = 1 := div_one 1

private lemma hasDerivAt_gaussSqDensity (x : ℝ) :
    HasDerivAt gaussSqDensity
      ((x * (2 - x ^ 2) / (2 * √(2 * Real.pi))) * Real.exp (-x ^ 2 / 2)) x := by
  have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / (2 * √(2 * Real.pi)))
      ((2 * x) / (2 * √(2 * Real.pi))) x := by
    simpa using (hasDerivAt_pow 2 x).div_const (2 * √(2 * Real.pi))
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
      (Real.exp (-x ^ 2 / 2) * (-x)) x := by
    have hinner : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-x) x :=
      ((hasDerivAt_pow 2 x).neg.div_const 2).congr_deriv (by ring)
    exact (Real.hasDerivAt_exp (-x ^ 2 / 2)).comp x hinner
  exact (hx2.mul hexp).congr_deriv (by ring)

private lemma continuous_gaussSqDensity : Continuous gaussSqDensity := by
  unfold gaussSqDensity; fun_prop

private lemma monotoneOn_gaussSqDensity_zero_sqrt_two :
    MonotoneOn gaussSqDensity (Set.Icc 0 (√2)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (√2))
    continuous_gaussSqDensity.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun x _ ↦ (hasDerivAt_gaussSqDensity x).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro x hx; rw [Set.mem_Ioo] at hx; rw [(hasDerivAt_gaussSqDensity x).deriv]
    have hsq : x ^ 2 ≤ 2 := by
      have h := pow_le_pow_left₀ hx.1.le hx.2.le 2; rwa [Real.sq_sqrt zero_le_two] at h
    exact mul_nonneg (div_nonneg (mul_nonneg hx.1.le (by linarith)) (by positivity))
      (Real.exp_pos _).le

private lemma antitoneOn_gaussSqDensity_of_sqrt_two_le (b : ℝ) :
    AntitoneOn gaussSqDensity (Set.Icc (√2) b) := by
  refine antitoneOn_of_deriv_nonpos (convex_Icc (√2) b)
    continuous_gaussSqDensity.continuousOn ?_ ?_
  · rw [interior_Icc]
    exact fun x _ ↦ (hasDerivAt_gaussSqDensity x).differentiableAt.differentiableWithinAt
  · rw [interior_Icc]; intro x hx; rw [Set.mem_Ioo] at hx; rw [(hasDerivAt_gaussSqDensity x).deriv]
    have hx_nonneg : 0 ≤ x := (Real.sqrt_nonneg 2).trans hx.1.le
    have hsq : 2 ≤ x ^ 2 := by
      have h := pow_le_pow_left₀ (Real.sqrt_nonneg 2) hx.1.le 2; rwa [Real.sq_sqrt zero_le_two] at h
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hx_nonneg (by linarith))
        (by positivity)) (Real.exp_pos _).le

private lemma monotoneOn_gaussSqDensity_of_le_neg_sqrt_two (a : ℝ) :
    MonotoneOn gaussSqDensity (Set.Icc a (-√2)) := fun x hx y hy hxy ↦ by
  rw [← gaussSqDensity_neg x, ← gaussSqDensity_neg y]
  exact antitoneOn_gaussSqDensity_of_sqrt_two_le (-a)
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (neg_le_neg hxy)

private lemma antitoneOn_gaussSqDensity_neg_sqrt_two_zero :
    AntitoneOn gaussSqDensity (Set.Icc (-√2) 0) := fun x hx y hy hxy ↦ by
  rw [← gaussSqDensity_neg x, ← gaussSqDensity_neg y]
  exact monotoneOn_gaussSqDensity_zero_sqrt_two
    ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
    (neg_le_neg hxy)

private lemma integrable_gaussSqDensity : Integrable gaussSqDensity := by
  have hint := integrable_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (-1 : ℝ) < 2)
  refine (hint.const_mul (1 / (2 * √(2 * Real.pi)))).congr (ae_of_all _ fun x ↦ ?_)
  dsimp only [gaussSqDensity]
  rw [Real.rpow_two, show -(1 / 2 : ℝ) * x ^ 2 = -x ^ 2 / 2 by ring]
  ring

private lemma integral_gaussSqDensity : ∫ x : ℝ, gaussSqDensity x = 1 / 2 := by
  have hvar : Var[fun x : ℝ ↦ x; gaussianReal 0 1] = 1 := variance_fun_id_gaussianReal
  rw [variance_of_integral_eq_zero measurable_id'.aemeasurable
    (integral_id_gaussianReal (μ := 0) (v := 1)),
    integral_gaussianReal_eq_integral_smul (by norm_num : (1 : ℝ≥0) ≠ 0)] at hvar
  have heq : gaussSqDensity = fun x : ℝ ↦ (1 / 2 : ℝ) * (gaussianPDFReal 0 1 x • x ^ 2) := by
    ext x; dsimp only [gaussSqDensity, gaussianPDFReal]
    rw [smul_eq_mul, NNReal.coe_one, mul_one, mul_one]; ring_nf
  rw [heq, integral_const_mul, hvar, mul_one]

private lemma tendsto_intervalIntegral_gaussSqDensity :
    Tendsto (fun M : ℝ ↦ ∫ x in (-M)..M, gaussSqDensity x) atTop (𝓝 (1 / 2)) := by
  have hint := integrable_gaussSqDensity
  have hrew : ∀ᶠ M : ℝ in atTop,
      (∫ x in (-M)..M, gaussSqDensity x) =
        ∫ x : ℝ, (Set.Icc (-M) M).indicator gaussSqDensity x := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with M hM
    rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc,
      integral_indicator measurableSet_Icc]
  rw [← integral_gaussSqDensity]
  refine Tendsto.congr' (EventuallyEq.symm hrew) ?_
  refine tendsto_integral_filter_of_dominated_convergence gaussSqDensity
    (Eventually.of_forall fun M ↦ hint.aestronglyMeasurable.indicator measurableSet_Icc)
    (Eventually.of_forall fun M ↦ ae_of_all _ fun x ↦ ?_) hint ?_
  · rw [Real.norm_eq_abs, abs_of_nonneg
      (Set.indicator_nonneg (fun y _ ↦ gaussSqDensity_nonneg y) x)]
    exact Set.indicator_le_self' (fun y _ ↦ gaussSqDensity_nonneg y) x
  · refine ae_of_all _ fun x ↦ tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop |x|] with M hM
    exact (Set.indicator_of_mem (abs_le.mp hM) _).symm

private lemma intervalIntegral_le_sum_of_monotoneOn
    {φ : ℝ → ℝ} {a b c Δ C : ℝ} (hab : a ≤ b) (hΔ : 0 < Δ) (hC : 0 ≤ C)
    (hmono : MonotoneOn φ (Set.Icc a b))
    (hφ : ∀ x ∈ Set.Icc a b, 0 ≤ φ x ∧ φ x ≤ C) (W : Finset ℤ)
    (hW : ∀ k : ℤ, ((k : ℝ) - c) * Δ ∈ Set.Icc a b → k ∈ W) :
    ∫ x in a..b, φ x ≤
      (∑ k ∈ W.filter (fun k : ℤ ↦ ((k : ℝ) - c) * Δ ∈ Set.Icc a b),
        Δ * φ (((k : ℝ) - c) * Δ)) + Δ * C := by
  classical
  let u : ℤ → ℝ := fun k ↦ ((k : ℝ) - c) * Δ
  let F : Finset ℤ := W.filter (fun k : ℤ ↦ u k ∈ Set.Icc a b)
  have hint_ab : IntervalIntegrable φ volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (hmono.integrableOn_isCompact isCompact_Icc (μ := volume)).mono_set
      Set.Ioc_subset_Icc_self
  rcases le_or_gt b (a + Δ) with hshort | hlong
  · have hle : ∫ x in a..b, φ x ≤ C * (b - a) := by
      refine (intervalIntegral.integral_mono_on hab hint_ab intervalIntegrable_const
        fun x hx ↦ (hφ x hx).2).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have hsum_nn : 0 ≤ ∑ k ∈ F, Δ * φ (u k) :=
      Finset.sum_nonneg fun k hk ↦ mul_nonneg hΔ.le (hφ _ (Finset.mem_filter.mp hk).2).1
    nlinarith
  · have hab' : a ≤ b - Δ := by linarith
    have hbb' : b - Δ ≤ b := by linarith
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hint_ab.mono_set (Set.uIcc_subset_uIcc_left (Set.mem_uIcc_of_le hab' hbb')))
      (hint_ab.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hab' hbb')))
    have htail : ∫ x in (b - Δ)..b, φ x ≤ Δ * C := by
      refine (intervalIntegral.integral_mono_on hbb'
        (hint_ab.mono_set (Set.uIcc_subset_uIcc_right (Set.mem_uIcc_of_le hab' hbb')))
        intervalIntegrable_const fun x hx ↦ (hφ x ⟨hab'.trans hx.1, hx.2⟩).2).trans_eq ?_
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    let g : ℝ → ℝ := fun x ↦
      ∑ k ∈ F, (Set.Ioc (u (k - 1)) (u k)).indicator (fun _ ↦ φ (u k)) x
    have hg_int : Integrable g :=
      integrable_finsetSum F fun k _ ↦
        (integrableOn_const (hs := by simp [Real.volume_Ioc])).integrable_indicator
          measurableSet_Ioc
    have hpt : ∀ x ∈ Set.Ioc a (b - Δ), φ x ≤ g x := fun x hx ↦ by
      rw [Set.mem_Ioc] at hx
      let k : ℤ := ⌈x / Δ + c⌉
      have hx_le_uk : x ≤ u k := by
        dsimp only [u]; have := mul_le_mul_of_nonneg_right (Int.le_ceil (x / Δ + c)) hΔ.le
        have hid : (x / Δ + c) * Δ = x + c * Δ := by field_simp [hΔ.ne']
        linarith
      have huk_lt : u k < x + Δ := by
        dsimp only [u]; have := mul_lt_mul_of_pos_right (Int.ceil_lt_add_one (x / Δ + c)) hΔ
        have hid : (x / Δ + c + 1) * Δ = x + c * Δ + Δ := by field_simp [hΔ.ne']
        linarith
      have huk_minus : u (k - 1) < x := by
        have hstep : u (k - 1) = u k - Δ := by dsimp only [u]; push_cast; ring
        linarith
      have huk_mem : u k ∈ Set.Icc a b :=
        ⟨hx.1.le.trans hx_le_uk, huk_lt.le.trans (by linarith [hx.2])⟩
      have hkF : k ∈ F := Finset.mem_filter.mpr ⟨hW k huk_mem, huk_mem⟩
      have hφ_le : φ x ≤ φ (u k) := hmono ⟨hx.1.le, hx.2.trans hbb'⟩ huk_mem hx_le_uk
      have hind_eq : (Set.Ioc (u (k - 1)) (u k)).indicator (fun _ ↦ φ (u k)) x = φ (u k) :=
        Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨huk_minus, hx_le_uk⟩) _
      calc φ x
        _ ≤ φ (u k) := hφ_le
        _ = (Set.Ioc (u (k - 1)) (u k)).indicator (fun _ ↦ φ (u k)) x := hind_eq.symm
        _ ≤ g x := Finset.single_le_sum
              (f := fun j ↦ (Set.Ioc (u (j - 1)) (u j)).indicator (fun _ ↦ φ (u j)) x)
              (fun j hj ↦ Set.indicator_nonneg (fun _ _ ↦ (hφ _ (Finset.mem_filter.mp hj).2).1) x)
              hkF
    have hmain : ∫ x in a..(b - Δ), φ x ≤ ∑ k ∈ F, Δ * φ (u k) := by
      rw [intervalIntegral.integral_of_le hab']
      calc ∫ x in Set.Ioc a (b - Δ), φ x
        _ ≤ ∫ x in Set.Ioc a (b - Δ), g x :=
            setIntegral_mono_on (hint_ab.mono_set (Set.uIcc_subset_uIcc_left
              (Set.mem_uIcc_of_le hab' hbb'))).1 hg_int.integrableOn measurableSet_Ioc hpt
        _ = ∑ k ∈ F, ∫ x in Set.Ioc a (b - Δ),
              (Set.Ioc (u (k - 1)) (u k)).indicator (fun _ ↦ φ (u k)) x :=
            integral_finsetSum F fun k _ ↦
              ((integrableOn_const (hs := by simp [Real.volume_Ioc])).integrable_indicator
                measurableSet_Ioc).integrableOn
        _ ≤ ∑ k ∈ F, ∫ x : ℝ, (Set.Ioc (u (k - 1)) (u k)).indicator (fun _ ↦ φ (u k)) x := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_int : Integrable ((Set.Ioc (u (k - 1)) (u k)).indicator (fun _ ↦ φ (u k))) :=
              (integrableOn_const (hs := by simp [Real.volume_Ioc])).integrable_indicator
                measurableSet_Ioc
            exact setIntegral_le_integral hk_int
              (ae_of_all _ fun x ↦ Set.indicator_nonneg
                (fun _ _ ↦ (hφ _ (Finset.mem_filter.mp hk).2).1) x)
        _ = ∑ k ∈ F, Δ * φ (u k) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [integral_indicator measurableSet_Ioc, setIntegral_const, Measure.real,
              Real.volume_Ioc, smul_eq_mul]
            have hdiff : u k - u (k - 1) = Δ := by dsimp only [u]; push_cast; ring
            rw [hdiff, ENNReal.toReal_ofReal hΔ.le]
    linarith

private lemma intervalIntegral_le_sum_of_antitoneOn
    {φ : ℝ → ℝ} {a b c Δ C : ℝ} (hab : a ≤ b) (hΔ : 0 < Δ) (hC : 0 ≤ C)
    (hanti : AntitoneOn φ (Set.Icc a b))
    (hφ : ∀ x ∈ Set.Icc a b, 0 ≤ φ x ∧ φ x ≤ C) (W : Finset ℤ)
    (hW : ∀ k : ℤ, ((k : ℝ) - c) * Δ ∈ Set.Icc a b → k ∈ W) :
    ∫ x in a..b, φ x ≤
      (∑ k ∈ W.filter (fun k : ℤ ↦ ((k : ℝ) - c) * Δ ∈ Set.Icc a b),
        Δ * φ (((k : ℝ) - c) * Δ)) + Δ * C := by
  classical
  let φ' : ℝ → ℝ := fun x ↦ φ (-x)
  let W' : Finset ℤ := W.map ⟨Neg.neg, neg_injective⟩
  have hmono : MonotoneOn φ' (Set.Icc (-b) (-a)) := fun x hx y hy hxy ↦
    hanti ⟨by linarith [hy.2], by linarith [hy.1]⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩
      (neg_le_neg hxy)
  have hφ' : ∀ x ∈ Set.Icc (-b) (-a), 0 ≤ φ' x ∧ φ' x ≤ C := fun x hx ↦
    hφ (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hW' : ∀ k : ℤ, ((k : ℝ) - (-c)) * Δ ∈ Set.Icc (-b) (-a) → k ∈ W' := fun k hk ↦ by
    have hmem : (((-k : ℤ) : ℝ) - c) * Δ ∈ Set.Icc a b := by
      have heq : (((-k : ℤ) : ℝ) - c) * Δ = -(((k : ℝ) - (-c)) * Δ) := by push_cast; ring
      rw [heq]; exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
    exact Finset.mem_map.mpr ⟨-k, hW (-k) hmem, neg_neg k⟩
  have h := intervalIntegral_le_sum_of_monotoneOn (neg_le_neg hab) hΔ hC hmono hφ' W' hW'
  have hint_eq : ∫ x in (-b)..(-a), φ' x = ∫ x in a..b, φ x := by
    have hcomp := intervalIntegral.integral_comp_neg (f := φ) (a := -b) (b := -a)
    rw [neg_neg, neg_neg] at hcomp
    exact hcomp
  have hsum_eq : (∑ k ∈ W'.filter (fun k : ℤ ↦ ((k : ℝ) - (-c)) * Δ ∈ Set.Icc (-b) (-a)),
      Δ * φ' (((k : ℝ) - (-c)) * Δ)) =
      ∑ k ∈ W.filter (fun k : ℤ ↦ ((k : ℝ) - c) * Δ ∈ Set.Icc a b),
        Δ * φ (((k : ℝ) - c) * Δ) := by
    refine Finset.sum_nbij (fun k : ℤ ↦ -k) (fun k hk ↦ ?_)
      (fun _ _ _ _ h1 ↦ neg_injective h1) (fun k hk ↦ ?_) (fun k _ ↦ ?_)
    · obtain ⟨hkW', hk_mem⟩ := Finset.mem_filter.mp hk
      obtain ⟨j, hjW, hkj⟩ := Finset.mem_map.mp hkW'
      have hk_eq : k = -j := hkj.symm
      rw [hk_eq, neg_neg]
      refine Finset.mem_filter.mpr ⟨hjW, ?_⟩
      have heq : (((-j : ℤ) : ℝ) - (-c)) * Δ = -(((j : ℝ) - c) * Δ) := by push_cast; ring
      rw [hk_eq, heq] at hk_mem
      exact ⟨by linarith [hk_mem.2], by linarith [hk_mem.1]⟩
    · obtain ⟨hkW, hk_mem⟩ := Finset.mem_filter.mp hk
      refine ⟨-k, Finset.mem_filter.mpr ⟨Finset.mem_map.mpr ⟨k, hkW, rfl⟩, ?_⟩, neg_neg k⟩
      have heq : (((-k : ℤ) : ℝ) - (-c)) * Δ = -(((k : ℝ) - c) * Δ) := by push_cast; ring
      rw [heq]
      exact ⟨by linarith [hk_mem.2], by linarith [hk_mem.1]⟩
    · dsimp only [φ']
      have heq : -(((k : ℝ) - (-c)) * Δ) = (((-k : ℤ) : ℝ) - c) * Δ := by push_cast; ring
      rw [heq]
  linarith

private lemma ind_four_pieces_le (M x : ℝ) :
    (if x ∈ Set.Icc (-M) (-√2) then (1 : ℝ) else 0) +
    (if x ∈ Set.Icc (-√2) 0 then 1 else 0) +
    (if x ∈ Set.Icc 0 (√2) then 1 else 0) +
    (if x ∈ Set.Icc (√2) M then 1 else 0) ≤
    1 + (if x = -√2 then 1 else 0) + (if x = 0 then 1 else 0) + (if x = √2 then 1 else 0) := by
  have hs : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  rcases lt_trichotomy x (-√2) with h1 | rfl | h1
  · have hA : x ∉ Set.Icc (-√2) 0 := fun h ↦ by linarith [h.1]
    have hB : x ∉ Set.Icc 0 (√2) := fun h ↦ by linarith [h.1]
    have hC : x ∉ Set.Icc (√2) M := fun h ↦ by linarith [h.1]
    simp only [hA, hB, hC, ↓reduceIte, add_zero]; split_ifs <;> norm_num
  · have hA : (-√2) ∉ Set.Icc 0 (√2) := fun h ↦ by linarith [h.1]
    have hB : (-√2) ∉ Set.Icc (√2) M := fun h ↦ by linarith [h.1]
    simp only [hA, hB, ↓reduceIte, add_zero]; split_ifs <;> norm_num
  · have hA : x ∉ Set.Icc (-M) (-√2) := fun h ↦ by linarith [h.2]
    rcases lt_trichotomy x 0 with h2 | rfl | h2
    · have hB : x ∉ Set.Icc 0 (√2) := fun h ↦ by linarith [h.1]
      have hC : x ∉ Set.Icc (√2) M := fun h ↦ by linarith [h.1]
      simp only [hA, hB, hC, ↓reduceIte, zero_add, add_zero]; split_ifs <;> norm_num
    · have hB : (0 : ℝ) ∉ Set.Icc (√2) M := fun h ↦ by linarith [h.1]
      simp only [hA, hB, ↓reduceIte, zero_add, add_zero]; split_ifs <;> norm_num
    · have hB : x ∉ Set.Icc (-√2) 0 := fun h ↦ by linarith [h.2]
      rcases lt_trichotomy x (√2) with h3 | rfl | h3
      · have hC : x ∉ Set.Icc (√2) M := fun h ↦ by linarith [h.1]
        simp only [hA, hB, hC, ↓reduceIte, zero_add, add_zero]; split_ifs <;> norm_num
      · simp only [hA, hB, ↓reduceIte, zero_add]; split_ifs <;> norm_num
      · have hC : x ∉ Set.Icc 0 (√2) := fun h ↦ by linarith [h.2]
        simp only [hA, hB, hC, ↓reduceIte, zero_add]; split_ifs <;> norm_num

private lemma four_piece_riemann_gaussSqDensity {M c Δ : ℝ} (hM : 2 ≤ M) (hΔ : 0 < Δ)
    (W : Finset ℤ) (hW : ∀ k : ℤ, ((k : ℝ) - c) * Δ ∈ Set.Icc (-M) M → k ∈ W) :
    ∫ x in (-M)..M, gaussSqDensity x ≤
      (∑ k ∈ W, Δ * gaussSqDensity (((k : ℝ) - c) * Δ)) + 11 * Δ := by
  classical
  have hsqrt2 : √2 < 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt2_pos : 0 < √2 := Real.sqrt_pos.mpr zero_lt_two
  have hint := integrable_gaussSqDensity
  have h1 := intervalIntegral_le_sum_of_monotoneOn (by linarith : -M ≤ -√2) hΔ zero_le_one
    (monotoneOn_gaussSqDensity_of_le_neg_sqrt_two (-M))
    (fun x _ ↦ ⟨gaussSqDensity_nonneg x, gaussSqDensity_le_one x⟩) W
    (fun k hk ↦ hW k ⟨hk.1, hk.2.trans (by linarith)⟩)
  have h2 := intervalIntegral_le_sum_of_antitoneOn (by linarith : -√2 ≤ 0) hΔ zero_le_one
    antitoneOn_gaussSqDensity_neg_sqrt_two_zero
    (fun x _ ↦ ⟨gaussSqDensity_nonneg x, gaussSqDensity_le_one x⟩) W
    (fun k hk ↦ hW k ⟨(by linarith : -M ≤ -√2).trans hk.1, hk.2.trans (by linarith)⟩)
  have h3 := intervalIntegral_le_sum_of_monotoneOn (by linarith : 0 ≤ √2) hΔ zero_le_one
    monotoneOn_gaussSqDensity_zero_sqrt_two
    (fun x _ ↦ ⟨gaussSqDensity_nonneg x, gaussSqDensity_le_one x⟩) W
    (fun k hk ↦ hW k ⟨(by linarith : -M ≤ 0).trans hk.1, hk.2.trans (by linarith)⟩)
  have h4 := intervalIntegral_le_sum_of_antitoneOn (by linarith : √2 ≤ M) hΔ zero_le_one
    (antitoneOn_gaussSqDensity_of_sqrt_two_le M)
    (fun x _ ↦ ⟨gaussSqDensity_nonneg x, gaussSqDensity_le_one x⟩) W
    (fun k hk ↦ hW k ⟨(by linarith : -M ≤ √2).trans hk.1, hk.2⟩)
  have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (a := -M) (b := -√2))
    (hint.intervalIntegrable (a := -√2) (b := 0))
  have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (a := 0) (b := √2))
    (hint.intervalIntegrable (a := √2) (b := M))
  have hsplit3 := intervalIntegral.integral_add_adjacent_intervals
    (hint.intervalIntegrable (a := -M) (b := 0))
    (hint.intervalIntegrable (a := 0) (b := M))
  let u : ℤ → ℝ := fun k ↦ ((k : ℝ) - c) * Δ
  let term : ℤ → ℝ := fun k ↦ Δ * gaussSqDensity (u k)
  have hterm_nn : ∀ k : ℤ, 0 ≤ term k := fun k ↦ mul_nonneg hΔ.le (gaussSqDensity_nonneg _)
  have hu_inj : Function.Injective u := fun j k hjk ↦ by
    dsimp only [u] at hjk
    have hsub := mul_right_cancel₀ hΔ.ne' hjk
    exact Int.cast_injective (α := ℝ) (by linarith)
  have hpoint_le : ∀ y : ℝ, (∑ k ∈ W, if u k = y then term k else 0) ≤ Δ := fun y ↦ by
    rw [← Finset.sum_filter]
    by_cases hex : ∃ k ∈ W, u k = y
    · obtain ⟨k₀, hk₀W, hk₀y⟩ := hex
      have hsub : W.filter (fun k ↦ u k = y) ⊆ {k₀} := fun k hk ↦ by
        simp only [Finset.mem_filter, Finset.mem_singleton] at hk ⊢
        exact hu_inj (hk.2.trans hk₀y.symm)
      calc (∑ k ∈ W.filter (fun k ↦ u k = y), term k)
        _ ≤ ∑ k ∈ ({k₀} : Finset ℤ), term k :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ ↦ hterm_nn k)
        _ = Δ * gaussSqDensity (u k₀) := by simp [term]
        _ ≤ Δ := by nlinarith [gaussSqDensity_le_one (u k₀)]
    · push Not at hex; rw [Finset.filter_eq_empty_iff.mpr hex]; simp [hΔ.le]
  have hsum_combine :
      (∑ k ∈ W.filter (fun k : ℤ ↦ u k ∈ Set.Icc (-M) (-√2)), term k) +
      (∑ k ∈ W.filter (fun k : ℤ ↦ u k ∈ Set.Icc (-√2) 0), term k) +
      (∑ k ∈ W.filter (fun k : ℤ ↦ u k ∈ Set.Icc 0 (√2)), term k) +
      (∑ k ∈ W.filter (fun k : ℤ ↦ u k ∈ Set.Icc (√2) M), term k) ≤
      (∑ k ∈ W, term k) + 3 * Δ := by
    simp only [Finset.sum_filter]
    have hpt_sum : ∀ k ∈ W,
        (if u k ∈ Set.Icc (-M) (-√2) then term k else 0) +
        (if u k ∈ Set.Icc (-√2) 0 then term k else 0) +
        (if u k ∈ Set.Icc 0 (√2) then term k else 0) +
        (if u k ∈ Set.Icc (√2) M then term k else 0) ≤
        term k + (if u k = -√2 then term k else 0) +
        (if u k = 0 then term k else 0) + (if u k = √2 then term k else 0) := fun k _ ↦ by
      have hmul := mul_le_mul_of_nonneg_left (ind_four_pieces_le M (u k)) (hterm_nn k)
      have hite : ∀ (P : Prop) [Decidable P],
          term k * (if P then (1 : ℝ) else 0) = if P then term k else 0 := fun P _ ↦ by
        split_ifs <;> ring
      simp only [mul_add, mul_one, hite] at hmul; exact hmul
    have htot := Finset.sum_le_sum hpt_sum
    simp only [Finset.sum_add_distrib] at htot ⊢
    linarith [hpoint_le (-√2), hpoint_le 0, hpoint_le (√2)]
  dsimp only [u, term] at hsum_combine; linarith

end GaussianRiemannApproximation

/-! ### 2. Asymptotic Shannon Entropy under `SatisfiesShiftedLatticeLocalCLTWith` -/

section ShiftedLatticeCLTEntropy

private lemma outside_window_negMulLog_sum_ge
    (p : ℤ → ℝ) (sc δ : ℝ) (W : Finset ℤ) (hsc : 0 < sc) (hδ : 0 ≤ δ)
    (hp_nn : ∀ k : ℤ, 0 ≤ p k) (hp_sum : Summable p) (hp_one : ∑' k : ℤ, p k = 1)
    (hdiff_sum : Summable (fun k : ℤ ↦ -p k * Real.log (sc * p k)))
    (hscp_le : ∀ k : ℤ, sc * p k ≤ 1 + δ) :
    -δ ≤ ∑' k : {k : ℤ // k ∉ W}, (-p k * Real.log (sc * p k)) := by
  have hout_pt : ∀ k : ℤ, -δ * p k ≤ -p k * Real.log (sc * p k) := fun k ↦ by
    rcases eq_or_lt_of_le (hp_nn k) with h0 | hpos
    · simp [← h0]
    · have hlog_le : Real.log (sc * p k) ≤ δ := by
        linarith [Real.log_le_log (mul_pos hsc hpos) (hscp_le k),
          Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + δ)]
      nlinarith
  have hp_compl_sum : Summable (fun k : {k : ℤ // k ∉ W} ↦ p k) := hp_sum.subtype _
  have hp_compl_le : (∑' k : {k : ℤ // k ∉ W}, p k) ≤ 1 := by
    rw [← hp_one]
    exact Summable.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ ↦ hp_nn _) (fun _ ↦ le_rfl) hp_compl_sum hp_sum
  calc -δ
    _ = -δ * 1 := by ring
    _ ≤ -δ * (∑' k : {k : ℤ // k ∉ W}, p k) :=
        mul_le_mul_of_nonpos_left hp_compl_le (by linarith)
    _ = ∑' k : {k : ℤ // k ∉ W}, (-δ * p k) := by rw [tsum_mul_left]
    _ ≤ ∑' k : {k : ℤ // k ∉ W}, (-p k * Real.log (sc * p k)) :=
        Summable.tsum_le_tsum (fun k ↦ hout_pt k) (hp_compl_sum.mul_left _) (hdiff_sum.subtype _)

private lemma inside_window_negMulLog_term_ge
    {pk gk sc quad M : ℝ} (hsc : 0 < sc) (hgk : 0 < gk)
    (hquad_nn : 0 ≤ quad) (hquad_le : quad ≤ M ^ 2 / 2)
    (hscg : sc * gk = Real.exp (-quad))
    (hdisc : |sc * pk - sc * gk| ≤ (1 / 2 : ℝ) * (sc * gk)) :
    gk * quad - (M ^ 2 / 2 + 3 / 2) * |pk - gk| ≤ -pk * Real.log (sc * pk) := by
  have hscp_bounds : (1 / 2 : ℝ) * (sc * gk) ≤ sc * pk ∧ sc * pk ≤ (3 / 2 : ℝ) * (sc * gk) := by
    have habs := abs_le.mp hdisc; constructor <;> linarith
  have hp_pos : 0 < pk := pos_of_mul_pos_right
    ((mul_pos (by norm_num : (0 : ℝ) < 1 / 2) (mul_pos hsc hgk)).trans_le hscp_bounds.1) hsc.le
  have hp_le_32 : pk / gk ≤ 3 / 2 := by
    rw [div_le_div_iff₀ hgk two_pos]
    have h := mul_le_mul_of_nonneg_left hscp_bounds.2 (inv_nonneg.mpr hsc.le)
    have hid1 : sc⁻¹ * (sc * pk) = pk := inv_mul_cancel_left₀ hsc.ne' _
    have hid2 : sc⁻¹ * ((3 / 2 : ℝ) * (sc * gk)) = (3 / 2 : ℝ) * gk := by
      field_simp [hsc.ne']
    linarith
  have hlog_split : Real.log (sc * pk) = -quad + Real.log (pk / gk) := by
    have heq : sc * pk = (sc * gk) * (pk / gk) := by field_simp [hgk.ne']
    rw [heq, Real.log_mul (mul_pos hsc hgk).ne' (div_pos hp_pos hgk).ne', hscg, Real.log_exp]
  have hlog_ratio : Real.log (pk / gk) ≤ (pk - gk) / gk := by
    have h := Real.log_le_sub_one_of_pos (div_pos hp_pos hgk)
    have hid : pk / gk - 1 = (pk - gk) / gk := by field_simp [hgk.ne']
    linarith
  have hterm1 : pk * quad - pk * ((pk - gk) / gk) ≤ -pk * Real.log (sc * pk) := by
    rw [hlog_split]
    have hmul := mul_le_mul_of_nonneg_left hlog_ratio hp_pos.le
    have heq : -pk * (-quad + Real.log (pk / gk)) = pk * quad - pk * Real.log (pk / gk) := by ring
    linarith
  have hterm2 : pk * ((pk - gk) / gk) ≤ (3 / 2 : ℝ) * |pk - gk| := by
    rw [show pk * ((pk - gk) / gk) = (pk / gk) * (pk - gk) by ring]
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (div_nonneg hp_pos.le hgk.le)).trans
      (mul_le_mul_of_nonneg_right hp_le_32 (abs_nonneg _))
  have hterm3 : gk * quad - (M ^ 2 / 2) * |pk - gk| ≤ pk * quad := by
    have hdiff_le : (gk - pk) * quad ≤ |pk - gk| * (M ^ 2 / 2) := by
      calc (gk - pk) * quad
        _ ≤ |gk - pk| * quad := mul_le_mul_of_nonneg_right (le_abs_self _) hquad_nn
        _ = |pk - gk| * quad := by rw [abs_sub_comm]
        _ ≤ |pk - gk| * (M ^ 2 / 2) := mul_le_mul_of_nonneg_left hquad_le (abs_nonneg _)
    nlinarith
  have hK_eq : (M ^ 2 / 2 + 3 / 2) * |pk - gk| =
      (M ^ 2 / 2) * |pk - gk| + (3 / 2) * |pk - gk| := by ring
  linarith

private lemma inside_window_abs_diff_sum_le
    (W : Finset ℤ) {m v M ε_val : ℝ} {N : ℕ} (hN : 1 ≤ N)
    (hv : 0 < v) (hM : 0 < M) (hε_nn : 0 ≤ ε_val)
    (p g : ℤ → ℝ)
    (hW_eq : W = Finset.Icc ⌈(N : ℝ) * m - M * √((N : ℝ) * v)⌉
      ⌊(N : ℝ) * m + M * √((N : ℝ) * v)⌋)
    (hdiff_pt : ∀ k : ℤ, |p k - g k| ≤ ε_val / √(N : ℝ)) :
    ∑ k ∈ W, |p k - g k| ≤ (2 * M * √v + 1 / √(N : ℝ)) * ε_val := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtNv_pos : 0 < √((N : ℝ) * v) := Real.sqrt_pos.mpr (mul_pos hN_pos hv)
  let R : ℝ := M * √((N : ℝ) * v)
  have hW_card : (W.card : ℝ) ≤ 2 * R + 1 := by
    rw [hW_eq]
    rcases le_or_gt ⌈(N : ℝ) * m - R⌉ ⌊(N : ℝ) * m + R⌋ with hle | hlt
    · have hcard : (Finset.Icc ⌈(N : ℝ) * m - R⌉ ⌊(N : ℝ) * m + R⌋).card =
          (⌊(N : ℝ) * m + R⌋ + 1 - ⌈(N : ℝ) * m - R⌉).toNat := Int.card_Icc _ _
      have hpos : (0 : ℤ) ≤ ⌊(N : ℝ) * m + R⌋ + 1 - ⌈(N : ℝ) * m - R⌉ := by omega
      have hcast : ((Finset.Icc ⌈(N : ℝ) * m - R⌉ ⌊(N : ℝ) * m + R⌋).card : ℝ) =
          (⌊(N : ℝ) * m + R⌋ : ℝ) + 1 - (⌈(N : ℝ) * m - R⌉ : ℝ) := by
        rw [hcard]; exact_mod_cast Int.toNat_of_nonneg hpos
      linarith [Int.floor_le ((N : ℝ) * m + R), Int.le_ceil ((N : ℝ) * m - R)]
    · rw [Finset.Icc_eq_empty_of_lt hlt]; simp
      linarith [mul_pos hM hsqrtNv_pos]
  calc ∑ k ∈ W, |p k - g k|
    _ ≤ ∑ _k ∈ W, (ε_val / √(N : ℝ)) := Finset.sum_le_sum fun k _ ↦ hdiff_pt k
    _ = (W.card : ℝ) * (ε_val / √(N : ℝ)) := by simp
    _ ≤ (2 * R + 1) * (ε_val / √(N : ℝ)) :=
        mul_le_mul_of_nonneg_right hW_card (div_nonneg hε_nn hsqrtN_pos.le)
    _ = (2 * M * √v + 1 / √(N : ℝ)) * ε_val := by
        dsimp only [R]; rw [Real.sqrt_mul hN_pos.le]
        field_simp [hsqrtN_pos.ne', (Real.sqrt_pos.mpr hv).ne']

private lemma tendsto_shannonEntropyRV_of_satisfiesShiftedLatticeLocalCLTWith_aemeasurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℤ} (hS : ∀ N : ℕ, AEMeasurable (S N) P)
    (hS2 : ∀ N : ℕ, MemLp (fun ω ↦ (S N ω : ℝ)) 2 P) {m v : ℝ}
    (hclt : ProbabilityTheory.SatisfiesShiftedLatticeLocalCLTWith P S m v)
    (hvar : ∀ᶠ N : ℕ in Filter.atTop,
      ∫ ω, ((S N ω : ℝ) - (N : ℝ) * m) ^ 2 ∂P = (N : ℝ) * v) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (shannonEntropyRV (S N) P).toReal -
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (N : ℝ) * v))
      Filter.atTop (nhds 0) := by
  have hv : 0 < v := hclt.1
  let ε_seq : ℕ → ℝ := fun N ↦ ⨆ k : ℤ,
    |√(N : ℝ) * P.real {ω | S N ω = k} -
      (1 / √(2 * Real.pi * v)) *
        Real.exp (-((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v))|
  have hε_lim : Tendsto ε_seq atTop (𝓝 0) := hclt.2
  have hε_nn : ∀ N : ℕ, 0 ≤ ε_seq N := fun N ↦
    le_ciSup_of_le (bddAbove_range_abs_sqrt_mul_measureReal_sub_shifted_gaussian
      P (S N) N ((N : ℝ) * m) v) 0 (abs_nonneg _)
  let δ_seq : ℕ → ℝ := fun N ↦ √(2 * Real.pi * v) * ε_seq N
  have hδ_lim : Tendsto δ_seq atTop (𝓝 0) := by
    simpa only [mul_zero] using hε_lim.const_mul √(2 * Real.pi * v)
  have hδ_nn : ∀ N : ℕ, 0 ≤ δ_seq N := fun N ↦ mul_nonneg (Real.sqrt_nonneg _) (hε_nn N)
  have hup_lim : Tendsto (fun N : ℕ ↦ Real.log (1 + 2 / √(2 * Real.pi * (N : ℝ) * v)))
      atTop (𝓝 0) := by
    have hsqrt_top : Tendsto (fun N : ℕ ↦ √(2 * Real.pi * (N : ℝ) * v)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp
        ((tendsto_natCast_atTop_atTop.atTop_mul_const
          (by positivity : 0 < 2 * Real.pi * v)).congr fun N ↦ by ring)
    have h1 : Tendsto (fun N : ℕ ↦ 1 + 2 / √(2 * Real.pi * (N : ℝ) * v)) atTop (𝓝 1) := by
      simpa only [add_zero] using
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hsqrt_top)
    simpa only [Function.comp_def, Real.log_one] using
      (Real.continuousAt_log one_ne_zero).tendsto.comp h1
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp tendsto_intervalIntegral_gaussSqDensity
    (ε / 4) (by positivity)
  let M : ℝ := max M₀ 2
  have hM_ge2 : 2 ≤ M := le_max_right _ _
  have hM_pos : 0 < M := by linarith
  have hM_int : 1 / 2 - ε / 4 ≤ ∫ x in (-M)..M, gaussSqDensity x := by
    have hdist := hM₀ M (le_max_left _ _)
    rw [Real.dist_eq] at hdist; linarith [(neg_le_abs _).trans hdist.le]
  let c_M : ℝ := Real.exp (-M ^ 2 / 2)
  let K_M : ℝ := M ^ 2 / 2 + 3 / 2
  have hK_M_pos : 0 < K_M := by positivity
  have herr_lim : Tendsto (fun N : ℕ ↦
      K_M * (2 * M * √v + 1 / √(N : ℝ)) * ε_seq N + 11 * (1 / √((N : ℝ) * v))) atTop (𝓝 0) := by
    have hinvN : Tendsto (fun N : ℕ ↦ 1 / √(N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    have hinvNv : Tendsto (fun N : ℕ ↦ 1 / √((N : ℝ) * v)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hv))
    have h1 := ((tendsto_const_nhds (x := 2 * M * √v).add hinvN).const_mul K_M).mul hε_lim
    simpa only [mul_zero, zero_add] using h1.add (hinvNv.const_mul 11)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hvar
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hup_lim (ε / 2) (half_pos hε)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.mp hδ_lim (min (c_M / 2) (ε / 8))
    (lt_min (half_pos (Real.exp_pos _)) (by positivity))
  obtain ⟨N₄, hN₄⟩ := Metric.tendsto_atTop.mp herr_lim (ε / 8) (by positivity)
  refine ⟨max (max N₁ N₂) (max (max N₃ N₄) 1), fun N hN ↦ ?_⟩
  have hN_1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_1
  have hsqrtN_pos : 0 < √(N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hsqrtNv_pos : 0 < √((N : ℝ) * v) := Real.sqrt_pos.mpr (mul_pos hN_pos hv)
  have hup_N : (shannonEntropyRV (S N) P).toReal -
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (N : ℝ) * v) ≤ ε / 2 := by
    have h1 := shannonEntropyRV_int_le_half_log_of_aemeasurable (hS N) (hS2 N)
      ((N : ℝ) * m) (mul_pos hN_pos hv) (hN₁ N (by omega)).le
    have hdist := hN₂ N (by omega); rw [Real.dist_eq, sub_zero] at hdist
    have hmul_eq : 2 * Real.pi * Real.exp 1 * ((N : ℝ) * v) =
        2 * Real.pi * Real.exp 1 * (N : ℝ) * v := by ring
    have hmul_eq2 : 2 * Real.pi * ((N : ℝ) * v) = 2 * Real.pi * (N : ℝ) * v := by ring
    rw [hmul_eq, hmul_eq2] at h1
    linarith [(le_abs_self _).trans hdist.le]
  let p : ℤ → ℝ := fun k ↦ (P.map (S N)).real {k}
  let sc : ℝ := √(2 * Real.pi * (N : ℝ) * v)
  have hsc_pos : 0 < sc := Real.sqrt_pos.mpr (by positivity)
  have hsc_factor : sc = √(2 * Real.pi * v) * √(N : ℝ) := by
    dsimp only [sc]
    rw [show 2 * Real.pi * (N : ℝ) * v = (2 * Real.pi * v) * (N : ℝ) by ring,
      Real.sqrt_mul (by positivity)]
  let g : ℤ → ℝ := fun k ↦
    (1 / sc) * Real.exp (-((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v))
  have hg_pos : ∀ k : ℤ, 0 < g k := fun k ↦ mul_pos (one_div_pos.mpr hsc_pos) (Real.exp_pos _)
  have hscg : ∀ k : ℤ, sc * g k = Real.exp (-((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v)) :=
    fun k ↦ by dsimp only [g]; field_simp [hsc_pos.ne']
  have hmap_prob : IsProbabilityMeasure (P.map (S N)) :=
    (Measure.isProbabilityMeasure_map_iff (hS N)).2 inferInstance
  have hp_nn : ∀ k : ℤ, 0 ≤ p k := fun _ ↦ measureReal_nonneg
  have hp_sum : Summable p :=
    summable_real_singleton (P.map (S N)) (hasCountableSupport_of_countable _)
  have hp_one : ∑' k : ℤ, p k = 1 :=
    tsum_real_singleton_eq_one (P.map (S N)) (hasCountableSupport_of_countable _)
  obtain ⟨hent_sum, hent_eq⟩ := toReal_shannonEntropyRV_eq_tsum_int (hS N) (hS2 N)
  have hlogsc : Real.log sc = (1 / 2 : ℝ) * Real.log (2 * Real.pi * (N : ℝ) * v) := by
    dsimp only [sc]; rw [Real.sqrt_eq_rpow, Real.log_rpow (by positivity)]
  have hterm_id : ∀ k : ℤ,
      Real.negMulLog (p k) - p k * Real.log sc = -p k * Real.log (sc * p k) := fun k ↦ by
    rcases eq_or_lt_of_le (hp_nn k) with h0 | hpos
    · simp [← h0]
    · rw [Real.negMulLog, Real.log_mul hsc_pos.ne' hpos.ne']; ring
  have hdiff_sum : Summable (fun k : ℤ ↦ -p k * Real.log (sc * p k)) :=
    (hent_sum.sub (hp_sum.mul_right (Real.log sc))).congr hterm_id
  have hent_sub_eq : (shannonEntropyRV (S N) P).toReal -
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (N : ℝ) * v) =
      ∑' k : ℤ, (-p k * Real.log (sc * p k)) := by
    rw [hent_eq, ← hlogsc, ← mul_one (Real.log sc), ← hp_one, mul_comm (Real.log sc),
      ← tsum_mul_right, ← Summable.tsum_sub hent_sum (hp_sum.mul_right (Real.log sc))]
    exact tsum_congr hterm_id
  have hpk_real : ∀ k : ℤ, p k = P.real {ω | S N ω = k} := fun k ↦ by
    dsimp only [p]
    rw [Measure.real, Measure.real,
      Measure.map_apply_of_aemeasurable (hS N) (measurableSet_singleton k)]; rfl
  have hdisc : ∀ k : ℤ, |sc * p k - sc * g k| ≤ δ_seq N := fun k ↦ by
    have hsup := le_ciSup (bddAbove_range_abs_sqrt_mul_measureReal_sub_shifted_gaussian
      P (S N) N ((N : ℝ) * m) v) k
    have heq : sc * p k - sc * g k =
        √(2 * Real.pi * v) * (√(N : ℝ) * P.real {ω | S N ω = k} -
          (1 / √(2 * Real.pi * v)) *
            Real.exp (-((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v))) := by
      rw [hsc_factor, hpk_real k]; dsimp only [g]; rw [hsc_factor]
      have h1 : 0 < √(2 * Real.pi * v) := Real.sqrt_pos.mpr (by positivity)
      field_simp [h1.ne', hsqrtN_pos.ne']
    rw [heq, abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    exact mul_le_mul_of_nonneg_left hsup (Real.sqrt_nonneg _)
  have hδ_le_c : δ_seq N ≤ c_M / 2 := by
    have hdist := hN₃ N (by omega); rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nn N)] at hdist
    exact hdist.le.trans (min_le_left _ _)
  have hδ_le_ε : δ_seq N ≤ ε / 8 := by
    have hdist := hN₃ N (by omega); rw [Real.dist_eq, sub_zero, abs_of_nonneg (hδ_nn N)] at hdist
    exact hdist.le.trans (min_le_right _ _)
  let R : ℝ := M * √((N : ℝ) * v)
  let W : Finset ℤ := Finset.Icc ⌈(N : ℝ) * m - R⌉ ⌊(N : ℝ) * m + R⌋
  have hW_mem : ∀ k : ℤ, k ∈ W ↔ |(k : ℝ) - (N : ℝ) * m| ≤ R := fun k ↦ by
    simp only [W, Finset.mem_Icc, Int.ceil_le, Int.le_floor, abs_le]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  have hscp_le : ∀ k : ℤ, sc * p k ≤ 1 + δ_seq N := fun k ↦ by
    have hscg_le1 : sc * g k ≤ 1 := by
      rw [hscg k]; exact Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
    linarith [(le_abs_self (sc * p k - sc * g k)).trans (hdisc k)]
  have hout_sum : -δ_seq N ≤ ∑' k : {k : ℤ // k ∉ W}, (-p k * Real.log (sc * p k)) :=
    outside_window_negMulLog_sum_ge p sc (δ_seq N) W hsc_pos (hδ_nn N) hp_nn hp_sum hp_one
      hdiff_sum hscp_le
  have hin_pt : ∀ k ∈ W,
      g k * (((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v)) - K_M * |p k - g k| ≤
        -p k * Real.log (sc * p k) := fun k hk ↦ by
    have hk_abs : |(k : ℝ) - (N : ℝ) * m| ≤ R := (hW_mem k).mp hk
    have hquad_le : ((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v) ≤ M ^ 2 / 2 := by
      have hsq : ((k : ℝ) - (N : ℝ) * m) ^ 2 ≤ M ^ 2 * ((N : ℝ) * v) := by
        have h := pow_le_pow_left₀ (abs_nonneg _) hk_abs 2
        rw [sq_abs] at h; dsimp only [R] at h
        rwa [mul_pow, Real.sq_sqrt (by positivity)] at h
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    have hscg_ge : c_M ≤ sc * g k := by
      rw [hscg k]; refine Real.exp_le_exp.mpr ?_
      have hneg : -((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v) =
          -(((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v)) := by ring
      linarith
    have hneg_quad : -((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v) =
        -(((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v)) := by ring
    exact inside_window_negMulLog_term_ge hsc_pos (hg_pos k) (by positivity) hquad_le
      ((hscg k).trans (by rw [hneg_quad])) ((hdisc k).trans (hδ_le_c.trans (by linarith)))
  have hdiff_pt : ∀ k : ℤ, |p k - g k| ≤ ε_seq N / √(N : ℝ) := fun k ↦ by
    have h1 := hdisc k
    rw [show sc * p k - sc * g k = sc * (p k - g k) by ring, abs_mul, abs_of_pos hsc_pos] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hsc_pos.le)
    rw [inv_mul_cancel_left₀ hsc_pos.ne', inv_mul_eq_div] at h2
    have hdiv_eq : δ_seq N / sc = ε_seq N / √(N : ℝ) := by
      dsimp only [δ_seq]; rw [hsc_factor]
      have h1_pos : 0 < √(2 * Real.pi * v) := Real.sqrt_pos.mpr (by positivity)
      field_simp [h1_pos.ne', hsqrtN_pos.ne']
    exact h2.trans_eq hdiv_eq
  let Δ : ℝ := 1 / √((N : ℝ) * v)
  have herr_sum : K_M * (∑ k ∈ W, |p k - g k|) + 11 * Δ ≤ ε / 8 := by
    have hsum_le := inside_window_abs_diff_sum_le W hN_1 hv hM_pos (hε_nn N) p g rfl hdiff_pt
    have herr_nn : 0 ≤ K_M * (2 * M * √v + 1 / √(N : ℝ)) * ε_seq N + 11 * Δ :=
      add_nonneg (mul_nonneg (mul_nonneg hK_M_pos.le (by positivity)) (hε_nn N)) (by positivity)
    have hdist := hN₄ N (by omega)
    dsimp only [Δ] at herr_nn ⊢
    rw [Real.dist_eq, sub_zero, abs_of_nonneg herr_nn] at hdist
    have hmul := mul_le_mul_of_nonneg_left hsum_le hK_M_pos.le
    linarith
  have hriemann_eq : ∀ k : ℤ,
      Δ * gaussSqDensity (((k : ℝ) - (N : ℝ) * m) * Δ) =
        g k * (((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v)) := fun k ↦ by
    dsimp only [Δ, gaussSqDensity, g, sc]
    have hsq : (((k : ℝ) - (N : ℝ) * m) * (1 / √((N : ℝ) * v))) ^ 2 =
        ((k : ℝ) - (N : ℝ) * m) ^ 2 / ((N : ℝ) * v) := by
      rw [mul_pow, one_div, inv_pow, Real.sq_sqrt (by positivity), div_eq_mul_inv]
    have hprod : √(2 * Real.pi * (N : ℝ) * v) = √(2 * Real.pi) * √((N : ℝ) * v) := by
      rw [show 2 * Real.pi * (N : ℝ) * v = (2 * Real.pi) * ((N : ℝ) * v) by ring,
        Real.sqrt_mul (by positivity)]
    rw [hprod, hsq, show -(((k : ℝ) - (N : ℝ) * m) ^ 2 / ((N : ℝ) * v)) / 2 =
      -((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v) by ring]
    ring
  have hW_riemann : ∀ k : ℤ, ((k : ℝ) - (N : ℝ) * m) * Δ ∈ Set.Icc (-M) M → k ∈ W := fun k hk ↦ by
    rw [hW_mem, abs_le]; dsimp only [Δ, R] at hk ⊢
    rw [Set.mem_Icc, mul_one_div, div_le_iff₀ hsqrtNv_pos, le_div_iff₀ hsqrtNv_pos] at hk
    exact ⟨by linarith [hk.1], by linarith [hk.2]⟩
  have hriemann := four_piece_riemann_gaussSqDensity hM_ge2 (by positivity : 0 < Δ)
    W hW_riemann
  simp_rw [hriemann_eq] at hriemann
  have hin_sum : (∑ k ∈ W, g k * (((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v))) -
      K_M * (∑ k ∈ W, |p k - g k|) ≤ ∑ k ∈ W, (-p k * Real.log (sc * p k)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; exact Finset.sum_le_sum hin_pt
  have htsum_split : (∑ k ∈ W, -p k * Real.log (sc * p k)) +
      (∑' k : {k : ℤ // k ∉ W}, -p k * Real.log (sc * p k)) =
      ∑' k : ℤ, -p k * Real.log (sc * p k) := hdiff_sum.sum_add_tsum_compl (s := W)
  have hlog_e : (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (N : ℝ) * v) =
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * (N : ℝ) * v) + 1 / 2 := by
    rw [show 2 * Real.pi * Real.exp 1 * (N : ℝ) * v = (2 * Real.pi * (N : ℝ) * v) * Real.exp 1
      by ring, Real.log_mul (by positivity) (Real.exp_pos 1).ne', Real.log_exp]; ring
  have hlow_N : -(ε / 2) ≤ (shannonEntropyRV (S N) P).toReal -
      (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (N : ℝ) * v) := by
    have h1 : 1 / 2 - ε / 4 ≤
        (∑ k ∈ W, g k * (((k : ℝ) - (N : ℝ) * m) ^ 2 / (2 * (N : ℝ) * v))) + 11 * Δ :=
      hM_int.trans hriemann
    have h2 : 1 / 2 - 3 * (ε / 8) ≤ ∑ k ∈ W, (-p k * Real.log (sc * p k)) := by linarith
    have h3 : 1 / 2 - ε / 2 ≤ ∑' k : ℤ, (-p k * Real.log (sc * p k)) := by linarith
    linarith
  rw [Real.dist_eq, sub_zero]
  exact (abs_le.mpr ⟨hlow_N, hup_N⟩).trans_lt (half_lt_self hε)

/-- **Asymptotic Shannon entropy under the shifted lattice local central limit theorem**:
if `S : ℕ → Ω → ℤ` is a sequence of measurable square-integrable integer random variables
satisfying `SatisfiesShiftedLatticeLocalCLTWith P S m v` with
`∫ ω, ((S N ω : ℝ) - N * m)^2 ∂P = N * v` eventually, then
`(shannonEntropyRV (S N) P).toReal - (1 / 2) * log (2 π e N v) → 0`. -/
theorem tendsto_shannonEntropyRV_of_satisfiesShiftedLatticeLocalCLTWith
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {S : ℕ → Ω → ℤ} (hS : ∀ N : ℕ, Measurable (S N))
    (hS2 : ∀ N : ℕ, MemLp (fun ω ↦ (S N ω : ℝ)) 2 P) {m v : ℝ}
    (hclt : ProbabilityTheory.SatisfiesShiftedLatticeLocalCLTWith P S m v)
    (hvar : ∀ᶠ N : ℕ in Filter.atTop,
      ∫ ω, ((S N ω : ℝ) - (N : ℝ) * m) ^ 2 ∂P = (N : ℝ) * v) :
    Filter.Tendsto
      (fun N : ℕ ↦
        (shannonEntropyRV (S N) P).toReal -
          (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (N : ℝ) * v))
      Filter.atTop (nhds 0) :=
  tendsto_shannonEntropyRV_of_satisfiesShiftedLatticeLocalCLTWith_aemeasurable
    (fun N ↦ (hS N).aemeasurable) hS2 hclt hvar

end ShiftedLatticeCLTEntropy

/-! ### 3. Gavalakis–Kontoyiannis / Takano Lattice Sum Asymptotic Shannon Entropy -/

section LatticeSumAsymptoticEntropy

/-- **Gavalakis–Kontoyiannis / Takano asymptotic Shannon entropy for i.i.d. lattice sums**:
if `X : ℕ → Ω → ℝ` are i.i.d. square-integrable real random variables supported on `a + h ℤ`
(`h > 0`) with maximal lattice span `h`, then `0 < Var(X_0)`, `H_P(∑_{k < N} X_k) < ∞` for all
`N : ℕ`, and `H_P(∑_{k < N} X_k) - ((1 / 2) * log N + (1 / 2) * log (2 π e Var(X_0) / h^2)) → 0`
as `N → ∞`. -/
theorem tendsto_shannonEntropyRV_sum_lattice
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hindep : ProbabilityTheory.iIndepFun X P)
    (hident : ∀ k : ℕ, ProbabilityTheory.IdentDistrib (X k) (X 0) P P)
    (hX0 : Measurable (X 0)) (hX2 : MemLp (X 0) 2 P)
    {h a : ℝ} (hh : 0 < h)
    (hsupp : (P.map (X 0)) (Set.range (fun k : ℤ ↦ h * (k : ℝ) + a))ᶜ = 0)
    (hmax : ∀ (a' h' : ℝ), 0 < h' →
      (∀ x : ℝ, (P.map (X 0)) {x} ≠ 0 → ∃ k : ℤ, x = h' * (k : ℝ) + a') → h' ≤ h) :
    0 < ProbabilityTheory.variance (X 0) P ∧
      (∀ N : ℕ, shannonEntropyRV (fun ω ↦ ∑ k ∈ Finset.range N, X k ω) P ≠ ⊤) ∧
      Filter.Tendsto
        (fun N : ℕ ↦
          (shannonEntropyRV (fun ω ↦ ∑ k ∈ Finset.range N, X k ω) P).toReal -
            ((1 / 2 : ℝ) * Real.log (N : ℝ) +
              (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 *
                (ProbabilityTheory.variance (X 0) P / h ^ 2))))
        Filter.atTop (nhds 0) := by
  let φ : ℝ → ℤ := fun x ↦ ⌊(x - a) / h + 1 / 2⌋
  have hφ_meas : Measurable φ :=
    Int.measurable_floor.comp (((measurable_id.sub_const a).div_const h).add_const (1 / 2))
  let Y : ℕ → Ω → ℤ := fun k ω ↦ φ (X k ω)
  have hY0_meas : Measurable (Y 0) := hφ_meas.comp hX0
  have hY_indep : iIndepFun Y P := hindep.comp (fun _ ↦ φ) (fun _ ↦ hφ_meas)
  have hY_ident : ∀ k : ℕ, IdentDistrib (Y k) (Y 0) P P := fun k ↦ (hident k).comp hφ_meas
  have hY_aem : ∀ k : ℕ, AEMeasurable (Y k) P := fun k ↦ (hY_ident k).aemeasurable_fst
  let L : Set ℝ := Set.range (fun k : ℤ ↦ h * (k : ℝ) + a)
  have hL_meas : MeasurableSet L := (Set.countable_range _).measurableSet
  have hXY_ae : ∀ k : ℕ, ∀ᵐ ω ∂P, X k ω = h * (Y k ω : ℝ) + a := fun k ↦ by
    have hmap_null : (P.map (X k)) Lᶜ = 0 := by rw [(hident k).map_eq, hsupp]
    rw [Measure.map_apply_of_aemeasurable (hident k).aemeasurable_fst hL_meas.compl] at hmap_null
    have hae_mem : ∀ᵐ ω ∂P, X k ω ∈ L := by rw [ae_iff]; simpa [Set.compl_def] using hmap_null
    filter_upwards [hae_mem] with ω hω
    obtain ⟨z, hz⟩ := hω; dsimp only at hz
    have hfloor : Y k ω = z := by
      dsimp only [Y, φ]; rw [← hz]
      have harg : (h * (z : ℝ) + a - a) / h + 1 / 2 = (z : ℝ) + 1 / 2 := by
        field_simp [hh.ne']; ring
      rw [harg, Int.floor_eq_iff]; norm_num
    rw [hfloor, hz]
  have hX_Lp : ∀ k : ℕ, MemLp (X k) 2 P := fun k ↦ (hident k).memLp_iff.mpr hX2
  have hY_Lp : ∀ k : ℕ, MemLp (fun ω ↦ (Y k ω : ℝ)) 2 P := fun k ↦ by
    have haff : MemLp (fun ω ↦ h⁻¹ * (X k ω - a)) 2 P :=
      ((hX_Lp k).sub (memLp_const a)).const_mul h⁻¹
    refine haff.ae_eq ?_
    filter_upwards [hXY_ae k] with ω hω
    rw [hω]; field_simp [hh.ne']; ring
  have hspan : IsSpanOneIntLaw (P.map (Y 0)) := by
    rw [isSpanOneIntLaw_iff_span_le_one]
    intro a' h' hh' hprog
    have hmul_le : h * h' ≤ h := by
      refine hmax (h * a' + a) (h * h') (mul_pos hh hh') fun x hx ↦ ?_
      have hx_mem : x ∈ L := by
        by_contra hnx; exact hx (measure_mono_null (Set.singleton_subset_iff.mpr hnx) hsupp)
      obtain ⟨k, rfl⟩ := hx_mem
      have hk_atom : (P.map (Y 0)) {k} ≠ 0 := by
        intro hk0; apply hx
        rw [Measure.map_apply hX0 (measurableSet_singleton _)]
        rw [Measure.map_apply hY0_meas (measurableSet_singleton k)] at hk0
        refine measure_mono_null (fun ω hω ↦ ?_) hk0
        simp only [Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
        dsimp only [Y, φ]; rw [hω]
        have harg : (h * (k : ℝ) + a - a) / h + 1 / 2 = (k : ℝ) + 1 / 2 := by
          field_simp [hh.ne']; ring
        rw [harg, Int.floor_eq_iff]; norm_num
      obtain ⟨m, hm⟩ := hprog k hk_atom
      refine ⟨m, ?_⟩; dsimp only; rw [hm]; ring
    exact le_of_mul_le_mul_left (hmul_le.trans_eq (mul_one h).symm) hh
  have hvarY_pos : 0 < ProbabilityTheory.variance (fun ω ↦ (Y 0 ω : ℝ)) P :=
    variance_pos_of_isSpanOneIntLaw hY0_meas (hY_Lp 0) hspan
  have hvarX_eq : ProbabilityTheory.variance (X 0) P =
      h ^ 2 * ProbabilityTheory.variance (fun ω ↦ (Y 0 ω : ℝ)) P := by
    have hcongr : ProbabilityTheory.variance (X 0) P =
        ProbabilityTheory.variance (fun ω ↦ h * (Y 0 ω : ℝ) + a) P := variance_congr (hXY_ae 0)
    have hadd : ProbabilityTheory.variance (fun ω ↦ h * (Y 0 ω : ℝ) + a) P =
        ProbabilityTheory.variance (fun ω ↦ h * (Y 0 ω : ℝ)) P :=
      variance_add_const
        ((measurable_of_countable (fun z : ℤ ↦ h * (z : ℝ))).comp hY0_meas).aestronglyMeasurable a
    rw [hcongr, hadd, variance_const_mul]
  have hvarX_pos : 0 < ProbabilityTheory.variance (X 0) P := by
    rw [hvarX_eq]; exact mul_pos (sq_pos_of_pos hh) hvarY_pos
  have hvarY_eq : ProbabilityTheory.variance (fun ω ↦ (Y 0 ω : ℝ)) P =
      ProbabilityTheory.variance (X 0) P / h ^ 2 := by rw [hvarX_eq]; field_simp [hh.ne']
  let S_X : ℕ → Ω → ℝ := fun N ω ↦ ∑ k ∈ Finset.range N, X k ω
  let S_Y : ℕ → Ω → ℤ := fun N ω ↦ ∑ k ∈ Finset.range N, Y k ω
  have hSY_aem : ∀ N : ℕ, AEMeasurable (S_Y N) P := fun N ↦ by
    induction N with
    | zero => simp [S_Y, aemeasurable_const]
    | succ N ih =>
      have heq : S_Y (N + 1) = fun ω ↦ S_Y N ω + Y N ω := by
        ext ω; simp [S_Y, Finset.sum_range_succ]
      rw [heq]; exact ih.add (hY_aem N)
  have hSY_real_aem : ∀ N : ℕ, AEMeasurable (fun ω ↦ (S_Y N ω : ℝ)) P :=
    fun N ↦ (measurable_of_countable (fun z : ℤ ↦ (z : ℝ))).comp_aemeasurable (hSY_aem N)
  have hSY_Lp : ∀ N : ℕ, MemLp (fun ω ↦ (S_Y N ω : ℝ)) 2 P := fun N ↦ by
    have heq : (fun ω ↦ (S_Y N ω : ℝ)) = fun ω ↦ ∑ k ∈ Finset.range N, (Y k ω : ℝ) :=
      funext fun ω ↦ by simp [S_Y]
    rw [heq]; exact memLp_finsetSum (Finset.range N) fun k _ ↦ hY_Lp k
  have hSX_eq_SY : ∀ N : ℕ, shannonEntropyRV (S_X N) P = shannonEntropyRV (S_Y N) P := fun N ↦ by
    let fN : ℤ → ℝ := fun z ↦ h * (z : ℝ) + (N : ℝ) * a
    have hfN_meas : Measurable fN := measurable_of_countable fN
    have hfN_inj : Set.InjOn fN Set.univ := fun z₁ _ z₂ _ hz ↦ by
      dsimp only [fN] at hz; exact Int.cast_injective (mul_left_cancel₀ hh.ne' (by linarith))
    have hae : S_X N =ᵐ[P] fN ∘ S_Y N := by
      have hall : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range N, X k ω = h * (Y k ω : ℝ) + a :=
        (ae_ball_iff (Finset.countable_toSet _)).mpr fun k _ ↦ hXY_ae k
      filter_upwards [hall] with ω hω
      dsimp only [S_X, S_Y, fN, Function.comp_def]
      rw [Finset.sum_congr rfl fun k hk ↦ hω k hk, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast; ring
    rw [shannonEntropyRV_def, Measure.map_congr hae, ← shannonEntropyRV_def]
    exact shannonEntropyRV_comp_of_injOn P (hSY_aem N) (S := Set.univ) (by simp) hfN_meas hfN_inj
  have hSX_ne_top : ∀ N : ℕ, shannonEntropyRV (S_X N) P ≠ ⊤ := fun N ↦ by
    rw [hSX_eq_SY N]
    let Z' : Ω → ℤ := (hSY_aem N).mk (S_Y N)
    have hZ'_Lp : MemLp (fun ω ↦ (Z' ω : ℝ)) 2 P :=
      (hSY_Lp N).ae_eq ((hSY_aem N).ae_eq_mk.fun_comp (fun z : ℤ ↦ (z : ℝ)))
    simpa [shannonEntropyRV_def, Measure.map_congr (hSY_aem N).ae_eq_mk] using
      shannonEntropyRV_ne_top_of_memLp_two_int (hSY_aem N).measurable_mk hZ'_Lp
  let mY : ℝ := ∫ ω, (Y 0 ω : ℝ) ∂P
  let vY : ℝ := ProbabilityTheory.variance (fun ω ↦ (Y 0 ω : ℝ)) P
  have hclt : SatisfiesShiftedLatticeLocalCLTWith P S_Y mY vY :=
    satisfiesShiftedLatticeLocalCLTWith_of_isSpanOneIntLaw hY_indep hY_ident hY0_meas
      (hY_Lp 0) hspan rfl rfl
  have hvar_SY : ∀ N : ℕ, ∫ ω, ((S_Y N ω : ℝ) - (N : ℝ) * mY) ^ 2 ∂P = (N : ℝ) * vY := fun N ↦ by
    have hcast_meas : Measurable (fun z : ℤ ↦ (z : ℝ)) := measurable_of_countable _
    have hY_real_ident : ∀ k : ℕ,
        IdentDistrib (fun ω ↦ (Y k ω : ℝ)) (fun ω ↦ (Y 0 ω : ℝ)) P P :=
      fun k ↦ (hY_ident k).comp hcast_meas
    have hmean_SY : ∫ ω, (S_Y N ω : ℝ) ∂P = (N : ℝ) * mY := by
      have hsum : ∀ ω, (S_Y N ω : ℝ) = ∑ k ∈ Finset.range N, (Y k ω : ℝ) := fun ω ↦ by
        simp [S_Y]
      simp_rw [hsum]
      rw [integral_finsetSum _ fun k _ ↦ (hY_Lp k).integrable one_le_two]
      simp_rw [fun k ↦ (hY_real_ident k).integral_eq]; simp [mY]
    have hpair : Set.Pairwise (↑(Finset.range N))
        (fun i j ↦ (fun ω ↦ (Y i ω : ℝ)) ⟂ᵢ[P] (fun ω ↦ (Y j ω : ℝ))) := fun i _ j _ hij ↦
      (hY_indep.indepFun hij).comp hcast_meas hcast_meas
    have hvar_sum : ProbabilityTheory.variance (fun ω ↦ (S_Y N ω : ℝ)) P = (N : ℝ) * vY := by
      have heq : (fun ω ↦ (S_Y N ω : ℝ)) = ∑ k ∈ Finset.range N, fun ω ↦ (Y k ω : ℝ) := by
        ext ω; simp [S_Y]
      rw [heq, IndepFun.variance_sum (fun k _ ↦ hY_Lp k) hpair]
      simp_rw [fun k ↦ (hY_real_ident k).variance_eq]; simp [vY]
    rw [← hmean_SY, ← variance_eq_integral (hSY_real_aem N), hvar_sum]
  have hlim_SY := tendsto_shannonEntropyRV_of_satisfiesShiftedLatticeLocalCLTWith_aemeasurable
    hSY_aem hSY_Lp hclt (Eventually.of_forall hvar_SY)
  refine ⟨hvarX_pos, hSX_ne_top, hlim_SY.congr' ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [hSX_eq_SY N]; dsimp only [vY]; rw [hvarY_eq]
  have hlog : Real.log (2 * Real.pi * Real.exp 1 * (N : ℝ) *
      (ProbabilityTheory.variance (X 0) P / h ^ 2)) =
      Real.log (N : ℝ) + Real.log (2 * Real.pi * Real.exp 1 *
        (ProbabilityTheory.variance (X 0) P / h ^ 2)) := by
    have heq : 2 * Real.pi * Real.exp 1 * (N : ℝ) *
        (ProbabilityTheory.variance (X 0) P / h ^ 2) =
        (N : ℝ) * (2 * Real.pi * Real.exp 1 * (ProbabilityTheory.variance (X 0) P / h ^ 2)) := by
      ring
    rw [heq, Real.log_mul hN_pos.ne' (by positivity)]
  rw [hlog]; ring

end LatticeSumAsymptoticEntropy

/-! ### 4. Concrete `[Nontrivial]` Witness -/

section ConcreteWitness

private noncomputable def fin3NonuniformLat : Measure (Fin 3) :=
  ENNReal.ofReal (1 / 2) • Measure.dirac 0 +
    ENNReal.ofReal (1 / 4) • Measure.dirac 1 +
    ENNReal.ofReal (1 / 4) • Measure.dirac 2

private lemma fin3NonuniformLat_apply (s : Set (Fin 3)) :
    fin3NonuniformLat s =
      ENNReal.ofReal (1 / 2) * Measure.dirac 0 s +
        ENNReal.ofReal (1 / 4) * Measure.dirac 1 s +
        ENNReal.ofReal (1 / 4) * Measure.dirac 2 s := by
  rw [fin3NonuniformLat, add_apply, add_apply, smul_apply, smul_apply, smul_apply,
    smul_eq_mul, smul_eq_mul, smul_eq_mul]

private lemma fin3NonuniformLat_isProbability : IsProbabilityMeasure fin3NonuniformLat := by
  constructor
  rw [fin3NonuniformLat_apply, measure_univ, measure_univ, measure_univ]
  simp only [mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

private lemma fin3NonuniformLat_singleton_ne_zero (i : Fin 3) :
    fin3NonuniformLat {i} ≠ 0 := by
  rw [fin3NonuniformLat_apply, Measure.dirac_apply, Measure.dirac_apply, Measure.dirac_apply,
    Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
  fin_cases i <;> simp

private lemma integral_fin3NonuniformLat (f : Fin 3 → ℝ) :
    ∫ a : Fin 3, f a ∂fin3NonuniformLat =
      (1 / 2 : ℝ) * f 0 + (1 / 4 : ℝ) * f 1 + (1 / 4 : ℝ) * f 2 := by
  have h1 : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : Fin 3)) :=
    (Measure.dirac 0).smul_finite ENNReal.ofReal_ne_top
  have h2 : IsFiniteMeasure (ENNReal.ofReal (1 / 4) • Measure.dirac (1 : Fin 3)) :=
    (Measure.dirac 1).smul_finite ENNReal.ofReal_ne_top
  have h3 : IsFiniteMeasure (ENNReal.ofReal (1 / 4) • Measure.dirac (2 : Fin 3)) :=
    (Measure.dirac 2).smul_finite ENNReal.ofReal_ne_top
  have h12 : IsFiniteMeasure (ENNReal.ofReal (1 / 2) • Measure.dirac (0 : Fin 3) +
      ENNReal.ofReal (1 / 4) • Measure.dirac 1) := by infer_instance
  have hf_int : ∀ μ : Measure (Fin 3), IsFiniteMeasure μ → Integrable f μ :=
    fun μ _ ↦ Integrable.of_finite
  dsimp only [fin3NonuniformLat]
  rw [integral_add_measure (hf_int _ h12) (hf_int _ h3),
    integral_add_measure (hf_int _ h1) (hf_int _ h2),
    integral_smul_measure, integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac, integral_dirac, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]

/-- Concrete `[Nontrivial]` witness on `ℕ → Fin 3`: i.i.d. real steps with values
`0 ↦ 1 / 3`, `1 ↦ 1 / 3 + 2`, `2 ↦ 1 / 3 + 2 * 2` and nonuniform probabilities
`(1 / 2, 1 / 4, 1 / 4)` have variance `11 / 4`, finite partial-sum Shannon entropy for every
`N : ℕ`, and asymptotic Shannon entropy `(1 / 2) log N + (1 / 2) log (2 π e (11 / 16))`. -/
theorem lattice_clt_entropy_witness :
    Nontrivial (ℕ → Fin 3) ∧
      ∃ (μ : Measure (ℕ → Fin 3)) (_ : IsProbabilityMeasure μ) (X : ℕ → (ℕ → Fin 3) → ℝ),
        ProbabilityTheory.iIndepFun X μ ∧
        (∀ k : ℕ, ProbabilityTheory.IdentDistrib (X k) (X 0) μ μ) ∧
        Measurable (X 0) ∧
        MemLp (X 0) 2 μ ∧
        ProbabilityTheory.variance (X 0) μ = 11 / 4 ∧
        (∀ N : ℕ, shannonEntropyRV (fun ω ↦ ∑ k ∈ Finset.range N, X k ω) μ ≠ ⊤) ∧
        Filter.Tendsto
          (fun N : ℕ ↦
            (shannonEntropyRV (fun ω ↦ ∑ k ∈ Finset.range N, X k ω) μ).toReal -
              ((1 / 2 : ℝ) * Real.log (N : ℝ) +
                (1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * (11 / 16))))
          Filter.atTop (nhds 0) := by
  let ρ : Measure (Fin 3) := fin3NonuniformLat
  have : IsProbabilityMeasure ρ := fin3NonuniformLat_isProbability
  let μ : Measure (ℕ → Fin 3) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let ξ : Fin 3 → ℝ := fun i ↦ 2 * ((i : ℤ) : ℝ) + 1 / 3
  have hξ_meas : Measurable ξ := fun _ _ ↦ trivial
  let X : ℕ → (ℕ → Fin 3) → ℝ := fun k ω ↦ ξ (ω k)
  have hX_meas : ∀ k : ℕ, Measurable (X k) := fun k ↦ hξ_meas.comp (measurable_pi_apply k)
  have hindep : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ i ↦ ξ i) (fun _ ↦ hξ_meas)
  have heval_ident : ∀ k : ℕ, IdentDistrib (fun ω : ℕ → Fin 3 ↦ ω k)
      (fun ω : ℕ → Fin 3 ↦ ω 0) μ μ := fun k ↦
    { aemeasurable_fst := (measurable_pi_apply k).aemeasurable
      aemeasurable_snd := (measurable_pi_apply 0).aemeasurable
      map_eq := by rw [Measure.infinitePi_map_eval, Measure.infinitePi_map_eval] }
  have hident : ∀ k : ℕ, IdentDistrib (X k) (X 0) μ μ := fun k ↦ (heval_ident k).comp hξ_meas
  have hLp : MemLp (X 0) 2 μ := by
    refine MemLp.of_bound (hX_meas 0).aestronglyMeasurable 5 (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]; dsimp only [X, ξ]
    rcases ω 0 with ⟨i, hi⟩; interval_cases i <;> norm_num
  have hsupp : (μ.map (X 0)) (Set.range (fun k : ℤ ↦ (2 : ℝ) * (k : ℝ) + 1 / 3))ᶜ = 0 := by
    rw [Measure.map_apply (hX_meas 0) (Set.countable_range _).measurableSet.compl]
    have hemp : X 0 ⁻¹' (Set.range (fun k : ℤ ↦ (2 : ℝ) * (k : ℝ) + 1 / 3))ᶜ = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_range, Set.mem_empty_iff_false,
        iff_false, not_not]
      exact ⟨(ω 0 : ℤ), rfl⟩
    rw [hemp, measure_empty]
  have hmap_X0 : μ.map (X 0) = ρ.map ξ := by
    change μ.map (ξ ∘ fun ω : ℕ → Fin 3 ↦ ω 0) = ρ.map ξ
    rw [← Measure.map_map hξ_meas (measurable_pi_apply 0), Measure.infinitePi_map_eval]
  have hmax : ∀ (a' h' : ℝ), 0 < h' →
      (∀ x : ℝ, (μ.map (X 0)) {x} ≠ 0 → ∃ k : ℤ, x = h' * (k : ℝ) + a') → h' ≤ 2 := by
    intro a' h' hh' hprog
    have hat0 : (μ.map (X 0)) {1 / 3} ≠ 0 := by
      rw [hmap_X0, Measure.map_apply hξ_meas (measurableSet_singleton _)]
      have hpre : ξ ⁻¹' {1 / 3} = {(0 : Fin 3)} := by
        ext i; simp only [Set.mem_preimage, Set.mem_singleton_iff, ξ]; fin_cases i <;> norm_num
      rw [hpre]; exact fin3NonuniformLat_singleton_ne_zero 0
    have hat1 : (μ.map (X 0)) {7 / 3} ≠ 0 := by
      rw [hmap_X0, Measure.map_apply hξ_meas (measurableSet_singleton _)]
      have hpre : ξ ⁻¹' {7 / 3} = {(1 : Fin 3)} := by
        ext i; simp only [Set.mem_preimage, Set.mem_singleton_iff, ξ]; fin_cases i <;> norm_num
      rw [hpre]; exact fin3NonuniformLat_singleton_ne_zero 1
    obtain ⟨k₀, hk₀⟩ := hprog (1 / 3) hat0
    obtain ⟨k₁, hk₁⟩ := hprog (7 / 3) hat1
    have hdiff : (2 : ℝ) = h' * ((k₁ - k₀ : ℤ) : ℝ) := by push_cast; linarith
    have hk_pos : (0 : ℝ) < ((k₁ - k₀ : ℤ) : ℝ) := by
      by_contra! hle
      have : h' * ((k₁ - k₀ : ℤ) : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hh'.le hle
      linarith
    have hk_int_pos : 0 < k₁ - k₀ := Int.cast_pos.mp hk_pos
    have hk_ge1 : (1 : ℝ) ≤ ((k₁ - k₀ : ℤ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k₁ - k₀)
    nlinarith
  have hmean : ∫ ω, X 0 ω ∂μ = 11 / 6 := by
    have hmap_int : ∫ i, ξ i ∂(μ.map (fun ω : ℕ → Fin 3 ↦ ω 0)) = ∫ ω, ξ (ω 0) ∂μ :=
      integral_map (measurable_pi_apply 0).aemeasurable hξ_meas.aestronglyMeasurable
    change ∫ ω, ξ (ω 0) ∂μ = 11 / 6
    rw [← hmap_int, Measure.infinitePi_map_eval]; dsimp only [ρ]
    rw [integral_fin3NonuniformLat]; simp [ξ]; norm_num
  have hvar : ProbabilityTheory.variance (X 0) μ = 11 / 4 := by
    rw [variance_eq_integral (hX_meas 0).aemeasurable, hmean]
    let g : Fin 3 → ℝ := fun i ↦ (ξ i - 11 / 6) ^ 2
    have hg : AEStronglyMeasurable g (μ.map (fun ω : ℕ → Fin 3 ↦ ω 0)) :=
      Measurable.aestronglyMeasurable fun _ _ ↦ trivial
    have hmap_int : ∫ i, g i ∂(μ.map (fun ω : ℕ → Fin 3 ↦ ω 0)) = ∫ ω, g (ω 0) ∂μ :=
      integral_map (measurable_pi_apply 0).aemeasurable hg
    change ∫ ω, g (ω 0) ∂μ = 11 / 4
    rw [← hmap_int, Measure.infinitePi_map_eval]; dsimp only [ρ]
    rw [integral_fin3NonuniformLat]; simp [g, ξ]; norm_num
  obtain ⟨_, hne_top, hlim⟩ := tendsto_shannonEntropyRV_sum_lattice
    hindep hident (hX_meas 0) hLp (by norm_num : (0 : ℝ) < 2) hsupp hmax
  refine ⟨inferInstance, μ, inferInstance, X, hindep, hident, hX_meas 0, hLp, hvar, hne_top, ?_⟩
  simpa only [hvar, show (11 / 4 : ℝ) / 2 ^ 2 = 11 / 16 by norm_num] using hlim

end ConcreteWitness

end InformationTheory
end
