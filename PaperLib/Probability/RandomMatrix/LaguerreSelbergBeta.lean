/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import PaperLib.Analysis.SpecialFunctions.SelbergIntegral
import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.HalfPlane
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Complex Laguerre--Selberg Beta Integral

This module proves the integrability and closed-form Gamma-product evaluation of the multivariate
complex Laguerre--Selberg (Wishart / beta-Laguerre) integral on $(0, \infty)^d$ under standard
Lean axioms, for arbitrary inverse-scale $\gamma_1 > 0$ and complex parameters
$\mathrm{Re}(\tilde{\beta}) > 0$, $\mathrm{Re}(\xi) > -1$.

Starting from Selberg's integral on $[0, 1]^d$ (`Real.selberg_integral_Icc`), the change of
variables $x = L t$ on $(0, L)^d$ passes to the limit $L \to \infty$ via dominated convergence on
the integral side and Binet's first Stirling formula (`Real.log_Gamma_eq_binetMu`,
`Real.binetMu_pos`, `Real.binetMu_lt_inv_twelve_mul`) on the Gamma-quotient side, establishing the
real identity at $\gamma_1 = 1$. Analytic continuation in $\xi$ across
$\{\mathrm{Re}(\xi) > -1\}$ and then in $\tilde{\beta}$ across
$\{\mathrm{Re}(\tilde{\beta}) > 0\}$, followed by the scaling $x \mapsto \gamma_1 x$ on
$\mathbb{R}^d$, yields the full complex formula.

## Main declarations

* `ProbabilityTheory.integrableOn_laguerreSelberg`: integrability of the complex Laguerre--Selberg
  beta integrand on $(0, \infty)^d$ for $\gamma_1 > 0$, $\mathrm{Re}(\tilde{\beta}) > 0$,
  and $\mathrm{Re}(\xi) > -1$.
* `ProbabilityTheory.laguerreSelberg_beta_integral`: exact Gamma-product evaluation of the complex
  Laguerre--Selberg beta integral on $(0, \infty)^d$.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Pointwise Topology

namespace ProbabilityTheory

/-! ### Domain geometry, finite-product helpers, and univariate integrability -/

private def posOrthant (d : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Ioi (0 : ℝ)

private lemma measurableSet_posOrthant (d : ℕ) : MeasurableSet (posOrthant d) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi

private lemma volume_restrict_posOrthant (d : ℕ) :
    (volume : Measure (Fin d → ℝ)).restrict (posOrthant d) =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioi 0) := by
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ)).restrict (posOrthant d) = _
  exact Measure.restrict_pi_pi (μ := fun _ : Fin d ↦ (volume : Measure ℝ)) fun _ ↦ Set.Ioi 0

private def boxL (d L : ℕ) : Set (Fin d → ℝ) :=
  Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (0 : ℝ) (L : ℝ)

private lemma smul_boxOne_eq_boxL (d L : ℕ) (hL : 0 < (L : ℝ)) :
    (L : ℝ) • Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) = boxL d L := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hL.ne']
  simp only [mem_univ_pi, Pi.smul_apply, smul_eq_mul, mem_Ioo, boxL, ← div_eq_inv_mul,
    div_pos_iff_of_pos_right hL, div_lt_one hL]

private lemma smul_posOrthant_eq (d : ℕ) {r : ℝ} (hr : 0 < r) :
    r • posOrthant d = posOrthant d := by
  ext x
  rw [mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [posOrthant, mem_univ_pi, Pi.smul_apply, smul_eq_mul, mem_Ioi, ← div_eq_inv_mul,
    div_pos_iff_of_pos_right hr]

private lemma tendsto_finset_prod_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∏ i ∈ s, f i x) l (𝓝 (∏ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma differentiableAt_finset_prod_complex {ι : Type*} (s : Finset ι)
    {f : ι → ℂ → ℂ} {z : ℂ} (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) z) :
    DifferentiableAt ℂ (fun w ↦ ∏ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [differentiableAt_const]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma hasDerivAt_finset_prod_complex {ι : Type*} (s : Finset ι)
    {f : ι → ℂ → ℂ} (f' : ι → ℂ) {z : ℂ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i * f i z) z) :
    HasDerivAt (fun w ↦ ∏ i ∈ s, f i w) ((∑ i ∈ s, f' i) * ∏ i ∈ s, f i z) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hasDerivAt_const]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi, Finset.sum_insert hi]
    exact ((hf i (Finset.mem_insert_self i s)).mul
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))).congr_deriv (by ring)

private lemma differentiableAt_Gamma_of_re_pos {z : ℂ} (hz : 0 < z.re) :
    DifferentiableAt ℂ Complex.Gamma z :=
  Complex.differentiableAt_Gamma z fun m hm ↦ by
    have hmre := congr_arg Complex.re hm
    simp only [Complex.neg_re, Complex.natCast_re] at hmre
    linarith [Nat.cast_nonneg (α := ℝ) m]

private lemma frequently_ofReal_gt_in_nhdsWithin (x₀ : ℝ) {P : ℂ → Prop}
    (hP : ∀ t : ℝ, x₀ < t → P (t : ℂ)) :
    ∃ᶠ z in 𝓝[≠] (x₀ : ℂ), P z := by
  rw [Filter.Frequently, Filter.eventually_iff, Metric.mem_nhdsWithin_iff]
  rintro ⟨δ, hδ, hsub⟩
  let t : ℝ := x₀ + min (δ / 2) 1
  have hpos : 0 < min (δ / 2) 1 := lt_min (by linarith) one_pos
  refine hsub ⟨?_, ?_⟩ (hP t (by dsimp [t]; linarith))
  · rw [Metric.mem_ball, dist_eq_norm, show (t : ℂ) - (x₀ : ℂ) = ((t - x₀ : ℝ) : ℂ) by
      push_cast; rfl, Complex.norm_of_nonneg (by dsimp [t]; linarith)]
    dsimp [t]; linarith [min_le_left (δ / 2) 1]
  · intro heq
    have hre := congr_arg Complex.re heq
    simp only [Complex.ofReal_re] at hre
    dsimp [t] at hre; linarith

private lemma prod_Ioi_mul_eq_prod_pow {d : ℕ} {M : Type*} [CommMonoid M] (f : Fin d → M) :
    (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, (f n * f m)) = ∏ n : Fin d, f n ^ (d - 1) := by
  simp_rw [Finset.prod_mul_distrib, Finset.prod_const]
  have hswap : (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, f m) =
      ∏ m : Fin d, ∏ _ ∈ Finset.Iio m, f m := Finset.prod_comm' fun _ _ ↦ by simp
  rw [hswap]
  simp_rw [Finset.prod_const, Fin.card_Ioi, Fin.card_Iio, ← Finset.prod_mul_distrib, ← pow_add]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  have hn : n.val < d := n.isLt
  congr 1; omega

private lemma nat_cast_sum_card_Ioi (d : ℕ) :
    ((∑ n : Fin d, (Finset.Ioi n).card : ℕ) : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Fin.sum_univ_succ, Nat.cast_add]
    have h0 : (Finset.Ioi (0 : Fin (d + 1))).card = d := by simp
    have hsucc : ∀ i : Fin d, (Finset.Ioi i.succ).card = (Finset.Ioi i).card := fun i ↦ by
      simp only [Fin.card_Ioi, Fin.val_succ]; omega
    simp_rw [h0, hsucc]
    rw [ih, Nat.cast_add, Nat.cast_one]
    ring

private lemma prod_Icc_one_eq_prod_fin {M : Type*} [CommMonoid M] (d : ℕ) (f : ℕ → M) :
    (∏ n ∈ Finset.Icc (1 : ℕ) d, f n) = ∏ k : Fin d, f (k.val + 1) := by
  symm
  refine Finset.prod_nbij (fun k : Fin d ↦ k.val + 1)
    (fun k _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos k.val, k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
    (fun n hn ↦ ⟨⟨n - 1, by rcases Finset.mem_Icc.mp hn with ⟨_, hd⟩; omega⟩,
      Finset.mem_univ _, by dsimp only; rcases Finset.mem_Icc.mp hn with ⟨h1, _⟩; omega⟩)
    (fun _ _ ↦ rfl)

private lemma abs_sub_le_one_add_mul {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    |u - v| ≤ (1 + u) * (1 + v) := by
  have h1 : |u - v| ≤ u + v := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
  exact h1.trans (by nlinarith)

private lemma integrableOn_exp_neg_mul_rpow_mul_one_add {c a p : ℝ} (hc : 0 < c) (ha : -1 < a)
    (hp : 0 ≤ p) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-c * t) * t ^ a * (1 + t) ^ p) (Set.Ioi 0) := by
  have h1 : IntegrableOn (fun t : ℝ ↦ t ^ a * Real.exp (-c * t)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow ha zero_lt_one hc
  have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (a + p) * Real.exp (-c * t)) (Set.Ioi 0) := by
    simpa using integrableOn_rpow_mul_exp_neg_mul_rpow (by linarith) zero_lt_one hc
  refine ((h1.add h2).const_mul ((2 : ℝ) ^ p)).mono'
    ((by fun_prop : Measurable fun t : ℝ ↦ Real.exp (-c * t) * t ^ a * (1 + t) ^ p)
      ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
  rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.exp_pos _).le
    (Real.rpow_nonneg ht.le _)) (Real.rpow_nonneg (by linarith) _))]
  have hta : 0 ≤ t ^ a := (Real.rpow_pos_of_pos ht a).le
  have htap : 0 ≤ t ^ (a + p) := (Real.rpow_pos_of_pos ht (a + p)).le
  have hb : t ^ a * (1 + t) ^ p ≤ (2 : ℝ) ^ p * (t ^ a + t ^ (a + p)) := by
    rcases le_or_gt t 1 with ht1 | ht1
    · calc t ^ a * (1 + t) ^ p ≤ t ^ a * (2 : ℝ) ^ p :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by linarith) (by linarith) hp) hta
        _ ≤ (2 : ℝ) ^ p * (t ^ a + t ^ (a + p)) := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htap)
              (Real.rpow_nonneg zero_le_two p)
    · have h1t := Real.rpow_le_rpow (by linarith) (by linarith : 1 + t ≤ 2 * t) hp
      rw [Real.mul_rpow zero_le_two ht.le] at h1t
      calc t ^ a * (1 + t) ^ p ≤ t ^ a * ((2 : ℝ) ^ p * t ^ p) := mul_le_mul_of_nonneg_left h1t hta
        _ = (2 : ℝ) ^ p * t ^ (a + p) := by rw [mul_left_comm, ← Real.rpow_add ht]
        _ ≤ (2 : ℝ) ^ p * (t ^ a + t ^ (a + p)) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hta) (Real.rpow_nonneg zero_le_two p)
  calc Real.exp (-c * t) * t ^ a * (1 + t) ^ p
      = Real.exp (-c * t) * (t ^ a * (1 + t) ^ p) := mul_assoc _ _ _
    _ ≤ Real.exp (-c * t) * ((2 : ℝ) ^ p * (t ^ a + t ^ (a + p))) :=
        mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
    _ = _ := by dsimp [Pi.add_apply]; ring

private lemma prod_abs_sub_rpow_le {d : ℕ} {b : ℝ} (hb : 0 ≤ b) {x : Fin d → ℝ}
    (hx : ∀ n, 0 < x n) :
    (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |x n - x m| ^ b) ≤
      ∏ n : Fin d, (1 + x n) ^ (((d - 1 : ℕ) : ℝ) * b) := by
  have hle : (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |x n - x m| ^ b) ≤
      ∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((1 + x n) ^ b * (1 + x m) ^ b) := by
    refine Finset.prod_le_prod₀ (fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _) fun n _ ↦
      Finset.prod_le_prod₀ (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun m _ ↦ ?_
    rw [← Real.mul_rpow (by linarith [hx n]) (by linarith [hx m])]
    exact Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le_one_add_mul (hx n) (hx m)) hb
  refine hle.trans_eq ?_
  rw [prod_Ioi_mul_eq_prod_pow (fun n ↦ (1 + x n) ^ b)]
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hx n]), mul_comm b]

/-! ### Real Laguerre--Selberg integral at `γ₁ = 1` via Selberg's integral and Stirling–Binet -/

private def laguerreRealIntegrand (d : ℕ) (γ b a : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |x n - x m| ^ b) *
    ∏ n : Fin d, Real.exp (-γ * x n) * x n ^ a

private lemma measurable_laguerreRealIntegrand (d : ℕ) (γ b a : ℝ) :
    Measurable (laguerreRealIntegrand d γ b a) := by
  refine (Finset.measurable_prod _ fun n _ ↦ Finset.measurable_prod _ fun m _ ↦
    (continuous_abs.measurable.comp ((measurable_pi_apply n : Measurable fun x : Fin d → ℝ ↦ x n
      ).sub (measurable_pi_apply m))).pow_const _).mul
    (Finset.measurable_prod _ fun n _ ↦ (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_pi_apply n))).mul ((measurable_pi_apply n).pow_const _))

private lemma integrableOn_laguerreReal (d : ℕ) {γ : ℝ} (hγ : 0 < γ) {b a : ℝ}
    (hb : 0 ≤ b) (ha : -1 < a) :
    IntegrableOn (laguerreRealIntegrand d γ b a) (posOrthant d) := by
  have h1d : IntegrableOn
      (fun t : ℝ ↦ Real.exp (-γ * t) * t ^ a * (1 + t) ^ (((d - 1 : ℕ) : ℝ) * b))
      (Set.Ioi 0) := integrableOn_exp_neg_mul_rpow_mul_one_add hγ ha (by positivity)
  have hdom : IntegrableOn
      (fun x : Fin d → ℝ ↦
        ∏ n : Fin d, Real.exp (-γ * x n) * x n ^ a * (1 + x n) ^ (((d - 1 : ℕ) : ℝ) * b))
      (posOrthant d) := by
    rw [IntegrableOn, volume_restrict_posOrthant]
    exact Integrable.fintype_prod fun _ ↦ h1d
  refine hdom.mono' (measurable_laguerreRealIntegrand d γ b a).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with x hx
  have hxpos : ∀ n : Fin d, 0 < x n := fun n ↦ hx n (mem_univ n)
  have hnn : 0 ≤ laguerreRealIntegrand d γ b a x :=
    mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _)
      (Finset.prod_nonneg fun n _ ↦ mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (hxpos n).le _))
  rw [Real.norm_of_nonneg hnn, laguerreRealIntegrand]
  have hrhs :
      (∏ n : Fin d, Real.exp (-γ * x n) * x n ^ a * (1 + x n) ^ (((d - 1 : ℕ) : ℝ) * b)) =
        (∏ n : Fin d, (1 + x n) ^ (((d - 1 : ℕ) : ℝ) * b)) *
          ∏ n : Fin d, Real.exp (-γ * x n) * x n ^ a := by
    rw [← Finset.prod_mul_distrib, mul_comm]; refine Finset.prod_congr rfl fun n _ ↦ by ring
  rw [hrhs]
  exact mul_le_mul_of_nonneg_right (prod_abs_sub_rpow_le hb hxpos)
    (Finset.prod_nonneg fun n _ ↦ mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hxpos n).le _))

private lemma tendsto_natCast_mul_log_one_add_div (c : ℝ) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) * Real.log (1 + c / (L : ℝ))) atTop (𝓝 c) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hderiv : HasDerivAt (fun h : ℝ ↦ Real.log (1 + h)) 1 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add 1).log (by norm_num)
    have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
    rw [show slope (fun h : ℝ ↦ Real.log (1 + h)) 0 = fun h : ℝ ↦ h⁻¹ * Real.log (1 + h) by
      ext h; simp [slope_def_field, div_eq_inv_mul]] at hslope
    have hdiv0 : Tendsto (fun L : ℕ ↦ c / (L : ℝ)) atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, by
        filter_upwards [eventually_ge_atTop 1] with L hL
        exact div_ne_zero hc (Nat.cast_ne_zero.mpr (by omega))⟩
    have hcomp := (hslope.comp hdiv0).const_mul c
    rw [mul_one] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]; field_simp [hc, hL0]

private lemma tendsto_one_sub_div_rpow_exp (t : ℝ) :
    Tendsto (fun L : ℕ ↦ if t < (L : ℝ) then (1 - t / (L : ℝ)) ^ (L : ℝ) else 0)
      atTop (𝓝 (Real.exp (-t))) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max t 0)
  have hlim := Real.continuous_exp.continuousAt.tendsto.comp
    (tendsto_natCast_mul_log_one_add_div (-t))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop N] with L hL
  have hLt : t < (L : ℝ) :=
    lt_of_le_of_lt (le_max_left t 0) (lt_of_lt_of_le hN (by exact_mod_cast hL))
  have hL0 : 0 < (L : ℝ) :=
    lt_of_le_of_lt (le_max_right t 0) (lt_of_lt_of_le hN (by exact_mod_cast hL))
  have hpos : 0 < 1 - t / (L : ℝ) := sub_pos.mpr ((div_lt_one hL0).mpr hLt)
  dsimp only [Function.comp_apply]
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hLt h), Real.rpow_def_of_pos hpos, mul_comm, neg_div,
    ← sub_eq_add_neg]

private lemma tendsto_rpow_mul_gamma_div_gamma (α β : ℝ) :
    Tendsto (fun L : ℕ ↦ (L : ℝ) ^ (α - β) * Real.Gamma ((L : ℝ) + β) /
      Real.Gamma ((L : ℝ) + α)) atTop (𝓝 1) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max (max (-α) (-β)) 0)
  have hbinet_lim : ∀ c : ℝ,
      Tendsto (fun L : ℕ ↦ ((L : ℝ) + c - 1 / 2) * Real.log (1 + c / (L : ℝ)))
        atTop (𝓝 c) := fun c ↦ by
    have hfac : Tendsto (fun L : ℕ ↦ 1 + (c - 1 / 2) / (L : ℝ)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
    rw [add_zero] at hfac
    have hprod := hfac.mul (tendsto_natCast_mul_log_one_add_div c)
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with L hL
    have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hL0]; ring
  have hmu_lim : ∀ c : ℝ, Tendsto (fun L : ℕ ↦ Real.binetMu ((L : ℝ) + c)) atTop (𝓝 0) :=
    fun c ↦ by
      obtain ⟨M, hM⟩ := exists_nat_gt (max (-c) 0)
      have hbound : Tendsto (fun L : ℕ ↦ 1 / (12 * ((L : ℝ) + c))) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
            (by norm_num : (0 : ℝ) < 12))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound ?_ ?_ <;>
        · filter_upwards [eventually_ge_atTop M] with L hL
          have hpos : 0 < (L : ℝ) + c := by
            have : -c < (L : ℝ) := lt_of_le_of_lt (le_max_left _ _)
              (lt_of_lt_of_le hM (by exact_mod_cast hL))
            linarith
          first | exact (Real.binetMu_pos hpos).le | exact (Real.binetMu_lt_inv_twelve_mul hpos).le
  let E : ℕ → ℝ := fun L ↦
    ((L : ℝ) + β - 1 / 2) * Real.log (1 + β / (L : ℝ)) -
      ((L : ℝ) + α - 1 / 2) * Real.log (1 + α / (L : ℝ)) + (α - β) +
      Real.binetMu ((L : ℝ) + β) - Real.binetMu ((L : ℝ) + α)
  have hE_lim : Tendsto E atTop (𝓝 0) := by
    simpa [E] using ((((hbinet_lim β).sub (hbinet_lim α)).add_const (α - β)).add
      (hmu_lim β)).sub (hmu_lim α)
  have hexp_lim : Tendsto (fun L : ℕ ↦ Real.exp (E L)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using Real.continuous_exp.continuousAt.tendsto.comp hE_lim
  refine hexp_lim.congr' ?_
  filter_upwards [eventually_ge_atTop N] with L hL
  have hLN : (N : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  have hL0 : 0 < (L : ℝ) := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN hLN)
  have hLα : 0 < (L : ℝ) + α := by
    linarith [lt_of_le_of_lt ((le_max_left _ _).trans (le_max_left _ _)) (lt_of_lt_of_le hN hLN)]
  have hLβ : 0 < (L : ℝ) + β := by
    linarith [lt_of_le_of_lt ((le_max_right _ _).trans (le_max_left _ _)) (lt_of_lt_of_le hN hLN)]
  have hlog_eq : ∀ c : ℝ, 0 < (L : ℝ) + c →
      Real.log ((L : ℝ) + c) = Real.log (L : ℝ) + Real.log (1 + c / (L : ℝ)) := fun c hc ↦ by
    have h1c : 0 < 1 + c / (L : ℝ) := by
      rw [show 1 + c / (L : ℝ) = ((L : ℝ) + c) / (L : ℝ) by field_simp [hL0.ne']]
      exact div_pos hc hL0
    rw [← Real.log_mul hL0.ne' h1c.ne']; congr 1; field_simp [hL0.ne']
  have hE_eq : E L = (α - β) * Real.log (L : ℝ) + Real.log (Real.Gamma ((L : ℝ) + β)) -
      Real.log (Real.Gamma ((L : ℝ) + α)) := by
    rw [Real.log_Gamma_eq_binetMu hLβ, Real.log_Gamma_eq_binetMu hLα,
      hlog_eq α hLα, hlog_eq β hLβ]
    dsimp only [E]; ring
  rw [hE_eq, Real.exp_sub, Real.exp_add, Real.exp_log (Real.Gamma_pos_of_pos hLβ),
    Real.exp_log (Real.Gamma_pos_of_pos hLα), mul_comm (α - β), ← Real.rpow_def_of_pos hL0]

private def approxIntegrand (d L : ℕ) (b a : ℝ) (x : Fin d → ℝ) : ℝ :=
  (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |x n - x m| ^ b) *
    ∏ n : Fin d, (if x n < (L : ℝ) then (1 - x n / (L : ℝ)) ^ (L : ℝ) else 0) * x n ^ a

private lemma measurable_approxIntegrand (d L : ℕ) (b a : ℝ) :
    Measurable (approxIntegrand d L b a) := by
  refine (Finset.measurable_prod _ fun n _ ↦ Finset.measurable_prod _ fun m _ ↦
    (continuous_abs.measurable.comp ((measurable_pi_apply n : Measurable fun x : Fin d → ℝ ↦ x n
      ).sub (measurable_pi_apply m))).pow_const _).mul
    (Finset.measurable_prod _ fun n _ ↦ (Measurable.ite
      (measurableSet_lt (measurable_pi_apply n) measurable_const)
      ((measurable_const.sub ((measurable_pi_apply n).div_const _)).pow_const _)
      measurable_const).mul ((measurable_pi_apply n).pow_const _))

private lemma approxIntegrand_eq_selberg (d L : ℕ) (hL : 1 ≤ L) {b a : ℝ} (hb : 0 < b)
    (ha : -1 < a) :
    ∫ x in posOrthant d, approxIntegrand d L b a x =
      (L : ℝ) ^ ((d : ℝ) * (a + 1 + ((d : ℝ) - 1) * b / 2)) *
        ∏ n : Fin d,
          (Real.Gamma (a + 1 + (n : ℝ) * (b / 2)) *
              Real.Gamma ((L : ℝ) + 1 + (n : ℝ) * (b / 2)) *
              Real.Gamma (((n : ℝ) + 1) * (b / 2) + 1)) /
            (Real.Gamma (a + 1 + ((L : ℝ) + 1) + ((d : ℝ) + (n : ℝ) - 1) * (b / 2)) *
              Real.Gamma (1 + b / 2)) := by
  have hL0 : 0 < (L : ℝ) := by exact_mod_cast hL
  let g : (Fin d → ℝ) → ℝ := fun x ↦
    (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |x n - x m| ^ b) *
      ∏ n : Fin d, (1 - x n / (L : ℝ)) ^ (L : ℝ) * x n ^ a
  have hcongr_ind :
      ∫ x in posOrthant d, approxIntegrand d L b a x =
        ∫ x in posOrthant d, (boxL d L).indicator g x := by
    refine setIntegral_congr_fun (measurableSet_posOrthant d) fun x hxp ↦ ?_
    by_cases hx : x ∈ boxL d L
    · rw [indicator_of_mem hx]; simp only [approxIntegrand, g]
      congr 1; exact Finset.prod_congr rfl fun n _ ↦ by
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd (hx n (mem_univ n)).2 h)]
    · rw [indicator_of_notMem hx]
      simp only [boxL, mem_univ_pi, mem_Ioo, not_forall] at hx
      obtain ⟨n₀, hn₀⟩ := hx
      have hnot : ¬ x n₀ < (L : ℝ) := fun h ↦ hn₀ ⟨hxp n₀ (mem_univ n₀), h⟩
      have hzero :
          (∏ n : Fin d,
            (if x n < (L : ℝ) then (1 - x n / (L : ℝ)) ^ (L : ℝ) else 0) * x n ^ a) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ n₀)
          (by rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot), zero_mul])
      simp only [approxIntegrand, hzero, mul_zero]
  have hbox_meas : MeasurableSet (boxL d L) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [hcongr_ind, setIntegral_indicator hbox_meas,
    inter_eq_self_of_subset_right (show boxL d L ⊆ posOrthant d from fun _ hx n hn ↦ (hx n hn).1)]
  have hscale := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Fin d → ℝ))) g
    (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) hL0
  rw [smul_boxOne_eq_boxL d L hL0, Module.finrank_fin_fun, smul_eq_mul] at hscale
  have hboxL_eq : ∫ x in boxL d L, g x =
      (L : ℝ) ^ d * ∫ t in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1),
        g ((L : ℝ) • t) := by
    have hmul := congr_arg (fun z : ℝ ↦ (L : ℝ) ^ d * z) hscale.symm
    rwa [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hL0.ne'), one_mul] at hmul
  rw [hboxL_eq]
  have hpull :
      ∫ t in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1), g ((L : ℝ) • t) =
        (L : ℝ) ^ ((∑ n : Fin d, (Finset.Ioi n).card : ℕ) * b + (d : ℝ) * a) *
          ∫ t in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1),
            (∏ n : Fin d, t n ^ ((a + 1) - 1) * (1 - t n) ^ (((L : ℝ) + 1) - 1)) *
              (∏ j : Fin d, ∏ k ∈ Finset.Ioi j, |t k - t j| ^ (2 * (b / 2))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo) fun t ht ↦ ?_
    have htpos : ∀ n : Fin d, 0 < t n := fun n ↦ (ht n (mem_univ n)).1
    have hV :
        (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |(L : ℝ) * t n - (L : ℝ) * t m| ^ b) =
          (L : ℝ) ^ ((∑ n : Fin d, (Finset.Ioi n).card : ℕ) * b) *
            ∏ j : Fin d, ∏ k ∈ Finset.Ioi j, |t k - t j| ^ (2 * (b / 2)) := by
      have hfac : ∀ n m : Fin d, |(L : ℝ) * t n - (L : ℝ) * t m| ^ b =
          (L : ℝ) ^ b * |t m - t n| ^ (2 * (b / 2)) := fun n m ↦ by
        rw [← mul_sub, abs_mul, abs_of_pos hL0, Real.mul_rpow hL0.le (abs_nonneg _),
          abs_sub_comm, show 2 * (b / 2) = b by ring]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
        ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm b]
    have hW :
        (∏ n : Fin d, (1 - (L : ℝ) * t n / (L : ℝ)) ^ (L : ℝ) * ((L : ℝ) * t n) ^ a) =
          (L : ℝ) ^ ((d : ℝ) * a) *
            ∏ n : Fin d, t n ^ ((a + 1) - 1) * (1 - t n) ^ (((L : ℝ) + 1) - 1) := by
      have hfac : ∀ n : Fin d,
          (1 - (L : ℝ) * t n / (L : ℝ)) ^ (L : ℝ) * ((L : ℝ) * t n) ^ a =
            (L : ℝ) ^ a * (t n ^ ((a + 1) - 1) * (1 - t n) ^ (((L : ℝ) + 1) - 1)) := fun n ↦ by
        rw [mul_div_cancel_left₀ _ hL0.ne', Real.mul_rpow hL0.le (htpos n).le,
          add_sub_cancel_right, add_sub_cancel_right]; ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm a]
    dsimp only [g]; simp only [Pi.smul_apply, smul_eq_mul]; rw [hV, hW, Real.rpow_add hL0]; ring
  rw [hpull]
  have hae : (Set.pi Set.univ fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) =ᵐ[volume]
      (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) := by
    rw [MeasureTheory.volume_pi]; exact Measure.pi_Ioo_ae_eq_pi_Icc
  rw [setIntegral_congr_set hae,
    Real.selberg_integral_Icc d (by linarith : 0 < a + 1) (by linarith : 0 < (L : ℝ) + 1)
      (by linarith : 0 ≤ b / 2)]
  have hexp :
      (L : ℝ) ^ d *
          (L : ℝ) ^ (((∑ n : Fin d, (Finset.Ioi n).card : ℕ) : ℝ) * b + (d : ℝ) * a) =
        (L : ℝ) ^ ((d : ℝ) * (a + 1 + ((d : ℝ) - 1) * b / 2)) := by
    rw [← Real.rpow_natCast (L : ℝ) d, ← Real.rpow_add hL0, nat_cast_sum_card_Ioi d]; congr 1; ring
  rw [← mul_assoc, hexp]

private lemma integral_laguerreReal_one (d : ℕ) {b a : ℝ} (hb : 0 < b) (ha : -1 < a) :
    ∫ x in posOrthant d, laguerreRealIntegrand d 1 b a x =
      ∏ n ∈ Finset.Icc (1 : ℕ) d,
        Real.Gamma (1 + (n : ℝ) * b / 2) *
          Real.Gamma (a + 1 + ((n : ℝ) - 1) * b / 2) /
          Real.Gamma (1 + b / 2) := by
  have hLHS : Tendsto
      (fun L : ℕ ↦ ∫ x in posOrthant d, approxIntegrand d (L + 1) b a x)
      atTop (𝓝 (∫ x in posOrthant d, laguerreRealIntegrand d 1 b a x)) := by
    refine tendsto_integral_of_dominated_convergence (laguerreRealIntegrand d 1 b a)
      (fun L ↦ (measurable_approxIntegrand d (L + 1) b a).aestronglyMeasurable)
      (integrableOn_laguerreReal d one_pos hb.le ha) ?_ ?_
    · intro L
      filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with x hx
      have hxpos : ∀ n : Fin d, 0 < x n := fun n ↦ hx n (mem_univ n)
      have hM : 0 < ((L + 1 : ℕ) : ℝ) := by positivity
      have hfn_nn : ∀ n : Fin d,
          0 ≤ (if x n < ((L + 1 : ℕ) : ℝ) then
            (1 - x n / ((L + 1 : ℕ) : ℝ)) ^ ((L + 1 : ℕ) : ℝ) else 0) * x n ^ a := fun n ↦ by
        refine mul_nonneg ?_ (Real.rpow_nonneg (hxpos n).le a)
        split_ifs with hlt
        · exact Real.rpow_nonneg (sub_nonneg.mpr ((div_le_one hM).mpr hlt.le)) _
        · exact le_rfl
      have hfn_le : ∀ n : Fin d,
          (if x n < ((L + 1 : ℕ) : ℝ) then
            (1 - x n / ((L + 1 : ℕ) : ℝ)) ^ ((L + 1 : ℕ) : ℝ) else 0) * x n ^ a ≤
            Real.exp (-1 * x n) * x n ^ a := fun n ↦ by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hxpos n).le a)
        split_ifs with hlt
        · have hsub : 0 ≤ 1 - x n / ((L + 1 : ℕ) : ℝ) :=
            sub_nonneg.mpr ((div_le_one hM).mpr hlt.le)
          have hexp1 : 1 - x n / ((L + 1 : ℕ) : ℝ) ≤
              Real.exp (-x n / ((L + 1 : ℕ) : ℝ)) := by
            have h := Real.add_one_le_exp (-x n / ((L + 1 : ℕ) : ℝ))
            linarith [show 1 - x n / ((L + 1 : ℕ) : ℝ) = -x n / ((L + 1 : ℕ) : ℝ) + 1 by
              rw [neg_div]; ring]
          have hrpow := Real.rpow_le_rpow hsub hexp1 (by positivity : 0 ≤ ((L + 1 : ℕ) : ℝ))
          rwa [← Real.exp_mul, show -x n / ((L + 1 : ℕ) : ℝ) * ((L + 1 : ℕ) : ℝ) = -1 * x n by
            field_simp [hM.ne']] at hrpow
        · exact (Real.exp_pos _).le
      have hnn : 0 ≤ approxIntegrand d (L + 1) b a x :=
        mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _) (Finset.prod_nonneg fun n _ ↦ hfn_nn n)
      rw [Real.norm_of_nonneg hnn, approxIntegrand, laguerreRealIntegrand]
      exact mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod₀ (fun n _ ↦ hfn_nn n) fun n _ ↦ hfn_le n)
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _)
    · filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with x _
      exact (tendsto_finset_prod_real Finset.univ fun n _ ↦ by
        simpa [neg_mul] using ((tendsto_add_atTop_iff_nat 1).mpr
          (tendsto_one_sub_div_rpow_exp (x n))).mul_const (x n ^ a)).const_mul _
  have hRHS_lim : Tendsto
      (fun L : ℕ ↦
        (L : ℝ) ^ ((d : ℝ) * (a + 1 + ((d : ℝ) - 1) * b / 2)) *
          ∏ n : Fin d,
            (Real.Gamma (a + 1 + (n : ℝ) * (b / 2)) *
                Real.Gamma ((L : ℝ) + 1 + (n : ℝ) * (b / 2)) *
                Real.Gamma (((n : ℝ) + 1) * (b / 2) + 1)) /
              (Real.Gamma (a + 1 + ((L : ℝ) + 1) + ((d : ℝ) + (n : ℝ) - 1) * (b / 2)) *
                Real.Gamma (1 + b / 2)))
      atTop
      (𝓝 (∏ n : Fin d,
        Real.Gamma (a + 1 + (n : ℝ) * (b / 2)) * Real.Gamma (((n : ℝ) + 1) * (b / 2) + 1) /
          Real.Gamma (1 + b / 2))) := by
    have hrew : ∀ᶠ L : ℕ in atTop,
        (L : ℝ) ^ ((d : ℝ) * (a + 1 + ((d : ℝ) - 1) * b / 2)) *
            (∏ n : Fin d,
              (Real.Gamma (a + 1 + (n : ℝ) * (b / 2)) *
                  Real.Gamma ((L : ℝ) + 1 + (n : ℝ) * (b / 2)) *
                  Real.Gamma (((n : ℝ) + 1) * (b / 2) + 1)) /
                (Real.Gamma (a + 1 + ((L : ℝ) + 1) + ((d : ℝ) + (n : ℝ) - 1) * (b / 2)) *
                  Real.Gamma (1 + b / 2))) =
          ∏ n : Fin d,
            (Real.Gamma (a + 1 + (n : ℝ) * (b / 2)) * Real.Gamma (((n : ℝ) + 1) * (b / 2) + 1) /
                Real.Gamma (1 + b / 2)) *
              ((L : ℝ) ^ ((a + 2 + ((d : ℝ) + (n : ℝ) - 1) * (b / 2)) -
                  (1 + (n : ℝ) * (b / 2))) *
                Real.Gamma ((L : ℝ) + (1 + (n : ℝ) * (b / 2))) /
                Real.Gamma ((L : ℝ) + (a + 2 + ((d : ℝ) + (n : ℝ) - 1) * (b / 2)))) := by
      filter_upwards [eventually_ge_atTop 1] with L hL
      have hL0 : 0 < (L : ℝ) := by exact_mod_cast hL
      have hpow : (L : ℝ) ^ ((d : ℝ) * (a + 1 + ((d : ℝ) - 1) * b / 2)) =
          ∏ n : Fin d, (L : ℝ) ^ ((a + 2 + ((d : ℝ) + (n : ℝ) - 1) * (b / 2)) -
            (1 + (n : ℝ) * (b / 2))) := by
        have hdiff : ∀ n : Fin d,
            (a + 2 + ((d : ℝ) + (n : ℝ) - 1) * (b / 2)) - (1 + (n : ℝ) * (b / 2)) =
              a + 1 + ((d : ℝ) - 1) * b / 2 := fun _ ↦ by ring
        simp_rw [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← Real.rpow_natCast, ← Real.rpow_mul hL0.le, mul_comm (d : ℝ)]
      rw [hpow, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [show (L : ℝ) + 1 + (n : ℝ) * (b / 2) = (L : ℝ) + (1 + (n : ℝ) * (b / 2)) by ring,
        show a + 1 + ((L : ℝ) + 1) + ((d : ℝ) + (n : ℝ) - 1) * (b / 2) =
          (L : ℝ) + (a + 2 + ((d : ℝ) + (n : ℝ) - 1) * (b / 2)) by ring]
      ring
    have hprod_lim := tendsto_finset_prod_real (Finset.univ : Finset (Fin d)) fun n _ ↦ by
      simpa using (tendsto_rpow_mul_gamma_div_gamma
        (a + 2 + ((d : ℝ) + (n : ℝ) - 1) * (b / 2)) (1 + (n : ℝ) * (b / 2))).const_mul
        (Real.Gamma (a + 1 + (n : ℝ) * (b / 2)) * Real.Gamma (((n : ℝ) + 1) * (b / 2) + 1) /
          Real.Gamma (1 + b / 2))
    exact hprod_lim.congr' (hrew.mono fun _ h ↦ h.symm)
  have hRHS := ((tendsto_add_atTop_iff_nat 1).mpr hRHS_lim).congr' (by
    filter_upwards with L
    exact (approxIntegrand_eq_selberg d (L + 1) (Nat.succ_le_succ (Nat.zero_le L)) hb ha).symm)
  rw [tendsto_nhds_unique hLHS hRHS, prod_Icc_one_eq_prod_fin]
  refine Finset.prod_congr rfl fun n _ ↦ ?_; push_cast; ring_nf

/-! ### Complex integrability and scaling -/

private def laguerreComplexIntegrand (d : ℕ) (γ : ℝ) (βtilde ξ : ℂ) (x : Fin d → ℝ) : ℂ :=
  (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((|x n - x m| : ℝ) : ℂ) ^ βtilde) *
    ∏ n : Fin d, Complex.exp (-(γ : ℂ) * (x n : ℂ)) * ((x n : ℂ) ^ ξ)

private lemma measurable_cpow_const (w : ℂ) : Measurable (fun z : ℂ ↦ z ^ w) := by
  have heq : (fun z : ℂ ↦ z ^ w) =
      fun z ↦ if z = 0 then (if w = 0 then 1 else 0) else Complex.exp (Complex.log z * w) := by
    ext z; exact Complex.cpow_def z w
  rw [heq]
  exact Measurable.ite (measurableSet_singleton (0 : ℂ)) measurable_const
    (Complex.continuous_exp.measurable.comp (Complex.measurable_log.mul_const w))

private lemma measurable_laguerreComplexIntegrand (d : ℕ) (γ : ℝ) (βtilde ξ : ℂ) :
    Measurable (laguerreComplexIntegrand d γ βtilde ξ) := by
  refine (Finset.measurable_prod _ fun n _ ↦ Finset.measurable_prod _ fun m _ ↦
    (measurable_cpow_const βtilde).comp (Complex.continuous_ofReal.measurable.comp
      (continuous_abs.measurable.comp ((measurable_pi_apply n : Measurable fun x : Fin d → ℝ ↦ x n
        ).sub (measurable_pi_apply m))))).mul
    (Finset.measurable_prod _ fun n _ ↦ (Complex.continuous_exp.measurable.comp
      (measurable_const.mul (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply n)))
      ).mul ((measurable_cpow_const ξ).comp
        (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply n))))

private lemma norm_laguerreComplexIntegrand_eq (d : ℕ) (γ : ℝ) {βtilde ξ : ℂ}
    (hβ : 0 < βtilde.re) {x : Fin d → ℝ} (hx : x ∈ posOrthant d) :
    ‖laguerreComplexIntegrand d γ βtilde ξ x‖ = laguerreRealIntegrand d γ βtilde.re ξ.re x := by
  rw [laguerreComplexIntegrand, laguerreRealIntegrand, norm_mul, norm_prod, norm_prod]
  congr 1
  · refine Finset.prod_congr rfl fun n _ ↦ ?_; rw [norm_prod]
    exact Finset.prod_congr rfl fun m _ ↦
      Complex.norm_cpow_eq_rpow_re_of_nonneg (abs_nonneg _) hβ.ne'
  · refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [norm_mul, ← Complex.ofReal_neg, ← Complex.ofReal_mul, ← Complex.ofReal_exp,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      Complex.norm_cpow_eq_rpow_re_of_pos (hx n (mem_univ n))]

/-- Integrability of the complex Laguerre--Selberg beta integrand on $(0, \infty)^d$ for
$\gamma_1 > 0$, $\mathrm{Re}(\tilde{\beta}) > 0$, and $\mathrm{Re}(\xi) > -1$. -/
theorem integrableOn_laguerreSelberg
    (d : ℕ) {γ₁ : ℝ} (hγ₁ : 0 < γ₁) {βtilde ξ : ℂ}
    (hβ : 0 < βtilde.re) (hξ : -1 < ξ.re) :
    IntegrableOn
      (fun x : Fin d → ℝ ↦
        (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((|x n - x m| : ℝ) : ℂ) ^ βtilde) *
          ∏ n : Fin d, Complex.exp (-(γ₁ : ℂ) * (x n : ℂ)) * ((x n : ℂ) ^ ξ))
      (Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi (0 : ℝ))) := by
  change IntegrableOn (laguerreComplexIntegrand d γ₁ βtilde ξ) (posOrthant d)
  refine (integrableOn_laguerreReal d hγ₁ hβ.le hξ).mono'
    (measurable_laguerreComplexIntegrand d γ₁ βtilde ξ).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with x hx
  rw [norm_laguerreComplexIntegrand_eq d γ₁ hβ hx]

private lemma cpow_nat_mul_of_pos {γ : ℝ} (hγ : 0 < γ) (d : ℕ) (z : ℂ) :
    ((γ : ℂ) ^ z) ^ d = (γ : ℂ) ^ ((d : ℂ) * z) := by
  have hne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ.ne'
  rw [Complex.cpow_def_of_ne_zero hne, ← Complex.exp_nat_mul, Complex.cpow_def_of_ne_zero hne]
  congr 1; ring

private lemma integral_laguerreComplex_scaling (d : ℕ) {γ₁ : ℝ} (hγ₁ : 0 < γ₁)
    (βtilde ξ : ℂ) :
    ∫ x in posOrthant d, laguerreComplexIntegrand d γ₁ βtilde ξ x =
      ((γ₁ : ℂ) ^ ((d : ℂ) * (ξ + 1 + βtilde * ((d : ℂ) - 1) / 2)))⁻¹ *
        ∫ x in posOrthant d, laguerreComplexIntegrand d 1 βtilde ξ x := by
  have hγC : (γ₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγ₁.ne'
  have hscale := Measure.setIntegral_comp_smul_of_pos (μ := (volume : Measure (Fin d → ℝ)))
    (laguerreComplexIntegrand d 1 βtilde ξ) (posOrthant d) hγ₁
  rw [smul_posOrthant_eq d hγ₁, Module.finrank_fin_fun, Complex.real_smul] at hscale
  have hpow_C : (((γ₁ ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
      (∫ x in posOrthant d, laguerreComplexIntegrand d 1 βtilde ξ x) =
      ((γ₁ : ℂ) ^ ((d : ℂ) * (1 : ℂ)))⁻¹ *
        ∫ x in posOrthant d, laguerreComplexIntegrand d 1 βtilde ξ x := by
    rw [mul_one, Complex.ofReal_inv, Complex.ofReal_pow, ← Complex.cpow_natCast]
  have hcongr :
      ∫ x in posOrthant d, laguerreComplexIntegrand d 1 βtilde ξ (γ₁ • x) =
        ((γ₁ : ℂ) ^ ((d : ℂ) * ξ + (d : ℂ) * ((d : ℂ) - 1) / 2 * βtilde)) *
          ∫ x in posOrthant d, laguerreComplexIntegrand d γ₁ βtilde ξ x := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (measurableSet_posOrthant d) fun x hx ↦ ?_
    have hV :
        (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((|γ₁ * x n - γ₁ * x m| : ℝ) : ℂ) ^ βtilde) =
          (γ₁ : ℂ) ^ ((d : ℂ) * ((d : ℂ) - 1) / 2 * βtilde) *
            ∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((|x n - x m| : ℝ) : ℂ) ^ βtilde := by
      have hfac : ∀ n m : Fin d, ((|γ₁ * x n - γ₁ * x m| : ℝ) : ℂ) ^ βtilde =
          (γ₁ : ℂ) ^ βtilde * ((|x n - x m| : ℝ) : ℂ) ^ βtilde := fun n m ↦ by
        rw [← mul_sub, abs_mul, abs_of_pos hγ₁, Complex.ofReal_mul,
          Complex.mul_cpow_ofReal_nonneg hγ₁.le (abs_nonneg _)]
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum,
        cpow_nat_mul_of_pos hγ₁]
      have hcard := congr_arg Complex.ofReal (nat_cast_sum_card_Ioi d)
      simp only [Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_mul,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_ofNat] at hcard
      rw [hcard]
    have hW :
        (∏ n : Fin d, Complex.exp (-(1 : ℝ) * ((γ₁ * x n : ℝ) : ℂ)) *
            ((γ₁ * x n : ℝ) : ℂ) ^ ξ) =
          (γ₁ : ℂ) ^ ((d : ℂ) * ξ) *
            ∏ n : Fin d, Complex.exp (-(γ₁ : ℂ) * (x n : ℂ)) * ((x n : ℂ) ^ ξ) := by
      have hfac : ∀ n : Fin d,
          Complex.exp (-(1 : ℝ) * ((γ₁ * x n : ℝ) : ℂ)) * ((γ₁ * x n : ℝ) : ℂ) ^ ξ =
            (γ₁ : ℂ) ^ ξ * (Complex.exp (-(γ₁ : ℂ) * (x n : ℂ)) * ((x n : ℂ) ^ ξ)) := fun n ↦ by
        rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hγ₁.le (hx n (mem_univ n)).le,
          show -(1 : ℝ) * ((γ₁ : ℂ) * (x n : ℂ)) = -(γ₁ : ℂ) * (x n : ℂ) by simp [neg_mul]]
        ring
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, cpow_nat_mul_of_pos hγ₁]
    simp only [laguerreComplexIntegrand, Pi.smul_apply, smul_eq_mul]
    rw [hV, hW]
    calc ((γ₁ : ℂ) ^ ((d : ℂ) * ((d : ℂ) - 1) / 2 * βtilde) * _) *
          ((γ₁ : ℂ) ^ ((d : ℂ) * ξ) * _)
        = ((γ₁ : ℂ) ^ ((d : ℂ) * ξ) * (γ₁ : ℂ) ^ ((d : ℂ) * ((d : ℂ) - 1) / 2 * βtilde)) *
            ((∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((|x n - x m| : ℝ) : ℂ) ^ βtilde) *
              ∏ n : Fin d, Complex.exp (-(γ₁ : ℂ) * (x n : ℂ)) * ((x n : ℂ) ^ ξ)) := by ring
      _ = _ := by rw [← Complex.cpow_add _ _ hγC]
  rw [hcongr, hpow_C] at hscale
  have hne1 : (γ₁ : ℂ) ^ ((d : ℂ) * ξ + (d : ℂ) * ((d : ℂ) - 1) / 2 * βtilde) ≠ 0 := by
    rw [Complex.cpow_def_of_ne_zero hγC]; exact Complex.exp_ne_zero _
  have hcomb :
      ((γ₁ : ℂ) ^ ((d : ℂ) * ξ + (d : ℂ) * ((d : ℂ) - 1) / 2 * βtilde))⁻¹ *
          ((γ₁ : ℂ) ^ ((d : ℂ) * (1 : ℂ)))⁻¹ =
        ((γ₁ : ℂ) ^ ((d : ℂ) * (ξ + 1 + βtilde * ((d : ℂ) - 1) / 2)))⁻¹ := by
    rw [← mul_inv, ← Complex.cpow_add _ _ hγC]; congr 1; congr 1; ring
  calc ∫ x in posOrthant d, laguerreComplexIntegrand d γ₁ βtilde ξ x
      = ((γ₁ : ℂ) ^ ((d : ℂ) * ξ + (d : ℂ) * ((d : ℂ) - 1) / 2 * βtilde))⁻¹ *
          (((γ₁ : ℂ) ^ ((d : ℂ) * (1 : ℂ)))⁻¹ *
            ∫ x in posOrthant d, laguerreComplexIntegrand d 1 βtilde ξ x) := by
        rw [← hscale, ← mul_assoc, inv_mul_cancel₀ hne1, one_mul]
    _ = _ := by rw [← mul_assoc, hcomb]

/-! ### Analytic continuation in `ξ` and in `βtilde` -/

private lemma laguerreComplex_one_of_real (d : ℕ) {b a : ℝ} (hb : 0 < b) (ha : -1 < a) :
    ∫ x in posOrthant d, laguerreComplexIntegrand d 1 (b : ℂ) (a : ℂ) x =
      ∏ n ∈ Finset.Icc (1 : ℕ) d,
        Complex.Gamma (1 + (n : ℂ) * (b : ℂ) / 2) *
          Complex.Gamma ((a : ℂ) + 1 + ((n : ℂ) - 1) * (b : ℂ) / 2) /
          Complex.Gamma (1 + (b : ℂ) / 2) := by
  have hcongr :
      ∫ x in posOrthant d, laguerreComplexIntegrand d 1 (b : ℂ) (a : ℂ) x =
        ∫ x in posOrthant d, ((laguerreRealIntegrand d 1 b a x : ℝ) : ℂ) := by
    refine setIntegral_congr_fun (measurableSet_posOrthant d) fun x hx ↦ ?_
    simp only [laguerreComplexIntegrand, laguerreRealIntegrand, Complex.ofReal_mul,
      Complex.ofReal_prod]
    congr 1
    · exact Finset.prod_congr rfl fun n _ ↦ Finset.prod_congr rfl fun m _ ↦
        (Complex.ofReal_cpow (abs_nonneg _) b).symm
    · refine Finset.prod_congr rfl fun n _ ↦ ?_
      rw [← Complex.ofReal_cpow (hx n (mem_univ n)).le a,
        show Complex.exp (-(1 : ℝ) * (x n : ℂ)) = ((Real.exp (-1 * x n) : ℝ) : ℂ) by
          rw [Complex.ofReal_exp]; congr 1; push_cast; ring]
  have hreal :
      ∫ x in posOrthant d, ((laguerreRealIntegrand d 1 b a x : ℝ) : ℂ) =
        ((∫ x in posOrthant d, laguerreRealIntegrand d 1 b a x : ℝ) : ℂ) := by
    simpa only [Complex.coe_algebraMap] using
      (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (posOrthant d))
        (f := laguerreRealIntegrand d 1 b a))
  rw [hcongr, hreal, integral_laguerreReal_one d hb ha]
  push_cast
  refine Finset.prod_congr rfl fun n _ ↦ ?_
  rw [← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal, ← Complex.Gamma_ofReal]
  push_cast; rfl

private lemma log_abs_mul_rpow_le_xi {t a_min b_hi r : ℝ} (ht : 0 < t) (hr : 0 < r)
    {z : ℝ} (hz1 : a_min + r ≤ z) (hz2 : z ≤ b_hi) :
    t ^ z * |Real.log t| ≤ max r⁻¹ 1 * (t ^ a_min + t ^ (b_hi + 1)) := by
  have ha_nn : 0 ≤ t ^ a_min := (Real.rpow_pos_of_pos ht a_min).le
  have hb_nn : 0 ≤ t ^ (b_hi + 1) := (Real.rpow_pos_of_pos ht (b_hi + 1)).le
  have hmax_nn : 0 ≤ max r⁻¹ 1 := le_trans zero_le_one (le_max_right _ _)
  rcases le_or_gt t 1 with ht1 | ht1
  · rw [abs_of_nonpos (Real.log_nonpos ht.le ht1)]
    have hlog : -Real.log t ≤ r⁻¹ * t ^ (-r) := by
      have hexp := Real.add_one_le_exp (r * (-Real.log t))
      rw [show r * (-Real.log t) = Real.log t * (-r) by ring,
        ← Real.rpow_def_of_pos ht] at hexp
      have hrle : r * (-Real.log t) ≤ t ^ (-r) := by linarith
      calc -Real.log t = r⁻¹ * (r * (-Real.log t)) := by field_simp [hr.ne']
        _ ≤ r⁻¹ * t ^ (-r) := mul_le_mul_of_nonneg_left hrle (inv_nonneg.mpr hr.le)
    calc t ^ z * (-Real.log t) ≤ t ^ z * (r⁻¹ * t ^ (-r)) :=
        mul_le_mul_of_nonneg_left hlog (Real.rpow_pos_of_pos ht z).le
      _ = r⁻¹ * t ^ (z - r) := by rw [mul_left_comm, ← Real.rpow_add ht, sub_eq_add_neg]
      _ ≤ r⁻¹ * t ^ a_min :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith))
          (inv_nonneg.mpr hr.le)
      _ ≤ max r⁻¹ 1 * (t ^ a_min + t ^ (b_hi + 1)) :=
        mul_le_mul (le_max_left _ _) (le_add_of_nonneg_right hb_nn) ha_nn hmax_nn
  · rw [abs_of_nonneg (Real.log_nonneg ht1.le)]
    calc t ^ z * Real.log t ≤ t ^ z * t :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos ht])
          (Real.rpow_pos_of_pos ht z).le
      _ = t ^ (z + 1) := by rw [← Real.rpow_add_one ht.ne']
      _ ≤ 1 * t ^ (b_hi + 1) := by
          rw [one_mul]; exact Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
      _ ≤ max r⁻¹ 1 * (t ^ a_min + t ^ (b_hi + 1)) :=
        mul_le_mul (le_max_right _ _) (le_add_of_nonneg_left ha_nn) hb_nn hmax_nn

private lemma rpow_le_sum_xi {t a_min b_hi : ℝ} (ht : 0 < t) {z : ℝ}
    (hz1 : a_min ≤ z) (hz2 : z ≤ b_hi + 1) :
    t ^ z ≤ t ^ a_min + t ^ (b_hi + 1) := by
  rcases le_or_gt t 1 with ht1 | ht1
  · exact (Real.rpow_le_rpow_of_exponent_ge ht ht1 hz1).trans
      (le_add_of_nonneg_right (Real.rpow_pos_of_pos ht (b_hi + 1)).le)
  · exact (Real.rpow_le_rpow_of_exponent_le ht1.le hz2).trans
      (le_add_of_nonneg_left (Real.rpow_pos_of_pos ht a_min).le)

private lemma laguerreComplex_analytic_in_xi (d : ℕ) {b : ℝ} (hb : 0 < b) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦
      ∫ x in posOrthant d, laguerreComplexIntegrand d 1 (b : ℂ) z x)
      {z : ℂ | -1 < z.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (Complex.isOpen_re_gt (-1))
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hz₀_re : -1 < z₀.re := hz₀
  let r : ℝ := (z₀.re + 1) / 4
  have hr : 0 < r := by dsimp [r]; linarith
  let a_min : ℝ := (z₀.re - 1) / 2
  have ha_min : -1 < a_min := by dsimp [a_min]; linarith
  let b_hi : ℝ := z₀.re + r
  let p : ℝ := ((d - 1 : ℕ) : ℝ) * b
  have hp : 0 ≤ p := by positivity
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t) * (t ^ a_min + t ^ (b_hi + 1)) * (1 + t) ^ p
  have hφ_int : IntegrableOn φ (Set.Ioi 0) := by
    have h1 := integrableOn_exp_neg_mul_rpow_mul_one_add one_pos ha_min hp
    have h2 := integrableOn_exp_neg_mul_rpow_mul_one_add one_pos (by linarith : -1 < b_hi + 1) hp
    refine (h1.add h2).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [φ, Pi.add_apply]; simp only [neg_mul, one_mul]; ring
  let bound : (Fin d → ℝ) → ℝ := fun x ↦ (d : ℝ) * max r⁻¹ 1 * ∏ n : Fin d, φ (x n)
  have hbound_int : Integrable bound (volume.restrict (posOrthant d)) := by
    rw [volume_restrict_posOrthant]; exact (Integrable.fintype_prod fun _ ↦ hφ_int).const_mul _
  let F' : ℂ → (Fin d → ℝ) → ℂ := fun z x ↦
    (∑ i : Fin d, Complex.log (x i : ℂ)) * laguerreComplexIntegrand d 1 (b : ℂ) z x
  have hF'_meas : AEStronglyMeasurable (F' z₀) (volume.restrict (posOrthant d)) :=
    ((Finset.measurable_sum _ fun i _ ↦ Complex.measurable_log.comp
      (Complex.continuous_ofReal.measurable.comp (measurable_pi_apply i))).mul
      (measurable_laguerreComplexIntegrand d 1 (b : ℂ) z₀)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict (posOrthant d)),
      ∀ z ∈ Metric.ball z₀ r, ‖F' z x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with x hx z hz
    have hxpos : ∀ n : Fin d, 0 < x n := fun n ↦ hx n (mem_univ n)
    have hre_sub : |z.re - z₀.re| < r :=
      (Complex.abs_re_le_norm (z -
        z₀)).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hz)
    have hz1 : a_min + r ≤ z.re := by rw [abs_lt] at hre_sub; dsimp [a_min, r] at *; linarith
    have hz2 : z.re ≤ b_hi := by rw [abs_lt] at hre_sub; dsimp [b_hi, r] at *; linarith
    have hmax_nn : 0 ≤ max r⁻¹ 1 := le_trans zero_le_one (le_max_right _ _)
    have hnorm_sum : ‖F' z x‖ ≤
        ∑ i : Fin d, ‖Complex.log (x i : ℂ)‖ * ‖laguerreComplexIntegrand d 1 (b : ℂ) z x‖ := by
      dsimp only [F']; rw [norm_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
    have hterm : ∀ i : Fin d,
        ‖Complex.log (x i : ℂ)‖ * ‖laguerreComplexIntegrand d 1 (b : ℂ) z x‖ ≤
          max r⁻¹ 1 * ∏ n : Fin d, φ (x n) := fun i ↦ by
      rw [norm_laguerreComplexIntegrand_eq d 1 (by simpa using hb) hx, laguerreRealIntegrand,
        ← Complex.ofReal_log (hxpos i).le, Complex.norm_real, Real.norm_eq_abs]
      simp only [Complex.ofReal_re, neg_mul, one_mul]
      have hi_le : |Real.log (x i)| * (Real.exp (-x i) * x i ^ z.re) ≤
          max r⁻¹ 1 * (Real.exp (-x i) * (x i ^ a_min + x i ^ (b_hi + 1))) := by
        calc |Real.log (x i)| * (Real.exp (-x i) * x i ^ z.re)
            = Real.exp (-x i) * (x i ^ z.re * |Real.log (x i)|) := by ring
          _ ≤ Real.exp (-x i) * (max r⁻¹ 1 * (x i ^ a_min + x i ^ (b_hi + 1))) :=
              mul_le_mul_of_nonneg_left (log_abs_mul_rpow_le_xi (hxpos i) hr hz1 hz2)
                (Real.exp_pos _).le
          _ = _ := by ring
      have hrest_le :
          (∏ j ∈ Finset.univ.erase i, Real.exp (-x j) * x j ^ z.re) ≤
            ∏ j ∈ Finset.univ.erase i, Real.exp (-x j) * (x j ^ a_min + x j ^ (b_hi + 1)) :=
        Finset.prod_le_prod₀ (fun j _ ↦ mul_nonneg (Real.exp_pos _).le
          (Real.rpow_nonneg (hxpos j).le _)) fun j _ ↦ mul_le_mul_of_nonneg_left
            (rpow_le_sum_xi (hxpos j) (by linarith) (by linarith)) (Real.exp_pos _).le
      have hW_le : |Real.log (x i)| * (∏ n : Fin d, Real.exp (-x n) * x n ^ z.re) ≤
          max r⁻¹ 1 * ∏ n : Fin d, Real.exp (-x n) * (x n ^ a_min + x n ^ (b_hi + 1)) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun n ↦ Real.exp (-x n) * x n ^ z.re)
            (Finset.mem_univ i),
          ← Finset.mul_prod_erase Finset.univ
            (fun n ↦ Real.exp (-x n) * (x n ^ a_min + x n ^ (b_hi + 1))) (Finset.mem_univ i),
          ← mul_assoc]
        exact (mul_le_mul hi_le hrest_le (Finset.prod_nonneg fun j _ ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hxpos j).le _))
          (mul_nonneg hmax_nn (mul_nonneg (Real.exp_pos _).le (add_nonneg
            (Real.rpow_nonneg (hxpos i).le _) (Real.rpow_nonneg (hxpos i).le _))))).trans_eq
          (mul_assoc _ _ _)
      have hprod_φ : (∏ n : Fin d, φ (x n)) = (∏ n : Fin d, (1 + x n) ^ p) *
          ∏ n : Fin d, Real.exp (-x n) * (x n ^ a_min + x n ^ (b_hi + 1)) := by
        dsimp only [φ]; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun n _ ↦ by ring
      rw [hprod_φ, mul_comm (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |x n - x m| ^ b), ← mul_assoc]
      exact (mul_le_mul hW_le (prod_abs_sub_rpow_le hb.le hxpos)
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
          Real.rpow_nonneg (abs_nonneg _) _)
        (mul_nonneg hmax_nn (Finset.prod_nonneg fun n _ ↦ mul_nonneg (Real.exp_pos _).le
          (add_nonneg (Real.rpow_nonneg (hxpos n).le _)
            (Real.rpow_nonneg (hxpos n).le _))))).trans_eq (by ring)
    exact hnorm_sum.trans ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq
      (by simp [bound, Finset.sum_const, Finset.card_univ, Fintype.card_fin, mul_assoc]))
  have hdiff : ∀ᵐ x ∂(volume.restrict (posOrthant d)), ∀ z ∈ Metric.ball z₀ r,
      HasDerivAt (fun w : ℂ ↦ laguerreComplexIntegrand d 1 (b : ℂ) w x) (F' z x) z := by
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant d)] with x hx z _
    have hfac : ∀ n ∈ (Finset.univ : Finset (Fin d)),
        HasDerivAt (fun w : ℂ ↦ Complex.exp (-(1 : ℂ) * (x n : ℂ)) * (x n : ℂ) ^ w)
          (Complex.log (x n : ℂ) * (Complex.exp (-(1 : ℂ) * (x n : ℂ)) * (x n : ℂ) ^ z)) z :=
      fun n _ ↦ by
        have hc : (x n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hx n (mem_univ n)).ne'
        exact (((Complex.hasStrictDerivAt_const_cpow (y := z) (.inl hc)).hasDerivAt).const_mul
          (Complex.exp (-(1 : ℂ) * (x n : ℂ)))).congr_deriv (by ring)
    have hprod := (hasDerivAt_finset_prod_complex Finset.univ
      (fun n ↦ Complex.log (x n : ℂ)) hfac).const_mul
      (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((|x n - x m| : ℝ) : ℂ) ^ (b : ℂ))
    refine hprod.congr_deriv ?_
    dsimp only [F', laguerreComplexIntegrand]; rw [Complex.ofReal_one]; ring
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hr)
    (Filter.Eventually.of_forall fun z ↦
      (measurable_laguerreComplexIntegrand d 1 (b : ℂ) z).aestronglyMeasurable)
    (integrableOn_laguerreSelberg d one_pos (by simpa using hb) hz₀_re)
    hF'_meas hbound hbound_int hdiff).2.differentiableAt

private lemma laguerreSelberg_one_real_beta (d : ℕ) {b : ℝ} (hb : 0 < b) {ξ : ℂ}
    (hξ : -1 < ξ.re) :
    ∫ x in posOrthant d, laguerreComplexIntegrand d 1 (b : ℂ) ξ x =
      ∏ n ∈ Finset.Icc (1 : ℕ) d,
        Complex.Gamma (1 + (n : ℂ) * (b : ℂ) / 2) *
          Complex.Gamma (ξ + 1 + ((n : ℂ) - 1) * (b : ℂ) / 2) /
          Complex.Gamma (1 + (b : ℂ) / 2) := by
  let L : ℂ → ℂ := fun z ↦ ∫ x in posOrthant d, laguerreComplexIntegrand d 1 (b : ℂ) z x
  let R : ℂ → ℂ := fun z ↦ ∏ n ∈ Finset.Icc (1 : ℕ) d,
    Complex.Gamma (1 + (n : ℂ) * (b : ℂ) / 2) *
      Complex.Gamma (z + 1 + ((n : ℂ) - 1) * (b : ℂ) / 2) / Complex.Gamma (1 + (b : ℂ) / 2)
  have hR_ana : AnalyticOnNhd ℂ R {z : ℂ | -1 < z.re} := by
    refine DifferentiableOn.analyticOnNhd (fun z hz ↦ (differentiableAt_finset_prod_complex
      (Finset.Icc (1 : ℕ) d) fun n hn ↦ ?_).differentiableWithinAt) (Complex.isOpen_re_gt (-1))
    have hre : 0 < (z + 1 + ((n : ℂ) - 1) * (b : ℂ) / 2).re := by
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        linarith
      rw [show z + 1 + ((n : ℂ) - 1) * (b : ℂ) / 2 =
          z + 1 + ((((n : ℝ) - 1) * b / 2 : ℝ) : ℂ) by push_cast; rfl]
      simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
      have hzre : -1 < z.re := hz
      nlinarith
    exact (((differentiableAt_Gamma_of_re_pos hre).comp z
      ((differentiableAt_id.add_const 1).add_const _)).const_mul _).div_const _
  exact (laguerreComplex_analytic_in_xi d hb).eqOn_of_preconnected_of_frequently_eq hR_ana
    (convex_halfSpace_re_gt (-1)).isPreconnected (by simp : (-1 : ℝ) < (0 : ℂ).re)
    (frequently_ofReal_gt_in_nhdsWithin 0 fun t ht ↦
      laguerreComplex_one_of_real d hb (by linarith)) hξ

private lemma ae_pairwise_ne_posOrthant (d : ℕ) :
    ∀ᵐ x ∂(volume.restrict (posOrthant d)), ∀ n m : Fin d, n ≠ m → x n ≠ x m := by
  refine ae_restrict_of_ae ?_
  have hnull : (volume : Measure (Fin d → ℝ))
      (⋃ n : Fin d, ⋃ m ∈ Finset.univ.erase n, {x : Fin d → ℝ | x n = x m}) = 0 := by
    refine measure_iUnion_null fun n ↦ (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr
      fun m hm ↦ ?_
    let K : (Fin d → ℝ) →ₗ[ℝ] ℝ :=
      (LinearMap.proj n : (Fin d → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj m : (Fin d → ℝ) →ₗ[ℝ] ℝ)
    rw [show {x : Fin d → ℝ | x n = x m} = (LinearMap.ker K : Set (Fin d → ℝ)) by
      ext x; simp [K, sub_eq_zero]]
    refine Measure.addHaar_submodule volume (LinearMap.ker K) fun htop ↦ ?_
    have hmem : Pi.single n (1 : ℝ) ∈ LinearMap.ker K := htop.symm ▸ Submodule.mem_top
    simp [K, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hm)] at hmem
  rw [ae_iff]
  refine measure_mono_null (fun x hx ↦ ?_) hnull
  push Not at hx; obtain ⟨n, m, hnm, heq⟩ := hx
  exact mem_iUnion.mpr ⟨n, mem_iUnion₂.mpr ⟨m, Finset.mem_erase.mpr ⟨hnm.symm, Finset.mem_univ m⟩,
    heq⟩⟩

private lemma rpow_mul_abs_log_le_beta {u M a_lo b_hi w_re : ℝ} (hu : 0 < u) (hM : 1 ≤ M)
    (huM : u ≤ M) (ha : 0 < a_lo) (hw1 : a_lo ≤ w_re) (hw2 : w_re ≤ b_hi) :
    u ^ w_re * |Real.log u| ≤ max (a_lo * Real.exp 1)⁻¹ 1 * M ^ (b_hi + 1) := by
  have hMb : 1 ≤ M ^ (b_hi + 1) :=
    Real.one_le_rpow hM (by linarith [lt_of_lt_of_le ha (hw1.trans hw2)])
  have hmax_nn : 0 ≤ max (a_lo * Real.exp 1)⁻¹ 1 := le_trans zero_le_one (le_max_right _ _)
  rcases le_or_gt u 1 with hu1 | hu1
  · rw [abs_of_nonpos (Real.log_nonpos hu.le hu1)]
    have hexp := Real.add_one_le_exp (a_lo * (-Real.log u) - 1)
    rw [Real.exp_sub, show a_lo * (-Real.log u) = Real.log u * (-a_lo) by ring,
      ← Real.rpow_def_of_pos hu] at hexp
    have hlog : a_lo * (-Real.log u) ≤ u ^ (-a_lo) / Real.exp 1 := by linarith
    have hbound1 : u ^ a_lo * (-Real.log u) ≤ (a_lo * Real.exp 1)⁻¹ := by
      have hmul := mul_le_mul_of_nonneg_left hlog (Real.rpow_pos_of_pos hu a_lo).le
      rw [← mul_assoc, mul_comm (u ^ a_lo) a_lo, mul_assoc, mul_div_assoc', ← Real.rpow_add hu,
        add_neg_cancel, Real.rpow_zero, one_div] at hmul
      calc u ^ a_lo * (-Real.log u) = a_lo⁻¹ * (a_lo * (u ^ a_lo * (-Real.log u))) := by
            field_simp [ha.ne']
        _ ≤ a_lo⁻¹ * (Real.exp 1)⁻¹ := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ha.le)
        _ = (a_lo * Real.exp 1)⁻¹ := by rw [mul_inv, mul_comm]
    have hw_le := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hu hu1 hw1)
      (neg_nonneg.mpr (Real.log_nonpos hu.le hu1))
    calc u ^ w_re * (-Real.log u) ≤ (a_lo * Real.exp 1)⁻¹ * 1 := by
          rw [mul_one]; exact hw_le.trans hbound1
      _ ≤ max (a_lo * Real.exp 1)⁻¹ 1 * M ^ (b_hi + 1) :=
          mul_le_mul (le_max_left _ _) hMb zero_le_one hmax_nn
  · rw [abs_of_nonneg (Real.log_nonneg hu1.le)]
    calc u ^ w_re * Real.log u ≤ u ^ w_re * u :=
        mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hu])
          (Real.rpow_pos_of_pos hu w_re).le
      _ = u ^ (w_re + 1) := by rw [← Real.rpow_add_one hu.ne']
      _ ≤ M ^ (b_hi + 1) := (Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)).trans
          (Real.rpow_le_rpow hu.le huM (by linarith [lt_of_lt_of_le ha (hw1.trans hw2)]))
      _ ≤ max (a_lo * Real.exp 1)⁻¹ 1 * M ^ (b_hi + 1) :=
          le_mul_of_one_le_left (Real.rpow_nonneg (by linarith) _) (le_max_right _ _)

private lemma rpow_le_majorant_beta {u M b_hi w_re : ℝ} (hu : 0 ≤ u) (hM : 1 ≤ M) (huM : u ≤ M)
    (hw1 : 0 < w_re) (hw2 : w_re ≤ b_hi) :
    u ^ w_re ≤ M ^ (b_hi + 1) := by
  have hb1 : 0 ≤ b_hi + 1 := by linarith
  rcases le_or_gt u 1 with hu1 | hu1
  · exact (Real.rpow_le_one hu hu1 hw1.le).trans (Real.one_le_rpow hM hb1)
  · exact (Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)).trans
      (Real.rpow_le_rpow hu huM hb1)

private lemma laguerreComplex_analytic_in_beta (d : ℕ) {ξ : ℂ} (hξ : -1 < ξ.re) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦
      ∫ x in posOrthant d, laguerreComplexIntegrand d 1 w ξ x)
      {w : ℂ | 0 < w.re} := by
  refine DifferentiableOn.analyticOnNhd ?_ (Complex.isOpen_re_gt 0)
  intro w₀ hw₀
  refine DifferentiableAt.differentiableWithinAt ?_
  have hw₀_re : 0 < w₀.re := hw₀
  let r : ℝ := w₀.re / 3
  have hr : 0 < r := by dsimp [r]; linarith
  let a_lo : ℝ := 2 * w₀.re / 3
  have ha_lo : 0 < a_lo := by dsimp [a_lo]; linarith
  let b_hi : ℝ := 4 * w₀.re / 3
  let p : ℝ := ((d - 1 : ℕ) : ℝ) * (b_hi + 1)
  have hp : 0 ≤ p := by dsimp [p, b_hi]; positivity
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ ξ.re * (1 + t) ^ p
  have hφ_int : IntegrableOn φ (Set.Ioi 0) := by
    simpa [φ, neg_mul] using integrableOn_exp_neg_mul_rpow_mul_one_add one_pos hξ hp
  let S : Finset (Σ _ : Fin d, Fin d) := Finset.univ.sigma (fun n : Fin d ↦ Finset.Ioi n)
  let bound : (Fin d → ℝ) → ℝ := fun x ↦
    (S.card : ℝ) * max (a_lo * Real.exp 1)⁻¹ 1 * ∏ k : Fin d, φ (x k)
  have hbound_int : Integrable bound (volume.restrict (posOrthant d)) := by
    rw [volume_restrict_posOrthant]; exact (Integrable.fintype_prod fun _ ↦ hφ_int).const_mul _
  let F' : ℂ → (Fin d → ℝ) → ℂ := fun w x ↦
    (∑ q ∈ S, Complex.log ((|x q.1 - x q.2| : ℝ) : ℂ)) * laguerreComplexIntegrand d 1 w ξ x
  have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (posOrthant d)) :=
    ((Finset.measurable_sum _ fun q _ ↦ Complex.measurable_log.comp
      (Complex.continuous_ofReal.measurable.comp (continuous_abs.measurable.comp
        ((measurable_pi_apply q.1 : Measurable fun x : Fin d → ℝ ↦ x q.1).sub
          (measurable_pi_apply q.2))))).mul
      (measurable_laguerreComplexIntegrand d 1 w₀ ξ)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict (posOrthant d)),
      ∀ w ∈ Metric.ball w₀ r, ‖F' w x‖ ≤ bound x := by
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant d), ae_pairwise_ne_posOrthant d]
      with x hx hne w hw
    have hxpos : ∀ n : Fin d, 0 < x n := fun n ↦ hx n (mem_univ n)
    have hre_sub : |w.re - w₀.re| < r :=
      (Complex.abs_re_le_norm (w -
        w₀)).trans_lt (by simpa [dist_eq_norm] using Metric.mem_ball.mp hw)
    have hw1 : a_lo ≤ w.re := by rw [abs_lt] at hre_sub; dsimp [a_lo, r] at *; linarith
    have hw2 : w.re ≤ b_hi := by rw [abs_lt] at hre_sub; dsimp [b_hi, r] at *; linarith
    have hw_pos : 0 < w.re := lt_of_lt_of_le ha_lo hw1
    have hmax_nn : 0 ≤ max (a_lo * Real.exp 1)⁻¹ 1 := le_trans zero_le_one (le_max_right _ _)
    have hnorm_sum : ‖F' w x‖ ≤
        ∑ q ∈ S, ‖Complex.log ((|x q.1 - x q.2| : ℝ) : ℂ)‖ *
          ‖laguerreComplexIntegrand d 1 w ξ x‖ := by
      dsimp only [F']; rw [norm_mul, ← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (norm_sum_le _ _) (norm_nonneg _)
    have hterm : ∀ q ∈ S,
        ‖Complex.log ((|x q.1 - x q.2| : ℝ) : ℂ)‖ *
            ‖laguerreComplexIntegrand d 1 w ξ x‖ ≤
          max (a_lo * Real.exp 1)⁻¹ 1 * ∏ k : Fin d, φ (x k) := fun q hq ↦ by
      have hu_pos : 0 < |x q.1 - x q.2| := by
        have hq_ne : q.1 ≠ q.2 := (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hq).2).ne
        exact abs_pos.mpr (sub_ne_zero.mpr (hne q.1 q.2 hq_ne))
      rw [norm_laguerreComplexIntegrand_eq d 1 hw_pos hx, laguerreRealIntegrand,
        ← Complex.ofReal_log hu_pos.le, Complex.norm_real, Real.norm_eq_abs]
      simp only [neg_mul, one_mul]
      have hV_sigma : (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, |x n - x m| ^ w.re) =
          ∏ q' ∈ S, |x q'.1 - x q'.2| ^ w.re := by
        dsimp [S]; rw [Finset.prod_sigma']
      have hM_sigma : (∏ k : Fin d, (1 + x k) ^ p) =
          ∏ q' ∈ S, ((1 + x q'.1) * (1 + x q'.2)) ^ (b_hi + 1) := by
        have h1 : (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((1 + x n) * (1 + x m)) ^ (b_hi + 1)) =
            ∏ k : Fin d, (1 + x k) ^ p := by
          have hfac : ∀ n m : Fin d, ((1 + x n) * (1 + x m)) ^ (b_hi + 1) =
              (1 + x n) ^ (b_hi + 1) * (1 + x m) ^ (b_hi + 1) := fun n m ↦
            Real.mul_rpow (by linarith [hxpos n]) (by linarith [hxpos m])
          simp_rw [hfac, prod_Ioi_mul_eq_prod_pow (fun n ↦ (1 + x n) ^ (b_hi + 1))]
          refine Finset.prod_congr rfl fun k _ ↦ ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith [hxpos k]), mul_comm (b_hi + 1)]
        exact h1.symm.trans (Finset.prod_sigma' Finset.univ (fun n : Fin d ↦ Finset.Ioi n)
          (fun n m ↦ ((1 + x n) * (1 + x m)) ^ (b_hi + 1)))
      rw [hV_sigma, ← mul_assoc, ← Finset.mul_prod_erase S _ hq, ← mul_assoc]
      have hq_le :
          |Real.log (|x q.1 - x q.2|)| * |x q.1 - x q.2| ^ w.re ≤
            max (a_lo * Real.exp 1)⁻¹ 1 * ((1 + x q.1) * (1 + x q.2)) ^ (b_hi + 1) := by
        rw [mul_comm]
        have hM1 : 1 ≤ (1 + x q.1) * (1 + x q.2) := by
          have := hxpos q.1; have := hxpos q.2; nlinarith
        exact rpow_mul_abs_log_le_beta hu_pos hM1
          (abs_sub_le_one_add_mul (hxpos q.1) (hxpos q.2)) ha_lo hw1 hw2
      have hrest_le :
          (∏ q' ∈ S.erase q, |x q'.1 - x q'.2| ^ w.re) ≤
            ∏ q' ∈ S.erase q, ((1 + x q'.1) * (1 + x q'.2)) ^ (b_hi + 1) := by
        refine Finset.prod_le_prod₀ (fun q' _ ↦ Real.rpow_nonneg (abs_nonneg _) _) fun q' _ ↦ ?_
        have hM1 : 1 ≤ (1 + x q'.1) * (1 + x q'.2) := by
          have := hxpos q'.1; have := hxpos q'.2; nlinarith
        exact rpow_le_majorant_beta (abs_nonneg _) hM1
          (abs_sub_le_one_add_mul (hxpos q'.1) (hxpos q'.2)) hw_pos hw2
      have hV_le :
          |Real.log (|x q.1 - x q.2|)| * |x q.1 - x q.2| ^ w.re *
              (∏ q' ∈ S.erase q, |x q'.1 - x q'.2| ^ w.re) ≤
            max (a_lo * Real.exp 1)⁻¹ 1 * (∏ k : Fin d, (1 + x k) ^ p) := by
        rw [hM_sigma, ← Finset.mul_prod_erase S
          (fun q' ↦ ((1 + x q'.1) * (1 + x q'.2)) ^ (b_hi + 1)) hq, ← mul_assoc]
        have hM_nn : 0 ≤ ((1 + x q.1) * (1 + x q.2)) ^ (b_hi + 1) := by
          have := hxpos q.1; have := hxpos q.2
          exact Real.rpow_nonneg (by positivity) _
        exact mul_le_mul hq_le hrest_le
          (Finset.prod_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (mul_nonneg hmax_nn hM_nn)
      have hprod_φ : (∏ k : Fin d, φ (x k)) =
          (∏ k : Fin d, (1 + x k) ^ p) * ∏ k : Fin d, Real.exp (-x k) * x k ^ ξ.re := by
        dsimp only [φ]; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ ↦ by ring
      rw [hprod_φ, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hV_le (Finset.prod_nonneg fun k _ ↦
        mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hxpos k).le _))
    exact hnorm_sum.trans ((Finset.sum_le_sum fun q hq ↦ hterm q hq).trans_eq
      (by simp [bound, Finset.sum_const, nsmul_eq_mul, mul_assoc]))
  have hdiff : ∀ᵐ x ∂(volume.restrict (posOrthant d)), ∀ w ∈ Metric.ball w₀ r,
      HasDerivAt (fun z : ℂ ↦ laguerreComplexIntegrand d 1 z ξ x) (F' w x) w := by
    filter_upwards [ae_restrict_mem (measurableSet_posOrthant d), ae_pairwise_ne_posOrthant d]
      with x _ hne w _
    have hfac : ∀ q ∈ S,
        HasDerivAt (fun z : ℂ ↦ ((|x q.1 - x q.2| : ℝ) : ℂ) ^ z)
          (Complex.log ((|x q.1 - x q.2| : ℝ) : ℂ) * ((|x q.1 - x q.2| : ℝ) : ℂ) ^ w) w :=
      fun q hq ↦ by
        have hc : ((|x q.1 - x q.2| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (abs_pos.mpr
          (sub_ne_zero.mpr (hne q.1 q.2 (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hq).2).ne))).ne'
        exact ((Complex.hasStrictDerivAt_const_cpow (y := w) (.inl hc)).hasDerivAt).congr_deriv
          (by ring)
    have hprod := hasDerivAt_finset_prod_complex S
      (fun q ↦ Complex.log ((|x q.1 - x q.2| : ℝ) : ℂ)) hfac
    have hsigma : (fun z : ℂ ↦ ∏ q ∈ S, ((|x q.1 - x q.2| : ℝ) : ℂ) ^ z) =
        fun z : ℂ ↦ ∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((|x n - x m| : ℝ) : ℂ) ^ z := by
      ext z
      exact (Finset.prod_sigma' (Finset.univ : Finset (Fin d))
        (fun n : Fin d ↦ Finset.Ioi n) (fun n m ↦ ((|x n - x m| : ℝ) : ℂ) ^ z)).symm
    rw [hsigma] at hprod
    refine (hprod.mul_const (∏ n : Fin d, Complex.exp (-(1 : ℂ) * (x n : ℂ)) * ((x n : ℂ) ^ ξ))
      ).congr_deriv ?_
    dsimp only [F', laguerreComplexIntegrand, S]
    rw [Complex.ofReal_one, Finset.prod_sigma', mul_assoc]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ hr)
    (Filter.Eventually.of_forall fun w ↦
      (measurable_laguerreComplexIntegrand d 1 w ξ).aestronglyMeasurable)
    (integrableOn_laguerreSelberg d one_pos hw₀_re hξ)
    hF'_meas hbound hbound_int hdiff).2.differentiableAt

private lemma laguerreSelberg_one (d : ℕ) {βtilde ξ : ℂ} (hβ : 0 < βtilde.re)
    (hξ : -1 < ξ.re) :
    ∫ x in posOrthant d, laguerreComplexIntegrand d 1 βtilde ξ x =
      ∏ n ∈ Finset.Icc (1 : ℕ) d,
        Complex.Gamma (1 + (n : ℂ) * βtilde / 2) *
          Complex.Gamma (ξ + 1 + ((n : ℂ) - 1) * βtilde / 2) /
          Complex.Gamma (1 + βtilde / 2) := by
  let L : ℂ → ℂ := fun w ↦ ∫ x in posOrthant d, laguerreComplexIntegrand d 1 w ξ x
  let R : ℂ → ℂ := fun w ↦ ∏ n ∈ Finset.Icc (1 : ℕ) d,
    Complex.Gamma (1 + (n : ℂ) * w / 2) *
      Complex.Gamma (ξ + 1 + ((n : ℂ) - 1) * w / 2) / Complex.Gamma (1 + w / 2)
  have hR_ana : AnalyticOnNhd ℂ R {w : ℂ | 0 < w.re} := by
    refine DifferentiableOn.analyticOnNhd (fun w hw ↦ (differentiableAt_finset_prod_complex
      (Finset.Icc (1 : ℕ) d) fun n hn ↦ ?_).differentiableWithinAt) (Complex.isOpen_re_gt 0)
    have hw_re : 0 < w.re := hw
    have hre1 : 0 < (1 + (n : ℂ) * w / 2).re := by
      rw [show (1 : ℂ) + (n : ℂ) * w / 2 = 1 + ((n : ℝ) / 2 : ℝ) • w by
        simp [Complex.real_smul]; ring]
      simp only [Complex.add_re, Complex.one_re, Complex.smul_re, smul_eq_mul]
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hre2 : 0 < (ξ + 1 + ((n : ℂ) - 1) * w / 2).re := by
      have hn_ge : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast (Finset.mem_Icc.mp hn).1
        linarith
      rw [show ξ + 1 + ((n : ℂ) - 1) * w / 2 = ξ + 1 + (((n : ℝ) - 1) / 2 : ℝ) • w by
        simp [Complex.real_smul]; ring]
      simp only [Complex.add_re, Complex.one_re, Complex.smul_re, smul_eq_mul]
      nlinarith
    have hre3 : 0 < (1 + w / 2).re := by
      simp only [Complex.add_re, Complex.one_re, Complex.div_ofNat]; linarith
    have hgam1 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 + (n : ℂ) * z / 2)) w :=
      (differentiableAt_Gamma_of_re_pos hre1).comp w
        ((((differentiableAt_id (𝕜 := ℂ)).const_mul (n : ℂ)).div_const (2 : ℂ)).const_add 1)
    have hgam2 : DifferentiableAt ℂ
        (fun z : ℂ ↦ Complex.Gamma (ξ + 1 + ((n : ℂ) - 1) * z / 2)) w :=
      (differentiableAt_Gamma_of_re_pos hre2).comp w
        ((((differentiableAt_id (𝕜 := ℂ)).const_mul ((n : ℂ) - 1)).div_const
          (2 : ℂ)).const_add (ξ + 1))
    have hgam3 : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 + z / 2)) w :=
      (differentiableAt_Gamma_of_re_pos hre3).comp w
        (((differentiableAt_id (𝕜 := ℂ)).div_const (2 : ℂ)).const_add 1)
    exact (hgam1.mul hgam2).div hgam3 (Complex.Gamma_ne_zero_of_re_pos hre3)
  exact (laguerreComplex_analytic_in_beta d hξ).eqOn_of_preconnected_of_frequently_eq hR_ana
    (convex_halfSpace_re_gt 0).isPreconnected (by simp : (0 : ℝ) < (1 : ℂ).re)
    (frequently_ofReal_gt_in_nhdsWithin 1 fun t ht ↦
      laguerreSelberg_one_real_beta d (by linarith) hξ) hβ

/-- **Complex Laguerre--Selberg beta integral**: for `d : ℕ`, inverse-scale `γ₁ > 0`, and complex
parameters `0 < βtilde.re`, `-1 < ξ.re`, the multivariate Laguerre--Selberg integral over
$(0, \infty)^d$ equals the closed-form Gamma product. -/
theorem laguerreSelberg_beta_integral
    (d : ℕ) {γ₁ : ℝ} (hγ₁ : 0 < γ₁) {βtilde ξ : ℂ}
    (hβ : 0 < βtilde.re) (hξ : -1 < ξ.re) :
    ∫ x in Set.pi Set.univ (fun _ : Fin d ↦ Set.Ioi (0 : ℝ)),
      (∏ n : Fin d, ∏ m ∈ Finset.Ioi n, ((|x n - x m| : ℝ) : ℂ) ^ βtilde) *
        ∏ n : Fin d, Complex.exp (-(γ₁ : ℂ) * (x n : ℂ)) * ((x n : ℂ) ^ ξ) =
      ∏ n ∈ Finset.Icc (1 : ℕ) d,
        Complex.Gamma (1 + (n : ℂ) * βtilde / 2) *
          Complex.Gamma (ξ + 1 + ((n : ℂ) - 1) * βtilde / 2) /
        ((γ₁ : ℂ) ^ (ξ + 1 + βtilde * ((d : ℂ) - 1) / 2) *
          Complex.Gamma (1 + βtilde / 2)) := by
  change ∫ x in posOrthant d, laguerreComplexIntegrand d γ₁ βtilde ξ x = _
  rw [integral_laguerreComplex_scaling d hγ₁ βtilde ξ, laguerreSelberg_one d hβ hξ]
  have hsplit : ∀ n : ℕ,
      Complex.Gamma (1 + (n : ℂ) * βtilde / 2) *
          Complex.Gamma (ξ + 1 + ((n : ℂ) - 1) * βtilde / 2) /
        ((γ₁ : ℂ) ^ (ξ + 1 + βtilde * ((d : ℂ) - 1) / 2) *
          Complex.Gamma (1 + βtilde / 2)) =
        ((γ₁ : ℂ) ^ (ξ + 1 + βtilde * ((d : ℂ) - 1) / 2))⁻¹ *
          (Complex.Gamma (1 + (n : ℂ) * βtilde / 2) *
            Complex.Gamma (ξ + 1 + ((n : ℂ) - 1) * βtilde / 2) /
            Complex.Gamma (1 + βtilde / 2)) := fun n ↦ by ring
  symm
  simp_rw [hsplit, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
    Nat.add_sub_cancel, inv_pow, cpow_nat_mul_of_pos hγ₁]

end ProbabilityTheory
