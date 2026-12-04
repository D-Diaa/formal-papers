module

public import PaperLib.Analysis.Asymptotics.ErdelyiOscillatory.IteratedIBP
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Exact Leading Asymptotics for Erdélyi Oscillatory Integrals

This module establishes Erdélyi's (1956, Chapter II) exact leading high-frequency asymptotic
expansion for oscillatory integrals with half-integer algebraic endpoint singularities and smooth
left-vanishing cutoffs:
`∫ x in a..D, (D - x)^(K + 1/2) * χ(x) * exp (I * q * x) =`
`  Γ(K + 3/2) * χ(D) * exp (-I * (2K + 3)π/4) * exp (I * q * D) * q^(-(K + 3/2)) + O(q^(-(K + 2)))`
as `q → +∞` (`1 ≤ q`).

## Main declarations

* `Asymptotics.erdelyi_leading_asymptotic_half_integer`: explicit `O(q^(-(K + 2)))` leading
  asymptotic expansion for `C^(K+2)` cutoffs `χ` vanishing to order `K` at `a`.
* `Asymptotics.erdelyi_leading_asymptotic_half_integer_witness`: positive benchmark on `[0, 1]` for
  `K = 0` and `χ(x) = x`.
* `Asymptotics.not_erdelyi_leading_asymptotic_without_cutoff_vanishing`: sharpness counterexample
  (`χ(x) = 1` on `[0, 1]`, `K = 0`) showing why left-endpoint vanishing `χ(a) = 0` is essential for
  `O(q^(-(K + 2)))` decay around the right-endpoint asymptotic.
-/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ContDiff Topology

namespace Asymptotics

private lemma ae_Ioc_of_Ioo_lead {a b : ℝ} {P : ℝ → Prop}
    (hP : ∀ x ∈ Ioo a b, P x) : ∀ᵐ x ∂volume, x ∈ Ioc a b → P x := by
  have hne : ∀ᵐ x ∂volume, x ≠ b := ae_iff.mpr (by simp)
  filter_upwards [hne] with x hxb hx
  exact hP x ⟨hx.1, lt_of_le_of_ne hx.2 hxb⟩

private lemma continuous_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x : ℝ ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using continuous_const
  | @insert a s has ih =>
    simp_rw [Finset.sum_insert has]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma intervalIntegrable_finset_sum' {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ s, f i x) volume a b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert i s his ih =>
    simp_rw [Finset.sum_insert his]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Single-step integration by parts bound for `∫ x in a..D, u(x) * exp (I * q * x)` when `u`
is continuous on `[a, D]`, differentiable on `(a, D)` with integrable derivative `u'`, and
vanishes at the right endpoint `u D = 0`. -/
private lemma norm_integral_Icc_mul_cexp_le_of_right_zero
    {a D q : ℝ} (haD : a ≤ D) (hq : 0 < q) {u u' : ℝ → ℝ}
    (hu_cont : ContinuousOn u (Icc a D))
    (hu_deriv : ∀ x ∈ Ioo a D, HasDerivAt u (u' x) x)
    (huD : u D = 0)
    (hu'_int : IntervalIntegrable u' volume a D) :
    ‖∫ x in a..D, (u x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
      (|u a| + ∫ x in a..D, |u' x|) * q⁻¹ := by
  have hv_cont : ContinuousOn
      (fun t : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ)))
      (uIcc a D) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ))).continuousOn
  have hv'_int : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) volume a D :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).intervalIntegrable a D
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (Set.uIcc_of_le haD ▸ Complex.continuous_ofReal.comp_continuousOn hu_cont) hv_cont
    (fun x hx ↦ (hu_deriv x (by rwa [min_eq_left haD, max_eq_right haD] at hx)).ofReal_comp)
    (fun x _ ↦ hasDerivAt_cexp_div_I_mul q x hq.ne')
    (intervalIntegrable_ofReal hu'_int) hv'_int
  rw [huD, Complex.ofReal_zero, zero_mul, zero_sub] at hibp
  rw [hibp]
  have hbdry :
      ‖-((u a : ℂ) *
          (Complex.exp (Complex.I * (q : ℂ) * (a : ℂ)) / (Complex.I * (q : ℂ))))‖ =
        |u a| * q⁻¹ := by
    rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_div_I_mul q a hq]
  have htail :
      ‖∫ x in a..D,
          (u' x : ℂ) *
            (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) / (Complex.I * (q : ℂ)))‖ ≤
        (∫ x in a..D, |u' x|) * q⁻¹ := by
    have hpt : ∀ x ∈ Ioc a D,
        ‖(u' x : ℂ) *
            (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) / (Complex.I * (q : ℂ)))‖ ≤
          |u' x| * q⁻¹ := fun x _ ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_cexp_div_I_mul q x hq]
    calc
      ‖_‖ ≤ ∫ x in a..D, |u' x| * q⁻¹ :=
        intervalIntegral.norm_integral_le_of_norm_le haD (Eventually.of_forall hpt)
          (hu'_int.norm.mul_const q⁻¹)
      _ = (∫ x in a..D, |u' x|) * q⁻¹ := intervalIntegral.integral_mul_const _ _
  calc
    ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
    _ ≤ |u a| * q⁻¹ + (∫ x in a..D, |u' x|) * q⁻¹ := add_le_add hbdry.le htail
    _ = (|u a| + ∫ x in a..D, |u' x|) * q⁻¹ := by ring

/-- Left-differentiable function vanishing identically on `[D, ∞)` has derivative `0` at `D`. -/
private lemma hasDerivAt_zero_of_eq_zero_of_Ioi
    {f g : ℝ → ℝ} {D : ℝ}
    (hf_cont : ContinuousAt f D)
    (hfD : f D = 0)
    (hf_gt : ∀ x : ℝ, D < x → f x = 0)
    (hg_deriv : ∀ x : ℝ, x < D → HasDerivAt f (g x) x)
    (hg_cont : ContinuousAt g D)
    (hgD : g D = 0) :
    HasDerivAt f 0 D := by
  rw [hasDerivAt_iff_tendsto_slope_zero, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hg_lim : Tendsto g (𝓝 D) (𝓝 0) := hgD ▸ hg_cont.tendsto
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hg_lim ε hε
  refine ⟨δ, hδ_pos, fun {t} ht_ne ht_dist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at ht_dist
  rcases lt_or_gt_of_ne ht_ne with ht_neg | ht_pos
  · have hlt : D + t < D := by linarith
    have hf_contOn : ContinuousOn f (Icc (D + t) D) := by
      intro y hy
      rcases eq_or_lt_of_le hy.2 with rfl | hyD
      · exact hf_cont.continuousWithinAt
      · exact (hg_deriv y hyD).continuousAt.continuousWithinAt
    have hf_diffOn : ∀ y ∈ Ioo (D + t) D, HasDerivAt f (g y) y := fun y hy ↦
      hg_deriv y hy.2
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f g hlt hf_contOn hf_diffOn
    have hc_dist : dist c D < δ := by
      rw [Real.dist_eq, abs_lt]
      have h1 : -δ < t := (abs_lt.mp ht_dist).1
      exact ⟨by linarith [hc.1], by linarith [hc.2]⟩
    have hgc : dist (g c) 0 < ε := hδ hc_dist
    rw [Real.dist_eq, sub_zero] at hgc
    have hslope_eq : t⁻¹ • (f (D + t) - f D) = g c := by
      rw [hslope, smul_eq_mul]
      have ht0 : t ≠ 0 := ht_ne
      field_simp [ht0]
      ring
    rwa [Real.dist_eq, hslope_eq, sub_zero]
  · have hgt : D < D + t := by linarith
    rw [hf_gt (D + t) hgt, hfD, sub_zero, smul_zero, dist_self]
    exact hε

private def fallingRpow (r : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => fallingRpow r n * (r - n)

private lemma fallingRpow_succ_left (r : ℝ) (n : ℕ) :
    fallingRpow (r + 1) (n + 1) = (r + 1) * fallingRpow r n := by
  induction n with
  | zero =>
    simp [fallingRpow]
  | succ n ih =>
    rw [fallingRpow, ih, fallingRpow]
    push_cast
    ring

private lemma fallingRpow_half_eq_gamma (K : ℕ) :
    fallingRpow ((K : ℝ) + 1 / 2) (K + 1) * √Real.pi = Real.Gamma ((K : ℝ) + 3 / 2) := by
  induction K with
  | zero =>
    simp only [CharP.cast_eq_zero, zero_add, fallingRpow, sub_zero, one_mul]
    rw [show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  | succ K ih =>
    have h1 :
        fallingRpow (((K + 1 : ℕ) : ℝ) + 1 / 2) (K + 2) =
          ((K : ℝ) + 3 / 2) * fallingRpow ((K : ℝ) + 1 / 2) (K + 1) := by
      rw [show (((K + 1 : ℕ) : ℝ) + 1 / 2) = ((K : ℝ) + 1 / 2) + 1 by push_cast; ring,
        fallingRpow_succ_left, show ((K : ℝ) + 1 / 2) + 1 = (K : ℝ) + 3 / 2 by ring]
    rw [h1, mul_assoc, ih,
      show (((K + 1 : ℕ) : ℝ) + 3 / 2) = ((K : ℝ) + 3 / 2) + 1 by push_cast; ring,
      Real.Gamma_add_one (by positivity)]

private lemma hasDerivAt_sub_rpow_const {D s x : ℝ} (hxD : x < D) :
    HasDerivAt (fun y : ℝ ↦ (D - y) ^ s) (-s * (D - x) ^ (s - 1)) x := by
  have h1 : HasDerivAt (fun y : ℝ ↦ D - y) (-1) x := (hasDerivAt_id x).const_sub D
  have h2 := (Real.hasDerivAt_rpow_const (x := D - x) (p := s)
    (Or.inl (sub_pos.mpr hxD).ne')).comp x h1
  exact h2.congr_deriv (by ring)

private lemma iteratedDeriv_sub_rpow_const (n : ℕ) (r D x : ℝ) (hxD : x < D) :
    iteratedDeriv n (fun y : ℝ ↦ (D - y) ^ r) x =
      (-1 : ℝ) ^ n * fallingRpow r n * (D - x) ^ (r - n) := by
  revert x hxD
  induction n with
  | zero =>
    intro x _
    simp [fallingRpow]
  | succ n ih =>
    intro x hxD
    have heq :
        EqOn (iteratedDeriv n (fun y : ℝ ↦ (D - y) ^ r))
          (fun y : ℝ ↦ (-1 : ℝ) ^ n * fallingRpow r n * (D - y) ^ (r - n)) (Iio D) :=
      fun y hy ↦ ih y hy
    have hderiv_g :
        HasDerivAt (fun y : ℝ ↦ (-1 : ℝ) ^ n * fallingRpow r n * (D - y) ^ (r - n))
          ((-1 : ℝ) ^ n * fallingRpow r n * (-(r - n) * (D - x) ^ (r - n - 1))) x :=
      (hasDerivAt_sub_rpow_const hxD).const_mul _
    have hderiv_f :
        HasDerivAt (iteratedDeriv n (fun y : ℝ ↦ (D - y) ^ r))
          ((-1 : ℝ) ^ n * fallingRpow r n * (-(r - n) * (D - x) ^ (r - n - 1))) x :=
      hderiv_g.congr_of_eventuallyEq
        (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio D, isOpen_Iio.mem_nhds hxD, heq⟩)
    rw [iteratedDeriv_succ, hderiv_f.deriv, fallingRpow, pow_succ]
    have hexp : r - ((n + 1 : ℕ) : ℝ) = r - (n : ℝ) - 1 := by push_cast; ring
    rw [hexp]
    ring

private lemma contDiffAt_sub_rpow_const (n : ℕ∞) (r D : ℝ) {x : ℝ} (hxD : x < D) :
    ContDiffAt ℝ n (fun y : ℝ ↦ (D - y) ^ r) x :=
  ((contDiff_const.sub contDiff_id).contDiffAt (x := x)).rpow_const_of_ne
    (sub_pos.mpr hxD).ne'

private lemma sub_rpow_half_eq_zero_of_le (m : ℕ) {D x : ℝ} (hDx : D ≤ x) :
    (D - x) ^ ((m : ℝ) + 1 / 2) = 0 := by
  rcases eq_or_lt_of_le hDx with rfl | hlt
  · rw [sub_self, Real.zero_rpow (by positivity)]
  · rw [Real.rpow_def_of_neg (sub_neg.mpr hlt),
      show ((m : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + (m : ℝ) * Real.pi by ring,
      Real.cos_add_nat_mul_pi, Real.cos_pi_div_two]
    simp

private def leibnizHalfTerm (K : ℕ) (D : ℝ) (χ : ℝ → ℝ) (n i : ℕ) (x : ℝ) : ℝ :=
  (n.choose i : ℝ) *
    ((-1 : ℝ) ^ i * fallingRpow ((K : ℝ) + 1 / 2) i * (D - x) ^ ((K : ℝ) + 1 / 2 - i)) *
    iteratedDeriv (n - i) χ x

private lemma leibnizHalfTerm_eq_zero_of_le
    (K : ℕ) {D x : ℝ} (hDx : D ≤ x) (χ : ℝ → ℝ) (n i : ℕ) (hi : i ≤ K) :
    leibnizHalfTerm K D χ n i x = 0 := by
  dsimp [leibnizHalfTerm]
  have hexp : (K : ℝ) + 1 / 2 - (i : ℝ) = ((K - i : ℕ) : ℝ) + 1 / 2 := by
    rw [Nat.cast_sub hi]
    ring
  rw [hexp, sub_rpow_half_eq_zero_of_le (K - i) hDx]
  ring

private lemma continuous_leibnizHalfTerm
    (K : ℕ) (D : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (K + 2) χ)
    (n i : ℕ) (hn : n ≤ K + 2) (hi : i ≤ K) :
    Continuous (leibnizHalfTerm K D χ n i) := by
  have hexp : (fun x : ℝ ↦ (D - x) ^ ((K : ℝ) + 1 / 2 - (i : ℝ))) =
      fun x : ℝ ↦ (D - x) ^ (((K - i : ℕ) : ℝ) + 1 / 2) := by
    ext x
    rw [Nat.cast_sub hi]
    ring_nf
  have hpow : Continuous (fun x : ℝ ↦ (D - x) ^ ((K : ℝ) + 1 / 2 - (i : ℝ))) := by
    rw [hexp]
    exact (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by positivity)
  have hderiv_cont : Continuous (iteratedDeriv (n - i) χ) :=
    hχ.continuous_iteratedDeriv (n - i) (by exact_mod_cast (by omega : n - i ≤ K + 2))
  exact (continuous_const.mul (continuous_const.mul hpow)).mul hderiv_cont

private lemma iteratedDeriv_mul_sub_rpow_eq
    (K : ℕ) (D : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (K + 2) χ)
    (n : ℕ) (hn : n ≤ K + 2) {x : ℝ} (hxD : x < D) :
    iteratedDeriv n (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y) x =
      ∑ i ∈ Finset.range (n + 1), leibnizHalfTerm K D χ n i x := by
  have hf : ContDiffAt ℝ n (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2)) x :=
    contDiffAt_sub_rpow_const n ((K : ℝ) + 1 / 2) D hxD
  have hg : ContDiffAt ℝ n χ x := hχ.contDiffAt.of_le (by exact_mod_cast hn)
  change iteratedDeriv n ((fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2)) * χ) x = _
  rw [iteratedDeriv_mul hf hg]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_sub_rpow_const i ((K : ℝ) + 1 / 2) D x hxD]
  rfl

private lemma hasDerivAt_iteratedDeriv_mul_sub_rpow
    (K : ℕ) (D : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (K + 2) χ)
    (j : ℕ) (hj : j ≤ K) {x : ℝ} (hxD : x < D) :
    HasDerivAt (iteratedDeriv j (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y))
      (iteratedDeriv (j + 1) (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y) x) x := by
  have hpow_on : ContDiffOn ℝ (K + 2) (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2)) (Iio D) :=
    (contDiff_const.sub contDiff_id).contDiffOn.rpow_const_of_ne
      fun y hy ↦ (sub_pos.mpr hy).ne'
  have hφ_on : ContDiffOn ℝ (K + 2) (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y) (Iio D) :=
    hpow_on.mul hχ.contDiffOn
  have hdiff_within :
      DifferentiableWithinAt ℝ
        (iteratedDerivWithin j (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y) (Iio D))
        (Iio D) x :=
    (hφ_on.differentiableOn_iteratedDerivWithin
      (by exact_mod_cast (by omega : j < K + 2)) isOpen_Iio.uniqueDiffOn) x hxD
  have hdiff_at :
      DifferentiableAt ℝ
        (iteratedDerivWithin j (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y) (Iio D)) x :=
    hdiff_within.differentiableAt (isOpen_Iio.mem_nhds hxD)
  have heq_on :
      EqOn
        (iteratedDerivWithin j (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y) (Iio D))
        (iteratedDeriv j (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y)) (Iio D) := by
    intro y hy
    have hcd_j : ContDiffAt ℝ j (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y) y :=
      ((hφ_on y hy).contDiffAt (isOpen_Iio.mem_nhds hy)).of_le
        (by exact_mod_cast (by omega : j ≤ K + 2))
    exact iteratedDerivWithin_eq_iteratedDeriv (isOpen_Iio : IsOpen (Iio D)).uniqueDiffOn hcd_j hy
  have hdiff_φ :
      DifferentiableAt ℝ
        (iteratedDeriv j (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y)) x :=
    hdiff_at.congr_of_eventuallyEq
      (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio D, isOpen_Iio.mem_nhds hxD, heq_on⟩).symm
  rw [iteratedDeriv_succ]
  exact hdiff_φ.hasDerivAt

private lemma iteratedDeriv_mul_sub_rpow_props
    (K : ℕ) (D : ℝ) {χ : ℝ → ℝ} (hχ : ContDiff ℝ (K + 2) χ) :
    ∀ j ≤ K,
      (∀ x < D,
        iteratedDeriv j (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y) x =
          ∑ i ∈ Finset.range (j + 1), leibnizHalfTerm K D χ j i x) ∧
      (∀ x : ℝ, D ≤ x →
        iteratedDeriv j (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y) x = 0) ∧
      Continuous (iteratedDeriv j (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y)) := by
  let φ : ℝ → ℝ := fun y ↦ (D - y) ^ ((K : ℝ) + 1 / 2) * χ y
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨fun x _ ↦ ?_, fun x hDx ↦ ?_, ?_⟩
    · simp [leibnizHalfTerm, fallingRpow]
    · change (D - x) ^ ((K : ℝ) + 1 / 2) * χ x = 0
      rw [sub_rpow_half_eq_zero_of_le K hDx, zero_mul]
    · have hpow : Continuous (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2)) :=
        (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr (by positivity)
      change Continuous ((fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2)) * χ)
      exact hpow.mul hχ.continuous
  | succ j ih =>
    intro hjK
    obtain ⟨_, ih_ge, ih_cont⟩ := ih (Nat.le_of_succ_le hjK)
    let g : ℝ → ℝ := fun x ↦ ∑ i ∈ Finset.range (j + 2), leibnizHalfTerm K D χ (j + 1) i x
    have hg_cont : Continuous g :=
      continuous_finset_sum' _ _ fun i hi ↦
        continuous_leibnizHalfTerm K D hχ (j + 1) i (by omega) (by
          have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          omega)
    have hgD : g D = 0 := by
      dsimp [g]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      exact leibnizHalfTerm_eq_zero_of_le K le_rfl χ (j + 1) i (by
        have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        omega)
    have hlt_eq : ∀ x < D, iteratedDeriv (j + 1) φ x = g x := fun x hxD ↦
      iteratedDeriv_mul_sub_rpow_eq K D hχ (j + 1) (by omega) hxD
    have hderiv_lt : ∀ x < D, HasDerivAt (iteratedDeriv j φ) (g x) x := by
      intro x hxD
      have hd := hasDerivAt_iteratedDeriv_mul_sub_rpow K D hχ j (Nat.le_of_succ_le hjK) hxD
      rwa [hlt_eq x hxD] at hd
    have hgt_eq : ∀ x : ℝ, D < x → iteratedDeriv (j + 1) φ x = 0 := by
      intro x hDx
      have hd : HasDerivAt (iteratedDeriv j φ) 0 x :=
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_iff_exists_mem.mpr
            ⟨Ioi D, isOpen_Ioi.mem_nhds hDx, fun y hy ↦ ih_ge y hy.le⟩)
      rw [iteratedDeriv_succ, hd.deriv]
    have hderiv_D : HasDerivAt (iteratedDeriv j φ) 0 D :=
      hasDerivAt_zero_of_eq_zero_of_Ioi ih_cont.continuousAt (ih_ge D le_rfl)
        (fun y hy ↦ ih_ge y hy.le) hderiv_lt hg_cont.continuousAt hgD
    have hD_eq : iteratedDeriv (j + 1) φ D = 0 := by
      rw [iteratedDeriv_succ, hderiv_D.deriv]
    have hge_eq : ∀ x : ℝ, D ≤ x → iteratedDeriv (j + 1) φ x = 0 := by
      intro x hDx
      rcases eq_or_lt_of_le hDx with rfl | hlt
      · exact hD_eq
      · exact hgt_eq x hlt
    have hcont : Continuous (iteratedDeriv (j + 1) φ) := by
      rw [continuous_iff_continuousAt]
      intro x
      rcases lt_trichotomy D x with hDx | rfl | hxD
      · exact continuousAt_const.congr
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi D, isOpen_Ioi.mem_nhds hDx, hgt_eq⟩).symm
      · rw [Metric.continuousAt_iff, hD_eq]
        intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ :=
          Metric.continuousAt_iff.mp (hg_cont.continuousAt (x := D)) ε hε
        rw [hgD] at hδ
        refine ⟨δ, hδ_pos, fun {y} hy ↦ ?_⟩
        rcases lt_or_ge y D with hyD | hDy
        · rw [hlt_eq y hyD]
          exact hδ hy
        · rw [hge_eq y hDy, dist_self]
          exact hε
      · exact hg_cont.continuousAt.congr
          (Filter.eventuallyEq_iff_exists_mem.mpr ⟨Iio D, isOpen_Iio.mem_nhds hxD, hlt_eq⟩).symm
    exact ⟨hlt_eq, hge_eq, hcont⟩

private lemma cexp_neg_I_pi_div_two :
    Complex.exp (-Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
  rw [show -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.cos_pi_div_two, Real.sin_neg,
    Real.sin_pi_div_two]
  simp

private lemma leading_phase_eq (K : ℕ) (D q : ℝ) (hq : 0 < q) :
    (-(1 / (Complex.I * (q : ℂ)))) ^ (K + 1) *
        (((-1 : ℝ) ^ (K + 1) * fallingRpow ((K : ℝ) + 1 / 2) (K + 1) : ℝ) : ℂ) *
        (((√Real.pi : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) =
      ((Real.Gamma ((K : ℝ) + 3 / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((2 * (K : ℝ) + 3) * Real.pi / 4 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) *
        ((q ^ (-((K : ℝ) + 3 / 2)) : ℝ) : ℂ) := by
  have hI_inv : -(1 / (Complex.I * (q : ℂ))) =
      (-1 : ℂ) * (-Complex.I) * ((q⁻¹ : ℝ) : ℂ) := by
    rw [div_eq_mul_inv, mul_inv, Complex.inv_I]
    push_cast
    ring
  rw [hI_inv, mul_pow, mul_pow]
  have hneg1 : ((-1 : ℂ) ^ (K + 1)) * (((-1 : ℝ) ^ (K + 1) : ℝ) : ℂ) = 1 := by
    push_cast
    rw [← mul_pow]
    simp
  have hnegI : (-Complex.I) ^ (K + 1) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) =
      Complex.exp (-Complex.I * (((2 * (K : ℝ) + 3) * Real.pi / 4 : ℝ) : ℂ)) := by
    have hbase : (-Complex.I) ^ (K + 1) =
        Complex.exp (((-((K + 1 : ℕ) : ℝ) * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      rw [← cexp_neg_I_pi_div_two, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [hbase,
      show -Complex.I * ((Real.pi / 4 : ℝ) : ℂ) =
        (((-(Real.pi / 4) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      show -Complex.I * (((2 * (K : ℝ) + 3) * Real.pi / 4 : ℝ) : ℂ) =
        (((-((2 * (K : ℝ) + 3) * Real.pi / 4) : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hqpow : (((q⁻¹ : ℝ) : ℂ) ^ (K + 1)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) =
      ((q ^ (-((K : ℝ) + 3 / 2)) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Real.rpow_natCast q⁻¹ (K + 1),
      ← Real.rpow_neg_one q, ← Real.rpow_mul hq.le, ← Real.rpow_add hq]
    congr 2
    push_cast
    ring
  have hgamma :
      ((fallingRpow ((K : ℝ) + 1 / 2) (K + 1) : ℝ) : ℂ) * ((√Real.pi : ℝ) : ℂ) =
        ((Real.Gamma ((K : ℝ) + 3 / 2) : ℝ) : ℂ) := by
    exact_mod_cast fallingRpow_half_eq_gamma K
  rw [Complex.ofReal_mul]
  calc
    ((-1 : ℂ) ^ (K + 1) * (-Complex.I) ^ (K + 1) * ((q⁻¹ : ℝ) : ℂ) ^ (K + 1)) *
        ((((-1 : ℝ) ^ (K + 1) : ℝ) : ℂ) * ((fallingRpow ((K : ℝ) + 1 / 2) (K + 1) : ℝ) : ℂ)) *
        (((√Real.pi : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))
        = (((-1 : ℂ) ^ (K + 1)) * (((-1 : ℝ) ^ (K + 1) : ℝ) : ℂ)) *
            (((fallingRpow ((K : ℝ) + 1 / 2) (K + 1) : ℝ) : ℂ) * ((√Real.pi : ℝ) : ℂ)) *
            ((-Complex.I) ^ (K + 1) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ))) *
            Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) *
            ((((q⁻¹ : ℝ) : ℂ) ^ (K + 1)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) := by ring
    _ = 1 * ((Real.Gamma ((K : ℝ) + 3 / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((2 * (K : ℝ) + 3) * Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) *
          ((q ^ (-((K : ℝ) + 3 / 2)) : ℝ) : ℂ) := by
        rw [hneg1, hgamma, hnegI, hqpow]
    _ = _ := by ring

/-- **Erdélyi leading asymptotic formula for half-integer endpoint singularities**:
for `K : ℕ`, `a < D`, and `χ : ℝ → ℝ` of class `C^(K+2)` vanishing to order `K` at the left
endpoint `a` (`∀ j ≤ K, iteratedDeriv j χ a = 0`), there exists `C ≥ 0` such that for all
`1 ≤ q`:
`‖(∫ x in a..D, (((D - x) ^ ((K : ℝ) + 1 / 2) * χ x : ℝ) : ℂ) *`
`      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) -`
`    ((Real.Gamma ((K : ℝ) + 3 / 2) * χ D : ℝ) : ℂ) *`
`      Complex.exp (-Complex.I * (((2 * (K : ℝ) + 3) * Real.pi / 4 : ℝ) : ℂ)) *`
`      Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) *`
`      ((q ^ (-((K : ℝ) + 3 / 2)) : ℝ) : ℂ)‖ ≤`
`  C * q ^ (-((K : ℝ) + 2))`. -/
theorem erdelyi_leading_asymptotic_half_integer
    (K : ℕ) {a D : ℝ} (haD : a < D) {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ (K + 2) χ)
    (ha : ∀ j ≤ K, iteratedDeriv j χ a = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1 ≤ q →
      ‖(∫ x in a..D,
            (((D - x) ^ ((K : ℝ) + 1 / 2) * χ x : ℝ) : ℂ) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) -
          ((Real.Gamma ((K : ℝ) + 3 / 2) * χ D : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (((2 * (K : ℝ) + 3) * Real.pi / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) *
            ((q ^ (-((K : ℝ) + 3 / 2)) : ℝ) : ℂ)‖ ≤
        C * q ^ (-((K : ℝ) + 2)) := by
  let φ : ℝ → ℝ := fun x ↦ (D - x) ^ ((K : ℝ) + 1 / 2) * χ x
  have hφ_props := iteratedDeriv_mul_sub_rpow_props K D hχ
  have hcont : ∀ j ≤ K, ContinuousOn (iteratedDeriv j φ) (Icc a D) := fun j hj ↦
    (hφ_props j hj).2.2.continuousOn
  have hderiv : ∀ j ≤ K, ∀ x ∈ Ioo a D,
      HasDerivAt (iteratedDeriv j φ) (iteratedDeriv (j + 1) φ x) x := fun j hj _ hx ↦
    hasDerivAt_iteratedDeriv_mul_sub_rpow K D hχ j hj hx.2
  have ha_zero : ∀ j ≤ K, iteratedDeriv j φ a = 0 := by
    intro j hj
    rw [(hφ_props j hj).1 a haD]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp [leibnizHalfTerm]
    rw [ha (j - i) (by omega), mul_zero]
  have hD_zero : ∀ j ≤ K, iteratedDeriv j φ D = 0 := fun j hj ↦
    (hφ_props j hj).2.1 D le_rfl
  let cK : ℝ := (-1 : ℝ) ^ (K + 1) * fallingRpow ((K : ℝ) + 1 / 2) (K + 1)
  let R₁ : ℝ → ℝ := fun x ↦
    if x < D then (D - x) ^ (-(1 / 2 : ℝ)) * (χ x - χ D) else 0
  let R₂ : ℝ → ℝ := fun x ↦
    ∑ i ∈ Finset.range (K + 1), leibnizHalfTerm K D χ (K + 1) i x
  let R : ℝ → ℝ := fun x ↦ cK * R₁ x + R₂ x
  have hχ'_cont : Continuous (deriv χ) := by
    simpa [iteratedDeriv_one] using
      hχ.continuous_iteratedDeriv 1 (by exact_mod_cast (by omega : 1 ≤ K + 2))
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hχ'_cont.continuousOn : ContinuousOn (deriv χ) (Icc a D))
  have ha_mem : a ∈ Icc a D := ⟨le_rfl, haD.le⟩
  have hM₁_nonneg : 0 ≤ M₁ := le_trans (norm_nonneg _) (hM₁ a ha_mem)
  have hχ_diff : Differentiable ℝ χ := hχ.differentiable (by simp)
  have hmvt : ∀ x ∈ Icc a D, |χ x - χ D| ≤ M₁ * (D - x) := by
    intro x hx
    have hD_mem : D ∈ Icc a D := ⟨haD.le, le_rfl⟩
    have h := (convex_Icc a D).norm_image_sub_le_of_norm_deriv_le
      (fun y _ ↦ hχ_diff y)
      (fun y hy ↦ hM₁ y hy) hD_mem hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm x D,
      abs_of_nonneg (sub_nonneg.mpr hx.2)] at h
    exact h
  have hR₁_cont : ContinuousOn R₁ (Icc a D) := by
    intro x hx
    rcases eq_or_lt_of_le hx.2 with hxD | hxD
    · rw [hxD]
      change Tendsto R₁ (𝓝[Icc a D] D) (𝓝 (R₁ D))
      rw [show R₁ D = 0 by simp [R₁], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε
      let B : ℝ := M₁ + 1
      have hB : 0 < B := by positivity
      refine ⟨(ε / B) ^ 2, sq_pos_of_pos (div_pos hε hB), fun {y} hyIcc hy_dist ↦ ?_⟩
      rw [Real.dist_eq, sub_zero]
      rcases eq_or_lt_of_le hyIcc.2 with hyD | hyD
      · rw [hyD]
        simpa [R₁] using hε
      · have hDy : 0 < D - y := sub_pos.mpr hyD
        have hpow_eq : (D - y) ^ (-(1 / 2 : ℝ)) * (D - y) = (D - y) ^ (1 / 2 : ℝ) := by
          rw [← Real.rpow_add_one hDy.ne']
          ring_nf
        have hbound : |R₁ y| ≤ B * (D - y) ^ (1 / 2 : ℝ) := by
          dsimp [R₁]
          split_ifs with h
          swap
          · exact absurd hyD h
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hDy.le _)]
          calc
            (D - y) ^ (-(1 / 2 : ℝ)) * |χ y - χ D|
                ≤ (D - y) ^ (-(1 / 2 : ℝ)) * (M₁ * (D - y)) :=
              mul_le_mul_of_nonneg_left (hmvt y hyIcc) (Real.rpow_nonneg hDy.le _)
            _ = M₁ * ((D - y) ^ (-(1 / 2 : ℝ)) * (D - y)) := by ring
            _ = M₁ * (D - y) ^ (1 / 2 : ℝ) := by rw [hpow_eq]
            _ ≤ B * (D - y) ^ (1 / 2 : ℝ) := by
              gcongr
              linarith
        have hsqrt : (D - y) ^ (1 / 2 : ℝ) < ε / B := by
          rw [← Real.sqrt_eq_rpow]
          rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hDy.le] at hy_dist
          calc
            √(D - y) < √((ε / B) ^ 2) := Real.sqrt_lt_sqrt hDy.le hy_dist
            _ = ε / B := Real.sqrt_sq (div_pos hε hB).le
        calc
          |R₁ y| ≤ B * (D - y) ^ (1 / 2 : ℝ) := hbound
          _ < B * (ε / B) := mul_lt_mul_of_pos_left hsqrt hB
          _ = ε := mul_div_cancel₀ ε hB.ne'
    · have hcont_lt : ContinuousAt (fun y : ℝ ↦ (D - y) ^ (-(1 / 2 : ℝ)) * (χ y - χ D)) x := by
        have hsub_cont : ContinuousAt (fun y : ℝ ↦ D - y) x :=
          (continuous_const.sub continuous_id).continuousAt
        have hpow : ContinuousAt (fun y : ℝ ↦ (D - y) ^ (-(1 / 2 : ℝ))) x :=
          (Real.continuousAt_rpow_const (x := D - x) (q := -(1 / 2 : ℝ))
            (Or.inl (sub_pos.mpr hxD).ne')).comp hsub_cont
        exact hpow.mul (hχ.continuous.continuousAt.sub continuousAt_const)
      exact (hcont_lt.congr (Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Iio D, isOpen_Iio.mem_nhds hxD,
          fun y hy ↦ by
            dsimp [R₁]
            split_ifs with h
            · rfl
            · exact absurd hy h⟩).symm).continuousWithinAt
  have hR₂_cont : Continuous R₂ :=
    continuous_finset_sum' _ _ fun i hi ↦
      continuous_leibnizHalfTerm K D hχ (K + 1) i (by omega)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have hR_cont : ContinuousOn R (Icc a D) :=
    (continuousOn_const.mul hR₁_cont).add hR₂_cont.continuousOn
  have hRD : R D = 0 := by
    dsimp [R, R₁, R₂]
    split_ifs with h
    · exact absurd h (lt_irrefl D)
    rw [mul_zero, zero_add]
    exact Finset.sum_eq_zero fun i hi ↦
      leibnizHalfTerm_eq_zero_of_le K le_rfl χ (K + 1) i
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  let R₁' : ℝ → ℝ := fun x ↦
    (1 / 2 : ℝ) * (D - x) ^ (-(3 / 2 : ℝ)) * (χ x - χ D) +
      (D - x) ^ (-(1 / 2 : ℝ)) * deriv χ x
  let termDeriv : ℕ → ℝ → ℝ := fun i x ↦
    ((K + 1).choose i : ℝ) * ((-1 : ℝ) ^ i * fallingRpow ((K : ℝ) + 1 / 2) i) *
      (-(((K - i : ℕ) : ℝ) + 1 / 2) * (D - x) ^ (((K - i : ℕ) : ℝ) - 1 / 2) *
          iteratedDeriv (K + 1 - i) χ x +
        (D - x) ^ (((K - i : ℕ) : ℝ) + 1 / 2) * iteratedDeriv (K + 2 - i) χ x)
  let R' : ℝ → ℝ := fun x ↦ cK * R₁' x + ∑ i ∈ Finset.range (K + 1), termDeriv i x
  have hR₁_deriv : ∀ x ∈ Ioo a D, HasDerivAt R₁ (R₁' x) x := by
    intro x hx
    have hpow : HasDerivAt (fun y : ℝ ↦ (D - y) ^ (-(1 / 2 : ℝ)))
        ((1 / 2 : ℝ) * (D - x) ^ (-(3 / 2 : ℝ))) x := by
      have h := hasDerivAt_sub_rpow_const (s := -(1 / 2 : ℝ)) hx.2
      have hexp : -(1 / 2 : ℝ) - 1 = -(3 / 2 : ℝ) := by norm_num
      rw [hexp] at h
      exact h.congr_deriv (by ring)
    have hchi : HasDerivAt (fun y : ℝ ↦ χ y - χ D) (deriv χ x) x :=
      (hχ_diff x).hasDerivAt.sub_const (χ D)
    have hprod := hpow.mul hchi
    exact hprod.congr_of_eventuallyEq (Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨Iio D, isOpen_Iio.mem_nhds hx.2,
        fun y hy ↦ by
          dsimp [R₁]
          split_ifs with h
          · rfl
          · exact absurd hy h⟩)
  have hterm_deriv : ∀ i ∈ Finset.range (K + 1), ∀ x ∈ Ioo a D,
      HasDerivAt (leibnizHalfTerm K D χ (K + 1) i) (termDeriv i x) x := by
    intro i hi x hx
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hexp : (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2 - (i : ℝ))) =
        fun y : ℝ ↦ (D - y) ^ (((K - i : ℕ) : ℝ) + 1 / 2) := by
      ext y
      rw [Nat.cast_sub hiK]
      ring_nf
    have hpow : HasDerivAt (fun y : ℝ ↦ (D - y) ^ ((K : ℝ) + 1 / 2 - (i : ℝ)))
        (-(((K - i : ℕ) : ℝ) + 1 / 2) * (D - x) ^ (((K - i : ℕ) : ℝ) - 1 / 2)) x := by
      rw [hexp]
      have h := hasDerivAt_sub_rpow_const (s := ((K - i : ℕ) : ℝ) + 1 / 2) hx.2
      have h1 : (((K - i : ℕ) : ℝ) + 1 / 2) - 1 = ((K - i : ℕ) : ℝ) - 1 / 2 := by ring
      rwa [h1] at h
    have hchi_d : HasDerivAt (iteratedDeriv (K + 1 - i) χ) (iteratedDeriv (K + 2 - i) χ x) x := by
      have hd : Differentiable ℝ (iteratedDeriv (K + 1 - i) χ) :=
        hχ.differentiable_iteratedDeriv (K + 1 - i)
          (by exact_mod_cast (by omega : K + 1 - i < K + 2))
      simpa [← iteratedDeriv_succ, show (K + 1 - i) + 1 = K + 2 - i by omega] using
        (hd x).hasDerivAt
    have hmul := (hpow.const_mul
      (((K + 1).choose i : ℝ) * ((-1 : ℝ) ^ i * fallingRpow ((K : ℝ) + 1 / 2) i))).mul hchi_d
    have hmul' :
        HasDerivAt
          (fun y : ℝ ↦
            (((K + 1).choose i : ℝ) * ((-1 : ℝ) ^ i * fallingRpow ((K : ℝ) + 1 / 2) i) *
              (D - y) ^ ((K : ℝ) + 1 / 2 - (i : ℝ))) * iteratedDeriv (K + 1 - i) χ y)
          (termDeriv i x) x := by
      refine hmul.congr_deriv ?_
      dsimp [termDeriv]
      rw [show (K : ℝ) + 1 / 2 - (i : ℝ) = ((K - i : ℕ) : ℝ) + 1 / 2 by
        rw [Nat.cast_sub hiK]
        ring]
      ring
    exact hmul'.congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ by dsimp [leibnizHalfTerm]; ring)
  have hR_deriv : ∀ x ∈ Ioo a D, HasDerivAt R (R' x) x := by
    intro x hx
    have hsum : HasDerivAt R₂ (∑ i ∈ Finset.range (K + 1), termDeriv i x) x :=
      (HasDerivAt.sum fun i hi ↦ hterm_deriv i hi x hx).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦
          (Finset.sum_apply y (Finset.range (K + 1)) (leibnizHalfTerm K D χ (K + 1))).symm)
    exact ((hR₁_deriv x hx).const_mul cK).add hsum
  have h0_rpow_neg_half : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume 0 (D - a) :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have h_sub_neg_half :
      IntervalIntegrable (fun x : ℝ ↦ (D - x) ^ (-(1 / 2 : ℝ))) volume a D := by
    have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume (D - D) (D - a) := by
      simpa [sub_self] using h0_rpow_neg_half
    simpa only [sub_sub_cancel, sub_zero] using (h0.comp_sub_left D).symm
  have hR₁'_int : IntervalIntegrable R₁' volume a D := by
    have hcont_Ioo : ContinuousOn R₁' (Ioo a D) := by
      have hpow3 : ContinuousOn (fun x : ℝ ↦ (D - x) ^ (-(3 / 2 : ℝ))) (Ioo a D) :=
        (continuousOn_const.sub continuousOn_id).rpow_const
          fun x hx ↦ Or.inl (sub_pos.mpr hx.2).ne'
      have hpow1 : ContinuousOn (fun x : ℝ ↦ (D - x) ^ (-(1 / 2 : ℝ))) (Ioo a D) :=
        (continuousOn_const.sub continuousOn_id).rpow_const
          fun x hx ↦ Or.inl (sub_pos.mpr hx.2).ne'
      exact ((continuousOn_const.mul hpow3).mul
        (hχ.continuous.continuousOn.sub continuousOn_const)).add
        (hpow1.mul hχ'_cont.continuousOn)
    have hmeas : AEStronglyMeasurable R₁' (volume.restrict (Ioc a D)) := by
      have hrestrict : volume.restrict (Ioc a D) = volume.restrict (Ioo a D) :=
        Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm
      rw [hrestrict]
      exact hcont_Ioo.aestronglyMeasurable measurableSet_Ioo
    have hpt : ∀ x ∈ Ioo a D, ‖R₁' x‖ ≤ (3 / 2 * M₁) * (D - x) ^ (-(1 / 2 : ℝ)) := by
      intro x hx
      have hDx : 0 < D - x := sub_pos.mpr hx.2
      have hpow : (D - x) ^ (-(3 / 2 : ℝ)) * (D - x) = (D - x) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add_one hDx.ne']
        ring_nf
      rw [Real.norm_eq_abs]
      dsimp [R₁']
      calc
        |(1 / 2 : ℝ) * (D - x) ^ (-(3 / 2 : ℝ)) * (χ x - χ D) +
            (D - x) ^ (-(1 / 2 : ℝ)) * deriv χ x|
            ≤ |(1 / 2 : ℝ) * (D - x) ^ (-(3 / 2 : ℝ)) * (χ x - χ D)| +
                |(D - x) ^ (-(1 / 2 : ℝ)) * deriv χ x| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * (D - x) ^ (-(3 / 2 : ℝ)) * |χ x - χ D| +
              (D - x) ^ (-(1 / 2 : ℝ)) * |deriv χ x| := by
            rw [abs_mul, abs_mul, abs_of_pos (by norm_num),
              abs_of_nonneg (Real.rpow_nonneg hDx.le _),
              abs_mul, abs_of_nonneg (Real.rpow_nonneg hDx.le _)]
        _ ≤ (1 / 2 : ℝ) * (D - x) ^ (-(3 / 2 : ℝ)) * (M₁ * (D - x)) +
              (D - x) ^ (-(1 / 2 : ℝ)) * M₁ := by
            have hdx_norm : |deriv χ x| ≤ M₁ := by
              simpa [Real.norm_eq_abs] using hM₁ x ⟨hx.1.le, hx.2.le⟩
            gcongr
            exact hmvt x ⟨hx.1.le, hx.2.le⟩
        _ = (1 / 2 : ℝ) * M₁ * ((D - x) ^ (-(3 / 2 : ℝ)) * (D - x)) +
              M₁ * (D - x) ^ (-(1 / 2 : ℝ)) := by ring
        _ = (3 / 2 * M₁) * (D - x) ^ (-(1 / 2 : ℝ)) := by
            rw [hpow]
            ring
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le haD.le]
    exact (h_sub_neg_half.const_mul (3 / 2 * M₁)).1.mono' hmeas
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_Ioc_of_Ioo_lead hpt))
  have hR₂'_int : IntervalIntegrable (fun x : ℝ ↦ ∑ i ∈ Finset.range (K + 1), termDeriv i x)
      volume a D := by
    refine intervalIntegrable_finset_sum' _ _ fun i hi ↦ ?_
    have hiK : i ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hpow1 : IntervalIntegrable
        (fun x : ℝ ↦ (D - x) ^ (((K - i : ℕ) : ℝ) - 1 / 2)) volume a D := by
      have h0 : IntervalIntegrable
          (fun t : ℝ ↦ t ^ (((K - i : ℕ) : ℝ) - 1 / 2)) volume (D - D) (D - a) := by
        simpa [sub_self] using
          intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := D - a)
            (by have : (0 : ℝ) ≤ (K - i : ℕ) := Nat.cast_nonneg _; linarith)
      simpa only [sub_sub_cancel, sub_zero] using (h0.comp_sub_left D).symm
    have hpow2 : IntervalIntegrable
        (fun x : ℝ ↦ (D - x) ^ (((K - i : ℕ) : ℝ) + 1 / 2)) volume a D := by
      have h0 : IntervalIntegrable
          (fun t : ℝ ↦ t ^ (((K - i : ℕ) : ℝ) + 1 / 2)) volume (D - D) (D - a) := by
        simpa [sub_self] using
          intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := D - a)
            (by have : (0 : ℝ) ≤ (K - i : ℕ) := Nat.cast_nonneg _; linarith)
      simpa only [sub_sub_cancel, sub_zero] using (h0.comp_sub_left D).symm
    have hc1 : ContinuousOn (iteratedDeriv (K + 1 - i) χ) (uIcc a D) :=
      (hχ.continuous_iteratedDeriv (K + 1 - i)
        (by exact_mod_cast (by omega : K + 1 - i ≤ K + 2))).continuousOn
    have hc2 : ContinuousOn (iteratedDeriv (K + 2 - i) χ) (uIcc a D) :=
      (hχ.continuous_iteratedDeriv (K + 2 - i)
        (by exact_mod_cast (by omega : K + 2 - i ≤ K + 2))).continuousOn
    have h1 : IntervalIntegrable
        (fun x : ℝ ↦
          -(((K - i : ℕ) : ℝ) + 1 / 2) * (D - x) ^ (((K - i : ℕ) : ℝ) - 1 / 2) *
            iteratedDeriv (K + 1 - i) χ x) volume a D := by
      have hcongr :
          (fun x : ℝ ↦
            -(((K - i : ℕ) : ℝ) + 1 / 2) * (D - x) ^ (((K - i : ℕ) : ℝ) - 1 / 2) *
              iteratedDeriv (K + 1 - i) χ x) =
          fun x : ℝ ↦
            (-(((K - i : ℕ) : ℝ) + 1 / 2) * iteratedDeriv (K + 1 - i) χ x) *
              (D - x) ^ (((K - i : ℕ) : ℝ) - 1 / 2) := funext fun x ↦ by ring
      rw [hcongr]
      exact hpow1.continuousOn_mul (continuousOn_const.mul hc1)
    have h2 : IntervalIntegrable
        (fun x : ℝ ↦
          (D - x) ^ (((K - i : ℕ) : ℝ) + 1 / 2) * iteratedDeriv (K + 2 - i) χ x) volume a D := by
      have hcongr :
          (fun x : ℝ ↦
            (D - x) ^ (((K - i : ℕ) : ℝ) + 1 / 2) * iteratedDeriv (K + 2 - i) χ x) =
          fun x : ℝ ↦
            iteratedDeriv (K + 2 - i) χ x *
              (D - x) ^ (((K - i : ℕ) : ℝ) + 1 / 2) := funext fun x ↦ mul_comm _ _
      rw [hcongr]
      exact hpow2.continuousOn_mul hc2
    exact (h1.add h2).const_mul _
  have hR'_int : IntervalIntegrable R' volume a D :=
    (hR₁'_int.const_mul cK).add hR₂'_int
  have hdecomp_Ioo : ∀ x ∈ Ioo a D,
      iteratedDeriv (K + 1) φ x = cK * χ D * (D - x) ^ (-(1 / 2 : ℝ)) + R x := by
    intro x hx
    rw [iteratedDeriv_mul_sub_rpow_eq K D hχ (K + 1) (by omega) hx.2,
      Finset.sum_range_succ]
    have hlast :
        leibnizHalfTerm K D χ (K + 1) (K + 1) x =
          cK * (D - x) ^ (-(1 / 2 : ℝ)) * χ x := by
      dsimp [leibnizHalfTerm, cK]
      rw [Nat.choose_self, Nat.sub_self, iteratedDeriv_zero, Nat.cast_one, one_mul,
        show (K : ℝ) + 1 / 2 - ((K + 1 : ℕ) : ℝ) = -(1 / 2 : ℝ) by push_cast; ring]
    rw [hlast]
    dsimp [R, R₁, R₂]
    split_ifs with h
    swap
    · exact absurd hx.2 h
    ring
  have hφK1_int : IntervalIntegrable (iteratedDeriv (K + 1) φ) volume a D := by
    have hR_int : IntervalIntegrable R volume a D := hR_cont.intervalIntegrable_of_Icc haD.le
    exact ((h_sub_neg_half.const_mul (cK * χ D)).add hR_int).congr_ae
      ((ae_restrict_iff' measurableSet_uIoc).mpr
        (by
          rw [Set.uIoc_of_le haD.le]
          exact ae_Ioc_of_Ioo_lead fun x hx ↦ (hdecomp_Ioo x hx).symm))
  let CR : ℝ := |R a| + ∫ x in a..D, |R' x|
  have hCR_nonneg : 0 ≤ CR := add_nonneg (abs_nonneg _) (intervalIntegral.integral_nonneg haD.le
    fun x _ ↦ abs_nonneg _)
  let C : ℝ :=
    |cK * χ D| * ((D - a) ^ (-(1 / 2 : ℝ)) + (D - a) ^ (-(3 / 2 : ℝ))) + CR
  have hC_nonneg : 0 ≤ C := by positivity
  refine ⟨C, hC_nonneg, fun q hq1 ↦ ?_⟩
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hibp := integral_Icc_iteratedDeriv_mul_cexp_eq K haD.le hq hcont hderiv ha_zero hD_zero
    hφK1_int
  have h_half_int :
      IntervalIntegrable
        (fun x : ℝ ↦
          (((D - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))
        volume a D :=
    (intervalIntegrable_ofReal h_sub_neg_half).mul_continuousOn
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).continuousOn
  have h_R_cexp_int :
      IntervalIntegrable
        (fun x : ℝ ↦ (R x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) volume a D :=
    (Set.uIcc_of_le haD.le ▸ Complex.continuous_ofReal.comp_continuousOn hR_cont).mul
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).continuousOn |>.intervalIntegrable
  have hsplit_K1 :
      (∫ x in a..D,
          ((iteratedDeriv (K + 1) φ x : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        ((cK * χ D : ℝ) : ℂ) *
            (∫ x in a..D,
              (((D - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) +
          ∫ x in a..D, (R x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (h_half_int.const_mul _) h_R_cexp_int]
    refine intervalIntegral.integral_congr_ae ?_
    rw [Set.uIoc_of_le haD.le]
    exact ae_Ioc_of_Ioo_lead fun x hx ↦ by
      rw [hdecomp_Ioo x hx]
      push_cast
      ring
  have hfres := norm_integral_Icc_sub_rpow_neg_half_mul_cexp_sub_le haD hq
  have hq2_le : (q ^ 2)⁻¹ ≤ q⁻¹ := by
    have h1 : q ≤ q ^ 2 := by nlinarith
    exact inv_anti₀ hq h1
  have hfres' :
      ‖(∫ x in a..D,
            (((D - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) -
          ((√Real.pi : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
        ((D - a) ^ (-(1 / 2 : ℝ)) + (D - a) ^ (-(3 / 2 : ℝ))) * q⁻¹ := by
    have hnonneg : 0 ≤ (D - a) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (sub_pos.mpr haD).le _
    calc
      ‖_ - _‖ ≤ (D - a) ^ (-(1 / 2 : ℝ)) * q⁻¹ + (D - a) ^ (-(3 / 2 : ℝ)) * (q ^ 2)⁻¹ := hfres
      _ ≤ (D - a) ^ (-(1 / 2 : ℝ)) * q⁻¹ + (D - a) ^ (-(3 / 2 : ℝ)) * q⁻¹ := by gcongr
      _ = ((D - a) ^ (-(1 / 2 : ℝ)) + (D - a) ^ (-(3 / 2 : ℝ))) * q⁻¹ := by ring
  have hR_bound :=
    norm_integral_Icc_mul_cexp_le_of_right_zero haD.le hq hR_cont hR_deriv hRD hR'_int
  let αq : ℂ := (-(1 / (Complex.I * (q : ℂ)))) ^ (K + 1)
  have hαq_norm : ‖αq‖ = q ^ (-((K : ℝ) + 1)) := by
    dsimp [αq]
    rw [norm_pow, norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg hq.le, one_div, ← Real.rpow_natCast q⁻¹ (K + 1),
      ← Real.rpow_neg_one q, ← Real.rpow_mul hq.le]
    push_cast
    ring_nf
  have hlead_match :
      αq * (((cK * χ D : ℝ) : ℂ) *
          (((√Real.pi : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) =
        ((Real.Gamma ((K : ℝ) + 3 / 2) * χ D : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((2 * (K : ℝ) + 3) * Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) *
          ((q ^ (-((K : ℝ) + 3 / 2)) : ℝ) : ℂ) := by
    have hp := leading_phase_eq K D q hq
    have hcalc :
        αq * (((cK * χ D : ℝ) : ℂ) *
            (((√Real.pi : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
              Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) =
          ((χ D : ℝ) : ℂ) *
            (αq * ((cK : ℝ) : ℂ) *
              (((√Real.pi : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) := by
      dsimp [αq, cK]
      push_cast
      ring
    rw [hcalc, hp]
    push_cast
    ring
  have hdiff_eq :
      (∫ x in a..D,
          (((D - x) ^ ((K : ℝ) + 1 / 2) * χ x : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) -
        ((Real.Gamma ((K : ℝ) + 3 / 2) * χ D : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((2 * (K : ℝ) + 3) * Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) *
          ((q ^ (-((K : ℝ) + 3 / 2)) : ℝ) : ℂ) =
      αq *
        (((cK * χ D : ℝ) : ℂ) *
            ((∫ x in a..D,
                (((D - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) -
              ((√Real.pi : ℝ) : ℂ) * Complex.exp (-Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) *
                Complex.exp (Complex.I * (q : ℂ) * (D : ℂ)) * ((q ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) +
          ∫ x in a..D, (R x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) := by
    change (∫ x in a..D, (φ x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) - _ = _
    rw [hibp, hsplit_K1, ← hlead_match]
    dsimp [αq]
    ring
  rw [hdiff_eq, norm_mul, hαq_norm]
  calc
    q ^ (-((K : ℝ) + 1)) *
        ‖((cK * χ D : ℝ) : ℂ) * (_ - _) +
          ∫ x in a..D, (R x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖
        ≤ q ^ (-((K : ℝ) + 1)) *
            (‖((cK * χ D : ℝ) : ℂ) * (_ - _)‖ +
              ‖∫ x in a..D, (R x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (Real.rpow_nonneg hq.le _)
    _ ≤ q ^ (-((K : ℝ) + 1)) *
          (|cK * χ D| * (((D - a) ^ (-(1 / 2 : ℝ)) + (D - a) ^ (-(3 / 2 : ℝ))) * q⁻¹) +
            CR * q⁻¹) := by
        gcongr
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left hfres' (abs_nonneg _)
    _ = C * (q ^ (-((K : ℝ) + 1)) * q⁻¹) := by
        dsimp [C]
        ring
    _ = C * q ^ (-((K : ℝ) + 2)) := by
        rw [← Real.rpow_neg_one q, ← Real.rpow_add hq]
        ring_nf

/-- **Positive witness for Part 3**: on `[0, 1]` with `K = 0` and `χ(x) = x` (`χ(0) = 0`,
`χ(1) = 1`), `∫ x in 0..1, (1 - x)^(1/2) * x * exp (I * q * x)` matches the Erdélyi leading
asymptotic `Γ(3/2) * exp (-3 I π / 4) * exp (I * q) * q^(-3/2)` up to `O(q⁻²)`. -/
theorem erdelyi_leading_asymptotic_half_integer_witness :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ, 1 ≤ q →
      ‖(∫ x in (0 : ℝ)..1,
            (((1 - x) ^ (1 / 2 : ℝ) * x : ℝ) : ℂ) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) -
          ((Real.Gamma (3 / 2) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (q : ℂ)) *
            ((q ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
        C * q ^ (-2 : ℝ) := by
  have h := erdelyi_leading_asymptotic_half_integer 0 zero_lt_one
    (χ := fun x : ℝ ↦ x) (by fun_prop)
    (fun j hj ↦ by obtain rfl := Nat.le_zero.mp hj; simp)
  simpa using h

/-- **Sharpness witness for Part 3**: without left-endpoint vanishing `χ(a) = 0` (demonstrated by
`K = 0` and `χ(x) = 1` on `[0, 1]`), the left-endpoint boundary term `-1 / (I * q)` has exact
norm `q⁻¹` and prevents `O(q⁻²)` convergence to the right-endpoint asymptotic. -/
theorem not_erdelyi_leading_asymptotic_without_cutoff_vanishing :
    ¬ ∃ C : ℝ, ∀ q : ℝ, 1 ≤ q →
      ‖(∫ x in (0 : ℝ)..1,
            (((1 - x) ^ ((0 : ℕ) + 1 / 2 : ℝ) * (1 : ℝ) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) -
          ((Real.Gamma ((0 : ℕ) + 3 / 2) * (1 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (((2 * ((0 : ℕ) : ℝ) + 3) * Real.pi / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (q : ℂ) * ((1 : ℝ) : ℂ)) *
            ((q ^ (-((0 : ℕ) + 3 / 2 : ℝ)) : ℝ) : ℂ)‖ ≤
        C * q ^ (-(((0 : ℕ) : ℝ) + 2)) := by
  rintro ⟨C, hC⟩
  let C0 : ℝ := max C 0
  have hC0 : 0 ≤ C0 := le_max_right _ _
  let q : ℝ := (4 + |Real.Gamma (3 / 2)| + C0) ^ 2 + 1
  have hq1 : 1 ≤ q := by
    have hsq : 0 ≤ (4 + |Real.Gamma (3 / 2)| + C0) ^ 2 := sq_nonneg _
    linarith
  have hq : 0 < q := lt_of_lt_of_le zero_lt_one hq1
  have hbound := hC q hq1
  let u : ℝ → ℝ := fun x ↦ (1 - x) ^ (1 / 2 : ℝ)
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) :=
    (continuousOn_const.sub continuousOn_id).rpow_const fun x hx ↦ Or.inr (by linarith [hx.2])
  have hu_deriv : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt u (-(1 / 2 : ℝ) * (1 - x) ^ (-(1 / 2 : ℝ))) x :=
    fun x hx ↦ by
      have h := hasDerivAt_sub_rpow_const (D := (1 : ℝ)) (s := (1 / 2 : ℝ)) hx.2
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num] at h
      exact h
  have hu'_int : IntervalIntegrable
      (fun x : ℝ ↦ (((-(1 / 2 : ℝ) * (1 - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ))) volume 0 1 := by
    have h0 : IntervalIntegrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) volume (1 - 1) (1 - 0) := by
      simpa [sub_self] using
        intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1 - 0) (by norm_num)
    have hsub : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
      simpa only [sub_self, sub_zero] using (h0.comp_sub_left 1).symm
    exact intervalIntegrable_ofReal (hsub.const_mul (-(1 / 2 : ℝ)))
  have hv_cont : ContinuousOn
      (fun t : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ)))
      (uIcc (0 : ℝ) 1) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * (q : ℂ) * (t : ℂ)) / (Complex.I * (q : ℂ))).continuousOn
  have hv'_int : IntervalIntegrable
      (fun x : ℝ ↦ Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦
      Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))).intervalIntegrable 0 1
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸
      Complex.continuous_ofReal.comp_continuousOn hu_cont) hv_cont
    (fun x hx ↦ (hu_deriv x (by
      rwa [min_eq_left (zero_le_one : (0 : ℝ) ≤ 1),
        max_eq_right (zero_le_one : (0 : ℝ) ≤ 1)] at hx)).ofReal_comp)
    (fun x _ ↦ hasDerivAt_cexp_div_I_mul q x hq.ne')
    hu'_int hv'_int
  have hu0 : u 0 = 1 := by simp [u]
  have hu1 : u 1 = 0 := by simp [u]
  rw [hu1, hu0, Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_sub,
    mul_zero, Complex.exp_zero] at hibp
  have hcongr_lhs :
      (∫ x in (0 : ℝ)..1,
          (((1 - x) ^ ((0 : ℕ) + 1 / 2 : ℝ) * (1 : ℝ) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) =
        ∫ x in (0 : ℝ)..1, (u x : ℂ) * Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [u]
  have hcongr_tail :
      (∫ x in (0 : ℝ)..1,
          (((-(1 / 2 : ℝ) * (1 - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
            (Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) / (Complex.I * (q : ℂ)))) =
        (-(1 / (2 * Complex.I * (q : ℂ)))) *
          ∫ x in (0 : ℝ)..1,
            (((1 - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    push_cast
    ring
  rw [hcongr_lhs, hibp, hcongr_tail] at hbound
  have htail_norm :
      ‖(-(1 / (2 * Complex.I * (q : ℂ)))) *
          ∫ x in (0 : ℝ)..1,
            (((1 - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))‖ ≤
        (5 / 2) * q ^ (-(3 / 2 : ℝ)) := by
    have hcoef : ‖-(1 / (2 * Complex.I * (q : ℂ)))‖ = 1 / (2 * q) := by
      rw [norm_neg, norm_div, norm_one, norm_mul, norm_mul,
        show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.norm_of_nonneg (by norm_num),
        Complex.norm_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hq.le]
    have h5 := norm_integral_Icc_sub_rpow_neg_half_mul_cexp_le zero_lt_one hq
    have hpow_eq : (1 / (2 * q)) * (5 / √q) = (5 / 2) * q ^ (-(3 / 2 : ℝ)) := by
      have hq32 : q ^ (3 / 2 : ℝ) = q * √q := by
        rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_one,
          Real.sqrt_eq_rpow]
      rw [Real.rpow_neg hq.le, hq32]
      have hsq : √q ≠ 0 := (Real.sqrt_pos.mpr hq).ne'
      field_simp [hq.ne', hsq]
    rw [norm_mul, hcoef, ← hpow_eq]
    exact mul_le_mul_of_nonneg_left h5 (by positivity)
  have hlead_norm :
      ‖((Real.Gamma ((0 : ℕ) + 3 / 2) * (1 : ℝ) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (((2 * ((0 : ℕ) : ℝ) + 3) * Real.pi / 4 : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (q : ℂ) * ((1 : ℝ) : ℂ)) *
          ((q ^ (-((0 : ℕ) + 3 / 2 : ℝ)) : ℝ) : ℂ)‖ =
        |Real.Gamma (3 / 2)| * q ^ (-(3 / 2 : ℝ)) := by
    simp only [CharP.cast_eq_zero, zero_add, mul_zero, mul_one, Complex.ofReal_one]
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -Complex.I * ((3 * Real.pi / 4 : ℝ) : ℂ) = ((-(3 * Real.pi / 4) : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one,
      show Complex.I * (q : ℂ) = ((q : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)]
  have hmain_norm : ‖-(1 / (Complex.I * (q : ℂ)))‖ = q⁻¹ := by
    rw [norm_neg, norm_div, norm_one, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hq.le, one_div]
  have htri :
      q⁻¹ - ((5 / 2) * q ^ (-(3 / 2 : ℝ)) + |Real.Gamma (3 / 2)| * q ^ (-(3 / 2 : ℝ))) ≤
        ‖(-(1 / (Complex.I * (q : ℂ))) -
            (-(1 / (2 * Complex.I * (q : ℂ)))) *
              ∫ x in (0 : ℝ)..1,
                (((1 - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (q : ℂ) * (x : ℂ))) -
          ((Real.Gamma ((0 : ℕ) + 3 / 2) * (1 : ℝ) : ℝ) : ℂ) *
            Complex.exp (-Complex.I * (((2 * ((0 : ℕ) : ℝ) + 3) * Real.pi / 4 : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (q : ℂ) * ((1 : ℝ) : ℂ)) *
            ((q ^ (-((0 : ℕ) + 3 / 2 : ℝ)) : ℝ) : ℂ)‖ := by
    have h1 := norm_sub_norm_le
      (-(1 / (Complex.I * (q : ℂ))) -
        (-(1 / (2 * Complex.I * (q : ℂ)))) *
          ∫ x in (0 : ℝ)..1,
            (((1 - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
              Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))
      (((Real.Gamma ((0 : ℕ) + 3 / 2) * (1 : ℝ) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (((2 * ((0 : ℕ) : ℝ) + 3) * Real.pi / 4 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (q : ℂ) * ((1 : ℝ) : ℂ)) *
        ((q ^ (-((0 : ℕ) + 3 / 2 : ℝ)) : ℝ) : ℂ))
    have h2 := norm_sub_norm_le
      (-(1 / (Complex.I * (q : ℂ))))
      ((-(1 / (2 * Complex.I * (q : ℂ)))) *
        ∫ x in (0 : ℝ)..1,
          (((1 - x) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            Complex.exp (Complex.I * (q : ℂ) * (x : ℂ)))
    rw [hmain_norm] at h2
    rw [hlead_norm] at h1
    linarith
  have hC_le : C * q ^ (-(((0 : ℕ) : ℝ) + 2)) ≤ C0 * q ^ (-(3 / 2 : ℝ)) := by
    have hq_rpow : q ^ (-(((0 : ℕ) : ℝ) + 2)) ≤ q ^ (-(3 / 2 : ℝ)) := by
      rw [show -(((0 : ℕ) : ℝ) + 2) = (-2 : ℝ) by norm_num]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    calc
      C * q ^ (-(((0 : ℕ) : ℝ) + 2)) ≤ C0 * q ^ (-(((0 : ℕ) : ℝ) + 2)) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hq.le _)
      _ ≤ C0 * q ^ (-(3 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hq_rpow hC0
  have hcombine : q⁻¹ ≤ (5 / 2 + |Real.Gamma (3 / 2)| + C0) * q ^ (-(3 / 2 : ℝ)) := by
    linarith
  have hmul : q⁻¹ * q ^ (3 / 2 : ℝ) ≤
      ((5 / 2 + |Real.Gamma (3 / 2)| + C0) * q ^ (-(3 / 2 : ℝ))) * q ^ (3 / 2 : ℝ) :=
    mul_le_mul_of_nonneg_right hcombine (Real.rpow_nonneg hq.le _)
  have hl : q⁻¹ * q ^ (3 / 2 : ℝ) = √q := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add hq, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    field_simp [hq.ne']
  have hr :
      ((5 / 2 + |Real.Gamma (3 / 2)| + C0) * q ^ (-(3 / 2 : ℝ))) * q ^ (3 / 2 : ℝ) =
        5 / 2 + |Real.Gamma (3 / 2)| + C0 := by
    rw [mul_assoc, ← Real.rpow_add hq, neg_add_cancel, Real.rpow_zero, mul_one]
  have hsqrt_le : √q ≤ 5 / 2 + |Real.Gamma (3 / 2)| + C0 := by linarith
  have hq_le : q ≤ (5 / 2 + |Real.Gamma (3 / 2)| + C0) ^ 2 := by
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
    rwa [Real.sq_sqrt hq.le] at hsq
  have hlt_q : (5 / 2 + |Real.Gamma (3 / 2)| + C0) ^ 2 < q := by
    dsimp [q]
    have h1 : 5 / 2 + |Real.Gamma (3 / 2)| + C0 ≤ 4 + |Real.Gamma (3 / 2)| + C0 := by linarith
    have h2 : (5 / 2 + |Real.Gamma (3 / 2)| + C0) ^ 2 ≤ (4 + |Real.Gamma (3 / 2)| + C0) ^ 2 := by
      gcongr
    linarith
  linarith

end Asymptotics
