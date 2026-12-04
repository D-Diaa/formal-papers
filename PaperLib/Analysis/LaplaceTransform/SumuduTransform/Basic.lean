module

public import PaperLib.Analysis.LaplaceTransform.SumuduTransform.Defs
public import PaperLib.Analysis.LaplaceTransform.AbateWhitt.DiniFourier
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import PaperLib.Analysis.LaplaceTransform.SumuduTransform.Calculus
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Foundations of the Sumudu Transform

Develops exponential-order growth classes and supplementary operational properties for the canonical
unilateral Sumudu transform `PaperLib.SumuduTransform.sumuduTransform` and integrability predicate
`PaperLib.SumuduTransform.SumuduIntegrableAt` (from
`PaperLib.Analysis.LaplaceTransform.SumuduTransform.Defs`) over a real normed space (and real
Banach space) $E$, reusing the operational derivative and uniqueness theory from
`PaperLib.Analysis.LaplaceTransform.SumuduTransform.Calculus`. All results in this module are
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.SumuduTransform.IsExpOrder`: two-sided exponential-order growth class
  $\mathbb{A}(\eta_1, \eta_2)$.
* `PaperLib.SumuduTransform.IsExpOrderOnPos`: one-sided exponential-order growth class on
  $[0, \infty)$.

## Main results

* `PaperLib.SumuduTransform.sumuduTransform_eq_inv_mul_realLaplaceTransform`: real
  Laplace--Sumudu duality bridge for $u > 0$.
* `PaperLib.SumuduTransform.IsExpOrder.sumuduIntegrableAt`,
  `PaperLib.SumuduTransform.IsExpOrderOnPos.sumuduIntegrableAt`: Sumudu integrability from
  exponential order on $(-\eta_1, \eta_2)$ and $[0, \eta)$.
* `PaperLib.SumuduTransform.sumuduTransform_one`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_finset_sum`,
  `PaperLib.SumuduTransform.sumuduTransform_finset_sum`: unit preservation and finite-sum
  linearity.
* `PaperLib.SumuduTransform.sumuduIntegrableAt_rpow`,
  `PaperLib.SumuduTransform.sumuduTransform_rpow`,
  `PaperLib.SumuduTransform.sumuduTransform_rpow_div_gamma`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_pow_div_factorial`,
  `PaperLib.SumuduTransform.sumuduTransform_pow_div_factorial`,
  `PaperLib.SumuduTransform.sumuduIntegrableAt_exp_mul`,
  `PaperLib.SumuduTransform.sumuduTransform_exp_mul`: real-power, factorial-normalized monomial,
  and general exponential Sumudu evaluations.
* `PaperLib.SumuduTransform.eq_of_sumuduTransform_eq_of_continuousOn`: open-interval Lerch
  uniqueness on $(0, \infty)$.
* `PaperLib.SumuduTransform.tendsto_exp_neg_smul_of_isExpOrderOnPos`,
  `PaperLib.SumuduTransform.sumuduTransform_deriv_eq`,
  `PaperLib.SumuduTransform.sumuduTransform_deriv_of_isExpOrderOnPos`,
  `PaperLib.SumuduTransform.sumuduTransform_iteratedDeriv`,
  `PaperLib.SumuduTransform.sumuduTransform_iteratedDeriv_of_isExpOrderOnPos`: boundary decay under
  one-sided exponential order and first-order and $n$-th order derivative formulas.
* `PaperLib.SumuduTransform.exists_sumuduIntegrableAt`,
  `PaperLib.SumuduTransform.exists_not_sumuduIntegrableAt`: continuous positive and
  non-integrability sharpness witnesses.

## References

* G. K. Watugala, *Sumudu transform: a new integral transform to solve differential equations and
  control engineering problems*, Int. J. Math. Educ. Sci. Technol. **24** (1993), no. 1, 35–43,
  DOI `10.1080/0020739930240105`.
* S. Weerakoon, *Application of Sumudu transform to partial differential equations*, Int. J. Math.
  Educ. Sci. Technol. **25** (1994), no. 2, 277–283, DOI `10.1080/0020739940250214`.
* M. A. Asiru, *Further properties of the Sumudu transform and its applications*, Int. J. Math.
  Educ. Sci. Technol. **33** (2002), no. 3, 441–449, DOI `10.1080/002073902760047940`.
* F. B. M. Belgacem and A. A. Karaballi, *Sumudu transform fundamental properties investigations
  and applications*, Int. J. Stoch. Anal. **2006** (2006), Article ID 91083,
  DOI `10.1155/jamsa/2006/91083`.
* A. Kılıçman and H. E. Gadain, *On the applications of Laplace and Sumudu transforms*,
  J. Franklin Inst. **347** (2010), no. 5, 848–862, DOI `10.1016/j.jfranklin.2010.03.008`.
* G. Doetsch, *Introduction to the Theory and Application of the Laplace Transformation*,
  Springer, 1974, DOI `10.1007/978-3-642-65690-3`.
* J. L. Schiff, *The Laplace Transform*, Springer, 1999, DOI `10.1007/978-0-387-22757-3`.
* B. Davies, *Integral Transforms and Their Applications*, 3rd ed., Springer, 2002,
  DOI `10.1007/978-1-4684-9283-5`.
* L. Debnath and D. Bhatta, *Integral Transforms and Their Applications*, 3rd ed.,
  Chapman and Hall/CRC, 2014, DOI `10.1201/b17670`.
-/

public section

namespace PaperLib.SumuduTransform

open Filter MeasureTheory Set
open scoped Topology

/-! ### Exponential-Order Growth Classes -/

section Definitions

variable {E : Type*} [NormedAddCommGroup E]

/-- Two-sided exponential-order growth class $\mathbb{A}(\eta_1, \eta_2)$: there exists $Q > 0$
such that $\|f(t)\| \le Q \mathrm{e}^{|t| / \eta_1}$ for $t \le 0$ and
$\|f(t)\| \le Q \mathrm{e}^{t / \eta_2}$ for $t \ge 0$, with $\eta_1, \eta_2 > 0$. -/
@[expose] def IsExpOrder (f : ℝ → E) (η₁ η₂ : ℝ) : Prop :=
  0 < η₁ ∧ 0 < η₂ ∧ ∃ Q > 0,
    (∀ t ≤ 0, ‖f t‖ ≤ Q * Real.exp (|t| / η₁)) ∧
      (∀ t ≥ 0, ‖f t‖ ≤ Q * Real.exp (t / η₂))

/-- Definitional unfolding for `PaperLib.SumuduTransform.IsExpOrder`. -/
@[grind =] lemma isExpOrder_iff (f : ℝ → E) (η₁ η₂ : ℝ) :
    IsExpOrder f η₁ η₂ ↔
      0 < η₁ ∧ 0 < η₂ ∧ ∃ Q > 0,
        (∀ t ≤ 0, ‖f t‖ ≤ Q * Real.exp (|t| / η₁)) ∧
          (∀ t ≥ 0, ‖f t‖ ≤ Q * Real.exp (t / η₂)) :=
  Iff.rfl

/-- One-sided exponential-order growth class on $[0, \infty)$: $\eta > 0$ and there exists $Q > 0$
such that $\|f(t)\| \le Q \mathrm{e}^{t / \eta}$ for all $t \ge 0$. -/
@[expose] def IsExpOrderOnPos (f : ℝ → E) (η : ℝ) : Prop :=
  0 < η ∧ ∃ Q > 0, ∀ t ≥ 0, ‖f t‖ ≤ Q * Real.exp (t / η)

/-- Definitional unfolding for `PaperLib.SumuduTransform.IsExpOrderOnPos`. -/
@[grind =] lemma isExpOrderOnPos_iff (f : ℝ → E) (η : ℝ) :
    IsExpOrderOnPos f η ↔ 0 < η ∧ ∃ Q > 0, ∀ t ≥ 0, ‖f t‖ ≤ Q * Real.exp (t / η) :=
  Iff.rfl

/-- Every function in `PaperLib.SumuduTransform.IsExpOrder f η₁ η₂` satisfies
`PaperLib.SumuduTransform.IsExpOrderOnPos f η₂`. -/
lemma IsExpOrder.isExpOrderOnPos {f : ℝ → E} {η₁ η₂ : ℝ} (hf : IsExpOrder f η₁ η₂) :
    IsExpOrderOnPos f η₂ :=
  ⟨hf.2.1, let ⟨Q, hQ, _, hpos⟩ := hf.2.2; ⟨Q, hQ, hpos⟩⟩

end Definitions

/-! ### Laplace--Sumudu Duality and Exponential-Order Integrability -/

section LaplaceDualityAndGrowth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Real Laplace--Sumudu duality identity: for all $k : \mathbb{R} \to \mathbb{R}$ and $u > 0$,
$\mathcal{S}[k](u) = u^{-1} \mathcal{L}[k](u^{-1})$. -/
theorem sumuduTransform_eq_inv_mul_realLaplaceTransform (k : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    sumuduTransform k u = u⁻¹ * LaplaceTransform.realLaplaceTransform k u⁻¹ := by
  rw [sumuduTransform_eq_inv_smul_laplace k hu, LaplaceTransform.realLaplaceTransform_def,
    smul_eq_mul]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
  rw [smul_eq_mul, neg_mul]

private lemma integrableOn_const_mul_exp_neg_mul {Q r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun t : ℝ ↦ Q * Real.exp (-r * t)) (Ioi 0) :=
  Integrable.const_mul (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0) Q

/-- One-sided exponential order on $[0, \infty)$ implies
`PaperLib.SumuduTransform.SumuduIntegrableAt` on $[0, \eta)$ whenever $t \mapsto f(u t)$ is
strongly measurable on $(0, \infty)$. -/
theorem IsExpOrderOnPos.sumuduIntegrableAt {f : ℝ → E} {η u : ℝ}
    (hf : IsExpOrderOnPos f η) (hu : u ∈ Ico 0 η)
    (hmeas : AEStronglyMeasurable (fun t ↦ f (u * t)) (volume.restrict (Ioi 0))) :
    SumuduIntegrableAt f u := by
  rcases hf with ⟨hη, Q, _, hpos⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
  · rw [sumuduIntegrableAt_iff]
    refine ((sumuduIntegrableAt_iff _ _).mp (sumuduIntegrableAt_const (f 0) 0)).congr_fun
      (fun t _ ↦ ?_) measurableSet_Ioi
    simp [zero_mul]
  · rw [sumuduIntegrableAt_iff]
    have hprod : AEStronglyMeasurable (fun t ↦ Real.exp (-t) • f (u * t))
        (volume.restrict (Ioi 0)) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).smul hmeas
    have hrate : 1 - u / η > 0 := by
      have : u < η := hu.2
      rw [← div_lt_div_iff_of_pos_right hη] at this
      linarith [show η / η = 1 by field_simp [hη.ne']]
    have hdom : IntegrableOn (fun t : ℝ ↦ Q * Real.exp (-(1 - u / η) * t)) (Ioi 0) :=
      integrableOn_const_mul_exp_neg_mul hrate
    refine hdom.mono' hprod ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hut_ge : u * t ≥ 0 := mul_nonneg hu_gt.le ht0.le
    have hf_le := hpos (u * t) hut_ge
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos (-t)).le]
    calc
      Real.exp (-t) * ‖f (u * t)‖
          ≤ Real.exp (-t) * (Q * Real.exp (u * t / η)) :=
        mul_le_mul_of_nonneg_left hf_le (Real.exp_pos _).le
      _ = Q * Real.exp (-(1 - u / η) * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

/-- Two-sided exponential order implies `PaperLib.SumuduTransform.SumuduIntegrableAt` on
$(-\eta_1, \eta_2)$ whenever $t \mapsto f(u t)$ is strongly measurable on $(0, \infty)$. -/
theorem IsExpOrder.sumuduIntegrableAt {f : ℝ → E} {η₁ η₂ u : ℝ}
    (hf : IsExpOrder f η₁ η₂) (hu : u ∈ Ioo (-η₁) η₂)
    (hmeas : AEStronglyMeasurable (fun t ↦ f (u * t)) (volume.restrict (Ioi 0))) :
    SumuduIntegrableAt f u := by
  rcases le_or_gt 0 u with hu_ge | hu_lt
  · exact hf.isExpOrderOnPos.sumuduIntegrableAt ⟨hu_ge, hu.2⟩ hmeas
  · rcases hf with ⟨hη₁, _, Q, _, hneg, _⟩
    rw [sumuduIntegrableAt_iff]
    have hprod : AEStronglyMeasurable (fun t ↦ Real.exp (-t) • f (u * t))
        (volume.restrict (Ioi 0)) :=
      (Continuous.aestronglyMeasurable (by fun_prop)).smul hmeas
    have hrate : 1 + u / η₁ > 0 := by
      have : -η₁ < u := hu.1
      rw [← div_lt_div_iff_of_pos_right hη₁] at this
      linarith [show (-η₁) / η₁ = -1 by field_simp [hη₁.ne']]
    have hdom : IntegrableOn (fun t : ℝ ↦ Q * Real.exp (-(1 + u / η₁) * t)) (Ioi 0) :=
      integrableOn_const_mul_exp_neg_mul hrate
    refine hdom.mono' hprod ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    have hut_le : u * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu_lt.le ht0.le
    have hf_le := hneg (u * t) hut_le
    rw [abs_of_nonpos hut_le] at hf_le
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos (-t)).le]
    calc
      Real.exp (-t) * ‖f (u * t)‖
          ≤ Real.exp (-t) * (Q * Real.exp (-(u * t) / η₁)) :=
        mul_le_mul_of_nonneg_left hf_le (Real.exp_pos _).le
      _ = Q * Real.exp (-(1 + u / η₁) * t) := by
        rw [mul_left_comm, ← Real.exp_add]
        congr 2
        ring

end LaplaceDualityAndGrowth

/-! ### Unit Preservation and Finite-Sum Linearity -/

section UnitAndFiniteSums

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Sumudu transform preserves the constant function $1$: $\mathcal{S}[1](u) = 1$. -/
@[simp, grind =] theorem sumuduTransform_one (u : ℝ) :
    sumuduTransform (1 : ℝ → ℝ) u = 1 :=
  sumuduTransform_const (1 : ℝ) u

/-- `PaperLib.SumuduTransform.SumuduIntegrableAt` is closed under finite sums. -/
theorem sumuduIntegrableAt_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) {u : ℝ}
    (hf : ∀ i ∈ s, SumuduIntegrableAt (f i) u) :
    SumuduIntegrableAt (∑ i ∈ s, f i) u := by
  rw [sumuduIntegrableAt_iff]
  simp only [Finset.sum_apply, Finset.smul_sum]
  exact integrable_finsetSum s fun i hi ↦ (sumuduIntegrableAt_iff (f i) u).mp (hf i hi)

/-- Finite-sum linearity of the Sumudu transform. -/
theorem sumuduTransform_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → E) {u : ℝ}
    (hf : ∀ i ∈ s, SumuduIntegrableAt (f i) u) :
    sumuduTransform (∑ i ∈ s, f i) u = ∑ i ∈ s, sumuduTransform (f i) u := by
  simp only [sumuduTransform_apply, Finset.sum_apply, Finset.smul_sum]
  exact integral_finsetSum s fun i hi ↦ (sumuduIntegrableAt_iff (f i) u).mp (hf i hi)

end UnitAndFiniteSums

/-! ### Power, Monomial, and Exponential Sumudu Formulas -/

section ElementaryTransforms

/-- For $\beta > -1$ and $u > 0$, the power function $t \mapsto t^\beta$ is Sumudu integrable at
$u$. -/
theorem sumuduIntegrableAt_rpow {β u : ℝ} (hβ : -1 < β) (hu : 0 < u) :
    SumuduIntegrableAt (fun t : ℝ ↦ t ^ β) u := by
  rw [sumuduIntegrableAt_iff]
  have hgam : IntegrableOn (fun t : ℝ ↦ (u ^ β) * (t ^ β * Real.exp (-t))) (Ioi 0) :=
    Integrable.const_mul ((integrableOn_rpow_mul_exp_neg_rpow hβ zero_lt_one).congr_fun
      (fun t _ ↦ by simp [Real.rpow_one]) measurableSet_Ioi) (u ^ β)
  refine hgam.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
  simp only [smul_eq_mul, Real.mul_rpow hu.le (le_of_lt ht)]
  ring

/-- Power rule for the Sumudu transform: for $\beta > -1$ and $u > 0$,
$\mathcal{S}[t \mapsto t^\beta](u) = \Gamma(\beta + 1)\,u^\beta$. -/
theorem sumuduTransform_rpow {β u : ℝ} (hβ : -1 < β) (hu : 0 < u) :
    sumuduTransform (fun t : ℝ ↦ t ^ β) u = Real.Gamma (β + 1) * u ^ β := by
  rw [sumuduTransform_apply]
  have heq : EqOn (fun t : ℝ ↦ Real.exp (-t) • (u * t) ^ β)
      (fun t : ℝ ↦ u ^ β * (Real.exp (-t) * t ^ ((β + 1) - 1))) (Ioi 0) := fun t ht ↦ by
    dsimp only
    rw [smul_eq_mul, Real.mul_rpow hu.le (le_of_lt ht), add_sub_cancel_right]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
    ← Real.Gamma_eq_integral (by linarith), mul_comm]

/-- Gamma-normalized power rule for the Sumudu transform: for $\beta > -1$ and $u > 0$,
$\mathcal{S}[t \mapsto t^\beta / \Gamma(\beta + 1)](u) = u^\beta$. -/
theorem sumuduTransform_rpow_div_gamma {β u : ℝ} (hβ : -1 < β) (hu : 0 < u) :
    sumuduTransform (fun t : ℝ ↦ t ^ β / Real.Gamma (β + 1)) u = u ^ β := by
  have hG : Real.Gamma (β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  simp_rw [div_eq_inv_mul]
  rw [sumuduTransform_const_mul, sumuduTransform_rpow hβ hu, ← mul_assoc,
    inv_mul_cancel₀ hG, one_mul]

/-- Every factorial-scaled monomial $t \mapsto t^n / n!$ is Sumudu integrable at every
$u \in \mathbb{R}$. -/
theorem sumuduIntegrableAt_pow_div_factorial (n : ℕ) (u : ℝ) :
    SumuduIntegrableAt (fun t : ℝ ↦ t ^ n / (n.factorial : ℝ)) u := by
  simpa only [div_eq_inv_mul] using (sumuduIntegrableAt_pow n u).const_mul (n.factorial : ℝ)⁻¹

/-- Factorial-normalized monomial rule for the Sumudu transform: for all $n \in \mathbb{N}$ and
$u \in \mathbb{R}$, $\mathcal{S}[t \mapsto t^n / n!](u) = u^n$. -/
@[simp] theorem sumuduTransform_pow_div_factorial (n : ℕ) (u : ℝ) :
    sumuduTransform (fun t : ℝ ↦ t ^ n / (n.factorial : ℝ)) u = u ^ n := by
  have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  simp_rw [div_eq_inv_mul]
  rw [sumuduTransform_const_mul, sumuduTransform_pow n u, ← mul_assoc,
    inv_mul_cancel₀ hfac, one_mul]

/-- The exponential function $t \mapsto \mathrm{e}^{a t}$ is Sumudu integrable at $u$ for all
$a, u \in \mathbb{R}$ satisfying $a u < 1$ (strictly generalizing
`PaperLib.SumuduTransform.sumuduIntegrableAt_exp` beyond $u > 0$). -/
theorem sumuduIntegrableAt_exp_mul {a u : ℝ} (hau : a * u < 1) :
    SumuduIntegrableAt (fun t ↦ Real.exp (a * t)) u := by
  rw [sumuduIntegrableAt_iff]
  have heq : (fun t : ℝ ↦ Real.exp (-t) • Real.exp (a * (u * t))) =
      fun t : ℝ ↦ Real.exp ((a * u - 1) * t) := by
    ext t
    rw [smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  rw [heq]
  exact integrableOn_exp_mul_Ioi (sub_neg.mpr hau) 0

/-- Exponential rule for the Sumudu transform: for all $a, u \in \mathbb{R}$ with $a u < 1$,
$\mathcal{S}[t \mapsto \mathrm{e}^{a t}](u) = (1 - a u)^{-1}$ (strictly generalizing
`PaperLib.SumuduTransform.sumuduTransform_exp` beyond $u > 0$). -/
theorem sumuduTransform_exp_mul {a u : ℝ} (hau : a * u < 1) :
    sumuduTransform (fun t ↦ Real.exp (a * t)) u = (1 - a * u)⁻¹ := by
  rw [sumuduTransform_apply]
  have heq : (fun t : ℝ ↦ Real.exp (-t) • Real.exp (a * (u * t))) =
      fun t : ℝ ↦ Real.exp ((a * u - 1) * t) := by
    ext t
    rw [smul_eq_mul, ← Real.exp_add]
    congr 1
    ring
  rw [heq, integral_exp_mul_Ioi (sub_neg.mpr hau) 0, mul_zero, Real.exp_zero,
    neg_div, div_eq_mul_inv, one_mul, ← inv_neg, neg_sub]

end ElementaryTransforms

/-! ### Lerch-Type Uniqueness on Open Intervals -/

/-- Lerch uniqueness for the Sumudu transform on an open interval $(0, \delta)$: if
$f, g : \mathbb{R} \to \mathbb{R}$ are continuous on $(0, \infty)$, Sumudu integrable for all
$u \in (0, \delta)$ (with $\delta > 0$), and satisfy $\mathcal{S}[f](u) = \mathcal{S}[g](u)$ for
all $u \in (0, \delta)$, then $f(t) = g(t)$ for all $t > 0$. -/
theorem eq_of_sumuduTransform_eq_of_continuousOn {f g : ℝ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    (hf_int : ∀ u ∈ Ioo 0 δ, SumuduIntegrableAt f u)
    (hg_int : ∀ u ∈ Ioo 0 δ, SumuduIntegrableAt g u)
    (hsum : ∀ u ∈ Ioo 0 δ, sumuduTransform f u = sumuduTransform g u) :
    ∀ t > 0, f t = g t := by
  have hu₀ : δ / 2 ∈ Ioo 0 δ := ⟨half_pos hδ, half_lt_self hδ⟩
  exact eqOn_Ioi_of_sumuduTransform_eq hf_cont hg_cont hu₀.1 (hf_int (δ / 2) hu₀)
    (hg_int (δ / 2) hu₀) fun u hu ↦ hsum u ⟨hu.1, hu.2.trans_lt hu₀.2⟩

/-! ### Boundary Decay and Derivative Formulas -/

section Differentiation

/-- Boundary decay for functions of one-sided exponential order: if $f : \mathbb{R} \to E$
satisfies `PaperLib.SumuduTransform.IsExpOrderOnPos f η` and $u \in (0, \eta)$, then
$\mathrm{e}^{-t} \bullet f(u t) \to 0$ as $t \to \infty$. -/
theorem tendsto_exp_neg_smul_of_isExpOrderOnPos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {η u : ℝ} (hf : IsExpOrderOnPos f η) (hu : u ∈ Ioo 0 η) :
    Tendsto (fun t ↦ Real.exp (-t) • f (u * t)) atTop (𝓝 0) := by
  rcases hf with ⟨hη, Q, _, hpos⟩
  have hcu : η⁻¹ * u < 1 := by
    rw [inv_mul_lt_iff₀ hη, mul_one]
    exact hu.2
  exact tendsto_exp_neg_smul_of_expBound (c := η⁻¹)
    (fun x hx ↦ by simpa only [inv_mul_eq_div] using hpos x hx) hu.1 hcu

/-- Convenience specialization of `PaperLib.SumuduTransform.sumuduTransform_deriv` for
`deriv f`. -/
theorem sumuduTransform_deriv_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {u : ℝ} (hu : 0 < u)
    (hf_cont : ContinuousWithinAt f (Ici 0) 0) (hf_diff : DifferentiableOn ℝ f (Ioi 0))
    (hf_int : SumuduIntegrableAt f u) (hf'_int : SumuduIntegrableAt (deriv f) u)
    (hf_tend : Tendsto (fun t ↦ Real.exp (-t) • f (u * t)) atTop (𝓝 0)) :
    sumuduTransform (deriv f) u = u⁻¹ • (sumuduTransform f u - f 0) :=
  sumuduTransform_deriv hu hf_cont
    (fun _ hx ↦ (hf_diff.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt)
    hf_int hf'_int hf_tend

private lemma aesm_comp_mul_right_of_continuousOn {k : ℝ → ℝ} {u : ℝ} (hu : 0 < u)
    (hcont : ContinuousOn k (Ici 0)) :
    AEStronglyMeasurable (fun t ↦ k (u * t)) (volume.restrict (Ioi 0)) := by
  refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
  exact hcont.comp (continuous_const.mul continuous_id).continuousOn fun t ht ↦
    mul_nonneg hu.le ht.le

private lemma aesm_deriv_comp_mul_right {k : ℝ → ℝ} {u : ℝ} :
    AEStronglyMeasurable (fun t ↦ deriv k (u * t)) (volume.restrict (Ioi 0)) :=
  ((measurable_deriv k).comp (measurable_const.mul measurable_id)).aestronglyMeasurable

/-- First-order derivative formula under one-sided exponential order on $[0, \infty)$. -/
theorem sumuduTransform_deriv_of_isExpOrderOnPos {k : ℝ → ℝ} {η u : ℝ}
    (hcont : ContinuousOn k (Ici 0)) (hdiff : DifferentiableOn ℝ k (Ioi 0))
    (hk_ord : IsExpOrderOnPos k η) (hk'_ord : IsExpOrderOnPos (deriv k) η)
    (hu : u ∈ Ioo 0 η) :
    sumuduTransform (deriv k) u = u⁻¹ * (sumuduTransform k u - k 0) :=
  sumuduTransform_deriv_real hu.1 (hcont 0 self_mem_Ici)
    (fun _ hx ↦ (hdiff.differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt)
    (hk_ord.sumuduIntegrableAt ⟨hu.1.le, hu.2⟩ (aesm_comp_mul_right_of_continuousOn hu.1 hcont))
    (hk'_ord.sumuduIntegrableAt ⟨hu.1.le, hu.2⟩ aesm_deriv_comp_mul_right)
    (by simpa only [smul_eq_mul] using tendsto_exp_neg_smul_of_isExpOrderOnPos hk_ord hu)

/-- Higher-order ($n$-th derivative) formula for the Sumudu transform in a real Banach space $E$,
strictly generalizing `PaperLib.SumuduTransform.sumuduTransform_iteratedDeriv_of_expBound` by
requiring only local right-continuity at $0$, pointwise half-line differentiability on
$(0, \infty)$, Sumudu integrability at $u$, and boundary decay
$\mathrm{e}^{-t} \bullet f^{(k)}(u t) \to 0$ rather than global `ContDiff` regularity or uniform
exponential bounds:
$\mathcal{S}[f^{(n)}](u) = (u^n)^{-1} \bullet \left(\mathcal{S}[f](u) -
\sum_{k=0}^{n-1} u^k \bullet f^{(k)}(0)\right)$. -/
theorem sumuduTransform_iteratedDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : ℝ → E} {u : ℝ} (hu : 0 < u) (n : ℕ)
    (hcont : ∀ k < n, ContinuousWithinAt (iteratedDeriv k f) (Ici 0) 0)
    (hderiv : ∀ k < n, ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv k f) (iteratedDeriv (k + 1) f t) t)
    (hint : ∀ k ≤ n, SumuduIntegrableAt (iteratedDeriv k f) u)
    (htend : ∀ k < n, Tendsto (fun t ↦ Real.exp (-t) • iteratedDeriv k f (u * t)) atTop (𝓝 0)) :
    sumuduTransform (iteratedDeriv n f) u =
      (u ^ n)⁻¹ • (sumuduTransform f u -
        ∑ k ∈ Finset.range n, u ^ k • iteratedDeriv k f 0) := by
  induction n with
  | zero =>
    simp [iteratedDeriv_zero]
  | succ m ih =>
    have hm_lt : m < m + 1 := Nat.lt_succ_self m
    have hstep := sumuduTransform_deriv hu
      (hcont m hm_lt) (hderiv m hm_lt)
      (hint m (Nat.le_succ m)) (hint (m + 1) le_rfl) (htend m hm_lt)
    have hih := ih
      (fun k hk ↦ hcont k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hderiv k (Nat.lt_succ_of_lt hk))
      (fun k hk ↦ hint k (Nat.le_succ_of_le hk))
      (fun k hk ↦ htend k (Nat.lt_succ_of_lt hk))
    rw [hstep, hih, Finset.sum_range_succ, pow_succ', mul_inv]
    calc
      u⁻¹ • ((u ^ m)⁻¹ • (sumuduTransform f u -
          ∑ k ∈ Finset.range m, u ^ k • iteratedDeriv k f 0) -
          iteratedDeriv m f 0)
        = (u⁻¹ * (u ^ m)⁻¹) • (sumuduTransform f u -
            ∑ k ∈ Finset.range m, u ^ k • iteratedDeriv k f 0) -
          u⁻¹ • iteratedDeriv m f 0 := by
          rw [smul_sub, ← mul_smul]
      _ = (u⁻¹ * (u ^ m)⁻¹) • (sumuduTransform f u -
            ∑ k ∈ Finset.range m, u ^ k • iteratedDeriv k f 0) -
          (u⁻¹ * (u ^ m)⁻¹) • (u ^ m • iteratedDeriv m f 0) := by
          congr 1
          symm
          rw [smul_smul, mul_assoc, inv_mul_cancel₀ (pow_ne_zero m hu.ne'), mul_one]
      _ = (u⁻¹ * (u ^ m)⁻¹) • (sumuduTransform f u -
            (∑ k ∈ Finset.range m, u ^ k • iteratedDeriv k f 0 +
              u ^ m • iteratedDeriv m f 0)) := by
          rw [← smul_sub, sub_sub]

/-- Higher-order derivative formula under uniform one-sided exponential order on $[0, \infty)$. -/
theorem sumuduTransform_iteratedDeriv_of_isExpOrderOnPos {k : ℝ → ℝ} {η u : ℝ} (n : ℕ)
    (hu : u ∈ Ioo 0 η)
    (hreg : ∀ j < n, ContinuousOn (iteratedDeriv j k) (Ici 0) ∧
      DifferentiableOn ℝ (iteratedDeriv j k) (Ioi 0))
    (hord : ∀ j ≤ n, IsExpOrderOnPos (iteratedDeriv j k) η) :
    sumuduTransform (iteratedDeriv n k) u =
      u⁻¹ ^ n * (sumuduTransform k u - ∑ i ∈ Finset.range n, u ^ i * iteratedDeriv i k 0) := by
  cases n with
  | zero => simp
  | succ m =>
    have hmain := sumuduTransform_iteratedDeriv hu.1 (m + 1)
      (fun j hj ↦ (hreg j hj).1 0 self_mem_Ici)
      (fun j hj t ht ↦ by
        rw [iteratedDeriv_succ]
        exact ((hreg j hj).2.differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt)
      (fun j hj ↦ by
        rcases eq_or_lt_of_le hj with rfl | hlt
        · have hmeas : AEStronglyMeasurable (fun t ↦ iteratedDeriv (m + 1) k (u * t))
              (volume.restrict (Ioi 0)) := by
            rw [iteratedDeriv_succ]
            exact aesm_deriv_comp_mul_right
          exact (hord (m + 1) le_rfl).sumuduIntegrableAt ⟨hu.1.le, hu.2⟩ hmeas
        · exact (hord j hj).sumuduIntegrableAt ⟨hu.1.le, hu.2⟩
            (aesm_comp_mul_right_of_continuousOn hu.1 (hreg j hlt).1))
      (fun j hj ↦ tendsto_exp_neg_smul_of_isExpOrderOnPos (hord j hj.le) hu)
    simpa only [smul_eq_mul, inv_pow] using hmain

end Differentiation

/-! ### Positive and Non-Integrability Sharpness Witnesses -/

/-- Positive benchmark witness: $k(t) = \mathrm{e}^t$ is continuous, nonzero, lies in
`PaperLib.SumuduTransform.IsExpOrder k 1 1`, and is Sumudu integrable at every $u \in (-1, 1)$
with value $(1 - u)^{-1}$. -/
theorem exists_sumuduIntegrableAt :
    ∃ k : ℝ → ℝ, Continuous k ∧ k ≠ 0 ∧ IsExpOrder k 1 1 ∧
      ∀ u ∈ Ioo (-1 : ℝ) 1, SumuduIntegrableAt k u ∧ sumuduTransform k u = (1 - u)⁻¹ := by
  refine ⟨Real.exp, Real.continuous_exp, fun h ↦ absurd (congrFun h 0) (by simp), ?_, ?_⟩
  · refine ⟨one_pos, one_pos, 1, one_pos, fun t ht ↦ ?_, fun t _ ↦ ?_⟩
    · rw [Real.norm_of_nonneg (Real.exp_pos t).le, one_mul, div_one]
      exact Real.exp_le_exp.mpr (le_trans ht (abs_nonneg t))
    · rw [Real.norm_of_nonneg (Real.exp_pos t).le, one_mul, div_one]
  · intro u hu
    have hu1 : 1 * u < 1 := by linarith [hu.2]
    refine ⟨?_, ?_⟩
    · simpa only [one_mul] using sumuduIntegrableAt_exp_mul hu1
    · simpa only [one_mul] using sumuduTransform_exp_mul hu1

/-- Non-integrability sharpness witness: $k(t) = \mathrm{e}^{t^2}$ is continuous, not Sumudu
integrable at $u = 1$, and fails `PaperLib.SumuduTransform.IsExpOrder k η₁ η₂` for all
$\eta_1, \eta_2 > 0$. -/
theorem exists_not_sumuduIntegrableAt :
    ∃ k : ℝ → ℝ, Continuous k ∧ ¬ SumuduIntegrableAt k 1 ∧ ∀ η₁ η₂ : ℝ, ¬ IsExpOrder k η₁ η₂ := by
  let k : ℝ → ℝ := fun t ↦ Real.exp (t ^ 2)
  refine ⟨k, by fun_prop, ?_, ?_⟩
  · intro hint
    rw [sumuduIntegrableAt_iff] at hint
    have hsub : Ioi (1 : ℝ) ⊆ {t : ℝ | 1 ≤ ‖Real.exp (-t) • k (1 * t)‖} := by
      intro t ht
      have ht1 : 1 < t := mem_Ioi.mp ht
      have hexp : 0 ≤ t ^ 2 - t := by nlinarith
      simp only [mem_ofPred_eq, k, one_mul, smul_eq_mul, Real.norm_eq_abs, ← Real.exp_add]
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.one_le_exp (by linarith)
    have hm : volume.restrict (Ioi 0) (Ioi (1 : ℝ)) < ⊤ :=
      lt_of_le_of_lt (measure_mono hsub) (hint.norm.measure_ge_lt_top one_pos)
    rw [Measure.restrict_apply measurableSet_Ioi,
      inter_eq_self_of_subset_left (Ioi_subset_Ioi zero_le_one), Real.volume_Ioi] at hm
    exact absurd hm (by simp)
  · intro η₁ η₂ ⟨_, hη₂, Q, hQ, _, hpos⟩
    set T : ℝ := max (1 / η₂ + 1) (|Real.log Q| + 1)
    have ht_ord := hpos T (by positivity)
    have hT1 : 1 / η₂ + 1 ≤ T := le_max_left _ _
    have hT2 : |Real.log Q| + 1 ≤ T := le_max_right _ _
    have hT_pos : 0 < T := by positivity
    have hpos_T : Real.exp (T ^ 2) ≤ Q * Real.exp (T / η₂) := by
      simpa only [k, Real.norm_of_nonneg (Real.exp_pos _).le] using ht_ord
    have hlog := Real.log_le_log (Real.exp_pos (T ^ 2)) hpos_T
    rw [Real.log_exp, Real.log_mul hQ.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    have h1 : T / η₂ + T ≤ T ^ 2 := by
      calc
        T / η₂ + T = T * (1 / η₂ + 1) := by ring
        _ ≤ T * T := mul_le_mul_of_nonneg_left hT1 hT_pos.le
        _ = T ^ 2 := (sq T).symm
    have h2 : Real.log Q < T := lt_of_le_of_lt (le_abs_self _) (by linarith)
    linarith

end PaperLib.SumuduTransform
