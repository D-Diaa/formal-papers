module

public import PaperLib.NumberTheory.ModularForms.FaberPolynomial
public import PaperLib.NumberTheory.Sieve.Kloosterman
public import TauCeti.Analysis.SpecialFunctions.BesselI

import PaperLib.NumberTheory.ClassFieldHecke.RademacherBessel
import PaperLib.NumberTheory.ClassFieldHecke.RademacherFarey
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Rademacher Circle-Method Expansion for Faber Polynomials in the Modular $j$-Invariant

This module proves Rademacher's weight-$0$ convergent Kloosterman–Bessel expansion for every
positive Fourier coefficient of every Faber polynomial $\Phi_d(j(\tau))$ ($d \ge 1$):
$$
  [q^n]\,\Phi_d(j(\tau))
  = \sum_{c = 1}^{\infty} \frac{2\pi\sqrt{d/n}}{c}\, S(-d, n; c)\,
    I_1\!\left(\frac{4\pi\sqrt{dn}}{c}\right)
  \qquad (d \ge 1,\; n \ge 1).
$$

## Proof outline

Combining the exact Farey–Ford dissection `TauCeti.faberCoeff_eq_sum_farey_ford` from
`PaperLib.NumberTheory.ClassFieldHecke.RademacherFarey` with the Bessel evaluations and
incomplete Kloosterman bounds from `PaperLib.NumberTheory.ClassFieldHecke.RademacherBessel`:

1. **Full-line Bessel evaluation**: extending each Ford-circle arc integral to $(-\infty, \infty)$
   evaluates the principal part to the weight-$0$ Rademacher term via
   `TauCeti.integral_rademacher_pos_eq_besselI` and annihilates every $m \ge 1$ Fourier mode of
   the holomorphic part `TauCeti.faberHoloPart` via
   `TauCeti.integral_rademacher_nonpos_eq_zero`.
2. **Uniform tail cancellation via incomplete Kloosterman sums**: swapping the finite sum over
   $v \in (\mathbb{Z}/c\mathbb{Z})^\times$ inside the remaining left and right tail integrals
   produces incomplete Kloosterman sums over intervals of length $< c$. Applying
   `TauCeti.norm_incompleteKloostermanSum_le`, `TauCeti.integral_Ioi_inv_sq_mul_one_add_sq_le`, and
   `TauCeti.tendsto_rademacher_error_sum` shows that the total remainder tends to $0$ as
   $N \to \infty$.

## Main declarations

- `TauCeti.hasSum_rademacherSubZero_jFaberPoly`
-/

public section

open Complex Filter Finset MeasureTheory Real Set Topology UpperHalfPlane
open scoped BigOperators UpperHalfPlane

namespace TauCeti

/-! ### 1. Mode Kernel, Integrability, and Full-Line Bessel Evaluation -/

private noncomputable def modeKernel (n c : ℕ) (m : ℤ) (s : ℝ) (u : ℝ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * ((s * u : ℝ) : ℂ) +
      (2 * Real.pi * (n : ℝ) : ℂ) / ((c : ℂ) ^ 2 * (1 + Complex.I * ((s * u : ℝ) : ℂ)))) /
    ((c : ℂ) ^ 2 * (1 + Complex.I * ((s * u : ℝ) : ℂ)) ^ 2)

private lemma norm_modeKernel_le {n c : ℕ} (hc : 1 ≤ c) (m : ℤ) {s : ℝ} (hs : s ^ 2 = 1) (u : ℝ) :
    ‖modeKernel n c m s u‖ ≤
      Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹ := by
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hsu2 : (s * u) ^ 2 = u ^ 2 := by rw [mul_pow, hs, one_mul]
  have hnorm1 : ‖(1 : ℂ) + Complex.I * ((s * u : ℝ) : ℂ)‖ ^ 2 = 1 + u ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.I_re, Complex.ofReal_re,
      Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
    nlinarith [hsu2]
  have hre_div :
      (((2 * Real.pi * (n : ℝ) : ℂ) /
          ((c : ℂ) ^ 2 * (1 + Complex.I * ((s * u : ℝ) : ℂ)))).re) ≤ 2 * Real.pi * (n : ℝ) := by
    have hden_ne : (1 : ℂ) + Complex.I * ((s * u : ℝ) : ℂ) ≠ 0 := by
      intro h0; have := congrArg Complex.re h0; simp at this
    have hreal : (((c : ℝ) ^ 2 * (1 + u ^ 2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by positivity)
    have heq :
        (2 * Real.pi * (n : ℝ) : ℂ) / ((c : ℂ) ^ 2 * (1 + Complex.I * ((s * u : ℝ) : ℂ))) =
          ((2 * Real.pi * (n : ℝ) : ℂ) * (1 - Complex.I * ((s * u : ℝ) : ℂ))) /
            (((c : ℝ) ^ 2 * (1 + u ^ 2) : ℝ) : ℂ) := by
      rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) hden_ne)
        hreal]
      push_cast
      have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
      ring_nf
      rw [hsC, Complex.I_sq]
      ring
    rw [heq, Complex.div_ofReal_re]
    have hnum_re :
        ((2 * Real.pi * (n : ℝ) : ℂ) * (1 - Complex.I * ((s * u : ℝ) : ℂ))).re =
          2 * Real.pi * (n : ℝ) := by
      simp [Complex.mul_re, Complex.mul_im]
    rw [hnum_re]
    have hge1 : (1 : ℝ) ≤ (c : ℝ) ^ 2 * (1 + u ^ 2) := by
      have hc1 : (1 : ℝ) ≤ (c : ℝ) ^ 2 := by
        have : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
        nlinarith
      nlinarith [sq_nonneg u]
    exact div_le_self (by positivity) hge1
  simp only [modeKernel, norm_div, Complex.norm_exp, norm_mul, norm_pow, Complex.norm_natCast]
  rw [hnorm1, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [Complex.add_re]
  have hpure : (-2 * Real.pi * Complex.I * (m : ℂ) * ((s * u : ℝ) : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hpure, zero_add]
  exact Real.exp_le_exp.mpr hre_div

private lemma continuous_modeKernel {n c : ℕ} (hc : 1 ≤ c) (m : ℤ) (s : ℝ) :
    Continuous (modeKernel n c m s) := by
  have hden_ne : ∀ u : ℝ, (c : ℂ) ^ 2 * (1 + Complex.I * ((s * u : ℝ) : ℂ)) ≠ 0 := fun u ↦
    mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this
  have hden2_ne : ∀ u : ℝ, (c : ℂ) ^ 2 * (1 + Complex.I * ((s * u : ℝ) : ℂ)) ^ 2 ≠ 0 := fun u ↦
    mul_ne_zero (pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))) (pow_ne_zero 2 fun h0 ↦ by
      have := congrArg Complex.re h0; simp at this)
  have hlin : Continuous fun u : ℝ ↦
      -2 * Real.pi * Complex.I * (m : ℂ) * ((s * u : ℝ) : ℂ) := by fun_prop
  refine Continuous.div ?_ (by fun_prop) hden2_ne
  refine Complex.continuous_exp.comp (hlin.add ?_)
  exact Continuous.div continuous_const (by fun_prop) hden_ne

private lemma integrable_exp_inv_sq_mul_one_add_sq (n c : ℕ) :
    Integrable fun u : ℝ ↦ Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹ := by
  have h1 := integrable_inv_one_add_sq.const_mul
    (Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2)⁻¹)
  refine h1.congr (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [mul_inv, mul_assoc]

private lemma integrable_modeKernel {n c : ℕ} (hc : 1 ≤ c) (m : ℤ) {s : ℝ} (hs : s ^ 2 = 1) :
    Integrable (modeKernel n c m s) :=
  (integrable_exp_inv_sq_mul_one_add_sq n c).mono'
    (continuous_modeKernel hc m s).aestronglyMeasurable
    (Eventually.of_forall (norm_modeKernel_le hc m hs))

private lemma stdExpChar_phase_eq {c : ℕ} [NeZero c] (m : ℤ) (n : ℕ) (v : (ZMod c)ˣ) :
    Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
        (-((((v⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℂ) / (c : ℂ))) *
      Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (((v : ZMod c).val : ℤ) : ℂ) / (c : ℂ)) =
    ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) := by
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  let a : ℤ := -m * ((((v⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ)) - (n : ℤ) * (((v : ZMod c).val : ℤ))
  have ha : (a : ZMod c) = -(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c) := by
    simp only [a, Int.cast_sub, Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [← ha, ZMod.stdExpChar_intCast, CircleMethod.stdExp_def, ← Complex.exp_add]
  congr 1
  simp only [a]
  push_cast
  field_simp [hcC]
  ring

private lemma fordUnitIntegrand_eq_prin_add_tsum {d n c : ℕ} [NeZero c] (hd : 1 ≤ d)
    (v : (ZMod c)ˣ) (u : ℝ) :
    fordUnitIntegrand d n c v u =
      ((Real.exp (2 * Real.pi * (d : ℝ)) : ℝ) : ℂ) *
          ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c (-(d : ℤ)) 1 u +
        ∑' m : ℕ,
          ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
          ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c (m : ℤ) 1 u := by
  let x : ℝ := -((((v⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℝ) / (c : ℝ) - u
  have hxC : (x : ℂ) + Complex.I =
      (-((((v⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℂ) / (c : ℂ) - (u : ℂ)) + Complex.I := by
    simp only [x]; push_cast; rfl
  have hsplit := faberFun_eq_exp_add_faberHoloPart d ⟨(x : ℂ) + Complex.I, by simp⟩
  have htsum := (hasSum_faberHoloPart_on_im_one hd x).tsum_eq
  have hterm_eq : ∀ m : ℤ,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((x : ℂ) + Complex.I)) *
          Complex.exp
            (-2 * Real.pi * Complex.I * (n : ℂ) * (((v : ZMod c).val : ℤ) : ℂ) / (c : ℂ)) *
          Complex.exp ((2 * Real.pi * (n : ℝ) : ℂ) / ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))) /
          ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)) ^ 2) =
        ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ) *
          ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c m 1 u := by
    intro m
    rw [← stdExpChar_phase_eq m n v]
    simp only [modeKernel, one_mul, Complex.ofReal_exp]
    have hfactor :
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((x : ℂ) + Complex.I)) =
          Complex.exp (((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) *
              (-((((v⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℂ) / (c : ℂ))) *
            Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [hxC]
      push_cast
      linear_combination (2 * (Real.pi : ℂ) * (m : ℂ)) * Complex.I_sq
    rw [hfactor]
    have hcombine :
        Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ) +
            (2 * Real.pi * (n : ℝ) : ℂ) / ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))) =
          Complex.exp (-2 * Real.pi * Complex.I * (m : ℂ) * (u : ℂ)) *
            Complex.exp ((2 * Real.pi * (n : ℝ) : ℂ) /
              ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))) :=
      Complex.exp_add _ _
    rw [hcombine]; ring
  rw [fordUnitIntegrand_apply]
  have hEqH : (⟨(-((((v⁻¹ : (ZMod c)ˣ) : ZMod c).val : ℤ) : ℂ) / (c : ℂ) - (u : ℂ)) + Complex.I,
      im_neg_div_sub_add_I _ c u⟩ : ℍ) = ⟨(x : ℂ) + Complex.I, by simp⟩ :=
    UpperHalfPlane.ext hxC.symm
  rw [hEqH, hsplit, ← htsum, add_mul, add_mul, add_div]
  congr 1
  · have hprin := hterm_eq (-(d : ℤ))
    have hrew1 :
        Complex.exp (2 * Real.pi * Complex.I * ((-(d : ℤ) : ℤ) : ℂ) * ((x : ℂ) + Complex.I)) =
          Complex.exp (-2 * Real.pi * Complex.I * (d : ℂ) * ((x : ℂ) + Complex.I)) := by
      congr 1; push_cast; ring
    have hrew2 : (-2 * Real.pi * ((-(d : ℤ) : ℤ) : ℝ)) = 2 * Real.pi * (d : ℝ) := by
      push_cast; ring
    rw [hrew1, hrew2] at hprin
    exact hprin
  · rw [← tsum_mul_right, ← tsum_mul_right, ← tsum_div_const]
    refine tsum_congr fun m ↦ ?_
    have hm := hterm_eq (m : ℤ)
    calc (UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((x : ℂ) + Complex.I)) *
            Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (((v : ZMod c).val : ℤ) : ℂ) /
              (c : ℂ)) *
            Complex.exp ((2 * Real.pi * (n : ℝ) : ℂ) /
              ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))) /
            ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)) ^ 2)
        = (UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            (Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * ((x : ℂ) + Complex.I)) *
              Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (((v : ZMod c).val : ℤ) : ℂ) /
                (c : ℂ)) *
              Complex.exp ((2 * Real.pi * (n : ℝ) : ℂ) /
                ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))) /
              ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)) ^ 2)) := by ring
      _ = (UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            (((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ) *
              ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
              modeKernel n c (m : ℤ) 1 u) := by
            simpa only [Int.cast_natCast] using
              congrArg ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m * ·) hm
      _ = _ := by ring

private lemma summable_integral_norm_holo_modes {d n c : ℕ} [NeZero c] (hd : 1 ≤ d)
    (v : (ZMod c)ˣ) {s : ℝ} (hs : s ^ 2 = 1) (S : Set ℝ) :
    Summable fun m : ℕ ↦
      ∫ u in S,
        ‖((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
          ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c (m : ℤ) s u‖ := by
  have hc : 1 ≤ c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hpi := integrable_exp_inv_sq_mul_one_add_sq n c
  let K : ℝ := ∫ u : ℝ, Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹
  refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
    (fun m ↦ ?_) ((summable_norm_faberHoloPart_coeff_mul_exp hd).mul_right K)
  have hstd : ‖ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c))‖ = 1 :=
    ZMod.norm_stdExpChar c _
  have hpt : ∀ u : ℝ,
      ‖((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
          ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c (m : ℤ) s u‖ ≤
        (‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
            Real.exp (-2 * Real.pi * (m : ℝ))) *
          (Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹) := by
    intro u
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, hstd, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_modeKernel_le hc (m : ℤ) hs u) (by positivity)
  have hint_m : IntegrableOn (fun u : ℝ ↦
      ‖((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
          ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c (m : ℤ) s u‖) S :=
    (((integrable_modeKernel hc (m : ℤ) hs).const_mul _).norm).integrableOn
  calc ∫ u in S,
          ‖((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
              ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
            ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            modeKernel n c (m : ℤ) s u‖
      ≤ ∫ u in S,
          (‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
              Real.exp (-2 * Real.pi * (m : ℝ))) *
            (Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹) :=
        integral_mono hint_m (hpi.const_mul _).integrableOn hpt
    _ = (‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
            Real.exp (-2 * Real.pi * (m : ℝ))) *
          ∫ u in S, Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹ :=
        MeasureTheory.integral_const_mul _ _
    _ ≤ (‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
            Real.exp (-2 * Real.pi * (m : ℝ))) * K :=
        mul_le_mul_of_nonneg_left
          (setIntegral_le_integral hpi (Eventually.of_forall fun _ ↦ by positivity)) (by positivity)

private lemma integrable_fordUnitIntegrand {d n c : ℕ} [NeZero c] (hd : 1 ≤ d) (v : (ZMod c)ˣ) :
    Integrable (fordUnitIntegrand d n c v) := by
  have hc : 1 ≤ c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hpi := integrable_exp_inv_sq_mul_one_add_sq n c
  let C : ℝ := Real.exp (2 * Real.pi * (d : ℝ)) +
    ∑' m : ℕ, ‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
      Real.exp (-2 * Real.pi * (m : ℝ))
  refine (hpi.const_mul C).mono' (continuous_fordUnitIntegrand d n v).aestronglyMeasurable
    (Eventually.of_forall fun u ↦ ?_)
  rw [fordUnitIntegrand_eq_prin_add_tsum hd v u]
  have h1 :
      ‖((Real.exp (2 * Real.pi * (d : ℝ)) : ℝ) : ℂ) *
          ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c (-(d : ℤ)) 1 u‖ ≤
        Real.exp (2 * Real.pi * (d : ℝ)) *
          (Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹) := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ZMod.norm_stdExpChar, mul_one]
    exact mul_le_mul_of_nonneg_left (norm_modeKernel_le hc (-(d : ℤ)) (one_pow 2) u) (by positivity)
  have hsum_bd :
      Summable fun m : ℕ ↦
        (‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
            Real.exp (-2 * Real.pi * (m : ℝ))) *
          (Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹) :=
    (summable_norm_faberHoloPart_coeff_mul_exp hd).mul_right _
  have h2 :
      ‖∑' m : ℕ,
          ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
          ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c (m : ℤ) 1 u‖ ≤
        (∑' m : ℕ, ‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
            Real.exp (-2 * Real.pi * (m : ℝ))) *
          (Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹) := by
    have hpt : ∀ m : ℕ,
        ‖((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
              ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
            ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            modeKernel n c (m : ℤ) 1 u‖ ≤
          (‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
              Real.exp (-2 * Real.pi * (m : ℝ))) *
            (Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹) := fun m ↦ by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, ZMod.norm_stdExpChar, mul_one]
      exact mul_le_mul_of_nonneg_left (norm_modeKernel_le hc (m : ℤ) (one_pow 2) u) (by positivity)
    have hsum_norm : Summable fun m : ℕ ↦
        ‖((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
              ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
            ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            modeKernel n c (m : ℤ) 1 u‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hsum_bd
    exact (norm_tsum_le_tsum_norm hsum_norm).trans
      ((hsum_norm.tsum_le_tsum hpt hsum_bd).trans_eq tsum_mul_right)
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ _ := add_le_add h1 h2
    _ = C * (Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹) := by
        simp only [C]; ring

private lemma sum_integral_fordUnitIntegrand_eq {d n c : ℕ} [NeZero c] (hd : 1 ≤ d) (hn : 1 ≤ n) :
    (∑ v : (ZMod c)ˣ, ∫ u : ℝ, fordUnitIntegrand d n c v u) =
      ((2 * Real.pi * Real.sqrt ((d : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
        (Int.kloostermanSum (-(d : ℤ)) (n : ℤ) c / (c : ℂ)) *
        (Real.besselI 1 (4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / (c : ℝ)) : ℂ) := by
  have hc : 1 ≤ c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hsingle : ∀ v : (ZMod c)ˣ,
      (∫ u : ℝ, fordUnitIntegrand d n c v u) =
        ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          ((2 * Real.pi * Real.sqrt ((d : ℝ) / (n : ℝ)) / (c : ℝ) *
            Real.besselI 1 (4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / (c : ℝ)) : ℝ) : ℂ) := by
    intro v
    have hfun : fordUnitIntegrand d n c v = fun u : ℝ ↦
        ((Real.exp (2 * Real.pi * (d : ℝ)) : ℝ) : ℂ) *
            ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            modeKernel n c (-(d : ℤ)) 1 u +
          ∑' m : ℕ,
            ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
              ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
            ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            modeKernel n c (m : ℤ) 1 u :=
      funext (fordUnitIntegrand_eq_prin_add_tsum hd v)
    have hF_int : ∀ m : ℕ, Integrable fun u : ℝ ↦
        ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
          ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c (m : ℤ) 1 u := fun m ↦
      (integrable_modeKernel hc (m : ℤ) (one_pow 2)).const_mul _
    have hF_sum : Summable fun m : ℕ ↦
        ∫ u : ℝ, ‖((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
          ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c (m : ℤ) 1 u‖ := by
      simpa [Measure.restrict_univ] using
        summable_integral_norm_holo_modes (n := n) hd v (one_pow 2) Set.univ
    have htsum_int : Integrable fun u : ℝ ↦
        ∑' m : ℕ, ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
          ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c (m : ℤ) 1 u := by
      have heq : (fun u : ℝ ↦
          ∑' m : ℕ, ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
              ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
            ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            modeKernel n c (m : ℤ) 1 u) =
          fun u : ℝ ↦ fordUnitIntegrand d n c v u -
            ((Real.exp (2 * Real.pi * (d : ℝ)) : ℝ) : ℂ) *
              ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
              modeKernel n c (-(d : ℤ)) 1 u := by
        ext u; rw [fordUnitIntegrand_eq_prin_add_tsum hd v u]; ring
      rw [heq]
      exact (integrable_fordUnitIntegrand hd v).sub
        ((integrable_modeKernel hc (-(d : ℤ)) (one_pow 2)).const_mul _)
    rw [hfun, MeasureTheory.integral_add
      ((integrable_modeKernel hc (-(d : ℤ)) (one_pow 2)).const_mul _) htsum_int]
    have hholo_zero :
        (∫ u : ℝ, ∑' m : ℕ,
          ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
              ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
            ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            modeKernel n c (m : ℤ) 1 u) = 0 := by
      rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
      have hterm0 : ∀ m : ℕ,
          (∫ u : ℝ,
            ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
                ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
              ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
              modeKernel n c (m : ℤ) 1 u) = 0 := by
        intro m
        have hfactor :
            (∫ u : ℝ,
              ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
                  ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
                ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
                modeKernel n c (m : ℤ) 1 u) =
            ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
                ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) /
                (c : ℂ) ^ 2) *
              ∫ u : ℝ, Complex.exp (((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ) *
                    (1 + Complex.I * (u : ℂ)) +
                  ((2 * Real.pi * (n : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) /
                    (1 + Complex.I * (u : ℂ))) /
                (1 + Complex.I * (u : ℂ)) ^ 2 := by
          rw [← MeasureTheory.integral_const_mul]
          refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
          have h1u : (1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := by
            intro h0; have := congrArg Complex.re h0; simp at this
          simp only [modeKernel, one_mul, Complex.ofReal_exp]
          have hexp :
              Complex.exp (((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ) * (1 + Complex.I * (u : ℂ)) +
                  ((2 * Real.pi * (n : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + Complex.I * (u : ℂ))) =
                Complex.exp (((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ)) *
                  Complex.exp (-2 * Real.pi * Complex.I * ((m : ℤ) : ℂ) * (u : ℂ) +
                    (2 * Real.pi * (n : ℝ) : ℂ) / ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))) := by
            rw [← Complex.exp_add]
            congr 1; push_cast; field_simp [hcC, h1u]; ring
          rw [hexp]; field_simp [hcC, h1u]
        have hm_nonpos : -2 * Real.pi * (m : ℝ) ≤ 0 := by
          nlinarith [Real.pi_pos, Nat.cast_nonneg (α := ℝ) m]
        rw [hfactor, integral_rademacher_nonpos_eq_zero hm_nonpos
          (by positivity : 0 < 2 * Real.pi * (n : ℝ) / (c : ℝ) ^ 2), mul_zero]
      simp only [hterm0, tsum_zero]
    rw [hholo_zero, add_zero]
    have hprin_factor :
        (∫ u : ℝ,
          ((Real.exp (2 * Real.pi * (d : ℝ)) : ℝ) : ℂ) *
            ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            modeKernel n c (-(d : ℤ)) 1 u) =
        (ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) /
            (c : ℂ) ^ 2) *
          ∫ u : ℝ, Complex.exp (((2 * Real.pi * (d : ℝ) : ℝ) : ℂ) * (1 + Complex.I * (u : ℂ)) +
              ((2 * Real.pi * (n : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + Complex.I * (u : ℂ))) /
            (1 + Complex.I * (u : ℂ)) ^ 2 := by
      rw [← MeasureTheory.integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      have h1u : (1 : ℂ) + Complex.I * (u : ℂ) ≠ 0 := by
        intro h0; have := congrArg Complex.re h0; simp at this
      simp only [modeKernel, one_mul, Complex.ofReal_exp]
      have hexp :
          Complex.exp (((2 * Real.pi * (d : ℝ) : ℝ) : ℂ) * (1 + Complex.I * (u : ℂ)) +
              ((2 * Real.pi * (n : ℝ) / (c : ℝ) ^ 2 : ℝ) : ℂ) / (1 + Complex.I * (u : ℂ))) =
            Complex.exp (((2 * Real.pi * (d : ℝ) : ℝ) : ℂ)) *
              Complex.exp (-2 * Real.pi * Complex.I * ((-(d : ℤ) : ℤ) : ℂ) * (u : ℂ) +
                (2 * Real.pi * (n : ℝ) : ℂ) / ((c : ℂ) ^ 2 * (1 + Complex.I * (u : ℂ)))) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; field_simp [hcC, h1u]; ring
      rw [hexp]; field_simp [hcC, h1u]
    rw [hprin_factor, integral_rademacher_pos_eq_besselI
      (by positivity : 0 < 2 * Real.pi * (d : ℝ))
      (by positivity : 0 < 2 * Real.pi * (n : ℝ) / (c : ℝ) ^ 2)]
    have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
    have hsqrt1 : Real.sqrt ((2 * Real.pi * (d : ℝ)) / (2 * Real.pi * (n : ℝ) / (c : ℝ) ^ 2)) =
        (c : ℝ) * Real.sqrt ((d : ℝ) / (n : ℝ)) := by
      rw [show (2 * Real.pi * (d : ℝ)) / (2 * Real.pi * (n : ℝ) / (c : ℝ) ^ 2) =
          (c : ℝ) ^ 2 * ((d : ℝ) / (n : ℝ)) by field_simp [Real.pi_ne_zero, hcR.ne'],
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcR.le]
    have hsqrt2 : 2 * Real.sqrt ((2 * Real.pi * (d : ℝ)) * (2 * Real.pi * (n : ℝ) / (c : ℝ) ^ 2)) =
        4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / (c : ℝ) := by
      have heq : (2 * Real.pi * (d : ℝ)) * (2 * Real.pi * (n : ℝ) / (c : ℝ) ^ 2) =
          (2 * Real.pi / (c : ℝ)) ^ 2 * ((d * n : ℕ) : ℝ) := by
        push_cast; field_simp [hcR.ne']
      rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
      ring
    rw [hsqrt1, hsqrt2]
    push_cast
    field_simp [hcC]
  simp_rw [hsingle, ← Finset.sum_mul]
  have hKsum :
      (∑ v : (ZMod c)ˣ,
          ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c))) =
        Int.kloostermanSum (-(d : ℤ)) (n : ℤ) c := by
    rw [Int.kloostermanSum_eq_sum]
    refine Finset.sum_nbij (fun v : (ZMod c)ˣ ↦ -v⁻¹) (fun _ _ ↦ Finset.mem_univ _)
      (fun v₁ _ v₂ _ h ↦ inv_injective (neg_injective h))
      (fun w _ ↦ ⟨-w⁻¹, Finset.mem_univ _, by simp⟩) (fun v _ ↦ ?_)
    have hinv : ((-v⁻¹ : (ZMod c)ˣ)⁻¹ : (ZMod c)ˣ) = -v := by simp
    rw [hinv]
    simp only [Units.val_neg, Int.cast_neg, Int.cast_natCast]
    congr 1; ring
  rw [hKsum]
  push_cast; ring

private lemma integral_sub_intervalIntegral_eq_tails {f : ℝ → ℂ} (hf : Integrable f)
    {a b : ℝ} (hab : a ≤ b) :
    (∫ u : ℝ, f u) - (∫ u in a..b, f u) =
      (∫ u in Iic a, f u) + (∫ u in Ioi b, f u) := by
  rw [intervalIntegral.integral_of_le hab]
  have hdisj1 : Disjoint (Iic a) (Ioc a b) := Iic_disjoint_Ioc le_rfl
  have hdisj2 : Disjoint (Iic a ∪ Ioc a b) (Ioi b) := by
    rw [Set.disjoint_left]
    rintro u (hu | hu) hb
    · exact not_lt.mpr (hu.trans hab) hb
    · exact not_lt.mpr hu.2 hb
  have hunion : (Iic a ∪ Ioc a b) ∪ Ioi b = Set.univ := by
    ext u; simp only [Set.mem_union, Set.mem_Iic, Set.mem_Ioc, Set.mem_Ioi, Set.mem_univ, iff_true]
    by_cases ha : u ≤ a
    · exact Or.inl (Or.inl ha)
    · by_cases hb : u ≤ b
      · exact Or.inl (Or.inr ⟨lt_of_not_ge ha, hb⟩)
      · exact Or.inr (lt_of_not_ge hb)
  have hfull : (∫ u : ℝ, f u) =
      ((∫ u in Iic a, f u) + (∫ u in Ioc a b, f u)) + (∫ u in Ioi b, f u) := by
    rw [← setIntegral_univ, ← hunion,
      setIntegral_union hdisj2 measurableSet_Ioi hf.integrableOn hf.integrableOn,
      setIntegral_union hdisj1 measurableSet_Ioc hf.integrableOn hf.integrableOn]
  rw [hfull]; ring

/-! ### 2. Uniform Tail Cancellation via Incomplete Kloosterman Sums and Final Theorem -/

private lemma norm_sum_tail_modeKernel_le {n c N : ℕ} [NeZero c] (hn : 1 ≤ n) (hcN : c ≤ N)
    (m : ℤ) {s : ℝ} (hs : s ^ 2 = 1) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ‖∑ v : (ZMod c)ˣ,
        ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          ∫ u in Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)),
            modeKernel n c m s u‖ ≤
      (8 * Real.exp (2 * Real.pi * (n : ℝ)) * Real.sqrt (n : ℝ)) *
        ((N : ℝ)⁻¹ * ((2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) / Real.sqrt (c : ℝ))) := by
  have hc : 1 ≤ c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hcR : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc
  have hNR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (hc.trans hcN)
  let a₀ : ℝ := max 0 ((N : ℝ) / (c : ℝ) - 1)
  have ha₀_le : ∀ v : (ZMod c)ˣ,
      a₀ ≤ (uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ) := by
    intro v
    have hmem := Finset.mem_Icc.mp (uniqueLiftIcc_mem_Icc hc hcN ((ε : ZMod c) * ↑v⁻¹))
    refine max_le (by positivity) ?_
    rw [sub_le_iff_le_add, div_le_iff₀ hcR]
    have h1 : (N : ℝ) ≤ (uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) + (c : ℝ) := by
      exact_mod_cast (by omega : N ≤ uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) + c)
    calc (N : ℝ) ≤ (uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) + (c : ℝ) := h1
      _ = ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ) + 1) * (c : ℝ) := by
          field_simp [hcR.ne']
  have hint_piece : ∀ v : (ZMod c)ˣ,
      IntegrableOn
        (fun u : ℝ ↦
          (if ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)) < u then
            ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c))
          else 0) * modeKernel n c m s u)
        (Ioi a₀) := by
    intro v
    have hmeas : MeasurableSet (Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ))) :=
      measurableSet_Ioi
    have hint := ((integrable_modeKernel (n := n) hc m hs).const_mul
      (ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)))).indicator hmeas
    refine hint.integrableOn.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    by_cases hu : ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)) < u
    · simp [Set.indicator, hu]
    · simp [Set.indicator, hu]
  have hpush :
      (∑ v : (ZMod c)ˣ,
          ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            ∫ u in Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)),
              modeKernel n c m s u) =
        ∫ u in Ioi a₀,
          (∑ v : (ZMod c)ˣ,
            if ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)) < u then
              ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c))
            else 0) * modeKernel n c m s u := by
    have hterm : ∀ v : (ZMod c)ˣ,
        ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            (∫ u in Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)),
              modeKernel n c m s u) =
          ∫ u in Ioi a₀,
            (if ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)) < u then
              ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c))
            else 0) * modeKernel n c m s u := by
      intro v
      rw [← MeasureTheory.integral_const_mul,
        ← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
      have hle := ha₀_le v
      by_cases hu : ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)) < u
      · have hu0 : a₀ < u := lt_of_le_of_lt hle hu
        simp [Set.indicator, hu, hu0]
      · by_cases hu0 : a₀ < u <;> simp [Set.indicator, hu, hu0]
    simp_rw [hterm]
    rw [← MeasureTheory.integral_finsetSum Finset.univ fun v _ ↦ hint_piece v]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hpush]
  have hinner_bd : ∀ u ∈ Ioi a₀,
      ‖(∑ v : (ZMod c)ˣ,
          if ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)) < u then
            ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c))
          else 0)‖ ≤
        (2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) *
          Real.sqrt (n : ℝ) * Real.sqrt (c : ℝ) := by
    intro u _
    let εu : (ZMod c)ˣ := if ε = 1 then 1 else -1
    have hεu_val : (εu : ZMod c) = (ε : ZMod c) := by
      rcases hε with rfl | rfl <;> simp [εu]
    have hεu_inv : εu⁻¹ = εu := by rcases hε with rfl | rfl <;> simp [εu]
    let L : ℤ := ((N - c + 1 : ℕ) : ℤ)
    let R : ℤ := min (N : ℤ) (⌈(c : ℝ) * u⌉ - 1)
    have hLR : R - L < (c : ℤ) := by
      have hRle : R ≤ (N : ℤ) := min_le_left _ _
      omega
    have heq_inc :
        (∑ v : (ZMod c)ˣ,
            if ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)) < u then
              ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c))
            else 0) =
          ∑ x ∈ Finset.Icc L R, ∑ w : (ZMod c)ˣ,
            if (x : ZMod c) = (w : ZMod c) then
              ZMod.stdExpChar c
                (((-(ε * m) : ℤ) : ZMod c) * (w : ZMod c) +
                  ((-(ε * n) : ℤ) : ZMod c) * ↑w⁻¹)
            else 0 := by
      have hbij1 :
          (∑ v : (ZMod c)ˣ,
              if ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)) < u then
                ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c))
              else 0) =
            ∑ w : (ZMod c)ˣ,
              if ((uniqueLiftIcc N c (w : ZMod c) : ℝ) / (c : ℝ)) < u then
                ZMod.stdExpChar c
                  (((-(ε * m) : ℤ) : ZMod c) * (w : ZMod c) +
                    ((-(ε * n) : ℤ) : ZMod c) * ↑w⁻¹)
              else 0 := by
        refine Finset.sum_nbij (fun v : (ZMod c)ˣ ↦ εu * v⁻¹) (fun _ _ ↦ Finset.mem_univ _)
          (fun v₁ _ v₂ _ h ↦ inv_injective (mul_left_cancel h))
          (fun w _ ↦ ⟨w⁻¹ * εu, Finset.mem_univ _, by
            dsimp only
            rw [mul_inv_rev, inv_inv, ← mul_assoc, mul_inv_cancel, one_mul]⟩)
          (fun v _ ↦ ?_)
        have h1 : ((εu * v⁻¹ : (ZMod c)ˣ) : ZMod c) = (ε : ZMod c) * ↑v⁻¹ := by
          simp [hεu_val]
        have h2 :
            (((εu * v⁻¹ : (ZMod c)ˣ)⁻¹ : (ZMod c)ˣ) : ZMod c) = (v : ZMod c) * (ε : ZMod c) := by
          rw [mul_inv_rev, inv_inv, hεu_inv]; simp [hεu_val]
        rw [h1, h2]
        congr 1
        congr 1
        rcases hε with rfl | rfl <;> simp <;> ring
      rw [hbij1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      set y : ℕ := uniqueLiftIcc N c (w : ZMod c)
      have hy_mem := Finset.mem_Icc.mp (uniqueLiftIcc_mem_Icc hc hcN (w : ZMod c))
      have hy_cast : (y : ZMod c) = (w : ZMod c) := uniqueLiftIcc_cast_zmod hcN (w : ZMod c)
      by_cases hyu : ((y : ℝ) / (c : ℝ)) < u
      · rw [ite_eq_left hyu]
        have hy_lt : (y : ℤ) < ⌈(c : ℝ) * u⌉ := by
          rw [Int.lt_ceil]
          have hmul := (div_lt_iff₀ hcR).mp hyu
          simpa [mul_comm] using hmul
        have hy_Icc : (y : ℤ) ∈ Finset.Icc L R := by
          rw [Finset.mem_Icc]
          refine ⟨Int.ofNat_le.mpr hy_mem.1, le_min (Int.ofNat_le.mpr hy_mem.2) (by omega)⟩
        symm
        rw [Finset.sum_eq_single (y : ℤ)]
        · simp [hy_cast]
        · intro x hx hxy
          refine ite_eq_right fun hxw ↦ hxy ?_
          rw [Finset.mem_Icc] at hx
          have hx_nn : 0 ≤ x := by omega
          have hx_nat : x.toNat ∈ Finset.Icc (N - c + 1) N := by
            have hRle : R ≤ (N : ℤ) := min_le_left _ _
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hx_cast : (x.toNat : ZMod c) = (w : ZMod c) := by
            rw [← Int.cast_natCast, Int.toNat_of_nonneg hx_nn, hxw]
          have hx_eq := eq_uniqueLiftIcc_of_mem_Icc hcN hx_nat hx_cast
          omega
        · exact fun hnot ↦ False.elim (hnot hy_Icc)
      · rw [ite_eq_right hyu]
        symm
        refine Finset.sum_eq_zero fun x hx ↦ ite_eq_right fun hxw ↦ hyu ?_
        rw [Finset.mem_Icc] at hx
        have hRle : R ≤ (N : ℤ) := min_le_left _ _
        have hx_nn : 0 ≤ x := by omega
        have hx_nat : x.toNat ∈ Finset.Icc (N - c + 1) N :=
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        have hx_cast : (x.toNat : ZMod c) = (w : ZMod c) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hx_nn, hxw]
        have hx_eq := eq_uniqueLiftIcc_of_mem_Icc hcN hx_nat hx_cast
        have hx_lt_ceil : x < ⌈(c : ℝ) * u⌉ := by
          have : x ≤ ⌈(c : ℝ) * u⌉ - 1 := hx.2.trans (min_le_right _ _)
          omega
        have hx_real : (x : ℝ) < (c : ℝ) * u := Int.lt_ceil.mp hx_lt_ceil
        have hy_real : (y : ℝ) = (x : ℝ) := by
          have : (y : ℤ) = x := by omega
          exact_mod_cast this
        rw [div_lt_iff₀ hcR, hy_real]
        linarith
    rw [heq_inc]
    have hεn_ne : -(ε * (n : ℤ)) ≠ 0 := by rcases hε with rfl | rfl <;> omega
    have hεn_abs : (-(ε * (n : ℤ))).natAbs = n := by
      rcases hε with rfl | rfl <;> simp
    have hbd := norm_incompleteKloostermanSum_le (c := c) (m := -(ε * m)) (n := -(ε * (n : ℤ)))
      hεn_ne hLR
    rwa [hεn_abs] at hbd
  let B : ℝ := (2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) *
    Real.sqrt (n : ℝ) * Real.sqrt (c : ℝ)
  have hB_nn : 0 ≤ B := by
    have hc1 : (1 : ℝ) ≤ (c : ℝ) := by exact_mod_cast hc
    have hlog0 : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg hc1
    positivity
  have hdom_int : IntegrableOn (fun u : ℝ ↦ ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹) (Ioi a₀) := by
    have h1 := integrable_inv_one_add_sq.const_mul (((c : ℝ) ^ 2)⁻¹)
    exact (h1.congr (Eventually.of_forall fun u ↦ (mul_inv _ _).symm)).integrableOn
  have hint_norm : IntegrableOn (fun u : ℝ ↦
      ‖(∑ v : (ZMod c)ˣ,
          if ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)) < u then
            ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c))
          else 0) * modeKernel n c m s u‖) (Ioi a₀) := by
    have hsum_int : IntegrableOn (fun u : ℝ ↦
        ∑ v : (ZMod c)ˣ,
          (if ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)) < u then
            ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c))
          else 0) * modeKernel n c m s u) (Ioi a₀) :=
      integrable_finsetSum Finset.univ fun v _ ↦ hint_piece v
    exact (hsum_int.congr_fun (fun u _ ↦ (Finset.sum_mul _ _ _).symm) measurableSet_Ioi).norm
  have hmono :
      (∫ u in Ioi a₀,
          ‖(∑ v : (ZMod c)ˣ,
              if ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)) < u then
                ZMod.stdExpChar c (-(m : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c))
              else 0) * modeKernel n c m s u‖) ≤
        (B * Real.exp (2 * Real.pi * (n : ℝ))) *
          ∫ u in Ioi a₀, ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹ := by
    rw [← MeasureTheory.integral_const_mul]
    refine setIntegral_mono_on hint_norm (hdom_int.const_mul _) measurableSet_Ioi fun u hu ↦ ?_
    rw [norm_mul]
    calc ‖∑ v : (ZMod c)ˣ, _‖ * ‖modeKernel n c m s u‖
        ≤ B * (Real.exp (2 * Real.pi * (n : ℝ)) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹) :=
          mul_le_mul (hinner_bd u hu) (norm_modeKernel_le hc m hs u) (norm_nonneg _) hB_nn
      _ = (B * Real.exp (2 * Real.pi * (n : ℝ))) * ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹ := by ring
  have htail := integral_Ioi_inv_sq_mul_one_add_sq_le hc hcN
  calc ‖∫ u in Ioi a₀, _‖
      ≤ ∫ u in Ioi a₀, ‖_‖ := norm_integral_le_integral_norm _
    _ ≤ (B * Real.exp (2 * Real.pi * (n : ℝ))) *
          ∫ u in Ioi a₀, ((c : ℝ) ^ 2 * (1 + u ^ 2))⁻¹ := hmono
    _ ≤ (B * Real.exp (2 * Real.pi * (n : ℝ))) * (8 / ((c : ℝ) * (N : ℝ))) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ = (8 * Real.exp (2 * Real.pi * (n : ℝ)) * Real.sqrt (n : ℝ)) *
          ((N : ℝ)⁻¹ *
            ((2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) / Real.sqrt (c : ℝ))) := by
        simp only [B]
        field_simp [hcR.ne', hNR.ne']
        rw [Real.sq_sqrt hcR.le]

private lemma norm_sum_tail_fordUnitIntegrand_le {d n c N : ℕ} [NeZero c] (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hcN : c ≤ N) {s : ℝ} (hs : s ^ 2 = 1) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    ‖∑ v : (ZMod c)ˣ,
        ∫ u in Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)),
          fordUnitIntegrand d n c v (s * u)‖ ≤
      ((Real.exp (2 * Real.pi * (d : ℝ)) +
          ∑' m : ℕ, ‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
            Real.exp (-2 * Real.pi * (m : ℝ))) *
        (8 * Real.exp (2 * Real.pi * (n : ℝ)) * Real.sqrt (n : ℝ))) *
      ((N : ℝ)⁻¹ * ((2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) / Real.sqrt (c : ℝ))) := by
  have hc : 1 ≤ c := Nat.pos_of_ne_zero (NeZero.ne c)
  have hmode_s : ∀ (m : ℤ) (u : ℝ), modeKernel n c m 1 (s * u) = modeKernel n c m s u :=
    fun m u ↦ by
    simp [modeKernel]
  have hsplit_v : ∀ v : (ZMod c)ˣ,
      (∫ u in Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)),
          fordUnitIntegrand d n c v (s * u)) =
        ((Real.exp (2 * Real.pi * (d : ℝ)) : ℝ) : ℂ) *
            (ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
              ∫ u in Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)),
                modeKernel n c (-(d : ℤ)) s u) +
          ∑' m : ℕ,
            ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
              ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
            (ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
              ∫ u in Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)),
                modeKernel n c (m : ℤ) s u) := by
    intro v
    set S : Set ℝ := Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ))
    have hfun : (fun u : ℝ ↦ fordUnitIntegrand d n c v (s * u)) = fun u : ℝ ↦
        ((Real.exp (2 * Real.pi * (d : ℝ)) : ℝ) : ℂ) *
            ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            modeKernel n c (-(d : ℤ)) s u +
          ∑' m : ℕ,
            ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
              ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
            ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            modeKernel n c (m : ℤ) s u := by
      ext u
      rw [fordUnitIntegrand_eq_prin_add_tsum hd v (s * u), hmode_s]
      congr 1
      exact tsum_congr fun m ↦ by rw [hmode_s]
    have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
    have hint_all : IntegrableOn (fun u : ℝ ↦ fordUnitIntegrand d n c v (s * u)) S :=
      ((integrable_fordUnitIntegrand hd v).comp_mul_left' hs_ne).integrableOn
    have hint_prin : IntegrableOn (fun u : ℝ ↦
        ((Real.exp (2 * Real.pi * (d : ℝ)) : ℝ) : ℂ) *
          ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c (-(d : ℤ)) s u) S :=
      ((integrable_modeKernel hc (-(d : ℤ)) hs).const_mul _).integrableOn
    have hint_tsum : IntegrableOn (fun u : ℝ ↦
        ∑' m : ℕ, ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
          ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
          modeKernel n c (m : ℤ) s u) S := by
      have heq : (fun u : ℝ ↦
          ∑' m : ℕ, ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
              ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
            ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            modeKernel n c (m : ℤ) s u) = fun u : ℝ ↦
          fordUnitIntegrand d n c v (s * u) -
            ((Real.exp (2 * Real.pi * (d : ℝ)) : ℝ) : ℂ) *
              ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
              modeKernel n c (-(d : ℤ)) s u := by
        ext u; rw [congrFun hfun u]; ring
      rw [heq]; exact hint_all.sub hint_prin
    rw [hfun, MeasureTheory.integral_add hint_prin hint_tsum]
    congr 1
    · rw [MeasureTheory.integral_const_mul, mul_assoc]
    · have hF_int : ∀ m : ℕ, IntegrableOn (fun u : ℝ ↦
          ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
              ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
            ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            modeKernel n c (m : ℤ) s u) S := fun m ↦
        ((integrable_modeKernel hc (m : ℤ) hs).const_mul _).integrableOn
      have hF_sum := summable_integral_norm_holo_modes (n := n) hd v hs S
      rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
      refine tsum_congr fun m ↦ ?_
      rw [MeasureTheory.integral_const_mul, mul_assoc]
  have hsum_v_summable : ∀ v : (ZMod c)ˣ, Summable fun m : ℕ ↦
      ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
        ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
      (ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
        ∫ u in Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)),
          modeKernel n c (m : ℤ) s u) := by
    intro v
    have hF_sum := summable_integral_norm_holo_modes (n := n) hd v hs
      (Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)))
    refine Summable.of_norm_bounded hF_sum fun m ↦ ?_
    rw [← mul_assoc, ← MeasureTheory.integral_const_mul]
    exact norm_integral_le_integral_norm _
  simp_rw [hsplit_v]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← Summable.tsum_finsetSum (fun v _ ↦ hsum_v_summable v)]
  let E : ℝ := (8 * Real.exp (2 * Real.pi * (n : ℝ)) * Real.sqrt (n : ℝ)) *
    ((N : ℝ)⁻¹ * ((2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) / Real.sqrt (c : ℝ)))
  have hprin_bd :
      ‖((Real.exp (2 * Real.pi * (d : ℝ)) : ℝ) : ℂ) *
          ∑ v : (ZMod c)ˣ,
            ZMod.stdExpChar c (-((-(d : ℤ) : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
              ∫ u in Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)),
                modeKernel n c (-(d : ℤ)) s u‖ ≤
        Real.exp (2 * Real.pi * (d : ℝ)) * E := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left
      (norm_sum_tail_modeKernel_le hn hcN (-(d : ℤ)) hs hε) (Real.exp_pos _).le
  have hholo_pt : ∀ m : ℕ,
      ‖∑ v : (ZMod c)ˣ,
          ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
          (ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            ∫ u in Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)),
              modeKernel n c (m : ℤ) s u)‖ ≤
        (‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
          Real.exp (-2 * Real.pi * (m : ℝ))) * E := by
    intro m
    rw [← Finset.mul_sum, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_left
      (norm_sum_tail_modeKernel_le hn hcN (m : ℤ) hs hε) (by positivity)
  have hsum_bd : Summable fun m : ℕ ↦
      (‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
        Real.exp (-2 * Real.pi * (m : ℝ))) * E :=
    (summable_norm_faberHoloPart_coeff_mul_exp hd).mul_right E
  have hsum_norm : Summable fun m : ℕ ↦
      ‖∑ v : (ZMod c)ˣ,
          ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
          (ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            ∫ u in Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)),
              modeKernel n c (m : ℤ) s u)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hholo_pt hsum_bd
  have hholo_bd :
      ‖∑' m : ℕ, ∑ v : (ZMod c)ˣ,
          ((UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m *
            ((Real.exp (-2 * Real.pi * (m : ℝ)) : ℝ) : ℂ)) *
          (ZMod.stdExpChar c (-((m : ℤ) : ZMod c) * ↑v⁻¹ - (n : ZMod c) * (v : ZMod c)) *
            ∫ u in Ioi ((uniqueLiftIcc N c ((ε : ZMod c) * ↑v⁻¹) : ℝ) / (c : ℝ)),
              modeKernel n c (m : ℤ) s u)‖ ≤
        (∑' m : ℕ, ‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
          Real.exp (-2 * Real.pi * (m : ℝ))) * E :=
    (norm_tsum_le_tsum_norm hsum_norm).trans
      ((hsum_norm.tsum_le_tsum hholo_pt hsum_bd).trans_eq tsum_mul_right)
  calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ Real.exp (2 * Real.pi * (d : ℝ)) * E +
          (∑' m : ℕ, ‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
            Real.exp (-2 * Real.pi * (m : ℝ))) * E := add_le_add hprin_bd hholo_bd
    _ = ((Real.exp (2 * Real.pi * (d : ℝ)) +
          ∑' m : ℕ, ‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
            Real.exp (-2 * Real.pi * (m : ℝ))) *
        (8 * Real.exp (2 * Real.pi * (n : ℝ)) * Real.sqrt (n : ℝ))) *
      ((N : ℝ)⁻¹ * ((2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) / Real.sqrt (c : ℝ))) := by
        simp only [E]; ring

/-- **Rademacher's weight-$0$ Kloosterman–Bessel expansion for Faber polynomials in $j$**:
for all integers $d \ge 1$ and $n \ge 1$, the $n$-th Fourier coefficient of $\Phi_d(j(\tau))$
equals the unconditionally convergent series
$$
  \sum_{c = 1}^{\infty} \frac{2\pi\sqrt{d/n}}{c}\, S(-d, n; c)\,
    I_1\!\left(\frac{4\pi\sqrt{dn}}{c}\right).
$$ -/
theorem hasSum_rademacherSubZero_jFaberPoly (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n) :
    HasSum
      (fun c : ℕ ↦
        ((2 * Real.pi * Real.sqrt ((d : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
          (Int.kloostermanSum (-(d : ℤ)) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
          (Real.besselI 1
            (4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ))
      ((UpperHalfPlane.laurentQExpansion 1
          (fun τ : ℍ ↦ Polynomial.aeval (TauCeti.ModularForm.j τ)
            (ModularForm.jFaberPoly d))).coeff (n : ℤ)) := by
  rw [(summable_rademacherSubZero hd hn).hasSum_iff_tendsto_nat]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let K : ℝ := 2 *
    ((Real.exp (2 * Real.pi * (d : ℝ)) +
        ∑' m : ℕ, ‖(UpperHalfPlane.qExpansion 1 (faberHoloPart d)).coeff m‖ *
          Real.exp (-2 * Real.pi * (m : ℝ))) *
      (8 * Real.exp (2 * Real.pi * (n : ℝ)) * Real.sqrt (n : ℝ)))
  have hupper : Tendsto (fun N : ℕ ↦
      K * (((N : ℝ))⁻¹ * ∑ c ∈ Finset.Icc 1 N,
        (2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) / Real.sqrt (c : ℝ)))
      atTop (𝓝 0) := by
    simpa using tendsto_rademacher_error_sum.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hupper
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hfull_eq :
      (∑ c ∈ Finset.range N,
          ((2 * Real.pi * Real.sqrt ((d : ℝ) / (n : ℝ)) : ℝ) : ℂ) *
            (Int.kloostermanSum (-(d : ℤ)) (n : ℤ) (c + 1) / ((c + 1 : ℕ) : ℂ)) *
            (Real.besselI 1
              (4 * Real.pi * Real.sqrt ((d * n : ℕ) : ℝ) / ((c + 1 : ℕ) : ℝ)) : ℂ)) =
        ∑ c ∈ Finset.range N, ∑ v : (ZMod (c + 1))ˣ, ∫ u : ℝ, fordUnitIntegrand d n (c + 1) v u :=
    Finset.sum_congr rfl fun c _ ↦ (sum_integral_fordUnitIntegrand_eq hd hn).symm
  have hfn :
      (fun τ : ℍ ↦ Polynomial.aeval (TauCeti.ModularForm.j τ) (ModularForm.jFaberPoly d)) =
        faberFun d := funext fun τ ↦ (faberFun_apply d τ).symm
  rw [hfn, hfull_eq, faberCoeff_eq_sum_farey_ford hd hn hN, ← Finset.sum_sub_distrib]
  have hdiff_c : ∀ c ∈ Finset.range N,
      (∑ v : (ZMod (c + 1))ˣ, ∫ u : ℝ, fordUnitIntegrand d n (c + 1) v u) -
        (∑ v : (ZMod (c + 1))ˣ,
          ∫ u in (-(uniqueLiftIcc N (c + 1) ↑v⁻¹ : ℝ) / ((c + 1 : ℕ) : ℝ))..
              ((uniqueLiftIcc N (c + 1) (-↑v⁻¹) : ℝ) / ((c + 1 : ℕ) : ℝ)),
            fordUnitIntegrand d n (c + 1) v u) =
      (∑ v : (ZMod (c + 1))ˣ,
          ∫ u in Ioi ((uniqueLiftIcc N (c + 1) ((1 : ℤ) * ↑v⁻¹) : ℝ) / ((c + 1 : ℕ) : ℝ)),
            fordUnitIntegrand d n (c + 1) v ((-1 : ℝ) * u)) +
      (∑ v : (ZMod (c + 1))ˣ,
          ∫ u in Ioi ((uniqueLiftIcc N (c + 1) ((-1 : ℤ) * ↑v⁻¹) : ℝ) / ((c + 1 : ℕ) : ℝ)),
            fordUnitIntegrand d n (c + 1) v ((1 : ℝ) * u)) := by
    intro c _
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hab : -(uniqueLiftIcc N (c + 1) ↑v⁻¹ : ℝ) / ((c + 1 : ℕ) : ℝ) ≤
        (uniqueLiftIcc N (c + 1) (-↑v⁻¹) : ℝ) / ((c + 1 : ℕ) : ℝ) := by
      have h1 : -(uniqueLiftIcc N (c + 1) ↑v⁻¹ : ℝ) / ((c + 1 : ℕ) : ℝ) ≤ 0 := by
        rw [neg_div]; exact neg_nonpos.mpr (by positivity)
      exact h1.trans (by positivity)
    rw [integral_sub_intervalIntegral_eq_tails (integrable_fordUnitIntegrand hd v) hab]
    congr 1
    · rw [neg_div, ← integral_comp_neg_Ioi]
      simp only [Int.cast_one, one_mul, neg_one_mul]
    · simp only [Int.cast_neg, Int.cast_one, neg_one_mul, one_mul]
  rw [Finset.sum_congr rfl hdiff_c]
  have hIcc_sum :
      (∑ c ∈ Finset.range N,
          K * ((N : ℝ)⁻¹ * ((2 * Real.log ((c + 1 : ℕ) : ℝ) + 4) *
            ((c + 1).divisors.card : ℝ) / Real.sqrt ((c + 1 : ℕ) : ℝ)))) =
        K * (((N : ℝ))⁻¹ * ∑ c ∈ Finset.Icc 1 N,
          (2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) / Real.sqrt (c : ℝ)) := by
    simp_rw [← mul_assoc, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_nbij (fun c ↦ c + 1)
      (fun c hc ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos c, Nat.succ_le_of_lt (Finset.mem_range.mp hc)⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun c hc ↦ ⟨c - 1, Finset.mem_coe.mpr (Finset.mem_range.mpr
        (by have := Finset.mem_Icc.mp (Finset.mem_coe.mp hc); omega)),
        by have := Finset.mem_Icc.mp (Finset.mem_coe.mp hc); dsimp; omega⟩)
      (fun _ _ ↦ rfl)
  calc ‖∑ c ∈ Finset.range N, _‖
      ≤ ∑ c ∈ Finset.range N,
          ‖(∑ v : (ZMod (c + 1))ˣ,
              ∫ u in Ioi ((uniqueLiftIcc N (c + 1) ((1 : ℤ) * ↑v⁻¹) : ℝ) / ((c + 1 : ℕ) : ℝ)),
                fordUnitIntegrand d n (c + 1) v ((-1 : ℝ) * u)) +
           (∑ v : (ZMod (c + 1))ˣ,
              ∫ u in Ioi ((uniqueLiftIcc N (c + 1) ((-1 : ℤ) * ↑v⁻¹) : ℝ) / ((c + 1 : ℕ) : ℝ)),
                fordUnitIntegrand d n (c + 1) v ((1 : ℝ) * u))‖ := norm_sum_le _ _
    _ ≤ ∑ c ∈ Finset.range N,
          K * ((N : ℝ)⁻¹ * ((2 * Real.log ((c + 1 : ℕ) : ℝ) + 4) *
            ((c + 1).divisors.card : ℝ) / Real.sqrt ((c + 1 : ℕ) : ℝ))) := by
        refine Finset.sum_le_sum fun c hc ↦ ?_
        have hcN : c + 1 ≤ N := Nat.succ_le_of_lt (Finset.mem_range.mp hc)
        have hL := norm_sum_tail_fordUnitIntegrand_le (c := c + 1) hd hn hcN
          (s := -1) (by norm_num) (ε := 1) (Or.inl rfl)
        have hR := norm_sum_tail_fordUnitIntegrand_le (c := c + 1) hd hn hcN
          (s := 1) (by norm_num) (ε := -1) (Or.inr rfl)
        calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
          _ ≤ _ := add_le_add hL hR
          _ = K * ((N : ℝ)⁻¹ * ((2 * Real.log ((c + 1 : ℕ) : ℝ) + 4) *
                ((c + 1).divisors.card : ℝ) / Real.sqrt ((c + 1 : ℕ) : ℝ))) := by
              simp only [K]; ring
    _ = K * (((N : ℝ))⁻¹ * ∑ c ∈ Finset.Icc 1 N,
          (2 * Real.log (c : ℝ) + 4) * (c.divisors.card : ℝ) / Real.sqrt (c : ℝ)) := hIcc_sum

end TauCeti
