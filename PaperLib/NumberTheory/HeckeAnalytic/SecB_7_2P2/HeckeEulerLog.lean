/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
public import PaperLib.NumberTheory.HeckeAnalytic.SecB_7_2P2.UniformNewman
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Counting
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.PrimeSum
public import TauCeti.NumberTheory.LFunctions.Mertens

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.NumberTheory.EulerProduct.ExpLog
import Mathlib.NumberTheory.LSeries.Deriv
import TauCeti.Analysis.Complex.BranchLogRoot
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Tail
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.Basic
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Shift
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Splitting

/-!
# Hecke Euler-Product Logarithms, Higher-Power Tails, and Unitary Dichotomy

This module builds the arithmetic-analytic bridge for Section B.7.2 on a number field `K` and a
unitary Hecke character `χ : HeckeCharacter K` (`χ.shift = 0`), using verbatim PaperLib/TauCeti
carriers:

1. **Dichotomy of unitary Hecke characters on `C_K¹`** (`isTrivialOnNormOne_iff_exists_normPow`):
   a unitary Hecke character `χ` is trivial on the compact norm-one idele class group
   `IdeleClassGroup.normOne K` if and only if there exists a unique `t₀ : ℝ` such that
   `χ = HeckeCharacter.normPow K (-(I * t₀))`.
2. **Euler-logarithm coefficients of a unitary ideal weight** (`unitaryEulerLogCoeff w n`):
   `w.1 A / (primePowerExponent A : ℂ)` summed over prime-power ideals `A` of norm `n`, which
   satisfies `‖unitaryEulerLogCoeff w n‖ ≤ [K : ℚ]` (uniformly bounded in `n`), has
   `LSeriesHasSum` equal to `w.1.primePowSum s` on `1 < s.re`, and satisfies
   `exp (w.1.primePowSum s) = LSeries (normCoeff K w.toIdealArithmeticFunction) s`.
3. **Absolute convergence and uniform bounds for the higher-prime-power tail `H_x(s)`**:
   for `w : UnitaryIdealWeight K`, `x : ℝ`, and `s : ℂ` with `1 ≤ s.re`:
   - `higherPrimePowerLogSum w s`: `∑'_{v, k} w(v)^{k+2} / ((k + 2) * N(v)^{(k+2)s})`,
     absolutely convergent and uniformly bounded on `1 ≤ s.re`.
   - `higherPrimePowerLogTail w x s`: the tail `H_x(s) = -∑_{N(v) < x, N(v)^{k+2} ≥ x} w(v)^{k+2} /
     ((k + 2) * N(v)^{(k+2)s})`, which converges to `0` uniformly on `{s | 1 ≤ s.re}` as `x → ∞`.
4. **Partial Euler products and prime sums on the 1-line**:
   - `partialPrimeSum w x s = ∑_{N(v) < x} w(v) / N(v)^s`
   - `partialEulerFactorInv w x s = ∏_{N(v) < x} (1 - w(v) / N(v)^s)` (the function `E_{f,x}(s, χ)`)
   - `partialEulerProd w x s = ∏_{N(v) < x} (1 - w(v) / N(v)^s)⁻¹` (the reciprocal partial product)
   - Exact logarithmic identity `partialEulerFactorInv_eq_exp` relating `E_{f,x}(s, w)` to
     `partialPrimePowerLogSum` and `higherPrimePowerLogTail`.

## Main declarations

- `TauCeti.LFunctions.isTrivialOnNormOne_iff_exists_normPow`,
  `TauCeti.LFunctions.existsUnique_normPow_of_trivial_on_normOne`: characterization of unitary
  Hecke characters trivial on `C_K¹`.
- `TauCeti.LFunctions.unitaryEulerLogCoeff`: norm-regrouped coefficients of `log L(s, w)` with
  uniform bound `norm_unitaryEulerLogCoeff_le`.
- `TauCeti.LFunctions.LSeriesHasSum_unitaryEulerLogCoeff`: `LSeriesHasSum` to `w.1.primePowSum s`
  on `1 < s.re`.
- `TauCeti.LFunctions.higherPrimePowerLogTerm`, `TauCeti.LFunctions.higherPrimePowerLogTail`:
  higher prime power tail `H_x(s)` and uniform decay `tendstoUniformlyOn_higherPrimePowerLogTail`.
- `TauCeti.LFunctions.partialPrimeSum`, `TauCeti.LFunctions.partialPrimePowerLogSum`,
  `TauCeti.LFunctions.partialEulerFactorInv`, `TauCeti.LFunctions.partialEulerProd`:
  the partial sums and partial Euler products for `N(v) < x`.
- `TauCeti.LFunctions.partialEulerFactorInv_eq_exp`: exact exponential identity relating
  `E_{f,x}(s, w)` to `partialPrimePowerLogSum` and `higherPrimePowerLogTail`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain NumberField Set TauCeti TauCeti.GlobalNumberFields
open scoped BigOperators NNReal NumberField nonZeroDivisors Topology

namespace TauCeti.LFunctions

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Dichotomy of Unitary Hecke Characters on `C_K¹` -/

private def expNNRealUnit (u : ℝ) : ℝ≥0ˣ :=
  Units.mk0 ⟨Real.exp u, (Real.exp_pos u).le⟩ (by
    intro h
    exact (Real.exp_pos u).ne' (congrArg Subtype.val h))

private lemma expNNRealUnit_val (u : ℝ) : ((expNNRealUnit u : ℝ≥0) : ℝ) = Real.exp u := rfl

private lemma expNNRealUnit_zero : expNNRealUnit 0 = 1 := by
  apply Units.ext; apply NNReal.eq; simp [expNNRealUnit_val]

private lemma expNNRealUnit_add (u v : ℝ) :
    expNNRealUnit (u + v) = expNNRealUnit u * expNNRealUnit v := by
  apply Units.ext; apply NNReal.eq; simp [expNNRealUnit_val, Real.exp_add]

private lemma expNNRealUnit_neg (u : ℝ) : expNNRealUnit (-u) = (expNNRealUnit u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← expNNRealUnit_add, neg_add_cancel, expNNRealUnit_zero])

private lemma continuous_expNNRealUnit : Continuous expNNRealUnit := by
  refine Units.continuous_iff.mpr ⟨?_, ?_⟩
  · exact Continuous.subtype_mk Real.continuous_exp _
  · have hinv : (fun u : ℝ ↦ (((expNNRealUnit u)⁻¹ : ℝ≥0ˣ) : ℝ≥0)) =
        fun u ↦ (expNNRealUnit (-u) : ℝ≥0) := funext fun u ↦ by
      rw [← expNNRealUnit_neg]
    change Continuous (fun u : ℝ ↦ (((expNNRealUnit u)⁻¹ : ℝ≥0ˣ) : ℝ≥0))
    rw [hinv]
    exact Continuous.subtype_mk (Real.continuous_exp.comp continuous_neg) _

/-- A unitary Hecke character `χ` (`χ.shift = 0`) is trivial on the compact norm-one idele class
group `C_K¹` if and only if `χ = HeckeCharacter.normPow K (-(I * t₀))` for some real `t₀`. -/
theorem isTrivialOnNormOne_iff_exists_normPow {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    (∀ c ∈ IdeleClassGroup.normOne K, χ c = 1) ↔
      ∃ t₀ : ℝ, χ = HeckeCharacter.normPow K (-(I * (t₀ : ℂ))) := by
  constructor
  · intro htriv
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    let φ : ℝ → ℂ := fun u ↦ (χ (ideleClassNormSection K w (expNNRealUnit u)) : ℂ)
    have hφ_norm (u : ℝ) : ‖φ u‖ = 1 := (HeckeCharacter.shift_eq_zero_iff χ).mp hχ _
    have hφ_zero : φ 0 = 1 := by simp [φ, expNNRealUnit_zero]
    have hφ_add (u v : ℝ) : φ (u + v) = φ u * φ v := by
      simp [φ, expNNRealUnit_add, map_mul]
    have hφ_cont : Continuous φ :=
      Units.continuous_val.comp (χ.continuous.comp
        ((ideleClassNormSection K w).continuous.comp continuous_expNNRealUnit))
    have hnear : ∀ᶠ u in 𝓝 (0 : ℝ), φ u ∈ Complex.slitPlane :=
      hφ_cont.continuousAt.preimage_mem_nhds
        (by rw [hφ_zero]; exact Complex.isOpen_slitPlane.mem_nhds one_mem_slitPlane)
    have hlog_cont : ContinuousAt (fun u : ℝ ↦ Complex.log (φ u)) 0 :=
      (continuousAt_clog (by rw [hφ_zero]; exact one_mem_slitPlane)).comp
        hφ_cont.continuousAt
    have hlog0 : Complex.log (φ 0) = 0 := by rw [hφ_zero, Complex.log_one]
    have hsmall : ∀ᶠ u in 𝓝 (0 : ℝ), ‖Complex.log (φ u)‖ < Real.pi / 2 :=
      hlog_cont.norm (Iio_mem_nhds (by
        dsimp only; rw [hlog0, norm_zero]; exact half_pos Real.pi_pos))
    obtain ⟨η, hη, hη_ball⟩ := Metric.eventually_nhds_iff.mp (hnear.and hsmall)
    have hre_log (u : ℝ) : (Complex.log (φ u)).re = 0 := by
      rw [Complex.log_re, hφ_norm u, Real.log_one]
    have hexp_log (u : ℝ) : Complex.exp (I * ((Complex.log (φ u)).im : ℂ)) = φ u := by
      have hne : φ u ≠ 0 := fun h ↦ by simpa [h] using hφ_norm u
      have hlog_eq : Complex.log (φ u) = I * ((Complex.log (φ u)).im : ℂ) := by
        apply Complex.ext <;> simp [hre_log u]
      rw [← hlog_eq, Complex.exp_log hne]
    have hlog_add {u v : ℝ} (hu : |u| < η) (hv : |v| < η) :
        (Complex.log (φ (u + v))).im = (Complex.log (φ u)).im + (Complex.log (φ v)).im := by
      have h1 : ‖Complex.log (φ u)‖ < Real.pi / 2 :=
        (hη_ball (by simpa [Real.dist_eq] using hu)).2
      have h2 : ‖Complex.log (φ v)‖ < Real.pi / 2 :=
        (hη_ball (by simpa [Real.dist_eq] using hv)).2
      have him1 : |(Complex.log (φ u)).im| < Real.pi / 2 :=
        (Complex.abs_im_le_norm _).trans_lt h1
      have him2 : |(Complex.log (φ v)).im| < Real.pi / 2 :=
        (Complex.abs_im_le_norm _).trans_lt h2
      have hsum_im_lt : -Real.pi < ((Complex.log (φ u)).im + (Complex.log (φ v)).im) ∧
          ((Complex.log (φ u)).im + (Complex.log (φ v)).im) ≤ Real.pi := by
        rw [abs_lt] at him1 him2; constructor <;> linarith
      have hexp_eq : Complex.exp (I * (((Complex.log (φ u)).im +
          (Complex.log (φ v)).im : ℝ) : ℂ)) = φ (u + v) := by
        rw [hφ_add, Complex.ofReal_add, mul_add, Complex.exp_add, hexp_log u, hexp_log v]
      have harg := congrArg Complex.im (Complex.log_exp (x := I * (((Complex.log (φ u)).im +
          (Complex.log (φ v)).im : ℝ) : ℂ)) (by simpa using hsum_im_lt.1)
          (by simpa using hsum_im_lt.2))
      rw [hexp_eq] at harg
      simpa using harg
    have hlog_nat (n : ℕ) (u : ℝ) (hu : (n : ℝ) * |u| < η) :
        (Complex.log (φ ((n : ℝ) * u))).im = (n : ℝ) * (Complex.log (φ u)).im := by
      induction n with
      | zero => simp [hlog0]
      | succ m ih =>
        have hm : (m : ℝ) * |u| < η := by
          have : (m : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.le_succ m
          nlinarith [abs_nonneg u]
        have hu1 : |u| < η := by
          have : (1 : ℝ) ≤ (m + 1 : ℕ) := by exact_mod_cast Nat.succ_pos m
          nlinarith [abs_nonneg u]
        have hmu : |(m : ℝ) * u| < η := by
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg m)]; exact hm
        have hstep := hlog_add hmu hu1
        rw [ih hm] at hstep
        have heq : ((m + 1 : ℕ) : ℝ) * u = (m : ℝ) * u + u := by push_cast; ring
        rw [heq, hstep]; push_cast; ring
    set r : ℝ := η / 2 with hr_def
    have hr_pos : 0 < r := half_pos hη
    set c : ℝ := (Complex.log (φ r)).im / r
    have hlog_div_nat (n : ℕ) (hn : 0 < n) :
        (Complex.log (φ (r / n))).im = (Complex.log (φ r)).im / n := by
      have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hlt : (n : ℝ) * |r / n| < η := by
        rw [abs_div, abs_of_pos hr_pos, abs_of_pos (Nat.cast_pos.mpr hn),
          mul_div_cancel₀ _ hn', hr_def]
        linarith
      have h1 := hlog_nat n (r / n) hlt
      rw [mul_div_cancel₀ _ hn'] at h1
      exact (eq_div_iff hn').mpr (by linarith)
    have hφ_rat (q : ℚ) : φ ((q : ℝ) * r) = Complex.exp (I * ((c * ((q : ℝ) * r) : ℝ) : ℂ)) := by
      have hnat_φ (m : ℕ) (v : ℝ) : φ ((m : ℝ) * v) = (φ v) ^ m := by
        induction m with
        | zero => simp [hφ_zero]
        | succ k ih =>
          rw [show ((k + 1 : ℕ) : ℝ) * v = (k : ℝ) * v + v by push_cast; ring, hφ_add, ih,
            pow_succ]
      have hneg_φ (v : ℝ) : φ (-v) = (φ v)⁻¹ := by
        apply eq_inv_of_mul_eq_one_left
        rw [← hφ_add, neg_add_cancel, hφ_zero]
      have hden_pos : 0 < q.den := q.pos
      have hden_ne : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hden_pos.ne'
      have h1 : φ (r / q.den) = Complex.exp (I * ((c * (r / q.den) : ℝ) : ℂ)) := by
        rw [← hexp_log (r / q.den), hlog_div_nat q.den hden_pos]
        congr 2; dsimp only [c]; field_simp
      have hq_eq : (q : ℝ) * r = (q.num : ℝ) * (r / q.den) := by
        rw [Rat.cast_def]; ring
      rw [hq_eq]
      obtain ⟨m, hqm | hqm⟩ := Int.eq_nat_or_neg q.num
      · rw [hqm, Int.cast_natCast, hnat_φ, h1, ← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      · rw [hqm, Int.cast_neg, Int.cast_natCast, neg_mul, hneg_φ, hnat_φ, h1,
          ← Complex.exp_nat_mul, ← Complex.exp_neg]
        congr 1; push_cast; ring
    have hφ_eq (u : ℝ) : φ u = Complex.exp (I * ((c * u : ℝ) : ℂ)) := by
      have hcont_rhs : Continuous fun x : ℝ ↦ Complex.exp (I * ((c * x : ℝ) : ℂ)) := by fun_prop
      have hdense : Dense (Set.range fun q : ℚ ↦ (q : ℝ) * r) := by
        let hhomeo : Homeomorph ℝ ℝ := Homeomorph.mulRight₀ r hr_pos.ne'
        have h2 : DenseRange (hhomeo ∘ (Rat.cast : ℚ → ℝ)) :=
          hhomeo.surjective.denseRange.comp Rat.denseRange_cast hhomeo.continuous
        simpa [DenseRange, Function.comp_def, hhomeo] using h2
      exact congrFun (hφ_cont.ext_on hdense hcont_rhs (by
        rintro _ ⟨q, rfl⟩; exact hφ_rat q)) u
    refine ⟨-c, ContinuousMonoidHom.ext fun x ↦ Units.ext ?_⟩
    set n : ℝ≥0ˣ := ideleClassNorm x
    set s_x : IdeleClassGroup (𝓞 K) K := ideleClassNormSection K w n
    have hx1_mem : x * s_x⁻¹ ∈ IdeleClassGroup.normOne K := by
      rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv, ideleClassNorm_ideleClassNormSection,
        mul_inv_cancel]
    have hx_eq : χ x = χ s_x := by
      have h1 := htriv _ hx1_mem
      rw [map_mul, map_inv, mul_inv_eq_one] at h1
      exact h1
    rw [hx_eq, HeckeCharacter.normPow_apply]
    have hn_pos : (0 : ℝ) < (n : ℝ≥0) := NNReal.coe_pos.mpr n.ne_zero.bot_lt
    set u : ℝ := Real.log ((n : ℝ≥0) : ℝ)
    have hn_eq : n = expNNRealUnit u := by
      apply Units.ext; apply NNReal.eq
      rw [expNNRealUnit_val, Real.exp_log hn_pos]
    have hval : (χ s_x : ℂ) = φ u := by
      dsimp only [φ, s_x]; rw [← hn_eq]
    rw [hval, hφ_eq u, Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hn_pos.ne'),
      ← Complex.ofReal_log hn_pos.le]
    congr 1
    dsimp only [u, n]
    push_cast; ring
  · rintro ⟨t₀, rfl⟩ c hc
    apply Units.ext
    rw [HeckeCharacter.normPow_apply, IdeleClassGroup.mem_normOne_iff.mp hc]
    simp

/-- Uniqueness of the real exponent `t₀` in `χ = HeckeCharacter.normPow K (-(I * t₀))`. -/
theorem normPow_neg_I_mul_injective :
    Function.Injective (fun t₀ : ℝ ↦ HeckeCharacter.normPow K (-(I * (t₀ : ℂ)))) := by
  intro t₁ t₂ h
  by_contra hne
  have hsub : t₂ - t₁ ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  have hpos : (0 : ℝ) < Real.exp (Real.pi / (t₂ - t₁)) := Real.exp_pos _
  obtain ⟨c, hc⟩ := ideleClassNorm_surjective (K := K) (expNNRealUnit (Real.pi / (t₂ - t₁)))
  have heval := congrArg (fun ψ : HeckeCharacter K ↦ (ψ c : ℂ)) h
  simp only [HeckeCharacter.normPow_apply, hc] at heval
  rw [expNNRealUnit_val,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hpos.ne'),
    ← Complex.ofReal_log hpos.le, Real.log_exp] at heval
  have hdiv := congrArg (· * Complex.exp (-((Real.pi / (t₂ - t₁) : ℝ) * (-(I * (t₁ : ℂ)))))) heval
  rw [← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero] at hdiv
  have hsub_c : ((t₂ : ℂ) - (t₁ : ℂ)) ≠ 0 := by
    exact_mod_cast hsub
  have harg : ((Real.pi / (t₂ - t₁) : ℝ) : ℂ) * (-(I * (t₂ : ℂ))) +
      -(((Real.pi / (t₂ - t₁) : ℝ) : ℂ) * (-(I * (t₁ : ℂ)))) = -(Real.pi * I) := by
    push_cast
    rw [show (Real.pi : ℂ) / ((t₂ : ℂ) - (t₁ : ℂ)) * -(I * (t₂ : ℂ)) +
        -((Real.pi : ℂ) / ((t₂ : ℂ) - (t₁ : ℂ)) * -(I * (t₁ : ℂ))) =
        -((Real.pi : ℂ) * I * (((t₂ : ℂ) - (t₁ : ℂ)) / ((t₂ : ℂ) - (t₁ : ℂ)))) by ring,
      div_self hsub_c, mul_one]
  rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I] at hdiv
  norm_num at hdiv

/-- For a unitary Hecke character `χ` trivial on `C_K¹`, there exists a **unique** `t₀ : ℝ`
with `χ = HeckeCharacter.normPow K (-(I * t₀))`. -/
theorem existsUnique_normPow_of_trivial_on_normOne {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (htriv : ∀ c ∈ IdeleClassGroup.normOne K, χ c = 1) :
    ∃! t₀ : ℝ, χ = HeckeCharacter.normPow K (-(I * (t₀ : ℂ))) := by
  obtain ⟨t₀, ht₀⟩ := (isTrivialOnNormOne_iff_exists_normPow hχ).mp htriv
  exact ⟨t₀, ht₀, fun t₁ ht₁ ↦ normPow_neg_I_mul_injective (ht₁.symm.trans ht₀)⟩

/-- Equivalently, a unitary Hecke character `χ` is nontrivial on `C_K¹` iff it is not of the form
`HeckeCharacter.normPow K (I * t)` for any `t : ℝ`. -/
theorem not_trivial_on_normOne_iff_forall_ne_normPow {χ : HeckeCharacter K} (hχ : χ.shift = 0) :
    (¬ ∀ c ∈ IdeleClassGroup.normOne K, χ c = 1) ↔
      ∀ t : ℝ, χ ≠ HeckeCharacter.normPow K (I * (t : ℂ)) := by
  rw [isTrivialOnNormOne_iff_exists_normPow hχ, not_exists]
  constructor
  · intro h t heq
    apply h (-t)
    simpa [mul_neg] using heq
  · intro h t₀ heq
    apply h (-t₀)
    simpa [mul_neg] using heq

/-! ### 2. Euler-Logarithm Coefficients and Uniform Bound `[K : ℚ]` -/

/-- The ideal-level Euler-logarithm weight of a unitary ideal weight `w`: at a prime power
`𝔭^m` (`m ≥ 1`) its value is `w(𝔭^m) / m`, and it vanishes off the prime powers. -/
def unitaryEulerLogIdealWeight (w : UnitaryIdealWeight K) : IdealArithmeticFunction K := fun I ↦
  let _ : Decidable (IsPrimePow (I : Ideal (𝓞 K))) := Classical.propDecidable _
  if h : IsPrimePow (I : Ideal (𝓞 K)) then
    w.1 (I : Ideal (𝓞 K)) / (primePowerExponent ⟨I, h⟩ : ℂ)
  else 0

theorem unitaryEulerLogIdealWeight_of_isPrimePow (w : UnitaryIdealWeight K)
    {I : (Ideal (𝓞 K))⁰} (h : IsPrimePow (I : Ideal (𝓞 K))) :
    unitaryEulerLogIdealWeight w I = w.1 (I : Ideal (𝓞 K)) / (primePowerExponent ⟨I, h⟩ : ℂ) := by
  unfold unitaryEulerLogIdealWeight
  exact dite_eq_left h

theorem unitaryEulerLogIdealWeight_of_not_isPrimePow (w : UnitaryIdealWeight K)
    {I : (Ideal (𝓞 K))⁰} (h : ¬ IsPrimePow (I : Ideal (𝓞 K))) :
    unitaryEulerLogIdealWeight w I = 0 := by
  unfold unitaryEulerLogIdealWeight
  exact dite_eq_right h

/-- Norm-regrouped coefficients of the formal logarithm of the Euler product of `w`:
`unitaryEulerLogCoeff w n = ∑_{N(𝔭^m) = n} w(𝔭^m) / m`. -/
def unitaryEulerLogCoeff (w : UnitaryIdealWeight K) : ℕ → ℂ :=
  ⇑(normCoeff K (unitaryEulerLogIdealWeight w))

/-- Definitional expansion of `unitaryEulerLogCoeff`. -/
theorem unitaryEulerLogCoeff_def (w : UnitaryIdealWeight K) (n : ℕ) :
    unitaryEulerLogCoeff w n = normCoeff K (unitaryEulerLogIdealWeight w) n := (rfl)

/-- At `n = 0`, `unitaryEulerLogCoeff w 0 = 0`. -/
@[simp]
theorem unitaryEulerLogCoeff_zero (w : UnitaryIdealWeight K) :
    unitaryEulerLogCoeff w 0 = 0 := by
  simp [unitaryEulerLogCoeff_def]

/-- At `n = 1`, `unitaryEulerLogCoeff w 1 = 0`. -/
@[simp]
theorem unitaryEulerLogCoeff_one (w : UnitaryIdealWeight K) :
    unitaryEulerLogCoeff w 1 = 0 := by
  rw [unitaryEulerLogCoeff_def, normCoeff_eq_sum_normFiber, normFiber_one, Finset.sum_singleton]
  have h1 : ¬ IsPrimePow ((1 : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
    simpa using (isUnit_one (M := Ideal (𝓞 K))).not_isPrimePow
  exact unitaryEulerLogIdealWeight_of_not_isPrimePow w h1

section ExplicitK1

variable (K)

/-- For every `n : ℕ`, there are at most `[K : ℚ]` prime-power ideals of `𝓞 K` with absolute norm
`n`. -/
theorem card_normFiber_filter_isPrimePow_le_finrank (n : ℕ)
    [DecidablePred (fun I : (Ideal (𝓞 K))⁰ ↦ IsPrimePow (I : Ideal (𝓞 K)))] :
    ((normFiber K n).filter (fun I : (Ideal (𝓞 K))⁰ ↦ IsPrimePow (I : Ideal (𝓞 K)))).card ≤
      Module.finrank ℚ K := by
  set S := (normFiber K n).filter (fun I : (Ideal (𝓞 K))⁰ ↦ IsPrimePow (I : Ideal (𝓞 K)))
  rcases S.eq_empty_or_nonempty with hSe | ⟨I₀, hI₀⟩
  · rw [hSe, Finset.card_empty]; exact Nat.zero_le _
  have hI₀_mem := Finset.mem_filter.mp hI₀
  classical
  set A₀ : IdealPrimePower K := ⟨I₀, hI₀_mem.2⟩
  set p : ℕ := rationalPrimeBelow (primePowerBase A₀)
  have hp : p.Prime := prime_rationalPrimeBelow (primePowerBase A₀)
  let baseFn : (Ideal (𝓞 K))⁰ → HeightOneSpectrum (𝓞 K) := fun I ↦
    if h : IsPrimePow (I : Ideal (𝓞 K)) then primePowerBase ⟨I, h⟩ else primePowerBase A₀
  have hinj : Set.InjOn baseFn (S : Set ((Ideal (𝓞 K))⁰)) := by
    intro I hI J hJ hbase
    have hI' := Finset.mem_filter.mp hI
    have hJ' := Finset.mem_filter.mp hJ
    simp only [baseFn, dite_eq_left hI'.2, dite_eq_left hJ'.2] at hbase
    set AI : IdealPrimePower K := ⟨I, hI'.2⟩
    set AJ : IdealPrimePower K := ⟨J, hJ'.2⟩
    have hnorm_eq : Ideal.absNorm (primePowerBase AI).asIdeal ^ primePowerExponent AI =
        Ideal.absNorm (primePowerBase AJ).asIdeal ^ primePowerExponent AJ := by
      rw [← absNorm_eq_absNorm_primePowerBase_pow AI, ← absNorm_eq_absNorm_primePowerBase_pow AJ]
      exact ((mem_normFiber K).mp hI'.1).trans ((mem_normFiber K).mp hJ'.1).symm
    rw [hbase] at hnorm_eq
    have hexp : primePowerExponent AI = primePowerExponent AJ := by
      refine Nat.pow_right_injective ?_ hnorm_eq
      exact_mod_cast two_le_absNorm_asIdeal_real (primePowerBase AJ)
    have hAeq : AI = AJ := idealPrimePower_eq_of_base_eq_of_exponent_eq hbase hexp
    exact congrArg Subtype.val hAeq
  have hsame_p : ∀ v ∈ S.image baseFn, rationalPrimeBelow v = p := by
    intro v hv
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hv
    have hI' := Finset.mem_filter.mp hI
    simp only [baseFn, dite_eq_left hI'.2]
    set AI : IdealPrimePower K := ⟨I, hI'.2⟩
    have h1 : Ideal.absNorm (primePowerBase AI).asIdeal ^ primePowerExponent AI = n := by
      rw [← absNorm_eq_absNorm_primePowerBase_pow AI]; exact (mem_normFiber K).mp hI'.1
    have h2 : Ideal.absNorm (primePowerBase A₀).asIdeal ^ primePowerExponent A₀ = n := by
      rw [← absNorm_eq_absNorm_primePowerBase_pow A₀]; exact (mem_normFiber K).mp hI₀_mem.1
    have hp1 : (rationalPrimeBelow (primePowerBase AI)).Prime := prime_rationalPrimeBelow _
    have hpow1 : Ideal.absNorm (primePowerBase AI).asIdeal =
        rationalPrimeBelow (primePowerBase AI) ^
          Ideal.inertiaDeg (primePowerBase AI).asIdeal ℤ :=
      absNorm_eq_rationalPrimeBelow_pow (primePowerBase AI)
    have hpow0 : Ideal.absNorm (primePowerBase A₀).asIdeal =
        p ^ Ideal.inertiaDeg (primePowerBase A₀).asIdeal ℤ :=
      absNorm_eq_rationalPrimeBelow_pow (primePowerBase A₀)
    have heq_pow : rationalPrimeBelow (primePowerBase AI) ^
        (Ideal.inertiaDeg (primePowerBase AI).asIdeal ℤ * primePowerExponent AI) =
        p ^ (Ideal.inertiaDeg (primePowerBase A₀).asIdeal ℤ * primePowerExponent A₀) := by
      rw [pow_mul, pow_mul, ← hpow1, ← hpow0, h1, h2]
    have hdvd : rationalPrimeBelow (primePowerBase AI) ∣
        p ^ (Ideal.inertiaDeg (primePowerBase A₀).asIdeal ℤ * primePowerExponent A₀) := by
      rw [← heq_pow]
      exact dvd_pow_self _ (Nat.mul_pos (Ideal.inertiaDeg_pos _ _) (primePowerExponent_pos AI)).ne'
    exact (Nat.prime_dvd_prime_iff_eq hp1 hp).mp (hp1.dvd_of_dvd_pow hdvd)
  calc S.card = (S.image baseFn).card := (Finset.card_image_of_injOn hinj).symm
    _ = ((S.image baseFn).filter fun v ↦ rationalPrimeBelow v = p).card := by
        rw [Finset.filter_true_of_mem hsame_p]
    _ ≤ Module.finrank ℚ K := card_filter_rationalPrimeBelow_le_finrank (S.image baseFn) p

end ExplicitK1

/-- **Uniform coefficient bound**: `‖unitaryEulerLogCoeff w n‖ ≤ [K : ℚ]` for all `n : ℕ`. -/
theorem norm_unitaryEulerLogCoeff_le (w : UnitaryIdealWeight K) (n : ℕ) :
    ‖unitaryEulerLogCoeff w n‖ ≤ (Module.finrank ℚ K : ℝ) := by
  classical
  rw [unitaryEulerLogCoeff_def, normCoeff_eq_sum_normFiber]
  set S := (normFiber K n).filter (fun I : (Ideal (𝓞 K))⁰ ↦ IsPrimePow (I : Ideal (𝓞 K)))
  have hsum_eq : ∑ I ∈ normFiber K n, unitaryEulerLogIdealWeight w I =
      ∑ I ∈ S, unitaryEulerLogIdealWeight w I := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun I hI hInot ↦ ?_
    have hnot : ¬ IsPrimePow (I : Ideal (𝓞 K)) := fun h ↦ hInot (Finset.mem_filter.mpr ⟨hI, h⟩)
    exact unitaryEulerLogIdealWeight_of_not_isPrimePow w hnot
  rw [hsum_eq]
  calc ‖∑ I ∈ S, unitaryEulerLogIdealWeight w I‖
      ≤ ∑ I ∈ S, ‖unitaryEulerLogIdealWeight w I‖ := norm_sum_le _ _
    _ ≤ ∑ _I ∈ S, (1 : ℝ) := by
        refine Finset.sum_le_sum fun I hI ↦ ?_
        have hpp : IsPrimePow (I : Ideal (𝓞 K)) := (Finset.mem_filter.mp hI).2
        rw [unitaryEulerLogIdealWeight_of_isPrimePow w hpp, norm_div, Complex.norm_natCast]
        have hexp : (1 : ℝ) ≤ (primePowerExponent ⟨I, hpp⟩ : ℝ) := by
          exact_mod_cast primePowerExponent_pos ⟨I, hpp⟩
        exact (div_le_one (by linarith)).mpr ((w.norm_le_one I).trans hexp)
    _ = (S.card : ℝ) := by simp
    _ ≤ (Module.finrank ℚ K : ℝ) := by
        exact_mod_cast card_normFiber_filter_isPrimePow_le_finrank K n

/-- On `{s | 1 < s.re}`, the ideal terms of `unitaryEulerLogIdealWeight w` are summable and sum
to `w.1.primePowSum s`. -/
theorem hasSum_idealTerm_unitaryEulerLogIdealWeight (w : UnitaryIdealWeight K)
    {s : ℂ} (hs : 1 < s.re) :
    HasSum (idealTerm K (unitaryEulerLogIdealWeight w) s) (w.1.primePowSum s) := by
  have hsum_orig := summable_idealTerm_of_unitary_of_one_lt_re w hs
  have hsum_log : Summable (idealTerm K (unitaryEulerLogIdealWeight w) s) := by
    refine hsum_orig.norm.of_norm_bounded fun I ↦ ?_
    rw [idealTerm_def, idealTerm_def, norm_div, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg _)
    by_cases hpp : IsPrimePow (I : Ideal (𝓞 K))
    · rw [unitaryEulerLogIdealWeight_of_isPrimePow w hpp, norm_div, Complex.norm_natCast,
        UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
        MultiplicativeIdealWeight.toIdealArithmeticFunction_apply]
      have hexp : (1 : ℝ) ≤ (primePowerExponent ⟨I, hpp⟩ : ℝ) := by
        exact_mod_cast primePowerExponent_pos ⟨I, hpp⟩
      exact div_le_self (norm_nonneg _) hexp
    · rw [unitaryEulerLogIdealWeight_of_not_isPrimePow w hpp, norm_zero]
      exact norm_nonneg _
  have hsupp : Function.support (idealTerm K (unitaryEulerLogIdealWeight w) s) ⊆
      {I : (Ideal (𝓞 K))⁰ | IsPrimePow (I : Ideal (𝓞 K))} := by
    intro I hI
    by_contra hnot
    exact hI (by rw [idealTerm_def, unitaryEulerLogIdealWeight_of_not_isPrimePow w hnot, zero_div])
  have hcoe : ∀ pe : HeightOneSpectrum (𝓞 K) × ℕ,
      (pe.1.idealPrimePowerOf pe.2 : (Ideal (𝓞 K))⁰) =
        ((idealPrimePowerEquiv pe : IdealPrimePower K) : (Ideal (𝓞 K))⁰) := fun ⟨P, k⟩ ↦
    congrArg Subtype.val (HeightOneSpectrum.idealPrimePowerEquiv_apply P k).symm
  have hinj : Function.Injective
      (fun pe : HeightOneSpectrum (𝓞 K) × ℕ ↦ (pe.1.idealPrimePowerOf pe.2 : (Ideal (𝓞 K))⁰)) :=
    fun a b hab ↦ idealPrimePowerEquiv.injective
      (Subtype.coe_injective ((hcoe a).symm.trans (hab.trans (hcoe b))))
  have hval : ∑' I : (Ideal (𝓞 K))⁰, idealTerm K (unitaryEulerLogIdealWeight w) s I =
      w.1.primePowSum s := by
    have hprod := (hsum_log.comp_injective hinj).tsum_prod
    simp only [Function.comp_apply] at hprod
    rw [tsum_eq_tsum_idealPrimePower_of_support_subset hsum_log hsupp, ← hprod,
      MultiplicativeIdealWeight.primePowSum_def]
    refine tsum_congr fun ⟨P, k⟩ ↦ ?_
    rw [idealTerm_def]
    set A : IdealPrimePower K := P.idealPrimePowerOf k
    have hpp : IsPrimePow ((A : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := A.2
    rw [unitaryEulerLogIdealWeight_of_isPrimePow w hpp]
    have hA_coe : ((A : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) = P.asIdeal ^ (k + 1) := by
      simp [A]
    have hexp : primePowerExponent ⟨(A : (Ideal (𝓞 K))⁰), hpp⟩ = k + 1 :=
      primePowerExponent_eq (Ideal.prime_of_isPrime P.ne_bot P.isPrime) hA_coe.symm
    rw [hexp, hA_coe, map_pow, map_pow, Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul,
      Complex.cpow_nat_mul, div_pow, Nat.cast_add, Nat.cast_one, div_right_comm]
  rw [← hval]
  exact hsum_log.hasSum

/-- On `{s | 1 < s.re}`, the Dirichlet series of `unitaryEulerLogCoeff w` converges to
`w.1.primePowSum s`. -/
theorem LSeriesHasSum_unitaryEulerLogCoeff (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (unitaryEulerLogCoeff w) s (w.1.primePowSum s) :=
  regroupByNorm K (hasSum_idealTerm_unitaryEulerLogIdealWeight w hs)

/-- On `{s | 1 < s.re}`,
`exp (w.1.primePowSum s) = LSeries (normCoeff K w.toIdealArithmeticFunction) s`. -/
theorem exp_primePowSum_eq_LSeries (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 < s.re) :
    Complex.exp (w.1.primePowSum s) =
      LSeries (normCoeff K w.toIdealArithmeticFunction) s := by
  have hsum := summable_idealTerm_of_unitary_of_one_lt_re w hs
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum ⊢
  rw [MultiplicativeIdealWeight.primePowSum_def]
  exact w.1.exp_tsum_prime_pow_eq_LSeries hsum

/-- On `{s | 1 < s.re}`, `w.1.primePowSum` is complex differentiable. -/
theorem differentiableOn_primePowSum (w : UnitaryIdealWeight K) :
    DifferentiableOn ℂ w.1.primePowSum {s : ℂ | 1 < s.re} := by
  have habs : _root_.LSeries.abscissaOfAbsConv (unitaryEulerLogCoeff w) ≤ (1 : ℝ) :=
    _root_.LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy ↦
      (LSeriesHasSum_unitaryEulerLogCoeff w (by simpa using hy)).LSeriesSummable
  exact ((LSeries_differentiableOn (unitaryEulerLogCoeff w)).mono fun _ hs ↦
    habs.trans_lt (EReal.coe_lt_coe_iff.mpr hs)).congr fun s hs ↦
      (LSeriesHasSum_unitaryEulerLogCoeff w hs).LSeries_eq.symm

/-- The finite partial sum `∑ n ∈ Icc 1 N, unitaryEulerLogCoeff w n / n ^ s` equals the
prime-power sum `∑_{N(𝔭^m) ≤ N} w(𝔭^m) / (m * N(𝔭^m)^s)`. -/
theorem sum_Icc_unitaryEulerLogCoeff_div_cpow (w : UnitaryIdealWeight K) (N : ℕ) (s : ℂ) :
    (∑ n ∈ Finset.Icc 1 N, unitaryEulerLogCoeff w n / (n : ℂ) ^ s) =
      primePowerSummatory K
        (fun A ↦ w.1 (A : Ideal (𝓞 K)) /
          ((primePowerExponent A : ℂ) * (Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ s)) (N : ℝ) := by
  have h1 : idealSummatory K (fun I ↦ idealTerm K (unitaryEulerLogIdealWeight w) s I) (N : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, unitaryEulerLogCoeff w n / (n : ℂ) ^ s := by
    rw [idealSummatory_eq_sum_Icc_normCoeff, Nat.floor_natCast]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [unitaryEulerLogCoeff_def, normCoeff_eq_sum_normFiber, normCoeff_eq_sum_normFiber,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    rw [idealTerm_def, (mem_normFiber K).mp hI]
  rw [← h1]
  refine idealSummatory_eq_primePowerSummatory K _ _ (fun A ↦ ?_) (fun I hI ↦ ?_) (N : ℝ)
  · rw [idealTerm_def, unitaryEulerLogIdealWeight_of_isPrimePow w A.2, div_div]
  · rw [idealTerm_def, unitaryEulerLogIdealWeight_of_not_isPrimePow w hI, zero_div]

/-! ### 3. Higher Prime Powers and the Tail `H_x(s)` -/

/-- The `(v, k)`-th higher-prime-power term (`m = k + 2 ≥ 2`):
`w(v)^{k + 2} / ((k + 2) * N(v)^{(k + 2) s})`. -/
def higherPrimePowerLogTerm (w : UnitaryIdealWeight K) (s : ℂ)
    (vk : HeightOneSpectrum (𝓞 K) × ℕ) : ℂ :=
  (w.1 vk.1.asIdeal / (Ideal.absNorm vk.1.asIdeal : ℂ) ^ s) ^ (vk.2 + 2) / ((vk.2 : ℂ) + 2)

/-- For `1 ≤ s.re`, the norm of `higherPrimePowerLogTerm w s (v, k)` is bounded by
`N(v)^{-(k + 2)}`. -/
theorem norm_higherPrimePowerLogTerm_le (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 ≤ s.re)
    (vk : HeightOneSpectrum (𝓞 K) × ℕ) :
    ‖higherPrimePowerLogTerm w s vk‖ ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹) ^ (vk.2 + 2) := by
  have hN2 : (2 : ℝ) ≤ Ideal.absNorm vk.1.asIdeal := two_le_absNorm_asIdeal_real vk.1
  have hNpos : (0 : ℝ) < Ideal.absNorm vk.1.asIdeal := by linarith
  have hNnat : 0 < Ideal.absNorm vk.1.asIdeal := by exact_mod_cast hNpos
  rw [higherPrimePowerLogTerm, norm_div, norm_pow, norm_div,
    Complex.norm_natCast_cpow_of_pos hNnat]
  have hden : (1 : ℝ) ≤ ‖(vk.2 : ℂ) + 2‖ := by
    have hre : (1 : ℝ) ≤ ((vk.2 : ℂ) + 2).re := by simp; linarith
    exact hre.trans (Complex.re_le_norm _)
  have hbase : ‖w.1 vk.1.asIdeal‖ / (Ideal.absNorm vk.1.asIdeal : ℝ) ^ s.re ≤
      (Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹ := by
    calc ‖w.1 vk.1.asIdeal‖ / (Ideal.absNorm vk.1.asIdeal : ℝ) ^ s.re
        ≤ 1 / (Ideal.absNorm vk.1.asIdeal : ℝ) ^ (1 : ℝ) := by
          gcongr
          · exact w.norm_le_one _
          · linarith
      _ = (Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹ := by rw [Real.rpow_one, one_div]
  calc (‖w.1 vk.1.asIdeal‖ / (Ideal.absNorm vk.1.asIdeal : ℝ) ^ s.re) ^ (vk.2 + 2) /
          ‖(vk.2 : ℂ) + 2‖
      ≤ (‖w.1 vk.1.asIdeal‖ / (Ideal.absNorm vk.1.asIdeal : ℝ) ^ s.re) ^ (vk.2 + 2) :=
        div_le_self (by positivity) hden
    _ ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹) ^ (vk.2 + 2) :=
        pow_le_pow_left₀ (by positivity) hbase _

section ExplicitK2

variable (K)

/-- The dominating positive real family `(v, k) ↦ N(v)^{-(k + 2)}` is summable over
`HeightOneSpectrum (𝓞 K) × ℕ`. -/
theorem summable_inv_absNorm_pow_add_two :
    Summable fun vk : HeightOneSpectrum (𝓞 K) × ℕ ↦
      ((Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹) ^ (vk.2 + 2) := by
  have hfib (v : HeightOneSpectrum (𝓞 K)) :
      HasSum (fun k : ℕ ↦ ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ (k + 2))
        (((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ 2 * (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹)⁻¹) := by
    have hlt : (Ideal.absNorm v.asIdeal : ℝ)⁻¹ < 1 :=
      inv_lt_one_of_one_lt₀ (by linarith [two_le_absNorm_asIdeal_real v])
    have hg := (hasSum_geometric_of_lt_one (by positivity) hlt).mul_left
      (((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ 2)
    exact hg.congr_fun fun k ↦ by rw [pow_add]; ring
  refine (summable_prod_of_nonneg fun _ ↦ by positivity).mpr ⟨fun v ↦ (hfib v).summable, ?_⟩
  simp_rw [(hfib _).tsum_eq]
  refine ((summable_absNorm_rpow_primes_of_one_lt (K := K) one_lt_two).mul_left 2).of_nonneg_of_le
    (fun v ↦ by
      have hlt : (Ideal.absNorm v.asIdeal : ℝ)⁻¹ < 1 :=
        inv_lt_one_of_one_lt₀ (by linarith [two_le_absNorm_asIdeal_real v])
      exact mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (sub_nonneg.mpr hlt.le)))
    fun v ↦ ?_
  have h2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := two_le_absNorm_asIdeal_real v
  have hhalf : (1 / 2 : ℝ) ≤ 1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by
    have : (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ≤ 1 / 2 := by
      rw [one_div]; exact inv_anti₀ two_pos h2
    linarith
  have hinv_le : (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹)⁻¹ ≤ 2 := by
    have := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hhalf
    norm_num at this; exact this
  have hpow : ((Ideal.absNorm v.asIdeal : ℝ)⁻¹) ^ 2 =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-(2 : ℝ)) := by
    rw [Real.rpow_neg (by linarith), Real.rpow_two, inv_pow]
  rw [hpow, mul_comm (2 : ℝ)]
  exact mul_le_mul_of_nonneg_left hinv_le (Real.rpow_nonneg (by linarith) _)

end ExplicitK2

/-- For `1 ≤ s.re`, the higher-prime-power logarithmic terms are absolutely summable. -/
theorem summable_norm_higherPrimePowerLogTerm (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 ≤ s.re) :
    Summable fun vk : HeightOneSpectrum (𝓞 K) × ℕ ↦ ‖higherPrimePowerLogTerm w s vk‖ :=
  (summable_inv_absNorm_pow_add_two K).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_higherPrimePowerLogTerm_le w hs)

/-- The full higher-prime-power sum `∑_{v, k} w(v)^{k+2} / ((k + 2) * N(v)^{(k+2) s})`. -/
def higherPrimePowerLogSum (w : UnitaryIdealWeight K) (s : ℂ) : ℂ :=
  ∑' vk : HeightOneSpectrum (𝓞 K) × ℕ, higherPrimePowerLogTerm w s vk

/-- The higher-prime-power tail `H_x(s)` of Theorem B.7.2.4:
`H_x(s) = - ∑_{N(v) < x, N(v)^{k+2} ≥ x} w(v)^{k+2} / ((k + 2) * N(v)^{(k+2) s})`. -/
def higherPrimePowerLogTail (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) : ℂ :=
  -∑' vk : HeightOneSpectrum (𝓞 K) × ℕ,
    if (Ideal.absNorm vk.1.asIdeal : ℝ) < x ∧
        x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
      higherPrimePowerLogTerm w s vk
    else 0

/-- Definitional expansion of `higherPrimePowerLogTail`. -/
theorem higherPrimePowerLogTail_def (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) :
    higherPrimePowerLogTail w x s =
      -∑' vk : HeightOneSpectrum (𝓞 K) × ℕ,
        if (Ideal.absNorm vk.1.asIdeal : ℝ) < x ∧
            x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
          higherPrimePowerLogTerm w s vk
        else 0 := (rfl)

/-- **Uniform bound for `H_x(s)` by the full higher-power tail** `∑_{N(v)^{k+2} ≥ x} N(v)^{-(k+2)}`
on the closed half-plane `1 ≤ s.re`. -/
theorem norm_higherPrimePowerLogTail_le (w : UnitaryIdealWeight K) (x : ℝ) {s : ℂ}
    (hs : 1 ≤ s.re) :
    ‖higherPrimePowerLogTail w x s‖ ≤
      ∑' vk : HeightOneSpectrum (𝓞 K) × ℕ,
        if x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
          ((Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹) ^ (vk.2 + 2)
        else 0 := by
  rw [higherPrimePowerLogTail_def, norm_neg]
  have hdom : Summable fun vk : HeightOneSpectrum (𝓞 K) × ℕ ↦
      if x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
        ((Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹) ^ (vk.2 + 2)
      else 0 :=
    (summable_inv_absNorm_pow_add_two K).of_nonneg_of_le
      (fun vk ↦ by split_ifs <;> positivity)
      (fun vk ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hterm (vk : HeightOneSpectrum (𝓞 K) × ℕ) :
      ‖if (Ideal.absNorm vk.1.asIdeal : ℝ) < x ∧
            x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
          higherPrimePowerLogTerm w s vk
        else 0‖ ≤
      if x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
        ((Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹) ^ (vk.2 + 2)
      else 0 := by
    split_ifs with h1 h2 h2
    · exact norm_higherPrimePowerLogTerm_le w hs vk
    · exact absurd h1.2 h2
    · rw [norm_zero]; positivity
    · rw [norm_zero]
  have hsum_norm : Summable fun vk : HeightOneSpectrum (𝓞 K) × ℕ ↦
      ‖if (Ideal.absNorm vk.1.asIdeal : ℝ) < x ∧
            x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
          higherPrimePowerLogTerm w s vk
        else 0‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_norm).trans (hsum_norm.tsum_le_tsum hterm hdom)

section ExplicitK3

variable (K)

/-- The majorant tail `∑_{N(v)^{k+2} ≥ x} N(v)^{-(k+2)}` tends to `0` as `x → ∞`. -/
theorem tendsto_higherPrimePowerMajorantTail_zero :
    Tendsto (fun x : ℝ ↦ ∑' vk : HeightOneSpectrum (𝓞 K) × ℕ,
        if x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
          ((Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹) ^ (vk.2 + 2)
        else 0) atTop (𝓝 0) := by
  have hsum := summable_inv_absNorm_pow_add_two K
  have hlim : Tendsto (fun x : ℝ ↦ ∑' vk : HeightOneSpectrum (𝓞 K) × ℕ,
        if x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
          ((Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹) ^ (vk.2 + 2)
        else 0) atTop (𝓝 (∑' _ : HeightOneSpectrum (𝓞 K) × ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun vk ↦ ?_) ?_
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2))]
        with x hx
      simp [not_le.mpr hx]
    · filter_upwards with x vk
      rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
      split_ifs <;> [exact le_rfl; positivity]
  simpa using hlim

end ExplicitK3

/-- **Uniform vanishing of `H_x(s)` on `{s | 1 ≤ s.re}` as `x → ∞`**. -/
theorem tendstoUniformlyOn_higherPrimePowerLogTail (w : UnitaryIdealWeight K) :
    TendstoUniformlyOn (fun (x : ℝ) (s : ℂ) ↦ higherPrimePowerLogTail w x s)
      (fun _ ↦ (0 : ℂ)) atTop {s : ℂ | 1 ≤ s.re} := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 (tendsto_higherPrimePowerMajorantTail_zero K)).2 ε hε]
    with x hx s hs
  rw [dist_zero_left]
  exact (norm_higherPrimePowerLogTail_le w x hs).trans_lt hx

/-- Continuity of `s ↦ higherPrimePowerLogTail w x s` on `{s | 1 ≤ s.re}`. -/
theorem continuousOn_higherPrimePowerLogTail (w : UnitaryIdealWeight K) (x : ℝ) :
    ContinuousOn (higherPrimePowerLogTail w x) {s : ℂ | 1 ≤ s.re} := by
  have hsum := summable_inv_absNorm_pow_add_two K
  refine ContinuousOn.neg ?_
  refine continuousOn_tsum (u := fun vk : HeightOneSpectrum (𝓞 K) × ℕ ↦
      ((Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹) ^ (vk.2 + 2)) ?_ hsum ?_
  · intro vk
    by_cases hcond : (Ideal.absNorm vk.1.asIdeal : ℝ) < x ∧
        x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2)
    · simp only [hcond, and_self, ↓reduceIte]
      have hNpos : (0 : ℝ) < Ideal.absNorm vk.1.asIdeal := absNorm_asIdeal_real_pos vk.1
      have hcpow : Continuous fun s : ℂ ↦ (Ideal.absNorm vk.1.asIdeal : ℂ) ^ s :=
        continuous_const.cpow continuous_id (fun _ ↦ Or.inl (by simpa using hNpos))
      have hcpow_ne : ∀ s : ℂ, (Ideal.absNorm vk.1.asIdeal : ℂ) ^ s ≠ 0 := fun s ↦
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hNpos.ne'))
      exact (((continuous_const.div hcpow hcpow_ne).pow (vk.2 + 2)).div_const _).continuousOn
    · simp only [hcond, ↓reduceIte]
      exact continuousOn_const
  · intro vk s hs
    split_ifs
    · exact norm_higherPrimePowerLogTerm_le w hs vk
    · rw [norm_zero]; positivity

/-! ### 4. Partial Sums, Partial Euler Products, and Exponential Identity -/

section ExplicitK4

variable (K)

/-- The finite set of height-one primes with strict norm bound `N(v) < x`. -/
def primesLT (x : ℝ) : Finset (HeightOneSpectrum (𝓞 K)) :=
  (primesLE K x).filter (fun v ↦ (Ideal.absNorm v.asIdeal : ℝ) < x)

end ExplicitK4

/-- Membership in `primesLT K x` is equivalent to `(Ideal.absNorm v.asIdeal : ℝ) < x`. -/
@[simp]
theorem mem_primesLT_iff {x : ℝ} {v : HeightOneSpectrum (𝓞 K)} :
    v ∈ primesLT K x ↔ (Ideal.absNorm v.asIdeal : ℝ) < x := by
  simp only [primesLT, Finset.mem_filter, mem_normLE, and_iff_right_iff_imp]
  exact le_of_lt

section ExplicitK5

variable (K)

/-- The finite set of prime-power ideals with strict norm bound `N(A) < x`. -/
def primePowersLT (x : ℝ) : Finset (IdealPrimePower K) :=
  (primePowersLE K x).filter (fun A ↦ (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) < x)

end ExplicitK5

/-- Membership in `primePowersLT K x` is equivalent to `(Ideal.absNorm A : ℝ) < x`. -/
@[simp]
theorem mem_primePowersLT_iff {x : ℝ} {A : IdealPrimePower K} :
    A ∈ primePowersLT K x ↔ (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) < x := by
  simp only [primePowersLT, Finset.mem_filter, mem_normLE, and_iff_right_iff_imp]
  exact le_of_lt

/-- Strict-cutoff partial prime sum `∑_{N(𝔭) < x} w(𝔭) / N(𝔭)^s` (equation B.7.2.15). -/
def partialPrimeSum (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) : ℂ :=
  ∑ v ∈ primesLT K x, w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s

/-- Definitional expansion of `partialPrimeSum`. -/
theorem partialPrimeSum_def (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) :
    partialPrimeSum w x s =
      ∑ v ∈ primesLT K x, w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s :=
  (rfl)

/-- Strict-cutoff partial prime-power log sum `∑_{N(𝔭^m) < x} w(𝔭^m) / (m * N(𝔭^m)^s)`. -/
def partialPrimePowerLogSum (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) : ℂ :=
  ∑ A ∈ primePowersLT K x,
    w.1 (A : Ideal (𝓞 K)) /
      ((primePowerExponent A : ℂ) * (Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ s)

/-- Definitional expansion of `partialPrimePowerLogSum`. -/
theorem partialPrimePowerLogSum_def (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) :
    partialPrimePowerLogSum w x s =
      ∑ A ∈ primePowersLT K x,
        w.1 (A : Ideal (𝓞 K)) /
          ((primePowerExponent A : ℂ) * (Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ s) :=
  (rfl)

/-- Strict-cutoff partial higher-prime-power log sum
`∑_{N(𝔭^m) < x, m ≥ 2} w(𝔭^m) / (m * N(𝔭^m)^s)`. -/
def partialHigherPrimePowerLogSum (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) : ℂ :=
  ∑ A ∈ (primePowersLT K x).filter (fun A ↦ 2 ≤ primePowerExponent A),
    w.1 (A : Ideal (𝓞 K)) /
      ((primePowerExponent A : ℂ) * (Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ s)

/-- **Equation (B.7.2.16)**: exact decomposition of the partial prime sum as the prime-power sum
minus the higher-prime-power sum. -/
theorem partialPrimeSum_eq_sub_higher (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) :
    partialPrimeSum w x s =
      partialPrimePowerLogSum w x s - partialHigherPrimePowerLogSum w x s := by
  classical
  set f : IdealPrimePower K → ℂ := fun A ↦
    w.1 (A : Ideal (𝓞 K)) /
      ((primePowerExponent A : ℂ) * (Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ s)
  have hsplit := (Finset.sum_filter_add_sum_filter_not (primePowersLT K x)
    (fun A ↦ 2 ≤ primePowerExponent A) f).symm
  have hfirst : (∑ A ∈ (primePowersLT K x).filter (fun A ↦ ¬ 2 ≤ primePowerExponent A), f A) =
      partialPrimeSum w x s := by
    have himg : (primePowersLT K x).filter (fun A ↦ ¬ 2 ≤ primePowerExponent A) =
        (primesLT K x).image IdealPrimePower.ofPrime := by
      ext A
      simp only [Finset.mem_filter, mem_primePowersLT_iff, Finset.mem_image, mem_primesLT_iff]
      constructor
      · rintro ⟨hlt, hnot⟩
        have hexp1 : primePowerExponent A = 1 := by
          have := primePowerExponent_pos A; omega
        have hpr : Prime (A : Ideal (𝓞 K)) := (primePowerExponent_eq_one_iff A).mp hexp1
        refine ⟨primePowerBase A, ?_, IdealPrimePower.ofPrime_primePowerBase hpr⟩
        have hcoe : (primePowerBase A).asIdeal = (A : Ideal (𝓞 K)) := by
          rw [← primePowerBase_pow_primePowerExponent A, hexp1, pow_one]
        rwa [hcoe]
      · rintro ⟨v, hv, rfl⟩
        exact ⟨by simpa only [IdealPrimePower.coe_ofPrime] using hv, by simp⟩
    rw [himg, Finset.sum_image (fun v _ u _ h ↦ HeightOneSpectrum.ext
      (by simpa using congrArg (fun B : IdealPrimePower K ↦ (B : Ideal (𝓞 K))) h))]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp [f]
  change partialPrimeSum w x s = (∑ A ∈ primePowersLT K x, f A) -
    ∑ A ∈ (primePowersLT K x).filter (fun A ↦ 2 ≤ primePowerExponent A), f A
  rw [hsplit, hfirst]
  ring

section ExplicitK6

variable (K)

/-- Helper: the finite set of pairs `(v, k)` with `N(v)^{k+2} < x`. -/
private def higherPairsLT (x : ℝ) :
    Finset (HeightOneSpectrum (𝓞 K) × ℕ) :=
  let _ := Classical.decEq (HeightOneSpectrum (𝓞 K))
  ((primePowersLT K x).filter (fun A ↦ 2 ≤ primePowerExponent A)).image
    (fun A ↦ (primePowerBase A, primePowerExponent A - 2))

end ExplicitK6

private lemma mem_higherPairsLT_iff (x : ℝ) (vk : HeightOneSpectrum (𝓞 K) × ℕ) :
    vk ∈ higherPairsLT K x ↔ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) < x := by
  classical
  simp only [higherPairsLT, Finset.mem_image, Finset.mem_filter, mem_primePowersLT_iff]
  constructor
  · rintro ⟨A, ⟨hlt, hexp⟩, hpair⟩
    have hb : primePowerBase A = vk.1 := (Prod.mk.inj hpair).1
    have hk : primePowerExponent A - 2 = vk.2 := (Prod.mk.inj hpair).2
    rw [absNorm_eq_absNorm_primePowerBase_pow A, Nat.cast_pow, hb] at hlt
    rwa [← hk, Nat.sub_add_cancel hexp]
  · intro hlt
    set A : IdealPrimePower K := vk.1.idealPrimePowerOf (vk.2 + 1)
    refine ⟨A, ⟨?_, ?_⟩, ?_⟩
    · have hA : Ideal.absNorm (A : Ideal (𝓞 K)) = Ideal.absNorm vk.1.asIdeal ^ (vk.2 + 2) := by
        simp [A, map_pow]
      rw [hA, Nat.cast_pow]; exact hlt
    · have hexp : primePowerExponent A = vk.2 + 2 := by simp [A]
      omega
    · refine Prod.ext (by simp [A]) ?_
      have hexp : primePowerExponent A = vk.2 + 2 := by simp [A]
      omega

private lemma partialHigherPrimePowerLogSum_eq_sum_pairs (w : UnitaryIdealWeight K)
    (x : ℝ) (s : ℂ) :
    partialHigherPrimePowerLogSum w x s =
      ∑ vk ∈ higherPairsLT K x, higherPrimePowerLogTerm w s vk := by
  classical
  rw [partialHigherPrimePowerLogSum, higherPairsLT, Finset.sum_image]
  · refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hexp : 2 ≤ primePowerExponent A := (Finset.mem_filter.mp hA).2
    have hsub : primePowerExponent A - 2 + 2 = primePowerExponent A := Nat.sub_add_cancel hexp
    simp only [higherPrimePowerLogTerm, ← primePowerBase_pow_primePowerExponent A, map_pow,
      Nat.cast_pow, hsub]
    have hcast : ((primePowerExponent A - 2 : ℕ) : ℂ) + 2 = (primePowerExponent A : ℂ) := by
      exact_mod_cast hsub
    rw [hcast, div_pow, ← Complex.natCast_cpow_natCast_mul, Complex.cpow_nat_mul, div_div,
      mul_comm ((primePowerExponent A : ℂ))]
  · intro A hA B hB heq
    have hA2 : 2 ≤ primePowerExponent A := (Finset.mem_filter.mp hA).2
    have hB2 : 2 ≤ primePowerExponent B := (Finset.mem_filter.mp hB).2
    obtain ⟨hb, he⟩ := Prod.mk.inj heq
    exact idealPrimePower_eq_of_base_eq_of_exponent_eq hb (by omega)

/-- **Uniform convergence of the partial higher-prime-power sums** on `{s | 1 ≤ s.re}` to
`higherPrimePowerLogSum w s` as `x → ∞`. -/
theorem tendstoUniformlyOn_partialHigherPrimePowerLogSum (w : UnitaryIdealWeight K) :
    TendstoUniformlyOn (fun (x : ℝ) (s : ℂ) ↦ partialHigherPrimePowerLogSum w x s)
      (higherPrimePowerLogSum w) atTop {s : ℂ | 1 ≤ s.re} := by
  have hrew (x : ℝ) (s : ℂ) (hs : 1 ≤ s.re) :
      higherPrimePowerLogSum w s - partialHigherPrimePowerLogSum w x s =
        ∑' vk : HeightOneSpectrum (𝓞 K) × ℕ,
          if x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
            higherPrimePowerLogTerm w s vk
          else 0 := by
    classical
    have hsum_norm := summable_norm_higherPrimePowerLogTerm w hs
    set F := higherPairsLT K x
    rw [higherPrimePowerLogSum, partialHigherPrimePowerLogSum_eq_sum_pairs]
    have h1 : Summable (fun vk : HeightOneSpectrum (𝓞 K) × ℕ ↦
        if vk ∈ F then higherPrimePowerLogTerm w s vk else 0) :=
      summable_of_ne_finset_zero (s := F) fun vk hvk ↦ by simp [hvk]
    have h2 : Summable (fun vk : HeightOneSpectrum (𝓞 K) × ℕ ↦
        if vk ∉ F then higherPrimePowerLogTerm w s vk else 0) :=
      (hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun vk ↦ by
        by_cases h : vk ∉ F <;> simp [h]).of_norm
    have hsum_F : ∑ vk ∈ F, higherPrimePowerLogTerm w s vk =
        ∑' vk : HeightOneSpectrum (𝓞 K) × ℕ,
          if vk ∈ F then higherPrimePowerLogTerm w s vk else 0 := by
      rw [tsum_eq_sum (s := F) fun vk hvk ↦ by simp [hvk]]
      exact Finset.sum_congr rfl fun vk hvk ↦ by simp [hvk]
    have hsplit : ∑' vk : HeightOneSpectrum (𝓞 K) × ℕ, higherPrimePowerLogTerm w s vk =
        (∑ vk ∈ F, higherPrimePowerLogTerm w s vk) +
          ∑' vk : HeightOneSpectrum (𝓞 K) × ℕ,
            if vk ∉ F then higherPrimePowerLogTerm w s vk else 0 := by
      rw [hsum_F, ← h1.tsum_add h2]
      refine tsum_congr fun vk ↦ ?_
      by_cases hvk : vk ∈ F <;> simp [hvk]
    rw [hsplit, add_sub_cancel_left]
    refine tsum_congr fun vk ↦ ?_
    by_cases hle : x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2)
    · have hnot : vk ∉ F := by rw [mem_higherPairsLT_iff]; linarith
      simp [hle, hnot]
    · have hmem : vk ∈ F := by rw [mem_higherPairsLT_iff]; linarith
      simp [hle, hmem]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 (tendsto_higherPrimePowerMajorantTail_zero K)).2 ε hε]
    with x hx s hs
  rw [dist_eq_norm, hrew x s hs]
  have hdom : Summable fun vk : HeightOneSpectrum (𝓞 K) × ℕ ↦
      if x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
        ((Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹) ^ (vk.2 + 2)
      else 0 :=
    (summable_inv_absNorm_pow_add_two K).of_nonneg_of_le
      (fun vk ↦ by split_ifs <;> positivity)
      (fun vk ↦ by split_ifs <;> [exact le_rfl; positivity])
  have hsn : Summable fun vk : HeightOneSpectrum (𝓞 K) × ℕ ↦
      ‖if x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
        higherPrimePowerLogTerm w s vk
      else 0‖ :=
    hdom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun vk ↦ by
      split_ifs
      · exact norm_higherPrimePowerLogTerm_le w hs vk
      · rw [norm_zero]
  have hle : ‖∑' vk : HeightOneSpectrum (𝓞 K) × ℕ,
      if x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
        higherPrimePowerLogTerm w s vk
      else 0‖ ≤
      ∑' vk : HeightOneSpectrum (𝓞 K) × ℕ,
        if x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
          ((Ideal.absNorm vk.1.asIdeal : ℝ)⁻¹) ^ (vk.2 + 2)
        else 0 :=
    (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_tsum (fun vk ↦ by
      split_ifs
      · exact norm_higherPrimePowerLogTerm_le w hs vk
      · rw [norm_zero]) hdom)
  exact hle.trans_lt hx

/-- **Equation (B.7.2.17)**: the reciprocal partial Euler product
`E_{f, x}(s, w) = ∏_{N(𝔭) < x} (1 - w(𝔭) N(𝔭)^{-s})`. -/
def partialEulerFactorInv (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) : ℂ :=
  ∏ v ∈ primesLT K x, (1 - w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s)

/-- Definitional expansion of `partialEulerFactorInv`. -/
theorem partialEulerFactorInv_def (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) :
    partialEulerFactorInv w x s =
      ∏ v ∈ primesLT K x, (1 - w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s) :=
  (rfl)

/-- **Equation (B.7.2.24)**: the partial Euler product
`∏_{N(𝔭) < x} (1 - w(𝔭) N(𝔭)^{-s})⁻¹`. -/
def partialEulerProd (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) : ℂ :=
  ∏ v ∈ primesLT K x, (1 - w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s)⁻¹

/-- Definitional expansion of `partialEulerProd`. -/
theorem partialEulerProd_def (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) :
    partialEulerProd w x s =
      ∏ v ∈ primesLT K x, (1 - w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s)⁻¹ :=
  (rfl)

/-- `partialEulerProd` is the reciprocal of `partialEulerFactorInv`. -/
theorem partialEulerProd_eq_inv (w : UnitaryIdealWeight K) (x : ℝ) (s : ℂ) :
    partialEulerProd w x s = (partialEulerFactorInv w x s)⁻¹ := by
  rw [partialEulerProd, partialEulerFactorInv, Finset.prod_inv_distrib]

/-- For `1 ≤ s.re`, the local ratio `w(v) / N(v)^s` has norm strictly less than `1`. -/
private lemma norm_unitary_div_cpow_lt_one (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 ≤ s.re)
    (v : HeightOneSpectrum (𝓞 K)) :
    ‖w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s‖ < 1 := by
  have h2 : (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := two_le_absNorm_asIdeal_real v
  have hpos : 0 < Ideal.absNorm v.asIdeal :=
    (NumberField.HeightOneSpectrum.one_lt_absNorm v).trans' zero_lt_one
  rw [norm_div, Complex.norm_natCast_cpow_of_pos hpos]
  have hpow : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ s.re := by
    calc (2 : ℝ) ≤ Ideal.absNorm v.asIdeal := h2
      _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ s.re :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hs
  rw [div_lt_one (by linarith)]
  linarith [w.norm_le_one v.asIdeal]

/-- For `1 ≤ s.re`, every local factor `1 - w(v) / N(v)^s` is nonzero. -/
theorem one_sub_unitary_div_cpow_ne_zero (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 ≤ s.re)
    (v : HeightOneSpectrum (𝓞 K)) :
    1 - w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s ≠ 0 := by
  have hlt := norm_unitary_div_cpow_lt_one w hs v
  intro h
  have heq : w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s = 1 := (sub_eq_zero.mp h).symm
  rw [heq, norm_one] at hlt
  exact lt_irrefl 1 hlt

/-- Local Taylor expansion of `log (1 - w(v) / N(v)^s)` at a prime `v` on `1 ≤ s.re`. -/
private lemma log_one_sub_unitary_div_cpow (w : UnitaryIdealWeight K) {s : ℂ} (hs : 1 ≤ s.re)
    (v : HeightOneSpectrum (𝓞 K)) :
    Complex.log (1 - w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s) =
      -(w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s +
        ∑' k : ℕ, higherPrimePowerLogTerm w s (v, k)) := by
  have hz := norm_unitary_div_cpow_lt_one w hs v
  have hsplit := (hasSum_nat_add_iff' 1).mpr (Complex.hasSum_taylorSeries_neg_log' hz)
  rw [Finset.sum_range_one, Nat.cast_zero, zero_add, pow_one, zero_add, div_one] at hsplit
  have hcongr : ∑' k : ℕ, higherPrimePowerLogTerm w s (v, k) =
      -Complex.log (1 - w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s) -
        w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s := by
    rw [← hsplit.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [higherPrimePowerLogTerm, Nat.cast_add, Nat.cast_one]
    congr 1; ring
  linear_combination hcongr

/-- Splitting the sum of higher-prime-power series over `N(v) < x` into `N(v)^{k+2} < x` and
`N(v)^{k+2} ≥ x`. -/
private lemma sum_primesLT_tsum_higherPrimePowerLogTerm (w : UnitaryIdealWeight K) (x : ℝ)
    {s : ℂ} (hs : 1 ≤ s.re) :
    (∑ v ∈ primesLT K x, ∑' k : ℕ, higherPrimePowerLogTerm w s (v, k)) =
      partialHigherPrimePowerLogSum w x s - higherPrimePowerLogTail w x s := by
  classical
  have hsum_norm := summable_norm_higherPrimePowerLogTerm w hs
  let f1 : HeightOneSpectrum (𝓞 K) × ℕ → ℂ := fun vk ↦
    if (Ideal.absNorm vk.1.asIdeal : ℝ) < x then higherPrimePowerLogTerm w s vk else 0
  let f2 : HeightOneSpectrum (𝓞 K) × ℕ → ℂ := fun vk ↦
    if (Ideal.absNorm vk.1.asIdeal : ℝ) < x ∧
        ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) < x then
      higherPrimePowerLogTerm w s vk
    else 0
  let f3 : HeightOneSpectrum (𝓞 K) × ℕ → ℂ := fun vk ↦
    if (Ideal.absNorm vk.1.asIdeal : ℝ) < x ∧
        x ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) then
      higherPrimePowerLogTerm w s vk
    else 0
  have hsum_ind (p : HeightOneSpectrum (𝓞 K) × ℕ → Prop) [DecidablePred p] :
      Summable (fun vk ↦ if p vk then higherPrimePowerLogTerm w s vk else 0) :=
    (hsum_norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun vk ↦ by
      by_cases h : p vk <;> simp [h]).of_norm
  have hf1 : Summable f1 := hsum_ind _
  have hf2 : Summable f2 := hsum_ind _
  have hf3 : Summable f3 := hsum_ind _
  have hlhs : (∑ v ∈ primesLT K x, ∑' k : ℕ, higherPrimePowerLogTerm w s (v, k)) =
      ∑' vk, f1 vk := by
    rw [hf1.tsum_prod' (fun v ↦ hf1.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2))]
    rw [tsum_eq_sum (s := primesLT K x) fun v hv ↦ ?_]
    · refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hlt : (Ideal.absNorm v.asIdeal : ℝ) < x := mem_primesLT_iff.mp hv
      exact (tsum_congr fun k ↦ by simp [f1, hlt]).symm
    · have hnot : ¬ (Ideal.absNorm v.asIdeal : ℝ) < x := fun h ↦ hv (mem_primesLT_iff.mpr h)
      simp [f1, hnot]
  have hF_iff (vk : HeightOneSpectrum (𝓞 K) × ℕ) :
      vk ∈ higherPairsLT K x ↔ (Ideal.absNorm vk.1.asIdeal : ℝ) < x ∧
        ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) < x := by
    rw [mem_higherPairsLT_iff]
    refine ⟨fun hlt ↦ ⟨?_, hlt⟩, fun h ↦ h.2⟩
    have h2 := two_le_absNorm_asIdeal_real vk.1
    have hle : (Ideal.absNorm vk.1.asIdeal : ℝ) ≤
        ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) := by
      calc (Ideal.absNorm vk.1.asIdeal : ℝ)
          = ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) :=
            pow_le_pow_right₀ (by linarith) (by omega)
    exact hle.trans_lt hlt
  have hpart : partialHigherPrimePowerLogSum w x s = ∑' vk, f2 vk := by
    rw [tsum_eq_sum (s := higherPairsLT K x) fun vk hvk ↦ by
        simp [f2, mt (hF_iff vk).mpr hvk],
      partialHigherPrimePowerLogSum_eq_sum_pairs]
    exact Finset.sum_congr rfl fun vk hvk ↦ by simp [f2, (hF_iff vk).mp hvk]
  have htail : -higherPrimePowerLogTail w x s = ∑' vk, f3 vk := by
    rw [higherPrimePowerLogTail_def, neg_neg]
  rw [hlhs, hpart, sub_eq_add_neg, htail, ← hf2.tsum_add hf3]
  refine tsum_congr fun vk ↦ ?_
  dsimp only [f1, f2, f3]
  by_cases h1 : (Ideal.absNorm vk.1.asIdeal : ℝ) < x
  · by_cases h2 : ((Ideal.absNorm vk.1.asIdeal : ℝ)) ^ (vk.2 + 2) < x
    · simp [h1, h2, not_le.mpr h2]
    · simp [h1, h2, le_of_not_gt h2]
  · simp [h1]

/-- **Exact exponential identity connecting `partialEulerFactorInv w x s`,
`partialPrimePowerLogSum w x s`, and `higherPrimePowerLogTail w x s`** on `1 ≤ s.re`:
`E_{f, x}(s, w) = exp (- partialPrimePowerLogSum w x s + higherPrimePowerLogTail w x s)`. -/
theorem partialEulerFactorInv_eq_exp (w : UnitaryIdealWeight K) (x : ℝ) {s : ℂ} (hs : 1 ≤ s.re) :
    partialEulerFactorInv w x s =
      Complex.exp (-partialPrimePowerLogSum w x s + higherPrimePowerLogTail w x s) := by
  have hE_exp : partialEulerFactorInv w x s =
      Complex.exp (∑ v ∈ primesLT K x,
        Complex.log (1 - w.1 v.asIdeal / (Ideal.absNorm v.asIdeal : ℂ) ^ s)) := by
    rw [partialEulerFactorInv, Complex.exp_sum]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    exact (Complex.exp_log (one_sub_unitary_div_cpow_ne_zero w hs v)).symm
  rw [hE_exp]
  congr 1
  simp_rw [log_one_sub_unitary_div_cpow w hs, Finset.sum_neg_distrib, Finset.sum_add_distrib]
  have htot := sum_primesLT_tsum_higherPrimePowerLogTerm w x hs
  have hpp := partialPrimeSum_eq_sub_higher w x s
  change -(partialPrimeSum w x s +
      ∑ v ∈ primesLT K x, ∑' k : ℕ, higherPrimePowerLogTerm w s (v, k)) =
    -partialPrimePowerLogSum w x s + higherPrimePowerLogTail w x s
  rw [htot, hpp]
  ring

end TauCeti.LFunctions
