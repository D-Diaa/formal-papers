module

public import PaperLib.NumberTheory.LocalField.TateIntegral
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Finite-Place Euler Polynomials and Vertically Periodic Strip Bounds

This module develops the analytic theory of finite-place Euler polynomials
$$E_v(s) = 1 - N(\mathfrak{p}_v)^{-s}, \qquad E_S(s) = \prod_{v \in S} E_v(s)$$
attached to height-one prime ideals $v$ of the ring of integers $\mathcal{O}_K$ of a number field
$K$, together with general vertical-strip bounds for iterated derivatives of vertically periodic
entire functions and the reciprocity bridge to the unramified local Euler factor
$\zeta_L(s) = (1 - q_L^{-s})^{-1}$ (`TauCeti.localEulerFactor`) of a nonarchimedean local field.

## Main declarations

* `NumberField.IdelicZeta.localEulerPoly`, `NumberField.IdelicZeta.eulerPoly`: the local factor
  $1 - N(\mathfrak{p}_v)^{-s}$ and finite-set product
  $\prod_{v \in S} (1 - N(\mathfrak{p}_v)^{-s})$.
* `NumberField.IdelicZeta.differentiable_localEulerPoly`,
  `NumberField.IdelicZeta.differentiable_eulerPoly`,
  `NumberField.IdelicZeta.analyticOnNhd_eulerPoly`: entireness and analyticity on $\mathbb{C}$.
* `NumberField.IdelicZeta.localEulerPoly_eq_zero_iff`,
  `NumberField.IdelicZeta.re_eq_zero_of_localEulerPoly_eq_zero`,
  `NumberField.IdelicZeta.re_eq_zero_of_eulerPoly_eq_zero`,
  `NumberField.IdelicZeta.eulerPoly_ne_zero_of_re_ne_zero`,
  `NumberField.IdelicZeta.localEulerPoly_zero`,
  `NumberField.IdelicZeta.eulerPoly_zero_eq_zero_of_nonempty`: exact zero locus on the imaginary
  axis $\mathrm{Re}(s) = 0$.
* `NumberField.IdelicZeta.iteratedDeriv_localEulerPoly`: closed-form formula for the $n$-th
  derivative ($n \ge 1$) of $E_v(s)$.
* `NumberField.IdelicZeta.norm_iteratedDeriv_localEulerPoly_le`,
  `NumberField.IdelicZeta.exists_norm_iteratedDeriv_eulerPoly_le_of_le_re`,
  `NumberField.IdelicZeta.exists_norm_iteratedDeriv_eulerPoly_le`: uniform bounds on all iterated
  derivatives of $E_v$ and $E_S$ on right half-planes and vertical strips
  $a \le \mathrm{Re}(s) \le b$.
* `NumberField.IdelicZeta.iteratedDeriv_periodic_im`,
  `NumberField.IdelicZeta.exists_norm_iteratedDeriv_le_of_periodic_im`,
  `NumberField.IdelicZeta.localEulerPoly_periodic_im`: vertical periodicity of derivatives and
  uniform vertical-strip boundedness of all derivatives of vertically periodic entire functions.
* `NumberField.IdelicZeta.localEulerFactor_mul_one_sub_eq_one`,
  `NumberField.IdelicZeta.one_sub_cpow_neg_periodic_im`,
  `NumberField.IdelicZeta.exists_norm_iteratedDeriv_one_sub_residueCard_le`: bridge to
  `TauCeti.localEulerFactor` on a nonarchimedean local field $L$.
* `NumberField.IdelicZeta.exists_rat_eulerPoly_witness`: concrete non-vacuity witness over
  $\mathbb{Q}$ at the prime $2$.

## Source correspondence

Reusable number-theoretic and complex-analytic helper module supporting idelic zeta function
constructions and finite-place Euler factor estimates.
-/

public section

noncomputable section

open Complex IsDedekindDomain Set
open scoped NumberField ValuativeRel

namespace NumberField.IdelicZeta

/-! ### Helper Lemmas on `1 - q^(-s)` for Natural Numbers `q > 1` -/

section NatBaseHelpers

private lemma log_natCast_pos {q : ℕ} (hq : 1 < q) : 0 < Real.log (q : ℝ) :=
  Real.log_pos (by exact_mod_cast hq)

private lemma complex_log_natCast_eq {q : ℕ} :
    Complex.log (q : ℂ) = ((Real.log (q : ℝ) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg q)]

private lemma complex_log_natCast_ne_zero {q : ℕ} (hq : 1 < q) :
    Complex.log (q : ℂ) ≠ 0 := by
  rw [complex_log_natCast_eq]
  exact Complex.ofReal_ne_zero.mpr (log_natCast_pos hq).ne'

private lemma one_sub_natCast_cpow_neg_eq_exp {q : ℕ} (hq : 1 < q) (s : ℂ) :
    1 - (q : ℂ) ^ (-s) = 1 - Complex.exp (-Complex.log (q : ℂ) * s) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Complex.cpow_def_of_ne_zero hq0]
  congr 2
  ring

private lemma differentiable_one_sub_natCast_cpow_neg {q : ℕ} (hq : 1 < q) :
    Differentiable ℂ (fun s : ℂ ↦ 1 - (q : ℂ) ^ (-s)) := by
  have hfn : (fun s : ℂ ↦ 1 - (q : ℂ) ^ (-s)) =
      fun s : ℂ ↦ 1 - Complex.exp (-Complex.log (q : ℂ) * s) :=
    funext (one_sub_natCast_cpow_neg_eq_exp hq)
  rw [hfn]
  exact (differentiable_const (1 : ℂ)).sub
    ((differentiable_const (-Complex.log (q : ℂ))).mul differentiable_id).cexp

private lemma one_sub_natCast_cpow_neg_periodic_im {q : ℕ} (hq : 1 < q) (s : ℂ) :
    1 - (q : ℂ) ^ (-(s + ((2 * Real.pi / Real.log (q : ℝ) : ℝ) : ℂ) * I)) =
      1 - (q : ℂ) ^ (-s) := by
  rw [one_sub_natCast_cpow_neg_eq_exp hq, one_sub_natCast_cpow_neg_eq_exp hq]
  congr 1
  have harg : -Complex.log (q : ℂ) * (s + ((2 * Real.pi / Real.log (q : ℝ) : ℝ) : ℂ) * I) =
      (-Complex.log (q : ℂ) * s) + ((-1 : ℤ) : ℂ) * (2 * Real.pi * I) := by
    have hlogc : Complex.log (q : ℂ) ≠ 0 := complex_log_natCast_ne_zero hq
    rw [show ((2 * Real.pi / Real.log (q : ℝ) : ℝ) : ℂ) =
        2 * (Real.pi : ℂ) / Complex.log (q : ℂ) by
      rw [complex_log_natCast_eq]; push_cast; rfl]
    field_simp [hlogc]
    push_cast
    ring
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma one_sub_natCast_cpow_neg_eq_zero_iff {q : ℕ} (hq : 1 < q) (s : ℂ) :
    1 - (q : ℂ) ^ (-s) = 0 ↔
      ∃ k : ℤ, s = -(2 * Real.pi * k : ℝ) * I / Complex.log (q : ℂ) := by
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlog : Complex.log (q : ℂ) ≠ 0 := complex_log_natCast_ne_zero hq
  rw [sub_eq_zero, eq_comm, Complex.cpow_def_of_ne_zero hq0, Complex.exp_eq_one_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, mul_left_cancel₀ hlog ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · rw [mul_div_cancel₀ _ hlog]
    push_cast at hk ⊢
    linear_combination -hk
  · subst hk
    rw [neg_mul, neg_div, neg_neg, mul_div_cancel₀ _ hlog]
    push_cast
    ring

private lemma re_eq_zero_of_one_sub_natCast_cpow_neg_eq_zero {q : ℕ} (hq : 1 < q) {s : ℂ}
    (hs : 1 - (q : ℂ) ^ (-s) = 0) : s.re = 0 := by
  obtain ⟨k, rfl⟩ := (one_sub_natCast_cpow_neg_eq_zero_iff hq s).mp hs
  rw [complex_log_natCast_eq, div_eq_mul_inv, mul_assoc, mul_comm I, ← mul_assoc,
    ← Complex.ofReal_neg, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.mul_I_re,
    Complex.ofReal_im, neg_zero]

private lemma iteratedDeriv_one_sub_natCast_cpow_neg {q : ℕ} (hq : 1 < q) {n : ℕ} (hn : 1 ≤ n)
    (s : ℂ) :
    iteratedDeriv n (fun z : ℂ ↦ 1 - (q : ℂ) ^ (-z)) s =
      -(-Complex.log (q : ℂ)) ^ n * (q : ℂ) ^ (-s) := by
  have hfn : (fun z : ℂ ↦ 1 - (q : ℂ) ^ (-z)) =
      fun z : ℂ ↦ (1 : ℂ) - Complex.exp (-Complex.log (q : ℂ) * z) :=
    funext (one_sub_natCast_cpow_neg_eq_exp hq)
  rw [hfn]
  have hcd1 : ContDiffAt ℂ n (fun _ : ℂ ↦ (1 : ℂ)) s := contDiffAt_const
  have hcd2 : ContDiffAt ℂ n (fun z : ℂ ↦ Complex.exp (-Complex.log (q : ℂ) * z)) s :=
    (contDiffAt_const.mul contDiffAt_id).cexp
  rw [iteratedDeriv_fun_sub hcd1 hcd2]
  have hconst : iteratedDeriv n (fun _ : ℂ ↦ (1 : ℂ)) s = 0 := by
    rw [iteratedDeriv_const]
    simp [Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)]
  have hexp : iteratedDeriv n (fun z : ℂ ↦ Complex.exp (-Complex.log (q : ℂ) * z)) s =
      (-Complex.log (q : ℂ)) ^ n * Complex.exp (-Complex.log (q : ℂ) * s) :=
    congrFun (iteratedDeriv_cexp_const_mul n (-Complex.log (q : ℂ))) s
  rw [hconst, hexp, zero_sub, ← neg_mul]
  have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  congr 1
  rw [Complex.cpow_def_of_ne_zero hq0]
  congr 1
  ring

private lemma norm_natCast_cpow_neg_le {q : ℕ} (hq : 1 < q) {a : ℝ} {s : ℂ} (hs : a ≤ s.re) :
    ‖(q : ℂ) ^ (-s)‖ ≤ (q : ℝ) ^ (-a) := by
  have hq_pos : 0 < q := by omega
  rw [Complex.norm_natCast_cpow_of_pos hq_pos, Complex.neg_re]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq.le) (neg_le_neg hs)

end NatBaseHelpers

/-! ### Vertically Periodic Entire Functions and Uniform Strip Bounds -/

section PeriodicEntire

/-- If $g : \mathbb{C} \to \mathbb{C}$ is vertically periodic with period $i T$
($T \in \mathbb{R}$), then every iterated derivative $g^{(n)}$ is also vertically periodic with
period $i T$. -/
theorem iteratedDeriv_periodic_im {g : ℂ → ℂ} {T : ℝ}
    (hper : ∀ s : ℂ, g (s + (T : ℂ) * I) = g s) (n : ℕ) (s : ℂ) :
    iteratedDeriv n g (s + (T : ℂ) * I) = iteratedDeriv n g s := by
  have hshift := congrFun (iteratedDeriv_comp_add_const n g ((T : ℂ) * I)) s
  have hfun : (fun z : ℂ ↦ g (z + (T : ℂ) * I)) = g := funext hper
  rw [hfun] at hshift
  exact hshift.symm

private lemma periodic_im_zsmul {f : ℂ → ℂ} {T : ℝ}
    (hper : ∀ s : ℂ, f (s + (T : ℂ) * I) = f s) (k : ℤ) (s : ℂ) :
    f (s + (k : ℂ) * ((T : ℂ) * I)) = f s := by
  induction k using Int.induction_on with
  | zero => simp
  | succ m hm =>
    have hstep : s + (((m : ℤ) + 1 : ℤ) : ℂ) * ((T : ℂ) * I) =
        (s + ((m : ℤ) : ℂ) * ((T : ℂ) * I)) + (T : ℂ) * I := by
      push_cast
      ring
    rw [hstep, hper, hm]
  | pred m hm =>
    have hstep : (s + ((-(m : ℤ) - 1 : ℤ) : ℂ) * ((T : ℂ) * I)) + (T : ℂ) * I =
        s + ((-(m : ℤ) : ℤ) : ℂ) * ((T : ℂ) * I) := by
      push_cast
      ring
    rw [← hper (s + ((-(m : ℤ) - 1 : ℤ) : ℂ) * ((T : ℂ) * I)), hstep, hm]

/-- Every iterated derivative of a vertically periodic entire function
$g : \mathbb{C} \to \mathbb{C}$ with positive vertical period $T > 0$ is uniformly bounded on every
closed vertical strip $a \le \mathrm{Re}(s) \le b$. -/
theorem exists_norm_iteratedDeriv_le_of_periodic_im {g : ℂ → ℂ} {T : ℝ}
    (hg : Differentiable ℂ g) (hT : 0 < T)
    (hper : ∀ s : ℂ, g (s + (T : ℂ) * I) = g s) {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc a b → ‖iteratedDeriv n g s‖ ≤ C := by
  have hcont : Continuous (iteratedDeriv n g) :=
    (hg.contDiff (n := (n : ℕ))).continuous_iteratedDeriv n le_rfl
  let K : Set ℂ := Icc a b ×ℂ Icc 0 T
  have hK_compact : IsCompact K := isCompact_Icc.reProdIm isCompact_Icc
  have hK_nonempty : K.Nonempty :=
    ⟨⟨a, 0⟩, Complex.mem_reProdIm.mpr ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hT.le⟩⟩⟩
  obtain ⟨z₀, _, hz₀⟩ := hK_compact.exists_isMaxOn hK_nonempty hcont.norm.continuousOn
  refine ⟨‖iteratedDeriv n g z₀‖ + 1, by positivity, fun s hs ↦ ?_⟩
  let k : ℤ := ⌊s.im / T⌋
  let w : ℂ := s + (-k : ℤ) * ((T : ℂ) * I)
  have hw_re : w.re = s.re := by
    simp [w, Complex.add_re, Complex.mul_re]
  have hw_im : w.im = s.im - (k : ℝ) * T := by
    simp [w, Complex.add_im, Complex.mul_im]
    ring
  have hw_im_nonneg : 0 ≤ w.im := by
    rw [hw_im]
    have hle : (k : ℝ) ≤ s.im / T := Int.floor_le (s.im / T)
    have hmul : (k : ℝ) * T ≤ s.im := (le_div_iff₀ hT).mp hle
    linarith
  have hw_im_le : w.im ≤ T := by
    rw [hw_im]
    have hlt : s.im / T < (k : ℝ) + 1 := Int.lt_floor_add_one (s.im / T)
    have hmul : s.im < ((k : ℝ) + 1) * T := (div_lt_iff₀ hT).mp hlt
    linarith
  have hw_mem : w ∈ K := Complex.mem_reProdIm.mpr ⟨by simpa [hw_re] using hs,
    ⟨hw_im_nonneg, hw_im_le⟩⟩
  have hper_n : ∀ z : ℂ, iteratedDeriv n g (z + (T : ℂ) * I) = iteratedDeriv n g z :=
    iteratedDeriv_periodic_im hper n
  have hshift : iteratedDeriv n g w = iteratedDeriv n g s := by
    simpa [w] using periodic_im_zsmul hper_n (-k) s
  rw [← hshift]
  exact (hz₀ hw_mem).trans (by linarith)

end PeriodicEntire

/-! ### Finite-Place Euler Polynomials for Number Fields -/

section NumberFieldEulerPoly

variable {K : Type*} [Field K] [NumberField K]

/-- The local Euler polynomial $E_v(s) = 1 - N(\mathfrak{p}_v)^{-s}$ at a finite place
$v \in \mathrm{Spec}^1(\mathcal{O}_K)$. -/
@[expose] def localEulerPoly (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) : ℂ :=
  1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)

/-- Defining formula for `localEulerPoly`. -/
theorem localEulerPoly_def (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    localEulerPoly v s = 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) := rfl

/-- The finite-place Euler polynomial $E_S(s) = \prod_{v \in S} (1 - N(\mathfrak{p}_v)^{-s})$
over a finite set $S$ of height-one primes of $\mathcal{O}_K$. -/
@[expose] def eulerPoly (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) : ℂ :=
  ∏ v ∈ S, localEulerPoly v s

/-- Defining formula for `eulerPoly`. -/
theorem eulerPoly_def (S : Finset (HeightOneSpectrum (𝓞 K))) (s : ℂ) :
    eulerPoly S s = ∏ v ∈ S, localEulerPoly v s := rfl

/-- The Euler polynomial over the empty set of places is identically $1$. -/
@[simp, grind =]
theorem eulerPoly_empty (s : ℂ) :
    eulerPoly (∅ : Finset (HeightOneSpectrum (𝓞 K))) s = 1 := by
  simp [eulerPoly_def]

/-- Multiplicativity of `eulerPoly` under inserting a new finite place. -/
@[simp, grind =]
theorem eulerPoly_insert [DecidableEq (HeightOneSpectrum (𝓞 K))]
    {v : HeightOneSpectrum (𝓞 K)} {S : Finset (HeightOneSpectrum (𝓞 K))} (hv : v ∉ S) (s : ℂ) :
    eulerPoly (insert v S) s = localEulerPoly v s * eulerPoly S s := by
  simp [eulerPoly_def, Finset.prod_insert hv]

/-- Each local Euler polynomial $E_v(s) = 1 - N(\mathfrak{p}_v)^{-s}$ is an entire function. -/
theorem differentiable_localEulerPoly (v : HeightOneSpectrum (𝓞 K)) :
    Differentiable ℂ (localEulerPoly v) :=
  differentiable_one_sub_natCast_cpow_neg (NumberField.HeightOneSpectrum.one_lt_absNorm v)

/-- Every finite-place Euler polynomial $E_S(s)$ is an entire function. -/
theorem differentiable_eulerPoly (S : Finset (HeightOneSpectrum (𝓞 K))) :
    Differentiable ℂ (eulerPoly S) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have hfun : eulerPoly (∅ : Finset (HeightOneSpectrum (𝓞 K))) = fun _ ↦ (1 : ℂ) :=
      funext eulerPoly_empty
    rw [hfun]
    exact differentiable_const 1
  | insert v S hv ih =>
    have hfun : eulerPoly (insert v S) = fun z ↦ localEulerPoly v z * eulerPoly S z :=
      funext (eulerPoly_insert hv)
    rw [hfun]
    exact (differentiable_localEulerPoly v).mul ih

/-- Every finite-place Euler polynomial $E_S$ is analytic on all of $\mathbb{C}$. -/
theorem analyticOnNhd_eulerPoly (S : Finset (HeightOneSpectrum (𝓞 K))) :
    AnalyticOnNhd ℂ (eulerPoly S) univ :=
  fun z _ ↦ (differentiable_eulerPoly S).analyticAt z

/-- Characterization of the zeros of $E_v(s) = 1 - N(\mathfrak{p}_v)^{-s}$:
$E_v(s) = 0$ if and only if $s = -2\pi i k / \log N(\mathfrak{p}_v)$ for some $k \in \mathbb{Z}$. -/
theorem localEulerPoly_eq_zero_iff (v : HeightOneSpectrum (𝓞 K)) (s : ℂ) :
    localEulerPoly v s = 0 ↔
      ∃ k : ℤ, s = -(2 * Real.pi * k : ℝ) * I / Complex.log (Ideal.absNorm v.asIdeal) :=
  one_sub_natCast_cpow_neg_eq_zero_iff (NumberField.HeightOneSpectrum.one_lt_absNorm v) s

/-- Every zero of $E_v(s)$ lies on the imaginary axis $\mathrm{Re}(s) = 0$. -/
theorem re_eq_zero_of_localEulerPoly_eq_zero {v : HeightOneSpectrum (𝓞 K)} {s : ℂ}
    (hs : localEulerPoly v s = 0) : s.re = 0 :=
  re_eq_zero_of_one_sub_natCast_cpow_neg_eq_zero
    (NumberField.HeightOneSpectrum.one_lt_absNorm v) hs

/-- Every zero of a finite-place Euler polynomial $E_S(s)$ lies on the imaginary axis
$\mathrm{Re}(s) = 0$. -/
theorem re_eq_zero_of_eulerPoly_eq_zero {S : Finset (HeightOneSpectrum (𝓞 K))} {s : ℂ}
    (hs : eulerPoly S s = 0) : s.re = 0 := by
  rw [eulerPoly_def, Finset.prod_eq_zero_iff] at hs
  obtain ⟨v, _, hv⟩ := hs
  exact re_eq_zero_of_localEulerPoly_eq_zero hv

/-- A finite-place Euler polynomial $E_S(s)$ is nonvanishing whenever $\mathrm{Re}(s) \ne 0$. -/
theorem eulerPoly_ne_zero_of_re_ne_zero (S : Finset (HeightOneSpectrum (𝓞 K))) {s : ℂ}
    (hs : s.re ≠ 0) : eulerPoly S s ≠ 0 :=
  fun h ↦ hs (re_eq_zero_of_eulerPoly_eq_zero h)

/-- At $s = 0$, every local Euler polynomial vanishes. -/
@[simp, grind =]
theorem localEulerPoly_zero (v : HeightOneSpectrum (𝓞 K)) : localEulerPoly v 0 = 0 := by
  simp [localEulerPoly_def]

/-- For any nonempty finite set $S$ of finite places, $E_S(0) = 0$. -/
theorem eulerPoly_zero_eq_zero_of_nonempty {S : Finset (HeightOneSpectrum (𝓞 K))}
    (hS : S.Nonempty) : eulerPoly S 0 = 0 := by
  obtain ⟨v, hv⟩ := hS
  rw [eulerPoly_def]
  exact Finset.prod_eq_zero hv (localEulerPoly_zero v)

/-- Closed-form formula for the $n$-th derivative ($n \ge 1$) of $E_v(s)$:
$$E_v^{(n)}(s) = -(-\log N(\mathfrak{p}_v))^n \, N(\mathfrak{p}_v)^{-s}.$$ -/
theorem iteratedDeriv_localEulerPoly (v : HeightOneSpectrum (𝓞 K)) {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    iteratedDeriv n (localEulerPoly v) s =
      -(-Complex.log (Ideal.absNorm v.asIdeal : ℂ)) ^ n *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) :=
  iteratedDeriv_one_sub_natCast_cpow_neg (NumberField.HeightOneSpectrum.one_lt_absNorm v) hn s

/-- Vertical periodicity of $E_v(s)$ with positive period
$2\pi / \log N(\mathfrak{p}_v) > 0$. -/
theorem localEulerPoly_periodic_im (v : HeightOneSpectrum (𝓞 K)) :
    0 < 2 * Real.pi / Real.log (Ideal.absNorm v.asIdeal : ℝ) ∧
      ∀ s : ℂ,
        localEulerPoly v
          (s + ((2 * Real.pi / Real.log (Ideal.absNorm v.asIdeal : ℝ) : ℝ) : ℂ) * I) =
          localEulerPoly v s :=
  ⟨div_pos (by positivity) (log_natCast_pos (NumberField.HeightOneSpectrum.one_lt_absNorm v)),
    fun s ↦ one_sub_natCast_cpow_neg_periodic_im
      (NumberField.HeightOneSpectrum.one_lt_absNorm v) s⟩

/-- Explicit uniform upper bound on $\lVert E_v^{(n)}(s) \rVert$ in the right half-plane
$\mathrm{Re}(s) \ge a$, independent of $\mathrm{Im}(s)$. -/
theorem norm_iteratedDeriv_localEulerPoly_le (v : HeightOneSpectrum (𝓞 K)) (n : ℕ) {a : ℝ}
    {s : ℂ} (hs : a ≤ s.re) :
    ‖iteratedDeriv n (localEulerPoly v) s‖ ≤
      (if n = 0 then 1 else 0) +
        (Real.log (Ideal.absNorm v.asIdeal : ℝ)) ^ n * (Ideal.absNorm v.asIdeal : ℝ) ^ (-a) := by
  have hnorm : 1 < Ideal.absNorm v.asIdeal := NumberField.HeightOneSpectrum.one_lt_absNorm v
  by_cases hn : n = 0
  · subst hn
    simp only [iteratedDeriv_zero, ↓reduceIte, pow_zero, one_mul, localEulerPoly_def]
    calc ‖1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖
        ≤ ‖(1 : ℂ)‖ + ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := norm_sub_le _ _
      _ = 1 + ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ := by rw [norm_one]
      _ ≤ 1 + (Ideal.absNorm v.asIdeal : ℝ) ^ (-a) :=
          add_le_add_right (norm_natCast_cpow_neg_le hnorm hs) 1
  · have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
    rw [ite_eq_right_iff.mpr (fun h ↦ (hn h).elim), zero_add,
      iteratedDeriv_localEulerPoly v hn1 s, norm_mul, norm_neg, norm_pow, norm_neg,
      complex_log_natCast_eq, Complex.norm_real,
      Real.norm_of_nonneg (log_natCast_pos hnorm).le]
    exact mul_le_mul_of_nonneg_left (norm_natCast_cpow_neg_le hnorm hs)
      (pow_nonneg (log_natCast_pos hnorm).le n)

/-- Every iterated derivative of a finite-place Euler polynomial $E_S(s)$ is uniformly bounded on
every right half-plane $\mathrm{Re}(s) \ge a$. -/
theorem exists_norm_iteratedDeriv_eulerPoly_le_of_le_re (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a : ℝ) (n : ℕ) :
    ∃ C > 0, ∀ s : ℂ, a ≤ s.re → ‖iteratedDeriv n (eulerPoly S) s‖ ≤ C := by
  classical
  induction S using Finset.induction_on generalizing n with
  | empty =>
    refine ⟨2, by norm_num, fun s _ ↦ ?_⟩
    have hfun : eulerPoly (∅ : Finset (HeightOneSpectrum (𝓞 K))) = fun _ ↦ (1 : ℂ) :=
      funext eulerPoly_empty
    rw [hfun, iteratedDeriv_const]
    by_cases hn : n = 0
    · simp [hn]
    · simp [hn]
  | insert v S hv ih =>
    have hfn : eulerPoly (insert v S) = fun z ↦ localEulerPoly v z * eulerPoly S z :=
      funext (eulerPoly_insert hv)
    choose C hC_pos hC_bound using ih
    let Lv : ℕ → ℝ := fun i ↦
      (if i = 0 then 1 else 0) +
        (Real.log (Ideal.absNorm v.asIdeal : ℝ)) ^ i * (Ideal.absNorm v.asIdeal : ℝ) ^ (-a)
    let M : ℝ := ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * Lv i * C (n - i)
    have hLv_nonneg : ∀ i, 0 ≤ Lv i := fun i ↦ by
      dsimp only [Lv]
      have h1 : (0 : ℝ) ≤ if i = 0 then 1 else 0 := by split_ifs <;> norm_num
      have h2 : 0 ≤ (Real.log (Ideal.absNorm v.asIdeal : ℝ)) ^ i :=
        pow_nonneg (log_natCast_pos (NumberField.HeightOneSpectrum.one_lt_absNorm v)).le i
      have h3 : 0 ≤ (Ideal.absNorm v.asIdeal : ℝ) ^ (-a) :=
        Real.rpow_nonneg (Nat.cast_nonneg _) _
      exact add_nonneg h1 (mul_nonneg h2 h3)
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hLv_nonneg i)) (hC_pos (n - i)).le
    refine ⟨M + 1, by linarith, fun s hs ↦ ?_⟩
    have hcd_v : ContDiffAt ℂ n (localEulerPoly v) s :=
      ((differentiable_localEulerPoly v).contDiff (n := (n : ℕ))).contDiffAt
    have hcd_S : ContDiffAt ℂ n (eulerPoly S) s :=
      ((differentiable_eulerPoly S).contDiff (n := (n : ℕ))).contDiffAt
    rw [hfn, iteratedDeriv_fun_mul hcd_v hcd_S]
    have hsum : ‖∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * iteratedDeriv i (localEulerPoly v) s *
          iteratedDeriv (n - i) (eulerPoly S) s‖ ≤ M := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [norm_mul, norm_mul, Complex.norm_natCast]
      have hv_le : ‖iteratedDeriv i (localEulerPoly v) s‖ ≤ Lv i :=
        norm_iteratedDeriv_localEulerPoly_le v i hs
      have hS_le : ‖iteratedDeriv (n - i) (eulerPoly S) s‖ ≤ C (n - i) :=
        hC_bound (n - i) s hs
      have hmul1 : (n.choose i : ℝ) * ‖iteratedDeriv i (localEulerPoly v) s‖ ≤
          (n.choose i : ℝ) * Lv i :=
        mul_le_mul_of_nonneg_left hv_le (Nat.cast_nonneg _)
      exact mul_le_mul hmul1 hS_le (norm_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) (hLv_nonneg i))
    exact hsum.trans (by linarith)

/-- Every iterated derivative of a finite-place Euler polynomial $E_S(s)$ is uniformly bounded on
every closed vertical strip $a \le \mathrm{Re}(s) \le b$. -/
theorem exists_norm_iteratedDeriv_eulerPoly_le (S : Finset (HeightOneSpectrum (𝓞 K)))
    (a b : ℝ) (n : ℕ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc a b → ‖iteratedDeriv n (eulerPoly S) s‖ ≤ C := by
  obtain ⟨C, hC_pos, hC⟩ := exists_norm_iteratedDeriv_eulerPoly_le_of_le_re S a n
  exact ⟨C, hC_pos, fun s hs ↦ hC s hs.1⟩

end NumberFieldEulerPoly

/-! ### Bridge to `TauCeti.localEulerFactor` on Nonarchimedean Local Fields -/

section LocalFieldBridge

variable (L : Type*) [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L]

/-- Reciprocity identity between `TauCeti.localEulerFactor L s = (1 - q_L^{-s})^{-1}` and the
local Euler polynomial $1 - q_L^{-s}$ off the imaginary axis $\mathrm{Re}(s) = 0$. -/
theorem localEulerFactor_mul_one_sub_eq_one {s : ℂ} (hs : s.re ≠ 0) :
    TauCeti.localEulerFactor L s * (1 - (Nat.card 𝓀[L] : ℂ) ^ (-s)) = 1 := by
  have hne : 1 - (Nat.card 𝓀[L] : ℂ) ^ (-s) ≠ 0 := by
    intro h0
    exact hs (re_eq_zero_of_one_sub_natCast_cpow_neg_eq_zero
      (Finite.one_lt_card : 1 < Nat.card 𝓀[L]) h0)
  rw [TauCeti.localEulerFactor_def, inv_mul_cancel₀ hne]

/-- The local Euler polynomial $1 - q_L^{-s}$ of a nonarchimedean local field $L$ is vertically
periodic with positive period $2\pi / \log q_L > 0$. -/
theorem one_sub_cpow_neg_periodic_im :
    0 < 2 * Real.pi / Real.log (Nat.card 𝓀[L] : ℝ) ∧
      ∀ s : ℂ,
        1 - (Nat.card 𝓀[L] : ℂ) ^
          (-(s + ((2 * Real.pi / Real.log (Nat.card 𝓀[L] : ℝ) : ℝ) : ℂ) * I)) =
          1 - (Nat.card 𝓀[L] : ℂ) ^ (-s) :=
  ⟨div_pos (by positivity) (log_natCast_pos (Finite.one_lt_card : 1 < Nat.card 𝓀[L])),
    fun s ↦ one_sub_natCast_cpow_neg_periodic_im (Finite.one_lt_card : 1 < Nat.card 𝓀[L]) s⟩

/-- Every iterated derivative of $s \mapsto 1 - q_L^{-s}$ is uniformly bounded on every closed
vertical strip $a \le \mathrm{Re}(s) \le b$. -/
theorem exists_norm_iteratedDeriv_one_sub_residueCard_le {a b : ℝ} (hab : a ≤ b) (n : ℕ) :
    ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc a b →
      ‖iteratedDeriv n (fun z : ℂ ↦ 1 - (Nat.card 𝓀[L] : ℂ) ^ (-z)) s‖ ≤ C :=
  exists_norm_iteratedDeriv_le_of_periodic_im
    (differentiable_one_sub_natCast_cpow_neg (Finite.one_lt_card : 1 < Nat.card 𝓀[L]))
    (one_sub_cpow_neg_periodic_im L).1 (one_sub_cpow_neg_periodic_im L).2 hab n

end LocalFieldBridge

/-! ### Concrete Non-Vacuity Witness over `ℚ` -/

section RatWitness

/-- Concrete non-vacuity witness over $\mathbb{Q}$: there exists a finite place
$v \in \mathrm{Spec}^1(\mathcal{O}_{\mathbb{Q}})$ of norm $2$ such that
$E_{\{v\}}(0) = 0$, $E_{\{v\}}(1) \ne 0$, and every iterated derivative $E_{\{v\}}^{(n)}$ is
uniformly bounded on the vertical strip $-2 \le \mathrm{Re}(s) \le 2$. -/
theorem exists_rat_eulerPoly_witness :
    ∃ v : HeightOneSpectrum (𝓞 ℚ),
      Ideal.absNorm v.asIdeal = 2 ∧
      eulerPoly ({v} : Finset (HeightOneSpectrum (𝓞 ℚ))) 0 = 0 ∧
      eulerPoly ({v} : Finset (HeightOneSpectrum (𝓞 ℚ))) 1 ≠ 0 ∧
      ∀ n : ℕ, ∃ C > 0, ∀ s : ℂ, s.re ∈ Icc (-2 : ℝ) 2 →
        ‖iteratedDeriv n (eulerPoly ({v} : Finset (HeightOneSpectrum (𝓞 ℚ)))) s‖ ≤ C := by
  obtain ⟨v, hv⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq Nat.prime_two
  refine ⟨v, hv, ?_, ?_, fun n ↦
    exists_norm_iteratedDeriv_eulerPoly_le ({v} : Finset (HeightOneSpectrum (𝓞 ℚ))) (-2 : ℝ) 2 n⟩
  · exact eulerPoly_zero_eq_zero_of_nonempty (Finset.singleton_nonempty v)
  · exact eulerPoly_ne_zero_of_re_ne_zero {v} (by simp)

end RatWitness

end NumberField.IdelicZeta
