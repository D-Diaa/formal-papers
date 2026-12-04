/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HuxleyLargeValues
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Dyadic Dirichlet Polynomials and Classical Large-Value Bounds

Critical-line dyadic Dirichlet polynomials over `Finset.Ico M (2 * M)`, divisor-bounded
coefficient families, maximal $1$-separated large-value sets, critical-line $L^2$ energy, and
classical discrete mean-value and Halász--Montgomery--Huxley large-value bounds, proved
unconditionally under standard Lean axioms in `namespace PaperLib.NumberTheory.Analytic`.

## Main definitions

- `PaperLib.NumberTheory.Analytic.dyadicDirichletPolyHalf`: critical-line dyadic Dirichlet
  polynomial $\sum_{M \le m < 2 M} a_m m^{-1/2 - i t}$.
- `PaperLib.NumberTheory.Analytic.IsDivisorBounded` and
  `PaperLib.NumberTheory.Analytic.IsUniformDivisorBounded`: divisor-boundedness predicates for
  coefficient sequences and scale-indexed families.
- `PaperLib.NumberTheory.Analytic.IsLargeValueSet` and
  `PaperLib.NumberTheory.Analytic.largeValueCard`: $1$-separated large-value sets $U \subseteq T$
  and maximal large-value cardinality $\mathcal{N}_M(\nu; T)$.
- `PaperLib.NumberTheory.Analytic.dyadicL2Energy`: critical-line $L^2$ energy
  $G = \sum_{M \le m < 2 M} \|a_m\|^2 m^{-1}$.

## Main results

- `PaperLib.NumberTheory.Analytic.continuous_dyadicDirichletPolyHalf`,
  `PaperLib.NumberTheory.Analytic.norm_dyadicDirichletPolyHalf_le`,
  `PaperLib.NumberTheory.Analytic.dyadicDirichletPolyHalf_eq_Ioc_add`: continuity, triangle bound,
  and boundary-splitting identity for dyadic Dirichlet polynomials.
- `PaperLib.NumberTheory.Analytic.exists_sum_norm_dyadicDirichletPolyHalf_sq_le` and
  `PaperLib.NumberTheory.Analytic.exists_card_dyadicDirichletPolyHalf_mvt_le`: discrete $L^2$
  mean-value theorem and large-value cardinality bound over `Finset.Ico M (2 * M)`.
- `PaperLib.NumberTheory.Analytic.exists_card_dyadicDirichletPolyHalf_huxley_le`: general
  $L^2$-energy Halász--Montgomery--Huxley large-value bound over `Finset.Ico M (2 * M)`.
- `PaperLib.NumberTheory.Analytic.exists_largeValueCard_mvt_le` and
  `PaperLib.NumberTheory.Analytic.exists_largeValueCard_huxley_le`: unit-bounded large-value
  cardinality bounds for $\mathcal{N}_M(\nu; S)$.

## References

* H. Iwaniec and E. Kowalski, *Analytic Number Theory* (2004), American Mathematical Society
  Colloquium Publications 53, Providence, RI, Ch. 9, ISBN 978-0-8218-3633-0.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory* (2007),
  Cambridge Studies in Advanced Mathematics 97, Cambridge University Press, Cambridge, Ch. 9,
  ISBN 978-0-521-84903-6.
* M. N. Huxley, *On the difference between consecutive primes* (1972), Invent. Math. 15, 164--170.
* [E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*][Titchmarsh1986] (1986), 2nd ed.,
  Oxford University Press, Oxford, Ch. 9, ISBN 0-19-853369-1.

## Tags

dyadic Dirichlet polynomial, large values, discrete mean value theorem, Huxley inequality,
analytic number theory
-/

public section

namespace PaperLib.NumberTheory.Analytic

open Complex Real Filter Set Finset

/-! ### Critical-Line Dyadic Dirichlet Polynomials -/

/-- Critical-line dyadic Dirichlet polynomial $\sum_{M \le m < 2 M} a_m m^{-1/2 - i t}$. -/
@[expose] noncomputable def dyadicDirichletPolyHalf (M : ℕ) (a : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ m ∈ Finset.Ico M (2 * M), a m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)

/-- Definitional equation for `dyadicDirichletPolyHalf`. -/
theorem dyadicDirichletPolyHalf_def (M : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    dyadicDirichletPolyHalf M a t =
      ∑ m ∈ Finset.Ico M (2 * M), a m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) := rfl

/-- At `M = 0`, `dyadicDirichletPolyHalf` vanishes identically. -/
@[simp, grind =] theorem dyadicDirichletPolyHalf_zero_left (a : ℕ → ℂ) (t : ℝ) :
    dyadicDirichletPolyHalf 0 a t = 0 := by
  simp [dyadicDirichletPolyHalf_def]

/-- For identically zero coefficients, `dyadicDirichletPolyHalf` vanishes. -/
@[simp, grind =] theorem dyadicDirichletPolyHalf_zero_coeff (M : ℕ) (t : ℝ) :
    dyadicDirichletPolyHalf M (fun _ ↦ 0) t = 0 := by
  simp [dyadicDirichletPolyHalf_def]

/-- At `M = 1`, `dyadicDirichletPolyHalf 1 a t` reduces to the single coefficient `a 1`. -/
@[simp] theorem dyadicDirichletPolyHalf_one (a : ℕ → ℂ) (t : ℝ) :
    dyadicDirichletPolyHalf 1 a t = a 1 := by
  rw [dyadicDirichletPolyHalf_def, show Finset.Ico 1 (2 * 1) = {1} by decide,
    Finset.sum_singleton]
  simp

/-- Pointwise additivity in the coefficient sequence of `dyadicDirichletPolyHalf`. -/
theorem dyadicDirichletPolyHalf_add (M : ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    dyadicDirichletPolyHalf M (a + b) t =
      dyadicDirichletPolyHalf M a t + dyadicDirichletPolyHalf M b t := by
  simp only [dyadicDirichletPolyHalf_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Pointwise negation in the coefficient sequence of `dyadicDirichletPolyHalf`. -/
theorem dyadicDirichletPolyHalf_neg (M : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    dyadicDirichletPolyHalf M (-a) t = -dyadicDirichletPolyHalf M a t := by
  simp only [dyadicDirichletPolyHalf_def, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Pointwise subtraction in the coefficient sequence of `dyadicDirichletPolyHalf`. -/
theorem dyadicDirichletPolyHalf_sub (M : ℕ) (a b : ℕ → ℂ) (t : ℝ) :
    dyadicDirichletPolyHalf M (a - b) t =
      dyadicDirichletPolyHalf M a t - dyadicDirichletPolyHalf M b t := by
  simp only [dyadicDirichletPolyHalf_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- Scalar homogeneity in the coefficient sequence of `dyadicDirichletPolyHalf`. -/
theorem dyadicDirichletPolyHalf_smul (M : ℕ) (c : ℂ) (a : ℕ → ℂ) (t : ℝ) :
    dyadicDirichletPolyHalf M (fun m ↦ c * a m) t = c * dyadicDirichletPolyHalf M a t := by
  simp only [dyadicDirichletPolyHalf_def, mul_assoc, ← Finset.mul_sum]

private lemma norm_natCast_cpow_neg_half_sub_I {m : ℕ} (hm : 1 ≤ m) (t : ℝ) :
    ‖(m : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr hm)]
  congr 1; rw [Complex.sub_re, Complex.neg_re, Complex.mul_re]; norm_num

/-- Continuity of $t \mapsto M(\frac{1}{2} + it)$ on $\mathbb{R}$. -/
@[fun_prop] theorem continuous_dyadicDirichletPolyHalf (M : ℕ) (a : ℕ → ℂ) :
    Continuous (dyadicDirichletPolyHalf M a) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [show dyadicDirichletPolyHalf 0 a = fun _ ↦ 0 from
      funext (dyadicDirichletPolyHalf_zero_left a)]
    exact continuous_const
  · rw [show dyadicDirichletPolyHalf M a = fun t : ℝ ↦
      ∑ m ∈ Finset.Ico M (2 * M), a m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) from
      funext (dyadicDirichletPolyHalf_def M a)]
    refine continuous_finsetSum _ fun m hm ↦ ?_
    have hm1 : 1 ≤ m := le_trans hM (Finset.mem_Ico.mp hm).1
    exact continuous_const.mul
      (Continuous.const_cpow (by fun_prop) (Or.inl (Nat.cast_ne_zero.mpr (by omega))))

/-- Triangle-inequality bound $\|M(\frac{1}{2} + it)\| \le \sum_{M \le m < 2M} \|a_m\| m^{-1/2}$. -/
theorem norm_dyadicDirichletPolyHalf_le (M : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ‖dyadicDirichletPolyHalf M a t‖ ≤
      ∑ m ∈ Finset.Ico M (2 * M), ‖a m‖ * (m : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp
  · rw [dyadicDirichletPolyHalf_def]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
    rw [norm_mul, norm_natCast_cpow_neg_half_sub_I (le_trans hM (Finset.mem_Ico.mp hm).1)]

/-- Index-shift identity relating `Ico M (2 * M)` to `Ioc (M - 1) (2 * (M - 1))` plus $2M - 1$. -/
theorem dyadicDirichletPolyHalf_eq_Ioc_add {M : ℕ} (hM : 2 ≤ M) (a : ℕ → ℂ) (t : ℝ) :
    dyadicDirichletPolyHalf M a t =
      (∑ m ∈ Finset.Ioc (M - 1) (2 * (M - 1)),
          a m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)) +
        a (2 * M - 1) * ((2 * M - 1 : ℕ) : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) := by
  rw [dyadicDirichletPolyHalf_def]
  have hset :
      Finset.Ico M (2 * M) = insert (2 * M - 1) (Finset.Ioc (M - 1) (2 * (M - 1))) := by
    ext m; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc]; omega
  rw [hset, Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), add_comm]

/-! ### Divisor-Bounded Coefficient Families -/

/-- Divisor-boundedness: $\sum_{1 \le m \le X} \|a_m\|^{2 d} \le C X (\log (2 X))^c$
for $d, X \ge 1$. -/
@[expose] def IsDivisorBounded (a : ℕ → ℂ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ X : ℕ, 1 ≤ X →
    ∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ (2 * d) ≤ C * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ c

/-- Definitional equation for `IsDivisorBounded`. -/
theorem isDivisorBounded_def (a : ℕ → ℂ) :
    IsDivisorBounded a = ∀ d : ℕ, 1 ≤ d → ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ (2 * d) ≤ C * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ c := rfl

/-- Characterization of `IsDivisorBounded` by explicit $2d$-th moment log-power bounds. -/
theorem isDivisorBounded_iff (a : ℕ → ℂ) :
    IsDivisorBounded a ↔ ∀ d : ℕ, 1 ≤ d → ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ (2 * d) ≤ C * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ c :=
  Iff.rfl

/-- Extract an explicit moment bound at exponent $2 d$ from `IsDivisorBounded`. -/
theorem IsDivisorBounded.bound {a : ℕ → ℂ} (ha : IsDivisorBounded a) {d : ℕ} (hd : 1 ≤ d) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ X : ℕ, 1 ≤ X →
      ∑ m ∈ Finset.Icc 1 X, ‖a m‖ ^ (2 * d) ≤ C * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ c :=
  (isDivisorBounded_iff a).mp ha d hd

/-- Uniform divisor-boundedness for a scale-indexed family
$a : \mathbb{N} \to \mathbb{N} \to \mathbb{C}$. -/
@[expose] def IsUniformDivisorBounded (a : ℕ → ℕ → ℂ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ x X : ℕ, 1 ≤ X →
    ∑ m ∈ Finset.Icc 1 X, ‖a x m‖ ^ (2 * d) ≤ C * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ c

/-- Definitional equation for `IsUniformDivisorBounded`. -/
theorem isUniformDivisorBounded_def (a : ℕ → ℕ → ℂ) :
    IsUniformDivisorBounded a = ∀ d : ℕ, 1 ≤ d → ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ x X : ℕ, 1 ≤ X →
      ∑ m ∈ Finset.Icc 1 X, ‖a x m‖ ^ (2 * d) ≤ C * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ c := rfl

/-- Characterization of `IsUniformDivisorBounded` by uniform $2d$-th moment log-power bounds. -/
theorem isUniformDivisorBounded_iff (a : ℕ → ℕ → ℂ) :
    IsUniformDivisorBounded a ↔ ∀ d : ℕ, 1 ≤ d → ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ x X : ℕ, 1 ≤ X →
      ∑ m ∈ Finset.Icc 1 X, ‖a x m‖ ^ (2 * d) ≤
        C * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ c :=
  Iff.rfl

/-- Extract a uniform moment bound at exponent $2 d$ from `IsUniformDivisorBounded`. -/
theorem IsUniformDivisorBounded.bound {a : ℕ → ℕ → ℂ} (ha : IsUniformDivisorBounded a)
    {d : ℕ} (hd : 1 ≤ d) :
    ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ x X : ℕ, 1 ≤ X →
      ∑ m ∈ Finset.Icc 1 X, ‖a x m‖ ^ (2 * d) ≤
        C * (X : ℝ) * (Real.log (2 * (X : ℝ))) ^ c :=
  (isUniformDivisorBounded_iff a).mp ha d hd

/-- Every divisor-bounded sequence gives a uniformly divisor-bounded constant family. -/
theorem IsDivisorBounded.uniform {a : ℕ → ℂ} (ha : IsDivisorBounded a) :
    IsUniformDivisorBounded (fun _ ↦ a) := by
  rw [isUniformDivisorBounded_iff]; intro d hd
  obtain ⟨C, c, hC, hc, hb⟩ := ha.bound hd
  exact ⟨C, c, hC, hc, fun _ X hX ↦ hb X hX⟩

/-- Any uniformly bounded coefficient sequence $\|a_m\| \le B$ ($B \ge 0$) is divisor-bounded. -/
theorem isDivisorBounded_of_norm_le {a : ℕ → ℂ} {B : ℝ} (hB : 0 ≤ B) (ha : ∀ m, ‖a m‖ ≤ B) :
    IsDivisorBounded a := by
  rw [isDivisorBounded_iff]; intro d _
  refine ⟨B ^ (2 * d), 0, by positivity, le_rfl, fun X _ ↦ ?_⟩
  rw [Real.rpow_zero, mul_one]
  exact (Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (norm_nonneg _) (ha m) _).trans_eq
    (by simp [mul_comm])

/-- The zero sequence is divisor-bounded. -/
@[simp] theorem isDivisorBounded_zero : IsDivisorBounded 0 :=
  isDivisorBounded_of_norm_le le_rfl fun _ ↦ by simp

/-- The zero scale-indexed family is uniformly divisor-bounded. -/
@[simp] theorem isUniformDivisorBounded_zero : IsUniformDivisorBounded 0 :=
  isDivisorBounded_zero.uniform

/-- Positive benchmark: the constant sequence $m \mapsto 1$ is divisor-bounded. -/
theorem isDivisorBounded_one : IsDivisorBounded (fun _ ↦ 1) :=
  isDivisorBounded_of_norm_le zero_le_one fun _ ↦ by simp

/-- Negative benchmark: the linearly growing sequence $m \mapsto m$ is not divisor-bounded. -/
theorem not_isDivisorBounded_self : ¬ IsDivisorBounded (fun m ↦ (m : ℂ)) := by
  intro h; obtain ⟨C, c, hC, _, hbound⟩ := h.bound le_rfl
  have hpow : (fun x : ℝ ↦ (Real.log (2 * x)) ^ c) =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) := by
    refine ((isLittleO_log_rpow_rpow_atTop c zero_lt_one).comp_tendsto
      (Filter.tendsto_id.const_mul_atTop two_pos)).trans_isBigO (Asymptotics.IsBigO.of_bound 2 ?_)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx; simp [Real.rpow_one, abs_of_nonneg hx]
  have hmul : (fun x : ℝ ↦ C * (Real.log (2 * x)) ^ c) =o[atTop] (fun x : ℝ ↦ x) :=
    (hpow.const_mul_left C).congr' (Eventually.of_forall fun _ ↦ rfl)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with x _; exact Real.rpow_one x)
  obtain ⟨X, hX, hX1⟩ := ((tendsto_natCast_atTop_atTop.eventually
    (hmul.bound (by norm_num : (0 : ℝ) < 1 / 2))).and (eventually_ge_atTop 1)).exists
  have hX1r : (1 : ℝ) ≤ X := by exact_mod_cast hX1
  rw [Real.norm_of_nonneg (mul_nonneg hC (Real.rpow_nonneg (Real.log_nonneg (by linarith)) c)),
    Real.norm_of_nonneg (by linarith)] at hX
  have hsingle : (X : ℝ) ^ 2 ≤ ∑ m ∈ Finset.Icc 1 X, ‖(m : ℂ)‖ ^ (2 * 1) := by
    simpa [Complex.norm_natCast] using Finset.single_le_sum (f := fun m : ℕ ↦ ‖(m : ℂ)‖ ^ (2 * 1))
      (fun _ _ ↦ by positivity) (Finset.mem_Icc.mpr ⟨hX1, le_rfl⟩)
  nlinarith [hbound X hX1, hsingle]

/-! ### Well-Spaced Large-Value Sets and Maximal Cardinality -/

/-- A $1$-separated large-value set $U \subseteq T$ for `dyadicDirichletPolyHalf M a` at $\nu$. -/
@[expose] def IsLargeValueSet (a : ℕ → ℂ) (M : ℕ) (ν : ℝ) (T : Set ℝ) (U : Finset ℝ) : Prop :=
  (∀ t ∈ U, t ∈ T) ∧ (U : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|) ∧
    (∀ t ∈ U, (M : ℝ) ^ (1 / 2 - ν) ≤ ‖dyadicDirichletPolyHalf M a t‖)

/-- Definitional equation for `IsLargeValueSet`. -/
theorem isLargeValueSet_def (a : ℕ → ℂ) (M : ℕ) (ν : ℝ) (T : Set ℝ) (U : Finset ℝ) :
    IsLargeValueSet a M ν T U = ((∀ t ∈ U, t ∈ T) ∧
      (U : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|) ∧
      (∀ t ∈ U, (M : ℝ) ^ (1 / 2 - ν) ≤ ‖dyadicDirichletPolyHalf M a t‖)) := rfl

/-- Characterization of `IsLargeValueSet` by containment, $1$-separation, and lower bound. -/
theorem isLargeValueSet_iff (a : ℕ → ℂ) (M : ℕ) (ν : ℝ) (T : Set ℝ) (U : Finset ℝ) :
    IsLargeValueSet a M ν T U ↔ (∀ t ∈ U, t ∈ T) ∧
      (U : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|) ∧
      (∀ t ∈ U, (M : ℝ) ^ (1 / 2 - ν) ≤ ‖dyadicDirichletPolyHalf M a t‖) :=
  Iff.rfl

/-- Containment projection for `IsLargeValueSet`. -/
theorem IsLargeValueSet.mem {a : ℕ → ℂ} {M : ℕ} {ν : ℝ} {T : Set ℝ} {U : Finset ℝ}
    (hU : IsLargeValueSet a M ν T U) {t : ℝ} (ht : t ∈ U) : t ∈ T :=
  ((isLargeValueSet_iff a M ν T U).mp hU).1 t ht

/-- Pairwise $1$-separation projection for `IsLargeValueSet`. -/
theorem IsLargeValueSet.pairwise {a : ℕ → ℂ} {M : ℕ} {ν : ℝ} {T : Set ℝ} {U : Finset ℝ}
    (hU : IsLargeValueSet a M ν T U) : (U : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|) :=
  ((isLargeValueSet_iff a M ν T U).mp hU).2.1

/-- Large-value lower-bound projection for `IsLargeValueSet`. -/
theorem IsLargeValueSet.le_norm {a : ℕ → ℂ} {M : ℕ} {ν : ℝ} {T : Set ℝ} {U : Finset ℝ}
    (hU : IsLargeValueSet a M ν T U) {t : ℝ} (ht : t ∈ U) :
    (M : ℝ) ^ (1 / 2 - ν) ≤ ‖dyadicDirichletPolyHalf M a t‖ :=
  ((isLargeValueSet_iff a M ν T U).mp hU).2.2 t ht

/-- Monotonicity of `IsLargeValueSet` with respect to enlarging the ambient set $T$. -/
theorem IsLargeValueSet.mono_set {a : ℕ → ℂ} {M : ℕ} {ν : ℝ} {S₁ S₂ : Set ℝ} {U : Finset ℝ}
    (hU : IsLargeValueSet a M ν S₁ U) (hsub : S₁ ⊆ S₂) : IsLargeValueSet a M ν S₂ U :=
  (isLargeValueSet_iff a M ν S₂ U).mpr
    ⟨fun _ ht ↦ hsub (hU.mem ht), hU.pairwise, fun _ ht ↦ hU.le_norm ht⟩

/-- Monotonicity of `IsLargeValueSet` with respect to increasing $\nu$ for $M \ge 1$. -/
theorem IsLargeValueSet.mono_nu {a : ℕ → ℂ} {M : ℕ} (hM : 1 ≤ M) {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂)
    {T : Set ℝ} {U : Finset ℝ} (hU : IsLargeValueSet a M ν₁ T U) :
    IsLargeValueSet a M ν₂ T U :=
  (isLargeValueSet_iff a M ν₂ T U).mpr
    ⟨fun _ ht ↦ hU.mem ht, hU.pairwise, fun _ ht ↦
      (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hM) (by linarith)).trans
        (hU.le_norm ht)⟩

/-- The empty set is always a $1$-separated large-value set. -/
@[simp] theorem isLargeValueSet_empty (a : ℕ → ℂ) (M : ℕ) (ν : ℝ) (T : Set ℝ) :
    IsLargeValueSet a M ν T ∅ := by
  simp [isLargeValueSet_iff]

/-- Maximal large-value cardinality $\mathcal{N}_M(\nu; T)$. -/
@[expose] noncomputable def largeValueCard (a : ℕ → ℂ) (M : ℕ) (ν : ℝ) (T : Set ℝ) : ℕ :=
  sSup {n : ℕ | ∃ U : Finset ℝ, IsLargeValueSet a M ν T U ∧ U.card = n}

/-- Definitional equation for `largeValueCard`. -/
theorem largeValueCard_def (a : ℕ → ℂ) (M : ℕ) (ν : ℝ) (T : Set ℝ) :
    largeValueCard a M ν T =
      sSup {n : ℕ | ∃ U : Finset ℝ, IsLargeValueSet a M ν T U ∧ U.card = n} := rfl

/-- The maximal large-value cardinality over the empty set is zero. -/
@[simp, grind =] theorem largeValueCard_empty (a : ℕ → ℂ) (M : ℕ) (ν : ℝ) :
    largeValueCard a M ν ∅ = 0 := by
  refine Nat.eq_zero_of_le_zero (csSup_le ⟨0, ∅, isLargeValueSet_empty a M ν ∅, rfl⟩ ?_)
  rintro n ⟨U, hU, rfl⟩
  exact Nat.le_zero.mpr (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr
    fun _ ht ↦ hU.mem ht))

/-- Trivial packing bound: any $1$-separated large-value set in $[a, b]$ has size
$\le \lfloor b - a \rfloor_+ + 1$. -/
theorem card_le_of_isLargeValueSet_Icc {c : ℕ → ℂ} {M : ℕ} {ν a b : ℝ} {U : Finset ℝ}
    (hU : IsLargeValueSet c M ν (Set.Icc a b) U) : U.card ≤ ⌊b - a⌋₊ + 1 := by
  by_cases hne : U.Nonempty
  · let f : ℝ → ℕ := fun t ↦ ⌊t - a⌋₊
    have hinj : Set.InjOn f (U : Set ℝ) := fun t₁ ht₁ t₂ ht₂ hfeq ↦ by
      by_contra hne12
      have h1 := hU.pairwise ht₁ ht₂ hne12
      have hf_r : (f t₁ : ℝ) = (f t₂ : ℝ) := by exact_mod_cast hfeq
      have ha1 := Nat.floor_le (sub_nonneg.mpr (hU.mem ht₁).1)
      have ha2 := Nat.floor_le (sub_nonneg.mpr (hU.mem ht₂).1)
      have hlt : |t₁ - t₂| < 1 := abs_lt.mpr
        ⟨by linarith [Nat.lt_floor_add_one (t₂ - a)],
         by linarith [Nat.lt_floor_add_one (t₁ - a)]⟩
      linarith
    have hsub : U.image f ⊆ Finset.Icc 0 ⌊b - a⌋₊ := fun k hk ↦ by
      rcases Finset.mem_image.mp hk with ⟨t, ht, rfl⟩
      exact Finset.mem_Icc.mpr ⟨Nat.zero_le _, Nat.floor_mono (by linarith [(hU.mem ht).2])⟩
    exact (Finset.card_image_of_injOn hinj).symm.trans_le
      ((Finset.card_le_card hsub).trans_eq (by simp))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le _

/-- Boundedness of large-value cardinalities on subsets of $[a, b]$. -/
theorem bddAbove_card_of_isLargeValueSet_Icc {c : ℕ → ℂ} {M : ℕ} {ν a b : ℝ} {S : Set ℝ}
    (hS : S ⊆ Set.Icc a b) :
    BddAbove {n : ℕ | ∃ U : Finset ℝ, IsLargeValueSet c M ν S U ∧ U.card = n} := by
  refine ⟨⌊b - a⌋₊ + 1, ?_⟩; rintro n ⟨U, hU, rfl⟩
  exact card_le_of_isLargeValueSet_Icc (hU.mono_set hS)

/-- Any $1$-separated large-value set $U \subseteq S$ satisfies $|U| \le \mathcal{N}_M(\nu; S)$. -/
theorem card_le_largeValueCard {a : ℕ → ℂ} {M : ℕ} {ν : ℝ} {S : Set ℝ} {U : Finset ℝ}
    (hbdd : BddAbove {n : ℕ | ∃ V : Finset ℝ, IsLargeValueSet a M ν S V ∧ V.card = n})
    (hU : IsLargeValueSet a M ν S U) : U.card ≤ largeValueCard a M ν S :=
  le_csSup hbdd ⟨U, hU, rfl⟩

/-- Upper-bound introduction for `largeValueCard`. -/
theorem largeValueCard_le_of_forall {a : ℕ → ℂ} {M : ℕ} {ν : ℝ} {S : Set ℝ} {B : ℕ}
    (hB : ∀ U : Finset ℝ, IsLargeValueSet a M ν S U → U.card ≤ B) :
    largeValueCard a M ν S ≤ B := by
  refine csSup_le ⟨0, ∅, isLargeValueSet_empty a M ν S, Finset.card_empty⟩ ?_
  rintro n ⟨U, hU, rfl⟩; exact hB U hU

private lemma largeValueCard_cast_le_of_forall {a : ℕ → ℂ} {M : ℕ} {ν : ℝ} {S : Set ℝ} {B : ℝ}
    (hB0 : 0 ≤ B) (hB : ∀ U : Finset ℝ, IsLargeValueSet a M ν S U → (U.card : ℝ) ≤ B) :
    (largeValueCard a M ν S : ℝ) ≤ B :=
  (Nat.cast_le.mpr (largeValueCard_le_of_forall fun U hU ↦ Nat.le_floor (hB U hU))).trans
    (Nat.floor_le hB0)

/-- Monotonicity of `largeValueCard` in the ambient set $S$. -/
theorem largeValueCard_mono_set {a : ℕ → ℂ} {M : ℕ} {ν : ℝ} {S₁ S₂ : Set ℝ} (hsub : S₁ ⊆ S₂)
    (hbdd : BddAbove {n : ℕ | ∃ V : Finset ℝ, IsLargeValueSet a M ν S₂ V ∧ V.card = n}) :
    largeValueCard a M ν S₁ ≤ largeValueCard a M ν S₂ :=
  largeValueCard_le_of_forall fun _ hU ↦ card_le_largeValueCard hbdd (hU.mono_set hsub)

/-- Monotonicity of `largeValueCard` in $\nu$ for $M \ge 1$. -/
theorem largeValueCard_mono_nu {a : ℕ → ℂ} {M : ℕ} (hM : 1 ≤ M) {ν₁ ν₂ : ℝ} (hν : ν₁ ≤ ν₂)
    {S : Set ℝ}
    (hbdd : BddAbove {n : ℕ | ∃ V : Finset ℝ, IsLargeValueSet a M ν₂ S V ∧ V.card = n}) :
    largeValueCard a M ν₁ S ≤ largeValueCard a M ν₂ S :=
  largeValueCard_le_of_forall fun _ hU ↦ card_le_largeValueCard hbdd (hU.mono_nu hM hν)

/-- Any finite set containing two distinct points at distance $< 1$ fails `IsLargeValueSet`. -/
theorem not_isLargeValueSet_of_dist_lt_one {a : ℕ → ℂ} {M : ℕ} {ν : ℝ} {T : Set ℝ}
    {U : Finset ℝ} {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ U) (ht₂ : t₂ ∈ U) (hne : t₁ ≠ t₂)
    (hlt : |t₁ - t₂| < 1) : ¬ IsLargeValueSet a M ν T U :=
  fun h ↦ not_le.mpr hlt (h.pairwise ht₁ ht₂ hne)

private theorem isLargeValueSet_witness :
    IsLargeValueSet (fun _ ↦ 1) 1 0 (Set.Icc 0 2) {0, 1} := by
  rw [isLargeValueSet_iff]; refine ⟨?_, ?_, ?_⟩
  · intro t ht; simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl <;> constructor <;> norm_num
  · intro t₁ ht₁ t₂ ht₂ hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ht₁ ht₂
    rcases ht₁ with rfl | rfl <;> rcases ht₂ with rfl | rfl <;>
      first | exact absurd rfl hne | norm_num
  · intro t _
    rw [dyadicDirichletPolyHalf_one]; simp

/-- Negative benchmark: $\{0, 1/2\}$ is not $1$-separated and hence never a large-value set. -/
theorem not_isLargeValueSet_nonSeparated (a : ℕ → ℂ) (M : ℕ) (ν : ℝ) (T : Set ℝ) :
    ¬ IsLargeValueSet a M ν T {0, 1 / 2} :=
  not_isLargeValueSet_of_dist_lt_one (t₁ := (0 : ℝ)) (t₂ := (1 / 2 : ℝ))
    (by simp) (by simp) (by norm_num) (by norm_num)

/-! ### Critical-Line $L^2$ Energy -/

/-- Critical-line $L^2$ energy $G = \sum_{M \le m < 2 M} \|a_m\|^2 m^{-1}$ of a dyadic
Dirichlet polynomial. -/
@[expose] noncomputable def dyadicL2Energy (M : ℕ) (a : ℕ → ℂ) : ℝ :=
  ∑ m ∈ Finset.Ico M (2 * M), ‖a m‖ ^ 2 * (m : ℝ)⁻¹

/-- Definitional equation for `dyadicL2Energy`. -/
theorem dyadicL2Energy_def (M : ℕ) (a : ℕ → ℂ) :
    dyadicL2Energy M a = ∑ m ∈ Finset.Ico M (2 * M), ‖a m‖ ^ 2 * (m : ℝ)⁻¹ := rfl

/-- At `M = 0`, `dyadicL2Energy` vanishes. -/
@[simp, grind =] theorem dyadicL2Energy_zero_left (a : ℕ → ℂ) : dyadicL2Energy 0 a = 0 := by
  simp [dyadicL2Energy_def]

/-- For identically zero coefficients, `dyadicL2Energy` vanishes. -/
@[simp, grind =] theorem dyadicL2Energy_zero_coeff (M : ℕ) :
    dyadicL2Energy M (fun _ ↦ 0) = 0 := by
  simp [dyadicL2Energy_def]

/-- At `M = 1`, `dyadicL2Energy 1 a` equals `‖a 1‖ ^ 2`. -/
@[simp] theorem dyadicL2Energy_one (a : ℕ → ℂ) : dyadicL2Energy 1 a = ‖a 1‖ ^ 2 := by
  rw [dyadicL2Energy_def, show Finset.Ico 1 (2 * 1) = {1} by decide, Finset.sum_singleton]; simp

/-- Nonnegativity of `dyadicL2Energy`. -/
theorem dyadicL2Energy_nonneg (M : ℕ) (a : ℕ → ℂ) : 0 ≤ dyadicL2Energy M a :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- For $M \ge 1$ and unit-bounded coefficients $\|a_m\| \le 1$, the critical-line $L^2$ energy
is at most $1$. -/
theorem dyadicL2Energy_le_one_of_norm_le {M : ℕ} (hM : 1 ≤ M) {a : ℕ → ℂ}
    (ha : ∀ m, ‖a m‖ ≤ 1) : dyadicL2Energy M a ≤ 1 := by
  rw [dyadicL2Energy_def]
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hpt : ∀ m ∈ Finset.Ico M (2 * M), ‖a m‖ ^ 2 * (m : ℝ)⁻¹ ≤ (M : ℝ)⁻¹ := fun m hm ↦ by
    have hmM : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hm).1
    have hsq : ‖a m‖ ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (norm_nonneg _) (ha m) 2
    exact (mul_le_of_le_one_left (inv_nonneg.mpr (hMpos.trans_le hmM).le) hsq).trans
      (inv_anti₀ hMpos hmM)
  have hcard : (Finset.Ico M (2 * M)).card = M := by simp; omega
  exact (Finset.sum_le_sum hpt).trans (by
    simp only [Finset.sum_const, hcard, nsmul_eq_mul]
    rw [mul_inv_cancel₀ hMpos.ne'])

/-! ### Classical Discrete Mean-Value and Halász--Montgomery--Huxley Estimates -/

private lemma card_cast_le_of_abs_le {T : ℝ} {U : Finset ℝ} (hT : 0 ≤ T)
    (hU_abs : ∀ t ∈ U, |t| ≤ T) (hsep : (U : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|)) :
    (U.card : ℝ) ≤ 2 * T + 1 := by
  have hcard := card_le_of_isLargeValueSet_Icc (c := fun _ ↦ 0) (M := 0) (ν := 0)
    ((isLargeValueSet_iff _ 0 0 (Set.Icc (-T) T) U).mpr
      ⟨fun t ht ↦ abs_le.mp (hU_abs t ht), hsep, fun t _ ↦ by simp⟩)
  have hfloor : (⌊T - -T⌋₊ : ℝ) ≤ 2 * T := by
    simpa [sub_neg_eq_add, two_mul] using Nat.floor_le (by linarith : 0 ≤ T - -T)
  linarith [show (U.card : ℝ) ≤ (⌊T - -T⌋₊ : ℝ) + 1 by exact_mod_cast hcard]

private lemma rpow_neg_half_sq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (-(1 / 2 : ℝ))) ^ 2 = x⁻¹ := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num [Real.rpow_neg_one]

private lemma norm_mul_cpow_neg_half_sq {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    ‖z * (m : ℂ) ^ (-(1 / 2 : ℂ))‖ ^ 2 = ‖z‖ ^ 2 * (m : ℝ)⁻¹ := by
  have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hmpos,
    show (-(1 / 2 : ℂ)).re = -(1 / 2 : ℝ) by simp, mul_pow, rpow_neg_half_sq hmpos.le]

private lemma sum_Ioc_norm_mul_cpow_neg_half_sq_add_last {M : ℕ} (hM : 2 ≤ M) (a : ℕ → ℂ) :
    ∑ m ∈ Finset.Ioc (M - 1) (2 * (M - 1)), ‖a m * (m : ℂ) ^ (-(1 / 2 : ℂ))‖ ^ 2 +
      ‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹ = dyadicL2Energy M a := by
  rw [dyadicL2Energy_def, show Finset.Ico M (2 * M) =
      insert (2 * M - 1) (Finset.Ioc (M - 1) (2 * (M - 1))) by
        ext m; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc]; omega,
      Finset.sum_insert (by simp only [Finset.mem_Ioc]; omega), add_comm]
  congr 1
  exact Finset.sum_congr rfl fun m hm ↦
    norm_mul_cpow_neg_half_sq (by have := (Finset.mem_Ioc.mp hm).1; omega) (a m)

private lemma sum_Ioc_cpow_neg_half_sub_I_eq (M : ℕ) (a : ℕ → ℂ) (t : ℝ) :
    ∑ m ∈ Finset.Ioc (M - 1) (2 * (M - 1)),
        a m * (m : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) =
      ∑ m ∈ Finset.Ioc (M - 1) (2 * (M - 1)),
        (a m * (m : ℂ) ^ (-(1 / 2 : ℂ))) * (m : ℂ) ^ (-(t : ℂ) * Complex.I) := by
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ioc.mp hm).1; omega)
  rw [mul_assoc, ← Complex.cpow_add _ _ hm0]; congr 2; ring

private lemma norm_last_dyadic_term {M : ℕ} (hM : 2 ≤ M) (a : ℕ → ℂ) (t : ℝ) :
    ‖a (2 * M - 1) * ((2 * M - 1 : ℕ) : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖ =
      ‖a (2 * M - 1)‖ * ((2 * M - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [norm_mul, norm_natCast_cpow_neg_half_sub_I (by omega)]

private lemma norm_dyadicDirichletPolyHalf_le_Ioc_add_last {M : ℕ} (hM : 2 ≤ M) (a : ℕ → ℂ)
    (t : ℝ) :
    ‖dyadicDirichletPolyHalf M a t‖ ≤
      ‖∑ m ∈ Finset.Ioc (M - 1) (2 * (M - 1)),
        (a m * (m : ℂ) ^ (-(1 / 2 : ℂ))) * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ +
        ‖a (2 * M - 1)‖ * ((2 * M - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
  rw [dyadicDirichletPolyHalf_eq_Ioc_add hM, sum_Ioc_cpow_neg_half_sub_I_eq]
  exact (norm_add_le _ _).trans_eq (by rw [norm_last_dyadic_term hM])

/-- Unconditional (under standard Lean axioms) general $L^2$-energy discrete mean-value theorem on
`Finset.Ico M (2 * M)`: $\sum_{t \in \mathcal{U}} \|M(\frac{1}{2} + it)\|^2 \le C (T + M) G$ for
arbitrary $a : \mathbb{N} \to \mathbb{C}$, $M \ge 1$, $T \ge 2$, and $1$-separated
$\mathcal{U} \subseteq [-T, T]$. -/
theorem exists_sum_norm_dyadicDirichletPolyHalf_sq_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (M : ℕ) (a : ℕ → ℂ) (U : Finset ℝ),
      2 ≤ T → 1 ≤ M → (∀ t ∈ U, |t| ≤ T) →
      (U : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|) →
      ∑ t ∈ U, ‖dyadicDirichletPolyHalf M a t‖ ^ 2 ≤
        C * (T + (M : ℝ)) * dyadicL2Energy M a := by
  obtain ⟨C₀, hC₀, hmvt⟩ := RiemannZeta.exists_sum_norm_dyadic_dirichletSum_sq_le
  refine ⟨2 * C₀ + 6, by positivity, fun T M a U hT hM hU_abs hsep ↦ ?_⟩
  have hpack := card_cast_le_of_abs_le (by linarith) hU_abs hsep
  by_cases hM1 : M = 1
  · -- Step 1: When `M = 1`, `M(1/2 + it) = a 1` and `G = ‖a 1‖^2`.
    subst hM1
    simp_rw [dyadicDirichletPolyHalf_one, dyadicL2Energy_one]
    rw [Finset.sum_const, nsmul_eq_mul]
    have h2T : (U.card : ℝ) ≤ (2 * C₀ + 6) * (T + (1 : ℕ)) := by push_cast; nlinarith
    exact mul_le_mul_of_nonneg_right h2T (sq_nonneg _)
  · -- Step 2: For `M ≥ 2`, split `Ico M (2 * M)` into `Ioc N (2 * N)` and `2 * M - 1`.
    have hM2 : 2 ≤ M := by omega
    let N : ℕ := M - 1
    have hN1 : 1 ≤ N := by dsimp only [N]; omega
    let b : ℕ → ℂ := fun m ↦ a m * (m : ℂ) ^ (-(1 / 2 : ℂ))
    have hsum_Ioc : ∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2 +
        ‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹ = dyadicL2Energy M a :=
      sum_Ioc_norm_mul_cpow_neg_half_sq_add_last hM2 a
    have hG_Ioc : ∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2 ≤ dyadicL2Energy M a := by
      have hnn : 0 ≤ ‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    have hG_last : ‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹ ≤ dyadicL2Energy M a := by
      have hnn : 0 ≤ ∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    -- Step 3: Apply the `Ioc N (2 * N)` discrete MVT to `b` and bound the `2 * M - 1` tail.
    have hsum_sq_Ioc :
        ∑ t ∈ U, ‖∑ m ∈ Finset.Ioc N (2 * N), b m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 ≤
          C₀ * (T + (M : ℝ)) * dyadicL2Energy M a := by
      have hN_le_M : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.sub_le M 1)
      have hCN : C₀ * (T + (N : ℝ)) ≤ C₀ * (T + (M : ℝ)) :=
        mul_le_mul_of_nonneg_left (by linarith) hC₀.le
      exact (hmvt N b T U hN1 hT hU_abs hsep).trans
        (mul_le_mul hCN hG_Ioc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity))
    set lastNorm : ℝ := ‖a (2 * M - 1)‖ * ((2 * M - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
    have hlast_sq : lastNorm ^ 2 = ‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹ := by
      dsimp only [lastNorm]; rw [mul_pow, rpow_neg_half_sq (Nat.cast_nonneg _)]
    have hpt : ∀ t ∈ U, ‖dyadicDirichletPolyHalf M a t‖ ^ 2 ≤
        2 * ‖∑ m ∈ Finset.Ioc N (2 * N), b m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ ^ 2 +
          2 * (‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹) := fun t _ ↦ by
      have htri := norm_dyadicDirichletPolyHalf_le_Ioc_add_last hM2 a t
      have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg
        (‖∑ m ∈ Finset.Ioc N (2 * N), b m * (m : ℂ) ^ (-(t : ℂ) * Complex.I)‖ - lastNorm),
        hlast_sq]
    have hsum_step := (Finset.sum_le_sum hpt).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul])
    have htail : (U.card : ℝ) * (2 * (‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹)) ≤
        6 * (T + (M : ℝ)) * dyadicL2Energy M a := by
      have hU_le : (U.card : ℝ) * 2 ≤ 6 * (T + (M : ℝ)) := by
        linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]
      calc (U.card : ℝ) * (2 * (‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹))
          = ((U.card : ℝ) * 2) * (‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹) := by ring
        _ ≤ (6 * (T + (M : ℝ))) * dyadicL2Energy M a :=
            mul_le_mul hU_le hG_last (by positivity) (by positivity)
    linarith [hsum_step, hsum_sq_Ioc, htail]

/-- General $L^2$-energy discrete mean-value large-value cardinality bound: for arbitrary
$a : \mathbb{N} \to \mathbb{C}$, $V > 0$, $M \ge 1$, $T \ge 2$, and $1$-separated
$\mathcal{U} \subseteq [-T, T]$ with $\|M(\frac{1}{2} + it)\| \ge V$, we have
$|\mathcal{U}| \le C (T + M) G V^{-2}$. -/
theorem exists_card_dyadicDirichletPolyHalf_mvt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (M : ℕ) (a : ℕ → ℂ) (U : Finset ℝ) (V : ℝ),
      2 ≤ T → 1 ≤ M → 0 < V → (∀ t ∈ U, |t| ≤ T) →
      (U : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ U, V ≤ ‖dyadicDirichletPolyHalf M a t‖) →
      (U.card : ℝ) ≤ C * (T + (M : ℝ)) * dyadicL2Energy M a / V ^ 2 := by
  obtain ⟨C, hC, hmvt⟩ := exists_sum_norm_dyadicDirichletPolyHalf_sq_le
  refine ⟨C, hC, fun T M a U V hT hM hV hU_abs hsep hval ↦ ?_⟩
  have hlower : (U.card : ℝ) * V ^ 2 ≤ ∑ t ∈ U, ‖dyadicDirichletPolyHalf M a t‖ ^ 2 := by
    simpa using Finset.sum_le_sum (s := U) (f := fun _ ↦ V ^ 2) fun t ht ↦
      pow_le_pow_left₀ hV.le (hval t ht) 2
  exact (le_div_iff₀ (sq_pos_of_pos hV)).mpr (hlower.trans (hmvt T M a U hT hM hU_abs hsep))

/-- Unconditional (under standard Lean axioms) general $L^2$-energy Halász--Montgomery--Huxley
large-value bound on
`Finset.Ico M (2 * M)`: for arbitrary $a : \mathbb{N} \to \mathbb{C}$, $V > 0$, $M \ge 1$,
$T \ge 2$, and $1$-separated $\mathcal{U} \subseteq [-T, T]$ with $\|M(\frac{1}{2} + it)\| \ge V$,
$|\mathcal{U}| \le C (\log T)^2 (M G V^{-2} + T M G^3 V^{-6})$. -/
theorem exists_card_dyadicDirichletPolyHalf_huxley_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (M : ℕ) (a : ℕ → ℂ) (U : Finset ℝ) (V : ℝ),
      2 ≤ T → 1 ≤ M → 0 < V → (∀ t ∈ U, |t| ≤ T) →
      (U : Set ℝ).Pairwise (fun t₁ t₂ ↦ 1 ≤ |t₁ - t₂|) →
      (∀ t ∈ U, V ≤ ‖dyadicDirichletPolyHalf M a t‖) →
      (U.card : ℝ) ≤ C * (Real.log T) ^ 2 *
        ((M : ℝ) * dyadicL2Energy M a / V ^ 2 +
          T * (M : ℝ) * (dyadicL2Energy M a) ^ 3 / V ^ 6) := by
  obtain ⟨C₀, hC₀, hhux⟩ := RiemannZeta.exists_huxley_large_values_le
  refine ⟨max (64 * C₀) 3072, by positivity, fun T M a U V hT hM hV hU_abs hsep hval ↦ ?_⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hG_nn : 0 ≤ dyadicL2Energy M a := dyadicL2Energy_nonneg M a
  have hlogT_sq : (1 / 4 : ℝ) ≤ (Real.log T) ^ 2 := by
    have h1 := (by linarith [Real.log_two_gt_d9] : (1 / 2 : ℝ) ≤ Real.log 2).trans
      (Real.log_le_log (by norm_num) hT)
    nlinarith
  have hpack := card_cast_le_of_abs_le (by linarith) hU_abs hsep
  have hC64 : 64 * C₀ ≤ max (64 * C₀) 3072 := le_max_left _ _
  have hC3072 : (3072 : ℝ) ≤ max (64 * C₀) 3072 := le_max_right _ _
  by_cases hU0 : U = ∅
  · subst hU0; simp only [Finset.card_empty, Nat.cast_zero]; positivity
  obtain ⟨t_w, ht_w⟩ := Finset.nonempty_iff_ne_empty.mpr hU0
  by_cases hM1 : M = 1
  · -- Step 1: For `M = 1`, `V ≤ ‖a 1‖` implies `G / V^2 ≥ 1`, absorbing `|U| ≤ 2T + 1`.
    subst hM1
    have hV_le : V ≤ ‖a 1‖ := by simpa [dyadicDirichletPolyHalf_one] using hval t_w ht_w
    have h1_le_cube : (1 : ℝ) ≤ (dyadicL2Energy 1 a) ^ 3 / V ^ 6 := by
      rw [one_le_div (pow_pos hV 6)]
      have hsq : V ^ 2 ≤ dyadicL2Energy 1 a := by
        rw [dyadicL2Energy_one]; exact pow_le_pow_left₀ hV.le hV_le 2
      simpa [← pow_mul] using pow_le_pow_left₀ (sq_nonneg V) hsq 3
    have hT_le : T ≤ (1 : ℝ) * dyadicL2Energy 1 a / V ^ 2 +
        T * (1 : ℝ) * (dyadicL2Energy 1 a) ^ 3 / V ^ 6 := by
      have h1 : T ≤ T * ((dyadicL2Energy 1 a) ^ 3 / V ^ 6) :=
        le_mul_of_one_le_right (by linarith) h1_le_cube
      have hnn : 0 ≤ (1 : ℝ) * dyadicL2Energy 1 a / V ^ 2 := by positivity
      linarith [show T * (1 : ℝ) * (dyadicL2Energy 1 a) ^ 3 / V ^ 6 =
        T * ((dyadicL2Energy 1 a) ^ 3 / V ^ 6) by ring]
    have h3 : (3 : ℝ) ≤ max (64 * C₀) 3072 * (Real.log T) ^ 2 := by nlinarith
    push_cast
    exact (hpack.trans (by linarith : 2 * T + 1 ≤ 3 * T)).trans
      ((mul_le_mul_of_nonneg_right h3 (by linarith)).trans
        (mul_le_mul_of_nonneg_left hT_le (by positivity)))
  · -- Step 2: For `M ≥ 2`, separate the `2 * M - 1` term from `Ioc N (2 * N)`.
    have hM2 : 2 ≤ M := by omega
    let N : ℕ := M - 1
    have hN1 : 1 ≤ N := by dsimp only [N]; omega
    let b : ℕ → ℂ := fun m ↦ a m * (m : ℂ) ^ (-(1 / 2 : ℂ))
    have hsum_split : ∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2 +
        ‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹ = dyadicL2Energy M a :=
      sum_Ioc_norm_mul_cpow_neg_half_sq_add_last hM2 a
    have hG_Ioc : ∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2 ≤ dyadicL2Energy M a := by
      have hnn : 0 ≤ ‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹ := by positivity
      linarith
    have hG_last : ‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹ ≤ dyadicL2Energy M a := by
      have hnn : 0 ≤ ∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      linarith
    set lastNorm : ℝ := ‖a (2 * M - 1)‖ * ((2 * M - 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
    have hlast_sq : lastNorm ^ 2 = ‖a (2 * M - 1)‖ ^ 2 * ((2 * M - 1 : ℕ) : ℝ)⁻¹ := by
      dsimp only [lastNorm]
      rw [mul_pow, rpow_neg_half_sq (Nat.cast_nonneg _)]
    by_cases hbig : 2 * lastNorm ≤ V
    · -- Step 3a: When `2 * lastNorm ≤ V`, the `Ioc N (2 * N)` sum is at least `V / 2`.
      have hN_le_M : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast (Nat.sub_le M 1)
      have hh := hhux T N b U (V / 2) hT hN1 (by positivity) hU_abs
        (fun _ h₁ _ h₂ hne ↦ hsep h₁ h₂ hne) fun t ht ↦ by
          have htri := norm_dyadicDirichletPolyHalf_le_Ioc_add_last hM2 a t
          linarith [hval t ht]
      have hterm1 : (∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2) * (N : ℝ) / (V / 2) ^ 2 ≤
          4 * ((M : ℝ) * dyadicL2Energy M a / V ^ 2) := by
        rw [div_pow, div_div_eq_mul_div,
          show (∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2) * (N : ℝ) * 2 ^ 2 / V ^ 2 =
            4 * ((N : ℝ) * (∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2) / V ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul hN_le_M hG_Ioc (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hMpos.le)
            (sq_nonneg V)) (by norm_num)
      have hterm2 : (∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2) ^ 3 * (N : ℝ) * T / (V / 2) ^ 6 ≤
          64 * (T * (M : ℝ) * (dyadicL2Energy M a) ^ 3 / V ^ 6) := by
        rw [div_pow, div_div_eq_mul_div,
          show (∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2) ^ 3 * (N : ℝ) * T * 2 ^ 6 / V ^ 6 =
            64 * (T * (N : ℝ) * (∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2) ^ 3 / V ^ 6) by ring]
        have hG3 : (∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2) ^ 3 ≤ (dyadicL2Energy M a) ^ 3 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hG_Ioc 3
        have hTN : T * (N : ℝ) ≤ T * (M : ℝ) := mul_le_mul_of_nonneg_left hN_le_M (by linarith)
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right
            (mul_le_mul hTN hG3 (by positivity) (by positivity)) (pow_nonneg hV.le 6))
          (by norm_num)
      have hbr : (∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2) * (N : ℝ) / (V / 2) ^ 2 +
          (∑ m ∈ Finset.Ioc N (2 * N), ‖b m‖ ^ 2) ^ 3 * (N : ℝ) * T / (V / 2) ^ 6 ≤
          64 * ((M : ℝ) * dyadicL2Energy M a / V ^ 2 +
            T * (M : ℝ) * (dyadicL2Energy M a) ^ 3 / V ^ 6) := by
        have hnn : 0 ≤ (M : ℝ) * dyadicL2Energy M a / V ^ 2 := by positivity
        linarith
      exact (hh.trans (mul_le_mul_of_nonneg_left hbr (by positivity))).trans (by
        rw [show C₀ * (Real.log T) ^ 2 * (64 * ((M : ℝ) * dyadicL2Energy M a / V ^ 2 +
            T * (M : ℝ) * (dyadicL2Energy M a) ^ 3 / V ^ 6)) =
          (64 * C₀) * (Real.log T) ^ 2 * ((M : ℝ) * dyadicL2Energy M a / V ^ 2 +
            T * (M : ℝ) * (dyadicL2Energy M a) ^ 3 / V ^ 6) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC64 (sq_nonneg _))
          (by positivity))
    · -- Step 3b: Otherwise `V^2 ≤ 4 G`, so `G^3 / V^6 ≥ 1 / 64` absorbs the packing bound.
      push Not at hbig
      have hV2_lt : V ^ 2 ≤ 4 * dyadicL2Energy M a := by
        have h1 : V ^ 2 ≤ (2 * lastNorm) ^ 2 := pow_le_pow_left₀ hV.le hbig.le 2
        rw [mul_pow, hlast_sq] at h1; linarith
      have hratio : (1 / 64 : ℝ) ≤ (dyadicL2Energy M a) ^ 3 / V ^ 6 := by
        rw [div_le_div_iff₀ (by norm_num) (pow_pos hV 6), one_mul]
        have h3 := pow_le_pow_left₀ (sq_nonneg V) hV2_lt 3
        rw [mul_pow, ← pow_mul] at h3
        norm_num at h3; linarith
      have hM_ge : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      have hT_le : T / 64 ≤ (M : ℝ) * dyadicL2Energy M a / V ^ 2 +
          T * (M : ℝ) * (dyadicL2Energy M a) ^ 3 / V ^ 6 := by
        have h1 : T * (1 / 64) ≤ T * (M : ℝ) * ((dyadicL2Energy M a) ^ 3 / V ^ 6) := by
          have hTM : T ≤ T * (M : ℝ) := le_mul_of_one_le_right (by linarith) hM_ge
          exact mul_le_mul hTM hratio (by norm_num) (by positivity)
        have hnn : 0 ≤ (M : ℝ) * dyadicL2Energy M a / V ^ 2 := by positivity
        linarith [show T * (M : ℝ) * ((dyadicL2Energy M a) ^ 3 / V ^ 6) =
          T * (M : ℝ) * (dyadicL2Energy M a) ^ 3 / V ^ 6 by ring]
      have h768 : (768 : ℝ) ≤ max (64 * C₀) 3072 * (Real.log T) ^ 2 := by nlinarith
      exact (hpack.trans (by linarith : 2 * T + 1 ≤ 768 * (T / 64))).trans
        ((mul_le_mul_of_nonneg_right h768 (by linarith)).trans
          (mul_le_mul_of_nonneg_left hT_le (by positivity)))

/-- Unconditional (under standard Lean axioms) classical discrete mean-value bound for
`largeValueCard` on `Ico M (2 * M)` with unit-bounded coefficients:
$\mathcal{N}_M(\nu; S) \le C (T + M) M^{2 \nu - 1}$. -/
theorem exists_largeValueCard_mvt_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (M : ℕ) (a : ℕ → ℂ) (ν : ℝ) (S : Set ℝ),
      2 ≤ T → 1 ≤ M → (∀ m, ‖a m‖ ≤ 1) → S ⊆ Set.Icc (-T) T →
      (largeValueCard a M ν S : ℝ) ≤ C * (T + (M : ℝ)) * (M : ℝ) ^ (2 * ν - 1) := by
  obtain ⟨C₀, hC₀, hmvt⟩ := exists_card_dyadicDirichletPolyHalf_mvt_le
  refine ⟨C₀, hC₀, fun T M a ν S hT hM ha hS ↦ ?_⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine largeValueCard_cast_le_of_forall (by positivity) fun U hU ↦ ?_
  have hU_abs : ∀ t ∈ U, |t| ≤ T := fun _ ht ↦ abs_le.mpr (hS (hU.mem ht))
  have hVpos : 0 < (M : ℝ) ^ (1 / 2 - ν) := Real.rpow_pos_of_pos hMpos _
  have hbound :=
    hmvt T M a U ((M : ℝ) ^ (1 / 2 - ν)) hT hM hVpos hU_abs hU.pairwise fun _ ht ↦ hU.le_norm ht
  have hG1 : dyadicL2Energy M a ≤ 1 := dyadicL2Energy_le_one_of_norm_le hM ha
  have hV2 : ((M : ℝ) ^ (1 / 2 - ν)) ^ 2 = (M : ℝ) ^ (1 - 2 * ν) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]
    congr 1; push_cast; ring
  have hinv : ((M : ℝ) ^ (1 - 2 * ν))⁻¹ = (M : ℝ) ^ (2 * ν - 1) := by
    rw [← Real.rpow_neg hMpos.le]; congr 1; ring
  calc (U.card : ℝ)
      ≤ C₀ * (T + (M : ℝ)) * dyadicL2Energy M a / ((M : ℝ) ^ (1 / 2 - ν)) ^ 2 := hbound
    _ ≤ C₀ * (T + (M : ℝ)) * 1 / ((M : ℝ) ^ (1 / 2 - ν)) ^ 2 :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hG1 (by positivity)) (sq_nonneg _)
    _ = C₀ * (T + (M : ℝ)) * (M : ℝ) ^ (2 * ν - 1) := by
        rw [mul_one, hV2, div_eq_mul_inv, hinv]

/-- Unconditional (under standard Lean axioms) Halász--Montgomery--Huxley large-value bound for
`largeValueCard` on `Ico M (2 * M)` with unit-bounded coefficients:
$\mathcal{N}_M(\nu; S) \le C (\log T)^2 (M^{2 \nu} + T M^{6 \nu - 2})$. -/
theorem exists_largeValueCard_huxley_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (T : ℝ) (M : ℕ) (a : ℕ → ℂ) (ν : ℝ) (S : Set ℝ),
      2 ≤ T → 1 ≤ M → (∀ m, ‖a m‖ ≤ 1) → S ⊆ Set.Icc (-T) T →
      (largeValueCard a M ν S : ℝ) ≤
        C * (Real.log T) ^ 2 * ((M : ℝ) ^ (2 * ν) + T * (M : ℝ) ^ (6 * ν - 2)) := by
  obtain ⟨C₀, hC₀, hhux⟩ := exists_card_dyadicDirichletPolyHalf_huxley_le
  refine ⟨C₀, hC₀, fun T M a ν S hT hM ha hS ↦ ?_⟩
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  refine largeValueCard_cast_le_of_forall (by positivity) fun U hU ↦ ?_
  have hU_abs : ∀ t ∈ U, |t| ≤ T := fun _ ht ↦ abs_le.mpr (hS (hU.mem ht))
  have hVpos : 0 < (M : ℝ) ^ (1 / 2 - ν) := Real.rpow_pos_of_pos hMpos _
  have hbound :=
    hhux T M a U ((M : ℝ) ^ (1 / 2 - ν)) hT hM hVpos hU_abs hU.pairwise fun _ ht ↦ hU.le_norm ht
  have hG1 : dyadicL2Energy M a ≤ 1 := dyadicL2Energy_le_one_of_norm_le hM ha
  have hG3 : (dyadicL2Energy M a) ^ 3 ≤ 1 := by
    simpa using pow_le_pow_left₀ (dyadicL2Energy_nonneg M a) hG1 3
  have ht1 : (M : ℝ) * dyadicL2Energy M a / ((M : ℝ) ^ (1 / 2 - ν)) ^ 2 ≤ (M : ℝ) ^ (2 * ν) := by
    have hV2 : ((M : ℝ) ^ (1 / 2 - ν)) ^ 2 = (M : ℝ) ^ (1 - 2 * ν) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; congr 1; push_cast; ring
    have heq : (M : ℝ) / (M : ℝ) ^ (1 - 2 * ν) = (M : ℝ) ^ (2 * ν) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hMpos.le,
        show (M : ℝ) * (M : ℝ) ^ (-(1 - 2 * ν)) =
          (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-(1 - 2 * ν)) by rw [Real.rpow_one],
        ← Real.rpow_add hMpos]
      congr 1; ring
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right hMpos.le hG1) (sq_nonneg _)).trans_eq
      (by rw [hV2, heq])
  have ht2 : T * (M : ℝ) * (dyadicL2Energy M a) ^ 3 / ((M : ℝ) ^ (1 / 2 - ν)) ^ 6 ≤
      T * (M : ℝ) ^ (6 * ν - 2) := by
    have hV6 : ((M : ℝ) ^ (1 / 2 - ν)) ^ 6 = (M : ℝ) ^ (3 - 6 * ν) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hMpos.le]; congr 1; push_cast; ring
    have heq : T * (M : ℝ) / (M : ℝ) ^ (3 - 6 * ν) = T * (M : ℝ) ^ (6 * ν - 2) := by
      rw [mul_div_assoc, div_eq_mul_inv, ← Real.rpow_neg hMpos.le,
        show (M : ℝ) * (M : ℝ) ^ (-(3 - 6 * ν)) =
          (M : ℝ) ^ (1 : ℝ) * (M : ℝ) ^ (-(3 - 6 * ν)) by rw [Real.rpow_one],
        ← Real.rpow_add hMpos]
      congr 2; ring
    exact (div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hG3)
      (pow_nonneg hVpos.le 6)).trans_eq (by rw [hV6, heq])
  exact hbound.trans (mul_le_mul_of_nonneg_left (add_le_add ht1 ht2) (by positivity))

end PaperLib.NumberTheory.Analytic
