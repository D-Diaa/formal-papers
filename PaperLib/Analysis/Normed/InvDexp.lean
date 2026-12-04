module

public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.NumberTheory.Bernoulli
public import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
public import TauCeti.Analysis.Normed.Module.Complexification

import PaperLib.Analysis.Normed.ComplexificationSpectrum
import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Bernoulli Inverse Differential of the Exponential Map

This module defines and analyzes the formal Bernoulli power series
`PaperLib.NormedSpace.invOneSubExpNegDivSelf` representing the inverse `((1 - exp (-a)) / a)⁻¹ =
a / (1 - exp (-a))` of the exponential differential factor `oneSubExpNegDivSelf` from
`TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic` throughout the Gelfand spectral-radius
disk `{a : A | gelfandRadius a < 2 * Real.pi}` in any Banach algebra `A` over `ℝ` or `ℂ`, proved
under standard Lean axioms.

Combining the sharp Fourier factorial decay bound $|B_n / n!| \le 4 / (2\pi)^n$ from
`PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel` with Gelfand-radius power growth
estimates and Cauchy products, the series converges absolutely on `{a | gelfandRadius a < 2 * π}`,
inverts `oneSubExpNegDivSelf`, preserves continuous ring homomorphisms, and is analytic on the open
Gelfand spectral disk `{a | gelfandRadius a < 2 * π}` with centered power series radius at least
`2 * π`. On real Banach and finite-dimensional normed spaces, membership in this spectral disk is
characterized equivalently via `spectrum ℂ T.complexify` and `Module.End.HasEigenvalue`.

## Main definitions

* `PaperLib.NormedSpace.invOneSubExpNegDivSelf`: the formal Bernoulli inverse differential series
  $\sum_{n=0}^{\infty} \frac{(-1)^n B_n}{n!} a^n$ in a topological `𝕂`-algebra `A`.

## Main results

* `PaperLib.NormedSpace.invOneSubExpNegDivSelf_def`,
  `PaperLib.NormedSpace.invOneSubExpNegDivSelf_eq_tsum`,
  `PaperLib.NormedSpace.invOneSubExpNegDivSelf_eq_tsum_bernoulli'`,
  `PaperLib.NormedSpace.invOneSubExpNegDivSelf_zero`,
  `PaperLib.NormedSpace.commute_invOneSubExpNegDivSelf`,
  `PaperLib.NormedSpace.commute_oneSubExpNegDivSelf_invOneSubExpNegDivSelf`:
  topological power-series expansions, evaluation at `0`, and commutation identities.
* `PaperLib.NormedSpace.summable_norm_invOneSubExpNegDivSelf_of_gelfandRadius_lt`,
  `PaperLib.NormedSpace.summable_invOneSubExpNegDivSelf_of_gelfandRadius_lt`,
  `PaperLib.NormedSpace.summable_norm_invOneSubExpNegDivSelf_of_norm_lt`,
  `PaperLib.NormedSpace.summable_invOneSubExpNegDivSelf_of_norm_lt`:
  absolute and unconditional summability on `gelfandRadius a < 2 * Real.pi` and
  `‖a‖ < 2 * Real.pi`.
* `PaperLib.NormedSpace.oneSubExpNegDivSelf_mul_invOneSubExpNegDivSelf`,
  `PaperLib.NormedSpace.invOneSubExpNegDivSelf_mul_oneSubExpNegDivSelf`,
  `PaperLib.NormedSpace.isUnit_oneSubExpNegDivSelf_of_gelfandRadius_lt`,
  `PaperLib.NormedSpace.ringInverse_oneSubExpNegDivSelf`,
  `PaperLib.NormedSpace.map_invOneSubExpNegDivSelf`, and `*_of_norm_lt` specializations:
  two-sided Cauchy-product inverse identities, unit characterization, `Ring.inverse`
  identification, and continuous ring-homomorphism preservation.
* `PaperLib.NormedSpace.isOpen_gelfandRadius_lt`,
  `PaperLib.NormedSpace.hasFPowerSeriesOnBall_oneSubExpNegDivSelf`,
  `PaperLib.NormedSpace.analyticOnNhd_oneSubExpNegDivSelf`,
  `PaperLib.NormedSpace.analyticOnNhd_invOneSubExpNegDivSelf`,
  `PaperLib.NormedSpace.hasFPowerSeriesOnBall_invOneSubExpNegDivSelf`:
  openness of Gelfand spectral disks, entire analyticity of `oneSubExpNegDivSelf`, analyticity of
  `invOneSubExpNegDivSelf` on `{a | gelfandRadius a < 2 * Real.pi}`, and centered power series of
  radius `ENNReal.ofReal (2 * Real.pi)`.
* In `PaperLib.ContinuousLinearMap`:
  `gelfandRadius_lt_iff_forall_mem_spectrum_complexify_norm_lt`,
  `gelfandRadius_lt_iff_forall_hasEigenvalue_complexify_norm_lt`,
  `invOneSubExpNegDivSelf_comp_oneSubExpNegDivSelf_of_spectrum_lt`,
  `oneSubExpNegDivSelf_comp_invOneSubExpNegDivSelf_of_spectrum_lt`,
  `invOneSubExpNegDivSelf_comp_oneSubExpNegDivSelf_of_hasEigenvalue_lt`,
  `oneSubExpNegDivSelf_comp_invOneSubExpNegDivSelf_of_hasEigenvalue_lt`:
  spectral and complexified-eigenvalue characterizations of `gelfandRadius T < r` and operator
  inversion below `2 * Real.pi`.
* `PaperLib.NormedSpace.invOneSubExpNegDivSelf_real_one`,
  `PaperLib.NormedSpace.oneSubExpNegDivSelf_two_pi_mul_I_eq_zero`,
  `PaperLib.NormedSpace.not_summable_invOneSubExpNegDivSelf_two_pi_mul_I`:
  concrete evaluation at `1 : ℝ` and boundary sharpness at `2 * Real.pi * Complex.I`.

## References

* P. de la Harpe, *Classical Banach-Lie Algebras and Banach-Lie Groups of Operators in Hilbert
  Space*, Lecture Notes in Math. 285, Springer, 1972, doi:10.1007/bfb0071306.
* H. G. Dales, *Banach Algebras and Automatic Continuity*, London Math. Soc. Monogr. New Ser. 24,
  Oxford University Press, 2001, doi:10.1093/oso/9780198500131.001.0001.
* J. B. Conway, *A Course in Functional Analysis*, Grad. Texts in Math. 96, Springer, 1985,
  doi:10.1007/978-1-4757-3828-5.
* S. Blanes and F. Casas, *On the convergence and optimization of the Baker–Campbell–Hausdorff
  formula*, Linear Algebra Appl. **378** (2004), 135–158, doi:10.1016/j.laa.2003.09.010.
* W. Wojtyński, *Quasinilpotent Banach–Lie Algebras Are Baker–Campbell–Hausdorff*, J. Funct. Anal.
  **153** (1998), no. 2, 405–413, doi:10.1006/jfan.1997.3202.
* B. E. Johnson, *Cohomology in Banach algebras*, Mem. Amer. Math. Soc. **127** (1972),
  doi:10.1090/memo/0127.
-/

public section

open Filter Topology
open scoped ENNReal NNReal

namespace PaperLib.NormedSpace

/-! ### Definition and Topological Ring API -/

section Topological

/-- The formal inverse differential of the exponential map
$\sum_{n=0}^{\infty} \frac{(-1)^n B_n}{n!}\, a^n$, agreeing with
`Ring.inverse (oneSubExpNegDivSelf 𝕂 a)` whenever `gelfandRadius a < 2 * Real.pi`. -/
@[expose]
noncomputable def invOneSubExpNegDivSelf (𝕂 : Type*) {A : Type*} [Field 𝕂] [Ring A]
    [Algebra 𝕂 A] [TopologicalSpace A] [IsTopologicalRing A] (a : A) : A :=
  FormalMultilinearSeries.ofScalarsSum (E := A)
    (fun n ↦ ((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂))) a

section TopologicalAPI

variable {𝕂 A : Type*} [Field 𝕂] [Ring A] [Algebra 𝕂 A] [TopologicalSpace A] [IsTopologicalRing A]

/-- Definitional formula for `PaperLib.NormedSpace.invOneSubExpNegDivSelf` in terms of
`FormalMultilinearSeries.ofScalarsSum`. -/
theorem invOneSubExpNegDivSelf_def (a : A) :
    invOneSubExpNegDivSelf 𝕂 a =
      FormalMultilinearSeries.ofScalarsSum (E := A)
        (fun n ↦ ((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂))) a :=
  rfl

/-- Series expansion of `PaperLib.NormedSpace.invOneSubExpNegDivSelf` in terms of `bernoulli`. -/
theorem invOneSubExpNegDivSelf_eq_tsum (a : A) :
    invOneSubExpNegDivSelf 𝕂 a =
      ∑' n : ℕ, ((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂)) • a ^ n :=
  FormalMultilinearSeries.ofScalars_sum_eq _ _

/-- Series expansion of `PaperLib.NormedSpace.invOneSubExpNegDivSelf` in terms of `bernoulli'`. -/
theorem invOneSubExpNegDivSelf_eq_tsum_bernoulli' (a : A) :
    invOneSubExpNegDivSelf 𝕂 a =
      ∑' n : ℕ, (((bernoulli' n / n.factorial : ℚ) : 𝕂)) • a ^ n := by
  rw [invOneSubExpNegDivSelf_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [bernoulli'_eq_bernoulli]

/-- At `0`, `PaperLib.NormedSpace.invOneSubExpNegDivSelf` evaluates to `1`. -/
@[simp, grind =]
theorem invOneSubExpNegDivSelf_zero :
    invOneSubExpNegDivSelf 𝕂 (0 : A) = 1 := by
  rw [invOneSubExpNegDivSelf_def]
  simp

/-- `PaperLib.NormedSpace.invOneSubExpNegDivSelf 𝕂 a` commutes with `a`. -/
theorem commute_invOneSubExpNegDivSelf [T2Space A] (a : A) :
    Commute a (invOneSubExpNegDivSelf 𝕂 a) := by
  rw [invOneSubExpNegDivSelf_eq_tsum]
  exact Commute.tsum_right _ fun n ↦ ((Commute.refl a).pow_right n).smul_right _

/-- `oneSubExpNegDivSelf 𝕂 a` commutes with
`PaperLib.NormedSpace.invOneSubExpNegDivSelf 𝕂 a`. -/
theorem commute_oneSubExpNegDivSelf_invOneSubExpNegDivSelf [T2Space A] (a : A) :
    Commute (oneSubExpNegDivSelf 𝕂 a) (invOneSubExpNegDivSelf 𝕂 a) := by
  rw [oneSubExpNegDivSelf_eq_tsum, invOneSubExpNegDivSelf_eq_tsum]
  exact Commute.tsum_left _ fun m ↦ Commute.tsum_right _ fun n ↦
    ((((Commute.refl a).neg_left.pow_left m).pow_right n).smul_left _).smul_right _

end TopologicalAPI

end Topological

/-! ### Factorial Decay and Summability on Spectral Disks -/

section Summability

private theorem abs_bernoulli_div_factorial_le (n : ℕ) :
    |(bernoulli n : ℝ) / (n.factorial : ℝ)| ≤ 4 / (2 * Real.pi) ^ n := by
  simpa [bernoulliFun_eval_zero] using
    Bernoulli.abs_bernoulliFun_div_factorial_le_of_mem_Icc n (Set.left_mem_Icc.mpr zero_le_one)

private lemma norm_invOneSubExpNegDivSelf_coeff_le {𝕂 : Type*} [RCLike 𝕂] (n : ℕ) :
    ‖((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂))‖ ≤ 4 / (2 * Real.pi) ^ n := by
  have hcast : ((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂)) =
      ((((-1 : ℝ) ^ n * (bernoulli n : ℝ) / (n.factorial : ℝ) : ℝ)) : 𝕂) := by
    push_cast; rfl
  rw [hcast, RCLike.norm_ofReal, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
    one_mul]
  exact abs_bernoulli_div_factorial_le n

section SummabilityAPI

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A]

/-- Absolute summability of the series defining `PaperLib.NormedSpace.invOneSubExpNegDivSelf`
whenever `gelfandRadius a < 2 * Real.pi`. -/
theorem summable_norm_invOneSubExpNegDivSelf_of_gelfandRadius_lt {a : A}
    (ha : gelfandRadius a < 2 * Real.pi) :
    Summable fun n : ℕ ↦
      ‖((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂)) • a ^ n‖ := by
  obtain ⟨r, hr_gt, hr_lt⟩ := exists_between ha
  have hr_nonneg : 0 ≤ r := (gelfandRadius_nonneg a).trans hr_gt.le
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt a hr_gt
  have hgeom : Summable fun n : ℕ ↦ (4 * C) * (r / (2 * Real.pi)) ^ n :=
    (summable_geometric_of_lt_one (div_nonneg hr_nonneg (by positivity))
      ((div_lt_one (by positivity)).mpr hr_lt)).mul_left (4 * C)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [norm_smul]
  calc ‖((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂))‖ * ‖a ^ n‖
    _ ≤ (4 / (2 * Real.pi) ^ n) * (C * r ^ n) :=
        mul_le_mul (norm_invOneSubExpNegDivSelf_coeff_le n) (hC n) (norm_nonneg _) (by positivity)
    _ = (4 * C) * (r / (2 * Real.pi)) ^ n := by rw [div_pow]; ring

/-- Unconditional summability of the series defining `PaperLib.NormedSpace.invOneSubExpNegDivSelf`
in a complete normed algebra whenever `gelfandRadius a < 2 * Real.pi`. -/
theorem summable_invOneSubExpNegDivSelf_of_gelfandRadius_lt [CompleteSpace A] {a : A}
    (ha : gelfandRadius a < 2 * Real.pi) :
    Summable fun n : ℕ ↦ ((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂)) • a ^ n :=
  (summable_norm_invOneSubExpNegDivSelf_of_gelfandRadius_lt ha).of_norm

/-- Absolute summability of the series defining `PaperLib.NormedSpace.invOneSubExpNegDivSelf`
on the open norm ball `‖a‖ < 2 * Real.pi`. -/
theorem summable_norm_invOneSubExpNegDivSelf_of_norm_lt {a : A} (ha : ‖a‖ < 2 * Real.pi) :
    Summable fun n : ℕ ↦
      ‖((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂)) • a ^ n‖ :=
  summable_norm_invOneSubExpNegDivSelf_of_gelfandRadius_lt ((gelfandRadius_le_norm a).trans_lt ha)

/-- Summability of the series defining `PaperLib.NormedSpace.invOneSubExpNegDivSelf` in a
complete normed algebra on the open norm ball `‖a‖ < 2 * Real.pi`. -/
theorem summable_invOneSubExpNegDivSelf_of_norm_lt [CompleteSpace A] {a : A}
    (ha : ‖a‖ < 2 * Real.pi) :
    Summable fun n : ℕ ↦ ((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂)) • a ^ n :=
  summable_invOneSubExpNegDivSelf_of_gelfandRadius_lt ((gelfandRadius_le_norm a).trans_lt ha)

end SummabilityAPI

end Summability

/-! ### Cauchy-Product Inverse Identities and Continuous Ring Homomorphisms -/

section CauchyProduct

private lemma summable_norm_oneSubExpNegDivSelf_term {𝕂 A : Type*} [RCLike 𝕂]
    [NormedRing A] [NormedAlgebra 𝕂 A] (a : A) :
    Summable fun n : ℕ ↦ ‖((n + 1).factorial⁻¹ : 𝕂) • (-a) ^ n‖ := by
  have h : ∀ᶠ n : ℕ in Filter.atTop, ‖((n + 1 : ℕ) : 𝕂)⁻¹‖ < 1 := by
    refine Filter.Tendsto.eventually_lt_const zero_lt_one ?_
    simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := 𝕂)).comp
      (Filter.tendsto_add_atTop_nat 1)).norm
  refine .of_norm_bounded_eventually
    (_root_.NormedSpace.norm_expSeries_summable' (𝕂 := 𝕂) (-a)) ?_
  filter_upwards [Nat.cofinite_eq_atTop ▸ h] with n hn
  rw [norm_norm, Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_smul, norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hn.le

private lemma antidiagonal_bernoulli_cauchy_coeff (n : ℕ) :
    (∑ kl ∈ Finset.antidiagonal n,
      ((-1 : ℚ) ^ kl.1 / ((kl.1 + 1).factorial : ℚ)) *
        ((-1 : ℚ) ^ kl.2 * bernoulli kl.2 / (kl.2.factorial : ℚ))) =
      if n = 0 then 1 else 0 := by
  have hterm : ∀ kl ∈ Finset.antidiagonal n,
      ((-1 : ℚ) ^ kl.1 / ((kl.1 + 1).factorial : ℚ)) *
        ((-1 : ℚ) ^ kl.2 * bernoulli kl.2 / (kl.2.factorial : ℚ)) =
      ((-1 : ℚ) ^ n / (n.factorial : ℚ)) *
        (((kl.2 + kl.1).choose kl.1 : ℚ) / (kl.1 + 1) * bernoulli kl.2) := by
    intro kl hkl
    rw [Finset.mem_antidiagonal] at hkl
    have hfac1 : (kl.1.factorial : ℚ) ≠ 0 := by positivity
    have hfac2 : (kl.2.factorial : ℚ) ≠ 0 := by positivity
    have hfacn : (n.factorial : ℚ) ≠ 0 := by positivity
    have h1 : (kl.1 : ℚ) + 1 ≠ 0 := by positivity
    have hchoose : ((kl.2 + kl.1).choose kl.1 : ℚ) =
        (n.factorial : ℚ) / ((kl.2.factorial : ℚ) * (kl.1.factorial : ℚ)) := by
      have hdvd : kl.2.factorial * kl.1.factorial ∣ (kl.2 + kl.1).factorial :=
        Nat.factorial_mul_factorial_dvd_factorial_add kl.2 kl.1
      rw [Nat.add_choose, Nat.cast_div hdvd (by positivity), Nat.cast_mul,
        show kl.2 + kl.1 = n by omega]
    rw [hchoose, Nat.factorial_succ kl.1, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hpow : (-1 : ℚ) ^ kl.1 * (-1 : ℚ) ^ kl.2 = (-1 : ℚ) ^ n := by
      rw [← pow_add, hkl]
    field_simp
    rw [hpow]
    ring
  have hswap :
      (∑ i ∈ Finset.antidiagonal n, ((i.2 + i.1).choose i.1 : ℚ) / (i.1 + 1) * bernoulli i.2) =
      ∑ p ∈ Finset.antidiagonal n, ((p.1 + p.2).choose p.2 : ℚ) / (p.2 + 1) * bernoulli p.1 :=
    Finset.Nat.sum_antidiagonal_swap (n := n)
      (f := fun p : ℕ × ℕ ↦ ((p.1 + p.2).choose p.2 : ℚ) / (p.2 + 1) * bernoulli p.1)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hswap, bernoulli_spec']
  split_ifs with hn
  · subst hn; simp
  · ring

section CauchyProductAPI

variable {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A]

/-- Two-sided right inverse identity `oneSubExpNegDivSelf 𝕂 a * invOneSubExpNegDivSelf 𝕂 a = 1`
whenever `gelfandRadius a < 2 * Real.pi`. -/
theorem oneSubExpNegDivSelf_mul_invOneSubExpNegDivSelf {a : A}
    (ha : gelfandRadius a < 2 * Real.pi) :
    oneSubExpNegDivSelf 𝕂 a * invOneSubExpNegDivSelf 𝕂 a = 1 := by
  rw [oneSubExpNegDivSelf_eq_tsum, invOneSubExpNegDivSelf_eq_tsum]
  -- Step 1: rewrite `oneSubExpNegDivSelf` terms as `((-1)^n / (n+1)!) • a^n`.
  have hf_rew : (fun n : ℕ ↦ ((n + 1).factorial⁻¹ : 𝕂) • (-a) ^ n) =
      fun n : ℕ ↦ ((((-1 : ℚ) ^ n / ((n + 1).factorial : ℚ) : ℚ) : 𝕂)) • a ^ n := by
    ext n
    rw [show -a = (-1 : 𝕂) • a by rw [neg_one_smul], smul_pow, smul_smul]
    congr 1
    push_cast
    ring
  have hsf : Summable fun n : ℕ ↦
      ‖((((-1 : ℚ) ^ n / ((n + 1).factorial : ℚ) : ℚ) : 𝕂)) • a ^ n‖ :=
    (summable_norm_oneSubExpNegDivSelf_term (𝕂 := 𝕂) a).congr fun n ↦
      congrArg norm (congrFun hf_rew n)
  rw [hf_rew]
  -- Step 2: apply the Banach-algebra Cauchy product formula and collapse each antidiagonal.
  have hsg := summable_norm_invOneSubExpNegDivSelf_of_gelfandRadius_lt (𝕂 := 𝕂) ha
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsf hsg]
  have hdiag : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n,
        (((((-1 : ℚ) ^ kl.1 / ((kl.1 + 1).factorial : ℚ) : ℚ) : 𝕂)) • a ^ kl.1) *
          (((((-1 : ℚ) ^ kl.2 * bernoulli kl.2 /
            (kl.2.factorial : ℚ) : ℚ) : 𝕂)) • a ^ kl.2)) =
      if n = 0 then (1 : A) else 0 := fun n ↦ by
    have hmul : ∀ kl ∈ Finset.antidiagonal n,
        (((((-1 : ℚ) ^ kl.1 / ((kl.1 + 1).factorial : ℚ) : ℚ) : 𝕂)) • a ^ kl.1) *
          (((((-1 : ℚ) ^ kl.2 * bernoulli kl.2 /
            (kl.2.factorial : ℚ) : ℚ) : 𝕂)) • a ^ kl.2) =
        ((((((-1 : ℚ) ^ kl.1 / ((kl.1 + 1).factorial : ℚ)) *
          ((-1 : ℚ) ^ kl.2 * bernoulli kl.2 / (kl.2.factorial : ℚ)) : ℚ) : 𝕂))) • a ^ n := by
      intro kl hkl
      rw [Finset.mem_antidiagonal] at hkl
      rw [smul_mul_smul_comm, ← pow_add, hkl, Rat.cast_mul]
    rw [Finset.sum_congr rfl hmul, ← Finset.sum_smul, ← Rat.cast_sum,
      antidiagonal_bernoulli_cauchy_coeff n]
    split_ifs with hn
    · subst hn; simp
    · simp
  simp_rw [hdiag]
  exact tsum_ite_eq 0 (fun _ ↦ (1 : A))

/-- Two-sided left inverse identity `invOneSubExpNegDivSelf 𝕂 a * oneSubExpNegDivSelf 𝕂 a = 1`
whenever `gelfandRadius a < 2 * Real.pi`. -/
theorem invOneSubExpNegDivSelf_mul_oneSubExpNegDivSelf {a : A}
    (ha : gelfandRadius a < 2 * Real.pi) :
    invOneSubExpNegDivSelf 𝕂 a * oneSubExpNegDivSelf 𝕂 a = 1 := by
  rw [(commute_oneSubExpNegDivSelf_invOneSubExpNegDivSelf a).symm.eq]
  exact oneSubExpNegDivSelf_mul_invOneSubExpNegDivSelf ha

/-- Invertibility of `oneSubExpNegDivSelf 𝕂 a` throughout `gelfandRadius a < 2 * Real.pi`. -/
theorem isUnit_oneSubExpNegDivSelf_of_gelfandRadius_lt {a : A}
    (ha : gelfandRadius a < 2 * Real.pi) :
    IsUnit (oneSubExpNegDivSelf 𝕂 a) :=
  ⟨⟨oneSubExpNegDivSelf 𝕂 a, invOneSubExpNegDivSelf 𝕂 a,
    oneSubExpNegDivSelf_mul_invOneSubExpNegDivSelf ha,
    invOneSubExpNegDivSelf_mul_oneSubExpNegDivSelf ha⟩, rfl⟩

/-- Identification `Ring.inverse (oneSubExpNegDivSelf 𝕂 a) = invOneSubExpNegDivSelf 𝕂 a`
whenever `gelfandRadius a < 2 * Real.pi`. -/
theorem ringInverse_oneSubExpNegDivSelf {a : A} (ha : gelfandRadius a < 2 * Real.pi) :
    Ring.inverse (oneSubExpNegDivSelf 𝕂 a) = invOneSubExpNegDivSelf 𝕂 a := by
  let u : Aˣ := ⟨oneSubExpNegDivSelf 𝕂 a, invOneSubExpNegDivSelf 𝕂 a,
    oneSubExpNegDivSelf_mul_invOneSubExpNegDivSelf ha,
    invOneSubExpNegDivSelf_mul_oneSubExpNegDivSelf ha⟩
  exact Ring.inverse_unit u

/-- Any continuous ring homomorphism commutes with `PaperLib.NormedSpace.invOneSubExpNegDivSelf` on
the Gelfand spectral disk `gelfandRadius a < 2 * Real.pi`. -/
theorem map_invOneSubExpNegDivSelf {B : Type*} [Ring B] [Algebra 𝕂 B] [TopologicalSpace B]
    [IsTopologicalRing B] [T2Space B] {F : Type*} [FunLike F A B] [RingHomClass F A B]
    (f : F) (hf : Continuous f) {a : A} (ha : gelfandRadius a < 2 * Real.pi) :
    f (invOneSubExpNegDivSelf 𝕂 a) = invOneSubExpNegDivSelf 𝕂 (f a) := by
  rw [invOneSubExpNegDivSelf_eq_tsum, invOneSubExpNegDivSelf_eq_tsum,
    (summable_invOneSubExpNegDivSelf_of_gelfandRadius_lt ha).map_tsum f hf]
  simp only [map_ratCast_smul f 𝕂 𝕂, map_pow]

/-- Norm-ball specialization of `oneSubExpNegDivSelf_mul_invOneSubExpNegDivSelf`. -/
theorem oneSubExpNegDivSelf_mul_invOneSubExpNegDivSelf_of_norm_lt {a : A}
    (ha : ‖a‖ < 2 * Real.pi) :
    oneSubExpNegDivSelf 𝕂 a * invOneSubExpNegDivSelf 𝕂 a = 1 :=
  oneSubExpNegDivSelf_mul_invOneSubExpNegDivSelf ((gelfandRadius_le_norm a).trans_lt ha)

/-- Norm-ball specialization of `invOneSubExpNegDivSelf_mul_oneSubExpNegDivSelf`. -/
theorem invOneSubExpNegDivSelf_mul_oneSubExpNegDivSelf_of_norm_lt {a : A}
    (ha : ‖a‖ < 2 * Real.pi) :
    invOneSubExpNegDivSelf 𝕂 a * oneSubExpNegDivSelf 𝕂 a = 1 :=
  invOneSubExpNegDivSelf_mul_oneSubExpNegDivSelf ((gelfandRadius_le_norm a).trans_lt ha)

/-- Norm-ball specialization of `isUnit_oneSubExpNegDivSelf_of_gelfandRadius_lt`. -/
theorem isUnit_oneSubExpNegDivSelf_of_norm_lt {a : A} (ha : ‖a‖ < 2 * Real.pi) :
    IsUnit (oneSubExpNegDivSelf 𝕂 a) :=
  isUnit_oneSubExpNegDivSelf_of_gelfandRadius_lt ((gelfandRadius_le_norm a).trans_lt ha)

/-- Norm-ball specialization of `ringInverse_oneSubExpNegDivSelf`. -/
theorem ringInverse_oneSubExpNegDivSelf_of_norm_lt {a : A} (ha : ‖a‖ < 2 * Real.pi) :
    Ring.inverse (oneSubExpNegDivSelf 𝕂 a) = invOneSubExpNegDivSelf 𝕂 a :=
  ringInverse_oneSubExpNegDivSelf ((gelfandRadius_le_norm a).trans_lt ha)

end CauchyProductAPI

end CauchyProduct

/-! ### Openness of Gelfand Disks and Analyticity -/

section Analyticity

/-- Openness of the Gelfand spectral-radius sublevel set `{a : A | gelfandRadius a < r}` in any
seminormed ring. -/
theorem isOpen_gelfandRadius_lt {A : Type*} [SeminormedRing A] (r : ℝ) :
    IsOpen {a : A | gelfandRadius a < r} := by
  rw [isOpen_iff_forall_mem_open]
  intro a ha
  change gelfandRadius a < r at ha
  let r' : ℝ := (gelfandRadius a + r) / 2
  have har' : gelfandRadius a < r' := by dsimp [r']; linarith
  have hr'r : r' < r := by dsimp [r']; linarith
  have hr'0 : 0 < r' := (gelfandRadius_nonneg a).trans_lt har'
  have hev : ∀ᶠ n : ℕ in Filter.atTop, n ≠ 0 ∧ ‖a ^ n‖ ^ (n : ℝ)⁻¹ < r' :=
    (Filter.eventually_ne_atTop 0).and ((tendsto_gelfandRadius a).eventually_lt_const har')
  obtain ⟨n, hn0, hn_lt⟩ := hev.exists
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have han_lt : ‖a ^ n‖ < r' ^ n := by
    rwa [← Real.rpow_natCast, ← Real.rpow_inv_lt_iff_of_pos (norm_nonneg _) hr'0.le
      (Nat.cast_pos.mpr hn_pos)]
  refine ⟨{x : A | ‖x ^ n‖ < r' ^ n}, fun x hx ↦ ?_,
    isOpen_lt (continuous_norm.comp (continuous_pow n)) continuous_const, han_lt⟩
  change ‖x ^ n‖ < r' ^ n at hx
  have hpow : gelfandRadius x ^ n < r' ^ n :=
    (gelfandRadius_pow_le_norm_pow x hn0).trans_lt hx
  exact (lt_of_pow_lt_pow_left₀ n hr'0.le hpow).trans hr'r

/-- `oneSubExpNegDivSelf 𝕂` has a convergent formal power series centered at `0` of radius `⊤`. -/
theorem hasFPowerSeriesOnBall_oneSubExpNegDivSelf {𝕂 A : Type*} [NontriviallyNormedField 𝕂]
    [CharZero 𝕂] [ContinuousSMul ℚ 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A] :
    HasFPowerSeriesOnBall (oneSubExpNegDivSelf 𝕂)
      (FormalMultilinearSeries.ofScalars A fun n ↦ (-1 : 𝕂) ^ n * ((n + 1).factorial⁻¹ : 𝕂))
      0 ⊤ := by
  let c : ℕ → 𝕂 := fun n ↦ (-1 : 𝕂) ^ n * ((n + 1).factorial⁻¹ : 𝕂)
  have hc_ne : ∀ n : ℕ, c n ≠ 0 := fun n ↦
    mul_ne_zero (pow_ne_zero n (neg_ne_zero.mpr one_ne_zero))
      (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))))
  have hlim : Tendsto (fun n : ℕ ↦ ‖c (n + 1)‖ / ‖c n‖) Filter.atTop (𝓝 0) := by
    have hrew : (fun n : ℕ ↦ ‖c (n + 1)‖ / ‖c n‖) = fun n : ℕ ↦ ‖((n + 2 : ℕ) : 𝕂)⁻¹‖ := by
      ext n
      have hfac : ((n + 1).factorial : 𝕂) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp only [c, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        Nat.factorial_succ (n + 1), Nat.cast_mul, mul_inv,
        mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (inv_ne_zero hfac))]
    rw [hrew]
    simpa only [Function.comp_def, ← norm_zero (E := 𝕂)] using
      ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := 𝕂)).comp (Filter.tendsto_add_atTop_nat 2)).norm
  have hrad : (FormalMultilinearSeries.ofScalars A c).radius = ⊤ :=
    FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto A c
      (Filter.Eventually.of_forall hc_ne) hlim
  have hsum_eq : (FormalMultilinearSeries.ofScalars A c).sum = oneSubExpNegDivSelf 𝕂 := by
    ext x
    change FormalMultilinearSeries.ofScalarsSum c x = oneSubExpNegDivSelf 𝕂 x
    rw [FormalMultilinearSeries.ofScalars_sum_eq, oneSubExpNegDivSelf_eq_tsum]
    refine tsum_congr fun n ↦ ?_
    rw [show -x = (-1 : 𝕂) • x by rw [neg_one_smul], smul_pow, smul_smul]
    congr 1
    exact mul_comm _ _
  have hp := (FormalMultilinearSeries.ofScalars A c).hasFPowerSeriesOnBall
    (hrad.symm ▸ WithTop.top_pos)
  rwa [hrad, hsum_eq] at hp

/-- `oneSubExpNegDivSelf 𝕂` is analytic on the entire space `A`. -/
theorem analyticOnNhd_oneSubExpNegDivSelf {𝕂 A : Type*} [NontriviallyNormedField 𝕂]
    [CharZero 𝕂] [ContinuousSMul ℚ 𝕂] [NormedRing A] [NormedAlgebra 𝕂 A] [CompleteSpace A] :
    AnalyticOnNhd 𝕂 (oneSubExpNegDivSelf 𝕂) (Set.univ : Set A) := by
  intro a _
  exact (hasFPowerSeriesOnBall_oneSubExpNegDivSelf (𝕂 := 𝕂) (A := A)).analyticAt_of_mem
    (Metric.mem_eball.mpr (edist_lt_top a 0))

scoped[PaperLib.NormedSpace] attribute [fun_prop] analyticOnNhd_oneSubExpNegDivSelf

/-- `PaperLib.NormedSpace.invOneSubExpNegDivSelf 𝕂` is analytic on the open Gelfand spectral disk
`{a : A | gelfandRadius a < 2 * Real.pi}`. -/
@[fun_prop]
theorem analyticOnNhd_invOneSubExpNegDivSelf {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A]
    [NormedAlgebra 𝕂 A] [CompleteSpace A] :
    AnalyticOnNhd 𝕂 (invOneSubExpNegDivSelf 𝕂) {a : A | gelfandRadius a < 2 * Real.pi} := by
  have hcomp : AnalyticOnNhd 𝕂 (fun x : A ↦ Ring.inverse (oneSubExpNegDivSelf 𝕂 x))
      {a : A | gelfandRadius a < 2 * Real.pi} := by
    intro a ha
    have ha_unit : IsUnit (oneSubExpNegDivSelf 𝕂 a) :=
      isUnit_oneSubExpNegDivSelf_of_gelfandRadius_lt ha
    have hinv : AnalyticAt 𝕂 Ring.inverse (oneSubExpNegDivSelf 𝕂 a) :=
      analyticAt_inverse ha_unit.unit
    exact hinv.comp (analyticOnNhd_oneSubExpNegDivSelf a trivial)
  refine hcomp.congr (isOpen_gelfandRadius_lt (2 * Real.pi)) fun a ha ↦ ?_
  exact ringInverse_oneSubExpNegDivSelf ha

/-- `PaperLib.NormedSpace.invOneSubExpNegDivSelf 𝕂` has its defining Bernoulli formal power series
centered at `0` with radius `ENNReal.ofReal (2 * Real.pi)`. -/
theorem hasFPowerSeriesOnBall_invOneSubExpNegDivSelf {𝕂 A : Type*} [RCLike 𝕂] [NormedRing A]
    [NormedAlgebra 𝕂 A] [CompleteSpace A] :
    HasFPowerSeriesOnBall (invOneSubExpNegDivSelf 𝕂)
      (FormalMultilinearSeries.ofScalars A
        (fun n ↦ ((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂))))
      0 (ENNReal.ofReal (2 * Real.pi)) := by
  let p : FormalMultilinearSeries 𝕂 A A :=
    FormalMultilinearSeries.ofScalars A
      (fun n ↦ ((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂)))
  let r₀ : ℝ≥0 := ⟨2 * Real.pi, Real.two_pi_pos.le⟩
  have hle : (r₀ : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound (4 * max 1 ‖(1 : A)‖) fun n ↦ ?_
    have hp_norm : ‖p n‖ ≤
        max 1 ‖(1 : A)‖ * ‖((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂))‖ := by
      rw [FormalMultilinearSeries.ofScalars_norm_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right ContinuousMultilinearMap.norm_mkPiAlgebraFin_le
        (norm_nonneg _)
    calc ‖p n‖ * (r₀ : ℝ) ^ n
      _ ≤ (max 1 ‖(1 : A)‖ * ‖((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : 𝕂))‖) *
            (2 * Real.pi) ^ n :=
          mul_le_mul_of_nonneg_right hp_norm (by positivity)
      _ ≤ (max 1 ‖(1 : A)‖ * (4 / (2 * Real.pi) ^ n)) * (2 * Real.pi) ^ n := by
          gcongr
          exact norm_invOneSubExpNegDivSelf_coeff_le n
      _ = 4 * max 1 ‖(1 : A)‖ := by
          have hpow : (2 * Real.pi) ^ n ≠ 0 := pow_ne_zero n Real.two_pi_pos.ne'
          field_simp [hpow]
  have hr₀_pos : (0 : ℝ≥0∞) < r₀ := by exact_mod_cast Real.two_pi_pos
  have hsum_eq : p.sum = invOneSubExpNegDivSelf 𝕂 := by
    ext x
    exact (invOneSubExpNegDivSelf_def x).symm
  have hr₀_eq : (r₀ : ℝ≥0∞) = ENNReal.ofReal (2 * Real.pi) :=
    (ENNReal.ofReal_eq_coe_nnreal Real.two_pi_pos.le).symm
  have hp_ball := (p.hasFPowerSeriesOnBall (hr₀_pos.trans_le hle)).mono hr₀_pos hle
  rwa [hsum_eq, hr₀_eq] at hp_ball

end Analyticity

end PaperLib.NormedSpace

/-! ### Finite-Dimensional Real Operator Spectrum Equivalences -/

namespace PaperLib.ContinuousLinearMap

open PaperLib.NormedSpace TauCeti TauCeti.Complexification

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- In any real Banach space `X`, `gelfandRadius T < r` (`0 < r`) holds if and only if every
complex spectral value `μ ∈ spectrum ℂ T.complexify` satisfies `‖μ‖ < r`. -/
theorem gelfandRadius_lt_iff_forall_mem_spectrum_complexify_norm_lt [CompleteSpace X]
    (T : X →L[ℝ] X) {r : ℝ} (hr : 0 < r) :
    gelfandRadius T < r ↔ ∀ μ ∈ spectrum ℂ T.complexify, ‖μ‖ < r := by
  constructor
  · intro hT μ hμ
    exact (_root_.ContinuousLinearMap.norm_le_gelfandRadius_of_mem_spectrum_complexify hμ).trans_lt
      hT
  · intro hspec
    rcases subsingleton_or_nontrivial X with hX | hX
    · have hT0 : T = 0 := Subsingleton.elim T 0
      simpa [hT0] using hr
    · obtain ⟨x₀, y₀, hxy⟩ := exists_pair_ne X
      have hnt_C : Nontrivial (Complexification X) :=
        ⟨⟨ofReal x₀, ofReal y₀, fun h ↦ hxy (by simpa using congrArg Complexification.re h)⟩⟩
      have hnt_op : Nontrivial (Complexification X →L[ℂ] Complexification X) := inferInstance
      obtain ⟨μ, hμ_mem, hμ_eq⟩ := spectrum.exists_nnNorm_eq_spectralRadius T.complexify
      rw [_root_.ContinuousLinearMap.spectralRadius_complexify_eq_gelfandRadius,
        ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_eq_ofReal_iff (NNReal.coe_nonneg _) (gelfandRadius_nonneg T),
        coe_nnNorm] at hμ_eq
      rw [← hμ_eq]
      exact hspec μ hμ_mem

/-- In any finite-dimensional real normed space `X`, `gelfandRadius T < r` (`0 < r`) holds if and
only if every complex eigenvalue `μ` of `T.complexify` satisfies `‖μ‖ < r`. -/
theorem gelfandRadius_lt_iff_forall_hasEigenvalue_complexify_norm_lt [FiniteDimensional ℝ X]
    (T : X →L[ℝ] X) {r : ℝ} (hr : 0 < r) :
    gelfandRadius T < r ↔
      ∀ μ : ℂ, Module.End.HasEigenvalue (T.complexify : Complexification X →ₗ[ℂ] _) μ →
        ‖μ‖ < r := by
  have : FiniteDimensional ℂ (Complexification X) :=
    (TauCeti.Complexification.finiteDimensional_iff X).mpr inferInstance
  rw [gelfandRadius_lt_iff_forall_mem_spectrum_complexify_norm_lt T hr]
  refine forall_congr' fun μ ↦ ?_
  rw [_root_.ContinuousLinearMap.spectrum_eq, ← Module.End.hasEigenvalue_iff_mem_spectrum]

/-- On a real Banach space `X`, if every `μ ∈ spectrum ℂ T.complexify` satisfies
`‖μ‖ < 2 * Real.pi`, then `(invOneSubExpNegDivSelf ℝ T).comp (oneSubExpNegDivSelf ℝ T) = 1`. -/
theorem invOneSubExpNegDivSelf_comp_oneSubExpNegDivSelf_of_spectrum_lt [CompleteSpace X]
    {T : X →L[ℝ] X} (hT : ∀ μ ∈ spectrum ℂ T.complexify, ‖μ‖ < 2 * Real.pi) :
    (invOneSubExpNegDivSelf ℝ T).comp (oneSubExpNegDivSelf ℝ T) = 1 := by
  have hgr : gelfandRadius T < 2 * Real.pi :=
    (gelfandRadius_lt_iff_forall_mem_spectrum_complexify_norm_lt T Real.two_pi_pos).mpr hT
  exact invOneSubExpNegDivSelf_mul_oneSubExpNegDivSelf hgr

/-- On a real Banach space `X`, if every `μ ∈ spectrum ℂ T.complexify` satisfies
`‖μ‖ < 2 * Real.pi`, then `(oneSubExpNegDivSelf ℝ T).comp (invOneSubExpNegDivSelf ℝ T) = 1`. -/
theorem oneSubExpNegDivSelf_comp_invOneSubExpNegDivSelf_of_spectrum_lt [CompleteSpace X]
    {T : X →L[ℝ] X} (hT : ∀ μ ∈ spectrum ℂ T.complexify, ‖μ‖ < 2 * Real.pi) :
    (oneSubExpNegDivSelf ℝ T).comp (invOneSubExpNegDivSelf ℝ T) = 1 := by
  have hgr : gelfandRadius T < 2 * Real.pi :=
    (gelfandRadius_lt_iff_forall_mem_spectrum_complexify_norm_lt T Real.two_pi_pos).mpr hT
  exact oneSubExpNegDivSelf_mul_invOneSubExpNegDivSelf hgr

/-- Finite-dimensional eigenvalue specialization of
`PaperLib.ContinuousLinearMap.invOneSubExpNegDivSelf_comp_oneSubExpNegDivSelf_of_spectrum_lt`. -/
theorem invOneSubExpNegDivSelf_comp_oneSubExpNegDivSelf_of_hasEigenvalue_lt [FiniteDimensional ℝ X]
    {T : X →L[ℝ] X}
    (hT : ∀ μ : ℂ, Module.End.HasEigenvalue (T.complexify : Complexification X →ₗ[ℂ] _) μ →
      ‖μ‖ < 2 * Real.pi) :
    (invOneSubExpNegDivSelf ℝ T).comp (oneSubExpNegDivSelf ℝ T) = 1 := by
  have hgr : gelfandRadius T < 2 * Real.pi :=
    (gelfandRadius_lt_iff_forall_hasEigenvalue_complexify_norm_lt T Real.two_pi_pos).mpr hT
  exact invOneSubExpNegDivSelf_mul_oneSubExpNegDivSelf hgr

/-- Finite-dimensional eigenvalue specialization of
`PaperLib.ContinuousLinearMap.oneSubExpNegDivSelf_comp_invOneSubExpNegDivSelf_of_spectrum_lt`. -/
theorem oneSubExpNegDivSelf_comp_invOneSubExpNegDivSelf_of_hasEigenvalue_lt [FiniteDimensional ℝ X]
    {T : X →L[ℝ] X}
    (hT : ∀ μ : ℂ, Module.End.HasEigenvalue (T.complexify : Complexification X →ₗ[ℂ] _) μ →
      ‖μ‖ < 2 * Real.pi) :
    (oneSubExpNegDivSelf ℝ T).comp (invOneSubExpNegDivSelf ℝ T) = 1 := by
  have hgr : gelfandRadius T < 2 * Real.pi :=
    (gelfandRadius_lt_iff_forall_hasEigenvalue_complexify_norm_lt T Real.two_pi_pos).mpr hT
  exact oneSubExpNegDivSelf_mul_invOneSubExpNegDivSelf hgr

end PaperLib.ContinuousLinearMap

/-! ### Concrete Evaluation and Boundary Sharpness -/

namespace PaperLib.NormedSpace

private lemma pow_eq_zero_of_sq_eq_zero {A : Type*} [MonoidWithZero A] {a : A}
    (ha : a ^ 2 = 0) {n : ℕ} (hn : 2 ≤ n) : a ^ n = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [pow_add, ha, mul_zero]

private lemma gelfandRadius_eq_zero_of_sq_eq_zero {A : Type*} [SeminormedRing A] {a : A}
    (ha : a ^ 2 = 0) : gelfandRadius a = 0 := by
  have h2 := gelfandRadius_pow_of_ne_zero a (by decide : 2 ≠ 0)
  rw [ha, gelfandRadius_zero] at h2
  nlinarith [gelfandRadius_nonneg a]

private lemma oneSubExpNegDivSelf_of_sq_eq_zero {A : Type*} [Ring A] [Algebra ℝ A]
    [TopologicalSpace A] [IsTopologicalRing A] {a : A} (ha : a ^ 2 = 0) :
    oneSubExpNegDivSelf ℝ a = 1 - (1 / 2 : ℝ) • a := by
  rw [oneSubExpNegDivSelf_eq_tsum]
  have hzero : ∀ n : ℕ, n ∉ Finset.range 2 → ((n + 1).factorial⁻¹ : ℝ) • (-a) ^ n = 0 := by
    intro n hn
    have hn2 : 2 ≤ n := by rw [Finset.mem_range] at hn; omega
    rw [neg_pow, pow_eq_zero_of_sq_eq_zero ha hn2, mul_zero, smul_zero]
  rw [tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.cast_one, inv_one, pow_zero, one_smul, zero_add, Nat.factorial_one, pow_one,
    smul_neg]
  rw [← sub_eq_add_neg]
  norm_num

private lemma invOneSubExpNegDivSelf_of_sq_eq_zero {A : Type*} [Ring A] [Algebra ℝ A]
    [TopologicalSpace A] [IsTopologicalRing A] {a : A} (ha : a ^ 2 = 0) :
    invOneSubExpNegDivSelf ℝ a = 1 + (1 / 2 : ℝ) • a := by
  rw [invOneSubExpNegDivSelf_eq_tsum]
  have hzero : ∀ n : ℕ, n ∉ Finset.range 2 →
      ((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : ℝ)) • a ^ n = 0 := by
    intro n hn
    have hn2 : 2 ≤ n := by rw [Finset.mem_range] at hn; omega
    rw [pow_eq_zero_of_sq_eq_zero ha hn2, smul_zero]
  rw [tsum_eq_sum hzero, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [pow_zero, bernoulli_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one,
    Rat.cast_one, one_smul, pow_one, bernoulli_one, Nat.factorial_one]
  norm_num

/-- Concrete scalar evaluation on `ℝ`: `invOneSubExpNegDivSelf ℝ 1 = (1 - Real.exp (-1))⁻¹`. -/
theorem invOneSubExpNegDivSelf_real_one :
    invOneSubExpNegDivSelf ℝ (1 : ℝ) = (1 - Real.exp (-1))⁻¹ := by
  have h1 : ‖(1 : ℝ)‖ < 2 * Real.pi := by
    rw [norm_one]
    linarith [Real.pi_gt_three]
  have hmul : oneSubExpNegDivSelf ℝ (1 : ℝ) = 1 - Real.exp (-1) := by
    have h := mul_oneSubExpNegDivSelf (𝕂 := ℝ) (1 : ℝ)
    rwa [one_mul, ← Real.exp_eq_exp_ℝ] at h
  rw [← ringInverse_oneSubExpNegDivSelf_of_norm_lt h1, hmul, Ring.inverse_eq_inv']

/-- Nilpotent large-norm `2 × 2` matrix sanity check under the $\ell^\infty$ operator norm:
`N = [[0, 8], [0, 0]]` has `gelfandRadius N = 0 < 2 * π < ‖N‖`, yet
`invOneSubExpNegDivSelf ℝ N = 1 + (1 / 2) • N` inverts `oneSubExpNegDivSelf ℝ N`. -/
example :
    open scoped Matrix.Norms.Operator in
    let N : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 8 else 0
    N ^ 2 = 0 ∧ gelfandRadius N = 0 ∧ gelfandRadius N < 2 * Real.pi ∧ 2 * Real.pi < ‖N‖ ∧
      oneSubExpNegDivSelf ℝ N = 1 - (1 / 2 : ℝ) • N ∧
      invOneSubExpNegDivSelf ℝ N = 1 + (1 / 2 : ℝ) • N ∧
      oneSubExpNegDivSelf ℝ N * invOneSubExpNegDivSelf ℝ N = 1 ∧
      invOneSubExpNegDivSelf ℝ N * oneSubExpNegDivSelf ℝ N = 1 := by
  open scoped Matrix.Norms.Operator in
  let N : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j : Fin 2 ↦ if i = 0 ∧ j = 1 then 8 else 0
  have hN2 : N ^ 2 = 0 := by
    ext i j
    rw [sq, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;> simp [N]
  have hgr : gelfandRadius N = 0 := gelfandRadius_eq_zero_of_sq_eq_zero hN2
  have hgr_lt : gelfandRadius N < 2 * Real.pi := by rw [hgr]; exact Real.two_pi_pos
  have hnorm_gt : 2 * Real.pi < ‖N‖ := by
    have h8 : (8 : ℝ) ≤ ‖N‖ := by
      simpa [N] using Matrix.norm_apply_le_linfty_opNorm N 0 1
    linarith [Real.pi_lt_four]
  exact ⟨hN2, hgr, hgr_lt, hnorm_gt, oneSubExpNegDivSelf_of_sq_eq_zero hN2,
    invOneSubExpNegDivSelf_of_sq_eq_zero hN2,
    oneSubExpNegDivSelf_mul_invOneSubExpNegDivSelf hgr_lt,
    invOneSubExpNegDivSelf_mul_oneSubExpNegDivSelf hgr_lt⟩

/-- Boundary degeneracy at $z_0 = 2\pi i \in \mathbb{C}$:
`oneSubExpNegDivSelf ℂ (2 * Real.pi * Complex.I) = 0`. -/
theorem oneSubExpNegDivSelf_two_pi_mul_I_eq_zero :
    oneSubExpNegDivSelf ℂ (2 * Real.pi * Complex.I) = 0 := by
  let z₀ : ℂ := 2 * Real.pi * Complex.I
  have hz₀_ne : z₀ ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr
    Real.pi_ne_zero)) Complex.I_ne_zero
  have hexp : _root_.NormedSpace.exp (-z₀) = 1 := by
    rw [← Complex.exp_eq_exp_ℂ, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  have hmul := mul_oneSubExpNegDivSelf (𝕂 := ℂ) z₀
  rw [hexp, sub_self, mul_eq_zero] at hmul
  exact hmul.resolve_left hz₀_ne

/-- Boundary divergence at $z_0 = 2\pi i \in \mathbb{C}$: the Bernoulli power series defining
`PaperLib.NormedSpace.invOneSubExpNegDivSelf ℂ (2 * Real.pi * Complex.I)` is not summable. -/
theorem not_summable_invOneSubExpNegDivSelf_two_pi_mul_I :
    ¬ Summable (fun n : ℕ ↦
      ((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : ℂ)) •
        (2 * Real.pi * Complex.I) ^ n) := by
  let z₀ : ℂ := 2 * Real.pi * Complex.I
  have hnorm : ‖z₀‖ = 2 * Real.pi := by simp [z₀]
  intro hsum
  -- Step 1: summability forces the even subsequence norms to tend to `0`.
  have htend : Tendsto (fun n : ℕ ↦
      ‖((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : ℂ)) • z₀ ^ n‖) Filter.atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hsum.tendsto_atTop_zero
  have hmono : StrictMono (fun k : ℕ ↦ 2 * (k + 1)) :=
    strictMono_nat_of_lt_succ fun k ↦ by omega
  have htend_even : Tendsto (fun k : ℕ ↦
      ‖((((-1 : ℚ) ^ (2 * (k + 1)) * bernoulli (2 * (k + 1)) /
        (2 * (k + 1)).factorial : ℚ) : ℂ)) • z₀ ^ (2 * (k + 1))‖) Filter.atTop (𝓝 0) :=
    htend.comp hmono.tendsto_atTop
  -- Step 2: Euler's formula for `ζ(2 * (k + 1))` bounds each even term below by `2`.
  have hge_two : ∀ k : ℕ, 2 ≤
      ‖((((-1 : ℚ) ^ (2 * (k + 1)) * bernoulli (2 * (k + 1)) /
        (2 * (k + 1)).factorial : ℚ) : ℂ)) • z₀ ^ (2 * (k + 1))‖ := by
    intro k
    have hzeta := hasSum_zeta_nat (Nat.succ_ne_zero k)
    have h1_le : (1 : ℝ) ≤ ∑' m : ℕ, (1 : ℝ) / (m : ℝ) ^ (2 * (k + 1)) := by
      have hle := hzeta.summable.le_tsum 1 (fun m _ ↦ by positivity)
      simpa using hle
    rw [hzeta.tsum_eq] at h1_le
    have hterm_norm :
        ‖((((-1 : ℚ) ^ (2 * (k + 1)) * bernoulli (2 * (k + 1)) /
          (2 * (k + 1)).factorial : ℚ) : ℂ)) • z₀ ^ (2 * (k + 1))‖ =
        2 * |((-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (2 * (k + 1) - 1) *
          Real.pi ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
          ((2 * (k + 1)).factorial : ℝ))| := by
      have hcast : ((((-1 : ℚ) ^ (2 * (k + 1)) * bernoulli (2 * (k + 1)) /
          (2 * (k + 1)).factorial : ℚ) : ℂ)) =
          ((((bernoulli (2 * (k + 1)) : ℝ) / ((2 * (k + 1)).factorial : ℝ) : ℝ)) : ℂ) := by
        push_cast
        simp [pow_mul]
      rw [smul_eq_mul, norm_mul, hcast, Complex.norm_real, Real.norm_eq_abs, norm_pow, hnorm]
      have h2pow : (2 : ℝ) ^ (2 * (k + 1)) = 2 * (2 : ℝ) ^ (2 * (k + 1) - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel (by omega)]
      rw [mul_pow, h2pow]
      have h1abs : |(-1 : ℝ) ^ (k + 2)| = 1 := by simp [abs_pow]
      rw [abs_div, abs_div, abs_mul, abs_mul, abs_mul, h1abs, one_mul,
        abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ) ^ (2 * (k + 1) - 1)),
        abs_of_nonneg (by positivity : 0 ≤ Real.pi ^ (2 * (k + 1))),
        abs_of_nonneg (by positivity : 0 ≤ ((2 * (k + 1)).factorial : ℝ))]
      ring
    rw [hterm_norm]
    have h1_abs : (1 : ℝ) ≤ |((-1 : ℝ) ^ (k + 2) * (2 : ℝ) ^ (2 * (k + 1) - 1) *
        Real.pi ^ (2 * (k + 1)) * (bernoulli (2 * (k + 1)) : ℝ) /
        ((2 * (k + 1)).factorial : ℝ))| := h1_le.trans (le_abs_self _)
    linarith
  have h2_le_0 : (2 : ℝ) ≤ 0 := ge_of_tendsto htend_even (Filter.Eventually.of_forall hge_two)
  norm_num at h2_le_0

/-- Combined boundary sharpness check at $z_0 = 2\pi i \in \mathbb{C}$. -/
example :
    let z₀ : ℂ := 2 * Real.pi * Complex.I
    gelfandRadius z₀ = 2 * Real.pi ∧ ‖z₀‖ = 2 * Real.pi ∧
      oneSubExpNegDivSelf ℂ z₀ = 0 ∧ ¬ IsUnit (oneSubExpNegDivSelf ℂ z₀) ∧
      ¬ Summable (fun n : ℕ ↦
        ((((-1 : ℚ) ^ n * bernoulli n / n.factorial : ℚ) : ℂ)) • z₀ ^ n) := by
  intro z₀
  have hnorm : ‖z₀‖ = 2 * Real.pi := by simp [z₀]
  have hgr : gelfandRadius z₀ = 2 * Real.pi := by
    refine tendsto_nhds_unique (tendsto_gelfandRadius z₀) (tendsto_const_nhds.congr' ?_)
    filter_upwards [Filter.eventually_ne_atTop 0] with n hn
    rw [norm_pow, hnorm, ← Real.rpow_natCast, ← Real.rpow_mul Real.two_pi_pos.le,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn), Real.rpow_one]
  have hzero : oneSubExpNegDivSelf ℂ z₀ = 0 := oneSubExpNegDivSelf_two_pi_mul_I_eq_zero
  have hnot_unit : ¬ IsUnit (oneSubExpNegDivSelf ℂ z₀) := by rw [hzero]; exact not_isUnit_zero
  exact ⟨hgr, hnorm, hzero, hnot_unit, not_summable_invOneSubExpNegDivSelf_two_pi_mul_I⟩

end PaperLib.NormedSpace

namespace PaperLib.ContinuousLinearMap

open PaperLib.NormedSpace TauCeti

/-- Concrete finite-dimensional real-operator sanity check on `Fin 2 → ℝ`: the nilpotent shear
`T(x₀, x₁) = (8 x₁, 0)` has `gelfandRadius T = 0 < 2 * π < ‖T‖` and `invOneSubExpNegDivSelf ℝ T`
inverts `oneSubExpNegDivSelf ℝ T`. -/
example :
    let T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ ![8 * v 1, 0]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
          map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp; ring }
    T ^ 2 = 0 ∧ gelfandRadius T = 0 ∧ 2 * Real.pi < ‖T‖ ∧
      (∀ μ : ℂ, Module.End.HasEigenvalue
        (T.complexify : TauCeti.Complexification (Fin 2 → ℝ) →ₗ[ℂ] _) μ → μ = 0) ∧
      invOneSubExpNegDivSelf ℝ T = 1 + (1 / 2 : ℝ) • T ∧
      (invOneSubExpNegDivSelf ℝ T).comp (oneSubExpNegDivSelf ℝ T) = 1 := by
  let T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ ![8 * v 1, 0]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp; ring
        map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp; ring }
  have hT2 : T ^ 2 = 0 := by
    ext v i; rw [sq, mul_apply_eq_comp]; fin_cases i <;> simp [T]
  have hgr : gelfandRadius T = 0 := gelfandRadius_eq_zero_of_sq_eq_zero hT2
  have hnorm_gt : 2 * Real.pi < ‖T‖ := by
    let v : Fin 2 → ℝ := ![0, 1]
    have hv : ‖v‖ = 1 := by rw [Pi.norm_def]; norm_num [v, Fin.univ_succ]
    have hTv : ‖T v‖ = 8 := by rw [Pi.norm_def]; norm_num [T, v, Fin.univ_succ]
    have h8 : (8 : ℝ) ≤ ‖T‖ := by simpa [hv, hTv] using T.le_opNorm v
    linarith [Real.pi_lt_four]
  have heig : ∀ μ : ℂ, Module.End.HasEigenvalue
      (T.complexify : TauCeti.Complexification (Fin 2 → ℝ) →ₗ[ℂ] _) μ → μ = 0 := by
    intro μ hμ
    have hle : ‖μ‖ ≤ gelfandRadius T := by
      obtain ⟨z, hz⟩ := hμ.exists_hasEigenvector
      exact _root_.ContinuousLinearMap.norm_le_gelfandRadius_of_eigenvalue_complexify hz.2
        (by simpa using hz.1)
    rw [hgr, norm_le_zero_iff] at hle
    exact hle
  refine ⟨hT2, hgr, hnorm_gt, heig, invOneSubExpNegDivSelf_of_sq_eq_zero hT2,
    invOneSubExpNegDivSelf_comp_oneSubExpNegDivSelf_of_hasEigenvalue_lt fun μ hμ ↦ ?_⟩
  rw [heig μ hμ, norm_zero]
  exact Real.two_pi_pos

end PaperLib.ContinuousLinearMap
