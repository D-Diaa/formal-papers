module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaPartialFraction
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RiemannHeightCert
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LSeries.RiemannXi.HardyZeros
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Simple Zeros of the Riemann Zeta Function and Gamma-Weighted Derivative Series

This module formalizes `RiemannZeta.IsNontrivialZero` for nontrivial zeros of $\zeta(s)$ in the
open critical strip $0 < \mathrm{Re}(s) < 1$, proves the closed-form derivative formula and
unconditional simplicity of every trivial zero $s = -2m$ ($m \ge 1$), and defines the canonical
open-conjecture predicates `RiemannZeta.SimpleZerosConjecture` and
`RiemannZeta.GammaOverZetaDerivSummableConjecture` with their unconditional equivalences and
sub-exponential derivative-bound sufficiency theorems (E. C. Titchmarsh, *The Theory of the
Riemann Zeta-Function*, 2nd ed., rev. D. R. Heath-Brown, Oxford Univ. Press, 1986, §§2.12, 9.4,
14.27–14.29; H. L. Montgomery, *Proc. Sympos. Pure Math.* 24, 1973, 181–193; S. M. Gonek,
*Mathematika* 36, 1989, 71–88). Every theorem is proved under standard Lean axioms.

## Main declarations

- `RiemannZeta.IsNontrivialZero`, `RiemannZeta.isNontrivialZero_iff_ne_trivial`,
  `RiemannZeta.isNontrivialZero_iff_mem_zetaZeroSupport`, `RiemannZeta.IsNontrivialZero.conj`,
  `RiemannZeta.IsNontrivialZero.one_sub`, `RiemannZeta.IsNontrivialZero.im_ne_zero`,
  `RiemannZeta.IsNontrivialZero.twenty_seven_halves_lt_abs_im`,
  `RiemannZeta.exists_isNontrivialZero`, `RiemannZeta.finite_isNontrivialZero_abs_im_le`,
  `RiemannZeta.riemannHypothesis_iff_isNontrivialZero`.
- `RiemannZeta.deriv_riemannZeta_neg_two_mul_nat`,
  `RiemannZeta.deriv_riemannZeta_neg_two_mul_nat_ne_zero`,
  `RiemannZeta.deriv_riemannZeta_neg_two_mul_nat_add_one`,
  `RiemannZeta.deriv_riemannZeta_neg_two_mul_nat_add_one_ne_zero`.
- `RiemannZeta.SimpleZerosConjecture`, `RiemannZeta.simpleZerosConjecture_iff_forall_ne_one`,
  `RiemannZeta.simpleZerosConjecture_iff_im_pos`,
  `RiemannZeta.GammaOverZetaDerivSummableConjecture`,
  `RiemannZeta.gammaOverZetaDerivSummableConjecture_iff_complex`,
  `RiemannZeta.gammaOverZetaDerivSummableConjecture_of_exp_bound`,
  `RiemannZeta.simpleZerosConjecture_of_exp_lower_bound`,
  `RiemannZeta.gammaOverZetaDerivSummableConjecture_of_exp_lower_bound`.
-/

public section

open Complex Filter Set
open scoped ComplexConjugate Topology

namespace RiemannZeta

/-! ### 1. Nontrivial Zeros of the Riemann Zeta Function -/

/-- A complex number $\rho$ is a **nontrivial zero** of the Riemann zeta function $\zeta(s)$ if
$\zeta(\rho) = 0$ and $\rho$ lies in the open critical strip $0 < \mathrm{Re}(\rho) < 1$. -/
def IsNontrivialZero (ρ : ℂ) : Prop :=
  riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1

/-- Definitional equality for `RiemannZeta.IsNontrivialZero`. -/
lemma isNontrivialZero_def (ρ : ℂ) :
    IsNontrivialZero ρ = (riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1) := propext Iff.rfl

/-- Unfolding characterization of `RiemannZeta.IsNontrivialZero`. -/
@[simp, grind =]
theorem isNontrivialZero_iff (ρ : ℂ) :
    IsNontrivialZero ρ ↔ riemannZeta ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 := Iff.rfl

/-- Eliminator extracting $\zeta(\rho) = 0$ from `IsNontrivialZero ρ`. -/
theorem IsNontrivialZero.riemannZeta_eq_zero {ρ : ℂ} (h : IsNontrivialZero ρ) :
    riemannZeta ρ = 0 := h.1

/-- Eliminator extracting $0 < \mathrm{Re}(\rho)$ from `IsNontrivialZero ρ`. -/
theorem IsNontrivialZero.re_pos {ρ : ℂ} (h : IsNontrivialZero ρ) : 0 < ρ.re := h.2.1

/-- Eliminator extracting $\mathrm{Re}(\rho) < 1$ from `IsNontrivialZero ρ`. -/
theorem IsNontrivialZero.re_lt_one {ρ : ℂ} (h : IsNontrivialZero ρ) : ρ.re < 1 := h.2.2

/-- Every nontrivial zero $\rho$ of $\zeta(s)$ satisfies $\rho \neq 1$. -/
theorem IsNontrivialZero.ne_one {ρ : ℂ} (h : IsNontrivialZero ρ) : ρ ≠ 1 := by
  intro h1; have hlt := h.re_lt_one; simp [h1] at hlt

/-- Every nontrivial zero $\rho$ of $\zeta(s)$ satisfies $\rho \neq 0$. -/
theorem IsNontrivialZero.ne_zero {ρ : ℂ} (h : IsNontrivialZero ρ) : ρ ≠ 0 := by
  intro h0; have hpos := h.re_pos; simp [h0] at hpos

/-- Equivalence with Mathlib's nontrivial-zero conditions: $\rho$ lies in $0 < \mathrm{Re}(\rho) <
1$ with $\zeta(\rho) = 0$ iff $\zeta(\rho) = 0$, $\rho \neq -2(n + 1)$ for all $n \in \mathbb{N}$,
and $\rho \neq 1$. -/
theorem isNontrivialZero_iff_ne_trivial (ρ : ℂ) :
    IsNontrivialZero ρ ↔
      riemannZeta ρ = 0 ∧ (∀ n : ℕ, ρ ≠ -2 * ((n : ℂ) + 1)) ∧ ρ ≠ 1 := by
  refine ⟨fun h ↦ ⟨h.riemannZeta_eq_zero, fun n hn ↦ ?_, h.ne_one⟩, fun ⟨hζ, htriv, _⟩ ↦ ?_⟩
  · have hpos := h.re_pos
    rw [hn] at hpos
    simp only [neg_mul, neg_re, mul_re, re_ofNat, add_re, natCast_re, one_re, im_ofNat, add_im,
      natCast_im, one_im, add_zero, mul_zero, sub_zero] at hpos
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · refine ⟨hζ, ?_, ?_⟩
    · by_contra hle
      obtain ⟨n, hn⟩ := (riemannZeta_eq_zero_iff_of_re_nonpos (not_lt.mp hle)).mp hζ
      exact htriv n hn
    · by_contra hge
      exact riemannZeta_ne_zero_of_one_le_re (not_lt.mp hge) hζ

private lemma zetaEntireCompletion_eq_zero_iff_isNontrivialZero (ρ : ℂ) :
    TauCeti.LFunctions.zetaEntireCompletion ρ = 0 ↔ IsNontrivialZero ρ := by
  refine ⟨fun hcomp ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨h0, h1⟩ :=
      Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero hcomp
    have hs0 : ρ ≠ 0 := fun hρ ↦ by simp [hρ] at h0
    have hs1 : ρ ≠ 1 := fun hρ ↦ by simp [hρ] at h1
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1] at hcomp
    have hcrz : completedRiemannZeta ρ = 0 :=
      (mul_eq_zero.mp hcomp).resolve_left (mul_ne_zero hs0 (sub_ne_zero.mpr hs1))
    exact ⟨by rw [riemannZeta_def_of_ne_zero hs0, hcrz, zero_div], h0, h1⟩
  · rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul h.ne_zero h.ne_one]
    have hζ := h.riemannZeta_eq_zero
    rw [riemannZeta_def_of_ne_zero h.ne_zero] at hζ
    have hcrz : completedRiemannZeta ρ = 0 :=
      (div_eq_zero_iff.mp hζ).resolve_right (Complex.Gammaℝ_ne_zero_of_re_pos h.re_pos)
    simp [hcrz]

/-- Bridge between `IsNontrivialZero` and `Nat.ExplicitPrimeAbundancy.zetaZeroSupport`. -/
theorem isNontrivialZero_iff_mem_zetaZeroSupport (ρ : ℂ) :
    IsNontrivialZero ρ ↔ ρ ∈ Nat.ExplicitPrimeAbundancy.zetaZeroSupport := by
  rw [Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff,
    zetaEntireCompletion_eq_zero_iff_isNontrivialZero]

/-- Complex conjugation preserves nontrivial zeros of $\zeta(s)$. -/
theorem IsNontrivialZero.conj {ρ : ℂ} (h : IsNontrivialZero ρ) :
    IsNontrivialZero (starRingEnd ℂ ρ) := by
  refine ⟨?_, by simpa using h.re_pos, by simpa using h.re_lt_one⟩
  rw [riemannZeta_conj, h.riemannZeta_eq_zero, map_zero]

/-- Conjugation invariance of `IsNontrivialZero`. -/
theorem isNontrivialZero_conj_iff (ρ : ℂ) :
    IsNontrivialZero (starRingEnd ℂ ρ) ↔ IsNontrivialZero ρ :=
  ⟨fun h ↦ by simpa using h.conj, IsNontrivialZero.conj⟩

/-- Functional-equation symmetry: if $\rho$ is a nontrivial zero of $\zeta(s)$, then so is
$1 - \rho$. -/
theorem IsNontrivialZero.one_sub {ρ : ℂ} (h : IsNontrivialZero ρ) : IsNontrivialZero (1 - ρ) :=
  ⟨(riemannZeta_one_sub_eq_zero_iff h.re_pos h.re_lt_one).mpr h.riemannZeta_eq_zero,
    by simp [h.re_lt_one], by simp [h.re_pos]⟩

/-- Reflection invariance of `IsNontrivialZero` under $\rho \mapsto 1 - \rho$. -/
theorem isNontrivialZero_one_sub_iff (ρ : ℂ) :
    IsNontrivialZero (1 - ρ) ↔ IsNontrivialZero ρ :=
  ⟨fun h ↦ by simpa using h.one_sub, IsNontrivialZero.one_sub⟩

/-- Every nontrivial zero of $\zeta(s)$ has nonzero imaginary part. -/
theorem IsNontrivialZero.im_ne_zero {ρ : ℂ} (h : IsNontrivialZero ρ) : ρ.im ≠ 0 :=
  Nat.ExplicitPrimeAbundancy.im_ne_zero_of_zetaEntireCompletion_eq_zero
    ((zetaEntireCompletion_eq_zero_iff_isNontrivialZero ρ).mpr h)

/-- Every nontrivial zero $\rho$ of $\zeta(s)$ satisfies $|\mathrm{Im}(\rho)| > 27 / 2$. -/
theorem IsNontrivialZero.twenty_seven_halves_lt_abs_im {ρ : ℂ} (h : IsNontrivialZero ρ) :
    (27 / 2 : ℝ) < |ρ.im| :=
  Nat.ExplicitPrimeAbundancy.abs_im_gt_of_zetaZeroSupport
    ⟨ρ, (isNontrivialZero_iff_mem_zetaZeroSupport ρ).mp h⟩

/-- Every nontrivial zero $\rho$ of $\zeta(s)$ satisfies $1 < |\mathrm{Im}(\rho)|$. -/
theorem IsNontrivialZero.one_lt_abs_im {ρ : ℂ} (h : IsNontrivialZero ρ) : 1 < |ρ.im| :=
  lt_trans (by norm_num : (1 : ℝ) < 27 / 2) h.twenty_seven_halves_lt_abs_im

/-- Existence of a nontrivial zero of $\zeta(s)$ (witnessed on the critical line by Hardy's
theorem). -/
theorem exists_isNontrivialZero : ∃ ρ : ℂ, IsNontrivialZero ρ :=
  ⟨riemannZetaCriticalLineZero 0, riemannZeta_criticalLineZero_eq_zero 0,
    by rw [riemannZetaCriticalLineZero_re]; norm_num,
    by rw [riemannZetaCriticalLineZero_re]; norm_num⟩

/-- For every height bound $T \in \mathbb{R}$, only finitely many nontrivial zeros $\rho$ of
$\zeta(s)$ satisfy $|\mathrm{Im}(\rho)| \le T$. -/
theorem finite_isNontrivialZero_abs_im_le (T : ℝ) :
    {ρ : ℂ | IsNontrivialZero ρ ∧ |ρ.im| ≤ T}.Finite := by
  refine ((Nat.ExplicitPrimeAbundancy.zetaZeroFinsetAbs T).finite_toSet.image
    (Subtype.val : Nat.ExplicitPrimeAbundancy.zetaZeroSupport → ℂ)).subset ?_
  rintro ρ ⟨hρ, him⟩
  exact ⟨⟨ρ, (isNontrivialZero_iff_mem_zetaZeroSupport ρ).mp hρ⟩,
    Nat.ExplicitPrimeAbundancy.mem_zetaZeroFinsetAbs_iff.mpr him, rfl⟩

/-- The set of all nontrivial zeros of $\zeta(s)$ is countable. -/
theorem countable_setOf_isNontrivialZero : {ρ : ℂ | IsNontrivialZero ρ}.Countable := by
  have heq : {ρ : ℂ | IsNontrivialZero ρ} = Nat.ExplicitPrimeAbundancy.zetaZeroSupport :=
    Set.ext isNontrivialZero_iff_mem_zetaZeroSupport
  exact heq ▸ Nat.ExplicitPrimeAbundancy.countable_zetaZeroSupport

/-- Mathlib's `RiemannHypothesis` holds if and only if every nontrivial zero $\rho$ of $\zeta(s)$
has real part $\mathrm{Re}(\rho) = 1 / 2$. -/
theorem riemannHypothesis_iff_isNontrivialZero :
    RiemannHypothesis ↔ ∀ ρ : ℂ, IsNontrivialZero ρ → ρ.re = 1 / 2 := by
  rw [riemannHypothesis_iff_strip]
  exact ⟨fun h ρ hρ ↦ h ρ hρ.re_pos hρ.re_lt_one hρ.riemannZeta_eq_zero,
    fun h ρ h0 h1 hζ ↦ h ρ ⟨hζ, h0, h1⟩⟩

/-! ### 2. Unconditional Derivative Formula and Simplicity at Trivial Zeros -/

private lemma hasDerivAt_sin_pi_mul_div_two_neg_two_mul (m : ℕ) :
    HasDerivAt (fun z : ℂ ↦ Complex.sin ((Real.pi : ℂ) * z / 2))
      ((-1 : ℂ) ^ m * ((Real.pi : ℂ) / 2)) (-2 * (m : ℂ)) := by
  have hlin : HasDerivAt (fun z : ℂ ↦ (Real.pi : ℂ) * z / 2)
      ((Real.pi : ℂ) / 2) (-2 * (m : ℂ)) := by
    simpa only [mul_one] using
      (((hasDerivAt_id' (-2 * (m : ℂ))).const_mul (Real.pi : ℂ)).div_const (2 : ℂ))
  have hcomp := (Complex.hasDerivAt_sin ((Real.pi : ℂ) * (-2 * (m : ℂ)) / 2)).comp
    (-2 * (m : ℂ)) hlin
  have harg : (Real.pi : ℂ) * (-2 * (m : ℂ)) / 2 = -((m : ℂ) * Real.pi) := by ring
  have hcos : Complex.cos (-((m : ℂ) * Real.pi)) = (-1 : ℂ) ^ m := by
    rw [Complex.cos_neg]; exact_mod_cast Real.cos_nat_mul_pi m
  rwa [harg, hcos] at hcomp

/-- Closed-form derivative of $\zeta(s)$ at the trivial zeros $s = -2m$ ($m \ge 1$):
$\zeta'(-2m) = (-1)^m (2m)!\,\zeta(2m + 1) / (2\,(2\pi)^{2m})$ (Titchmarsh 1986, §2.12). -/
theorem deriv_riemannZeta_neg_two_mul_nat {m : ℕ} (hm : 1 ≤ m) :
    deriv riemannZeta (-2 * (m : ℂ)) =
      (-1 : ℂ) ^ m * ((2 * m).factorial : ℂ) * riemannZeta (2 * (m : ℂ) + 1) /
        (2 * (2 * (Real.pi : ℂ)) ^ (2 * m)) := by
  set z₀ : ℂ := -2 * (m : ℂ)
  let F : ℂ → ℂ := fun z ↦
    2 * (2 * (Real.pi : ℂ)) ^ (-(1 - z)) * Complex.Gamma (1 - z) * riemannZeta (1 - z)
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have : NeZero (2 * (Real.pi : ℂ)) := ⟨mul_ne_zero two_ne_zero hpi_ne⟩
  have h1z₀_re : (1 - z₀).re = 1 + 2 * (m : ℝ) := by simp [z₀]
  have hF_diff : DifferentiableAt ℂ F z₀ := by
    have hpow : DifferentiableAt ℂ (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-(1 - z))) z₀ :=
      (differentiableAt_const_cpow_of_neZero (2 * (Real.pi : ℂ)) (-(1 - z₀))).comp z₀
        (by fun_prop)
    have hgam : DifferentiableAt ℂ (fun z : ℂ ↦ Complex.Gamma (1 - z)) z₀ := by
      refine (Complex.differentiableAt_Gamma (1 - z₀) fun n hn ↦ ?_).comp z₀ (by fun_prop)
      have hre := congrArg Complex.re hn
      simp only [h1z₀_re, neg_re, natCast_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    have hzeta : DifferentiableAt ℂ (fun z : ℂ ↦ riemannZeta (1 - z)) z₀ := by
      refine (differentiableAt_riemannZeta (s := 1 - z₀) fun h1 ↦ ?_).comp z₀ (by fun_prop)
      have hre := congrArg Complex.re h1; rw [h1z₀_re, one_re] at hre; linarith
    exact (((differentiableAt_const (2 : ℂ)).mul hpow).mul hgam).mul hzeta
  have hg0 : Complex.sin ((Real.pi : ℂ) * z₀ / 2) = 0 := by
    dsimp only [z₀]
    rw [show (Real.pi : ℂ) * (-2 * (m : ℂ)) / 2 = -((m : ℂ) * Real.pi) by ring, Complex.sin_neg]
    have hsin : Complex.sin ((m : ℂ) * Real.pi) = 0 := by exact_mod_cast Real.sin_nat_mul_pi m
    simp [hsin]
  have heq : riemannZeta =ᶠ[𝓝 z₀] fun z ↦ F z * Complex.sin ((Real.pi : ℂ) * z / 2) := by
    have hz₀_mem : z₀ ∈ {z : ℂ | z.re < -1} := by
      change (-2 * (m : ℂ)).re < -1
      simp only [neg_mul, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
        sub_zero]; linarith
    filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds hz₀_mem] with z hz
    change z.re < -1 at hz
    have h1z_n : ∀ n : ℕ, 1 - z ≠ -(n : ℂ) := fun n hn ↦ by
      have hre := congrArg Complex.re hn
      simp only [sub_re, one_re, neg_re, natCast_re] at hre; linarith [Nat.cast_nonneg (α := ℝ) n]
    have h1z_1 : 1 - z ≠ 1 := fun h1 ↦ by
      have hre := congrArg Complex.re h1; simp only [sub_re, one_re] at hre; linarith
    have hfe := riemannZeta_one_sub (s := 1 - z) h1z_n h1z_1
    rw [sub_sub_cancel, show (Real.pi : ℂ) * (1 - z) / 2 =
      (Real.pi : ℂ) / 2 - (Real.pi : ℂ) * z / 2 by ring, Complex.cos_pi_div_two_sub] at hfe
    rw [hfe]; dsimp only [F]; ring
  have hderiv : HasDerivAt riemannZeta (F z₀ * ((-1 : ℂ) ^ m * ((Real.pi : ℂ) / 2))) z₀ := by
    have hmul := hF_diff.hasDerivAt.mul (hasDerivAt_sin_pi_mul_div_two_neg_two_mul m)
    rw [hg0, mul_zero, zero_add] at hmul; exact hmul.congr_of_eventuallyEq heq
  rw [hderiv.deriv]
  have h1z₀_eq : 1 - z₀ = 2 * (m : ℂ) + 1 := by dsimp only [z₀]; ring
  have hgam_val : Complex.Gamma (1 - z₀) = ((2 * m).factorial : ℂ) := by
    rw [h1z₀_eq, show (2 : ℂ) * (m : ℂ) + 1 = ((2 * m : ℕ) : ℂ) + 1 by push_cast; ring]
    exact Complex.Gamma_nat_eq_factorial (2 * m)
  have hpow_val : (2 * (Real.pi : ℂ)) ^ (-(1 - z₀)) = ((2 * (Real.pi : ℂ)) ^ (2 * m + 1))⁻¹ := by
    rw [h1z₀_eq, show (2 : ℂ) * (m : ℂ) + 1 = ((2 * m + 1 : ℕ) : ℂ) by push_cast; ring,
      Complex.cpow_neg, Complex.cpow_natCast]
  dsimp only [F]; rw [hpow_val, hgam_val, h1z₀_eq, pow_succ]; field_simp [hpi_ne]

/-- Every trivial zero $s = -2m$ ($m \ge 1$) of $\zeta(s)$ is unconditionally simple:
$\zeta'(-2m) \neq 0$. -/
theorem deriv_riemannZeta_neg_two_mul_nat_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    deriv riemannZeta (-2 * (m : ℂ)) ≠ 0 := by
  rw [deriv_riemannZeta_neg_two_mul_nat hm]
  have hm_real : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hzeta_ne : riemannZeta (2 * (m : ℂ) + 1) ≠ 0 := by
    apply riemannZeta_ne_zero_of_one_lt_re
    simp only [add_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero,
      one_re]; linarith
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hfact_ne : ((2 * m).factorial : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * m))
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (pow_ne_zero m (by norm_num)) hfact_ne) hzeta_ne)
    (mul_ne_zero two_ne_zero (pow_ne_zero (2 * m) (mul_ne_zero two_ne_zero hpi_ne)))

/-- Closed-form derivative of $\zeta(s)$ at $-2(n + 1)$ for $n \in \mathbb{N}$. -/
theorem deriv_riemannZeta_neg_two_mul_nat_add_one (n : ℕ) :
    deriv riemannZeta (-2 * ((n : ℂ) + 1)) =
      (-1 : ℂ) ^ (n + 1) * ((2 * (n + 1)).factorial : ℂ) *
        riemannZeta (2 * ((n : ℂ) + 1) + 1) /
          (2 * (2 * (Real.pi : ℂ)) ^ (2 * (n + 1))) := by
  simpa [Nat.cast_add, Nat.cast_one] using
    deriv_riemannZeta_neg_two_mul_nat (m := n + 1) (Nat.succ_le_succ (Nat.zero_le n))

/-- Nonvanishing of $\zeta'(-2(n + 1))$ for every $n \in \mathbb{N}$. -/
theorem deriv_riemannZeta_neg_two_mul_nat_add_one_ne_zero (n : ℕ) :
    deriv riemannZeta (-2 * ((n : ℂ) + 1)) ≠ 0 := by
  simpa [Nat.cast_add, Nat.cast_one] using
    deriv_riemannZeta_neg_two_mul_nat_ne_zero (m := n + 1) (Nat.succ_le_succ (Nat.zero_le n))

/-! ### 3. Canonical Open Conjectures on Simple Zeros and Gamma-Weighted Zeta-Derivative Sums -/

/-- The **Simple Zeros Conjecture** (Montgomery 1973; Titchmarsh 1986, §§14.27–14.29): every
nontrivial zero $\rho$ of the Riemann zeta function $\zeta(s)$ is simple, i.e.,
$\zeta'(\rho) \neq 0$. -/
def SimpleZerosConjecture : Prop :=
  ∀ ρ : ℂ, IsNontrivialZero ρ → deriv riemannZeta ρ ≠ 0

/-- Definitional equality for `RiemannZeta.SimpleZerosConjecture`. -/
lemma simpleZerosConjecture_def :
    SimpleZerosConjecture = (∀ ρ : ℂ, IsNontrivialZero ρ → deriv riemannZeta ρ ≠ 0) :=
  propext Iff.rfl

/-- Unfolding characterization of `RiemannZeta.SimpleZerosConjecture`. -/
@[simp, grind =]
theorem simpleZerosConjecture_iff :
    SimpleZerosConjecture ↔ ∀ ρ : ℂ, IsNontrivialZero ρ → deriv riemannZeta ρ ≠ 0 := Iff.rfl

/-- Eliminator for `SimpleZerosConjecture` at a nontrivial zero $\rho$. -/
theorem SimpleZerosConjecture.deriv_ne_zero (h : SimpleZerosConjecture) {ρ : ℂ}
    (hρ : IsNontrivialZero ρ) : deriv riemannZeta ρ ≠ 0 := h ρ hρ

/-- Because every trivial zero $s = -2(n + 1)$ of $\zeta(s)$ is unconditionally simple,
`SimpleZerosConjecture` is equivalent to $\zeta'(s) \neq 0$ for *every* zero
$s \in \mathbb{C} \setminus \{1\}$ of $\zeta(s)$. -/
theorem simpleZerosConjecture_iff_forall_ne_one :
    SimpleZerosConjecture ↔ ∀ s : ℂ, s ≠ 1 → riemannZeta s = 0 → deriv riemannZeta s ≠ 0 := by
  refine ⟨fun h s hs1 hζ ↦ ?_, fun h ρ hρ ↦ h ρ hρ.ne_one hρ.riemannZeta_eq_zero⟩
  by_cases htriv : ∃ n : ℕ, s = -2 * ((n : ℂ) + 1)
  · rcases htriv with ⟨n, rfl⟩
    exact deriv_riemannZeta_neg_two_mul_nat_add_one_ne_zero n
  · push Not at htriv
    exact h s ((isNontrivialZero_iff_ne_trivial s).mpr ⟨hζ, htriv, hs1⟩)

/-- Eliminator for `SimpleZerosConjecture` at an arbitrary zero $s \neq 1$ of $\zeta(s)$. -/
theorem SimpleZerosConjecture.deriv_ne_zero_of_ne_one (h : SimpleZerosConjecture) {s : ℂ}
    (hs : s ≠ 1) (hζ : riemannZeta s = 0) : deriv riemannZeta s ≠ 0 :=
  simpleZerosConjecture_iff_forall_ne_one.mp h s hs hζ

private lemma deriv_riemannZeta_conj_eq (s : ℂ) :
    deriv riemannZeta (starRingEnd ℂ s) = starRingEnd ℂ (deriv riemannZeta s) := by
  have hcomp : conj ∘ riemannZeta ∘ conj = riemannZeta :=
    funext fun z ↦ by simp [riemannZeta_conj]
  simpa [hcomp] using congrArg (fun f : ℂ → ℂ ↦ f (conj s)) (deriv_conj_conj (f := riemannZeta))

/-- By Schwarz reflection $\zeta'(\overline{\rho}) = \overline{\zeta'(\rho)}$ and nonvanishing on
the real axis, `SimpleZerosConjecture` is equivalent to $\zeta'(\rho) \neq 0$ for every nontrivial
zero $\rho$ in the upper half-plane $\mathrm{Im}(\rho) > 0$. -/
theorem simpleZerosConjecture_iff_im_pos :
    SimpleZerosConjecture ↔
      ∀ ρ : ℂ, IsNontrivialZero ρ → 0 < ρ.im → deriv riemannZeta ρ ≠ 0 := by
  refine ⟨fun h ρ hρ _ ↦ h ρ hρ, fun h ρ hρ ↦ ?_⟩
  rcases lt_or_gt_of_ne hρ.im_ne_zero with hneg | hpos
  · have hne := h (conj ρ) hρ.conj (by simp [hneg])
    rwa [deriv_riemannZeta_conj_eq, map_ne_zero] at hne
  · exact h ρ hρ hpos

/-- The **Gamma-over-zeta-derivative summability conjecture** (Titchmarsh 1986, §§9.4, 14.29;
Gonek 1989): every nontrivial zero $\rho$ of $\zeta(s)$ is simple ($\zeta'(\rho) \neq 0$) and the
series $\sum_{\rho} \|\Gamma(\rho)\| / \|\zeta'(\rho)\|$ converges. Including
`SimpleZerosConjecture` prevents Lean's real division totalization `a / 0 = 0` from making the sum
vacuously convergent at zeros of multiplicity $\ge 2$. -/
def GammaOverZetaDerivSummableConjecture : Prop :=
  SimpleZerosConjecture ∧
    Summable (fun ρ : {ρ : ℂ // IsNontrivialZero ρ} ↦
      ‖Complex.Gamma ρ.1‖ / ‖deriv riemannZeta ρ.1‖)

/-- Definitional equality for `RiemannZeta.GammaOverZetaDerivSummableConjecture`. -/
lemma gammaOverZetaDerivSummableConjecture_def :
    GammaOverZetaDerivSummableConjecture =
      (SimpleZerosConjecture ∧
        Summable (fun ρ : {ρ : ℂ // IsNontrivialZero ρ} ↦
          ‖Complex.Gamma ρ.1‖ / ‖deriv riemannZeta ρ.1‖)) := propext Iff.rfl

/-- Unfolding characterization of `RiemannZeta.GammaOverZetaDerivSummableConjecture`. -/
@[simp, grind =]
theorem gammaOverZetaDerivSummableConjecture_iff :
    GammaOverZetaDerivSummableConjecture ↔
      SimpleZerosConjecture ∧
        Summable (fun ρ : {ρ : ℂ // IsNontrivialZero ρ} ↦
          ‖Complex.Gamma ρ.1‖ / ‖deriv riemannZeta ρ.1‖) := Iff.rfl

/-- Eliminator extracting `SimpleZerosConjecture` from `GammaOverZetaDerivSummableConjecture`. -/
theorem GammaOverZetaDerivSummableConjecture.simpleZerosConjecture
    (h : GammaOverZetaDerivSummableConjecture) : SimpleZerosConjecture := h.1

/-- Eliminator extracting `Summable` from `GammaOverZetaDerivSummableConjecture`. -/
theorem GammaOverZetaDerivSummableConjecture.summable
    (h : GammaOverZetaDerivSummableConjecture) :
    Summable (fun ρ : {ρ : ℂ // IsNontrivialZero ρ} ↦
      ‖Complex.Gamma ρ.1‖ / ‖deriv riemannZeta ρ.1‖) := h.2

/-- Equivalence between `GammaOverZetaDerivSummableConjecture` and simplicity together with
unconditional summability of the complex family $\rho \mapsto \Gamma(\rho) / \zeta'(\rho)$ in
$\mathbb{C}$. -/
theorem gammaOverZetaDerivSummableConjecture_iff_complex :
    GammaOverZetaDerivSummableConjecture ↔
      SimpleZerosConjecture ∧
        Summable (fun ρ : {ρ : ℂ // IsNontrivialZero ρ} ↦
          Complex.Gamma ρ.1 / deriv riemannZeta ρ.1) := by
  rw [gammaOverZetaDerivSummableConjecture_iff,
    ← summable_norm_iff (f := fun ρ : {ρ : ℂ // IsNontrivialZero ρ} ↦
      Complex.Gamma ρ.1 / deriv riemannZeta ρ.1)]
  simp only [norm_div]

/-- Eliminator yielding complex summability of $\rho \mapsto \Gamma(\rho) / \zeta'(\rho)$. -/
theorem GammaOverZetaDerivSummableConjecture.summable_complex
    (h : GammaOverZetaDerivSummableConjecture) :
    Summable (fun ρ : {ρ : ℂ // IsNontrivialZero ρ} ↦
      Complex.Gamma ρ.1 / deriv riemannZeta ρ.1) :=
  (gammaOverZetaDerivSummableConjecture_iff_complex.mp h).2

private lemma summable_inv_norm_sq_isNontrivialZero :
    Summable (fun ρ : {ρ : ℂ // IsNontrivialZero ρ} ↦ 1 / ‖ρ.1‖ ^ 2) := by
  let e : {ρ : ℂ // IsNontrivialZero ρ} ≃ Nat.ExplicitPrimeAbundancy.zetaZeroSupport :=
    Equiv.subtypeEquivRight isNontrivialZero_iff_mem_zetaZeroSupport
  have hsupp : Summable (fun z : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
      1 / ‖(z : ℂ)‖ ^ 2) := by
    refine Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_norm_sq.of_nonneg_of_le
      (fun _ ↦ by positivity) fun z ↦ div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    exact_mod_cast Nat.ExplicitPrimeAbundancy.zetaZeroMult_pos_iff.mpr
      (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp z.2)
  exact e.summable_iff.mpr hsupp

/-- Sufficiency of a sub-exponential upper bound on $\|\zeta'(\rho)\|^{-1}$: if $C > 0$ and
$\theta < \pi / 2$ satisfy $\zeta'(\rho) \neq 0$ and
$\|\zeta'(\rho)\|^{-1} \le C \exp(\theta |\mathrm{Im}(\rho)|)$ for all nontrivial zeros $\rho$,
then `GammaOverZetaDerivSummableConjecture` holds (Titchmarsh 1986, §§9.4, 14.29; Gonek 1989). -/
theorem gammaOverZetaDerivSummableConjecture_of_exp_bound {C θ : ℝ} (hC : 0 < C)
    (hθ : θ < Real.pi / 2)
    (hbound : ∀ ρ : ℂ, IsNontrivialZero ρ →
      deriv riemannZeta ρ ≠ 0 ∧ ‖deriv riemannZeta ρ‖⁻¹ ≤ C * Real.exp (θ * |ρ.im|)) :
    GammaOverZetaDerivSummableConjecture := by
  refine ⟨fun ρ hρ ↦ (hbound ρ hρ).1, ?_⟩
  obtain ⟨_, c₂, _, hc₂, hstirling⟩ := exists_stirling_bounds_on_strip (B := 2) (by norm_num)
  set δ : ℝ := Real.pi / 2 - θ
  have hδ : 0 < δ := sub_pos.mpr hθ
  set M : ℝ := c₂ * C * Real.exp δ * (24 / δ ^ 4)
  refine (summable_inv_norm_sq_isNontrivialZero.mul_left M).of_nonneg_of_le
    (fun ρ ↦ by positivity) fun ρ ↦ ?_
  have hρ : IsNontrivialZero ρ.1 := ρ.2
  have hre0 : 0 < ρ.1.re := hρ.re_pos
  have hre1 : ρ.1.re < 1 := hρ.re_lt_one
  have him1 : 1 < |ρ.1.im| := hρ.one_lt_abs_im
  have hnorm1 : 1 ≤ ‖ρ.1‖ := le_trans him1.le (Complex.abs_im_le_norm ρ.1)
  set u : ℝ := 1 + |ρ.1.im|
  have hu1 : 1 ≤ u := by dsimp only [u]; linarith
  have hu_pos : 0 < u := by linarith
  have hnorm_le_u : ‖ρ.1‖ ≤ u := by
    have h1 := Complex.norm_le_abs_re_add_abs_im ρ.1
    rw [abs_of_pos hre0] at h1; dsimp only [u]; linarith
  have hgam_shift : ‖Complex.Gamma ρ.1‖ ≤ ‖Complex.Gamma (ρ.1 + 1)‖ := by
    rw [Complex.Gamma_add_one ρ.1 hρ.ne_zero, norm_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) hnorm1
  have hst := (hstirling (ρ.1 + 1) (by simp; linarith) (by simp; linarith)).2
  simp only [add_re, one_re, add_im, one_im, add_zero] at hst
  have hrpow_le : u ^ (ρ.1.re + 1 - 1 / 2) ≤ u ^ 2 :=
    (Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)).trans (Real.rpow_natCast u 2).le
  have hgam_le : ‖Complex.Gamma ρ.1‖ ≤ c₂ * u ^ 2 * Real.exp (-Real.pi * |ρ.1.im| / 2) :=
    hgam_shift.trans (hst.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hrpow_le hc₂.le) (Real.exp_pos _).le))
  have hprod_le : ‖Complex.Gamma ρ.1‖ / ‖deriv riemannZeta ρ.1‖ ≤
      c₂ * C * Real.exp δ * (u ^ 2 / Real.exp (δ * u)) := by
    rw [div_eq_mul_inv]
    calc ‖Complex.Gamma ρ.1‖ * ‖deriv riemannZeta ρ.1‖⁻¹
        ≤ (c₂ * u ^ 2 * Real.exp (-Real.pi * |ρ.1.im| / 2)) * (C * Real.exp (θ * |ρ.1.im|)) :=
          mul_le_mul hgam_le (hbound ρ.1 hρ).2 (inv_nonneg.mpr (norm_nonneg _)) (by positivity)
      _ = c₂ * C * u ^ 2 * (Real.exp (-Real.pi * |ρ.1.im| / 2) * Real.exp (θ * |ρ.1.im|)) := by
          ring
      _ = c₂ * C * u ^ 2 * Real.exp (δ - δ * u) := by
          rw [← Real.exp_add]; congr 2; dsimp only [δ, u]; ring
      _ = c₂ * C * Real.exp δ * (u ^ 2 / Real.exp (δ * u)) := by rw [Real.exp_sub]; ring
  have hexp_ge : (δ * u) ^ 4 / 24 ≤ Real.exp (δ * u) := by
    have h4 := Real.pow_div_factorial_le_exp (δ * u) (by positivity) 4
    norm_num [Nat.factorial] at h4; exact h4
  have hu_decay : u ^ 2 / Real.exp (δ * u) ≤ (24 / δ ^ 4) * (1 / u ^ 2) :=
    (div_le_div_of_nonneg_left (by positivity) (by positivity) hexp_ge).trans_eq
      (by field_simp [hδ.ne', hu_pos.ne'])
  have hinv_sq : 1 / u ^ 2 ≤ 1 / ‖ρ.1‖ ^ 2 := by
    have hnorm_pos : 0 < ‖ρ.1‖ := by linarith
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hnorm_pos.le hnorm_le_u 2)
  calc ‖Complex.Gamma ρ.1‖ / ‖deriv riemannZeta ρ.1‖
      ≤ c₂ * C * Real.exp δ * (u ^ 2 / Real.exp (δ * u)) := hprod_le
    _ ≤ c₂ * C * Real.exp δ * ((24 / δ ^ 4) * (1 / u ^ 2)) :=
        mul_le_mul_of_nonneg_left hu_decay (by positivity)
    _ ≤ c₂ * C * Real.exp δ * ((24 / δ ^ 4) * (1 / ‖ρ.1‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinv_sq (by positivity))
          (by positivity)
    _ = M * (1 / ‖ρ.1‖ ^ 2) := by dsimp only [M]; ring

/-- Any uniform positive lower bound $\|\zeta'(\rho)\| \ge c \exp(-\theta |\mathrm{Im}(\rho)|)$
with $c > 0$ across nontrivial zeros immediately implies `SimpleZerosConjecture`. -/
theorem simpleZerosConjecture_of_exp_lower_bound {c θ : ℝ} (hc : 0 < c)
    (hlow : ∀ ρ : ℂ, IsNontrivialZero ρ → c * Real.exp (-θ * |ρ.im|) ≤ ‖deriv riemannZeta ρ‖) :
    SimpleZerosConjecture := fun ρ hρ ↦
  norm_pos_iff.mp (lt_of_lt_of_le (mul_pos hc (Real.exp_pos _)) (hlow ρ hρ))

/-- Any positive sub-exponential lower bound
$\|\zeta'(\rho)\| \ge c \exp(-\theta |\mathrm{Im}(\rho)|)$ with $c > 0$ and $\theta < \pi / 2$
across nontrivial zeros implies `GammaOverZetaDerivSummableConjecture`. -/
theorem gammaOverZetaDerivSummableConjecture_of_exp_lower_bound {c θ : ℝ} (hc : 0 < c)
    (hθ : θ < Real.pi / 2)
    (hlow : ∀ ρ : ℂ, IsNontrivialZero ρ → c * Real.exp (-θ * |ρ.im|) ≤ ‖deriv riemannZeta ρ‖) :
    GammaOverZetaDerivSummableConjecture := by
  refine gammaOverZetaDerivSummableConjecture_of_exp_bound (C := c⁻¹) (inv_pos.mpr hc) hθ
    fun ρ hρ ↦ ⟨simpleZerosConjecture_of_exp_lower_bound hc hlow ρ hρ, ?_⟩
  have hinv := inv_anti₀ (mul_pos hc (Real.exp_pos _)) (hlow ρ hρ)
  rwa [mul_inv, ← Real.exp_neg, neg_mul, neg_neg] at hinv

end RiemannZeta
