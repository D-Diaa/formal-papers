module

public import PaperLib.RepresentationTheory.Lie.LorentzComplementary.CasimirAsymptotics
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Spherical Unitary Dual, Ramanujan Conjecture, and Zhang's Sobolev Restriction Series

This module formalizes the spherical unitary dual $\widehat{G}^{\mathrm{sph}}$ of
$G = \mathrm{SO}(n, 1)$, the canonical open **Generalized Ramanujan Conjecture** for
$\mathrm{SO}(n, 1)$ following the `Mathlib` `RiemannHypothesis` pattern (`Prop` predicates paired
with unmarked (under standard Lean axioms) conditional theorems and positive/negative witnesses),
continuous Sobolev
scale inclusions and evaluation functionals on `WeightedL2Space`, and Zhang's Sobolev restriction
series and canonical right-inverse section from $G = \mathrm{SO}(n, 1)$ to
$H = \mathrm{SO}(n - 1, 1)$:

1. **Spherical unitary dual**: `IsSphericalUnitaryParameter n z` ($z \in i\mathbb{R} \cup
   [-\rho_n, \rho_n]$) and `sphericalUnitaryDualSet n`, Weyl symmetry $z \mapsto -z$, and reality
   and nonnegativity of the spherical Casimir eigenvalue `sphericalCasimirG n z = ρ_n^2 - z^2` on
   $\widehat{G}^{\mathrm{sph}}$, including the characterization of complementary-series eigenvalues
   in $(0, \rho_n^2)$.
2. **Generalized Ramanujan Conjecture (`Prop`)**: `IsRamanujanAllowedParameter n z`
   ($z \in i\mathbb{R} \cup \{\pm(\rho_n - j) : j \in \mathbb{N},\, j \le \rho_n\}$),
   `ramanujanTargetSet n`, object-wise `SatisfiesLorentzRamanujan n S`, exact-equality
   `LorentzRamanujanConjecture n S`, Selberg's $1/4$ bound `SatisfiesSelbergQuarter S`, exclusion
   of $(\rho_{n - 1}, \rho_n)$ ($n \ge 2$), and equivalence at $n = 2$ with Selberg's $1/4$
   conjecture.
3. **Sobolev sequence scales and point-evaluation functionals**: `SobolevSeq w`, continuous linear
   map builder `WeightedL2Space.mkCLM`, scale inclusion `WeightedL2Space.scaleInclCLM`, and bounded
   point-evaluation functionals `sobolevEvalCLM` for compact quotients ($r > d / 2$).
4. **Zhang's Sobolev restriction series and canonical right-inverse section**: parity-filtered mode
   norms `resModeNormSq` and `resModeNorm`, the even-shift model series `resSeriesTerm` with
   uniform lower and upper bounds independent of $l \in \mathbb{N}$, `resTotalNormSq`,
   `resInfNormSq`, `resSupNormSq`, `exists_const_gt_one_inf_sup_tsum_resModeNormSq`, the modewise
   restriction action `resActionMode`, adjoint saturation `resAdjointMode`, right-inverse section
   `resRightInverseMode`, and non-nesting of Sobolev-weighted orthogonal complements
   `weightedKerOrth`, `not_weightedKerOrth_map_le_of_lt`, and `not_le_weightedKerOrth_map_of_lt`.

## Main definitions

* `PaperLib.Representation.IsSphericalUnitaryParameter`,
  `PaperLib.Representation.sphericalUnitaryDualSet`, `PaperLib.Representation.sphericalCasimirG`.
* `PaperLib.Representation.IsRamanujanAllowedParameter`,
  `PaperLib.Representation.ramanujanTargetSet`,
  `PaperLib.Representation.SatisfiesLorentzRamanujan`,
  `PaperLib.Representation.LorentzRamanujanConjecture`,
  `PaperLib.Representation.SatisfiesSelbergQuarter`.
* `PaperLib.Representation.SobolevSeq`, `PaperLib.Representation.WeightedL2Space.mkCLM`,
  `PaperLib.Representation.WeightedL2Space.scaleInclCLM`,
  `PaperLib.Representation.sobolevEvalCLM`.
* `PaperLib.Representation.resModeNormSq`, `PaperLib.Representation.resModeNorm`,
  `PaperLib.Representation.resSeriesTerm`, `PaperLib.Representation.resTotalNormSq`,
  `PaperLib.Representation.resInfNormSq`, `PaperLib.Representation.resSupNormSq`,
  `PaperLib.Representation.resActionMode`, `PaperLib.Representation.resAdjointMode`,
  `PaperLib.Representation.resRightInverseMode`,
  `PaperLib.Representation.sobolevSeqWeight`, `PaperLib.Representation.sobolevSeqInclCLM`,
  `PaperLib.Representation.weightedKerOrth`.

## Main results

* `PaperLib.Representation.sphericalCasimirG_re_eq_zero_iff`,
  `PaperLib.Representation.sq_lorentzHalfSumRoots_le_sphericalCasimirG_re_iff`,
  `PaperLib.Representation.sphericalCasimirG_re_mem_Ioo_iff`.
* `PaperLib.Representation.not_mem_of_satisfiesLorentzRamanujan_of_mem_Ioo`,
  `PaperLib.Representation.satisfiesLorentzRamanujan_two_iff_satisfiesSelbergQuarter`.
* `PaperLib.Representation.exists_sobolevEvalCLM_norm_le_of_gt_half_dim`.
* `PaperLib.Representation.exists_tsum_resModeNormSq_bounds`,
  `PaperLib.Representation.exists_const_gt_one_inf_sup_tsum_resModeNormSq`,
  `PaperLib.Representation.rieszRep_mem_weightedKerOrth`,
  `PaperLib.Representation.not_weightedKerOrth_map_le_of_lt`,
  `PaperLib.Representation.not_le_weightedKerOrth_map_of_lt`.

## References

* A. Selberg, *On the estimation of Fourier coefficients of modular forms*, Proc. Sympos. Pure
  Math. 8 (1965), 1–15, `doi:10.1090/pspum/008/0182610`.
* S. Helgason, *Groups and Geometric Analysis*, Mathematical Surveys and Monographs, vol. 83,
  Amer. Math. Soc., 2000, `doi:10.1090/surv/083`.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed., Progress in Mathematics, vol. 140,
  Birkhäuser, 2002, ISBN: 9780817642594.
* P. Sarnak, *Notes on the Generalized Ramanujan Conjectures*, Clay Math. Proc. 4 (2005),
  659–685.
-/

public section

noncomputable section

open Finset Filter Real
open scoped ENNReal InnerProductSpace Topology

namespace PaperLib.Representation

open PaperLib.LieAlgebra (lorentzHalfSumRoots lorentzHalfSumRoots_def)

/-! ### Spherical unitary dual and spherical Casimir eigenvalue -/

section SphericalUnitaryDual

/-- A spectral parameter $z \in \mathbb{C}$ lies in the spherical unitary dual of
$G = \mathrm{SO}(n, 1)$ when $z \in i\mathbb{R}$ (spherical principal series) or
$z \in [-\rho_n, \rho_n]$ (spherical complementary series and trivial representation). -/
@[expose]
def IsSphericalUnitaryParameter (n : ℕ) (z : ℂ) : Prop :=
  z.re = 0 ∨ (z.im = 0 ∧ |z.re| ≤ lorentzHalfSumRoots n)

@[grind =]
theorem isSphericalUnitaryParameter_iff (n : ℕ) (z : ℂ) :
    IsSphericalUnitaryParameter n z ↔
      z.re = 0 ∨ (z.im = 0 ∧ |z.re| ≤ lorentzHalfSumRoots n) := Iff.rfl

/-- Weyl reflection symmetry $z \mapsto -z$ on the spherical unitary dual. -/
@[grind =]
theorem isSphericalUnitaryParameter_neg (n : ℕ) (z : ℂ) :
    IsSphericalUnitaryParameter n (-z) ↔ IsSphericalUnitaryParameter n z := by
  simp [isSphericalUnitaryParameter_iff]

/-- Complex conjugation symmetry $z \mapsto \bar{z}$ on the spherical unitary dual. -/
@[grind =]
theorem isSphericalUnitaryParameter_conj (n : ℕ) (z : ℂ) :
    IsSphericalUnitaryParameter n (starRingEnd ℂ z) ↔ IsSphericalUnitaryParameter n z := by
  simp [isSphericalUnitaryParameter_iff]

/-- Real spectral parameter characterization: $(\nu : \mathbb{C})$ is spherical unitary iff
$|\nu| \le \rho_n$ (for $n \ge 1$). -/
theorem isSphericalUnitaryParameter_ofReal_iff {n : ℕ} (hn : 1 ≤ n) (ν : ℝ) :
    IsSphericalUnitaryParameter n (ν : ℂ) ↔ |ν| ≤ lorentzHalfSumRoots n := by
  rw [isSphericalUnitaryParameter_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, true_and]
  constructor
  · rintro (rfl | h)
    · rw [abs_zero]; exact lorentzHalfSumRoots_nonneg hn
    · exact h
  · exact Or.inr

/-- Positive witness: $0$ lies in the spherical unitary dual for every $n$. -/
theorem isSphericalUnitaryParameter_zero (n : ℕ) : IsSphericalUnitaryParameter n 0 :=
  Or.inl rfl

/-- Negative witness: $\rho_n + 1 \notin \widehat{\mathrm{SO}(n, 1)}^{\mathrm{sph}}$ for
$n \ge 1$. -/
theorem not_isSphericalUnitaryParameter_rho_add_one {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsSphericalUnitaryParameter n ((lorentzHalfSumRoots n + 1 : ℝ) : ℂ) := by
  rw [isSphericalUnitaryParameter_ofReal_iff hn]
  have hρ := lorentzHalfSumRoots_nonneg hn
  rw [abs_of_nonneg (by linarith)]
  linarith

/-- The set $\widehat{\mathrm{SO}(n, 1)}^{\mathrm{sph}} = i\mathbb{R} \cup [-\rho_n, \rho_n]
\subset \mathbb{C}$ of spherical unitary parameters. -/
@[expose]
def sphericalUnitaryDualSet (n : ℕ) : Set ℂ :=
  {z | IsSphericalUnitaryParameter n z}

/-- Definitional unfolding of `PaperLib.Representation.sphericalUnitaryDualSet`. -/
theorem sphericalUnitaryDualSet_def (n : ℕ) :
    sphericalUnitaryDualSet n = {z | IsSphericalUnitaryParameter n z} := rfl

@[simp, grind =]
theorem mem_sphericalUnitaryDualSet_iff (n : ℕ) (z : ℂ) :
    z ∈ sphericalUnitaryDualSet n ↔ IsSphericalUnitaryParameter n z := Iff.rfl

/-- Complex spherical Casimir eigenvalue $\lambda_G(z) = \rho_n^2 - z^2$ of $G = \mathrm{SO}(n, 1)$
on the spherical representation with parameter $z \in \mathbb{C}$. -/
@[expose]
def sphericalCasimirG (n : ℕ) (z : ℂ) : ℂ :=
  (lorentzHalfSumRoots n : ℂ) ^ 2 - z ^ 2

/-- Definitional unfolding of `PaperLib.Representation.sphericalCasimirG`. -/
theorem sphericalCasimirG_def (n : ℕ) (z : ℂ) :
    sphericalCasimirG n z = (lorentzHalfSumRoots n : ℂ) ^ 2 - z ^ 2 := rfl

@[simp, grind =]
theorem sphericalCasimirG_neg (n : ℕ) (z : ℂ) :
    sphericalCasimirG n (-z) = sphericalCasimirG n z := by
  simp [sphericalCasimirG_def]

/-- Bridge to the real Casimir scalar `casimirScalarG n 0 ν`. -/
@[simp, grind =]
theorem sphericalCasimirG_ofReal (n : ℕ) (ν : ℝ) :
    sphericalCasimirG n (ν : ℂ) = (casimirScalarG n 0 ν : ℂ) := by
  simp [sphericalCasimirG_def, casimirScalarG_zero_left]

/-- Real part of `sphericalCasimirG n z` equals $\rho_n^2 - \mathrm{Re}(z)^2 + \mathrm{Im}(z)^2$.
-/
theorem sphericalCasimirG_re (n : ℕ) (z : ℂ) :
    (sphericalCasimirG n z).re = lorentzHalfSumRoots n ^ 2 - z.re ^ 2 + z.im ^ 2 := by
  simp only [sphericalCasimirG_def, sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  ring

/-- Imaginary part of `sphericalCasimirG n z` equals $-2 \mathrm{Re}(z) \mathrm{Im}(z)$. -/
theorem sphericalCasimirG_im (n : ℕ) (z : ℂ) :
    (sphericalCasimirG n z).im = -(2 * z.re * z.im) := by
  simp only [sphericalCasimirG_def, sq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_mul, add_zero]
  ring

/-- On the spherical unitary dual, `sphericalCasimirG n z` is real and nonnegative. -/
theorem sphericalCasimirG_real_nonneg_of_isSphericalUnitary {n : ℕ} {z : ℂ}
    (hz : IsSphericalUnitaryParameter n z) :
    (sphericalCasimirG n z).im = 0 ∧ 0 ≤ (sphericalCasimirG n z).re := by
  rw [sphericalCasimirG_im, sphericalCasimirG_re]
  rcases hz with hre | ⟨him, habs⟩
  · rw [hre]; exact ⟨by ring, by nlinarith [sq_nonneg (lorentzHalfSumRoots n), sq_nonneg z.im]⟩
  · rw [him]
    have hsq : z.re ^ 2 ≤ lorentzHalfSumRoots n ^ 2 := by
      rw [← sq_abs z.re]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    exact ⟨by ring, by linarith⟩

/-- Vanishing characterization: for $n \ge 1$ and
$z \in \widehat{\mathrm{SO}(n, 1)}^{\mathrm{sph}}$,
$\mathrm{Re}(\lambda_G(z)) = 0$ iff $z = \pm \rho_n$. -/
theorem sphericalCasimirG_re_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : IsSphericalUnitaryParameter n z) :
    (sphericalCasimirG n z).re = 0 ↔
      z = (lorentzHalfSumRoots n : ℂ) ∨ z = -(lorentzHalfSumRoots n : ℂ) := by
  have hρ : 0 ≤ lorentzHalfSumRoots n := lorentzHalfSumRoots_nonneg hn
  rw [sphericalCasimirG_re]
  constructor
  · intro h0
    rcases hz with hre | ⟨him, _⟩
    · rw [hre, zero_pow two_ne_zero, sub_zero] at h0
      have hρ0 : lorentzHalfSumRoots n = 0 := by nlinarith [sq_nonneg z.im]
      have him0 : z.im = 0 := by nlinarith [sq_nonneg (lorentzHalfSumRoots n)]
      exact Or.inl (Complex.ext (by rw [hre, Complex.ofReal_re, hρ0]) (by simp [him0]))
    · rw [him, zero_pow two_ne_zero, add_zero] at h0
      have hsq : z.re ^ 2 = lorentzHalfSumRoots n ^ 2 := by linarith
      have habs : |z.re| = lorentzHalfSumRoots n := by
        rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_sq hρ]
      rcases (abs_eq hρ).mp habs with hpos | hneg
      · exact Or.inl (Complex.ext (by rw [hpos, Complex.ofReal_re]) (by simp [him]))
      · exact Or.inr (Complex.ext (by rw [hneg, Complex.neg_re, Complex.ofReal_re]) (by simp [him]))
  · rintro (rfl | rfl) <;> simp

/-- On the tempered principal series ($\mathrm{Re}(z) = 0$), the spherical Casimir eigenvalue
satisfies $\mathrm{Re}(\lambda_G(z)) \ge \rho_n^2$. -/
theorem sq_lorentzHalfSumRoots_le_sphericalCasimirG_re {n : ℕ} {z : ℂ} (hz : z.re = 0) :
    lorentzHalfSumRoots n ^ 2 ≤ (sphericalCasimirG n z).re := by
  rw [sphericalCasimirG_re, hz]; nlinarith [sq_nonneg z.im]

/-- Tempered principal-series characterization: for
$z \in \widehat{\mathrm{SO}(n, 1)}^{\mathrm{sph}}$,
$\mathrm{Re}(\lambda_G(z)) \ge \rho_n^2$ iff $\mathrm{Re}(z) = 0$. -/
theorem sq_lorentzHalfSumRoots_le_sphericalCasimirG_re_iff {n : ℕ} {z : ℂ}
    (hz : IsSphericalUnitaryParameter n z) :
    lorentzHalfSumRoots n ^ 2 ≤ (sphericalCasimirG n z).re ↔ z.re = 0 := by
  refine ⟨fun hle ↦ ?_, sq_lorentzHalfSumRoots_le_sphericalCasimirG_re⟩
  rcases hz with hre | ⟨him, _⟩
  · exact hre
  · rw [sphericalCasimirG_re, him] at hle
    nlinarith [sq_nonneg z.re]

/-- Complementary-series characterization: for $z \in \widehat{\mathrm{SO}(n, 1)}^{\mathrm{sph}}$,
$0 < \mathrm{Re}(\lambda_G(z)) < \rho_n^2$ iff $z$ is real with $0 < |z.\mathrm{re}| < \rho_n$. -/
theorem sphericalCasimirG_re_mem_Ioo_iff {n : ℕ} {z : ℂ}
    (hz : IsSphericalUnitaryParameter n z) :
    (sphericalCasimirG n z).re ∈ Set.Ioo 0 (lorentzHalfSumRoots n ^ 2) ↔
      z.im = 0 ∧ 0 < |z.re| ∧ |z.re| < lorentzHalfSumRoots n := by
  rw [Set.mem_Ioo, sphericalCasimirG_re]
  rcases hz with hre | ⟨him, habs⟩
  · rw [hre]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero,
      abs_zero, lt_self_iff_false, false_and, and_false, iff_false, not_and, not_lt]
    intro _; linarith [sq_nonneg z.im]
  · rw [him, zero_pow two_ne_zero, add_zero]
    simp only [true_and]
    have hρ : 0 ≤ lorentzHalfSumRoots n := (abs_nonneg z.re).trans habs
    constructor
    · intro ⟨hpos, hlt⟩
      refine ⟨abs_pos.mpr (by intro h0; rw [h0] at hlt; linarith), ?_⟩
      by_contra hge; push Not at hge
      have : lorentzHalfSumRoots n ^ 2 ≤ z.re ^ 2 := by
        rw [← sq_abs z.re]; exact pow_le_pow_left₀ hρ hge 2
      linarith
    · intro ⟨hpos, hlt⟩
      have h1 : z.re ^ 2 < lorentzHalfSumRoots n ^ 2 := by
        rw [← sq_abs z.re]; exact sq_lt_sq' (by linarith) hlt
      have h2 : 0 < z.re ^ 2 := sq_pos_of_ne_zero (abs_pos.mp hpos)
      exact ⟨by linarith, by linarith⟩

end SphericalUnitaryDual

/-! ### Generalized Ramanujan Conjecture and Selberg's $1/4$ Conjecture -/

section RamanujanConjecture

/-- A spectral parameter $z \in \mathbb{C}$ is allowed by the Generalized Ramanujan Conjecture for
$G = \mathrm{SO}(n, 1)$ when either $z \in i\mathbb{R}$ (tempered) or $z = \pm(\rho_n - j)$ for
some integer $j \in \mathbb{N}$ with $j \le \rho_n$ (Arthur–Ramanujan residual parameters). -/
@[expose]
def IsRamanujanAllowedParameter (n : ℕ) (z : ℂ) : Prop :=
  z.re = 0 ∨ ∃ j : ℕ, (j : ℝ) ≤ lorentzHalfSumRoots n ∧ z.im = 0 ∧
    |z.re| = lorentzHalfSumRoots n - (j : ℝ)

@[grind =]
theorem isRamanujanAllowedParameter_iff (n : ℕ) (z : ℂ) :
    IsRamanujanAllowedParameter n z ↔
      z.re = 0 ∨ ∃ j : ℕ, (j : ℝ) ≤ lorentzHalfSumRoots n ∧ z.im = 0 ∧
        |z.re| = lorentzHalfSumRoots n - (j : ℝ) := Iff.rfl

/-- Weyl symmetry $z \mapsto -z$ of `IsRamanujanAllowedParameter`. -/
@[grind =]
theorem isRamanujanAllowedParameter_neg (n : ℕ) (z : ℂ) :
    IsRamanujanAllowedParameter n (-z) ↔ IsRamanujanAllowedParameter n z := by
  simp [isRamanujanAllowedParameter_iff]

/-- Complex conjugation symmetry $z \mapsto \bar{z}$ of `IsRamanujanAllowedParameter`. -/
@[grind =]
theorem isRamanujanAllowedParameter_conj (n : ℕ) (z : ℂ) :
    IsRamanujanAllowedParameter n (starRingEnd ℂ z) ↔ IsRamanujanAllowedParameter n z := by
  simp [isRamanujanAllowedParameter_iff]

/-- Positive witness: every tempered parameter ($\mathrm{Re}(z) = 0$) is Ramanujan-allowed. -/
theorem isRamanujanAllowedParameter_zero (n : ℕ) : IsRamanujanAllowedParameter n 0 :=
  Or.inl rfl

/-- Positive witness: the trivial representation parameter $\rho_n$ ($j = 0$) is
Ramanujan-allowed for every $n \ge 1$. -/
theorem isRamanujanAllowedParameter_rho {n : ℕ} (hn : 1 ≤ n) :
    IsRamanujanAllowedParameter n (lorentzHalfSumRoots n : ℂ) := by
  refine Or.inr ⟨0, by rw [Nat.cast_zero]; exact lorentzHalfSumRoots_nonneg hn,
    Complex.ofReal_im _, ?_⟩
  rw [Complex.ofReal_re, Nat.cast_zero, sub_zero, abs_of_nonneg (lorentzHalfSumRoots_nonneg hn)]

/-- The target automorphic spherical dual
$i\mathbb{R} \cup \{\pm(\rho_n - j) : 0 \le j \le \rho_n\}$ predicted by the Generalized
Ramanujan Conjecture for $\mathrm{SO}(n, 1)$. -/
@[expose]
def ramanujanTargetSet (n : ℕ) : Set ℂ :=
  {z | IsRamanujanAllowedParameter n z}

/-- Definitional unfolding of `PaperLib.Representation.ramanujanTargetSet`. -/
theorem ramanujanTargetSet_def (n : ℕ) :
    ramanujanTargetSet n = {z | IsRamanujanAllowedParameter n z} := rfl

@[simp, grind =]
theorem mem_ramanujanTargetSet_iff (n : ℕ) (z : ℂ) :
    z ∈ ramanujanTargetSet n ↔ IsRamanujanAllowedParameter n z := Iff.rfl

/-- Object-wise Generalized Ramanujan upper-bound predicate: a spherical spectral set
$S \subseteq \mathbb{C}$ satisfies the Generalized Ramanujan bound for $\mathrm{SO}(n, 1)$ when
every $z \in S$ is Ramanujan-allowed. -/
@[expose]
def SatisfiesLorentzRamanujan (n : ℕ) (S : Set ℂ) : Prop :=
  S ⊆ ramanujanTargetSet n

@[grind =]
theorem satisfiesLorentzRamanujan_iff (n : ℕ) (S : Set ℂ) :
    SatisfiesLorentzRamanujan n S ↔ ∀ z ∈ S, IsRamanujanAllowedParameter n z := Iff.rfl

/-- Canonical open **Generalized Ramanujan Conjecture** for $G = \mathrm{SO}(n, 1)$: the congruence
spherical automorphic dual equals $i\mathbb{R} \cup \{\pm(\rho_n - j) : 0 \le j \le \rho_n\}$. -/
@[expose]
def LorentzRamanujanConjecture (n : ℕ) (automorphicDual : Set ℂ) : Prop :=
  automorphicDual = ramanujanTargetSet n

@[grind =]
theorem lorentzRamanujanConjecture_iff (n : ℕ) (automorphicDual : Set ℂ) :
    LorentzRamanujanConjecture n automorphicDual ↔ automorphicDual = ramanujanTargetSet n :=
  Iff.rfl

/-- The equality form `LorentzRamanujanConjecture` implies the upper bound
`SatisfiesLorentzRamanujan`. -/
theorem satisfiesLorentzRamanujan_of_conjecture {n : ℕ} {S : Set ℂ}
    (h : LorentzRamanujanConjecture n S) : SatisfiesLorentzRamanujan n S :=
  h.subset

/-- Selberg's $1/4$ spectral gap predicate for $G = \mathrm{SO}(2, 1)$: every parameter $z \in S$
lies in the spherical unitary dual $\widehat{\mathrm{SO}(2, 1)}^{\mathrm{sph}}$ and has either
zero spherical Casimir eigenvalue (trivial representation) or real part $\ge 1/4$. -/
@[expose]
def SatisfiesSelbergQuarter (S : Set ℂ) : Prop :=
  ∀ z ∈ S, IsSphericalUnitaryParameter 2 z ∧
    (sphericalCasimirG 2 z = 0 ∨ (1 / 4 : ℝ) ≤ (sphericalCasimirG 2 z).re)

@[grind =]
theorem satisfiesSelbergQuarter_iff (S : Set ℂ) :
    SatisfiesSelbergQuarter S ↔
      ∀ z ∈ S, IsSphericalUnitaryParameter 2 z ∧
        (sphericalCasimirG 2 z = 0 ∨ (1 / 4 : ℝ) ≤ (sphericalCasimirG 2 z).re) := Iff.rfl

/-- Every Ramanujan-allowed parameter lies in the spherical unitary dual ($n \ge 1$). -/
theorem isSphericalUnitaryParameter_of_isRamanujanAllowedParameter {n : ℕ} {z : ℂ}
    (hz : IsRamanujanAllowedParameter n z) : IsSphericalUnitaryParameter n z := by
  rcases hz with hre | ⟨j, _, him, habs⟩
  · exact Or.inl hre
  · exact Or.inr ⟨him, by linarith [Nat.cast_nonneg (α := ℝ) j]⟩

/-- Set-level inclusion `ramanujanTargetSet n ⊆ sphericalUnitaryDualSet n`. -/
theorem ramanujanTargetSet_subset_sphericalUnitaryDualSet (n : ℕ) :
    ramanujanTargetSet n ⊆ sphericalUnitaryDualSet n :=
  fun _ hz ↦ isSphericalUnitaryParameter_of_isRamanujanAllowedParameter hz

/-- **Complementary-series window exclusion**: for all $n \ge 2$, no real parameter
$\nu \in (\rho_{n - 1}, \rho_n) = (\rho_n - 1/2, \rho_n)$ is Ramanujan-allowed, because the
largest discrete Ramanujan point below $\rho_n$ is $\rho_n - 1 < \rho_n - 1/2$. -/
theorem not_isRamanujanAllowedParameter_of_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {ν : ℝ}
    (hν : ν ∈ Set.Ioo (lorentzSubgroupHalfSumRoots n) (lorentzHalfSumRoots n)) :
    ¬ IsRamanujanAllowedParameter n (ν : ℂ) := by
  rw [isRamanujanAllowedParameter_iff]
  have hsub := lorentzSubgroupHalfSumRoots_eq_sub_half n
  have h0 : 0 ≤ lorentzSubgroupHalfSumRoots n := lorentzSubgroupHalfSumRoots_nonneg hn
  have hν_pos : 0 < ν := lt_of_le_of_lt h0 hν.1
  rintro (hre | ⟨j, _, _, habs⟩)
  · simp only [Complex.ofReal_re] at hre; linarith
  · simp only [Complex.ofReal_re] at habs
    rw [abs_of_pos hν_pos] at habs
    rcases j with _ | j
    · simp only [Nat.cast_zero, sub_zero] at habs; linarith [hν.2]
    · have hj : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le j)
      linarith [hν.1]

/-- Under standard Lean axioms, conditional corollary: any spectral set satisfying the Generalized
Ramanujan bound for $\mathrm{SO}(n, 1)$ ($n \ge 2$) contains neither $\nu$ nor $-\nu$ for any
complementary-series parameter $\nu \in (\rho_{n - 1}, \rho_n)$. -/
theorem not_mem_of_satisfiesLorentzRamanujan_of_mem_Ioo {n : ℕ} (hn : 2 ≤ n) {S : Set ℂ}
    (hR : SatisfiesLorentzRamanujan n S) {ν : ℝ}
    (hν : ν ∈ Set.Ioo (lorentzSubgroupHalfSumRoots n) (lorentzHalfSumRoots n)) :
    (ν : ℂ) ∉ S ∧ -(ν : ℂ) ∉ S :=
  ⟨fun hmem ↦ not_isRamanujanAllowedParameter_of_mem_Ioo hn hν (hR hmem),
   fun hmem ↦ not_isRamanujanAllowedParameter_of_mem_Ioo hn hν
     ((isRamanujanAllowedParameter_neg n (ν : ℂ)).mp (hR hmem))⟩

/-- At $n = 2$ ($\rho_2 = 1/2$), a complex parameter is Ramanujan-allowed iff it is purely
imaginary or equals $\pm 1/2$. -/
theorem isRamanujanAllowedParameter_two_iff (z : ℂ) :
    IsRamanujanAllowedParameter 2 z ↔ z.re = 0 ∨ z = (1 / 2 : ℂ) ∨ z = -(1 / 2 : ℂ) := by
  have hρ2 : lorentzHalfSumRoots 2 = 1 / 2 := lorentzHalfSumRoots_two
  rw [isRamanujanAllowedParameter_iff, hρ2]
  constructor
  · rintro (hre | ⟨j, hj, him, habs⟩)
    · exact Or.inl hre
    · have hj0 : j = 0 := by
        by_contra hne
        have : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
        linarith
      subst hj0
      simp only [Nat.cast_zero, sub_zero] at habs
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.mp habs with hpos | hneg
      · exact Or.inr (Or.inl (Complex.ext (by simp [hpos]) (by simp [him])))
      · exact Or.inr (Or.inr (Complex.ext (by simp [hneg]) (by simp [him])))
  · rintro (hre | rfl | rfl)
    · exact Or.inl hre
    · refine Or.inr ⟨0, by norm_num, by simp, ?_⟩
      simp
    · refine Or.inr ⟨0, by norm_num, by simp, ?_⟩
      simp

/-- **Reduction of the $\mathrm{SO}(2, 1)$ Generalized Ramanujan Conjecture to Selberg's $1/4$
Conjecture**: for any subset $S \subseteq \mathbb{C}$,
`SatisfiesLorentzRamanujan 2 S ↔ SatisfiesSelbergQuarter S`. -/
theorem satisfiesLorentzRamanujan_two_iff_satisfiesSelbergQuarter (S : Set ℂ) :
    SatisfiesLorentzRamanujan 2 S ↔ SatisfiesSelbergQuarter S := by
  have hρ2 : lorentzHalfSumRoots 2 = 1 / 2 := lorentzHalfSumRoots_two
  rw [satisfiesLorentzRamanujan_iff, satisfiesSelbergQuarter_iff]
  refine forall₂_congr fun z _ ↦ ?_
  constructor
  · intro hz
    refine ⟨isSphericalUnitaryParameter_of_isRamanujanAllowedParameter hz, ?_⟩
    rcases (isRamanujanAllowedParameter_two_iff z).mp hz with hre | rfl | rfl
    · right
      have hge := sq_lorentzHalfSumRoots_le_sphericalCasimirG_re (n := 2) hre
      rw [hρ2] at hge; linarith
    · left; rw [sphericalCasimirG_def, hρ2]; norm_num
    · left; rw [sphericalCasimirG_def, hρ2]; norm_num
  · rintro ⟨hu, h0 | hge⟩
    · rw [isRamanujanAllowedParameter_two_iff]
      have hzsq : z ^ 2 = (1 / 2 : ℂ) ^ 2 := by
        rw [sphericalCasimirG_def, hρ2] at h0
        have : ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by norm_num
        rw [this] at h0; exact (sub_eq_zero.mp h0).symm
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hzsq with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rw [isRamanujanAllowedParameter_two_iff]
      left
      rw [← sq_lorentzHalfSumRoots_le_sphericalCasimirG_re_iff hu, hρ2]
      linarith

/-- Positive witness for `SatisfiesLorentzRamanujan` and `LorentzRamanujanConjecture`. -/
theorem lorentzRamanujanConjecture_ramanujanTargetSet (n : ℕ) :
    LorentzRamanujanConjecture n (ramanujanTargetSet n) := rfl

/-- Positive witness for `SatisfiesLorentzRamanujan`. -/
theorem satisfiesLorentzRamanujan_ramanujanTargetSet (n : ℕ) :
    SatisfiesLorentzRamanujan n (ramanujanTargetSet n) := Set.Subset.rfl

/-- Positive witness for `SatisfiesLorentzRamanujan`: the tempered imaginary axis $i\mathbb{R}$
satisfies the Generalized Ramanujan bound for every $n$. -/
theorem satisfiesLorentzRamanujan_imaginaryAxis (n : ℕ) :
    SatisfiesLorentzRamanujan n {z : ℂ | z.re = 0} :=
  fun _ hz ↦ Or.inl hz

/-- Negative witness for `SatisfiesLorentzRamanujan`: the full spherical unitary dual of
$\mathrm{SO}(n, 1)$ ($n \ge 2$) violates the Ramanujan bound at the midpoint
$\rho_n - 1/4 \in (\rho_{n - 1}, \rho_n)$. -/
theorem not_satisfiesLorentzRamanujan_sphericalUnitaryDualSet {n : ℕ} (hn : 2 ≤ n) :
    ¬ SatisfiesLorentzRamanujan n (sphericalUnitaryDualSet n) := by
  intro hR
  let ν : ℝ := lorentzHalfSumRoots n - 1 / 4
  have hsub := lorentzSubgroupHalfSumRoots_eq_sub_half n
  have hmem_Ioo : ν ∈ Set.Ioo (lorentzSubgroupHalfSumRoots n) (lorentzHalfSumRoots n) :=
    ⟨by dsimp only [ν]; linarith, by dsimp only [ν]; linarith⟩
  have hmem_unit : (ν : ℂ) ∈ sphericalUnitaryDualSet n := by
    rw [mem_sphericalUnitaryDualSet_iff, isSphericalUnitaryParameter_ofReal_iff (by omega)]
    have h0 : 0 ≤ lorentzSubgroupHalfSumRoots n := lorentzSubgroupHalfSumRoots_nonneg hn
    rw [abs_of_pos (by dsimp only [ν]; linarith)]
    dsimp only [ν]; linarith
  exact (not_mem_of_satisfiesLorentzRamanujan_of_mem_Ioo hn hR hmem_Ioo).1 hmem_unit

/-- Negative witness for `LorentzRamanujanConjecture`: the empty set does not equal
`ramanujanTargetSet n` (since $0$ is always Ramanujan-allowed). -/
theorem not_lorentzRamanujanConjecture_empty (n : ℕ) :
    ¬ LorentzRamanujanConjecture n ∅ := by
  intro h
  have h0 : (0 : ℂ) ∈ ramanujanTargetSet n := isRamanujanAllowedParameter_zero n
  rw [← h] at h0
  exact h0

/-- Positive witness for `SatisfiesSelbergQuarter`: the Ramanujan target set at $n = 2$ satisfies
Selberg's $1/4$ bound. -/
theorem satisfiesSelbergQuarter_ramanujanTargetSet :
    SatisfiesSelbergQuarter (ramanujanTargetSet 2) :=
  (satisfiesLorentzRamanujan_two_iff_satisfiesSelbergQuarter _).mp Set.Subset.rfl

/-- Negative witness for `SatisfiesSelbergQuarter`: the complementary-series parameter $z = 1/4$
has Casimir eigenvalue $3/16 \in (0, 1/4)$. -/
theorem not_satisfiesSelbergQuarter_singleton_quarter :
    ¬ SatisfiesSelbergQuarter {(1 / 4 : ℂ)} := by
  intro h
  have ⟨_, h1⟩ := h (1 / 4 : ℂ) (Set.mem_singleton _)
  have hρ2 : lorentzHalfSumRoots 2 = 1 / 2 := lorentzHalfSumRoots_two
  rcases h1 with h0 | hge
  · have hre := congrArg Complex.re h0
    rw [sphericalCasimirG_re, hρ2] at hre
    norm_num at hre
  · rw [sphericalCasimirG_re, hρ2] at hge
    norm_num at hge

end RamanujanConjecture

/-! ### Sobolev sequence scales and continuous evaluation functionals -/

section SobolevScale

/-- Canonical real Sobolev mode Hilbert space `SobolevSeq w = WeightedL2Space ℕ w`. -/
abbrev SobolevSeq (w : ℕ → ℝ) : Type := WeightedL2Space ℕ w

namespace WeightedL2Space

/-- Construct a continuous linear map `WeightedL2Space ι w₁ →L[ℝ] WeightedL2Space ι' w₂` from a
coefficient map `T` with weighted $\ell^2$ norm-square bound `C * ‖f‖ ^ 2`. -/
def mkCLM {ι ι' : Type*} {w₁ : ι → ℝ} {w₂ : ι' → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    (T : WeightedL2Space ι w₁ → ι' → ℝ)
    (hadd : ∀ f g j, T (f + g) j = T f j + T g j)
    (hsmul : ∀ (c : ℝ) f j, T (c • f) j = c * T f j)
    {C : ℝ} (hC : 0 ≤ C) (hsum : ∀ f, Summable fun j ↦ w₂ j * T f j ^ 2)
    (hle : ∀ f, (∑' j, w₂ j * T f j ^ 2) ≤ C * ‖f‖ ^ 2) :
    WeightedL2Space ι w₁ →L[ℝ] WeightedL2Space ι' w₂ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ofCoeff hw₂ (T f) (hsum f)
      map_add' := fun f g ↦ ext_coeff hw₂ fun j ↦ by simp [hadd]
      map_smul' := fun c f ↦ ext_coeff hw₂ fun j ↦ by simp [hsmul] }
    (Real.sqrt C) fun f ↦ by
      have hsq : ‖ofCoeff hw₂ (T f) (hsum f)‖ ^ 2 ≤ (Real.sqrt C * ‖f‖) ^ 2 := by
        rw [norm_sq_eq_tsum hw₂, mul_pow, Real.sq_sqrt hC]
        simpa only [coeff_ofCoeff] using hle f
      have hsqrt := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))] at hsqrt

@[simp, grind =]
theorem coeff_mkCLM {ι ι' : Type*} {w₁ : ι → ℝ} {w₂ : ι' → ℝ} (hw₂ : ∀ j, 0 < w₂ j)
    (T : WeightedL2Space ι w₁ → ι' → ℝ)
    (hadd : ∀ f g j, T (f + g) j = T f j + T g j)
    (hsmul : ∀ (c : ℝ) f j, T (c • f) j = c * T f j)
    {C : ℝ} (hC : 0 ≤ C) (hsum : ∀ f, Summable fun j ↦ w₂ j * T f j ^ 2)
    (hle : ∀ f, (∑' j, w₂ j * T f j ^ 2) ≤ C * ‖f‖ ^ 2)
    (f : WeightedL2Space ι w₁) (j : ι') :
    (mkCLM hw₂ T hadd hsmul hC hsum hle f).coeff j = T f j :=
  coeff_ofCoeff hw₂ (T f) (hsum f) j

/-- Continuous linear scale inclusion `WeightedL2Space ι w₂ →L[ℝ] WeightedL2Space ι w₁` when
`w₁ i ≤ C * w₂ i` for all `i` (`0 < C`), preserving all mode coefficients `coeff`. -/
def scaleInclCLM {ι : Type*} {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i) (hw₂ : ∀ i, 0 < w₂ i)
    {C : ℝ} (hC : 0 < C) (hle : ∀ i, w₁ i ≤ C * w₂ i) :
    WeightedL2Space ι w₂ →L[ℝ] WeightedL2Space ι w₁ :=
  mkCLM hw₁ (fun f ↦ f.coeff) (fun _ _ _ ↦ coeff_add _ _ _) (fun _ _ _ ↦ coeff_smul _ _ _) hC.le
    (fun f ↦ ((summable_weight_mul_sq hw₂ f).mul_left C).of_nonneg_of_le
      (fun i ↦ mul_nonneg (hw₁ i).le (sq_nonneg _)) fun i ↦ by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _))
    fun f ↦ by
      rw [norm_sq_eq_tsum hw₂, ← tsum_mul_left]
      exact Summable.tsum_le_tsum
        (fun i ↦ by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _))
        (((summable_weight_mul_sq hw₂ f).mul_left C).of_nonneg_of_le
          (fun i ↦ mul_nonneg (hw₁ i).le (sq_nonneg _)) fun i ↦ by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hle i) (sq_nonneg _))
        ((summable_weight_mul_sq hw₂ f).mul_left C)

@[simp, grind =]
theorem coeff_scaleInclCLM {ι : Type*} {w₁ w₂ : ι → ℝ} (hw₁ : ∀ i, 0 < w₁ i)
    (hw₂ : ∀ i, 0 < w₂ i) {C : ℝ} (hC : 0 < C) (hle : ∀ i, w₁ i ≤ C * w₂ i)
    (f : WeightedL2Space ι w₂) (i : ι) :
    (scaleInclCLM hw₁ hw₂ hC hle f).coeff i = f.coeff i :=
  coeff_mkCLM _ _ _ _ _ _ _ f i

end WeightedL2Space

/-- Point-evaluation continuous linear functional `f ↦ ∑' i, f.coeff i * mode i x` on
`WeightedL2Space ι w` induced by mode bounds `|mode i x| ≤ B i` with `∑' i, B i ^ 2 / w i < ∞`. -/
def sobolevEvalCLM {ι X : Type*} {w B : ι → ℝ} (hw : ∀ i, 0 < w i)
    (mode : ι → X → ℝ) (hmode : ∀ i x, |mode i x| ≤ B i) (hsum : Summable fun i ↦ B i ^ 2 / w i)
    (x : X) : StrongDual ℝ (WeightedL2Space ι w) :=
  WeightedL2Space.functionalCLM hw (fun i ↦ mode i x) <|
    hsum.of_nonneg_of_le (fun i ↦ div_nonneg (sq_nonneg _) (hw i).le) fun i ↦
      div_le_div_of_nonneg_right
        (by rw [← sq_abs (mode i x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hmode i x) 2)
        (hw i).le

@[simp, grind =]
theorem sobolevEvalCLM_apply {ι X : Type*} {w B : ι → ℝ} (hw : ∀ i, 0 < w i)
    (mode : ι → X → ℝ) (hmode : ∀ i x, |mode i x| ≤ B i) (hsum : Summable fun i ↦ B i ^ 2 / w i)
    (x : X) (f : WeightedL2Space ι w) :
    sobolevEvalCLM hw mode hmode hsum x f = ∑' i, f.coeff i * mode i x := by
  rw [sobolevEvalCLM, WeightedL2Space.functionalCLM_apply]
  exact tsum_congr fun i ↦ mul_comm _ _

/-- Operator-norm bound `‖sobolevEvalCLM x‖ ≤ √(∑' i, B i ^ 2 / w i)` uniformly in `x : X`. -/
theorem norm_sobolevEvalCLM_le {ι X : Type*} {w B : ι → ℝ} (hw : ∀ i, 0 < w i)
    (mode : ι → X → ℝ) (hmode : ∀ i x, |mode i x| ≤ B i) (hsum : Summable fun i ↦ B i ^ 2 / w i)
    (x : X) :
    ‖sobolevEvalCLM hw mode hmode hsum x‖ ≤ Real.sqrt (∑' i, B i ^ 2 / w i) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f ↦ ?_
  rw [Real.norm_eq_abs, sobolevEvalCLM_apply]
  exact (sobolev_sup_bound hw mode hmode hsum f x).2

/-- **Compact-quotient dual evaluation bound ($r > d / 2$)**: when
$|\mathrm{mode}_k(x)| \le C_0 (1 + k)^{(d - 1) / 2}$ and $r > d / 2$, there exists $C > 0$ such
that the continuous point-evaluation functionals on `SobolevSeq (fun k ↦ (1 + k) ^ (2 * r))`
satisfy `‖eval_x‖ ≤ C` uniformly in `x : X`. -/
theorem exists_sobolevEvalCLM_norm_le_of_gt_half_dim {X : Type*} {d : ℕ} {r C₀ : ℝ}
    (hr : (d : ℝ) / 2 < r) (mode : ℕ → X → ℝ)
    (hmode : ∀ k x, |mode k x| ≤ C₀ * (1 + (k : ℝ)) ^ (((d : ℝ) - 1) / 2)) :
    ∃ (hsum : Summable fun k : ℕ ↦
        (C₀ * (1 + (k : ℝ)) ^ (((d : ℝ) - 1) / 2)) ^ 2 / (1 + (k : ℝ)) ^ (2 * r)),
      ∃ C > 0, ∀ x : X,
        ‖sobolevEvalCLM (fun k ↦ Real.rpow_pos_of_pos (by positivity) _) mode hmode hsum x‖ ≤
          C := by
  have hgt : (1 : ℝ) < 2 * r - (d : ℝ) + 1 := by linarith
  have hp : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-(2 * r - (d : ℝ) + 1)) :=
    ((Real.summable_nat_rpow_inv.mpr hgt).comp_injective Nat.succ_injective).congr fun k ↦ by
      rw [Function.comp_apply, Real.rpow_neg (Nat.cast_nonneg _)]
  have hsum : Summable fun k : ℕ ↦
      (C₀ * (1 + (k : ℝ)) ^ (((d : ℝ) - 1) / 2)) ^ 2 / (1 + (k : ℝ)) ^ (2 * r) := by
    refine (hp.mul_left (C₀ ^ 2)).congr fun k ↦ ?_
    rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ)) ^ (((d : ℝ) - 1) / 2)) 2,
      ← Real.rpow_mul (by positivity), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero,
      mul_div_assoc, ← Real.rpow_sub (by positivity), Nat.cast_add, Nat.cast_one,
      add_comm (k : ℝ) 1]
    congr 2; ring
  let C : ℝ := Real.sqrt (∑' k : ℕ,
    (C₀ * (1 + (k : ℝ)) ^ (((d : ℝ) - 1) / 2)) ^ 2 / (1 + (k : ℝ)) ^ (2 * r)) + 1
  refine ⟨hsum, C, by positivity, fun x ↦ ?_⟩
  exact (norm_sobolevEvalCLM_le _ mode hmode hsum x).trans (by dsimp [C]; linarith)

end SobolevScale

/-! ### Zhang's Sobolev restriction series and canonical right-inverse section -/

section ZhangRestrictionSeries

/-- Summability criterion for shifted power series $\sum_m (1 + m)^p$. -/
theorem summable_one_add_nat_rpow_iff (p : ℝ) :
    (Summable fun m : ℕ ↦ (1 + (m : ℝ)) ^ p) ↔ p < -1 := by
  let f : ℕ → ℝ := fun m ↦ (m : ℝ) ^ p
  have heq : (fun m : ℕ ↦ (1 + (m : ℝ)) ^ p) = fun m : ℕ ↦ f (m + 1) := by
    ext m; dsimp [f]; rw [Nat.cast_add, Nat.cast_one, add_comm]
  rw [heq, summable_nat_add_iff 1, Real.summable_nat_rpow]

/-- Mean-value upper bound $(x + 1)^{-(p + 1)} \le (x^{-p} - (x + 1)^{-p}) / p$ ($x, p > 0$). -/
theorem rpow_neg_add_one_le_sub_rpow {x p : ℝ} (hx : 0 < x) (hp : 0 < p) :
    (x + 1) ^ (-(p + 1)) ≤ (x ^ (-p) - (x + 1) ^ (-p)) / p := by
  let g : ℝ → ℝ := fun t ↦ t ^ (-p)
  have hcont : ContinuousOn g (Set.Icc x (x + 1)) := fun t ht ↦
    (continuousAt_id.rpow continuousAt_const
      (Or.inl (lt_of_lt_of_le hx ht.1).ne')).continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo x (x + 1), HasDerivAt g (1 * -p * t ^ (-p - 1)) t := fun t ht ↦
    (hasDerivAt_id t).rpow_const (p := -p) (Or.inl (lt_of_lt_of_le hx ht.1.le).ne')
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g (fun t ↦ 1 * -p * t ^ (-p - 1))
    (by linarith : x < x + 1) hcont hderiv
  rw [show x + 1 - x = 1 by ring, div_one] at hslope
  have hc_pos : 0 < c := lt_of_lt_of_le hx hc.1.le
  have hc_le : (x + 1) ^ (-(p + 1)) ≤ c ^ (-p - 1) := by
    rw [show -p - 1 = -(p + 1) by ring]
    exact Real.rpow_le_rpow_of_nonpos hc_pos hc.2.le (by linarith)
  rw [le_div_iff₀ hp]
  have hmul := mul_le_mul_of_nonneg_right hc_le hp.le
  dsimp only [g] at hslope; linarith

/-- Parity-filtered squared Sobolev operator norm $\|\mathrm{Res}_{m, l}\|_{\mathrm{op}}^2$ of the
mode restriction map $\mathcal{W}_m \to \mathcal{V}_l$ from $W^s_G(\mathcal{H}_{-\nu})$ to
$W^s_H(\mathcal{H}^\flat_{1 / 2 - \nu})$: equal to `resNormSqSobolev n ν s m l` when $l \le m$ and
$m - l$ is even, and $0$ otherwise. -/
@[expose]
def resModeNormSq (n : ℕ) (ν s : ℝ) (m l : ℕ) : ℝ :=
  if l ≤ m ∧ Even (m - l) then resNormSqSobolev n ν s m l else 0

/-- Definitional unfolding of `PaperLib.Representation.resModeNormSq`. -/
theorem resModeNormSq_def (n : ℕ) (ν s : ℝ) (m l : ℕ) :
    resModeNormSq n ν s m l = if l ≤ m ∧ Even (m - l) then resNormSqSobolev n ν s m l else 0 := rfl

/-- Modewise Sobolev operator norm $\|\mathrm{Res}_{m, l}\|_{\mathrm{op}} =
\sqrt{\mathrm{resModeNormSq}(n, \nu, s, m, l)}$. -/
@[expose]
def resModeNorm (n : ℕ) (ν s : ℝ) (m l : ℕ) : ℝ := Real.sqrt (resModeNormSq n ν s m l)

/-- Definitional unfolding of `PaperLib.Representation.resModeNorm`. -/
theorem resModeNorm_def (n : ℕ) (ν s : ℝ) (m l : ℕ) :
    resModeNorm n ν s m l = Real.sqrt (resModeNormSq n ν s m l) := rfl

@[simp, grind =]
theorem resModeNormSq_add_two_mul (n : ℕ) (ν s : ℝ) (l k : ℕ) :
    resModeNormSq n ν s (l + 2 * k) l = resNormSqSobolev n ν s (l + 2 * k) l := by
  simp [resModeNormSq_def]

theorem resModeNormSq_eq_zero_of_not (n : ℕ) (ν s : ℝ) {m l : ℕ}
    (h : ¬ (l ≤ m ∧ Even (m - l))) : resModeNormSq n ν s m l = 0 := by
  simp [resModeNormSq_def, h]

/-- Positivity of `resNormSqSobolev` for $n \ge 3$, $\nu \in (\rho^\flat_n, \rho_n)$,
$s \in \mathbb{R}$, and $l \le m$. -/
theorem resNormSqSobolev_pos {n m l : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n) (s : ℝ)
    (hlm : l ≤ m) : 0 < resNormSqSobolev n ν s m l := by
  obtain ⟨c₁, hc₁, _, _, h⟩ := exists_resNormSqSobolev_asymp hn hν_low hν_high s
  have hml : (0 : ℝ) < (m : ℝ) - (l : ℝ) + 1 := by
    have : (l : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hlm; linarith
  exact lt_of_lt_of_le (by positivity) (h m l hlm).1

theorem resModeNormSq_nonneg {n : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n) (s : ℝ)
    (m l : ℕ) : 0 ≤ resModeNormSq n ν s m l := by
  rw [resModeNormSq_def]; split_ifs with h
  · exact (resNormSqSobolev_pos hn hν_low hν_high s h.1).le
  · exact le_rfl

@[grind =]
theorem resModeNorm_sq {n : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n) (s : ℝ)
    (m l : ℕ) : resModeNorm n ν s m l ^ 2 = resModeNormSq n ν s m l :=
  Real.sq_sqrt (resModeNormSq_nonneg hn hν_low hν_high s m l)

/-- Reindexing identity $\sum_m \|\mathrm{Res}_{m, l}\|_{\mathrm{op}}^2 =
\sum_k \mathrm{resNormSqSobolev}(n, \nu, s, l + 2k, l)$. -/
theorem tsum_resModeNormSq_eq_tsum_even (n : ℕ) (ν s : ℝ) (l : ℕ) :
    (∑' m : ℕ, resModeNormSq n ν s m l) = ∑' k : ℕ, resNormSqSobolev n ν s (l + 2 * k) l := by
  have hinj : Function.Injective (fun k : ℕ ↦ l + 2 * k) := fun k₁ k₂ h ↦ by dsimp at h; omega
  have hsupp : Function.support (fun m : ℕ ↦ resModeNormSq n ν s m l) ⊆
      Set.range (fun k : ℕ ↦ l + 2 * k) := by
    intro m hm; rw [Function.mem_support] at hm; by_contra hnot; apply hm
    refine resModeNormSq_eq_zero_of_not n ν s fun ⟨_, k, hk⟩ ↦ hnot ⟨k, ?_⟩
    dsimp; omega
  rw [← Function.Injective.tsum_eq hinj hsupp]
  exact tsum_congr fun k ↦ resModeNormSq_add_two_mul n ν s l k

/-- Explicit model series term at even shift $m = l + 2 k$:
$$\frac{(1 + l)^{2\nu + 2s - 1}}{(1 + l + 2k)^{2\nu + 2s}}
  \frac{1 + l + 2k}{(1 + 2l + 2k)^{1 / 2} (1 + 2k)^{1 / 2}}.$$ -/
@[expose]
def resSeriesTerm (ν s : ℝ) (l k : ℕ) : ℝ :=
  ((1 + (l : ℝ)) ^ (2 * ν + 2 * s - 1) / (1 + (l : ℝ) + 2 * (k : ℝ)) ^ (2 * ν + 2 * s)) *
    ((1 + (l : ℝ) + 2 * (k : ℝ)) /
      ((1 + 2 * (l : ℝ) + 2 * (k : ℝ)) ^ ((1 : ℝ) / 2) * (1 + 2 * (k : ℝ)) ^ ((1 : ℝ) / 2)))

/-- Definitional unfolding of `PaperLib.Representation.resSeriesTerm`. -/
theorem resSeriesTerm_def (ν s : ℝ) (l k : ℕ) :
    resSeriesTerm ν s l k =
      ((1 + (l : ℝ)) ^ (2 * ν + 2 * s - 1) / (1 + (l : ℝ) + 2 * (k : ℝ)) ^ (2 * ν + 2 * s)) *
        ((1 + (l : ℝ) + 2 * (k : ℝ)) /
          ((1 + 2 * (l : ℝ) + 2 * (k : ℝ)) ^ ((1 : ℝ) / 2) *
            (1 + 2 * (k : ℝ)) ^ ((1 : ℝ) / 2))) := rfl

theorem resSeriesTerm_pos (ν s : ℝ) (l k : ℕ) : 0 < resSeriesTerm ν s l k := by
  rw [resSeriesTerm_def]; positivity

theorem resSeriesTerm_eq_div_sqrt (ν s : ℝ) (l k : ℕ) :
    resSeriesTerm ν s l k =
      ((1 + (l : ℝ)) ^ (2 * ν + 2 * s - 1) / (1 + (l : ℝ) + 2 * (k : ℝ)) ^ (2 * ν + 2 * s - 1)) /
        (Real.sqrt (1 + 2 * (l : ℝ) + 2 * (k : ℝ)) * Real.sqrt (1 + 2 * (k : ℝ))) := by
  rw [resSeriesTerm_def]
  have hlk_pos : (0 : ℝ) < 1 + (l : ℝ) + 2 * (k : ℝ) := by positivity
  have hpow : (1 + (l : ℝ) + 2 * (k : ℝ)) ^ (2 * ν + 2 * s) =
      (1 + (l : ℝ) + 2 * (k : ℝ)) ^ (2 * ν + 2 * s - 1) * (1 + (l : ℝ) + 2 * (k : ℝ)) := by
    conv_lhs => rw [show 2 * ν + 2 * s = (2 * ν + 2 * s - 1) + 1 by ring,
      Real.rpow_add hlk_pos, Real.rpow_one]
  rw [hpow, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
  have hne1 := hlk_pos.ne'
  have hne2 := (Real.rpow_pos_of_pos hlk_pos (2 * ν + 2 * s - 1)).ne'
  field_simp [hne1, hne2]

private lemma resSeriesTerm_le_rpow {ν s : ℝ} (hνs : 1 / 2 ≤ ν + s) (l k : ℕ) :
    resSeriesTerm ν s l k ≤
      (1 + (l : ℝ)) ^ (2 * ν + 2 * s - 1) * (1 + (k : ℝ)) ^ (-(2 * ν + 2 * s)) := by
  rw [resSeriesTerm_eq_div_sqrt]
  have hp : 0 ≤ 2 * ν + 2 * s - 1 := by linarith
  have hk_pos : (0 : ℝ) < 1 + (k : ℝ) := by positivity
  have hrpow_ge : (1 + (k : ℝ)) ^ (2 * ν + 2 * s - 1) ≤
      (1 + (l : ℝ) + 2 * (k : ℝ)) ^ (2 * ν + 2 * s - 1) :=
    Real.rpow_le_rpow hk_pos.le (by linarith) hp
  have hsqrt_prod : 1 + (k : ℝ) ≤
      Real.sqrt (1 + 2 * (l : ℝ) + 2 * (k : ℝ)) * Real.sqrt (1 + 2 * (k : ℝ)) := by
    calc 1 + (k : ℝ) = Real.sqrt (1 + (k : ℝ)) * Real.sqrt (1 + (k : ℝ)) :=
          (Real.mul_self_sqrt hk_pos.le).symm
      _ ≤ _ := mul_le_mul (Real.sqrt_le_sqrt (by linarith)) (Real.sqrt_le_sqrt (by linarith))
          (by positivity) (by positivity)
  refine (div_le_div₀ (by positivity)
    (div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hk_pos _) hrpow_ge)
    hk_pos hsqrt_prod).trans_eq ?_
  rw [div_div, show (1 + (k : ℝ)) ^ (2 * ν + 2 * s - 1) * (1 + (k : ℝ)) =
      (1 + (k : ℝ)) ^ (2 * ν + 2 * s) by
    conv_rhs => rw [show 2 * ν + 2 * s = (2 * ν + 2 * s - 1) + 1 by ring,
      Real.rpow_add hk_pos, Real.rpow_one],
    div_eq_mul_inv, ← Real.rpow_neg hk_pos.le]

/-- Summability of `resSeriesTerm ν s l` when $\nu + s > 1 / 2$. -/
theorem summable_resSeriesTerm {ν s : ℝ} (hνs : 1 / 2 < ν + s) (l : ℕ) :
    Summable (resSeriesTerm ν s l) := by
  have hp : Summable fun k : ℕ ↦ (1 + (k : ℝ)) ^ (-(2 * ν + 2 * s)) := by
    rw [summable_one_add_nat_rpow_iff]; linarith
  exact (hp.mul_left _).of_nonneg_of_le (fun k ↦ (resSeriesTerm_pos ν s l k).le)
    (resSeriesTerm_le_rpow hνs.le l)

/-- Uniform positive lower bound on $\sum_k \mathrm{resSeriesTerm}(\nu, s, l, k)$ independent of
$l \in \mathbb{N}$ ($\nu + s > 1 / 2$). -/
theorem tsum_resSeriesTerm_ge {ν s : ℝ} (hνs : 1 / 2 < ν + s) (l : ℕ) :
    (5 : ℝ) ^ (-(2 * ν + 2 * s - 1)) / 6 ≤ ∑' k : ℕ, resSeriesTerm ν s l k := by
  have hsum := summable_resSeriesTerm hνs l
  have hp : 0 ≤ 2 * ν + 2 * s - 1 := by linarith
  have hterm : ∀ k ∈ Finset.Icc l (2 * l),
      (5 : ℝ) ^ (-(2 * ν + 2 * s - 1)) / (6 * (1 + (l : ℝ))) ≤ resSeriesTerm ν s l k := by
    intro k hk; rw [resSeriesTerm_eq_div_sqrt]
    have hk2l : (k : ℝ) ≤ 2 * (l : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hk).2
    have hnum : (5 : ℝ) ^ (-(2 * ν + 2 * s - 1)) ≤ (1 + (l : ℝ)) ^ (2 * ν + 2 * s - 1) /
        (1 + (l : ℝ) + 2 * (k : ℝ)) ^ (2 * ν + 2 * s - 1) := by
      rw [Real.rpow_neg (by positivity), inv_eq_one_div,
        div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos (by positivity) _), one_mul,
        ← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) hp
    have hden : Real.sqrt (1 + 2 * (l : ℝ) + 2 * (k : ℝ)) * Real.sqrt (1 + 2 * (k : ℝ)) ≤
        6 * (1 + (l : ℝ)) := by
      have hs1 : Real.sqrt (1 + 2 * (l : ℝ) + 2 * (k : ℝ)) ≤ 3 * Real.sqrt (1 + (l : ℝ)) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
      have hs2 : Real.sqrt (1 + 2 * (k : ℝ)) ≤ 2 * Real.sqrt (1 + (l : ℝ)) :=
        Real.sqrt_le_iff.mpr ⟨by positivity, by
          rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith⟩
      calc _ ≤ (3 * Real.sqrt (1 + (l : ℝ))) * (2 * Real.sqrt (1 + (l : ℝ))) :=
            mul_le_mul hs1 hs2 (by positivity) (by positivity)
        _ = 6 * (Real.sqrt (1 + (l : ℝ)) * Real.sqrt (1 + (l : ℝ))) := by ring
        _ = 6 * (1 + (l : ℝ)) := by rw [Real.mul_self_sqrt (by positivity)]
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  have hcard : ((Finset.Icc l (2 * l)).card : ℝ) = 1 + (l : ℝ) := by
    rw [Nat.card_Icc, show 2 * l + 1 - l = 1 + l by omega]; push_cast; ring
  have hl1 : (1 : ℝ) + (l : ℝ) ≠ 0 := by positivity
  calc (5 : ℝ) ^ (-(2 * ν + 2 * s - 1)) / 6
      = (1 + (l : ℝ)) * ((5 : ℝ) ^ (-(2 * ν + 2 * s - 1)) / (6 * (1 + (l : ℝ)))) := by
          field_simp [hl1]
    _ = ∑ _k ∈ Finset.Icc l (2 * l),
          ((5 : ℝ) ^ (-(2 * ν + 2 * s - 1)) / (6 * (1 + (l : ℝ)))) := by
          rw [Finset.sum_const, nsmul_eq_mul, hcard]
    _ ≤ ∑ k ∈ Finset.Icc l (2 * l), resSeriesTerm ν s l k := Finset.sum_le_sum hterm
    _ ≤ ∑' k : ℕ, resSeriesTerm ν s l k :=
          hsum.sum_le_tsum _ fun k _ ↦ (resSeriesTerm_pos ν s l k).le

/-- Uniform upper bound $\sum_k \mathrm{resSeriesTerm}(\nu, s, l, k) \le 2 + (2\nu + 2s - 1)^{-1}$
independent of $l \in \mathbb{N}$ ($\nu + s > 1 / 2$). -/
theorem tsum_resSeriesTerm_le {ν s : ℝ} (hνs : 1 / 2 < ν + s) (l : ℕ) :
    (∑' k : ℕ, resSeriesTerm ν s l k) ≤ 2 + 1 / (2 * ν + 2 * s - 1) := by
  have hsum := summable_resSeriesTerm hνs l
  rw [← hsum.sum_add_tsum_nat_add (l + 1)]
  have hhead : ∑ k ∈ Finset.range (l + 1), resSeriesTerm ν s l k ≤ 2 := by
    have hsqrt_pos : 0 < Real.sqrt (1 + (l : ℝ)) := Real.sqrt_pos.mpr (by positivity)
    have hstep : ∀ k : ℕ, resSeriesTerm ν s l k ≤
        (1 / Real.sqrt (1 + (l : ℝ))) * (2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))) := by
      intro k; rw [resSeriesTerm_eq_div_sqrt]
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hnum : (1 + (l : ℝ)) ^ (2 * ν + 2 * s - 1) /
          (1 + (l : ℝ) + 2 * (k : ℝ)) ^ (2 * ν + 2 * s - 1) ≤ 1 := by
        rw [div_le_one (Real.rpow_pos_of_pos (by positivity) _)]
        exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
      have hsqk : 1 / Real.sqrt (1 + 2 * (k : ℝ)) ≤
          2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by
        have hsum_pos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ) := by positivity
        have hdiff : Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ) =
            1 / (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) := by
          rw [eq_div_iff hsum_pos.ne']
          calc (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) *
                (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ))
              = Real.sqrt ((k : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) -
                  Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ) := by ring
            _ = 1 := by rw [Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt hk0]; ring
        calc 1 / Real.sqrt (1 + 2 * (k : ℝ)) ≤ 1 / Real.sqrt ((k : ℝ) + 1) :=
              one_div_le_one_div_of_le (Real.sqrt_pos.mpr (by positivity))
                (Real.sqrt_le_sqrt (by linarith))
          _ = 2 * (1 / (2 * Real.sqrt ((k : ℝ) + 1))) := by
              have hne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := by positivity
              field_simp [hne]
          _ ≤ 2 * (1 / (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ))) :=
              mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hsum_pos
                (by linarith [Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]))
                (by positivity)
          _ = 2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) := by rw [← hdiff]
      calc _ ≤ 1 / (Real.sqrt (1 + (l : ℝ)) * Real.sqrt (1 + 2 * (k : ℝ))) :=
            div_le_div₀ zero_le_one hnum (by positivity)
              (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (by positivity))
        _ = (1 / Real.sqrt (1 + (l : ℝ))) * (1 / Real.sqrt (1 + 2 * (k : ℝ))) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left hsqk (by positivity)
    calc ∑ k ∈ Finset.range (l + 1), resSeriesTerm ν s l k
        ≤ ∑ k ∈ Finset.range (l + 1), (1 / Real.sqrt (1 + (l : ℝ))) *
            (2 * (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ))) :=
          Finset.sum_le_sum fun k _ ↦ hstep k
      _ = (1 / Real.sqrt (1 + (l : ℝ))) * (2 * ∑ k ∈ Finset.range (l + 1),
            (Real.sqrt (((k + 1 : ℕ) : ℝ)) - Real.sqrt (k : ℝ))) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
          congr 2; refine Finset.sum_congr rfl fun k _ ↦ by push_cast; rfl
      _ = 2 := by
          rw [Finset.sum_range_sub (fun k : ℕ ↦ Real.sqrt (k : ℝ)) (l + 1)]
          push_cast; simp only [Real.sqrt_zero, sub_zero, add_comm (l : ℝ) 1]
          have hne := hsqrt_pos.ne'; field_simp [hne]
  have htail : (∑' j : ℕ, resSeriesTerm ν s l (j + (l + 1))) ≤ 1 / (2 * ν + 2 * s - 1) := by
    set p : ℝ := 2 * ν + 2 * s - 1
    have hp : 0 < p := by dsimp [p]; linarith
    refine Real.tsum_le_of_sum_range_le (fun j ↦ (resSeriesTerm_pos ν s l _).le) fun M ↦ ?_
    let F : ℕ → ℝ := fun j ↦ (1 + (l : ℝ) + (j : ℝ)) ^ (-p)
    have hst : ∀ j : ℕ, resSeriesTerm ν s l (j + (l + 1)) ≤
        ((1 + (l : ℝ)) ^ p / p) * (F j - F (j + 1)) := by
      intro j
      have hx : 0 < 1 + (l : ℝ) + (j : ℝ) := by positivity
      calc resSeriesTerm ν s l (j + (l + 1))
          ≤ (1 + (l : ℝ)) ^ p * (1 + ((j + (l + 1) : ℕ) : ℝ)) ^ (-(2 * ν + 2 * s)) :=
            resSeriesTerm_le_rpow hνs.le l (j + (l + 1))
        _ = (1 + (l : ℝ)) ^ p * ((1 + (l : ℝ) + (j : ℝ)) + 1) ^ (-(p + 1)) := by
            congr 1; congr 1
            · push_cast; ring
            · dsimp [p]; ring
        _ ≤ (1 + (l : ℝ)) ^ p * ((F j - F (j + 1)) / p) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa [F, add_assoc, add_comm, add_left_comm] using rpow_neg_add_one_le_sub_rpow hx hp
        _ = ((1 + (l : ℝ)) ^ p / p) * (F j - F (j + 1)) := by ring
    have hFM : 0 < F M := by dsimp [F]; positivity
    calc ∑ j ∈ Finset.range M, resSeriesTerm ν s l (j + (l + 1))
        ≤ ∑ j ∈ Finset.range M, ((1 + (l : ℝ)) ^ p / p) * (F j - F (j + 1)) :=
          Finset.sum_le_sum fun j _ ↦ hst j
      _ = ((1 + (l : ℝ)) ^ p / p) * (F 0 - F M) := by
          rw [← Finset.mul_sum, Finset.sum_range_sub' F M]
      _ ≤ ((1 + (l : ℝ)) ^ p / p) * F 0 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = 1 / p := by
          dsimp [F]; rw [Nat.cast_zero, add_zero, div_mul_eq_mul_div,
            ← Real.rpow_add (by positivity), add_neg_cancel, Real.rpow_zero]
  exact add_le_add hhead htail

/-- Total squared Sobolev restriction norm
`∑' m, resModeNormSq n ν s m l` at a fixed $K^\flat$-weight $l \in \mathbb{N}$. -/
@[expose]
def resTotalNormSq (n : ℕ) (ν s : ℝ) (l : ℕ) : ℝ := ∑' m : ℕ, resModeNormSq n ν s m l

/-- Definitional unfolding of `PaperLib.Representation.resTotalNormSq`. -/
theorem resTotalNormSq_def (n : ℕ) (ν s : ℝ) (l : ℕ) :
    resTotalNormSq n ν s l = ∑' m : ℕ, resModeNormSq n ν s m l := rfl

/-- Infimum $\inf_{l \in \mathbb{N}} \sum_{m = 0}^\infty \|\mathrm{Res}_{m, l}\|_{\mathrm{op}}^2$
of the modewise total squared restriction norms. -/
@[expose]
def resInfNormSq (n : ℕ) (ν s : ℝ) : ℝ := ⨅ l : ℕ, resTotalNormSq n ν s l

/-- Supremum $\sup_{l \in \mathbb{N}} \sum_{m = 0}^\infty \|\mathrm{Res}_{m, l}\|_{\mathrm{op}}^2$
of the modewise total squared restriction norms. -/
@[expose]
def resSupNormSq (n : ℕ) (ν s : ℝ) : ℝ := ⨆ l : ℕ, resTotalNormSq n ν s l

/-- Definitional unfolding of `PaperLib.Representation.resInfNormSq`. -/
theorem resInfNormSq_def (n : ℕ) (ν s : ℝ) :
    resInfNormSq n ν s = ⨅ l : ℕ, resTotalNormSq n ν s l := rfl

/-- Definitional unfolding of `PaperLib.Representation.resSupNormSq`. -/
theorem resSupNormSq_def (n : ℕ) (ν s : ℝ) :
    resSupNormSq n ν s = ⨆ l : ℕ, resTotalNormSq n ν s l := rfl

/-- Summability of `resModeNormSq n ν s · l` for $n \ge 3$, $\nu \in (\rho^\flat_n, \rho_n)$, and
$\nu + s > 1 / 2$ (in particular for all $s \ge 0$). -/
theorem summable_resModeNormSq {n : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n)
    {s : ℝ} (hνs : 1 / 2 < ν + s) (l : ℕ) :
    Summable fun m : ℕ ↦ resModeNormSq n ν s m l := by
  obtain ⟨_, _, c₂, _, h⟩ := exists_resNormSqSobolev_asymp hn hν_low hν_high s
  have hinj : Function.Injective (fun k : ℕ ↦ l + 2 * k) := fun k₁ k₂ heq ↦ by dsimp at heq; omega
  have hseven : Summable fun k : ℕ ↦ resNormSqSobolev n ν s (l + 2 * k) l := by
    refine ((summable_resSeriesTerm hνs l).mul_left c₂).of_nonneg_of_le
      (fun k ↦ (resNormSqSobolev_pos hn hν_low hν_high s (Nat.le_add_right l (2 * k))).le)
      fun k ↦ (h (l + 2 * k) l (Nat.le_add_right l (2 * k))).2.trans_eq ?_
    rw [resSeriesTerm_def]; push_cast; congr 1; congr 1
    · congr 2; ring
    · congr 1
      · ring
      · congr 1 <;> (congr 1; ring)
  have hcomp : (fun m : ℕ ↦ resModeNormSq n ν s m l) ∘ (fun k : ℕ ↦ l + 2 * k) =
      fun k : ℕ ↦ resNormSqSobolev n ν s (l + 2 * k) l := by
    ext k; exact resModeNormSq_add_two_mul n ν s l k
  rw [← hcomp] at hseven
  refine (hinj.summable_iff ?_).mp hseven
  intro m hm; refine resModeNormSq_eq_zero_of_not n ν s fun ⟨_, k, hk⟩ ↦ hm ⟨k, ?_⟩
  dsimp; omega

/-- Uniform two-sided bounds $c_1 \le \sum_m \|\mathrm{Res}_{m, l}\|_{\mathrm{op}}^2 \le c_2$
independent of $l \in \mathbb{N}$ ($n \ge 3$, $\nu \in (\rho^\flat_n, \rho_n)$,
$\nu + s > 1 / 2$). -/
theorem exists_tsum_resModeNormSq_bounds {n : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n)
    {s : ℝ} (hνs : 1 / 2 < ν + s) :
    ∃ c₁ > 0, ∃ c₂ > 0, ∀ l : ℕ,
      c₁ ≤ resTotalNormSq n ν s l ∧ resTotalNormSq n ν s l ≤ c₂ := by
  obtain ⟨a₁, ha₁, a₂, ha₂, ha⟩ := exists_resNormSqSobolev_asymp hn hν_low hν_high s
  let b₁ : ℝ := (5 : ℝ) ^ (-(2 * ν + 2 * s - 1)) / 6
  let b₂ : ℝ := 2 + 1 / (2 * ν + 2 * s - 1)
  have hb₁ : 0 < b₁ := by dsimp [b₁]; positivity
  have hpos_p : 0 < 2 * ν + 2 * s - 1 := by linarith
  have hb₂ : 0 < b₂ := by dsimp [b₂]; positivity
  refine ⟨a₁ * b₁, mul_pos ha₁ hb₁, a₂ * b₂, mul_pos ha₂ hb₂, fun l ↦ ?_⟩
  rw [resTotalNormSq_def, tsum_resModeNormSq_eq_tsum_even]
  have hmod := summable_resSeriesTerm hνs l
  have hterm_eq : ∀ k : ℕ, ((1 + (l : ℝ)) ^ (2 * ν + 2 * s - 1) /
      (1 + ((l + 2 * k : ℕ) : ℝ)) ^ (2 * ν + 2 * s)) *
      ((((l + 2 * k : ℕ) : ℝ) + 1) / (((((l + 2 * k : ℕ) : ℝ) + (l : ℝ) + 1) ^ ((1 : ℝ) / 2)) *
        ((((l + 2 * k : ℕ) : ℝ) - (l : ℝ) + 1) ^ ((1 : ℝ) / 2)))) = resSeriesTerm ν s l k := by
    intro k; rw [resSeriesTerm_def]; push_cast; congr 1
    · congr 2; ring
    · congr 1
      · ring
      · congr 1 <;> (congr 1; ring)
  have hsob : Summable fun k : ℕ ↦ resNormSqSobolev n ν s (l + 2 * k) l :=
    (hmod.mul_left a₂).of_nonneg_of_le
      (fun k ↦ (resNormSqSobolev_pos hn hν_low hν_high s (Nat.le_add_right l (2 * k))).le)
      fun k ↦ (ha (l + 2 * k) l (Nat.le_add_right l (2 * k))).2.trans_eq (by rw [hterm_eq k])
  refine ⟨?_, ?_⟩
  · calc a₁ * b₁ ≤ a₁ * ∑' k : ℕ, resSeriesTerm ν s l k :=
          mul_le_mul_of_nonneg_left (tsum_resSeriesTerm_ge hνs l) ha₁.le
      _ = ∑' k : ℕ, a₁ * resSeriesTerm ν s l k := tsum_mul_left.symm
      _ ≤ ∑' k : ℕ, resNormSqSobolev n ν s (l + 2 * k) l :=
          Summable.tsum_le_tsum
            (fun k ↦ by rw [← hterm_eq k]; exact (ha _ l (Nat.le_add_right l (2 * k))).1)
            (hmod.mul_left a₁) hsob
  · calc ∑' k : ℕ, resNormSqSobolev n ν s (l + 2 * k) l
        ≤ ∑' k : ℕ, a₂ * resSeriesTerm ν s l k :=
          Summable.tsum_le_tsum
            (fun k ↦ by rw [← hterm_eq k]; exact (ha _ l (Nat.le_add_right l (2 * k))).2)
            hsob (hmod.mul_left a₂)
      _ = a₂ * ∑' k : ℕ, resSeriesTerm ν s l k := tsum_mul_left
      _ ≤ a₂ * b₂ := mul_le_mul_of_nonneg_left (tsum_resSeriesTerm_le hνs l) ha₂.le

/-- **Uniform restriction-series bounds**: for $n \ge 3$, $\nu \in (\rho^\flat_n, \rho_n)$, and
$\nu + s > 1 / 2$ (equivalently $s > 1 / 2 - \nu$), there exists $C > 1$ such that
$C^{-1} \le \inf_l \sum_m \|\mathrm{Res}_{m, l}\|_{\mathrm{op}}^2 \le
\sup_l \sum_m \|\mathrm{Res}_{m, l}\|_{\mathrm{op}}^2 \le C$. -/
theorem exists_const_gt_one_inf_sup_tsum_resModeNormSq {n : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n)
    {s : ℝ} (hνs : 1 / 2 < ν + s) :
    ∃ C : ℝ, 1 < C ∧ C⁻¹ ≤ resInfNormSq n ν s ∧
      resInfNormSq n ν s ≤ resSupNormSq n ν s ∧ resSupNormSq n ν s ≤ C := by
  obtain ⟨c₁, hc₁, c₂, _, h⟩ := exists_tsum_resModeNormSq_bounds hn hν_low hν_high hνs
  let C : ℝ := max 2 (max c₁⁻¹ c₂)
  have hC1 : 1 < C := lt_of_lt_of_le one_lt_two (le_max_left _ _)
  have hc₁_inv : c₁⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc₂_le : c₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC_inv : C⁻¹ ≤ c₁ := by simpa using inv_anti₀ (inv_pos.mpr hc₁) hc₁_inv
  have hbdd_lo : BddBelow (Set.range (resTotalNormSq n ν s)) :=
    ⟨c₁, by rintro _ ⟨l, rfl⟩; exact (h l).1⟩
  have hbdd_hi : BddAbove (Set.range (resTotalNormSq n ν s)) :=
    ⟨c₂, by rintro _ ⟨l, rfl⟩; exact (h l).2⟩
  refine ⟨C, hC1, le_ciInf fun l ↦ hC_inv.trans (h l).1, ?_,
    ciSup_le fun l ↦ (h l).2.trans hc₂_le⟩
  exact (ciInf_le hbdd_lo 0).trans (le_ciSup hbdd_hi 0)

theorem resTotalNormSq_pos {n : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n)
    {s : ℝ} (hνs : 1 / 2 < ν + s) (l : ℕ) : 0 < resTotalNormSq n ν s l := by
  obtain ⟨c₁, hc₁, _, _, h⟩ := exists_tsum_resModeNormSq_bounds hn hν_low hν_high hνs
  exact lt_of_lt_of_le hc₁ (h l).1

/-- Infinite-series Cauchy–Schwarz inequality on $\ell^2(\mathbb{N}; \mathbb{R})$. -/
theorem tsum_mul_sq_le_tsum_sq_mul_tsum_sq {α w : ℕ → ℝ}
    (hα : Summable fun m : ℕ ↦ α m ^ 2) (hw : Summable fun m : ℕ ↦ w m ^ 2) :
    (∑' m : ℕ, α m * w m) ^ 2 ≤ (∑' m : ℕ, α m ^ 2) * ∑' m : ℕ, w m ^ 2 := by
  let hw1 : ∀ _ : ℕ, 0 < (1 : ℝ) := fun _ ↦ one_pos
  let hw' : Summable fun m : ℕ ↦ (1 : ℝ) * w m ^ 2 := by simpa using hw
  let f : WeightedL2Space ℕ (fun _ ↦ 1) := WeightedL2Space.ofCoeff hw1 w hw'
  have hsum_a : Summable fun m : ℕ ↦ α m ^ 2 / 1 := by simpa using hα
  have hle := ContinuousLinearMap.le_opNorm (WeightedL2Space.functionalCLM hw1 α hsum_a) f
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rw [Real.norm_eq_abs, sq_abs, WeightedL2Space.functionalCLM_apply, mul_pow,
    WeightedL2Space.norm_functionalCLM_sq, WeightedL2Space.norm_sq_eq_tsum hw1] at hsq
  simpa only [f, WeightedL2Space.coeff_ofCoeff, div_one, one_mul] using hsq

/-- Modewise restriction action $(\mathrm{Res}(w))_l = \sum_m \|\mathrm{Res}_{m, l}\|_{\mathrm{op}}
w(m, l)$. -/
@[expose]
def resActionMode (n : ℕ) (ν s : ℝ) (w : ℕ → ℕ → ℝ) (l : ℕ) : ℝ :=
  ∑' m : ℕ, resModeNorm n ν s m l * w m l

/-- Definitional unfolding of `PaperLib.Representation.resActionMode`. -/
theorem resActionMode_def (n : ℕ) (ν s : ℝ) (w : ℕ → ℕ → ℝ) (l : ℕ) :
    resActionMode n ν s w l = ∑' m : ℕ, resModeNorm n ν s m l * w m l := rfl

/-- Global Sobolev operator-norm bound $\|\mathrm{Res}(w)\|_{W^s_H}^2 \le
(\sup_l \sum_m \|\mathrm{Res}_{m, l}\|_{\mathrm{op}}^2) \sum_l \sum_m w(m, l)^2$. -/
theorem tsum_resActionMode_sq_le_sup_mul {n : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n)
    {s : ℝ} (hνs : 1 / 2 < ν + s) {w : ℕ → ℕ → ℝ}
    (hw_m : ∀ l : ℕ, Summable fun m : ℕ ↦ w m l ^ 2)
    (hw_l : Summable fun l : ℕ ↦ ∑' m : ℕ, w m l ^ 2) :
    (∑' l : ℕ, resActionMode n ν s w l ^ 2) ≤
      resSupNormSq n ν s * ∑' l : ℕ, ∑' m : ℕ, w m l ^ 2 := by
  obtain ⟨_, _, c₂, _, hb⟩ := exists_tsum_resModeNormSq_bounds hn hν_low hν_high hνs
  have hbdd : BddAbove (Set.range (resTotalNormSq n ν s)) :=
    ⟨c₂, by rintro _ ⟨l, rfl⟩; exact (hb l).2⟩
  have hmode : ∀ l : ℕ, resActionMode n ν s w l ^ 2 ≤
      resSupNormSq n ν s * ∑' m : ℕ, w m l ^ 2 := by
    intro l
    have hsum_m : Summable fun m : ℕ ↦ resModeNorm n ν s m l ^ 2 :=
      (summable_resModeNormSq hn hν_low hν_high hνs l).congr fun m ↦
        (resModeNorm_sq hn hν_low hν_high s m l).symm
    have hcs := tsum_mul_sq_le_tsum_sq_mul_tsum_sq hsum_m (hw_m l)
    have htot : (∑' m : ℕ, resModeNorm n ν s m l ^ 2) = resTotalNormSq n ν s l :=
      tsum_congr fun m ↦ resModeNorm_sq hn hν_low hν_high s m l
    rw [resActionMode_def]; rw [htot] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_right (le_ciSup hbdd l) (tsum_nonneg fun _ ↦ sq_nonneg _))
  calc (∑' l : ℕ, resActionMode n ν s w l ^ 2)
      ≤ ∑' l : ℕ, resSupNormSq n ν s * ∑' m : ℕ, w m l ^ 2 :=
        Summable.tsum_le_tsum hmode
          ((hw_l.mul_left _).of_nonneg_of_le (fun _ ↦ sq_nonneg _) hmode) (hw_l.mul_left _)
    _ = resSupNormSq n ν s * ∑' l : ℕ, ∑' m : ℕ, w m l ^ 2 := tsum_mul_left

/-- Adjoint mode vector $(\mathrm{Res}^* v_l)_m = \|\mathrm{Res}_{m, l}\|_{\mathrm{op}} v_l$. -/
@[expose]
def resAdjointMode (n : ℕ) (ν s : ℝ) (l : ℕ) (vl : ℝ) (m : ℕ) : ℝ :=
  resModeNorm n ν s m l * vl

/-- Definitional unfolding of `PaperLib.Representation.resAdjointMode`. -/
theorem resAdjointMode_def (n : ℕ) (ν s : ℝ) (l : ℕ) (vl : ℝ) (m : ℕ) :
    resAdjointMode n ν s l vl m = resModeNorm n ν s m l * vl := rfl

/-- Adjoint saturation identity $\sum_m (\mathrm{Res}^* v_l)_m^2 =
(\sum_m \|\mathrm{Res}_{m, l}\|_{\mathrm{op}}^2) v_l^2$. -/
theorem tsum_resAdjointMode_sq_eq {n : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n)
    (s : ℝ) (l : ℕ) (vl : ℝ) :
    (∑' m : ℕ, resAdjointMode n ν s l vl m ^ 2) = resTotalNormSq n ν s l * vl ^ 2 := by
  rw [resTotalNormSq_def, ← tsum_mul_right]
  refine tsum_congr fun m ↦ ?_
  rw [resAdjointMode_def, mul_pow, resModeNorm_sq hn hν_low hν_high s m l]

/-- Canonical right-inverse mode section of `resActionMode`:
`w(m, l) = (resModeNorm n ν s m l / resTotalNormSq n ν s l) * v l`. -/
@[expose]
def resRightInverseMode (n : ℕ) (ν s : ℝ) (v : ℕ → ℝ) (m l : ℕ) : ℝ :=
  (resModeNorm n ν s m l / resTotalNormSq n ν s l) * v l

/-- Definitional unfolding of `PaperLib.Representation.resRightInverseMode`. -/
theorem resRightInverseMode_def (n : ℕ) (ν s : ℝ) (v : ℕ → ℝ) (m l : ℕ) :
    resRightInverseMode n ν s v m l = (resModeNorm n ν s m l / resTotalNormSq n ν s l) * v l :=
  rfl

/-- `resRightInverseMode` is an exact modewise right inverse of `resActionMode`. -/
theorem resActionMode_resRightInverseMode {n : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n)
    {s : ℝ} (hνs : 1 / 2 < ν + s) (v : ℕ → ℝ) (l : ℕ) :
    resActionMode n ν s (resRightInverseMode n ν s v) l = v l := by
  have hpos := (resTotalNormSq_pos hn hν_low hν_high hνs l).ne'
  have heq : (fun m : ℕ ↦ resModeNorm n ν s m l * resRightInverseMode n ν s v m l) =
      fun m : ℕ ↦ resModeNormSq n ν s m l * (v l / resTotalNormSq n ν s l) := by
    ext m; rw [resRightInverseMode_def]
    calc resModeNorm n ν s m l * (resModeNorm n ν s m l / resTotalNormSq n ν s l * v l)
        = resModeNorm n ν s m l ^ 2 * (v l / resTotalNormSq n ν s l) := by ring
      _ = resModeNormSq n ν s m l * (v l / resTotalNormSq n ν s l) := by
          rw [resModeNorm_sq hn hν_low hν_high s m l]
  rw [resActionMode_def, heq, tsum_mul_right, ← resTotalNormSq_def, mul_div_cancel₀ _ hpos]

/-- Global norm bound $(\inf_k \sum_m \|\mathrm{Res}_{m, k}\|_{\mathrm{op}}^2)
\sum_l \sum_m (\mathrm{resRightInverseMode}(v)_{m, l})^2 \le \sum_l v(l)^2$ proving bounded
surjectivity and topological splitting of $\mathrm{Res}$. -/
theorem resInfNormSq_mul_double_tsum_resRightInverseMode_sq_le {n : ℕ} (hn : 3 ≤ n) {ν : ℝ}
    (hν_low : lorentzSubgroupHalfSumRoots n < ν) (hν_high : ν < lorentzHalfSumRoots n)
    {s : ℝ} (hνs : 1 / 2 < ν + s) {v : ℕ → ℝ} (hv : Summable fun l : ℕ ↦ v l ^ 2) :
    resInfNormSq n ν s * (∑' l : ℕ, ∑' m : ℕ, resRightInverseMode n ν s v m l ^ 2) ≤
      ∑' l : ℕ, v l ^ 2 := by
  obtain ⟨C, hC1, hC_lo, _, _⟩ :=
    exists_const_gt_one_inf_sup_tsum_resModeNormSq hn hν_low hν_high hνs
  have hinf_pos : 0 < resInfNormSq n ν s := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hC_lo
  obtain ⟨c₁, _, _, _, hb⟩ := exists_tsum_resModeNormSq_bounds hn hν_low hν_high hνs
  have hbdd : BddBelow (Set.range (resTotalNormSq n ν s)) :=
    ⟨c₁, by rintro _ ⟨l, rfl⟩; exact (hb l).1⟩
  have hsum_m : ∀ l : ℕ, (∑' m : ℕ, resRightInverseMode n ν s v m l ^ 2) =
      (resTotalNormSq n ν s l)⁻¹ * v l ^ 2 := by
    intro l
    have hpos := (resTotalNormSq_pos hn hν_low hν_high hνs l).ne'
    have heq : (fun m : ℕ ↦ resRightInverseMode n ν s v m l ^ 2) =
        fun m : ℕ ↦ resModeNormSq n ν s m l * ((resTotalNormSq n ν s l)⁻¹ ^ 2 * v l ^ 2) := by
      ext m; rw [resRightInverseMode_def]
      calc (resModeNorm n ν s m l / resTotalNormSq n ν s l * v l) ^ 2
          = resModeNorm n ν s m l ^ 2 * ((resTotalNormSq n ν s l)⁻¹ ^ 2 * v l ^ 2) := by ring
        _ = _ := by rw [resModeNorm_sq hn hν_low hν_high s m l]
    rw [heq, tsum_mul_right, ← resTotalNormSq_def]
    field_simp [hpos]
  have hle_l : ∀ l : ℕ, resInfNormSq n ν s * (∑' m : ℕ, resRightInverseMode n ν s v m l ^ 2) ≤
      v l ^ 2 := by
    intro l; rw [hsum_m l, ← mul_assoc]
    have h1 : resInfNormSq n ν s * (resTotalNormSq n ν s l)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one (resTotalNormSq_pos hn hν_low hν_high hνs l)]
      exact ciInf_le hbdd l
    exact (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)).trans_eq (one_mul _)
  have hsum_l : Summable fun l : ℕ ↦ ∑' m : ℕ, resRightInverseMode n ν s v m l ^ 2 :=
    (hv.mul_left (resInfNormSq n ν s)⁻¹).of_nonneg_of_le
      (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) fun l ↦ by
        calc _ = (resInfNormSq n ν s)⁻¹ *
                (resInfNormSq n ν s * ∑' m : ℕ, resRightInverseMode n ν s v m l ^ 2) := by
              rw [← mul_assoc, inv_mul_cancel₀ hinf_pos.ne', one_mul]
          _ ≤ (resInfNormSq n ν s)⁻¹ * v l ^ 2 :=
              mul_le_mul_of_nonneg_left (hle_l l) (inv_nonneg.mpr hinf_pos.le)
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum hle_l (hsum_l.mul_left _) hv

/-- Polynomial Sobolev mode weight $w_r(k) = (1 + k)^{2 r}$ on $\mathbb{N}$. -/
@[expose]
def sobolevSeqWeight (r : ℝ) (k : ℕ) : ℝ :=
  (1 + (k : ℝ)) ^ (2 * r)

/-- Definitional unfolding of `PaperLib.Representation.sobolevSeqWeight`. -/
theorem sobolevSeqWeight_def (r : ℝ) (k : ℕ) :
    sobolevSeqWeight r k = (1 + (k : ℝ)) ^ (2 * r) := rfl

/-- Strict positivity of `sobolevSeqWeight r k` for every $r \in \mathbb{R}$ and $k \in \mathbb{N}$.
-/
theorem sobolevSeqWeight_pos (r : ℝ) (k : ℕ) : 0 < sobolevSeqWeight r k :=
  Real.rpow_pos_of_pos (by positivity) _

/-- Monotonicity of `sobolevSeqWeight r k` in the Sobolev order $r$. -/
theorem sobolevSeqWeight_le_of_le {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (k : ℕ) :
    sobolevSeqWeight r₁ k ≤ sobolevSeqWeight r₂ k :=
  Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)

/-- Monotonicity of dual weighted summability: if $\sum_k c_k^2 / w_{r_1}(k) < \infty$ and
$r_1 \le r_2$, then $\sum_k c_k^2 / w_{r_2}(k) < \infty$. -/
theorem summable_sq_div_sobolevSeqWeight_of_le {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) {c : ℕ → ℝ}
    (hc₁ : Summable fun k ↦ c k ^ 2 / sobolevSeqWeight r₁ k) :
    Summable fun k ↦ c k ^ 2 / sobolevSeqWeight r₂ k :=
  hc₁.of_nonneg_of_le (fun k ↦ div_nonneg (sq_nonneg _) (sobolevSeqWeight_pos r₂ k).le)
    fun k ↦ div_le_div_of_nonneg_left (sq_nonneg _) (sobolevSeqWeight_pos r₁ k)
      (sobolevSeqWeight_le_of_le hr k)

/-- Continuous scale inclusion
`SobolevSeq (sobolevSeqWeight r₂) →L[ℝ] SobolevSeq (sobolevSeqWeight r₁)` for $r_1 \le r_2$. -/
def sobolevSeqInclCLM {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) :
    SobolevSeq (sobolevSeqWeight r₂) →L[ℝ] SobolevSeq (sobolevSeqWeight r₁) :=
  WeightedL2Space.scaleInclCLM (sobolevSeqWeight_pos r₁) (sobolevSeqWeight_pos r₂) one_pos
    fun k ↦ by simpa using sobolevSeqWeight_le_of_le hr k

@[simp, grind =]
theorem coeff_sobolevSeqInclCLM {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂)
    (f : SobolevSeq (sobolevSeqWeight r₂)) (k : ℕ) :
    (sobolevSeqInclCLM hr f).coeff k = f.coeff k :=
  WeightedL2Space.coeff_scaleInclCLM _ _ _ _ f k

/-- The $W^r$-orthogonal complement $(\ker \Lambda)^{\perp_r}$ inside
`SobolevSeq (sobolevSeqWeight r)` of the kernel of the continuous linear functional
$\Lambda(f) = \sum_{k = 0}^\infty c_k f_k$. -/
def weightedKerOrth (r : ℝ) (c : ℕ → ℝ)
    (hc : Summable fun k ↦ c k ^ 2 / sobolevSeqWeight r k) :
    Submodule ℝ (SobolevSeq (sobolevSeqWeight r)) :=
  (LinearMap.ker (WeightedL2Space.functionalCLM (sobolevSeqWeight_pos r) c hc).toLinearMap)ᗮ

/-- Membership characterization for `weightedKerOrth`. -/
@[grind =]
theorem mem_weightedKerOrth_iff (r : ℝ) (c : ℕ → ℝ)
    (hc : Summable fun k ↦ c k ^ 2 / sobolevSeqWeight r k)
    (f : SobolevSeq (sobolevSeqWeight r)) :
    f ∈ weightedKerOrth r c hc ↔
      ∀ g : SobolevSeq (sobolevSeqWeight r),
        WeightedL2Space.functionalCLM (sobolevSeqWeight_pos r) c hc g = 0 → ⟪g, f⟫_ℝ = 0 :=
  Submodule.mem_orthogonal _ _

/-- The $W^r$ Riesz representer of $\Lambda(f) = \sum_{k = 0}^\infty c_k f_k$ belongs to the
$W^r$-orthogonal complement `weightedKerOrth r c hc`. -/
theorem rieszRep_mem_weightedKerOrth (r : ℝ) (c : ℕ → ℝ)
    (hc : Summable fun k ↦ c k ^ 2 / sobolevSeqWeight r k) :
    WeightedL2Space.rieszRep (sobolevSeqWeight_pos r) c hc ∈ weightedKerOrth r c hc := by
  rw [mem_weightedKerOrth_iff]
  intro g hg
  rw [WeightedL2Space.functionalCLM_apply] at hg
  rw [WeightedL2Space.inner_eq_tsum (sobolevSeqWeight_pos r)]
  refine (tsum_congr fun k ↦ ?_).trans hg
  rw [WeightedL2Space.coeff_rieszRep]
  have hpos := (sobolevSeqWeight_pos r k).ne'
  field_simp [hpos]

private def twoPointKerVec (r : ℝ) (c : ℕ → ℝ) (i j : ℕ) :
    SobolevSeq (sobolevSeqWeight r) :=
  WeightedL2Space.ofCoeff (sobolevSeqWeight_pos r)
    (fun k ↦ if k = i then c j else if k = j then -c i else 0)
    (summable_of_ne_finset_zero (s := ({i, j} : Finset ℕ)) fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [hk.1, hk.2])

private lemma twoPointKerVec_functional_eq_zero (r : ℝ) (c : ℕ → ℝ)
    (hc : Summable fun k ↦ c k ^ 2 / sobolevSeqWeight r k) {i j : ℕ} (hij : i ≠ j) :
    WeightedL2Space.functionalCLM (sobolevSeqWeight_pos r) c hc (twoPointKerVec r c i j) = 0 := by
  rw [WeightedL2Space.functionalCLM_apply]
  have htsum : (∑' k, c k * (twoPointKerVec r c i j).coeff k) =
      ∑ k ∈ ({i, j} : Finset ℕ), c k * (twoPointKerVec r c i j).coeff k :=
    tsum_eq_sum fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [twoPointKerVec, hk.1, hk.2]
  rw [htsum, Finset.sum_pair hij]
  simp [twoPointKerVec, hij.symm]
  ring

private lemma inner_twoPointKerVec (r : ℝ) (c : ℕ → ℝ) {i j : ℕ} (hij : i ≠ j)
    (f : SobolevSeq (sobolevSeqWeight r)) :
    ⟪twoPointKerVec r c i j, f⟫_ℝ =
      sobolevSeqWeight r i * c j * f.coeff i - sobolevSeqWeight r j * c i * f.coeff j := by
  rw [WeightedL2Space.inner_eq_tsum (sobolevSeqWeight_pos r)]
  have htsum : (∑' k, sobolevSeqWeight r k * (twoPointKerVec r c i j).coeff k * f.coeff k) =
      ∑ k ∈ ({i, j} : Finset ℕ),
        sobolevSeqWeight r k * (twoPointKerVec r c i j).coeff k * f.coeff k :=
    tsum_eq_sum fun k hk ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [twoPointKerVec, hk.1, hk.2]
  rw [htsum, Finset.sum_pair hij]
  simp [twoPointKerVec, hij.symm]
  ring

private lemma sobolevSeqWeight_div (r₁ r₂ : ℝ) (k : ℕ) :
    sobolevSeqWeight r₂ k / sobolevSeqWeight r₁ k = (1 + (k : ℝ)) ^ (2 * (r₂ - r₁)) := by
  rw [sobolevSeqWeight_def, sobolevSeqWeight_def, ← Real.rpow_sub (by positivity)]
  congr 1; ring

/-- **Non-nesting of Sobolev-weighted orthogonal complements (forward direction)**: for $r_1 < r_2$
and any continuous linear functional $\Lambda(f) = \sum_{k = 0}^\infty c_k f_k$ on $W^{r_1}$ with
two nonzero coordinates $c_i, c_j \neq 0$ ($i < j$), the image of $(\ker \Lambda)^{\perp_{r_2}}$
under the continuous inclusion $W^{r_2} \hookrightarrow W^{r_1}$ is not contained in
$(\ker \Lambda)^{\perp_{r_1}}$. -/
theorem not_weightedKerOrth_map_le_of_lt {r₁ r₂ : ℝ} (hr : r₁ < r₂) {c : ℕ → ℝ}
    (hc₁ : Summable fun k ↦ c k ^ 2 / sobolevSeqWeight r₁ k)
    {i j : ℕ} (hij : i < j) (hci : c i ≠ 0) (hcj : c j ≠ 0) :
    ¬ (Submodule.map (sobolevSeqInclCLM hr.le).toLinearMap
        (weightedKerOrth r₂ c (summable_sq_div_sobolevSeqWeight_of_le hr.le hc₁)) ≤
        weightedKerOrth r₁ c hc₁) := by
  intro hle
  let hc₂ := summable_sq_div_sobolevSeqWeight_of_le hr.le hc₁
  let v₂ := WeightedL2Space.rieszRep (sobolevSeqWeight_pos r₂) c hc₂
  have hv₂_mem : sobolevSeqInclCLM hr.le v₂ ∈ weightedKerOrth r₁ c hc₁ :=
    hle ⟨v₂, rieszRep_mem_weightedKerOrth r₂ c hc₂, rfl⟩
  have hinner := (mem_weightedKerOrth_iff r₁ c hc₁ _).mp hv₂_mem
    (twoPointKerVec r₁ c i j) (twoPointKerVec_functional_eq_zero r₁ c hc₁ hij.ne)
  rw [inner_twoPointKerVec r₁ c hij.ne, coeff_sobolevSeqInclCLM, coeff_sobolevSeqInclCLM] at hinner
  simp only [v₂, WeightedL2Space.coeff_rieszRep] at hinner
  have hfac : c i * c j *
      (sobolevSeqWeight r₁ i / sobolevSeqWeight r₂ i -
        sobolevSeqWeight r₁ j / sobolevSeqWeight r₂ j) = 0 := by
    calc c i * c j *
          (sobolevSeqWeight r₁ i / sobolevSeqWeight r₂ i -
            sobolevSeqWeight r₁ j / sobolevSeqWeight r₂ j)
        = sobolevSeqWeight r₁ i * c j * (c i / sobolevSeqWeight r₂ i) -
            sobolevSeqWeight r₁ j * c i * (c j / sobolevSeqWeight r₂ j) := by ring
      _ = 0 := hinner
  have hdiv_eq : sobolevSeqWeight r₁ i / sobolevSeqWeight r₂ i =
      sobolevSeqWeight r₁ j / sobolevSeqWeight r₂ j :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hci hcj))
  have hinv_eq : sobolevSeqWeight r₂ i / sobolevSeqWeight r₁ i =
      sobolevSeqWeight r₂ j / sobolevSeqWeight r₁ j := by
    simpa [inv_div] using congrArg Inv.inv hdiv_eq
  rw [sobolevSeqWeight_div, sobolevSeqWeight_div] at hinv_eq
  have hlt : (1 + (i : ℝ)) ^ (2 * (r₂ - r₁)) < (1 + (j : ℝ)) ^ (2 * (r₂ - r₁)) :=
    Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.add_lt_add_left hij 1) (by linarith)
  exact hlt.ne hinv_eq

/-- **Non-nesting of Sobolev-weighted orthogonal complements (reverse direction)**: under the same
hypotheses ($r_1 < r_2$ and $c_i, c_j \neq 0$ for some $i < j$), $(\ker \Lambda)^{\perp_{r_1}}$ is
not contained in the image of $(\ker \Lambda)^{\perp_{r_2}}$ under
$W^{r_2} \hookrightarrow W^{r_1}$. -/
theorem not_le_weightedKerOrth_map_of_lt {r₁ r₂ : ℝ} (hr : r₁ < r₂) {c : ℕ → ℝ}
    (hc₁ : Summable fun k ↦ c k ^ 2 / sobolevSeqWeight r₁ k)
    {i j : ℕ} (hij : i < j) (hci : c i ≠ 0) (hcj : c j ≠ 0) :
    ¬ (weightedKerOrth r₁ c hc₁ ≤
        Submodule.map (sobolevSeqInclCLM hr.le).toLinearMap
          (weightedKerOrth r₂ c (summable_sq_div_sobolevSeqWeight_of_le hr.le hc₁))) := by
  intro hle
  let hc₂ := summable_sq_div_sobolevSeqWeight_of_le hr.le hc₁
  let v₁ := WeightedL2Space.rieszRep (sobolevSeqWeight_pos r₁) c hc₁
  obtain ⟨u, hu_mem, hu_eq⟩ := hle (rieszRep_mem_weightedKerOrth r₁ c hc₁)
  have hu_coeff : ∀ k : ℕ, u.coeff k = c k / sobolevSeqWeight r₁ k := fun k ↦ by
    have hk := congrArg (fun f : SobolevSeq (sobolevSeqWeight r₁) ↦ f.coeff k) hu_eq
    simpa [v₁, WeightedL2Space.coeff_rieszRep] using hk
  have hinner := (mem_weightedKerOrth_iff r₂ c hc₂ u).mp hu_mem
    (twoPointKerVec r₂ c i j) (twoPointKerVec_functional_eq_zero r₂ c hc₂ hij.ne)
  rw [inner_twoPointKerVec r₂ c hij.ne, hu_coeff i, hu_coeff j] at hinner
  have hfac : c i * c j *
      (sobolevSeqWeight r₂ i / sobolevSeqWeight r₁ i -
        sobolevSeqWeight r₂ j / sobolevSeqWeight r₁ j) = 0 := by
    calc c i * c j *
          (sobolevSeqWeight r₂ i / sobolevSeqWeight r₁ i -
            sobolevSeqWeight r₂ j / sobolevSeqWeight r₁ j)
        = sobolevSeqWeight r₂ i * c j * (c i / sobolevSeqWeight r₁ i) -
            sobolevSeqWeight r₂ j * c i * (c j / sobolevSeqWeight r₁ j) := by ring
      _ = 0 := hinner
  have hdiv_eq : sobolevSeqWeight r₂ i / sobolevSeqWeight r₁ i =
      sobolevSeqWeight r₂ j / sobolevSeqWeight r₁ j :=
    sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (mul_ne_zero hci hcj))
  rw [sobolevSeqWeight_div, sobolevSeqWeight_div] at hdiv_eq
  have hlt : (1 + (i : ℝ)) ^ (2 * (r₂ - r₁)) < (1 + (j : ℝ)) ^ (2 * (r₂ - r₁)) :=
    Real.rpow_lt_rpow (by positivity) (by exact_mod_cast Nat.add_lt_add_left hij 1) (by linarith)
  exact hlt.ne hdiv_eq

end ZhangRestrictionSeries

end PaperLib.Representation
