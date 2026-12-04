module

public import PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Generalized Ramanujan Equality and Temperedness for Polarized $\mathrm{GL}_n$

Following L. Clozel (1991, Theorem 1.1), S. W. Shin (2011), A. Caraiani (2012, Corollary 1.3),
P. Deligne (1980), and H. Jacquet and J. A. Shalika (1981), this module formalizes the passage
from Frobenius weight purity of weight $n - 1$ to the exact generalized Ramanujan equality for
polarized automorphic representations of $\mathrm{GL}_n$ ($n \ge 2$), conjugate-self-dual purity
squeezing over number fields, analyticity and sharp bounds of unramified local Euler factors on the
open unit disk, Caraiani's ramified Langlands–Zelevinsky segment temperedness, and sharpness
counterexamples.

## Main declarations

* `NumberTheory.ArchimedeanRamanujan.PolarizedLocalComponent`,
  `NumberTheory.ArchimedeanRamanujan.PolarizedLocalComponent.ofShimuraSpectrum`,
  `NumberTheory.ArchimedeanRamanujan.unitarySatakeParam`,
  `NumberTheory.ArchimedeanRamanujan.HasPureFrobeniusWeight`, and
  `NumberTheory.ArchimedeanRamanujan.IsStrictlyTemperedSatake`: local Frobenius components,
  unitary Satake normalization, and ground producers `ellipticCMRankTwoComponent`,
  `unitaryRankThreeComponent`, and `polarizedRankFourComponent` in ranks $2, 3, 4$.
* `NumberTheory.ArchimedeanRamanujan.hasPureFrobeniusWeight_iff_isStrictlyTemperedSatake`,
  `NumberTheory.ArchimedeanRamanujan.satakeLogExponent_unitarySatakeParam_eq_zero`, and
  `NumberTheory.ArchimedeanRamanujan.isJacquetShalikaBounded_of_pure`: generalized Ramanujan
  equivalence, vanishing logarithmic exponents, and strengthening of Jacquet–Shalika bounds.
* `NumberTheory.ArchimedeanRamanujan.unitarySatakeParam_inv_eq_conj`,
  `NumberTheory.ArchimedeanRamanujan.norm_heckeAdamsPowerSum_le_of_pure`,
  `NumberTheory.ArchimedeanRamanujan.norm_satakeCentralChar_eq_one_of_pure`, and
  `NumberTheory.ArchimedeanRamanujan.rankinSelberg_positivity_and_diag_of_pure`: unit-circle Hecke,
  Adams, central-character, and Rankin–Selberg consequences.
* `NumberTheory.ArchimedeanRamanujan.generalizedRamanujan_of_conjugateSelfDual_upper_bounds`,
  `NumberTheory.ArchimedeanRamanujan.numberField_conjugateSelfDual_ramanujan`,
  `NumberTheory.ArchimedeanRamanujan.localEulerFactor_ne_zero_and_sharp_bounds`,
  `NumberTheory.ArchimedeanRamanujan.analyticOnNhd_localEulerFactor_unitDisk`, and
  `NumberTheory.ArchimedeanRamanujan.shimuraSpectrum_strictlyTempered_and_eulerDisk`: number-field
  conjugate-self-dual Ramanujan squeeze, unit-disk Euler-factor analyticity, and unitary Shimura
  synthesis.
* `NumberTheory.ArchimedeanRamanujan.ZelevinskySegment`,
  `NumberTheory.ArchimedeanRamanujan.IsTemperedZelevinskyDecomposition`,
  `NumberTheory.ArchimedeanRamanujan.monodromyPureEigenvalue_isWeilNumber`,
  `NumberTheory.ArchimedeanRamanujan.caraiani_strictly_unitary_iff_all_segments_trivial`,
  `NumberTheory.ArchimedeanRamanujan.trivialEisenstein_pole_in_open_unit_disk`, and
  `NumberTheory.ArchimedeanRamanujan.saitoKurokawaArthur_heckeTrace_exceeds_four`: Caraiani
  ramified segment temperedness and Eisenstein / Saito–Kurokawa sharpness counterexamples.

## References

* H. Jacquet and J. A. Shalika (1981), *Amer. J. Math.* 103, 499–558.
* P. Deligne (1980), *Publ. Math. Inst. Hautes Études Sci.* 52, 137–252.
* L. Clozel (1991), *Publ. Math. Inst. Hautes Études Sci.* 73, 97–145, Theorem 1.1.
* S. W. Shin (2011), *Invent. Math.* 184, 183–226.
* A. Caraiani (2012), *Duke Math. J.* 161, 2311–2413, Corollary 1.3.
-/

@[expose] public section

namespace NumberTheory.ArchimedeanRamanujan

/-! ### 1. Polarized Frobenius Components and Unitary Satake Normalization -/

/-- A local Frobenius component of rank `n` in cohomological normalization, recording the residue
cardinality `residueCard` ($q_w$) and Frobenius roots `frobeniusRoots` ($\beta_j$). -/
structure PolarizedLocalComponent (n : ℕ) where
  /-- Residue-field cardinality $q_w$ at the finite place $w$. -/
  residueCard : ℕ
  /-- Ordered `n`-tuple of Frobenius eigenvalues $\beta_0, \dots, \beta_{n-1} \in \mathbb{C}$. -/
  frobeniusRoots : Fin n → ℂ

/-- Extensionality for `PolarizedLocalComponent`. -/
theorem PolarizedLocalComponent.ext {n : ℕ} {P Q : PolarizedLocalComponent n}
    (hcard : P.residueCard = Q.residueCard) (hroots : P.frobeniusRoots = Q.frobeniusRoots) :
    P = Q := by
  cases P
  cases Q
  simp only [PolarizedLocalComponent.mk.injEq] at *
  exact ⟨hcard, hroots⟩

/-- Canonical local Frobenius component underlying a unitary Shimura `FrobeniusEigenSpectrum`. -/
def PolarizedLocalComponent.ofShimuraSpectrum {n : ℕ}
    (S : PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.FrobeniusEigenSpectrum n) :
    PolarizedLocalComponent n where
  residueCard := S.residueCard
  frobeniusRoots := S.eigenvalues

/-- Residue cardinality of `PolarizedLocalComponent.ofShimuraSpectrum S`. -/
@[scoped simp]
theorem PolarizedLocalComponent.ofShimuraSpectrum_residueCard {n : ℕ}
    (S : PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.FrobeniusEigenSpectrum n) :
    (PolarizedLocalComponent.ofShimuraSpectrum S).residueCard = S.residueCard := rfl

/-- Frobenius roots of `PolarizedLocalComponent.ofShimuraSpectrum S`. -/
@[scoped simp]
theorem PolarizedLocalComponent.ofShimuraSpectrum_frobeniusRoots {n : ℕ}
    (S : PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.FrobeniusEigenSpectrum n) :
    (PolarizedLocalComponent.ofShimuraSpectrum S).frobeniusRoots = S.eigenvalues := rfl

/-- Real unitary Satake scale factor $\kappa(n, q_w) = q_w^{-(n - 1)/2}$. -/
noncomputable def unitaryScaleFactor (n : ℕ) (q : ℕ) : ℝ :=
  (q : ℝ) ^ (-(((n : ℝ) - 1) / 2))

/-- The `j`-th unitary Satake parameter $\alpha_j(P) = q_w^{-(n - 1)/2} \beta_j$ of `P`. -/
noncomputable def unitarySatakeParam (n : ℕ) (P : PolarizedLocalComponent n) (j : Fin n) : ℂ :=
  (((P.residueCard : ℝ) ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ) * P.frobeniusRoots j

/-- Factorization of `unitarySatakeParam` through `unitaryScaleFactor`. -/
lemma unitarySatakeParam_eq_scale_mul (n : ℕ) (P : PolarizedLocalComponent n) (j : Fin n) :
    unitarySatakeParam n P j =
      ((unitaryScaleFactor n P.residueCard : ℝ) : ℂ) * P.frobeniusRoots j :=
  rfl

private lemma cast_pos_of_two_le {q : ℕ} (hq : 2 ≤ q) : (0 : ℝ) < (q : ℝ) := by
  have hpos : 0 < q := by omega
  exact Nat.cast_pos.mpr hpos

private lemma one_lt_cast_of_two_le {q : ℕ} (hq : 2 ≤ q) : (1 : ℝ) < (q : ℝ) := by
  have hlt : 1 < q := by omega
  exact Nat.one_lt_cast.mpr hlt

private lemma log_pos_of_two_le {q : ℕ} (hq : 2 ≤ q) : 0 < Real.log (q : ℝ) :=
  Real.log_pos (one_lt_cast_of_two_le hq)

/-- Positivity $\kappa(n, q_w) > 0$ for $q_w \ge 2$. -/
lemma unitaryScaleFactor_pos (n : ℕ) {q : ℕ} (hq : 2 ≤ q) :
    0 < unitaryScaleFactor n q :=
  Real.rpow_pos_of_pos (cast_pos_of_two_le hq) _

/-- Complex modulus of `unitarySatakeParam` for $q_w \ge 2$. -/
lemma norm_unitarySatakeParam (n : ℕ) (P : PolarizedLocalComponent n)
    (hq : 2 ≤ P.residueCard) (j : Fin n) :
    ‖unitarySatakeParam n P j‖ =
      unitaryScaleFactor n P.residueCard * ‖P.frobeniusRoots j‖ := by
  rw [unitarySatakeParam_eq_scale_mul, norm_mul, Complex.norm_real]
  rw [Real.norm_of_nonneg (le_of_lt (unitaryScaleFactor_pos n hq))]

/-- Frobenius weight-purity predicate of pure weight $n - 1$ for $n \ge 2$ and
$q_w \ge 2$: every Frobenius root satisfies $|\beta_j|^2 = q_w^{n - 1}$. -/
def HasPureFrobeniusWeight (n : ℕ) (P : PolarizedLocalComponent n) : Prop :=
  2 ≤ n ∧ 2 ≤ P.residueCard ∧
    ∀ j : Fin n, ‖P.frobeniusRoots j‖ ^ 2 = (P.residueCard : ℝ) ^ ((n : ℤ) - 1)

/-- Strict temperedness (generalized Ramanujan equality): $n \ge 2$ and $|\alpha_j| = 1$
for every $0 \le j < n$. -/
def IsStrictlyTemperedSatake (n : ℕ) (α : Fin n → ℂ) : Prop :=
  2 ≤ n ∧ ∀ j : Fin n, ‖α j‖ = 1

/-- Ground producer in rank $2$ at $q_w = 5$: elliptic CM Frobenius roots $(1 + 2i, 1 - 2i)$. -/
def ellipticCMRankTwoComponent : PolarizedLocalComponent 2 where
  residueCard := 5
  frobeniusRoots := ![1 + 2 * Complex.I, 1 - 2 * Complex.I]

/-- Residue cardinality of `ellipticCMRankTwoComponent`. -/
@[scoped simp]
theorem ellipticCMRankTwoComponent_residueCard :
    ellipticCMRankTwoComponent.residueCard = 5 := rfl

/-- Ground producer in rank $3$ at $q_w = 5$: roots $((1 + 2i)^2, 5, (1 - 2i)^2)$. -/
def unitaryRankThreeComponent : PolarizedLocalComponent 3 where
  residueCard := 5
  frobeniusRoots := ![(1 + 2 * Complex.I) ^ 2, (5 : ℂ), (1 - 2 * Complex.I) ^ 2]

/-- Residue cardinality of `unitaryRankThreeComponent`. -/
@[scoped simp]
theorem unitaryRankThreeComponent_residueCard :
    unitaryRankThreeComponent.residueCard = 5 := rfl

/-- Ground producer in rank $4$ at $q_w = 5$: polarized roots of pure weight $3$. -/
def polarizedRankFourComponent : PolarizedLocalComponent 4 where
  residueCard := 5
  frobeniusRoots :=
    ![(1 + 2 * Complex.I) ^ 3, 5 * (1 + 2 * Complex.I),
      5 * (1 - 2 * Complex.I), (1 - 2 * Complex.I) ^ 3]

/-- Residue cardinality of `polarizedRankFourComponent`. -/
@[scoped simp]
theorem polarizedRankFourComponent_residueCard :
    polarizedRankFourComponent.residueCard = 5 := rfl

private lemma norm_sq_one_add_two_I : ‖(1 : ℂ) + 2 * Complex.I‖ ^ 2 = 5 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((1 : ℂ) + 2 * Complex.I).re = 1 := by simp
  have him : ((1 : ℂ) + 2 * Complex.I).im = 2 := by simp
  rw [hre, him]
  norm_num

private lemma norm_sq_one_sub_two_I : ‖(1 : ℂ) - 2 * Complex.I‖ ^ 2 = 5 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((1 : ℂ) - 2 * Complex.I).re = 1 := by simp
  have him : ((1 : ℂ) - 2 * Complex.I).im = -2 := by simp
  rw [hre, him]
  norm_num

/-- `ellipticCMRankTwoComponent` has pure Frobenius weight $1$. -/
theorem hasPureFrobeniusWeight_ellipticCMRankTwoComponent :
    HasPureFrobeniusWeight 2 ellipticCMRankTwoComponent := by
  refine ⟨by decide, by decide, fun j => ?_⟩
  fin_cases j
  · change ‖(1 : ℂ) + 2 * Complex.I‖ ^ 2 = (5 : ℝ) ^ ((2 : ℤ) - 1)
    rw [norm_sq_one_add_two_I]
    norm_num
  · change ‖(1 : ℂ) - 2 * Complex.I‖ ^ 2 = (5 : ℝ) ^ ((2 : ℤ) - 1)
    rw [norm_sq_one_sub_two_I]
    norm_num

/-- `unitaryRankThreeComponent` has pure Frobenius weight $2$. -/
theorem hasPureFrobeniusWeight_unitaryRankThreeComponent :
    HasPureFrobeniusWeight 3 unitaryRankThreeComponent := by
  refine ⟨by decide, by decide, fun j => ?_⟩
  fin_cases j
  · change ‖((1 : ℂ) + 2 * Complex.I) ^ 2‖ ^ 2 = (5 : ℝ) ^ ((3 : ℤ) - 1)
    rw [norm_pow, ← pow_mul, show 2 * 2 = 2 + 2 from rfl, pow_add, norm_sq_one_add_two_I]
    norm_num
  · change ‖(5 : ℂ)‖ ^ 2 = (5 : ℝ) ^ ((3 : ℤ) - 1)
    norm_num
  · change ‖((1 : ℂ) - 2 * Complex.I) ^ 2‖ ^ 2 = (5 : ℝ) ^ ((3 : ℤ) - 1)
    rw [norm_pow, ← pow_mul, show 2 * 2 = 2 + 2 from rfl, pow_add, norm_sq_one_sub_two_I]
    norm_num

/-- `polarizedRankFourComponent` has pure Frobenius weight $3$. -/
theorem hasPureFrobeniusWeight_polarizedRankFourComponent :
    HasPureFrobeniusWeight 4 polarizedRankFourComponent := by
  refine ⟨by decide, by decide, fun j => ?_⟩
  fin_cases j
  · change ‖((1 : ℂ) + 2 * Complex.I) ^ 3‖ ^ 2 = (5 : ℝ) ^ ((4 : ℤ) - 1)
    have hpow : (‖(1 : ℂ) + 2 * Complex.I‖ ^ 3) ^ 2 = (‖(1 : ℂ) + 2 * Complex.I‖ ^ 2) ^ 3 := by
      ring
    rw [norm_pow, hpow, norm_sq_one_add_two_I]
    norm_num
  · change ‖(5 : ℂ) * ((1 : ℂ) + 2 * Complex.I)‖ ^ 2 = (5 : ℝ) ^ ((4 : ℤ) - 1)
    rw [norm_mul, mul_pow, norm_sq_one_add_two_I]
    norm_num
  · change ‖(5 : ℂ) * ((1 : ℂ) - 2 * Complex.I)‖ ^ 2 = (5 : ℝ) ^ ((4 : ℤ) - 1)
    rw [norm_mul, mul_pow, norm_sq_one_sub_two_I]
    norm_num
  · change ‖((1 : ℂ) - 2 * Complex.I) ^ 3‖ ^ 2 = (5 : ℝ) ^ ((4 : ℤ) - 1)
    have hpow : (‖(1 : ℂ) - 2 * Complex.I‖ ^ 3) ^ 2 = (‖(1 : ℂ) - 2 * Complex.I‖ ^ 2) ^ 3 := by
      ring
    rw [norm_pow, hpow, norm_sq_one_sub_two_I]
    norm_num

/-! ### 2. Generalized Ramanujan Equivalence and Hecke Spectral Bounds -/

/-- Exact cancellation $\kappa(n, q_w)^2 \cdot q_w^{n - 1} = 1$ for $n \ge 2$ and $q_w \ge 2$. -/
lemma unitaryScaleFactor_sq_mul_zpow {n : ℕ} {q : ℕ} (hn : 2 ≤ n) (hq : 2 ≤ q) :
    unitaryScaleFactor n q ^ 2 * (q : ℝ) ^ ((n : ℤ) - 1) = 1 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_pos_of_two_le hq
  have hn_nat : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hn_nat, zpow_natCast, ← Real.rpow_natCast (q : ℝ) (n - 1)]
  rw [unitaryScaleFactor, ← Real.rpow_natCast ((q : ℝ) ^ (-(((n : ℝ) - 1) / 2))) 2]
  rw [← Real.rpow_mul (le_of_lt hqpos), ← Real.rpow_add hqpos]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    have hadd : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ n)
    linarith
  rw [hn1]
  have hexp : -(((n : ℝ) - 1) / 2) * ((2 : ℕ) : ℝ) + ((n : ℝ) - 1) = 0 := by
    push_cast
    ring
  rw [hexp, Real.rpow_zero]

/-- Pointwise equivalence $|\alpha_j(P)|^2 = 1 \iff |\beta_j|^2 = q_w^{n - 1}$. -/
lemma norm_unitarySatakeParam_sq_eq_one_iff {n : ℕ} {P : PolarizedLocalComponent n}
    (hn : 2 ≤ n) (hq : 2 ≤ P.residueCard) (j : Fin n) :
    ‖unitarySatakeParam n P j‖ ^ 2 = 1 ↔
      ‖P.frobeniusRoots j‖ ^ 2 = (P.residueCard : ℝ) ^ ((n : ℤ) - 1) := by
  rw [norm_unitarySatakeParam n P hq j, mul_pow]
  have hcancel := unitaryScaleFactor_sq_mul_zpow hn hq
  have hscale_pos : 0 < unitaryScaleFactor n P.residueCard ^ 2 :=
    pow_pos (unitaryScaleFactor_pos n hq) 2
  constructor
  · intro hsq
    have hmul :
        unitaryScaleFactor n P.residueCard ^ 2 * ‖P.frobeniusRoots j‖ ^ 2 =
          unitaryScaleFactor n P.residueCard ^ 2 * (P.residueCard : ℝ) ^ ((n : ℤ) - 1) := by
      rw [hsq, hcancel]
    exact mul_left_cancel₀ (ne_of_gt hscale_pos) hmul
  · intro hroot
    rw [hroot, hcancel]

private lemma norm_sq_eq_one_iff_norm_eq_one {z : ℂ} :
    ‖z‖ ^ 2 = 1 ↔ ‖z‖ = 1 := by
  constructor
  · intro hsq
    have hnonneg : 0 ≤ ‖z‖ := norm_nonneg z
    nlinarith
  · intro hn
    rw [hn]
    norm_num

/-- **Unramified Generalized Ramanujan Equivalence** (Clozel 1991, Theorem 1.1, Shin 2011, and
Caraiani 2012, Corollary 1.3): for $n \ge 2$ and $q_w \ge 2$, `P` has pure Frobenius weight $n - 1$
if and only if `unitarySatakeParam n P` is strictly tempered ($|\alpha_j(P)| = 1$ for all $j$). -/
theorem hasPureFrobeniusWeight_iff_isStrictlyTemperedSatake {n : ℕ}
    {P : PolarizedLocalComponent n} (hn : 2 ≤ n) (hq : 2 ≤ P.residueCard) :
    HasPureFrobeniusWeight n P ↔ IsStrictlyTemperedSatake n (unitarySatakeParam n P) := by
  unfold HasPureFrobeniusWeight IsStrictlyTemperedSatake
  constructor
  · rintro ⟨_, _, hpure⟩
    refine ⟨hn, fun j => norm_sq_eq_one_iff_norm_eq_one.mp ?_⟩
    exact (norm_unitarySatakeParam_sq_eq_one_iff hn hq j).mpr (hpure j)
  · rintro ⟨_, htemp⟩
    refine ⟨hn, hq, fun j => (norm_unitarySatakeParam_sq_eq_one_iff hn hq j).mp ?_⟩
    exact norm_sq_eq_one_iff_norm_eq_one.mpr (htemp j)

/-- Pure Frobenius weight $n - 1$ implies strict temperedness of `unitarySatakeParam n P`. -/
theorem isStrictlyTemperedSatake_of_pure {n : ℕ} {P : PolarizedLocalComponent n}
    (hpure : HasPureFrobeniusWeight n P) :
    IsStrictlyTemperedSatake n (unitarySatakeParam n P) :=
  (hasPureFrobeniusWeight_iff_isStrictlyTemperedSatake hpure.1 hpure.2.1).mp hpure

/-- Every unitary Satake parameter of a pure weight-$(n - 1)$ component has modulus `1`. -/
theorem norm_unitarySatakeParam_eq_one_of_pure {n : ℕ} {P : PolarizedLocalComponent n}
    (hpure : HasPureFrobeniusWeight n P) (j : Fin n) :
    ‖unitarySatakeParam n P j‖ = 1 :=
  (isStrictlyTemperedSatake_of_pure hpure).2 j

/-- Every unitary Satake parameter of a pure weight-$(n - 1)$ component is nonzero. -/
lemma unitarySatakeParam_ne_zero_of_pure {n : ℕ} {P : PolarizedLocalComponent n}
    (hpure : HasPureFrobeniusWeight n P) (j : Fin n) :
    unitarySatakeParam n P j ≠ 0 := by
  intro hz
  have hnorm := norm_unitarySatakeParam_eq_one_of_pure hpure j
  rw [hz, norm_zero] at hnorm
  norm_num at hnorm

/-- Closed rank-`2` ground realization of strict Satake temperedness at `q_w = 5`. -/
theorem isStrictlyTemperedSatake_ellipticCMRankTwo :
    IsStrictlyTemperedSatake 2 (unitarySatakeParam 2 ellipticCMRankTwoComponent) :=
  isStrictlyTemperedSatake_of_pure hasPureFrobeniusWeight_ellipticCMRankTwoComponent

/-- Closed rank-`3` ground realization of strict Satake temperedness at `q_w = 5`. -/
theorem isStrictlyTemperedSatake_unitaryRankThree :
    IsStrictlyTemperedSatake 3 (unitarySatakeParam 3 unitaryRankThreeComponent) :=
  isStrictlyTemperedSatake_of_pure hasPureFrobeniusWeight_unitaryRankThreeComponent

/-- Logarithmic Satake exponent $\mu_q(z) = (\log |z|) / (\log q)$ in base $q$. -/
noncomputable def satakeLogExponent (q : ℕ) (z : ℂ) : ℝ :=
  Real.log ‖z‖ / Real.log (q : ℝ)

/-- Jacquet–Shalika local cuspidal strip predicate (Jacquet–Shalika 1981): $n \ge 2$, $q \ge 2$,
$\alpha_j \ne 0$, and $|\mu_q(\alpha_j)| < 1/2$ for all $j$. -/
def IsJacquetShalikaBounded (n : ℕ) (q : ℕ) (α : Fin n → ℂ) : Prop :=
  2 ≤ n ∧ 2 ≤ q ∧ (∀ j : Fin n, α j ≠ 0) ∧
    ∀ j : Fin n, |satakeLogExponent q (α j)| < 1 / 2

/-- For $q \ge 2$ and $z \ne 0$, $|z| = 1$ holds if and only if $\mu_q(z) = 0$. -/
theorem norm_eq_one_iff_satakeLogExponent_eq_zero {q : ℕ} {z : ℂ}
    (hq : 2 ≤ q) (hz : z ≠ 0) :
    ‖z‖ = 1 ↔ satakeLogExponent q z = 0 := by
  rw [satakeLogExponent, div_eq_zero_iff]
  have hlogq : Real.log (q : ℝ) ≠ 0 := ne_of_gt (log_pos_of_two_le hq)
  have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  constructor
  · intro hn
    left
    rw [hn, Real.log_one]
  · intro hdisj
    rcases hdisj with hlogz | hbad
    · have hexp := congrArg Real.exp hlogz
      rwa [Real.exp_log hpos, Real.exp_zero] at hexp
    · exact False.elim (hlogq hbad)

/-- **Vanishing of Logarithmic Satake Exponents**: $\mu_{q_w}(\alpha_j(P)) = 0$ for every pure
weight-$(n - 1)$ component `P`. -/
theorem satakeLogExponent_unitarySatakeParam_eq_zero {n : ℕ} {P : PolarizedLocalComponent n}
    (hpure : HasPureFrobeniusWeight n P) (j : Fin n) :
    satakeLogExponent P.residueCard (unitarySatakeParam n P j) = 0 :=
  (norm_eq_one_iff_satakeLogExponent_eq_zero hpure.2.1
    (unitarySatakeParam_ne_zero_of_pure hpure j)).mp
      (norm_unitarySatakeParam_eq_one_of_pure hpure j)

/-- Pure Frobenius weight $n - 1$ strengthens Jacquet–Shalika's `< 1/2` bound to exact vanishing. -/
theorem isJacquetShalikaBounded_of_pure {n : ℕ} {P : PolarizedLocalComponent n}
    (hpure : HasPureFrobeniusWeight n P) :
    IsJacquetShalikaBounded n P.residueCard (unitarySatakeParam n P) := by
  refine ⟨hpure.1, hpure.2.1, unitarySatakeParam_ne_zero_of_pure hpure, fun j => ?_⟩
  rw [satakeLogExponent_unitarySatakeParam_eq_zero hpure j, abs_zero]
  norm_num

/-- Closed rank-`2` ground realization of `IsJacquetShalikaBounded` at `q_w = 5`. -/
theorem isJacquetShalikaBounded_ellipticCMRankTwo :
    IsJacquetShalikaBounded 2 5 (unitarySatakeParam 2 ellipticCMRankTwoComponent) :=
  isJacquetShalikaBounded_of_pure hasPureFrobeniusWeight_ellipticCMRankTwoComponent

/-- Closed rank-`3` ground realization of `IsJacquetShalikaBounded` at `q_w = 5`. -/
theorem isJacquetShalikaBounded_unitaryRankThree :
    IsJacquetShalikaBounded 3 5 (unitarySatakeParam 3 unitaryRankThreeComponent) :=
  isJacquetShalikaBounded_of_pure hasPureFrobeniusWeight_unitaryRankThreeComponent

/-- Standard unramified Hecke trace $T_1(\alpha) = \sum_{j=0}^{n-1} \alpha_j$. -/
def heckeTrace (n : ℕ) (α : Fin n → ℂ) : ℂ := ∑ j : Fin n, α j

/-- Standard Hecke trace in rank `0` vanishes. -/
@[scoped simp]
theorem heckeTrace_zero (α : Fin 0 → ℂ) : heckeTrace 0 α = 0 := by simp [heckeTrace]

/-- The `k`-th Hecke–Adams power sum $T_k(\alpha) = \sum_{j=0}^{n-1} \alpha_j^k$. -/
def heckeAdamsPowerSum (n : ℕ) (α : Fin n → ℂ) (k : ℕ) : ℂ := ∑ j : Fin n, α j ^ k

/-- At `k = 0`, `heckeAdamsPowerSum` equals the ambient rank `n`. -/
@[scoped simp]
theorem heckeAdamsPowerSum_zero (n : ℕ) (α : Fin n → ℂ) :
    heckeAdamsPowerSum n α 0 = (n : ℂ) := by simp [heckeAdamsPowerSum]

/-- At `k = 1`, `heckeAdamsPowerSum` coincides with `heckeTrace`. -/
@[scoped simp]
theorem heckeAdamsPowerSum_one (n : ℕ) (α : Fin n → ℂ) :
    heckeAdamsPowerSum n α 1 = heckeTrace n α := by simp [heckeAdamsPowerSum, heckeTrace]

/-- Central Satake character (spherical determinant) $\omega(\alpha) = \prod_j \alpha_j$. -/
def satakeCentralChar (n : ℕ) (α : Fin n → ℂ) : ℂ := ∏ j : Fin n, α j

/-- In rank `0`, `satakeCentralChar` equals `1`. -/
@[scoped simp]
theorem satakeCentralChar_zero (α : Fin 0 → ℂ) : satakeCentralChar 0 α = 1 := by
  simp [satakeCentralChar]

/-- Local Rankin–Selberg self-convolution $R(\alpha) = T_1(\alpha)\,\overline{T_1(\alpha)}$. -/
def rankinSelbergSelfTrace (n : ℕ) (α : Fin n → ℂ) : ℂ :=
  heckeTrace n α * starRingEnd ℂ (heckeTrace n α)

private lemma mul_conj_eq_one_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    z * starRingEnd ℂ z = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
  norm_num

/-- Contragredient inversion equals complex conjugation for strictly tempered Satake tuples. -/
theorem inv_eq_conj_of_isStrictlyTemperedSatake {n : ℕ} {α : Fin n → ℂ}
    (htemp : IsStrictlyTemperedSatake n α) (j : Fin n) :
    (α j)⁻¹ = starRingEnd ℂ (α j) :=
  inv_eq_of_mul_eq_one_right (mul_conj_eq_one_of_norm_eq_one (htemp.2 j))

/-- Contragredient-conjugate identity $\alpha_j(P)^{-1} = \overline{\alpha_j(P)}$ under purity. -/
theorem unitarySatakeParam_inv_eq_conj {n : ℕ} {P : PolarizedLocalComponent n}
    (hpure : HasPureFrobeniusWeight n P) (j : Fin n) :
    (unitarySatakeParam n P j)⁻¹ = starRingEnd ℂ (unitarySatakeParam n P j) :=
  inv_eq_conj_of_isStrictlyTemperedSatake (isStrictlyTemperedSatake_of_pure hpure) j

/-- **Ramanujan–Petersson Hecke Trace Bound**: $|T_1(\alpha)| \le n$. -/
theorem norm_heckeTrace_le_of_isStrictlyTemperedSatake {n : ℕ} {α : Fin n → ℂ}
    (htemp : IsStrictlyTemperedSatake n α) :
    ‖heckeTrace n α‖ ≤ (n : ℝ) := by
  rw [heckeTrace]
  calc
    ‖∑ j : Fin n, α j‖ ≤ ∑ j : Fin n, ‖α j‖ := norm_sum_le Finset.univ α
    _ = ∑ _ : Fin n, (1 : ℝ) := Finset.sum_congr rfl (fun j _ => htemp.2 j)
    _ = (n : ℝ) := by simp

/-- **Ramanujan–Petersson Hecke–Adams Bound**: $\bigl|\sum_j \alpha_j(P)^k\bigr| \le n$. -/
theorem norm_heckeAdamsPowerSum_le_of_pure {n : ℕ} {P : PolarizedLocalComponent n}
    (hpure : HasPureFrobeniusWeight n P) (k : ℕ) :
    ‖∑ j : Fin n, (unitarySatakeParam n P j) ^ k‖ ≤ (n : ℝ) := by
  calc
    ‖∑ j : Fin n, (unitarySatakeParam n P j) ^ k‖
      ≤ ∑ j : Fin n, ‖(unitarySatakeParam n P j) ^ k‖ :=
        norm_sum_le Finset.univ (fun j => (unitarySatakeParam n P j) ^ k)
    _ = ∑ _ : Fin n, (1 : ℝ) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [norm_pow, norm_unitarySatakeParam_eq_one_of_pure hpure j, one_pow]
    _ = (n : ℝ) := by simp

/-- **Central Satake Character Unitarity**: $\bigl|\prod_j \alpha_j(P)\bigr| = 1$. -/
theorem norm_satakeCentralChar_eq_one_of_pure {n : ℕ} {P : PolarizedLocalComponent n}
    (hpure : HasPureFrobeniusWeight n P) :
    ‖∏ j : Fin n, unitarySatakeParam n P j‖ = 1 := by
  rw [norm_prod]
  have hones : (∏ j : Fin n, ‖unitarySatakeParam n P j‖) = ∏ _ : Fin n, (1 : ℝ) :=
    Finset.prod_congr rfl (fun j _ => norm_unitarySatakeParam_eq_one_of_pure hpure j)
  rw [hones]
  simp

/-- **Local Rankin–Selberg Self-Convolution Positivity and Diagonal Identity**. -/
theorem rankinSelberg_positivity_and_diag_of_pure {n : ℕ} {P : PolarizedLocalComponent n}
    (hpure : HasPureFrobeniusWeight n P) :
    0 ≤ ((∑ j : Fin n, unitarySatakeParam n P j) *
          starRingEnd ℂ (∑ j : Fin n, unitarySatakeParam n P j)).re ∧
      ((∑ j : Fin n, unitarySatakeParam n P j) *
          starRingEnd ℂ (∑ j : Fin n, unitarySatakeParam n P j)).im = 0 ∧
      ∑ j : Fin n, ‖unitarySatakeParam n P j‖ ^ 2 = (n : ℝ) := by
  set S : ℂ := ∑ j : Fin n, unitarySatakeParam n P j
  have hmul : S * starRingEnd ℂ S = ((Complex.normSq S : ℝ) : ℂ) := Complex.mul_conj S
  refine ⟨?_, ?_, ?_⟩
  · rw [hmul, Complex.ofReal_re]
    exact Complex.normSq_nonneg S
  · rw [hmul, Complex.ofReal_im]
  · have hdiag : (∑ j : Fin n, ‖unitarySatakeParam n P j‖ ^ 2) = ∑ _ : Fin n, (1 : ℝ) := by
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [norm_unitarySatakeParam_eq_one_of_pure hpure j]
      norm_num
    rw [hdiag]
    simp

/-! ### 3. Conjugate-Self-Dual Number-Field Pairing and Local Euler Factors -/

/-- Image $w^c \subseteq \mathcal{O}_E$ of $w$ under a field automorphism $c : E \simeq+* E$. -/
def conjugatePrimeIdeal {E : Type*} [Field E] (c : E ≃+* E)
    (w : Ideal (NumberField.RingOfIntegers E)) :
    Ideal (NumberField.RingOfIntegers E) :=
  Ideal.map (NumberField.RingOfIntegers.mapRingEquiv c).toRingHom w

/-- Local Frobenius component at $w \subseteq \mathcal{O}_E$ with residue norm $N(w)$. -/
noncomputable def numberFieldLocalComponent (E : Type*) [Field E] [NumberField E]
    (n : ℕ) (w : Ideal (NumberField.RingOfIntegers E)) (β : Fin n → ℂ) :
    PolarizedLocalComponent n where
  residueCard := Ideal.absNorm w
  frobeniusRoots := β

/-- Residue cardinality projection of `numberFieldLocalComponent`. -/
@[scoped simp]
theorem numberFieldLocalComponent_residueCard (E : Type*) [Field E] [NumberField E]
    (n : ℕ) (w : Ideal (NumberField.RingOfIntegers E)) (β : Fin n → ℂ) :
    (numberFieldLocalComponent E n w β).residueCard = Ideal.absNorm w := rfl

/-- Frobenius eigenvalue projection of `numberFieldLocalComponent`. -/
@[scoped simp]
theorem numberFieldLocalComponent_frobeniusRoots (E : Type*) [Field E] [NumberField E]
    (n : ℕ) (w : Ideal (NumberField.RingOfIntegers E)) (β : Fin n → ℂ) :
    (numberFieldLocalComponent E n w β).frobeniusRoots = β := rfl

/-- Conjugate-self-dual pairing between `(P, P_conj)` via $\sigma \in \mathfrak{S}_n$. -/
def IsConjugateSelfDualPaired (n : ℕ) (P P_conj : PolarizedLocalComponent n)
    (σ : Equiv.Perm (Fin n)) : Prop :=
  2 ≤ n ∧ 2 ≤ P.residueCard ∧ P_conj.residueCard = P.residueCard ∧
    ∀ j : Fin n,
      P_conj.frobeniusRoots (σ j) * starRingEnd ℂ (P.frobeniusRoots j) =
        (P.residueCard : ℂ) ^ (n - 1)

private lemma isConjugateSelfDualPaired_self_of_pure {n : ℕ} {P : PolarizedLocalComponent n}
    (hpure : HasPureFrobeniusWeight n P) :
    IsConjugateSelfDualPaired n P P (Equiv.refl (Fin n)) := by
  refine ⟨hpure.1, hpure.2.1, rfl, fun j => ?_⟩
  simp only [Equiv.refl_apply, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hpure.2.2 j]
  have hn_eq : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by
    have h2 : 2 ≤ n := hpure.1
    omega
  rw [hn_eq, zpow_natCast]
  push_cast
  rfl

/-- Ground producer: `ellipticCMRankTwoComponent` is conjugate-self-dual paired in rank `2`. -/
theorem isConjugateSelfDualPaired_ellipticCMRankTwo :
    IsConjugateSelfDualPaired 2 ellipticCMRankTwoComponent ellipticCMRankTwoComponent
      (Equiv.refl (Fin 2)) :=
  isConjugateSelfDualPaired_self_of_pure hasPureFrobeniusWeight_ellipticCMRankTwoComponent

/-- Ground producer: `polarizedRankFourComponent` is conjugate-self-dual paired in rank `4`. -/
theorem isConjugateSelfDualPaired_polarizedRankFour :
    IsConjugateSelfDualPaired 4 polarizedRankFourComponent polarizedRankFourComponent
      (Equiv.refl (Fin 4)) :=
  isConjugateSelfDualPaired_self_of_pure hasPureFrobeniusWeight_polarizedRankFourComponent

/-- Prime-power residue norm $N(w) = p^f \ge 2$ at every maximal ideal $w$ of $\mathcal{O}_E$. -/
theorem exists_prime_pow_absNorm_maximal {E : Type*} [Field E] [NumberField E]
    (w : Ideal (NumberField.RingOfIntegers E)) [w.IsMaximal] :
    ∃ p f : ℕ, Nat.Prime p ∧ 0 < f ∧ Ideal.absNorm w = p ^ f ∧ 2 ≤ Ideal.absNorm w := by
  obtain ⟨p, f, hf_pos, _, hp_prime, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow w
  refine ⟨p, f, hp_prime, hf_pos, hnorm, ?_⟩
  rw [hnorm]
  have hp2 : 2 ≤ p := hp_prime.two_le
  calc
    2 ≤ p ^ 1 := by simp [hp2]
    _ ≤ p ^ f := Nat.pow_le_pow_right (by omega) hf_pos

/-- Galois-conjugate norm invariance $N(w^c) = N(w)$ for $c : E \simeq+* E$. -/
theorem absNorm_conjugatePrimeIdeal {E : Type*} [Field E] [NumberField E]
    (c : E ≃+* E) (w : Ideal (NumberField.RingOfIntegers E)) :
    Ideal.absNorm (conjugatePrimeIdeal c w) = Ideal.absNorm w := by
  by_cases hw : w = ⊥
  · subst hw
    simp [conjugatePrimeIdeal]
  · have hmap_ne : conjugatePrimeIdeal c w ≠ ⊥ := by
      rw [conjugatePrimeIdeal]
      intro hbot
      exact hw ((Ideal.map_eq_bot_iff_of_injective
        (NumberField.RingOfIntegers.mapRingEquiv c).injective).mp hbot)
    rw [Ideal.absNorm_of_ne_bot hmap_ne, Ideal.absNorm_of_ne_bot hw]
    rw [Submodule.cardQuot_apply, Submodule.cardQuot_apply]
    let e := Ideal.quotientEquiv w (conjugatePrimeIdeal c w)
      (NumberField.RingOfIntegers.mapRingEquiv c) rfl
    exact Nat.card_congr e.toEquiv.symm

/-- Normalized Satake pairing $\alpha_{\sigma(j)}(P_{\mathrm{conj}}) \overline{\alpha_j(P)} = 1$. -/
lemma unitarySatakeParam_mul_conj_eq_one_of_paired {n : ℕ}
    {P P_conj : PolarizedLocalComponent n} {σ : Equiv.Perm (Fin n)}
    (hpair : IsConjugateSelfDualPaired n P P_conj σ) (j : Fin n) :
    unitarySatakeParam n P_conj (σ j) * starRingEnd ℂ (unitarySatakeParam n P j) = 1 := by
  rcases hpair with ⟨hn, hq, hcard, hroots⟩
  rw [unitarySatakeParam_eq_scale_mul, unitarySatakeParam_eq_scale_mul, hcard]
  rw [map_mul, Complex.conj_ofReal]
  have hcomm :
      ((unitaryScaleFactor n P.residueCard : ℝ) : ℂ) * P_conj.frobeniusRoots (σ j) *
          (((unitaryScaleFactor n P.residueCard : ℝ) : ℂ) * starRingEnd ℂ (P.frobeniusRoots j)) =
        (((unitaryScaleFactor n P.residueCard ^ 2 : ℝ)) : ℂ) *
          (P_conj.frobeniusRoots (σ j) * starRingEnd ℂ (P.frobeniusRoots j)) := by
    push_cast
    ring
  rw [hcomm, hroots j]
  have hcast :
      (((unitaryScaleFactor n P.residueCard ^ 2 : ℝ)) : ℂ) * (P.residueCard : ℂ) ^ (n - 1) =
        ((unitaryScaleFactor n P.residueCard ^ 2 *
          (P.residueCard : ℝ) ^ ((n : ℤ) - 1) : ℝ) : ℂ) := by
    have hzpow : (P.residueCard : ℝ) ^ ((n : ℤ) - 1) = (P.residueCard : ℝ) ^ (n - 1 : ℕ) := by
      have hn_eq : ((n : ℤ) - 1) = ((n - 1 : ℕ) : ℤ) := by omega
      rw [hn_eq, zpow_natCast]
    rw [hzpow]
    push_cast
    rfl
  rw [hcast, unitaryScaleFactor_sq_mul_zpow hn hq, Complex.ofReal_one]

/-- **Conjugate-Self-Dual Purity Squeeze**: upper purity bounds $|\alpha_j(P)| \le 1$ and
$|\alpha_k(P_{\mathrm{conj}})| \le 1$ force exact Ramanujan equality $|\alpha_j| = 1$. -/
theorem generalizedRamanujan_of_conjugateSelfDual_upper_bounds {n : ℕ}
    {P P_conj : PolarizedLocalComponent n} {σ : Equiv.Perm (Fin n)}
    (hpair : IsConjugateSelfDualPaired n P P_conj σ)
    (hP_le : ∀ j : Fin n, ‖unitarySatakeParam n P j‖ ≤ 1)
    (hPconj_le : ∀ k : Fin n, ‖unitarySatakeParam n P_conj k‖ ≤ 1) :
    (∀ j : Fin n, ‖unitarySatakeParam n P j‖ = 1) ∧
      (∀ j : Fin n, ‖unitarySatakeParam n P_conj j‖ = 1) ∧
      HasPureFrobeniusWeight n P ∧
      HasPureFrobeniusWeight n P_conj := by
  have hprod_norm : ∀ j : Fin n,
      ‖unitarySatakeParam n P_conj (σ j)‖ * ‖unitarySatakeParam n P j‖ = 1 := by
    intro j
    have hm := congrArg norm (unitarySatakeParam_mul_conj_eq_one_of_paired hpair j)
    simpa only [norm_mul, RCLike.norm_conj, norm_one] using hm
  have hP_eq : ∀ j : Fin n, ‖unitarySatakeParam n P j‖ = 1 := by
    intro j
    have ha0 : 0 ≤ ‖unitarySatakeParam n P j‖ := norm_nonneg _
    have hb0 : 0 ≤ ‖unitarySatakeParam n P_conj (σ j)‖ := norm_nonneg _
    have ha1 : ‖unitarySatakeParam n P j‖ ≤ 1 := hP_le j
    have hb1 : ‖unitarySatakeParam n P_conj (σ j)‖ ≤ 1 := hPconj_le (σ j)
    have hab := hprod_norm j
    nlinarith
  have hPconj_eq : ∀ k : Fin n, ‖unitarySatakeParam n P_conj k‖ = 1 := by
    intro k
    let j := σ.symm k
    have hab := hprod_norm j
    rw [σ.apply_symm_apply k, hP_eq j, mul_one] at hab
    exact hab
  have hpureP : HasPureFrobeniusWeight n P :=
    (hasPureFrobeniusWeight_iff_isStrictlyTemperedSatake hpair.1 hpair.2.1).mpr ⟨hpair.1, hP_eq⟩
  have hq_conj : 2 ≤ P_conj.residueCard := hpair.2.2.1.symm ▸ hpair.2.1
  have hpurePconj : HasPureFrobeniusWeight n P_conj :=
    (hasPureFrobeniusWeight_iff_isStrictlyTemperedSatake hpair.1 hq_conj).mpr ⟨hpair.1, hPconj_eq⟩
  exact ⟨hP_eq, hPconj_eq, hpureP, hpurePconj⟩

/-- **Number-Field Conjugate-Self-Dual Generalized Ramanujan Theorem** at split and inert maximal
ideals $w \subsetneq \mathcal{O}_E$ of any number field `E` and rank $n \ge 2$. -/
theorem numberField_conjugateSelfDual_ramanujan (E : Type*) [Field E] [NumberField E]
    (c : E ≃+* E) {n : ℕ} (hn : 2 ≤ n)
    (w : Ideal (NumberField.RingOfIntegers E)) [w.IsMaximal]
    (β β_conj : Fin n → ℂ) (σ : Equiv.Perm (Fin n))
    (hroots : ∀ j : Fin n,
      β_conj (σ j) * starRingEnd ℂ (β j) = (Ideal.absNorm w : ℂ) ^ (n - 1))
    (hP_le : ∀ j : Fin n,
      ‖unitarySatakeParam n (numberFieldLocalComponent E n w β) j‖ ≤ 1)
    (hPconj_le : ∀ k : Fin n,
      ‖unitarySatakeParam n
        (numberFieldLocalComponent E n (conjugatePrimeIdeal c w) β_conj) k‖ ≤ 1) :
    (∀ j : Fin n,
      ‖unitarySatakeParam n (numberFieldLocalComponent E n w β) j‖ = 1) ∧
      (∀ j : Fin n,
        ‖unitarySatakeParam n
          (numberFieldLocalComponent E n (conjugatePrimeIdeal c w) β_conj) j‖ = 1) ∧
      HasPureFrobeniusWeight n (numberFieldLocalComponent E n w β) ∧
      HasPureFrobeniusWeight n
        (numberFieldLocalComponent E n (conjugatePrimeIdeal c w) β_conj) := by
  obtain ⟨_, _, _, _, _, hq2⟩ := exists_prime_pow_absNorm_maximal w
  have hpair :
      IsConjugateSelfDualPaired n
        (numberFieldLocalComponent E n w β)
        (numberFieldLocalComponent E n (conjugatePrimeIdeal c w) β_conj) σ := by
    refine ⟨hn, hq2, ?_, hroots⟩
    simp only [numberFieldLocalComponent_residueCard]
    exact absNorm_conjugatePrimeIdeal c w
  exact generalizedRamanujan_of_conjugateSelfDual_upper_bounds hpair hP_le hPconj_le

/-- Unramified local inverse Euler polynomial $P_\alpha(X) = \prod_{j=0}^{n-1} (1 - \alpha_j X)$. -/
def localInverseEulerFactor (n : ℕ) (α : Fin n → ℂ) (X : ℂ) : ℂ := ∏ j : Fin n, (1 - α j * X)

/-- Normalization $P_\alpha(0) = 1$ at $X = 0$. -/
@[scoped simp]
theorem localInverseEulerFactor_zero (n : ℕ) (α : Fin n → ℂ) :
    localInverseEulerFactor n α 0 = 1 := by simp [localInverseEulerFactor]

/-- Unramified local Euler $L$-factor $L_\alpha(X) = P_\alpha(X)^{-1}$. -/
noncomputable def localEulerFactor (n : ℕ) (α : Fin n → ℂ) (X : ℂ) : ℂ :=
  (localInverseEulerFactor n α X)⁻¹

/-- Normalization $L_\alpha(0) = 1$ at $X = 0$. -/
@[scoped simp]
theorem localEulerFactor_zero (n : ℕ) (α : Fin n → ℂ) :
    localEulerFactor n α 0 = 1 := by simp [localEulerFactor]

/-- Two-sided modulus bounds and non-vanishing of $1 - z X$ for $|z| = 1$ and $|X| < 1$. -/
lemma norm_one_sub_mul_bounds_of_unit {z X : ℂ} (hz : ‖z‖ = 1) (hX : ‖X‖ < 1) :
    1 - ‖X‖ ≤ ‖1 - z * X‖ ∧ ‖1 - z * X‖ ≤ 1 + ‖X‖ ∧ 1 - z * X ≠ 0 := by
  have hprod : ‖z * X‖ = ‖X‖ := by rw [norm_mul, hz, one_mul]
  have hlow : 1 - ‖X‖ ≤ ‖1 - z * X‖ := by
    simpa only [norm_one, hprod] using norm_sub_norm_le (1 : ℂ) (z * X)
  have hhigh : ‖1 - z * X‖ ≤ 1 + ‖X‖ := by
    simpa only [norm_one, hprod] using norm_sub_le (1 : ℂ) (z * X)
  have hne : 1 - z * X ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hlow
    linarith
  exact ⟨hlow, hhigh, hne⟩

private lemma real_prod_le_prod {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga0 : 0 ≤ g a := le_trans hfa0 (hfg a (Finset.mem_insert_self a s))
    have hfs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
        (fun i hi => hfg i (Finset.mem_insert_of_mem hi))) hfs0 hga0

/-- Non-vanishing and bounds $(1 - |X|)^n \le |P_\alpha(X)| \le (1 + |X|)^n$ on $|X| < 1$. -/
theorem localInverseEulerFactor_ne_zero_and_bounds {n : ℕ} {α : Fin n → ℂ} {X : ℂ}
    (htemp : IsStrictlyTemperedSatake n α) (hX : ‖X‖ < 1) :
    localInverseEulerFactor n α X ≠ 0 ∧
      (1 - ‖X‖) ^ n ≤ ‖localInverseEulerFactor n α X‖ ∧
      ‖localInverseEulerFactor n α X‖ ≤ (1 + ‖X‖) ^ n := by
  have hfac := fun j => norm_one_sub_mul_bounds_of_unit (htemp.2 j) hX
  have hne : localInverseEulerFactor n α X ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ => (hfac j).2.2)
  have hlow : (1 - ‖X‖) ^ n ≤ ‖localInverseEulerFactor n α X‖ := by
    rw [localInverseEulerFactor, norm_prod]
    calc
      (1 - ‖X‖) ^ n = ∏ _ : Fin n, (1 - ‖X‖) := by simp
      _ ≤ ∏ j : Fin n, ‖1 - α j * X‖ :=
        real_prod_le_prod Finset.univ _ _ (fun _ _ => by linarith) (fun j _ => (hfac j).1)
  have hhigh : ‖localInverseEulerFactor n α X‖ ≤ (1 + ‖X‖) ^ n := by
    rw [localInverseEulerFactor, norm_prod]
    calc
      (∏ j : Fin n, ‖1 - α j * X‖) ≤ ∏ _ : Fin n, (1 + ‖X‖) :=
        real_prod_le_prod Finset.univ _ _ (fun _ _ => norm_nonneg _) (fun j _ => (hfac j).2.1)
      _ = (1 + ‖X‖) ^ n := by simp
  exact ⟨hne, hlow, hhigh⟩

/-- **Sharp Two-Sided Bounds and Non-Vanishing of the Local Euler Factor** on $|X| < 1$. -/
theorem localEulerFactor_ne_zero_and_sharp_bounds {n : ℕ} {α : Fin n → ℂ} {X : ℂ}
    (htemp : IsStrictlyTemperedSatake n α) (hX : ‖X‖ < 1) :
    localEulerFactor n α X ≠ 0 ∧
      (1 + ‖X‖)⁻¹ ^ n ≤ ‖localEulerFactor n α X‖ ∧
      ‖localEulerFactor n α X‖ ≤ (1 - ‖X‖)⁻¹ ^ n := by
  obtain ⟨hne, hlow_inv, hhigh_inv⟩ := localInverseEulerFactor_ne_zero_and_bounds htemp hX
  have hpos_sub : 0 < (1 - ‖X‖) ^ n := pow_pos (by linarith) n
  have hpos_norm : 0 < ‖localInverseEulerFactor n α X‖ := norm_pos_iff.mpr hne
  rw [localEulerFactor, norm_inv]
  refine ⟨inv_ne_zero hne, ?_, ?_⟩
  · rw [inv_pow]
    exact inv_anti₀ hpos_norm hhigh_inv
  · rw [inv_pow]
    exact inv_anti₀ hpos_sub hlow_inv

private lemma differentiable_finset_prod {ι : Type*} (s : Finset ι)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Differentiable ℂ (f i)) :
    Differentiable ℂ (fun X => ∏ i ∈ s, f i X) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro X
    simp only [Finset.prod_empty]
    exact differentiableAt_const (1 : ℂ)
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    have heq : (fun X => ∏ i ∈ insert a s, f i X) = (fun X => f a X * ∏ i ∈ s, f i X) := by
      ext X
      exact Finset.prod_insert ha
    rw [heq]
    intro X
    exact (hfa X).mul (hfs X)

/-- **Holomorphicity and Complex Analyticity of the Local Euler Factor** on $\{X : |X| < 1\}$. -/
theorem analyticOnNhd_localEulerFactor_unitDisk {n : ℕ} {α : Fin n → ℂ}
    (htemp : IsStrictlyTemperedSatake n α) :
    DifferentiableOn ℂ (localEulerFactor n α) {X : ℂ | ‖X‖ < 1} ∧
      AnalyticOnNhd ℂ (localEulerFactor n α) {X : ℂ | ‖X‖ < 1} := by
  have hpoly : Differentiable ℂ (localInverseEulerFactor n α) := by
    unfold localInverseEulerFactor
    refine differentiable_finset_prod Finset.univ (fun j X => 1 - α j * X) (fun j _ => ?_)
    exact (differentiable_const (1 : ℂ)).sub ((differentiable_const (α j)).mul differentiable_id)
  have hdiffOn : DifferentiableOn ℂ (localEulerFactor n α) {X : ℂ | ‖X‖ < 1} :=
    hpoly.differentiableOn.inv (fun _ hX => (localInverseEulerFactor_ne_zero_and_bounds htemp hX).1)
  exact ⟨hdiffOn, hdiffOn.analyticOnNhd (isOpen_lt continuous_norm continuous_const)⟩

/-- **Pole-Freeness and Sharp Bounds on the Dirichlet Half-Line** $s > 0$ ($X = q_w^{-s}$). -/
theorem localEulerFactor_dirichletHalfLine_bounds {n : ℕ} {α : Fin n → ℂ} {q : ℕ} {s : ℝ}
    (htemp : IsStrictlyTemperedSatake n α) (hq : 2 ≤ q) (hs : 0 < s) :
    ‖(((q : ℝ) ^ (-s) : ℝ) : ℂ)‖ < 1 ∧
      localEulerFactor n α (((q : ℝ) ^ (-s) : ℝ) : ℂ) ≠ 0 ∧
      (1 + (q : ℝ) ^ (-s))⁻¹ ^ n ≤
        ‖localEulerFactor n α (((q : ℝ) ^ (-s) : ℝ) : ℂ)‖ ∧
      ‖localEulerFactor n α (((q : ℝ) ^ (-s) : ℝ) : ℂ)‖ ≤
        (1 - (q : ℝ) ^ (-s))⁻¹ ^ n := by
  have hrpow_pos : 0 < (q : ℝ) ^ (-s) := Real.rpow_pos_of_pos (cast_pos_of_two_le hq) (-s)
  have hrpow_lt : (q : ℝ) ^ (-s) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (one_lt_cast_of_two_le hq) (neg_lt_zero.mpr hs)
  have hnorm : ‖(((q : ℝ) ^ (-s) : ℝ) : ℂ)‖ = (q : ℝ) ^ (-s) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrpow_pos)]
  have hX : ‖(((q : ℝ) ^ (-s) : ℝ) : ℂ)‖ < 1 := hnorm.symm ▸ hrpow_lt
  obtain ⟨hne, hlow, hhigh⟩ := localEulerFactor_ne_zero_and_sharp_bounds htemp hX
  rw [hnorm] at hlow hhigh
  exact ⟨hX, hne, hlow, hhigh⟩

/-- When `2 ≤ n`, `HasPureWeight n ((n : ℤ) - 1) S` is equivalent to
`HasPureFrobeniusWeight n (PolarizedLocalComponent.ofShimuraSpectrum S)`. -/
theorem hasPureFrobeniusWeight_ofShimuraSpectrum_iff {n : ℕ} (hn : 2 ≤ n)
    (S : PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.FrobeniusEigenSpectrum n) :
    HasPureFrobeniusWeight n (PolarizedLocalComponent.ofShimuraSpectrum S) ↔
      PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.HasPureWeight
        n ((n : ℤ) - 1) S := by
  unfold HasPureFrobeniusWeight
    PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.HasPureWeight
    PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.IsArchimedeanWeilNumber
  simp only [PolarizedLocalComponent.ofShimuraSpectrum_residueCard,
    PolarizedLocalComponent.ofShimuraSpectrum_frobeniusRoots]
  exact ⟨fun ⟨_, hq, hr⟩ => ⟨hq, fun j => ⟨hq, hr j⟩⟩,
    fun ⟨hq, hw⟩ => ⟨hn, hq, fun j => (hw j).2⟩⟩

/-- **Deligne–Clozel–Shin Unitary Shimura Ramanujan and Euler-Disk Synthesis**. -/
theorem shimuraSpectrum_strictlyTempered_and_eulerDisk {n : ℕ}
    {S : PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.FrobeniusEigenSpectrum n}
    (hn : 2 ≤ n)
    (hS : PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.HasPureWeight
      n ((n : ℤ) - 1) S) :
    IsStrictlyTemperedSatake n
        (unitarySatakeParam n (PolarizedLocalComponent.ofShimuraSpectrum S)) ∧
      IsJacquetShalikaBounded n S.residueCard
        (unitarySatakeParam n (PolarizedLocalComponent.ofShimuraSpectrum S)) ∧
      AnalyticOnNhd ℂ
        (localEulerFactor n (unitarySatakeParam n (PolarizedLocalComponent.ofShimuraSpectrum S)))
        {X : ℂ | ‖X‖ < 1} := by
  have hpure := (hasPureFrobeniusWeight_ofShimuraSpectrum_iff hn S).mpr hS
  have htemp := isStrictlyTemperedSatake_of_pure hpure
  exact ⟨htemp, isJacquetShalikaBounded_of_pure hpure,
    (analyticOnNhd_localEulerFactor_unitDisk htemp).2⟩

/-! ### 4. Ramified Finite Places: Caraiani's Monodromy-Purity and Zelevinsky Segments -/

/-- Langlands–Zelevinsky segment configuration with `r` inducing segments at residue
cardinality `residueCard`, segment lengths `segLen`, and central parameters `cuspidalCenter`. -/
structure ZelevinskySegment (r : ℕ) where
  /-- Residue-field cardinality $q_w$ at the finite place $w$. -/
  residueCard : ℕ
  /-- Bernstein–Zelevinsky segment lengths $m_0, \dots, m_{r-1} \in \mathbb{N}$. -/
  segLen : Fin r → ℕ
  /-- Central supercuspidal inducing parameters $c_0, \dots, c_{r-1} \in \mathbb{C}$. -/
  cuspidalCenter : Fin r → ℂ

/-- Extensionality for `ZelevinskySegment`. -/
theorem ZelevinskySegment.ext {r : ℕ} {Z W : ZelevinskySegment r}
    (hcard : Z.residueCard = W.residueCard) (hlen : Z.segLen = W.segLen)
    (hcen : Z.cuspidalCenter = W.cuspidalCenter) : Z = W := by
  cases Z
  cases W
  simp only [ZelevinskySegment.mk.injEq] at *
  exact ⟨hcard, hlen, hcen⟩

/-- Ambient total rank $n(Z) = \sum_{i=0}^{r-1} m_i$ of a Langlands–Zelevinsky configuration. -/
def segmentTotalRank {r : ℕ} (Z : ZelevinskySegment r) : ℕ := ∑ i : Fin r, Z.segLen i

/-- Spectral modulus $M(q_w, c, t) = |c| \cdot q_w^{t / 2}$ at monodromy step $t \in \mathbb{Z}$. -/
noncomputable def segmentStepModulus (q : ℕ) (c : ℂ) (t : ℤ) : ℝ := ‖c‖ * (q : ℝ) ^ ((t : ℝ) / 2)

/-- At central monodromy step `t = 0`, `segmentStepModulus q c 0` equals `‖c‖`. -/
@[scoped simp]
theorem segmentStepModulus_zero (q : ℕ) (c : ℂ) :
    segmentStepModulus q c 0 = ‖c‖ := by simp [segmentStepModulus]

/-- Pure weight-$(n - 1 + t)$ monodromy-shifted Frobenius eigenvalue $q_w^{(n - 1 + t)/2} c$. -/
noncomputable def monodromyPureEigenvalue (n : ℕ) (q : ℕ) (c : ℂ) (t : ℤ) : ℂ :=
  (((q : ℝ) ^ ((((n : ℝ) - 1) + (t : ℝ)) / 2) : ℝ) : ℂ) * c

/-- Caraiani's tempered Langlands–Zelevinsky decomposition predicate (Caraiani 2012, Cor. 1.3). -/
def IsTemperedZelevinskyDecomposition (r : ℕ) (Z : ZelevinskySegment r) : Prop :=
  2 ≤ segmentTotalRank Z ∧ 2 ≤ Z.residueCard ∧
    (∀ i : Fin r, 1 ≤ Z.segLen i) ∧ ∀ i : Fin r, ‖Z.cuspidalCenter i‖ = 1

/-- Ground producer: unramified/generic principal series in rank $2$ at $q_w = 5$. -/
noncomputable def unramifiedPrincipalRankTwoSegments : ZelevinskySegment 2 where
  residueCard := 5
  segLen := ![1, 1]
  cuspidalCenter := ![(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5]

/-- Residue cardinality of `unramifiedPrincipalRankTwoSegments`. -/
@[scoped simp]
theorem unramifiedPrincipalRankTwoSegments_residueCard :
    unramifiedPrincipalRankTwoSegments.residueCard = 5 := rfl

/-- Total rank of `unramifiedPrincipalRankTwoSegments` equals `2`. -/
@[scoped simp]
theorem unramifiedPrincipalRankTwoSegments_totalRank :
    segmentTotalRank unramifiedPrincipalRankTwoSegments = 2 := by
  simp [segmentTotalRank, unramifiedPrincipalRankTwoSegments, Fin.sum_univ_two]

/-- Ground producer: full Steinberg segment of rank $2$ at $q_w = 5$. -/
def steinbergRankTwoSegment : ZelevinskySegment 1 where
  residueCard := 5
  segLen := ![2]
  cuspidalCenter := ![(1 : ℂ)]

/-- Residue cardinality of `steinbergRankTwoSegment`. -/
@[scoped simp]
theorem steinbergRankTwoSegment_residueCard :
    steinbergRankTwoSegment.residueCard = 5 := rfl

/-- Total rank of `steinbergRankTwoSegment` equals `2`. -/
@[scoped simp]
theorem steinbergRankTwoSegment_totalRank :
    segmentTotalRank steinbergRankTwoSegment = 2 := by
  simp [segmentTotalRank, steinbergRankTwoSegment]

/-- Ground producer: partially ramified Steinberg-plus-character decomposition in rank $3$. -/
noncomputable def partiallyRamifiedRankThreeSegments : ZelevinskySegment 2 where
  residueCard := 5
  segLen := ![2, 1]
  cuspidalCenter := ![(3 + 4 * Complex.I) / 5, (-1 : ℂ)]

/-- Total rank of `partiallyRamifiedRankThreeSegments` equals `3`. -/
@[scoped simp]
theorem partiallyRamifiedRankThreeSegments_totalRank :
    segmentTotalRank partiallyRamifiedRankThreeSegments = 3 := by
  simp [segmentTotalRank, partiallyRamifiedRankThreeSegments, Fin.sum_univ_two]

/-- Ground producer: mixed two-block Speh/Steinberg induction in rank $4$ at $q_w = 5$. -/
noncomputable def mixedSpehSteinbergRankFourSegments : ZelevinskySegment 2 where
  residueCard := 5
  segLen := ![2, 2]
  cuspidalCenter := ![(3 + 4 * Complex.I) / 5, (3 - 4 * Complex.I) / 5]

/-- Total rank of `mixedSpehSteinbergRankFourSegments` equals `4`. -/
@[scoped simp]
theorem mixedSpehSteinbergRankFourSegments_totalRank :
    segmentTotalRank mixedSpehSteinbergRankFourSegments = 4 := by
  simp [segmentTotalRank, mixedSpehSteinbergRankFourSegments, Fin.sum_univ_two]

private lemma norm_three_add_four_I_div_five : ‖((3 : ℂ) + 4 * Complex.I) / 5‖ = 1 := by
  apply norm_sq_eq_one_iff_norm_eq_one.mp
  rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((3 : ℂ) + 4 * Complex.I).re = 3 := by simp
  have him : ((3 : ℂ) + 4 * Complex.I).im = 4 := by simp
  rw [hre, him]
  norm_num

private lemma norm_three_sub_four_I_div_five : ‖((3 : ℂ) - 4 * Complex.I) / 5‖ = 1 := by
  apply norm_sq_eq_one_iff_norm_eq_one.mp
  rw [norm_div, div_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have hre : ((3 : ℂ) - 4 * Complex.I).re = 3 := by simp
  have him : ((3 : ℂ) - 4 * Complex.I).im = -4 := by simp
  rw [hre, him]
  norm_num

/-- `unramifiedPrincipalRankTwoSegments` is a tempered Zelevinsky decomposition of rank `2`. -/
theorem isTemperedZelevinsky_unramifiedPrincipalRankTwo :
    IsTemperedZelevinskyDecomposition 2 unramifiedPrincipalRankTwoSegments := by
  refine ⟨by simp [unramifiedPrincipalRankTwoSegments_totalRank], by decide, ?_, ?_⟩
  · intro i
    fin_cases i
    · decide
    · decide
  · intro i
    fin_cases i
    · exact norm_three_add_four_I_div_five
    · exact norm_three_sub_four_I_div_five

/-- `steinbergRankTwoSegment` is a tempered Zelevinsky decomposition of rank `2`. -/
theorem isTemperedZelevinsky_steinbergRankTwo :
    IsTemperedZelevinskyDecomposition 1 steinbergRankTwoSegment := by
  refine ⟨by simp [steinbergRankTwoSegment_totalRank], by decide, ?_, ?_⟩
  · intro i
    fin_cases i
    decide
  · intro i
    fin_cases i
    change ‖(1 : ℂ)‖ = 1
    exact norm_one

/-- `partiallyRamifiedRankThreeSegments` is a tempered Zelevinsky decomposition of rank `3`. -/
theorem isTemperedZelevinsky_partiallyRamifiedRankThree :
    IsTemperedZelevinskyDecomposition 2 partiallyRamifiedRankThreeSegments := by
  refine ⟨by simp [partiallyRamifiedRankThreeSegments_totalRank], by decide, ?_, ?_⟩
  · intro i
    fin_cases i
    · decide
    · decide
  · intro i
    fin_cases i
    · exact norm_three_add_four_I_div_five
    · change ‖(-1 : ℂ)‖ = 1
      simp

/-- `mixedSpehSteinbergRankFourSegments` is a tempered Zelevinsky decomposition of rank `4`. -/
theorem isTemperedZelevinsky_mixedSpehSteinbergRankFour :
    IsTemperedZelevinskyDecomposition 2 mixedSpehSteinbergRankFourSegments := by
  refine ⟨by simp [mixedSpehSteinbergRankFourSegments_totalRank], by decide, ?_, ?_⟩
  · intro i
    fin_cases i
    · decide
    · decide
  · intro i
    fin_cases i
    · exact norm_three_add_four_I_div_five
    · exact norm_three_sub_four_I_div_five

/-- **Caraiani Ramified Temperedness (Inducing Exponents)**: $(\log |c_i|) / (\log q_w) = 0$. -/
theorem cuspidalCenter_logExponent_eq_zero {r : ℕ} {Z : ZelevinskySegment r}
    (hZ : IsTemperedZelevinskyDecomposition r Z) (i : Fin r) :
    Real.log ‖Z.cuspidalCenter i‖ / Real.log (Z.residueCard : ℝ) = 0 := by
  have hc_ne : Z.cuspidalCenter i ≠ 0 := by
    intro h0
    have hn := hZ.2.2.2 i
    rw [h0, norm_zero] at hn
    norm_num at hn
  exact (norm_eq_one_iff_satakeLogExponent_eq_zero hZ.2.1 hc_ne).mp (hZ.2.2.2 i)

/-- Every Caraiani monodromy-shifted eigenvalue is an Archimedean Weil `Z.residueCard`-number of
weight `(segmentTotalRank Z - 1) + t`. -/
theorem monodromyPureEigenvalue_isWeilNumber {r : ℕ} {Z : ZelevinskySegment r}
    (hZ : IsTemperedZelevinskyDecomposition r Z) (i : Fin r) (t : ℤ) :
    PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity.IsArchimedeanWeilNumber
      Z.residueCard (((segmentTotalRank Z : ℤ) - 1) + t)
      (monodromyPureEigenvalue (segmentTotalRank Z) Z.residueCard (Z.cuspidalCenter i) t) :=
  open PaperLib.NumberTheory.GaloisRepresentations.WeilDelignePurity in by
  rw [isArchimedeanWeilNumber_iff_norm_eq_rpow hZ.2.1,
    monodromyPureEigenvalue, norm_mul, Complex.norm_real]
  have hqnonneg : (0 : ℝ) ≤ (Z.residueCard : ℝ) := le_of_lt (cast_pos_of_two_le hZ.2.1)
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hqnonneg _), hZ.2.2.2 i, mul_one]
  push_cast
  rfl

/-- **Monodromy-Weight Normalization Compatibility**: exact Caraiani step modulus $q_w^{t / 2}$. -/
theorem monodromyNormalizedEigenvalue_modulus {r : ℕ} {Z : ZelevinskySegment r}
    (hZ : IsTemperedZelevinskyDecomposition r Z) (i : Fin r) (t : ℤ) :
    ‖((unitaryScaleFactor (segmentTotalRank Z) Z.residueCard : ℝ) : ℂ) *
        monodromyPureEigenvalue (segmentTotalRank Z) Z.residueCard (Z.cuspidalCenter i) t‖ =
      segmentStepModulus Z.residueCard (Z.cuspidalCenter i) t ∧
      segmentStepModulus Z.residueCard (Z.cuspidalCenter i) t =
        (Z.residueCard : ℝ) ^ ((t : ℝ) / 2) := by
  have hqpos : (0 : ℝ) < (Z.residueCard : ℝ) := cast_pos_of_two_le hZ.2.1
  have hstep :
      segmentStepModulus Z.residueCard (Z.cuspidalCenter i) t =
        (Z.residueCard : ℝ) ^ ((t : ℝ) / 2) := by
    rw [segmentStepModulus, hZ.2.2.2 i, one_mul]
  refine ⟨?_, hstep⟩
  rw [monodromyPureEigenvalue, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real]
  rw [Real.norm_of_nonneg (le_of_lt (unitaryScaleFactor_pos _ hZ.2.1))]
  have hrpos :
      0 ≤ (Z.residueCard : ℝ) ^ (((((segmentTotalRank Z : ℝ) - 1) + (t : ℝ)) / 2)) :=
    Real.rpow_nonneg (le_of_lt hqpos) _
  rw [Real.norm_of_nonneg hrpos, hZ.2.2.2 i, mul_one, unitaryScaleFactor, ← Real.rpow_add hqpos]
  have hexp :
      -(((segmentTotalRank Z : ℝ) - 1) / 2) +
          ((((segmentTotalRank Z : ℝ) - 1) + (t : ℝ)) / 2) =
        (t : ℝ) / 2 := by ring
  rw [hexp, hstep]

/-- **Caraiani Monodromy Spectral Interval** for $|t| \le m_i - 1$. -/
theorem segmentStepModulus_monodromy_interval {r : ℕ} {Z : ZelevinskySegment r}
    (hZ : IsTemperedZelevinskyDecomposition r Z) (i : Fin r) {t : ℤ}
    (ht : |t| ≤ (Z.segLen i : ℤ) - 1) :
    (Z.residueCard : ℝ) ^ (-(((Z.segLen i : ℝ) - 1) / 2)) ≤
        segmentStepModulus Z.residueCard (Z.cuspidalCenter i) t ∧
      segmentStepModulus Z.residueCard (Z.cuspidalCenter i) t ≤
        (Z.residueCard : ℝ) ^ (((Z.segLen i : ℝ) - 1) / 2) := by
  have hq1 : (1 : ℝ) ≤ (Z.residueCard : ℝ) := le_of_lt (one_lt_cast_of_two_le hZ.2.1)
  rw [(monodromyNormalizedEigenvalue_modulus hZ i t).2]
  have habs := abs_le.mp ht
  have hleft_int : (-((Z.segLen i : ℤ) - 1) : ℝ) ≤ (t : ℝ) := by exact_mod_cast habs.1
  have hright_int : (t : ℝ) ≤ (((Z.segLen i : ℤ) - 1 : ℤ) : ℝ) := by exact_mod_cast habs.2
  push_cast at hleft_int hright_int
  exact ⟨Real.rpow_le_rpow_of_exponent_le hq1 (by linarith),
    Real.rpow_le_rpow_of_exponent_le hq1 (by linarith)⟩

/-- **Trivial-Monodromy Characterization of Strict Unit-Circle Modulus**. -/
theorem caraiani_strictly_unitary_iff_all_segments_trivial {r : ℕ} {Z : ZelevinskySegment r}
    (hZ : IsTemperedZelevinskyDecomposition r Z) :
    (∀ (i : Fin r) (t : ℤ), |t| ≤ (Z.segLen i : ℤ) - 1 →
      segmentStepModulus Z.residueCard (Z.cuspidalCenter i) t = 1) ↔
      ∀ i : Fin r, Z.segLen i = 1 := by
  constructor
  · intro hall i
    have hmi : 1 ≤ Z.segLen i := hZ.2.2.1 i
    let t0 : ℤ := (Z.segLen i : ℤ) - 1
    have ht0_abs : |t0| ≤ (Z.segLen i : ℤ) - 1 := by
      rw [abs_of_nonneg (by omega : 0 ≤ t0)]
    have hval := hall i t0 ht0_abs
    rw [(monodromyNormalizedEigenvalue_modulus hZ i t0).2] at hval
    have hq1 : (1 : ℝ) < (Z.residueCard : ℝ) := one_lt_cast_of_two_le hZ.2.1
    have hexp0 : (t0 : ℝ) / 2 = 0 := by
      by_contra hne0
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hlt1 := Real.rpow_lt_one_of_one_lt_of_neg hq1 hlt
        linarith
      · have hgt1 := Real.one_lt_rpow hq1 hgt
        linarith
    have ht0_zero : (t0 : ℝ) = 0 := by linarith
    have ht0_int : t0 = 0 := by exact_mod_cast ht0_zero
    omega
  · intro hones i t ht
    rw [hones i] at ht
    have ht0 : t = 0 := abs_nonpos_iff.mp (by simpa using ht)
    rw [ht0, segmentStepModulus_zero, hZ.2.2.2 i]

/-! ### 5. Hypothesis-Sharpness Counterexamples -/

/-- Unitary Satake parameters $\alpha^{\mathrm{triv}}_j(n, q_w) = q_w^{(n - 1)/2 - j}$ of
$1_{\mathrm{GL}_n}$. -/
noncomputable def trivialEisensteinSatake (n : ℕ) (q : ℕ) (j : Fin n) : ℂ :=
  (((q : ℝ) ^ ((((n : ℝ) - 1) / 2) - ((j : ℕ) : ℝ)) : ℝ) : ℂ)

/-- Leading local Euler-factor pole point $X_{\mathrm{pole}}(n, q_w) = q_w^{-(n - 1)/2}$. -/
noncomputable def eisensteinPolePoint (n : ℕ) (q : ℕ) : ℂ :=
  (((q : ℝ) ^ (-(((n : ℝ) - 1) / 2)) : ℝ) : ℂ)

private lemma norm_trivialEisensteinSatake_eq (n : ℕ) {q : ℕ} (hq : 2 ≤ q) (j : Fin n) :
    ‖trivialEisensteinSatake n q j‖ =
      (q : ℝ) ^ ((((n : ℝ) - 1) / 2) - ((j : ℕ) : ℝ)) := by
  rw [trivialEisensteinSatake, Complex.norm_real]
  exact Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt (cast_pos_of_two_le hq)) _)

/-- For $n \ge 2$ and $q_w \ge 2$, $|\alpha^{\mathrm{triv}}_0(n, q_w)| = q_w^{(n - 1)/2} > 1$. -/
theorem norm_trivialEisensteinSatake_zero_gt_one {n : ℕ} {q : ℕ}
    (hn : 2 ≤ n) (hq : 2 ≤ q) (h0 : 0 < n) :
    1 < ‖trivialEisensteinSatake n q ⟨0, h0⟩‖ := by
  rw [norm_trivialEisensteinSatake_eq n hq ⟨0, h0⟩]
  simp only [Nat.cast_zero, sub_zero]
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  exact Real.one_lt_rpow (one_lt_cast_of_two_le hq) (by linarith)

private lemma sum_centered_progression (n : ℕ) :
    (∑ j : Fin n, ((((n : ℝ) - 1) / 2) - ((j : ℕ) : ℝ))) = 0 := by
  rw [Finset.sum_sub_distrib]
  have hconst : (∑ _ : Fin n, (((n : ℝ) - 1) / 2)) = (n : ℝ) * (((n : ℝ) - 1) / 2) := by simp
  have hrange : (∑ j : Fin n, ((j : ℕ) : ℝ)) = ((∑ i ∈ Finset.range n, i : ℕ) : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (i : ℝ)) n]
    push_cast
    rfl
  have hgauss_nat : 2 * (∑ i ∈ Finset.range n, i) = n * (n - 1) := by
    have hg := Finset.sum_range_id_mul_two n
    linarith
  rw [hconst, hrange]
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel m 1] at hgauss_nat
    have hgauss_real : (2 : ℝ) * ((∑ i ∈ Finset.range (m + 1), i : ℕ) : ℝ) =
        ((m + 1 : ℕ) : ℝ) * (m : ℝ) := by exact_mod_cast hgauss_nat
    push_cast at hgauss_real ⊢
    linarith

/-- **Eisenstein Sharpness (Necessity of Cuspidality)**: $1_{\mathrm{GL}_n}$ violates both
`IsStrictlyTemperedSatake` and `IsJacquetShalikaBounded` despite unit determinant modulus. -/
theorem trivialEisenstein_not_tempered_or_jacquetShalika {n : ℕ} {q : ℕ}
    (hn : 2 ≤ n) (hq : 2 ≤ q) :
    ¬ IsStrictlyTemperedSatake n (trivialEisensteinSatake n q) ∧
      ¬ IsJacquetShalikaBounded n q (trivialEisensteinSatake n q) ∧
      ∏ j : Fin n, ‖trivialEisensteinSatake n q j‖ = 1 := by
  have h0 : 0 < n := by omega
  have hgt1 := norm_trivialEisensteinSatake_zero_gt_one hn hq h0
  refine ⟨fun htemp => by linarith [htemp.2 ⟨0, h0⟩], ?_, ?_⟩
  · intro hjs
    have hbound := hjs.2.2.2 ⟨0, h0⟩
    rw [satakeLogExponent, norm_trivialEisensteinSatake_eq n hq ⟨0, h0⟩] at hbound
    simp only [Nat.cast_zero, sub_zero] at hbound
    rw [Real.log_rpow (cast_pos_of_two_le hq),
      mul_div_cancel_right₀ _ (ne_of_gt (log_pos_of_two_le hq))] at hbound
    have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have habs : ((n : ℝ) - 1) / 2 ≤ |((n : ℝ) - 1) / 2| := le_abs_self _
    linarith
  · have hprod_eq :
        (∏ j : Fin n, ‖trivialEisensteinSatake n q j‖) =
          ∏ j : Fin n, (q : ℝ) ^ ((((n : ℝ) - 1) / 2) - ((j : ℕ) : ℝ)) :=
      Finset.prod_congr rfl (fun j _ => norm_trivialEisensteinSatake_eq n hq j)
    rw [hprod_eq, ← Real.rpow_sum_of_pos (cast_pos_of_two_le hq),
      sum_centered_progression n, Real.rpow_zero]

/-- **Eisenstein Pole Inside the Open Unit Disk**: $0 < |X_{\mathrm{pole}}| < 1$ and
$P_{\alpha^{\mathrm{triv}}}(X_{\mathrm{pole}}) = 0$. -/
theorem trivialEisenstein_pole_in_open_unit_disk {n : ℕ} {q : ℕ}
    (hn : 2 ≤ n) (hq : 2 ≤ q) :
    0 < ‖eisensteinPolePoint n q‖ ∧
      ‖eisensteinPolePoint n q‖ < 1 ∧
      localInverseEulerFactor n (trivialEisensteinSatake n q) (eisensteinPolePoint n q) = 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_pos_of_two_le hq
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hrpos : 0 < (q : ℝ) ^ (-(((n : ℝ) - 1) / 2)) := Real.rpow_pos_of_pos hqpos _
  have hrlt : (q : ℝ) ^ (-(((n : ℝ) - 1) / 2)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (one_lt_cast_of_two_le hq) (by linarith)
  have hnorm : ‖eisensteinPolePoint n q‖ = (q : ℝ) ^ (-(((n : ℝ) - 1) / 2)) := by
    rw [eisensteinPolePoint, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hrpos)]
  refine ⟨by linarith, by linarith, ?_⟩
  rw [localInverseEulerFactor]
  have h0 : 0 < n := by omega
  refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, h0⟩ : Fin n)) ?_
  rw [trivialEisensteinSatake, eisensteinPolePoint]
  simp only [Nat.cast_zero, sub_zero]
  rw [← Complex.ofReal_mul, ← Real.rpow_add hqpos, add_neg_cancel, Real.rpow_zero]
  rw [Complex.ofReal_one, sub_self]

/-- Saito–Kurokawa Arthur-type Satake tuple $(q_w^{1/2}, q_w^{-1/2}, u, \overline{u})$. -/
noncomputable def saitoKurokawaArthurSatake (q : ℕ) (u : ℂ) : Fin 4 → ℂ :=
  ![(((q : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ),
    (((q : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ),
    u,
    starRingEnd ℂ u]

/-- Rank-`4` Frobenius component with unitary Satake tuple `saitoKurokawaArthurSatake q u`. -/
noncomputable def saitoKurokawaArthurComponent (q : ℕ) (u : ℂ) : PolarizedLocalComponent 4 where
  residueCard := q
  frobeniusRoots :=
    ![((q : ℂ) ^ 2), (q : ℂ),
      (((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * u,
      (((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * starRingEnd ℂ u]

/-- Residue cardinality projection of `saitoKurokawaArthurComponent`. -/
@[scoped simp]
theorem saitoKurokawaArthurComponent_residueCard (q : ℕ) (u : ℂ) :
    (saitoKurokawaArthurComponent q u).residueCard = q := rfl

/-- Transposition $\sigma_{\mathrm{SK}} = (0 \, 1) \in \mathfrak{S}_4$. -/
def saitoKurokawaSwap : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) (1 : Fin 4)

private lemma rpow_three_halves_sq {q : ℕ} (hq : 2 ≤ q) :
    ((q : ℝ) ^ ((3 : ℝ) / 2)) * ((q : ℝ) ^ ((3 : ℝ) / 2)) = (q : ℝ) ^ (3 : ℕ) := by
  rw [← Real.rpow_add (cast_pos_of_two_le hq)]
  have h3 : (3 : ℝ) / 2 + (3 : ℝ) / 2 = ((3 : ℕ) : ℝ) := by norm_num
  rw [h3, Real.rpow_natCast]

/-- **Arthur Packet Symmetry and Unit Determinant** for $q_w \ge 2$ and $|u| = 1$. -/
theorem saitoKurokawaArthur_conjugateSelfDual_and_det_one {q : ℕ} {u : ℂ}
    (hq : 2 ≤ q) (hu : ‖u‖ = 1) :
    IsConjugateSelfDualPaired 4
        (saitoKurokawaArthurComponent q u)
        (saitoKurokawaArthurComponent q u) saitoKurokawaSwap ∧
      ∏ j : Fin 4, saitoKurokawaArthurSatake q u j = 1 ∧
      ∏ j : Fin 4, ‖saitoKurokawaArthurSatake q u j‖ = 1 := by
  have hu_conj : u * starRingEnd ℂ u = 1 := mul_conj_eq_one_of_norm_eq_one hu
  have h12 :
      (((q : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) * (((q : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add (cast_pos_of_two_le hq), add_neg_cancel]
    rw [Real.rpow_zero, Complex.ofReal_one]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by decide, hq, rfl, fun j => ?_⟩
    fin_cases j
    · change (q : ℂ) * starRingEnd ℂ ((q : ℂ) ^ 2) = (q : ℂ) ^ 3
      rw [map_pow, Complex.conj_natCast]
      ring
    · change ((q : ℂ) ^ 2) * starRingEnd ℂ (q : ℂ) = (q : ℂ) ^ 3
      rw [Complex.conj_natCast]
      ring
    · change ((((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * u) *
          starRingEnd ℂ ((((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * u) = (q : ℂ) ^ 3
      rw [map_mul, Complex.conj_ofReal]
      have hreord :
          ((((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * u) *
              ((((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * starRingEnd ℂ u) =
            ((((q : ℝ) ^ ((3 : ℝ) / 2) * (q : ℝ) ^ ((3 : ℝ) / 2) : ℝ)) : ℂ) *
              (u * starRingEnd ℂ u) := by
        push_cast
        ring
      rw [hreord, hu_conj, mul_one, rpow_three_halves_sq hq]
      push_cast
      rfl
    · change ((((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * starRingEnd ℂ u) *
          starRingEnd ℂ ((((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * starRingEnd ℂ u) =
            (q : ℂ) ^ 3
      rw [map_mul, Complex.conj_ofReal, RingHomCompTriple.comp_apply, RingHom.id_apply]
      have hreord :
          ((((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * starRingEnd ℂ u) *
              ((((q : ℝ) ^ ((3 : ℝ) / 2) : ℝ) : ℂ) * u) =
            ((((q : ℝ) ^ ((3 : ℝ) / 2) * (q : ℝ) ^ ((3 : ℝ) / 2) : ℝ)) : ℂ) *
              (u * starRingEnd ℂ u) := by
        push_cast
        ring
      rw [hreord, hu_conj, mul_one, rpow_three_halves_sq hq]
      push_cast
      rfl
  · rw [Fin.prod_univ_four]
    change (((q : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        (((q : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) * u * starRingEnd ℂ u = 1
    rw [h12, one_mul, hu_conj]
  · rw [← norm_prod, Fin.prod_univ_four]
    change ‖(((q : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        (((q : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) * u * starRingEnd ℂ u‖ = 1
    rw [h12, one_mul, hu_conj, norm_one]

/-- **Arthur Packet Non-Temperedness and Disk Pole** for $q_w \ge 2$ and $|u| = 1$. -/
theorem saitoKurokawaArthur_not_tempered_and_disk_pole {q : ℕ} {u : ℂ}
    (hq : 2 ≤ q) (hu : ‖u‖ = 1) :
    ¬ IsStrictlyTemperedSatake 4 (saitoKurokawaArthurSatake q u) ∧
      ¬ HasPureFrobeniusWeight 4 (saitoKurokawaArthurComponent q u) ∧
      ‖saitoKurokawaArthurSatake q u 2‖ = 1 ∧
      localInverseEulerFactor 4 (saitoKurokawaArthurSatake q u)
        (((q : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) = 0 := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_pos_of_two_le hq
  have hq1 : (1 : ℝ) < (q : ℝ) := one_lt_cast_of_two_le hq
  have hgt1 : 1 < ‖saitoKurokawaArthurSatake q u 0‖ := by
    change 1 < ‖(((q : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ)‖
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hqpos) _)]
    exact Real.one_lt_rpow hq1 (by norm_num)
  refine ⟨fun htemp => by linarith [htemp.2 0], ?_, hu, ?_⟩
  · intro hpure
    have hroot0 := hpure.2.2 0
    change ‖((q : ℂ) ^ 2)‖ ^ 2 = (q : ℝ) ^ ((4 : ℤ) - 1) at hroot0
    rw [norm_pow, Complex.norm_natCast, ← pow_mul] at hroot0
    have hzpow : (q : ℝ) ^ ((4 : ℤ) - 1) = (q : ℝ) ^ (3 : ℕ) := by norm_num
    rw [hzpow] at hroot0
    have hq_gt : (q : ℝ) ^ (3 : ℕ) < (q : ℝ) ^ (2 * 2) := pow_lt_pow_right₀ hq1 (by decide)
    linarith
  · rw [localInverseEulerFactor]
    refine Finset.prod_eq_zero (Finset.mem_univ (0 : Fin 4)) ?_
    change 1 - (((q : ℝ) ^ ((1 : ℝ) / 2) : ℝ) : ℂ) *
        (((q : ℝ) ^ (-((1 : ℝ) / 2)) : ℝ) : ℂ) = 0
    rw [← Complex.ofReal_mul, ← Real.rpow_add hqpos, add_neg_cancel, Real.rpow_zero]
    rw [Complex.ofReal_one, sub_self]

/-- **Violation of the Ramanujan–Petersson Hecke Trace Bound Without Regularity**:
$|T_1(\alpha^{\mathrm{SK}}(q_w, 1))| > 4$ for every $q_w \ge 2$. -/
theorem saitoKurokawaArthur_heckeTrace_exceeds_four {q : ℕ} (hq : 2 ≤ q) :
    4 < ‖heckeTrace 4 (saitoKurokawaArthurSatake q 1)‖ := by
  have hqpos : (0 : ℝ) < (q : ℝ) := cast_pos_of_two_le hq
  set r : ℝ := (q : ℝ) ^ ((1 : ℝ) / 2)
  set rinv : ℝ := (q : ℝ) ^ (-((1 : ℝ) / 2))
  have hr_gt1 : 1 < r := Real.one_lt_rpow (one_lt_cast_of_two_le hq) (by norm_num)
  have hrinv_pos : 0 < rinv := Real.rpow_pos_of_pos hqpos _
  have hmul : r * rinv = 1 := by
    dsimp only [r, rinv]
    rw [← Real.rpow_add hqpos, add_neg_cancel, Real.rpow_zero]
  have hamgm : 2 < r + rinv := by
    have hsq : 0 < (r - 1) ^ 2 := sq_pos_of_ne_zero (by linarith)
    nlinarith
  have hsum : heckeTrace 4 (saitoKurokawaArthurSatake q 1) = ((r + rinv + 2 : ℝ) : ℂ) := by
    rw [heckeTrace, Fin.sum_univ_four]
    change (r : ℂ) + (rinv : ℂ) + (1 : ℂ) + starRingEnd ℂ (1 : ℂ) = ((r + rinv + 2 : ℝ) : ℂ)
    rw [map_one]
    push_cast
    ring
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

end NumberTheory.ArchimedeanRamanujan

end
