module

public import PaperLib.NumberTheory.HermitianLattices.WeylInvariantDegrees
public import PaperLib.NumberTheory.HermitianLattices.BraunRamifiedDensity
public import PaperLib.NumberTheory.HermitianLattices.HurwitzNegativeValues
public import PaperLib.NumberTheory.HermitianLattices.CriticalBernoulliPairing
public import PaperLib.NumberTheory.HermitianLattices.ArchimedeanUnitaryVolume
public import PaperLib.NumberTheory.HermitianLattices.GaussianEisensteinGenus

@[expose] public section

/-!
# Generalized Bernoulli Rationality, Archimedean Period Cancellation, and Hermitian Genus Mass

This headline module synthesizes the Weyl-invariant Artin--Tate motive theory of unitary groups
(`WeylInvariantDegrees`), Hensel-stabilized Braun representation densities and Prasad--Braun
ramified modification factors (`BraunRamifiedDensity`), Washington's non-positive Dirichlet and
Riemann $L$-value evaluations (`HurwitzNegativeValues`), quadratic Gauss-sum critical pairings
(`CriticalBernoulliPairing`), Macdonald--Prasad compact unitary Haar periods and discriminant
radical cancellation (`ArchimedeanUnitaryVolume`), and explicit Gaussian and Eisenstein integral
Hermitian lattice genera (`GaussianEisensteinGenus`) into a unified unconditional theory of the
motivic Bernoulli--Hurwitz genus mass of definite Hermitian lattices over imaginary quadratic
fields, following B. H. Gross (*Invent. Math.* **130**, 1997, 287--313), G. Prasad (*Publ. Math.
IHÉS* **69**, 1989, 91--117), and G. Shimura (*Arithmetic and Analytic Theories of Quadratic Forms
and Clifford Groups*, Amer. Math. Soc., 2004).

## Main definitions and results

* **Motivic Bernoulli--Hurwitz Principal Mass & Gross Motive Bridge**
  (`bernoulliHurwitzMass`, `evenDegreeEulerFactor`, `evenDegreeAbsEulerFactor`,
  `bernoulliHurwitzMass_pos`, `bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod`,
  `bernoulliHurwitzMass_eq_two_inv_pow_mul_norm_prod_LValueNeg`,
  `motiveBernoulliProduct_unitaryGrossMotive_eq`,
  `abs_motiveBernoulliProduct_unitaryGrossMotive_eq`):
  strict positivity for every primitive odd quadratic character $\chi_E$ and all ranks $n \ge 0$,
  exact $2^{-n}$ bridges to non-positive $L$-value products, and the universal level-change Euler
  factor identity relating `motiveBernoulliProduct (unitaryGrossMotive χE n)` to
  `bernoulliHurwitzMass χE n`.
* **Simultaneous $\pi^{n(n+1)/2}$ and $\sqrt{D}$ Period Cancellation & Functional Duality**
  (`positiveLVal_prod_mul_odd_radical_div_prasadPeriod`,
  `positiveLVal_prod_mul_sqrt_pow_div_prasadPeriod`,
  `positiveLVal_prod_mul_sqrt_glPiExp_div_prasadPeriod`,
  `positiveLVal_prod_mul_sqrt_pow_div_compactUnitaryVolume`,
  `positiveLVal_prod_eq_prasadPeriod_mul_norm_LValueNeg`,
  `positiveLVal_prod_mul_sqrt_pow_eq_prasadPeriod_mul_norm_LValueNeg`):
  unconditional cancellation of every power of $\pi$ and every $\sqrt{D}$ radical across positive
  critical $L$-products divided by both $\Omega_\infty(n)$ and $\mathrm{vol}(\mathrm{U}(n))$,
  together with positive-vs-negative $L$-product functional duality and concrete Gaussian ($D = 4$)
  and Eisenstein ($D = 3$) critical ratio evaluations.
* **Prasad--Braun Calibrated Genus Mass & Concrete Lattice Identities**
  (`calibratedUnimodularGenusMass`, `sModifiedGenusMass`, `calibratedUnimodularGenusMass_pos`,
  `concreteGenusMass_stdGaussianLattice_eq_calibrated_of_le_four`,
  `concreteGenusMass_stdEisensteinLattice_eq_calibrated_of_le_four`,
  `concreteGenusMass_det5GaussianPair_eq_calibrated`,
  `det5GaussianPair_multiclass_insufficiency`):
  strict positivity, $S$-arithmetic Euler modification laws, first-principles Braun calibration in
  ranks $1$ and $2$, exact genus mass identities on `stdGaussianLattice n` and
  `stdEisensteinLattice n` for $1 \le n \le 4$, and complete mass exhaustion ($1/16 + 1/8 = 3/16$)
  on the two-class determinant-$5$ genus `{gaussianLatticeDiag15, gaussianLatticeSkewDet5}`.
* **Sharpness & Obstruction Suite**
  (`irrational_positiveLVal_prod_scaled_iff`, `irrational_positiveLVal_chiNegThree_omit_sqrt`,
  `bernoulliHurwitzMass_lt_calibrated_of_even`,
  `ramified_omission_failure_gaussian_and_eisenstein`,
  `even_character_bernoulliHurwitzMass_eq_zero`,
  `real_quadratic_sharpness_chiPosFive_and_chiPosEight`,
  `imprimitiveChiNegFourModTwenty_mass_vanishing_sharpness`,
  `indefinite_hyperbolic_automorphism_obstruction`):
  irrationality under discriminant-exponent parity mismatch (instantiated at $D = 3$), strict
  ramified-factor gap at all positive even ranks, real-quadratic parity vanishing ($D = 5, 8$),
  imprimitive split-prime vanishing ($D = 20$), and infinite automorphism group obstruction on the
  indefinite hyperbolic Hermitian form over $\mathbb{Z}[i]$.
-/

namespace NumberTheory.HermitianLattices

open Complex Finset Matrix
open scoped Real ComplexConjugate ComplexOrder

attribute [local instance] instDiscreteComplexStarRingGaussianInt instFiniteIntegralUnitaryAut

/-! ### 1. General-CM Motivic Bernoulli--Hurwitz Principal Mass and Gross Motive Bridge -/

/-- The principal motivic Bernoulli--Hurwitz mass
$\mathcal{M}_{\mathrm{BH}}(\chi_E, n) := \prod_{j=1}^n |B_{j, \chi_E^{(j)}}| / (2j) \in \mathbb{Q}$
of the rank-$n$ unitary Gross motive attached to a rational Dirichlet character `χE` modulo `D`
(\label{def:hl-bhm-principal-mass}). -/
noncomputable def bernoulliHurwitzMass {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (n : ℕ) : ℚ :=
  ∏ j ∈ Finset.Icc 1 n, primUnitaryBernoulliRatAbs χE j

/-- Signed even-degree prime-divisor level-change Euler product
$\prod_{1 \le j \le n,\, j\text{ even}} \prod_{p \mid D} (1 - p^{j - 1}) \in \mathbb{Q}$ comparing
the uniform-modulus motive `unitaryGrossMotive χE n` against primitive Riemann zeta factors in even
degrees (\label{def:hl-bhm-principal-mass}). -/
def evenDegreeEulerFactor (D n : ℕ) : ℚ :=
  ∏ j ∈ (Finset.Icc 1 n).filter Even, ∏ p ∈ D.primeFactors, (1 - (p : ℚ) ^ (j - 1))

/-- Positive even-degree prime-divisor level-change Euler product
$\prod_{1 \le j \le n,\, j\text{ even}} \prod_{p \mid D} (p^{j - 1} - 1) \in \mathbb{Q}$ governing
the absolute value of `motiveBernoulliProduct (unitaryGrossMotive χE n)`
(\label{def:hl-bhm-principal-mass}). -/
def evenDegreeAbsEulerFactor (D n : ℕ) : ℚ :=
  ∏ j ∈ (Finset.Icc 1 n).filter Even, ∏ p ∈ D.primeFactors, ((p : ℚ) ^ (j - 1) - 1)

/-- At rank $n = 0$, `bernoulliHurwitzMass χE 0 = 1` (\label{def:hl-bhm-principal-mass}). -/
@[simp]
theorem bernoulliHurwitzMass_zero {D : ℕ} [NeZero D] (χE : DirichletCharacter ℚ D) :
    bernoulliHurwitzMass χE 0 = 1 := by simp [bernoulliHurwitzMass]

/-- Step recurrence `bernoulliHurwitzMass χE (n + 1) = bernoulliHurwitzMass χE n *
primUnitaryBernoulliRatAbs χE (n + 1)` (\label{def:hl-bhm-principal-mass}). -/
theorem bernoulliHurwitzMass_succ {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (n : ℕ) :
    bernoulliHurwitzMass χE (n + 1) =
      bernoulliHurwitzMass χE n * primUnitaryBernoulliRatAbs χE (n + 1) := by
  rw [bernoulliHurwitzMass, bernoulliHurwitzMass]
  exact Finset.prod_Icc_succ_top (Nat.le_add_left 1 n) (primUnitaryBernoulliRatAbs χE)

/-- Rank-$1$ evaluation `bernoulliHurwitzMass χE 1 = |B_{1, χE}| / 2`
(\label{def:hl-bhm-principal-mass}). -/
theorem bernoulliHurwitzMass_one {D : ℕ} [NeZero D] (χE : DirichletCharacter ℚ D) :
    bernoulliHurwitzMass χE 1 = |χE.generalizedBernoulli 1| / 2 := by
  rw [bernoulliHurwitzMass, Finset.Icc_self, Finset.prod_singleton,
    primUnitaryBernoulliRatAbs_of_odd χE odd_one, Nat.cast_one, mul_one]

/-- Nonnegativity `0 ≤ bernoulliHurwitzMass χE n` for every character `χE` and rank `n`
(\label{def:hl-bhm-principal-mass}). -/
theorem bernoulliHurwitzMass_nonneg {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (n : ℕ) :
    0 ≤ bernoulliHurwitzMass χE n := by
  rw [bernoulliHurwitzMass]
  refine Finset.prod_nonneg fun j _ ↦ ?_
  rcases j.even_or_odd with hje | hjo
  · rw [primUnitaryBernoulliRatAbs_of_even χE hje]
    positivity
  · rw [primUnitaryBernoulliRatAbs_of_odd χE hjo]
    positivity

/-- At rank $n = 0$, `evenDegreeEulerFactor D 0 = 1` (\label{def:hl-bhm-principal-mass}). -/
@[simp]
theorem evenDegreeEulerFactor_zero (D : ℕ) : evenDegreeEulerFactor D 0 = 1 := by
  simp [evenDegreeEulerFactor]

/-- At modulus $D = 1$, `evenDegreeEulerFactor 1 n = 1` (\label{def:hl-bhm-principal-mass}). -/
@[simp]
theorem evenDegreeEulerFactor_one_left (n : ℕ) : evenDegreeEulerFactor 1 n = 1 := by
  simp [evenDegreeEulerFactor]

/-- At rank $n = 1$, `evenDegreeEulerFactor D 1 = 1` (\label{def:hl-bhm-principal-mass}). -/
@[simp]
theorem evenDegreeEulerFactor_rank_one (D : ℕ) : evenDegreeEulerFactor D 1 = 1 := by
  have hempty : (Finset.Icc 1 1).filter Even = ∅ := by decide
  rw [evenDegreeEulerFactor, hempty, Finset.prod_empty]

/-- At rank $n = 0$, `evenDegreeAbsEulerFactor D 0 = 1` (\label{def:hl-bhm-principal-mass}). -/
@[simp]
theorem evenDegreeAbsEulerFactor_zero (D : ℕ) : evenDegreeAbsEulerFactor D 0 = 1 := by
  simp [evenDegreeAbsEulerFactor]

/-- At rank $n = 1$, `evenDegreeAbsEulerFactor D 1 = 1` (\label{def:hl-bhm-principal-mass}). -/
@[simp]
theorem evenDegreeAbsEulerFactor_rank_one (D : ℕ) : evenDegreeAbsEulerFactor D 1 = 1 := by
  have hempty : (Finset.Icc 1 1).filter Even = ∅ := by decide
  rw [evenDegreeAbsEulerFactor, hempty, Finset.prod_empty]

private lemma one_lt_prime_pow_sub_one {p j : ℕ} (hp : p.Prime) (hj : Even j) (hj1 : 1 ≤ j) :
    (1 : ℚ) < (p : ℚ) ^ (j - 1) := by
  rcases hj with ⟨m, rfl⟩
  have hsub : 1 ≤ m + m - 1 := by omega
  have hp2 : (2 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.two_le
  have hpow : (2 : ℚ) ≤ (p : ℚ) ^ (m + m - 1) :=
    le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) hsub)
      (pow_le_pow_left₀ (by norm_num) hp2 _)
  linarith

/-- Strict positivity `0 < evenDegreeAbsEulerFactor D n` for all $D, n \in \mathbb{N}$
(\label{def:hl-bhm-principal-mass}). -/
theorem evenDegreeAbsEulerFactor_pos (D n : ℕ) : 0 < evenDegreeAbsEulerFactor D n := by
  rw [evenDegreeAbsEulerFactor]
  refine Finset.prod_pos fun j hj ↦ Finset.prod_pos fun p hp ↦ ?_
  have hj_mem := Finset.mem_filter.mp hj
  have hgt := one_lt_prime_pow_sub_one (Nat.prime_of_mem_primeFactors hp)
    hj_mem.2 (Finset.mem_Icc.mp hj_mem.1).1
  linarith

/-- Exact magnitude identity `|evenDegreeEulerFactor D n| = evenDegreeAbsEulerFactor D n`
(\label{def:hl-bhm-principal-mass}). -/
theorem abs_evenDegreeEulerFactor_eq (D n : ℕ) :
    |evenDegreeEulerFactor D n| = evenDegreeAbsEulerFactor D n := by
  rw [evenDegreeEulerFactor, evenDegreeAbsEulerFactor, Finset.abs_prod]
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [Finset.abs_prod]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have hj_mem := Finset.mem_filter.mp hj
  have hgt := one_lt_prime_pow_sub_one (Nat.prime_of_mem_primeFactors hp)
    hj_mem.2 (Finset.mem_Icc.mp hj_mem.1).1
  rw [abs_sub_comm, abs_of_pos (by linarith)]

/-- Strict nonvanishing `evenDegreeEulerFactor D n ≠ 0` for all $D, n \in \mathbb{N}$
(\label{def:hl-bhm-principal-mass}). -/
theorem evenDegreeEulerFactor_ne_zero (D n : ℕ) : evenDegreeEulerFactor D n ≠ 0 := by
  intro hz
  have habs := abs_evenDegreeEulerFactor_eq D n
  rw [hz, abs_zero] at habs
  exact (ne_of_gt (evenDegreeAbsEulerFactor_pos D n)) habs.symm

/-- Strict positivity `0 < bernoulliHurwitzMass χE n` for every primitive odd quadratic character
`χE` and every rank $n \in \mathbb{N}$ (\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
theorem bernoulliHurwitzMass_pos {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) :
    0 < bernoulliHurwitzMass χE n := by
  rw [bernoulliHurwitzMass]
  exact Finset.prod_pos fun j hj ↦
    primUnitaryBernoulliRatAbs_pos hprim hquad hodd (Finset.mem_Icc.mp hj).1

/-- Factorwise bridge `primUnitaryBernoulliRatAbs χE j = |primUnitaryBernoulliRat χE j| / 2`
(\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
theorem primUnitaryBernoulliRatAbs_eq_half_abs {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (j : ℕ) :
    primUnitaryBernoulliRatAbs χE j = |primUnitaryBernoulliRat χE j| / 2 := by
  have hj_nonneg : (0 : ℚ) ≤ (j : ℚ) := Nat.cast_nonneg j
  rcases j.even_or_odd with hje | hjo
  · rw [primUnitaryBernoulliRatAbs_of_even χE hje, primUnitaryBernoulliRat_of_even χE hje,
      abs_div, abs_neg, abs_of_nonneg hj_nonneg, div_div, mul_comm (j : ℚ) 2]
  · rw [primUnitaryBernoulliRatAbs_of_odd χE hjo, primUnitaryBernoulliRat_of_odd χE hjo,
      abs_div, abs_neg, abs_of_nonneg hj_nonneg, div_div, mul_comm (j : ℚ) 2]

/-- Rational special-value bridge: `bernoulliHurwitzMass χE n` equals $2^{-n}$ times the absolute
value of Gross's rational Bernoulli product $\prod_{j=1}^n (-B_{j, \chi_E^{(j)}} / j)$
(\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
theorem bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (n : ℕ) :
    bernoulliHurwitzMass χE n =
      (2 : ℚ)⁻¹ ^ n * |∏ j ∈ Finset.Icc 1 n, primUnitaryBernoulliRat χE j| := by
  have hcard : (Finset.Icc 1 n).card = n := by simp
  rw [bernoulliHurwitzMass, Finset.abs_prod]
  have hcongr :
      ∏ j ∈ Finset.Icc 1 n, primUnitaryBernoulliRatAbs χE j =
        ∏ j ∈ Finset.Icc 1 n, ((2 : ℚ)⁻¹ * |primUnitaryBernoulliRat χE j|) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [primUnitaryBernoulliRatAbs_eq_half_abs, div_eq_inv_mul]
  rw [hcongr, Finset.prod_mul_distrib, Finset.prod_const, hcard]

/-- Equivalent $2^n$-scaled form `2^n * bernoulliHurwitzMass χE n = |∏_{j=1}^n
primUnitaryBernoulliRat χE j|` (\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
theorem two_pow_mul_bernoulliHurwitzMass_eq_abs_prod {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (n : ℕ) :
    (2 : ℚ) ^ n * bernoulliHurwitzMass χE n =
      |∏ j ∈ Finset.Icc 1 n, primUnitaryBernoulliRat χE j| := by
  rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod, ← mul_assoc, ← mul_pow]
  norm_num

/-- Complex non-positive $L$-value factor bridge: `(bernoulliHurwitzMass χE n : ℝ)` equals
$2^{-n} \prod_{j=1}^n \|L^{\mathrm{unit}}(\chi_E, j)\|$
(\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
theorem bernoulliHurwitzMass_eq_two_inv_pow_mul_norm_LValueNeg {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (n : ℕ) :
    (bernoulliHurwitzMass χE n : ℝ) =
      (2 : ℝ)⁻¹ ^ n * ∏ j ∈ Finset.Icc 1 n, ‖primUnitaryLValueNeg χE j‖ := by
  rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod, Finset.abs_prod]
  push_cast
  congr 1
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [primUnitaryLValueNeg_eq_algebraMap_primUnitaryBernoulliRat χE (Finset.mem_Icc.mp hj).1]
  have hcast : algebraMap ℚ ℂ (primUnitaryBernoulliRat χE j) =
      ((primUnitaryBernoulliRat χE j : ℝ) : ℂ) := by simp
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]

/-- Complex non-positive $L$-product norm bridge: `(bernoulliHurwitzMass χE n : ℝ)` equals
$2^{-n} \bigl\|\prod_{j=1}^n L^{\mathrm{unit}}(\chi_E, j)\bigr\|$
(\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
theorem bernoulliHurwitzMass_eq_two_inv_pow_mul_norm_prod_LValueNeg {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (n : ℕ) :
    (bernoulliHurwitzMass χE n : ℝ) =
      (2 : ℝ)⁻¹ ^ n * ‖∏ j ∈ Finset.Icc 1 n, primUnitaryLValueNeg χE j‖ := by
  rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_norm_LValueNeg, ← norm_prod]

private lemma list_prod_map_range'_one_eq_prod_Icc {M : Type*} [CommMonoid M]
    (f : ℕ → M) (n : ℕ) :
    ((List.range' 1 n).map f).prod = ∏ j ∈ Finset.Icc 1 n, f j := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hrange : List.range' 1 (k + 1) = List.range' 1 k ++ [k + 1] := by
      rw [List.range'_concat, Nat.one_mul, Nat.add_comm]
    rw [hrange, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, ih,
      Finset.prod_Icc_succ_top (Nat.le_add_left 1 k)]

private lemma quad_pow_odd_eq_self {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hquad : χE.IsQuadratic) {j : ℕ} (hj : Odd j) :
    χE ^ j = χE := by
  rcases hj with ⟨k, rfl⟩
  have hj_ne : 2 * k + 1 ≠ 0 := by omega
  apply MulChar.ext
  intro a
  rw [MulChar.pow_apply' χE hj_ne]
  rcases hquad a with h0 | h1 | hm1
  · rw [h0, zero_pow hj_ne]
  · rw [h1, one_pow]
  · rw [hm1, Odd.neg_one_pow ⟨k, rfl⟩]

private lemma quad_pow_even_eq_changeLevel_one {D : ℕ} {χE : DirichletCharacter ℚ D}
    (hquad : χE.IsQuadratic) {j : ℕ} (hj : Even j) (hj1 : 1 ≤ j) :
    χE ^ j = DirichletCharacter.changeLevel (one_dvd D) (1 : DirichletCharacter ℚ 1) := by
  have hj_ne : j ≠ 0 := Nat.pos_iff_ne_zero.mp hj1
  apply MulChar.ext
  intro u
  rw [MulChar.pow_apply' χE hj_ne, map_one, MulChar.one_apply u.isUnit]
  have hne0 : χE (u : ZMod D) ≠ 0 := (u.isUnit.map χE).ne_zero
  rcases hquad (u : ZMod D) with h0 | h1 | hm1
  · exact absurd h0 hne0
  · rw [h1, one_pow]
  · rw [hm1, hj.neg_one_pow]

private lemma changeLevel_one_generalizedBernoulli_rat {D : ℕ} [NeZero D] {j : ℕ} (hj1 : 1 ≤ j) :
    (DirichletCharacter.changeLevel (one_dvd D)
        (1 : DirichletCharacter ℚ 1)).generalizedBernoulli j =
      _root_.bernoulli' j * ∏ p ∈ D.primeFactors, (1 - (p : ℚ) ^ (j - 1)) := by
  apply (algebraMap ℚ ℂ).injective
  have hmap :
      algebraMap ℚ ℂ
          ((DirichletCharacter.changeLevel (one_dvd D)
              (1 : DirichletCharacter ℚ 1)).generalizedBernoulli j) =
        DirichletCharacter.generalizedBernoulli
          ((DirichletCharacter.changeLevel (one_dvd D)
              (1 : DirichletCharacter ℚ 1)).ringHomComp (algebraMap ℚ ℂ)) j :=
    DirichletCharacter.map_generalizedBernoulli
      (DirichletCharacter.changeLevel (one_dvd D) (1 : DirichletCharacter ℚ 1))
      (Algebra.ofId ℚ ℂ) j
  have hcomp :
      (DirichletCharacter.changeLevel (one_dvd D)
          (1 : DirichletCharacter ℚ 1)).ringHomComp (algebraMap ℚ ℂ) =
        DirichletCharacter.changeLevel (one_dvd D) (1 : DirichletCharacter ℂ 1) := by
    apply MulChar.ext
    intro u
    rw [MulChar.ringHomComp_apply, map_one, MulChar.one_apply u.isUnit, map_one, map_one,
      MulChar.one_apply u.isUnit]
  rw [hmap, hcomp, generalizedBernoulli_changeLevel (one_dvd D) (1 : DirichletCharacter ℂ 1) hj1,
    DirichletCharacter.generalizedBernoulli_modOne]
  have hprod :
      (∏ p ∈ D.primeFactors, (1 - (1 : DirichletCharacter ℂ 1) p * (p : ℂ) ^ (j - 1))) =
        ∏ p ∈ D.primeFactors, (1 - (p : ℂ) ^ (j - 1)) := by
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    have hp1 : ((p : ℕ) : ZMod 1) = 1 := Subsingleton.elim _ _
    rw [hp1, map_one, one_mul]
  rw [hprod]
  push_cast
  rfl

/-- Exact Gross-motive level-change factorization: for any quadratic character
`χE : DirichletCharacter ℚ D` (`D ≥ 1`) and rank `n`, `motiveBernoulliProduct (unitaryGrossMotive
χE n)` equals `(∏_{j=1}^n primUnitaryBernoulliRat χE j) * evenDegreeEulerFactor D n`
(\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
theorem motiveBernoulliProduct_unitaryGrossMotive_eq {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hquad : χE.IsQuadratic) (n : ℕ) :
    motiveBernoulliProduct (unitaryGrossMotive χE n) =
      (∏ j ∈ Finset.Icc 1 n, primUnitaryBernoulliRat χE j) * evenDegreeEulerFactor D n := by
  rw [motiveBernoulliProduct_def, summands_unitaryGrossMotive, List.map_map,
    list_prod_map_range'_one_eq_prod_Icc]
  dsimp only [Function.comp_def]
  have hterm :
      ∀ j ∈ Finset.Icc 1 n,
        (-(χE ^ j).generalizedBernoulli j / (j : ℚ)) =
          primUnitaryBernoulliRat χE j *
            if Even j then ∏ p ∈ D.primeFactors, (1 - (p : ℚ) ^ (j - 1)) else 1 := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    rcases j.even_or_odd with hje | hjo
    · simp only [hje, ↓reduceIte]
      rw [quad_pow_even_eq_changeLevel_one hquad hje hj1,
        changeLevel_one_generalizedBernoulli_rat hj1,
        primUnitaryBernoulliRat_of_even χE hje]
      ring
    · have hne_ev : ¬ Even j := Nat.not_even_iff_odd.mpr hjo
      simp only [hne_ev, ↓reduceIte, mul_one]
      rw [quad_pow_odd_eq_self hquad hjo, primUnitaryBernoulliRat_of_odd χE hjo]
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, ← Finset.prod_filter,
    evenDegreeEulerFactor]

/-- Exact magnitude identity connecting `|motiveBernoulliProduct (unitaryGrossMotive χE n)|` to
`bernoulliHurwitzMass χE n` via $2^n$ and `evenDegreeAbsEulerFactor D n`
(\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
theorem abs_motiveBernoulliProduct_unitaryGrossMotive_eq {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hquad : χE.IsQuadratic) (n : ℕ) :
    |motiveBernoulliProduct (unitaryGrossMotive χE n)| =
      (2 : ℚ) ^ n * bernoulliHurwitzMass χE n * evenDegreeAbsEulerFactor D n := by
  rw [motiveBernoulliProduct_unitaryGrossMotive_eq hquad, abs_mul,
    ← two_pow_mul_bernoulliHurwitzMass_eq_abs_prod, abs_evenDegreeEulerFactor_eq]

/-- Modulus-$1$ agreement and rank-$1$ identity (`n = 1`, arbitrary `D ≥ 1`) between
`motiveBernoulliProduct (unitaryGrossMotive χE ·)` and `bernoulliHurwitzMass`
(\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
theorem motiveBernoulliProduct_unitaryGrossMotive_modOne_and_rankOne
    (χ₁ : DirichletCharacter ℚ 1) (hquad₁ : χ₁.IsQuadratic) (n : ℕ)
    {D : ℕ} [NeZero D] (χE : DirichletCharacter ℚ D) (hquad : χE.IsQuadratic) :
    motiveBernoulliProduct (unitaryGrossMotive χ₁ n) =
        (∏ j ∈ Finset.Icc 1 n, primUnitaryBernoulliRat χ₁ j) ∧
      |motiveBernoulliProduct (unitaryGrossMotive χE 1)| =
        2 * bernoulliHurwitzMass χE 1 := by
  refine ⟨?_, ?_⟩
  · rw [motiveBernoulliProduct_unitaryGrossMotive_eq hquad₁, evenDegreeEulerFactor_one_left,
      mul_one]
  · rw [abs_motiveBernoulliProduct_unitaryGrossMotive_eq hquad 1, pow_one,
      evenDegreeAbsEulerFactor_rank_one, mul_one]

/-- Every primitive odd quadratic character `χE` satisfies Gross's compact-modulo-center parity
criterion on `unitaryGrossMotive χE n` and has nonvanishing `motiveBernoulliProduct` in all ranks
$n \in \mathbb{N}$ (\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
theorem motiveBernoulliProduct_unitaryGrossMotive_ne_zero_of_isPrimitive_odd {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) :
    SatisfiesGrossCompactParity (unitaryGrossMotive χE n) ∧
      motiveBernoulliProduct (unitaryGrossMotive χE n) ≠ 0 := by
  refine ⟨satisfiesGrossCompactParity_unitaryGrossMotive χE hodd n, ?_⟩
  rw [motiveBernoulliProduct_unitaryGrossMotive_eq hquad]
  exact mul_ne_zero (prod_Icc_primUnitaryBernoulliRat_ne_zero_of_isPrimitive_odd hprim hodd n)
    (evenDegreeEulerFactor_ne_zero D n)

/-- Rank-$1$ Gaussian principal mass `1 / 4` (\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
@[simp]
theorem bernoulliHurwitzMass_chiNegFour_one : bernoulliHurwitzMass chiNegFour 1 = 1 / 4 := by
  rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod,
    prod_Icc_primUnitaryBernoulliRat_chiNegFour_one]
  norm_num

/-- Rank-$2$ Gaussian principal mass `1 / 96` (\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
@[simp]
theorem bernoulliHurwitzMass_chiNegFour_two : bernoulliHurwitzMass chiNegFour 2 = 1 / 96 := by
  rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod,
    prod_Icc_primUnitaryBernoulliRat_chiNegFour_two]
  norm_num

/-- Rank-$3$ Gaussian principal mass `1 / 384` (\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
@[simp]
theorem bernoulliHurwitzMass_chiNegFour_three : bernoulliHurwitzMass chiNegFour 3 = 1 / 384 := by
  rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod,
    prod_Icc_primUnitaryBernoulliRat_chiNegFour_three]
  norm_num

/-- Rank-$4$ Gaussian principal mass `1 / 92160` (\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
@[simp]
theorem bernoulliHurwitzMass_chiNegFour_four : bernoulliHurwitzMass chiNegFour 4 = 1 / 92160 := by
  rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod,
    prod_Icc_primUnitaryBernoulliRat_chiNegFour_four]
  norm_num

/-- Rank-$1$ Eisenstein principal mass `1 / 6` (\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
@[simp]
theorem bernoulliHurwitzMass_chiNegThree_one : bernoulliHurwitzMass chiNegThree 1 = 1 / 6 := by
  rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod,
    prod_Icc_primUnitaryBernoulliRat_chiNegThree_one]
  norm_num

/-- Rank-$2$ Eisenstein principal mass `1 / 144` (\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
@[simp]
theorem bernoulliHurwitzMass_chiNegThree_two : bernoulliHurwitzMass chiNegThree 2 = 1 / 144 := by
  rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod,
    prod_Icc_primUnitaryBernoulliRat_chiNegThree_two]
  norm_num

/-- Rank-$3$ Eisenstein principal mass `1 / 1296` (\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
@[simp]
theorem bernoulliHurwitzMass_chiNegThree_three :
    bernoulliHurwitzMass chiNegThree 3 = 1 / 1296 := by
  rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod,
    prod_Icc_primUnitaryBernoulliRat_chiNegThree_three]
  norm_num

/-- Rank-$4$ Eisenstein mass `1 / 311040` (\label{thm:hl-bhm-motivic-bernoulli-bridge}). -/
@[simp]
theorem bernoulliHurwitzMass_chiNegThree_four :
    bernoulliHurwitzMass chiNegThree 4 = 1 / 311040 := by
  rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod,
    prod_Icc_primUnitaryBernoulliRat_chiNegThree_four]
  norm_num

/-! ### 2. Simultaneous $\pi^{n(n+1)/2}$ and $\sqrt{D}$ Period Cancellation & Functional Duality -/

/-- For any primitive odd quadratic character `χE` modulo `D` and every $j \ge 1$, the positive
critical value `primUnitaryPositiveLVal χE j` matches `archimedeanLFactor D
(primUnitaryBernoulliRatAbs χE j) j` (\label{thm:hl-bhm-archimedean-period-cancellation}). -/
theorem primUnitaryPositiveLVal_eq_archimedeanLFactor {D j : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (hj : 1 ≤ j) :
    primUnitaryPositiveLVal χE j =
      archimedeanLFactor D (primUnitaryBernoulliRatAbs χE j) j := by
  rw [primUnitaryPositiveLVal_eq_archimedean_mul_bernoulliRat hprim hquad hodd hj]
  rcases j.even_or_odd with hje | hjo
  · simp only [hje, ↓reduceIte, mul_one]
    exact (archimedeanLFactor_of_even D (primUnitaryBernoulliRatAbs χE j) hje).symm
  · have hne : ¬ Even j := Nat.not_even_iff_odd.mpr hjo
    simp only [hne, ↓reduceIte]
    exact (archimedeanLFactor_of_odd D (primUnitaryBernoulliRatAbs χE j) hjo).symm

/-- Factorization of the positive critical $L$-product $\prod_{j=1}^n \mathcal{L}_j^+(\chi_E)$ into
`prasadArchimedeanPeriod n`, the inverse odd-degree conductor radical product, and
`bernoulliHurwitzMass χE n` (\label{thm:hl-bhm-archimedean-period-cancellation}). -/
theorem prod_primUnitaryPositiveLVal_eq_prasadPeriod_mul_mass {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal χE j =
      prasadArchimedeanPeriod n *
        (∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D))⁻¹ *
        (bernoulliHurwitzMass χE n : ℝ) := by
  have hcongr :
      ∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal χE j =
        ∏ j ∈ Finset.Icc 1 n, archimedeanLFactor D (primUnitaryBernoulliRatAbs χE j) j :=
    Finset.prod_congr rfl fun j hj ↦
      primUnitaryPositiveLVal_eq_archimedeanLFactor hprim hquad hodd (Finset.mem_Icc.mp hj).1
  rw [hcongr, prod_archimedeanLFactor_eq, bernoulliHurwitzMass]

/-- **Odd-Conductor Radical Cancellation Theorem**: scaling the positive critical $L$-product by
$\prod_{1 \le j \le n,\, j\text{ odd}} (D^{j-1}\sqrt{D})$ and dividing by `prasadArchimedeanPeriod
n` cancels every power of $\pi$ and every $\sqrt{D}$ to `(bernoulliHurwitzMass χE n : ℝ)`
(\label{thm:hl-bhm-archimedean-period-cancellation}). -/
theorem positiveLVal_prod_mul_odd_radical_div_prasadPeriod {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal χE j) *
        (∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D)) /
        prasadArchimedeanPeriod n =
      (bernoulliHurwitzMass χE n : ℝ) := by
  have hD1 : 1 ≤ D := NeZero.one_le
  rw [bernoulliHurwitzMass]
  exact archimedean_pi_and_sqrt_disc_cancellation_odd_prod hD1 n
    (primUnitaryBernoulliRatAbs χE) (primUnitaryPositiveLVal χE) fun j hj ↦
      primUnitaryPositiveLVal_eq_archimedean_mul_bernoulliRat hprim hquad hodd
        (Finset.mem_Icc.mp hj).1

/-- **Prasad Uniform Discriminant Period Cancellation Theorem**: scaling the positive critical
$L$-product by $(\sqrt{D})^{n(n+1)/2}$ and dividing by `prasadArchimedeanPeriod n` yields the pure
positive rational `(if Even n then D^(n/2) else 1) * bernoulliHurwitzMass χE n`
(\label{thm:hl-bhm-archimedean-period-cancellation}). -/
theorem positiveLVal_prod_mul_sqrt_pow_div_prasadPeriod {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal χE j) *
        (Real.sqrt D) ^ (n * (n + 1) / 2) / prasadArchimedeanPeriod n =
      (((if Even n then (D : ℚ) ^ (n / 2) else 1) * bernoulliHurwitzMass χE n : ℚ) : ℝ) := by
  have hD1 : 1 ≤ D := NeZero.one_le
  rw [bernoulliHurwitzMass]
  exact archimedean_pi_and_sqrt_disc_cancellation hD1 n
    (primUnitaryBernoulliRatAbs χE) (primUnitaryPositiveLVal χE) fun j hj ↦
      primUnitaryPositiveLVal_eq_archimedean_mul_bernoulliRat hprim hquad hodd
        (Finset.mem_Icc.mp hj).1

private lemma pow_discriminantExcessExponent_eq_ite (D n : ℕ) :
    (D : ℚ) ^ discriminantExcessExponent n = if Even n then (D : ℚ) ^ (n / 2) else 1 := by
  have hdef : discriminantExcessExponent n = if Even n then n / 2 else 0 := rfl
  rw [hdef]
  by_cases hn : Even n
  · simp [hn]
  · simp [hn]

/-- Chevalley--Weyl degree and discriminant-excess bridge: in
`positiveLVal_prod_mul_sqrt_pow_div_prasadPeriod`, the $\sqrt{D}$-exponent equals
`archimedeanPiExponent (glInvariantDegrees n)` and the rational discriminant prefactor equals
`(D : ℚ) ^ discriminantExcessExponent n` (\label{thm:hl-bhm-archimedean-period-cancellation}). -/
theorem positiveLVal_prod_mul_sqrt_glPiExp_div_prasadPeriod {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal χE j) *
        (Real.sqrt D) ^ archimedeanPiExponent (glInvariantDegrees n) /
        prasadArchimedeanPeriod n =
      (((D : ℚ) ^ discriminantExcessExponent n * bernoulliHurwitzMass χE n : ℚ) : ℝ) := by
  rw [archimedeanPiExponent_glInvariantDegrees, pow_discriminantExcessExponent_eq_ite]
  exact positiveLVal_prod_mul_sqrt_pow_div_prasadPeriod hprim hquad hodd n

/-- **Macdonald Compact Unitary Haar Volume Cancellation Theorem**: dividing by
`compactUnitaryVolume n` instead of `prasadArchimedeanPeriod n` introduces the exact Borel--Tamagawa
power $2^{n(n-1)/2} = 2^{|\Phi(\mathrm{GL}_n)|/2}$
(\label{thm:hl-bhm-archimedean-period-cancellation}). -/
theorem positiveLVal_prod_mul_sqrt_pow_div_compactUnitaryVolume {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal χE j) *
        (Real.sqrt D) ^ (n * (n + 1) / 2) / compactUnitaryVolume n =
      (((2 : ℚ) ^ (n * (n - 1) / 2) * (if Even n then (D : ℚ) ^ (n / 2) else 1) *
          bernoulliHurwitzMass χE n : ℚ) : ℝ) ∧
      rootCountFromDegrees (glInvariantDegrees n) / 2 = n * (n - 1) / 2 := by
  have hD1 : 1 ≤ D := NeZero.one_le
  refine ⟨?_, by rw [rootCountFromDegrees_glInvariantDegrees]⟩
  rw [bernoulliHurwitzMass]
  exact archimedean_cancellation_compactUnitaryVolume hD1 n
    (primUnitaryBernoulliRatAbs χE) (primUnitaryPositiveLVal χE) fun j hj ↦
      primUnitaryPositiveLVal_eq_archimedean_mul_bernoulliRat hprim hquad hodd
        (Finset.mem_Icc.mp hj).1

/-- **Global Positive-vs-Negative Unitary $L$-Product Duality (Odd-Conductor Form)**: expresses
$\prod_{j=1}^n \mathcal{L}_j^+(\chi_E)$ directly in terms of
$\bigl\|\prod_{j=1}^n L^{\mathrm{unit}}(\chi_E, j)\bigr\|$, `prasadArchimedeanPeriod n`, and the
odd-degree conductor radical product (\label{thm:hl-bhm-archimedean-period-cancellation}). -/
theorem positiveLVal_prod_eq_prasadPeriod_mul_norm_LValueNeg {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) :
    ∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal χE j =
      (2 : ℝ)⁻¹ ^ n * prasadArchimedeanPeriod n *
        (∏ j ∈ (Finset.Icc 1 n).filter Odd, ((D : ℝ) ^ (j - 1) * Real.sqrt D))⁻¹ *
        ‖∏ j ∈ Finset.Icc 1 n, primUnitaryLValueNeg χE j‖ := by
  rw [prod_primUnitaryPositiveLVal_eq_prasadPeriod_mul_mass hprim hquad hodd n,
    bernoulliHurwitzMass_eq_two_inv_pow_mul_norm_prod_LValueNeg]
  ring

/-- **Global Positive-vs-Negative Unitary $L$-Product Duality (Uniform Discriminant Form)**:
multiplying $\prod_{j=1}^n \mathcal{L}_j^+(\chi_E)$ by $(\sqrt{D})^{n(n+1)/2}$ yields
$2^{-n} \Omega_\infty(n) D^{e(n)} \bigl\|\prod_{j=1}^n L^{\mathrm{unit}}(\chi_E, j)\bigr\|$
(\label{thm:hl-bhm-archimedean-period-cancellation}). -/
theorem positiveLVal_prod_mul_sqrt_pow_eq_prasadPeriod_mul_norm_LValueNeg {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal χE j) *
        (Real.sqrt D) ^ (n * (n + 1) / 2) =
      (2 : ℝ)⁻¹ ^ n * prasadArchimedeanPeriod n *
        ((D : ℝ) ^ discriminantExcessExponent n) *
        ‖∏ j ∈ Finset.Icc 1 n, primUnitaryLValueNeg χE j‖ := by
  have hper_ne : prasadArchimedeanPeriod n ≠ 0 := (prasadArchimedeanPeriod_pos n).ne'
  have hquot := positiveLVal_prod_mul_sqrt_glPiExp_div_prasadPeriod hprim hquad hodd n
  rw [archimedeanPiExponent_glInvariantDegrees] at hquot
  have hmul := (div_eq_iff hper_ne).mp hquot
  rw [hmul]
  push_cast
  rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_norm_prod_LValueNeg]
  ring

/-! ### 3. Concrete Archimedean Critical L-Product Witnesses (`D = 4` and `D = 3`) -/

/-- Canonical character agreement modulo $4$: `chiNegFour`, `quadCharModFour`, `weylChiNegFour`,
and `chiModFour` all denote the same Dirichlet character $\chi_{-4}$
(\label{prop:hl-bhm-concrete-archimedean-witnesses}). -/
theorem chiNegFour_agreements :
    chiNegFour = quadCharModFour ∧ chiNegFour = weylChiNegFour ∧ chiNegFour = chiModFour :=
  ⟨rfl, rfl, MulChar.ext (by decide)⟩

/-- Canonical character agreement modulo $3$: `chiNegThree`, `quadCharModThree`, `weylChiNegThree`,
and `chiModThree` all denote the same Dirichlet character $\chi_{-3}$
(\label{prop:hl-bhm-concrete-archimedean-witnesses}). -/
theorem chiNegThree_agreements :
    chiNegThree = quadCharModThree ∧ chiNegThree = weylChiNegThree ∧ chiNegThree = chiModThree :=
  ⟨rfl, MulChar.ext (by decide), MulChar.ext (by decide)⟩

/-- Closed-form positive critical values of the Gaussian unitary motive ($D = 4$) in degrees
$j = 1, 2, 3, 4$: $\pi/4$, $\pi^2/6$, $\pi^3/32$, and $\pi^4/90$
(\label{prop:hl-bhm-concrete-archimedean-witnesses}). -/
theorem primUnitaryPositiveLVal_chiNegFour_one_to_four :
    primUnitaryPositiveLVal chiNegFour 1 = Real.pi / 4 ∧
      primUnitaryPositiveLVal chiNegFour 2 = Real.pi ^ 2 / 6 ∧
      primUnitaryPositiveLVal chiNegFour 3 = Real.pi ^ 3 / 32 ∧
      primUnitaryPositiveLVal chiNegFour 4 = Real.pi ^ 4 / 90 := by
  rw [chiNegFour_agreements.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [primUnitaryPositiveLVal_of_odd quadCharModFour odd_one, Nat.cast_one,
      LFunction_quadCharModFour_one]
    have h : ((Real.pi : ℂ) / 4) = ((Real.pi / 4 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h, Complex.ofReal_re]
  · rw [primUnitaryPositiveLVal_of_even quadCharModFour even_two, Nat.cast_ofNat,
      riemannZeta_two_re]
  · rw [primUnitaryPositiveLVal_of_odd quadCharModFour (by decide), Nat.cast_ofNat,
      LFunction_quadCharModFour_three]
    have h : ((Real.pi : ℂ) ^ 3 / 32) = ((Real.pi ^ 3 / 32 : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h, Complex.ofReal_re]
  · rw [primUnitaryPositiveLVal_of_even quadCharModFour (by decide), Nat.cast_ofNat,
      riemannZeta_four_re]

/-- Closed-form positive critical values of the Eisenstein unitary motive ($D = 3$) in degrees
$j = 1, 2, 3, 4$: $\pi/(3\sqrt{3})$, $\pi^2/6$, $4\pi^3/(81\sqrt{3})$, and $\pi^4/90$
(\label{prop:hl-bhm-concrete-archimedean-witnesses}). -/
theorem primUnitaryPositiveLVal_chiNegThree_one_to_four :
    primUnitaryPositiveLVal chiNegThree 1 = Real.pi / (3 * Real.sqrt 3) ∧
      primUnitaryPositiveLVal chiNegThree 2 = Real.pi ^ 2 / 6 ∧
      primUnitaryPositiveLVal chiNegThree 3 = 4 * Real.pi ^ 3 / (81 * Real.sqrt 3) ∧
      primUnitaryPositiveLVal chiNegThree 4 = Real.pi ^ 4 / 90 := by
  rw [chiNegThree_agreements.1]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [primUnitaryPositiveLVal_of_odd quadCharModThree odd_one, Nat.cast_one,
      LFunction_quadCharModThree_one]
    have h : (Real.pi : ℂ) / (3 * Real.sqrt 3) =
        ((Real.pi / (3 * Real.sqrt 3) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h, Complex.ofReal_re]
  · rw [primUnitaryPositiveLVal_of_even quadCharModThree even_two, Nat.cast_ofNat,
      riemannZeta_two_re]
  · rw [primUnitaryPositiveLVal_of_odd quadCharModThree (by decide), Nat.cast_ofNat,
      LFunction_quadCharModThree_three]
    have h : 4 * (Real.pi : ℂ) ^ 3 / (81 * Real.sqrt 3) =
        ((4 * Real.pi ^ 3 / (81 * Real.sqrt 3) : ℝ) : ℂ) := by
      push_cast
      rfl
    rw [h, Complex.ofReal_re]
  · rw [primUnitaryPositiveLVal_of_even quadCharModThree (by decide), Nat.cast_ofNat,
      riemannZeta_four_re]

/-- Explicit Archimedean cancellation ratios for Gaussian ($D = 4$, ratios $1/4, 1/24, 1/384$) and
Eisenstein ($D = 3$, ratios $1/6, 1/48, 1/1296$) positive critical $L$-products in ranks $1, 2, 3$
(\label{prop:hl-bhm-concrete-archimedean-witnesses}). -/
theorem concrete_archimedean_period_ratios_ranks_one_to_three :
    (∏ j ∈ Finset.Icc 1 1, primUnitaryPositiveLVal chiNegFour j) *
        (Real.sqrt 4) ^ 1 / prasadArchimedeanPeriod 1 = 1 / 4 ∧
      (∏ j ∈ Finset.Icc 1 2, primUnitaryPositiveLVal chiNegFour j) *
        (Real.sqrt 4) ^ 3 / prasadArchimedeanPeriod 2 = 1 / 24 ∧
      (∏ j ∈ Finset.Icc 1 3, primUnitaryPositiveLVal chiNegFour j) *
        (Real.sqrt 4) ^ 6 / prasadArchimedeanPeriod 3 = 1 / 384 ∧
      (∏ j ∈ Finset.Icc 1 1, primUnitaryPositiveLVal chiNegThree j) *
        (Real.sqrt 3) ^ 1 / prasadArchimedeanPeriod 1 = 1 / 6 ∧
      (∏ j ∈ Finset.Icc 1 2, primUnitaryPositiveLVal chiNegThree j) *
        (Real.sqrt 3) ^ 3 / prasadArchimedeanPeriod 2 = 1 / 48 ∧
      (∏ j ∈ Finset.Icc 1 3, primUnitaryPositiveLVal chiNegThree j) *
        (Real.sqrt 3) ^ 6 / prasadArchimedeanPeriod 3 = 1 / 1296 := by
  have hg1 := positiveLVal_prod_mul_sqrt_pow_div_prasadPeriod
    isPrimitive_chiNegFour isQuadratic_chiNegFour odd_chiNegFour 1
  have hg2 := positiveLVal_prod_mul_sqrt_pow_div_prasadPeriod
    isPrimitive_chiNegFour isQuadratic_chiNegFour odd_chiNegFour 2
  have hg3 := positiveLVal_prod_mul_sqrt_pow_div_prasadPeriod
    isPrimitive_chiNegFour isQuadratic_chiNegFour odd_chiNegFour 3
  have he1 := positiveLVal_prod_mul_sqrt_pow_div_prasadPeriod
    isPrimitive_chiNegThree isQuadratic_chiNegThree odd_chiNegThree 1
  have he2 := positiveLVal_prod_mul_sqrt_pow_div_prasadPeriod
    isPrimitive_chiNegThree isQuadratic_chiNegThree odd_chiNegThree 2
  have he3 := positiveLVal_prod_mul_sqrt_pow_div_prasadPeriod
    isPrimitive_chiNegThree isQuadratic_chiNegThree odd_chiNegThree 3
  have hne3 : ¬ Even (3 : ℕ) := by decide
  rw [bernoulliHurwitzMass_chiNegFour_one, ite_eq_right (by decide : ¬ Even 1), one_mul] at hg1
  rw [bernoulliHurwitzMass_chiNegFour_two] at hg2
  rw [bernoulliHurwitzMass_chiNegFour_three, ite_eq_right hne3, one_mul] at hg3
  rw [bernoulliHurwitzMass_chiNegThree_one, ite_eq_right (by decide : ¬ Even 1), one_mul] at he1
  rw [bernoulliHurwitzMass_chiNegThree_two] at he2
  rw [bernoulliHurwitzMass_chiNegThree_three, ite_eq_right hne3, one_mul] at he3
  norm_num at hg1 hg2 hg3 he1 he2 he3 ⊢
  exact ⟨hg1, hg2, hg3, he1, he2, he3⟩

/-! ### 4. Prasad--Braun Calibrated Unimodular Genus Mass and S-Arithmetic Modification -/

/-- The Prasad--Braun ramified-calibrated unimodular Hermitian genus mass
$\mathcal{M}_{\mathrm{unim}}(\chi_E, n) := \Lambda_{\mathrm{unim}}(D, n) \cdot
\mathcal{M}_{\mathrm{BH}}(\chi_E, n) \in \mathbb{Q}$ incorporating the ramified parahoric/Braun
factor at primes dividing a prime-power fundamental discriminant $-D$
(\label{def:hl-bhm-calibrated-genus-mass}). -/
noncomputable def calibratedUnimodularGenusMass {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (n : ℕ) : ℚ :=
  unimodularRamifiedFactor D n * bernoulliHurwitzMass χE n

/-- Finite $S$-arithmetic modified Hermitian genus mass
$\mathcal{M}_S(\chi_E, n, \lambda) := \bigl(\prod_{p \in S} \lambda_p\bigr) \cdot
\mathcal{M}_{\mathrm{unim}}(\chi_E, n) \in \mathbb{Q}$ incorporating non-unimodular local
representation-density ratios across a finite set of places $S$
(\label{def:hl-bhm-calibrated-genus-mass}). -/
noncomputable def sModifiedGenusMass {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (n : ℕ) (S : Finset ℕ) (localFactor : ℕ → ℚ) : ℚ :=
  sArithmeticModification S localFactor * calibratedUnimodularGenusMass χE n

/-- Base evaluation `calibratedUnimodularGenusMass χE 0 = 1`
(\label{def:hl-bhm-calibrated-genus-mass}). -/
@[simp]
theorem calibratedUnimodularGenusMass_zero {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) :
    calibratedUnimodularGenusMass χE 0 = 1 := by
  have hu0 : unimodularRamifiedFactor D 0 = 1 := by
    have hdef : unimodularRamifiedFactor D 0 =
        if 0 = 0 ∨ Odd 0 then 1
        else if Even D then (D : ℚ) ^ (0 / 2) - 1
        else (D : ℚ) ^ (0 / 2) + (-1 : ℚ) ^ (0 / 2) := rfl
    rw [hdef]
    simp
  rw [calibratedUnimodularGenusMass, hu0, bernoulliHurwitzMass_zero, mul_one]

/-- At every odd rank $n$, the ramified modification factor equals $1$, so
`calibratedUnimodularGenusMass χE n = bernoulliHurwitzMass χE n`
(\label{def:hl-bhm-calibrated-genus-mass}). -/
theorem calibratedUnimodularGenusMass_of_odd {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) {n : ℕ} (hn : Odd n) :
    calibratedUnimodularGenusMass χE n = bernoulliHurwitzMass χE n := by
  rw [calibratedUnimodularGenusMass, unimodularRamifiedFactor_of_odd D hn, one_mul]

/-- Over the empty set of places, `sModifiedGenusMass` reduces to `calibratedUnimodularGenusMass`
(\label{def:hl-bhm-calibrated-genus-mass}). -/
@[simp]
theorem sModifiedGenusMass_empty {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (n : ℕ) (localFactor : ℕ → ℚ) :
    sModifiedGenusMass χE n ∅ localFactor = calibratedUnimodularGenusMass χE n := by
  have hemp : sArithmeticModification ∅ localFactor = 1 := rfl
  rw [sModifiedGenusMass, hemp, one_mul]

/-- Strict positivity `0 < calibratedUnimodularGenusMass χE n` for every primitive odd quadratic
character `χE : DirichletCharacter ℚ D` and every rank $n \in \mathbb{N}$
(\label{thm:hl-bhm-s-arithmetic-positivity}). -/
theorem calibratedUnimodularGenusMass_pos {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) :
    0 < calibratedUnimodularGenusMass χE n := by
  have hDgt : 2 < D := (odd_ne_one_and_two_lt_level hodd).2
  exact mul_pos (unimodularRamifiedFactor_pos (by omega) n)
    (bernoulliHurwitzMass_pos hprim hquad hodd n)

/-- Disjoint $S$-arithmetic multiplicativity of `sModifiedGenusMass` across disjoint finite prime
sets $S_1, S_2$ (\label{thm:hl-bhm-s-arithmetic-positivity}). -/
theorem sModifiedGenusMass_union_disjoint {D : ℕ} [NeZero D]
    (χE : DirichletCharacter ℚ D) (n : ℕ) {S₁ S₂ : Finset ℕ} (hdisj : Disjoint S₁ S₂)
    (localFactor : ℕ → ℚ) :
    sModifiedGenusMass χE n (S₁ ∪ S₂) localFactor =
      sArithmeticModification S₁ localFactor * sModifiedGenusMass χE n S₂ localFactor := by
  rw [sModifiedGenusMass, sModifiedGenusMass, sArithmeticModification_union_disjoint hdisj,
    mul_assoc]

/-- Strict positivity of `sModifiedGenusMass χE n S localFactor` whenever `χE` is primitive odd
quadratic and every prime $p \in S$ carries a positive local factor
(\label{thm:hl-bhm-s-arithmetic-positivity}). -/
theorem sModifiedGenusMass_pos {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    {localFactor : ℕ → ℚ} (hloc : ∀ p ∈ S, p.Prime → 0 < localFactor p) :
    0 < sModifiedGenusMass χE n S localFactor :=
  mul_pos (sArithmeticModification_pos hS hloc)
    (calibratedUnimodularGenusMass_pos hprim hquad hodd n)

/-- $S$-arithmetic Euler density inversion and $2^{|S|}$ partial-product dominance on
`calibratedUnimodularGenusMass χE n` (\label{thm:hl-bhm-s-arithmetic-positivity}). -/
theorem finiteEulerDensity_inversion_and_bound_on_calibratedMass {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) (n : ℕ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) :
    finiteEulerDensity χE n S * finiteArtinHeckeLProduct χE n S *
        calibratedUnimodularGenusMass χE n =
      calibratedUnimodularGenusMass χE n ∧
    finiteEulerDensity χE n S * calibratedUnimodularGenusMass χE n ≤
      (2 : ℚ) ^ S.card * calibratedUnimodularGenusMass χE n := by
  refine ⟨?_, ?_⟩
  · rw [finiteEulerDensity_mul_finiteArtinHeckeLProduct hquad n hS, one_mul]
  · exact mul_le_mul_of_nonneg_right (finiteEulerDensity_pos_and_le_pow hquad n hS).2
      (le_of_lt (calibratedUnimodularGenusMass_pos hprim hquad hodd n))

/-- First-principles Braun local representation density calibration for Gaussian ($D = 4, p = 2$)
and Eisenstein ($D = 3, p = 3$) unimodular lattices in ranks $1$ and $2$:
`calibratedUnimodularGenusMass` equals `ramifiedMassFactor` evaluated at the Hensel-stabilized
`braunLocalDensity` times `bernoulliHurwitzMass` (\label{thm:hl-bhm-s-arithmetic-positivity}). -/
theorem calibratedUnimodularGenusMass_eq_braun_ramifiedMassFactor_ranks_one_two :
    calibratedUnimodularGenusMass chiNegFour 1 =
        ramifiedMassFactor chiModFour 1 2
          (braunLocalDensity 2 2 1
            (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (2 ^ 2)) 1))) *
          bernoulliHurwitzMass chiNegFour 1 ∧
      calibratedUnimodularGenusMass chiNegFour 2 =
        ramifiedMassFactor chiModFour 2 2
          (braunLocalDensity 2 2 1
            (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (2 ^ 2)) 1))) *
          bernoulliHurwitzMass chiNegFour 2 ∧
      calibratedUnimodularGenusMass chiNegThree 1 =
        ramifiedMassFactor chiModThree 1 3
          (braunLocalDensity 3 1 3
            (1 : Matrix (Fin 1) (Fin 1) (RamifiedQuadRing (ZMod (3 ^ 1)) 3))) *
          bernoulliHurwitzMass chiNegThree 1 ∧
      calibratedUnimodularGenusMass chiNegThree 2 =
        ramifiedMassFactor chiModThree 2 3
          (braunLocalDensity 3 1 3
            (1 : Matrix (Fin 2) (Fin 2) (RamifiedQuadRing (ZMod (3 ^ 1)) 3))) *
          bernoulliHurwitzMass chiNegThree 2 := by
  rw [ramifiedMassFactor_gaussian_rank1.1, ramifiedMassFactor_gaussian_rank2.1,
    ramifiedMassFactor_eisenstein_rank1.1, ramifiedMassFactor_eisenstein_rank2.1]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Bridge between `diagonalUnitaryMass` (`BraunRamifiedDensity`), the Chevalley Weyl-group order
`weylOrderFromDegrees (glInvariantDegrees n)`, and `concreteGenusMass` on `stdGaussianLattice n`
($w = 4$) and `stdEisensteinLattice n` ($w = 6$) for all ranks $n \in \mathbb{N}$
(\label{thm:hl-bhm-s-arithmetic-positivity}). -/
theorem diagonalUnitaryMass_eq_concreteGenusMass_stdLattices (n : ℕ) :
    diagonalUnitaryMass 4 n = concreteGenusMass {stdGaussianLattice n} ∧
      diagonalUnitaryMass 6 n = concreteGenusMass {stdEisensteinLattice n} ∧
      concreteGenusMass {stdGaussianLattice n} =
        ((4 : ℚ) ^ n * (weylOrderFromDegrees (glInvariantDegrees n) : ℚ))⁻¹ ∧
      concreteGenusMass {stdEisensteinLattice n} =
        ((6 : ℚ) ^ n * (weylOrderFromDegrees (glInvariantDegrees n) : ℚ))⁻¹ := by
  have hd4 : diagonalUnitaryMass 4 n = ((4 ^ n * n.factorial : ℕ) : ℚ)⁻¹ := rfl
  have hd6 : diagonalUnitaryMass 6 n = ((6 ^ n * n.factorial : ℕ) : ℚ)⁻¹ := rfl
  rw [hd4, hd6, concreteGenusMass_stdGaussianLattice, concreteGenusMass_stdEisensteinLattice,
    weylOrderFromDegrees_glInvariantDegrees]
  push_cast
  exact ⟨rfl, rfl, rfl, rfl⟩

/-! ### 5. Exact Genus Mass Theorems on Concrete Gaussian and Eisenstein Hermitian Lattices -/

/-- Rank-$1$ Gaussian unimodular genus mass equality:
`concreteGenusMass {stdGaussianLattice 1} = calibratedUnimodularGenusMass chiNegFour 1 = 1 / 4`
(\label{thm:hl-bhm-gaussian-eisenstein-unimodular}). -/
theorem concreteGenusMass_stdGaussianLattice_eq_calibrated_one :
    concreteGenusMass {stdGaussianLattice 1} = calibratedUnimodularGenusMass chiNegFour 1 ∧
      calibratedUnimodularGenusMass chiNegFour 1 = 1 / 4 := by
  have hcal : calibratedUnimodularGenusMass chiNegFour 1 = 1 / 4 := by
    rw [calibratedUnimodularGenusMass_of_odd chiNegFour odd_one,
      bernoulliHurwitzMass_chiNegFour_one]
  rw [concreteGenusMass_stdGaussianLattice_one, hcal]
  exact ⟨rfl, rfl⟩

/-- Rank-$2$ Gaussian unimodular genus mass equality: dyadic ramified modification factor $3$ times
raw principal mass $1 / 96$ yields `1 / 32 = concreteGenusMass {stdGaussianLattice 2}`
(\label{thm:hl-bhm-gaussian-eisenstein-unimodular}). -/
theorem concreteGenusMass_stdGaussianLattice_eq_calibrated_two :
    concreteGenusMass {stdGaussianLattice 2} = calibratedUnimodularGenusMass chiNegFour 2 ∧
      unimodularRamifiedFactor 4 2 = 3 ∧
      calibratedUnimodularGenusMass chiNegFour 2 = 1 / 32 := by
  have hu2 : unimodularRamifiedFactor 4 2 = 3 := ramifiedMassFactor_gaussian_rank2.2
  have hcal : calibratedUnimodularGenusMass chiNegFour 2 = 1 / 32 := by
    rw [calibratedUnimodularGenusMass, hu2, bernoulliHurwitzMass_chiNegFour_two]
    norm_num
  rw [concreteGenusMass_stdGaussianLattice_two, hcal]
  exact ⟨rfl, hu2, rfl⟩

/-- Rank-$3$ Gaussian unimodular genus mass equality:
`concreteGenusMass {stdGaussianLattice 3} = calibratedUnimodularGenusMass chiNegFour 3 = 1 / 384`
(\label{thm:hl-bhm-gaussian-eisenstein-unimodular}). -/
theorem concreteGenusMass_stdGaussianLattice_eq_calibrated_three :
    concreteGenusMass {stdGaussianLattice 3} = calibratedUnimodularGenusMass chiNegFour 3 ∧
      calibratedUnimodularGenusMass chiNegFour 3 = 1 / 384 := by
  have hcal : calibratedUnimodularGenusMass chiNegFour 3 = 1 / 384 := by
    rw [calibratedUnimodularGenusMass_of_odd chiNegFour (by decide),
      bernoulliHurwitzMass_chiNegFour_three]
  rw [concreteGenusMass_stdGaussianLattice_three, hcal]
  exact ⟨rfl, rfl⟩

/-- Rank-$4$ Gaussian unimodular genus mass equality: dyadic ramified modification factor
$4^2 - 1 = 15$ times raw principal mass $1 / 92160$ yields
`1 / 6144 = concreteGenusMass {stdGaussianLattice 4}`
(\label{thm:hl-bhm-gaussian-eisenstein-unimodular}). -/
theorem concreteGenusMass_stdGaussianLattice_eq_calibrated_four :
    concreteGenusMass {stdGaussianLattice 4} = calibratedUnimodularGenusMass chiNegFour 4 ∧
      unimodularRamifiedFactor 4 4 = 15 ∧
      calibratedUnimodularGenusMass chiNegFour 4 = 1 / 6144 := by
  have hu4 : unimodularRamifiedFactor 4 4 = 15 := by
    rw [unimodularRamifiedFactor_of_even_even_discr (by decide) (by decide) (by decide)]
    norm_num
  have hcal : calibratedUnimodularGenusMass chiNegFour 4 = 1 / 6144 := by
    rw [calibratedUnimodularGenusMass, hu4, bernoulliHurwitzMass_chiNegFour_four]
    norm_num
  have hlat : concreteGenusMass {stdGaussianLattice 4} = 1 / 6144 := by
    rw [concreteGenusMass_stdGaussianLattice]
    norm_num [Nat.factorial]
  rw [hlat, hcal]
  exact ⟨rfl, hu4, rfl⟩

/-- Unified Gaussian unimodular genus mass theorem across all ranks $0 \le n \le 4$:
`concreteGenusMass {stdGaussianLattice n} = calibratedUnimodularGenusMass chiNegFour n`
(\label{thm:hl-bhm-gaussian-eisenstein-unimodular}). -/
theorem concreteGenusMass_stdGaussianLattice_eq_calibrated_of_le_four {n : ℕ} (hn : n ≤ 4) :
    concreteGenusMass {stdGaussianLattice n} = calibratedUnimodularGenusMass chiNegFour n := by
  interval_cases n
  · rw [concreteGenusMass_stdGaussianLattice, calibratedUnimodularGenusMass_zero]
    norm_num
  · exact concreteGenusMass_stdGaussianLattice_eq_calibrated_one.1
  · exact concreteGenusMass_stdGaussianLattice_eq_calibrated_two.1
  · exact concreteGenusMass_stdGaussianLattice_eq_calibrated_three.1
  · exact concreteGenusMass_stdGaussianLattice_eq_calibrated_four.1

/-- Rank-$1$ Eisenstein unimodular genus mass equality:
`concreteGenusMass {stdEisensteinLattice 1} = calibratedUnimodularGenusMass chiNegThree 1 = 1 / 6`
(\label{thm:hl-bhm-gaussian-eisenstein-unimodular}). -/
theorem concreteGenusMass_stdEisensteinLattice_eq_calibrated_one :
    concreteGenusMass {stdEisensteinLattice 1} = calibratedUnimodularGenusMass chiNegThree 1 ∧
      calibratedUnimodularGenusMass chiNegThree 1 = 1 / 6 := by
  have hcal : calibratedUnimodularGenusMass chiNegThree 1 = 1 / 6 := by
    rw [calibratedUnimodularGenusMass_of_odd chiNegThree odd_one,
      bernoulliHurwitzMass_chiNegThree_one]
  rw [concreteGenusMass_stdEisensteinLattice_one, hcal]
  exact ⟨rfl, rfl⟩

/-- Rank-$2$ Eisenstein unimodular genus mass equality: $3$-adic ramified modification factor $2$
times raw principal mass $1 / 144$ yields `1 / 72 = concreteGenusMass {stdEisensteinLattice 2}`
(\label{thm:hl-bhm-gaussian-eisenstein-unimodular}). -/
theorem concreteGenusMass_stdEisensteinLattice_eq_calibrated_two :
    concreteGenusMass {stdEisensteinLattice 2} = calibratedUnimodularGenusMass chiNegThree 2 ∧
      unimodularRamifiedFactor 3 2 = 2 ∧
      calibratedUnimodularGenusMass chiNegThree 2 = 1 / 72 := by
  have hu2 : unimodularRamifiedFactor 3 2 = 2 := ramifiedMassFactor_eisenstein_rank2.2
  have hcal : calibratedUnimodularGenusMass chiNegThree 2 = 1 / 72 := by
    rw [calibratedUnimodularGenusMass, hu2, bernoulliHurwitzMass_chiNegThree_two]
    norm_num
  rw [concreteGenusMass_stdEisensteinLattice_two, hcal]
  exact ⟨rfl, hu2, rfl⟩

/-- Rank-$3$ Eisenstein unimodular genus mass equality:
`concreteGenusMass {stdEisensteinLattice 3} = calibratedUnimodularGenusMass chiNegThree 3 =
1 / 1296` (\label{thm:hl-bhm-gaussian-eisenstein-unimodular}). -/
theorem concreteGenusMass_stdEisensteinLattice_eq_calibrated_three :
    concreteGenusMass {stdEisensteinLattice 3} = calibratedUnimodularGenusMass chiNegThree 3 ∧
      calibratedUnimodularGenusMass chiNegThree 3 = 1 / 1296 := by
  have hcal : calibratedUnimodularGenusMass chiNegThree 3 = 1 / 1296 := by
    rw [calibratedUnimodularGenusMass_of_odd chiNegThree (by decide),
      bernoulliHurwitzMass_chiNegThree_three]
  rw [concreteGenusMass_stdEisensteinLattice_three, hcal]
  exact ⟨rfl, rfl⟩

/-- Rank-$4$ Eisenstein unimodular genus mass equality: $3$-adic ramified modification factor
$3^2 + (-1)^2 = 10$ times raw principal mass $1 / 311040$ yields
`1 / 31104 = concreteGenusMass {stdEisensteinLattice 4}`
(\label{thm:hl-bhm-gaussian-eisenstein-unimodular}). -/
theorem concreteGenusMass_stdEisensteinLattice_eq_calibrated_four :
    concreteGenusMass {stdEisensteinLattice 4} = calibratedUnimodularGenusMass chiNegThree 4 ∧
      unimodularRamifiedFactor 3 4 = 10 ∧
      calibratedUnimodularGenusMass chiNegThree 4 = 1 / 31104 := by
  have hu4 : unimodularRamifiedFactor 3 4 = 10 := by
    rw [unimodularRamifiedFactor_of_even_odd_discr (by decide) (by decide) (by decide)]
    norm_num
  have hcal : calibratedUnimodularGenusMass chiNegThree 4 = 1 / 31104 := by
    rw [calibratedUnimodularGenusMass, hu4, bernoulliHurwitzMass_chiNegThree_four]
    norm_num
  have hlat : concreteGenusMass {stdEisensteinLattice 4} = 1 / 31104 := by
    rw [concreteGenusMass_stdEisensteinLattice]
    norm_num [Nat.factorial]
  rw [hlat, hcal]
  exact ⟨rfl, hu4, rfl⟩

/-- Unified Eisenstein unimodular genus mass theorem across all ranks $0 \le n \le 4$:
`concreteGenusMass {stdEisensteinLattice n} = calibratedUnimodularGenusMass chiNegThree n`
(\label{thm:hl-bhm-gaussian-eisenstein-unimodular}). -/
theorem concreteGenusMass_stdEisensteinLattice_eq_calibrated_of_le_four {n : ℕ} (hn : n ≤ 4) :
    concreteGenusMass {stdEisensteinLattice n} = calibratedUnimodularGenusMass chiNegThree n := by
  interval_cases n
  · rw [concreteGenusMass_stdEisensteinLattice, calibratedUnimodularGenusMass_zero]
    norm_num
  · exact concreteGenusMass_stdEisensteinLattice_eq_calibrated_one.1
  · exact concreteGenusMass_stdEisensteinLattice_eq_calibrated_two.1
  · exact concreteGenusMass_stdEisensteinLattice_eq_calibrated_three.1
  · exact concreteGenusMass_stdEisensteinLattice_eq_calibrated_four.1

/-- Split-prime Frobenius density evaluation at $p = 5$ ($\chi_{-4}(5) = 1$) for the rank-$2$
Gaussian unitary motive: $\delta_5(M_{\mathrm{U}}(\chi_{-4}, 2)) = (1 - 5^{-1})(1 - 5^{-2}) =
96 / 125$, recovering the projective-line parahoric index $5 \cdot \delta_5(M_{\mathrm{U}}(2)) /
\delta_5(M_{\mathrm{U}}(1))^2 = 5 + 1 = 6$ (\label{thm:hl-bhm-det5-multiclass-genus}). -/
theorem localMotiveDensity_chiNegFour_split_five :
    localMotiveDensity (unitaryGrossMotive chiNegFour 2) 5 = 96 / 125 ∧
      (5 : ℚ) * localMotiveDensity (unitaryGrossMotive chiNegFour 2) 5 /
          (localMotiveDensity (unitaryGrossMotive chiNegFour 1) 5) ^ 2 =
        5 + 1 := by
  have h54 : ((5 : ℕ) : ZMod 4) = 1 := by decide
  have h5 : chiNegFour ((5 : ℕ) : ZMod 4) = 1 := by
    rw [chiNegFour_agreements.1, h54, quadCharModFour_apply]
    decide
  have hd1 := localMotiveDensity_unitaryGrossMotive_of_split chiNegFour 1 5 h5
  have hd2 := localMotiveDensity_unitaryGrossMotive_of_split chiNegFour 2 5 h5
  rw [Finset.Icc_self, Finset.prod_singleton] at hd1
  rw [Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton] at hd2
  change (unitaryGrossMotive chiNegFour 2).localDensity 5 = 96 / 125 ∧
    (5 : ℚ) * (unitaryGrossMotive chiNegFour 2).localDensity 5 /
      ((unitaryGrossMotive chiNegFour 1).localDensity 5) ^ 2 = 5 + 1
  rw [hd1, hd2]
  norm_num

/-- **Multi-Class Determinant-$5$ Gaussian Genus Mass Identity**: on the two-class genus
`{gaussianLatticeDiag15, gaussianLatticeSkewDet5}` of rank $2$ and determinant $5$ over
$\mathbb{Z}[i]$, `concreteGenusMass` equals $(5 + 1) \cdot \mathrm{calibratedUnimodularGenusMass}\
\chi_{-4}\ 2 = 6 \cdot 3 \cdot (1/96) = 3/16$, coinciding with `sModifiedGenusMass chiNegFour 2 {5}
(fun p ↦ p + 1)` (\label{thm:hl-bhm-det5-multiclass-genus}). -/
theorem concreteGenusMass_det5GaussianPair_eq_calibrated
    [DecidableEq (IntegralHermitianLattice GaussianInt 2)] :
    concreteGenusMass ({gaussianLatticeDiag15, gaussianLatticeSkewDet5} : Finset _) =
        (5 + 1 : ℚ) * calibratedUnimodularGenusMass chiNegFour 2 ∧
      concreteGenusMass ({gaussianLatticeDiag15, gaussianLatticeSkewDet5} : Finset _) =
        sModifiedGenusMass chiNegFour 2 {5} (fun p ↦ (p : ℚ) + 1) ∧
      (5 + 1 : ℚ) * calibratedUnimodularGenusMass chiNegFour 2 = 3 / 16 := by
  have h5_mod : sArithmeticModification ({5} : Finset ℕ) (fun p ↦ (p : ℚ) + 1) = 5 + 1 := by
    have hdef : sArithmeticModification ({5} : Finset ℕ) (fun p ↦ (p : ℚ) + 1) =
        ∏ p ∈ ({5} : Finset ℕ), ((p : ℚ) + 1) := rfl
    rw [hdef, Finset.prod_singleton]
    norm_num
  rw [concreteGenusMass_det5GaussianPair_eq_eulerFactor,
    concreteGenusMass_stdGaussianLattice_eq_calibrated_two.1]
  refine ⟨rfl, ?_, ?_⟩
  · rw [sModifiedGenusMass, h5_mod]
  · rw [concreteGenusMass_stdGaussianLattice_eq_calibrated_two.2.2]
    norm_num

/-- **Multi-Class Mass Exhaustion and Single-Class Insufficiency ($h = 2 > 1$)**: the
determinant-$5$ Gaussian genus `{gaussianLatticeDiag15, gaussianLatticeSkewDet5}` has exact
cardinality $2$ of pairwise non-isometric positive-definite lattices of determinant $5$, and neither
single isometry class alone (`1/16 < 3/16` and `1/8 < 3/16`) equals the motivic genus mass
$(5 + 1) \cdot \mathrm{calibratedUnimodularGenusMass}\ \chi_{-4}\ 2 = 3/16$, whereas their sum
exhausts it identically (\label{thm:hl-bhm-det5-multiclass-genus}). -/
theorem det5GaussianPair_multiclass_insufficiency
    [DecidableEq (IntegralHermitianLattice GaussianInt 2)] :
    ({gaussianLatticeDiag15, gaussianLatticeSkewDet5} : Finset _).card = 2 ∧
      gaussianLatticeDiag15.gram.det = 5 ∧
      gaussianLatticeSkewDet5.gram.det = 5 ∧
      ¬ IsIsometricHermitianLattice gaussianLatticeDiag15 gaussianLatticeSkewDet5 ∧
      concreteGenusMass {gaussianLatticeDiag15} = 1 / 16 ∧
      concreteGenusMass {gaussianLatticeSkewDet5} = 1 / 8 ∧
      concreteGenusMass {gaussianLatticeDiag15} ≠
        (5 + 1 : ℚ) * calibratedUnimodularGenusMass chiNegFour 2 ∧
      concreteGenusMass {gaussianLatticeSkewDet5} ≠
        (5 + 1 : ℚ) * calibratedUnimodularGenusMass chiNegFour 2 ∧
      concreteGenusMass {gaussianLatticeDiag15} + concreteGenusMass {gaussianLatticeSkewDet5} =
        (5 + 1 : ℚ) * calibratedUnimodularGenusMass chiNegFour 2 := by
  have hcard : ({gaussianLatticeDiag15, gaussianLatticeSkewDet5} : Finset _).card = 2 :=
    Finset.card_pair gaussianLatticeDiag15_ne_skewDet5
  have hm1 : concreteGenusMass {gaussianLatticeDiag15} = 1 / 16 := by
    rw [concreteGenusMass_singleton, card_integralUnitaryAut_gaussianLatticeDiag15]
    norm_num
  have hm2 : concreteGenusMass {gaussianLatticeSkewDet5} = 1 / 8 := by
    rw [concreteGenusMass_singleton, card_integralUnitaryAut_gaussianLatticeSkewDet5]
    norm_num
  have hcal : (5 + 1 : ℚ) * calibratedUnimodularGenusMass chiNegFour 2 = 3 / 16 :=
    concreteGenusMass_det5GaussianPair_eq_calibrated.2.2
  refine ⟨hcard, det_gaussianLatticeDiag15, det_gaussianLatticeSkewDet5,
    not_isIsometric_gaussianLatticeDiag15_skewDet5, hm1, hm2, ?_, ?_, ?_⟩
  · rw [hm1, hcal]
    norm_num
  · rw [hm2, hcal]
    norm_num
  · rw [hm1, hm2, hcal]
    norm_num

/-! ### 6. Sharpness and Obstruction Suite -/

/-- **Discriminant-Exponent Perturbation Irrationality Dichotomy on Positive Critical $L$-Values**:
for any primitive odd quadratic character `χE : DirichletCharacter ℚ D` whose conductor $D$ is not a
square in $\mathbb{N}$, scaling $\prod_{j=1}^n \mathcal{L}_j^+(\chi_E) / \Omega_\infty(n)$ by
$(\sqrt{D})^e$ produces an irrational real number if and only if $e \not\equiv n(n+1)/2 \pmod 2$
(\label{thm:hl-bhm-irrationality-and-ramified-sharpness}). -/
theorem irrational_positiveLVal_prod_scaled_iff {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hD : ¬ IsSquare D) (hprim : χE.IsPrimitive)
    (hquad : χE.IsQuadratic) (hodd : χE.Odd) (n e : ℕ) :
    Irrational ((∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal χE j) *
        (Real.sqrt D) ^ e / prasadArchimedeanPeriod n) ↔
      ¬ (Even e ↔ Even (n * (n + 1) / 2)) :=
  irrational_scaled_mass_iff_parity_mismatch hD n e
    (primUnitaryBernoulliRatAbs χE)
    (fun _ hj ↦ (primUnitaryBernoulliRatAbs_pos hprim hquad hodd (Finset.mem_Icc.mp hj).1).ne')
    (primUnitaryPositiveLVal χE)
    (fun _ hj ↦ primUnitaryPositiveLVal_eq_archimedean_mul_bernoulliRat hprim hquad hodd
      (Finset.mem_Icc.mp hj).1)

/-- Omitting or adjoining a single $\sqrt{D}$ factor (`e = n*(n+1)/2 - 1` for $n \ge 1$, or
`e = n*(n+1)/2 + 1`) renders the positive critical $L$-product ratio irrational whenever
$\neg\mathrm{IsSquare}(D)$ (\label{thm:hl-bhm-irrationality-and-ramified-sharpness}). -/
theorem irrational_positiveLVal_prod_single_sqrt_perturbation {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hD : ¬ IsSquare D) (hprim : χE.IsPrimitive)
    (hquad : χE.IsQuadratic) (hodd : χE.Odd) {n : ℕ} (hn : 1 ≤ n) :
    Irrational ((∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal χE j) *
        (Real.sqrt D) ^ (n * (n + 1) / 2 - 1) / prasadArchimedeanPeriod n) ∧
      Irrational ((∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal χE j) *
        (Real.sqrt D) ^ (n * (n + 1) / 2 + 1) / prasadArchimedeanPeriod n) :=
  ⟨irrational_of_omit_single_sqrt_disc hD hn
      (primUnitaryBernoulliRatAbs χE)
      (fun _ hj ↦ (primUnitaryBernoulliRatAbs_pos hprim hquad hodd (Finset.mem_Icc.mp hj).1).ne')
      (primUnitaryPositiveLVal χE)
      (fun _ hj ↦ primUnitaryPositiveLVal_eq_archimedean_mul_bernoulliRat hprim hquad hodd
        (Finset.mem_Icc.mp hj).1),
    irrational_of_extra_single_sqrt_disc hD n
      (primUnitaryBernoulliRatAbs χE)
      (fun _ hj ↦ (primUnitaryBernoulliRatAbs_pos hprim hquad hodd (Finset.mem_Icc.mp hj).1).ne')
      (primUnitaryPositiveLVal χE)
      (fun _ hj ↦ primUnitaryPositiveLVal_eq_archimedean_mul_bernoulliRat hprim hquad hodd
        (Finset.mem_Icc.mp hj).1)⟩

/-- **Concrete Eisenstein ($D = 3$) Irrationality Witness**: for every rank $n \ge 1$, omitting one
$\sqrt{3}$ factor from $\prod_{j=1}^n \mathcal{L}_j^+(\chi_{-3}) / \Omega_\infty(n)$ yields an
irrational real number, and the unscaled quotients ($e = 0$) at ranks $n = 1$ and $n = 2$ are
likewise irrational (\label{thm:hl-bhm-irrationality-and-ramified-sharpness}). -/
theorem irrational_positiveLVal_chiNegThree_omit_sqrt {n : ℕ} (hn : 1 ≤ n) :
    Irrational ((∏ j ∈ Finset.Icc 1 n, primUnitaryPositiveLVal chiNegThree j) *
        (Real.sqrt 3) ^ (n * (n + 1) / 2 - 1) / prasadArchimedeanPeriod n) ∧
      Irrational ((∏ j ∈ Finset.Icc 1 1, primUnitaryPositiveLVal chiNegThree j) /
        prasadArchimedeanPeriod 1) ∧
      Irrational ((∏ j ∈ Finset.Icc 1 2, primUnitaryPositiveLVal chiNegThree j) /
        prasadArchimedeanPeriod 2) := by
  have homit := (irrational_positiveLVal_prod_single_sqrt_perturbation not_isSquare_three
    isPrimitive_chiNegThree isQuadratic_chiNegThree odd_chiNegThree hn).1
  have hun1 := (irrational_unscaled_iff_odd_triang not_isSquare_three 1
    (primUnitaryBernoulliRatAbs chiNegThree)
    (fun _ hj ↦ (primUnitaryBernoulliRatAbs_pos isPrimitive_chiNegThree isQuadratic_chiNegThree
      odd_chiNegThree (Finset.mem_Icc.mp hj).1).ne')
    (primUnitaryPositiveLVal chiNegThree)
    (fun _ hj ↦ primUnitaryPositiveLVal_eq_archimedean_mul_bernoulliRat isPrimitive_chiNegThree
      isQuadratic_chiNegThree odd_chiNegThree (Finset.mem_Icc.mp hj).1)).mpr odd_one
  have hun2 := (irrational_unscaled_iff_odd_triang not_isSquare_three 2
    (primUnitaryBernoulliRatAbs chiNegThree)
    (fun _ hj ↦ (primUnitaryBernoulliRatAbs_pos isPrimitive_chiNegThree isQuadratic_chiNegThree
      odd_chiNegThree (Finset.mem_Icc.mp hj).1).ne')
    (primUnitaryPositiveLVal chiNegThree)
    (fun _ hj ↦ primUnitaryPositiveLVal_eq_archimedean_mul_bernoulliRat isPrimitive_chiNegThree
      isQuadratic_chiNegThree odd_chiNegThree (Finset.mem_Icc.mp hj).1)).mpr (by decide)
  exact ⟨homit, hun1, hun2⟩

/-- For every discriminant $D \ge 3$ and positive even rank $2m$ ($m \ge 1$), the Prasad--Braun
unimodular ramified factor satisfies $1 < \Lambda_{\mathrm{unim}}(D, 2m)$
(\label{thm:hl-bhm-irrationality-and-ramified-sharpness}). -/
theorem one_lt_unimodularRamifiedFactor_of_even {D m : ℕ} (hD : 3 ≤ D) (hm : 1 ≤ m) :
    1 < unimodularRamifiedFactor D (2 * m) := by
  have hev : Even (2 * m) := even_two_mul m
  have hne : 2 * m ≠ 0 := by omega
  have hdiv : 2 * m / 2 = m := by omega
  rcases D.even_or_odd with hDe | hDo
  · rw [unimodularRamifiedFactor_of_even_even_discr hDe hev hne, hdiv]
    have hD4 : 4 ≤ D := by
      rcases hDe with ⟨k, rfl⟩
      omega
    have hDcast : (4 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD4
    have hpow : (4 : ℚ) ≤ (D : ℚ) ^ m :=
      le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 4) hm)
        (pow_le_pow_left₀ (by norm_num) hDcast m)
    linarith
  · rw [unimodularRamifiedFactor_of_even_odd_discr hDo hev hne, hdiv]
    have hDcast : (3 : ℚ) ≤ (D : ℚ) := by exact_mod_cast hD
    have hpow : (3 : ℚ) ≤ (D : ℚ) ^ m :=
      le_trans (by simpa using pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 3) hm)
        (pow_le_pow_left₀ (by norm_num) hDcast m)
    have hneg1 : (-1 : ℚ) ≤ (-1 : ℚ) ^ m := by
      rcases m.even_or_odd with hme | hmo
      · rw [hme.neg_one_pow]
        norm_num
      · rw [hmo.neg_one_pow]
    linarith

/-- **Universal Even-Rank Ramified-Factor Omission Gap**: for every primitive odd quadratic
character `χE : DirichletCharacter ℚ D` and every $m \ge 1$, the uncalibrated principal mass
`bernoulliHurwitzMass χE (2 * m)` is strictly smaller than
`calibratedUnimodularGenusMass χE (2 * m)`
(\label{thm:hl-bhm-irrationality-and-ramified-sharpness}). -/
theorem bernoulliHurwitzMass_lt_calibrated_of_even {D : ℕ} [NeZero D]
    {χE : DirichletCharacter ℚ D} (hprim : χE.IsPrimitive) (hquad : χE.IsQuadratic)
    (hodd : χE.Odd) {m : ℕ} (hm : 1 ≤ m) :
    bernoulliHurwitzMass χE (2 * m) < calibratedUnimodularGenusMass χE (2 * m) := by
  have hD3 : 3 ≤ D := (odd_ne_one_and_two_lt_level hodd).2
  have hu := one_lt_unimodularRamifiedFactor_of_even hD3 hm
  have hpos := bernoulliHurwitzMass_pos hprim hquad hodd (2 * m)
  rw [calibratedUnimodularGenusMass]
  exact lt_mul_of_one_lt_left hpos hu

/-- **Concrete Even-Rank Ramified-Factor Omission Failure**: omitting `unimodularRamifiedFactor` at
even ranks $n = 2$ and $n = 4$ breaks equality with `concreteGenusMass` for both Gaussian ($1/96 \ne
1/32$, $1/92160 \ne 1/6144$) and Eisenstein ($1/144 \ne 1/72$, $1/311040 \ne 1/31104$) unimodular
lattices (\label{thm:hl-bhm-irrationality-and-ramified-sharpness}). -/
theorem ramified_omission_failure_gaussian_and_eisenstein :
    bernoulliHurwitzMass chiNegFour 2 ≠ concreteGenusMass {stdGaussianLattice 2} ∧
      bernoulliHurwitzMass chiNegThree 2 ≠ concreteGenusMass {stdEisensteinLattice 2} ∧
      bernoulliHurwitzMass chiNegFour 4 ≠ concreteGenusMass {stdGaussianLattice 4} ∧
      bernoulliHurwitzMass chiNegThree 4 ≠ concreteGenusMass {stdEisensteinLattice 4} := by
  rw [concreteGenusMass_stdGaussianLattice_eq_calibrated_two.1,
    concreteGenusMass_stdEisensteinLattice_eq_calibrated_two.1,
    concreteGenusMass_stdGaussianLattice_eq_calibrated_four.1,
    concreteGenusMass_stdEisensteinLattice_eq_calibrated_four.1]
  exact ⟨(bernoulliHurwitzMass_lt_calibrated_of_even isPrimitive_chiNegFour isQuadratic_chiNegFour
      odd_chiNegFour (m := 1) le_rfl).ne,
    (bernoulliHurwitzMass_lt_calibrated_of_even isPrimitive_chiNegThree isQuadratic_chiNegThree
      odd_chiNegThree (m := 1) le_rfl).ne,
    (bernoulliHurwitzMass_lt_calibrated_of_even isPrimitive_chiNegFour isQuadratic_chiNegFour
      odd_chiNegFour (m := 2) (by decide)).ne,
    (bernoulliHurwitzMass_lt_calibrated_of_even isPrimitive_chiNegThree isQuadratic_chiNegThree
      odd_chiNegThree (m := 2) (by decide)).ne⟩

/-- **Real-Quadratic Parity Vanishing Theorem**: for any even Dirichlet character `χF` at modulus
$D > 1$ and every rank $n \ge 1$, `unitaryGrossMotive χF n` fails `SatisfiesGrossCompactParity` and
`motiveBernoulliProduct`, `bernoulliHurwitzMass`, and `calibratedUnimodularGenusMass` all vanish
identically (\label{thm:hl-bhm-parity-primitivity-hyperbolic-sharpness}). -/
theorem even_character_bernoulliHurwitzMass_eq_zero {D : ℕ} [NeZero D]
    (hD : 1 < D) {χF : DirichletCharacter ℚ D} (heven : χF.Even) {n : ℕ} (hn : 1 ≤ n) :
    ¬ SatisfiesGrossCompactParity (unitaryGrossMotive χF n) ∧
      motiveBernoulliProduct (unitaryGrossMotive χF n) = 0 ∧
      bernoulliHurwitzMass χF n = 0 ∧
      calibratedUnimodularGenusMass χF n = 0 := by
  obtain ⟨hnot, hmot0⟩ := real_quadratic_unitaryGrossMotive_parity_failure_and_zero hD χF heven hn
  have hbh0 : bernoulliHurwitzMass χF n = 0 := by
    rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod,
      prod_Icc_primUnitaryBernoulliRat_eq_zero_of_even_of_ne_one (by omega) heven hn,
      abs_zero, mul_zero]
  refine ⟨hnot, hmot0, hbh0, ?_⟩
  rw [calibratedUnimodularGenusMass, hbh0, mul_zero]

/-- **Concrete Real-Quadratic Sharpness (`chiPosFive` and `chiPosEight`)**: for
$\mathbb{Q}(\sqrt{5})$ ($D = 5$) and $\mathbb{Q}(\sqrt{2})$ ($D = 8$) and all $n \ge 1$,
`SatisfiesGrossCompactParity` fails and `bernoulliHurwitzMass = 0`, even though
`0 < primUnitaryPositiveLVal · 1` on the positive critical side via Gamma-pole asymmetry
(\label{thm:hl-bhm-parity-primitivity-hyperbolic-sharpness}). -/
theorem real_quadratic_sharpness_chiPosFive_and_chiPosEight {n : ℕ} (hn : 1 ≤ n) :
    ¬ SatisfiesGrossCompactParity (unitaryGrossMotive chiPosFive n) ∧
      bernoulliHurwitzMass chiPosFive n = 0 ∧
      calibratedUnimodularGenusMass chiPosFive n = 0 ∧
      0 < primUnitaryPositiveLVal chiPosFive 1 ∧
      ¬ SatisfiesGrossCompactParity (unitaryGrossMotive chiPosEight n) ∧
      bernoulliHurwitzMass chiPosEight n = 0 ∧
      calibratedUnimodularGenusMass chiPosEight n = 0 ∧
      0 < primUnitaryPositiveLVal chiPosEight 1 := by
  obtain ⟨hnp5, _, hbh5, hcal5⟩ :=
    even_character_bernoulliHurwitzMass_eq_zero (by decide : 1 < 5) even_chiPosFive hn
  obtain ⟨hnp8, _, hbh8, hcal8⟩ :=
    even_character_bernoulliHurwitzMass_eq_zero (by decide : 1 < 8) even_chiPosEight hn
  have hpos5 : 0 < primUnitaryPositiveLVal chiPosFive 1 := by
    rw [primUnitaryPositiveLVal_of_odd chiPosFive odd_one]
    exact (even_quadratic_odd_bernoulli_and_neg_LFunction_eq_zero (by decide : 1 < 5)
      isPrimitive_chiPosFive isQuadratic_chiPosFive even_chiPosFive 0).2.2.2.2
  have hpos8 : 0 < primUnitaryPositiveLVal chiPosEight 1 := by
    rw [primUnitaryPositiveLVal_of_odd chiPosEight odd_one]
    exact (even_quadratic_odd_bernoulli_and_neg_LFunction_eq_zero (by decide : 1 < 8)
      isPrimitive_chiPosEight isQuadratic_chiPosEight even_chiPosEight 0).2.2.2.2
  exact ⟨hnp5, hbh5, hcal5, hpos5, hnp8, hbh8, hcal8, hpos8⟩

/-- **Imprimitive Character Sharpness (`imprimitiveChiNegFourModTwenty`, $D = 20$)**: although the
induced odd character modulo $20$ satisfies `SatisfiesGrossCompactParity` and has positive
weight-$1$ critical value $\mathrm{Re}\,L(1, \psi) = \pi / 5 > 0$, failure of `IsPrimitive` at the
split prime $5 \mid 20$ kills `B_{1, ψ} = 0`, forcing `motiveBernoulliProduct`,
`bernoulliHurwitzMass`, and `calibratedUnimodularGenusMass` to vanish for every $n \ge 1$
(\label{thm:hl-bhm-parity-primitivity-hyperbolic-sharpness}). -/
theorem imprimitiveChiNegFourModTwenty_mass_vanishing_sharpness {n : ℕ} (hn : 1 ≤ n) :
    SatisfiesGrossCompactParity (unitaryGrossMotive imprimitiveChiNegFourModTwenty n) ∧
      ¬ imprimitiveChiNegFourModTwenty.IsPrimitive ∧
      primUnitaryPositiveLVal imprimitiveChiNegFourModTwenty 1 = Real.pi / 5 ∧
      motiveBernoulliProduct (unitaryGrossMotive imprimitiveChiNegFourModTwenty n) = 0 ∧
      bernoulliHurwitzMass imprimitiveChiNegFourModTwenty n = 0 ∧
      calibratedUnimodularGenusMass imprimitiveChiNegFourModTwenty n = 0 := by
  have heq20 : imprimitiveChiNegFourModTwenty = imprimQuadCharModTwenty := rfl
  obtain ⟨hquad20, _, hnot_prim, hB0, _, hL1⟩ := imprimQuadCharModTwenty_sharpness
  rw [← heq20] at hquad20 hnot_prim hB0 hL1
  have hsat := satisfiesGrossCompactParity_unitaryGrossMotive
    imprimitiveChiNegFourModTwenty odd_imprimitiveChiNegFourModTwenty n
  have hpos1 : primUnitaryPositiveLVal imprimitiveChiNegFourModTwenty 1 = Real.pi / 5 := by
    rw [primUnitaryPositiveLVal_of_odd imprimitiveChiNegFourModTwenty odd_one, Nat.cast_one]
    exact hL1
  have hf1_rat : primUnitaryBernoulliRat imprimitiveChiNegFourModTwenty 1 = 0 := by
    rw [primUnitaryBernoulliRat_of_odd imprimitiveChiNegFourModTwenty odd_one, hB0,
      neg_zero, zero_div]
  have hprod_rat : ∏ j ∈ Finset.Icc 1 n,
      primUnitaryBernoulliRat imprimitiveChiNegFourModTwenty j = 0 :=
    Finset.prod_eq_zero (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) hf1_rat
  have hmot0 :
      motiveBernoulliProduct (unitaryGrossMotive imprimitiveChiNegFourModTwenty n) = 0 := by
    rw [motiveBernoulliProduct_unitaryGrossMotive_eq hquad20, hprod_rat, zero_mul]
  have hbh0 : bernoulliHurwitzMass imprimitiveChiNegFourModTwenty n = 0 := by
    rw [bernoulliHurwitzMass_eq_two_inv_pow_mul_abs_prod, hprod_rat, abs_zero, mul_zero]
  have hcal0 : calibratedUnimodularGenusMass imprimitiveChiNegFourModTwenty n = 0 := by
    rw [calibratedUnimodularGenusMass, hbh0, mul_zero]
  exact ⟨hsat, hnot_prim, hpos1, hmot0, hbh0, hcal0⟩

/-- **Indefinite Hyperbolic Hermitian Automorphism Obstruction**: whereas positive-definite
Gaussian Hermitian lattices such as `stdGaussianLattice 2` have finite positive automorphism
cardinality ($|\mathrm{Aut}(I_2)| = 32 > 0$), the unimodular indefinite hyperbolic Hermitian Gram
matrix `hyperbolicGaussianGram` ($\det = -1$, signature $(1, 1)$) over $\mathbb{Z}[i]$ has an
infinite integral unitary automorphism group with `Nat.card = 0`, breaking the finite-sum genus mass
definition (\label{thm:hl-bhm-parity-primitivity-hyperbolic-sharpness}). -/
theorem indefinite_hyperbolic_automorphism_obstruction :
    hyperbolicGaussianGram.IsHermitian ∧
      hyperbolicGaussianGram.det = -1 ∧
      ¬ Matrix.PosDef (hyperbolicGaussianGram.map GaussianInt.toComplex) ∧
      Infinite (matrixUnitaryAut hyperbolicGaussianGram) ∧
      Nat.card (matrixUnitaryAut hyperbolicGaussianGram) = 0 ∧
      Nat.card (integralUnitaryAut (stdGaussianLattice 2)) = 32 := by
  have _ : Infinite (matrixUnitaryAut hyperbolicGaussianGram) :=
    infinite_matrixUnitaryAut_hyperbolicGaussianGram
  have hcard2 : Nat.card (integralUnitaryAut (stdGaussianLattice 2)) = 32 := by
    rw [card_integralUnitaryAut_stdGaussianLattice]
    norm_num [Nat.factorial]
  exact ⟨isHermitian_hyperbolicGaussianGram, det_hyperbolicGaussianGram,
    not_posDef_hyperbolicGaussianGram, infinite_matrixUnitaryAut_hyperbolicGaussianGram,
    Nat.card_eq_zero_of_infinite, hcard2⟩

end NumberTheory.HermitianLattices
