module

public import PaperLib.AlgebraicGeometry.Enumerative.HankelDeterminant
public import Mathlib.RingTheory.Binomial

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Aluffi Chern–Segre Calculus, CSM–Euler Involution, and Manivel–Porteous Bridge

This module develops (under standard Lean axioms) formal power-series, polynomial, and determinantal
calculus
underlying characteristic-class twists, Chern–Schwartz–MacPherson (CSM) polynomials, simple normal
crossing (SNC) stratum inclusion-exclusion, and Manivel–Porteous degeneracy formulas over an
arbitrary commutative ring $R$, corresponding:

1. **Aluffi dual involution, binomial power series, and line-bundle tensor twist**:
   on $R\llbracket X \rrbracket$, Aluffi's sign involution `aluffiDual`, the generalized binomial
   series $(1 + L X)^z$ (`binomialSeries`), Aluffi's line-bundle tensor twist `aluffiTensorLine`
   (identified with substitution by `PowerSeries.twistSubstSeries`), its additive group action law,
   ring-homomorphism multiplicativity and commutation with `PowerSeries.invOfUnit`, Aluffi's
   codimension-invariance lemma for $((1 + L X)^{c - 1} \cdot (f \otimes L))_c = f_c$, and the
   rank-$r$ vector-bundle twist `chernTensorLine`.
2. **Aluffi's CSM–Euler polynomial involution and SNC stratum inclusion-exclusion**:
   Aluffi's monic-division polynomial involution
   $\mathcal{I}(p)(X) = (X p(-X - 1) + p(0)) /_{\mathrm{m}} (X + 1)$ (`aluffiEulerInvolution`),
   its functional equation, constant-term preservation, involutivity
   ($\mathcal{I}^2 = \mathrm{id}$), derivative evaluation $\mathcal{I}(p)(-1) = p(0) + p'(0)$,
   bundled equivalence `aluffiEulerInvolutionEquiv`, and the cleared-denominator SNC stratum
   inclusion-exclusion identity `sum_sncClearedStratumWeight_eq_one`.
3. **Manivel virtual-rank twist coefficients and Porteous determinant bridge**:
   Manivel's binomial twist coefficients `manivelTwistCoeff` and virtual-rank line-twisted Chern
   classes `manivelLineTwistChern`, unification with `binomialSeries` and `aluffiTensorLine`,
   triangular evaluations `porteousDet_zero_right_eq_pow` and `porteousDet_coe_poly_of_natDegree_le`
   of `PowerSeries.porteousDet`, and the rank-$1$ Manivel–Porteous compatibility
   `porteousDet_mul_binomialSeries_neg_one_eq_manivel`.
4. **Under standard Lean axioms, non-vacuity and sharpness witnesses**: concrete evaluations over
   $\mathbb{Z}$ for
   Aluffi's codimension invariance (and failure at shifted exponent), `aluffiEulerInvolutionEquiv`,
   and `porteousDet_coe_poly_of_natDegree_le` (and failure when the degree bound is dropped).

## Main declarations

* `AlgebraicGeometry.aluffiDual`, `AlgebraicGeometry.aluffiDual_involutive`,
  `AlgebraicGeometry.aluffiDual_invOfUnit`
* `AlgebraicGeometry.binomialSeries`, `AlgebraicGeometry.binomialSeries_mul`,
  `AlgebraicGeometry.isUnit_binomialSeries`, `AlgebraicGeometry.aluffiDual_binomialSeries`
* `AlgebraicGeometry.aluffiTensorLine`, `AlgebraicGeometry.aluffiTensorLine_aluffiTensorLine`,
  `AlgebraicGeometry.coeff_binomialSeries_mul_aluffiTensorLine`,
  `AlgebraicGeometry.coeff_binomialSeries_sub_one_mul_aluffiTensorLine`,
  `AlgebraicGeometry.coeff_binomialSeries_sub_one_mul_eq_aluffiTensorLine_neg`,
  `AlgebraicGeometry.aluffiTensorLine_mul`, `AlgebraicGeometry.aluffiTensorLine_invOfUnit`
* `AlgebraicGeometry.chernTensorLine`,
  `AlgebraicGeometry.chernTensorLine_eq_binomialSeries_mul_aluffiTensorLine`
* `AlgebraicGeometry.aluffiEulerInvolution`, `AlgebraicGeometry.aluffiEulerInvolution_involutive`,
  `AlgebraicGeometry.eval_neg_one_aluffiEulerInvolution`,
  `AlgebraicGeometry.aluffiEulerInvolutionEquiv`
* `AlgebraicGeometry.sncClearedStratumWeight`,
  `AlgebraicGeometry.sum_sncClearedStratumWeight_eq_one`
* `AlgebraicGeometry.manivelTwistCoeff`, `AlgebraicGeometry.manivelLineTwistChern`,
  `AlgebraicGeometry.porteousDet_zero_right_eq_pow`,
  `AlgebraicGeometry.porteousDet_coe_poly_of_natDegree_le`,
  `AlgebraicGeometry.porteousDet_mul_binomialSeries_neg_one_eq_manivel`
-/

@[expose] public section

namespace AlgebraicGeometry

section AluffiDualAndBinomialSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Aluffi's sign-dual involution $f^\vee(X) = f(-X) = \sum_{n \ge 0} (-1)^n f_n X^n$ on formal
power series $f \in R\llbracket X \rrbracket$. -/
noncomputable def aluffiDual (f : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (-1 : R) ^ n * f.coeff n

/-- Definitional unfolding of `aluffiDual`. -/
lemma aluffiDual_def (f : PowerSeries R) :
    aluffiDual f = PowerSeries.mk fun n ↦ (-1 : R) ^ n * f.coeff n := rfl

/-- The $n$-th coefficient of `aluffiDual f` is $(-1)^n f_n$. -/
@[simp, grind =] lemma coeff_aluffiDual (f : PowerSeries R) (n : ℕ) :
    (aluffiDual f).coeff n = (-1 : R) ^ n * f.coeff n := by
  rw [aluffiDual_def, PowerSeries.coeff_mk]

/-- Aluffi's dual involution coincides with Mathlib's `PowerSeries.evalNegHom`. -/
theorem aluffiDual_eq_evalNegHom (f : PowerSeries R) :
    aluffiDual f = PowerSeries.evalNegHom f := by
  ext n
  rw [coeff_aluffiDual, PowerSeries.evalNegHom, PowerSeries.coeff_rescale]

/-- Aluffi's dual involution preserves the constant coefficient. -/
@[simp, grind =] lemma constantCoeff_aluffiDual (f : PowerSeries R) :
    PowerSeries.constantCoeff (aluffiDual f) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_aluffiDual, pow_zero, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

/-- Aluffi's dual operation is an involution: $(f^\vee)^\vee = f$. -/
@[simp, grind =] theorem aluffiDual_involutive (f : PowerSeries R) :
    aluffiDual (aluffiDual f) = f := by
  ext n
  rw [coeff_aluffiDual, coeff_aluffiDual, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg,
    one_pow, one_mul]

/-- Aluffi's dual involution fixes the multiplicative identity $1 \in R\llbracket X \rrbracket$. -/
@[simp, grind =] theorem aluffiDual_one :
    aluffiDual (1 : PowerSeries R) = 1 := by
  rw [aluffiDual_eq_evalNegHom, map_one]

/-- Aluffi's dual involution is multiplicative: $(f \cdot g)^\vee = f^\vee \cdot g^\vee$. -/
theorem aluffiDual_mul (f g : PowerSeries R) :
    aluffiDual (f * g) = aluffiDual f * aluffiDual g := by
  rw [aluffiDual_eq_evalNegHom, aluffiDual_eq_evalNegHom, aluffiDual_eq_evalNegHom, map_mul]

/-- Aluffi's dual involution is additive: $(f + g)^\vee = f^\vee + g^\vee$. -/
theorem aluffiDual_add (f g : PowerSeries R) :
    aluffiDual (f + g) = aluffiDual f + aluffiDual g := by
  rw [aluffiDual_eq_evalNegHom, aluffiDual_eq_evalNegHom, aluffiDual_eq_evalNegHom, map_add]

/-- Aluffi's dual involution commutes with coefficientwise ring homomorphisms. -/
theorem aluffiDual_map (φ : R →+* S) (f : PowerSeries R) :
    aluffiDual (f.map φ) = (aluffiDual f).map φ := by
  ext n
  rw [coeff_aluffiDual, PowerSeries.coeff_map, PowerSeries.coeff_map, coeff_aluffiDual,
    map_mul, map_pow, map_neg, map_one]

/-- Aluffi's dual involution commutes with formal power-series inversion `PowerSeries.invOfUnit`
for every series $f \in R\llbracket X \rrbracket$ with unit constant term $u \in R^\times$. -/
theorem aluffiDual_invOfUnit (f : PowerSeries R) (u : Rˣ)
    (hf : PowerSeries.constantCoeff f = u) :
    aluffiDual (f.invOfUnit u) = (aluffiDual f).invOfUnit u := by
  have hdual : PowerSeries.constantCoeff (aluffiDual f) = u := by
    rw [constantCoeff_aluffiDual, hf]
  have hmul : aluffiDual f * aluffiDual (f.invOfUnit u) = 1 := by
    rw [← aluffiDual_mul, PowerSeries.mul_invOfUnit f u hf, aluffiDual_one]
  calc
    aluffiDual (f.invOfUnit u)
      = ((aluffiDual f).invOfUnit u * aluffiDual f) * aluffiDual (f.invOfUnit u) := by
        rw [PowerSeries.invOfUnit_mul (aluffiDual f) u hdual, one_mul]
    _ = (aluffiDual f).invOfUnit u * (aluffiDual f * aluffiDual (f.invOfUnit u)) := by ring
    _ = (aluffiDual f).invOfUnit u := by rw [hmul, mul_one]

/-- The generalized binomial formal power series $(1 + L X)^z = \sum_{k \ge 0} \binom{z}{k} L^k X^k
\in R\llbracket X \rrbracket$ for $L \in R$ and $z \in \mathbb{Z}$. -/
noncomputable def binomialSeries (L : R) (z : ℤ) : PowerSeries R :=
  PowerSeries.mk fun k ↦ Ring.choose z k • L ^ k

/-- Definitional unfolding of `binomialSeries`. -/
lemma binomialSeries_def (L : R) (z : ℤ) :
    binomialSeries L z = PowerSeries.mk fun k ↦ Ring.choose z k • L ^ k := rfl

/-- The $k$-th coefficient of `binomialSeries L z` is $\binom{z}{k} L^k$. -/
@[simp, grind =] lemma coeff_binomialSeries (L : R) (z : ℤ) (k : ℕ) :
    (binomialSeries L z).coeff k = Ring.choose z k • L ^ k := by
  rw [binomialSeries_def, PowerSeries.coeff_mk]

/-- The constant coefficient of $(1 + L X)^z$ is $1$. -/
@[simp, grind =] theorem constantCoeff_binomialSeries (L : R) (z : ℤ) :
    PowerSeries.constantCoeff (binomialSeries L z) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_binomialSeries, Ring.choose_zero_right,
    pow_zero, one_smul]

/-- At $L = 0$, the binomial power series $(1 + 0 \cdot X)^z$ equals $1$. -/
@[simp, grind =] theorem binomialSeries_zero_left (z : ℤ) :
    binomialSeries (0 : R) z = 1 := by
  ext k
  cases k with
  | zero =>
    rw [coeff_binomialSeries, PowerSeries.coeff_one, ite_eq_left rfl, Ring.choose_zero_right,
      pow_zero, one_smul]
  | succ n =>
    rw [coeff_binomialSeries, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n),
      zero_pow (Nat.succ_ne_zero n), smul_zero]

/-- At exponent $z = 0$, the binomial power series $(1 + L X)^0$ equals $1$. -/
@[simp, grind =] theorem binomialSeries_zero_right (L : R) :
    binomialSeries L 0 = 1 := by
  ext k
  cases k with
  | zero =>
    rw [coeff_binomialSeries, PowerSeries.coeff_one, ite_eq_left rfl, Ring.choose_zero_right,
      pow_zero, one_smul]
  | succ n =>
    rw [coeff_binomialSeries, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n),
      Ring.choose_zero_succ, zero_smul]

/-- At exponent $z = 1$, the binomial power series $(1 + L X)^1$ equals $1 + L X$. -/
theorem binomialSeries_one (L : R) :
    binomialSeries L 1 = 1 + PowerSeries.C L * PowerSeries.X := by
  ext k
  rcases k with _ | _ | n
  · simp
  · simp [PowerSeries.coeff_one]
  · have hch : Ring.choose (1 : ℤ) (n + 2) = 0 := by
      have h := Ring.choose_natCast (R := ℤ) 1 (n + 2)
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero] at h
      exact h
    rw [coeff_binomialSeries, hch, zero_smul, map_add, PowerSeries.coeff_one,
      ite_eq_right (by omega), zero_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_X,
      ite_eq_right (by omega), mul_zero]

/-- At exponent $z = -1$, the binomial power series $(1 + L X)^{-1}$ has $k$-th coefficient
$(-L)^k$. -/
theorem binomialSeries_neg_one (L : R) :
    binomialSeries L (-1) = PowerSeries.mk fun k ↦ (-L) ^ k := by
  ext k
  rw [coeff_binomialSeries, PowerSeries.coeff_mk, Ring.choose_neg]
  have hidx : (1 : ℤ) + (k : ℤ) - 1 = (k : ℤ) := by ring
  rw [hidx, Ring.choose_natCast, Nat.choose_self, Nat.cast_one, Units.smul_def, smul_eq_mul,
    mul_one, zsmul_eq_mul, Int.cast_negOnePow_natCast, ← mul_pow, neg_one_mul]

/-- Chu–Vandermonde multiplication law $(1 + L X)^{z_1} (1 + L X)^{z_2} = (1 + L X)^{z_1 + z_2}$
in $R\llbracket X \rrbracket$. -/
theorem binomialSeries_mul (L : R) (z₁ z₂ : ℤ) :
    binomialSeries L z₁ * binomialSeries L z₂ = binomialSeries L (z₁ + z₂) := by
  ext c
  rw [PowerSeries.coeff_mul, coeff_binomialSeries, Ring.add_choose_eq c (Commute.all z₁ z₂),
    Finset.sum_smul]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  rw [Finset.mem_antidiagonal] at hab
  rw [coeff_binomialSeries, coeff_binomialSeries, ← hab, pow_add, zsmul_eq_mul, zsmul_eq_mul,
    zsmul_eq_mul, Int.cast_mul]
  ring

/-- Inverse law $(1 + L X)^z (1 + L X)^{-z} = 1$ in $R\llbracket X \rrbracket$. -/
@[simp, grind =] theorem binomialSeries_mul_neg (L : R) (z : ℤ) :
    binomialSeries L z * binomialSeries L (-z) = 1 := by
  rw [binomialSeries_mul, add_neg_cancel, binomialSeries_zero_right]

/-- Every generalized binomial series $(1 + L X)^z$ is a unit in $R\llbracket X \rrbracket$. -/
theorem isUnit_binomialSeries (L : R) (z : ℤ) :
    IsUnit (binomialSeries L z) :=
  IsUnit.of_mul_eq_one (binomialSeries L (-z)) (binomialSeries_mul_neg L z)

/-- Aluffi's dual involution negates the divisor class in a binomial series:
$((1 + L X)^z)^\vee = (1 - L X)^z$. -/
theorem aluffiDual_binomialSeries (L : R) (z : ℤ) :
    aluffiDual (binomialSeries L z) = binomialSeries (-L) z := by
  ext k
  rw [coeff_aluffiDual, coeff_binomialSeries, coeff_binomialSeries, zsmul_eq_mul, zsmul_eq_mul,
    neg_eq_neg_one_mul L, mul_pow]
  ring

/-- Coefficientwise ring homomorphisms commute with `binomialSeries`. -/
theorem map_binomialSeries (φ : R →+* S) (L : R) (z : ℤ) :
    (binomialSeries L z).map φ = binomialSeries (φ L) z := by
  ext k
  rw [PowerSeries.coeff_map, coeff_binomialSeries, coeff_binomialSeries, zsmul_eq_mul,
    zsmul_eq_mul, map_mul, map_intCast, map_pow]

/-- Identification of `binomialSeries L z` with the integer power
`PowerSeries.oneAddLinearUnit L ^ z` in $R\llbracket X \rrbracket^\times$. -/
theorem binomialSeries_eq_zpow_oneAddLinearUnit (L : R) (z : ℤ) :
    binomialSeries L z = (((PowerSeries.oneAddLinearUnit L) ^ z : (PowerSeries R)ˣ) :
      PowerSeries R) := by
  have hneg1 : binomialSeries L (-1) =
      ((((PowerSeries.oneAddLinearUnit L)⁻¹ : (PowerSeries R)ˣ) : PowerSeries R)) := by
    rw [binomialSeries_neg_one, PowerSeries.val_inv_oneAddLinearUnit]
  refine Int.induction_on z ?_ ?_ ?_
  · simp
  · intro n ih
    rw [← binomialSeries_mul, ih, binomialSeries_one, zpow_add_one, Units.val_mul,
      PowerSeries.val_oneAddLinearUnit]
  · intro n ih
    rw [sub_eq_add_neg, ← binomialSeries_mul, ih, hneg1, zpow_add, zpow_neg_one, Units.val_mul]

end AluffiDualAndBinomialSeries

section AluffiTensorLineAndChernTwist

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Aluffi's line-bundle tensor twist $f \otimes L = \sum_{i \ge 0} f_i X^i (1 + L X)^{-i} \in
R\llbracket X \rrbracket$, with degree-$c$ coefficient
$\sum_{i=0}^c \binom{-i}{c - i} L^{c - i} f_i$. -/
noncomputable def aluffiTensorLine (f : PowerSeries R) (L : R) : PowerSeries R :=
  PowerSeries.mk fun c ↦
    ∑ i ∈ Finset.range (c + 1), Ring.choose (-(i : ℤ)) (c - i) • L ^ (c - i) * f.coeff i

/-- Definitional unfolding of `aluffiTensorLine`. -/
lemma aluffiTensorLine_def (f : PowerSeries R) (L : R) :
    aluffiTensorLine f L = PowerSeries.mk fun c ↦
      ∑ i ∈ Finset.range (c + 1), Ring.choose (-(i : ℤ)) (c - i) • L ^ (c - i) * f.coeff i := rfl

/-- The degree-$c$ coefficient of `aluffiTensorLine f L`. -/
@[simp, grind =] lemma coeff_aluffiTensorLine (f : PowerSeries R) (L : R) (c : ℕ) :
    (aluffiTensorLine f L).coeff c =
      ∑ i ∈ Finset.range (c + 1), Ring.choose (-(i : ℤ)) (c - i) • L ^ (c - i) * f.coeff i := by
  rw [aluffiTensorLine_def, PowerSeries.coeff_mk]

/-- Aluffi's line-bundle tensor twist coincides with formal power-series substitution by
`PowerSeries.twistSubstSeries L` ($X (1 + L X)^{-1}$). -/
theorem aluffiTensorLine_eq_subst (f : PowerSeries R) (L : R) :
    aluffiTensorLine f L = f.subst (PowerSeries.twistSubstSeries L) := by
  have htw : f.porteousTwist 0 0 L = f.subst (PowerSeries.twistSubstSeries L) := by
    rw [PowerSeries.porteousTwist_def]
    simp
  rw [← htw]
  ext c
  rw [coeff_aluffiTensorLine, PowerSeries.coeff_porteousTwist]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : ((0 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - (i : ℤ) = -(i : ℤ) := by omega
  rw [hexp, ← binomialSeries_eq_zpow_oneAddLinearUnit, coeff_binomialSeries, mul_comm]

/-- Aluffi's line-bundle tensor twist preserves the constant coefficient. -/
@[simp, grind =] theorem constantCoeff_aluffiTensorLine (f : PowerSeries R) (L : R) :
    PowerSeries.constantCoeff (aluffiTensorLine f L) = PowerSeries.constantCoeff f := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_aluffiTensorLine, Finset.sum_range_one,
    Nat.sub_self, Ring.choose_zero_right, pow_zero, one_smul, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff]

/-- Twisting by the trivial line bundle ($L = 0$) is the identity on $R\llbracket X \rrbracket$. -/
@[simp, grind =] theorem aluffiTensorLine_zero_right (f : PowerSeries R) :
    aluffiTensorLine f 0 = f := by
  rw [aluffiTensorLine_eq_subst, PowerSeries.twistSubstSeries_zero, PowerSeries.X_subst]

/-- Aluffi's line-bundle tensor twist fixes the identity power series $1$. -/
@[simp, grind =] theorem aluffiTensorLine_one (L : R) :
    aluffiTensorLine (1 : PowerSeries R) L = 1 := by
  rw [aluffiTensorLine_eq_subst,
    ← PowerSeries.coe_substAlgHom (PowerSeries.hasSubst_twistSubstSeries L), map_one]

/-- Aluffi's line-bundle tensor twist is additive in the power series argument. -/
theorem aluffiTensorLine_add (f g : PowerSeries R) (L : R) :
    aluffiTensorLine (f + g) L = aluffiTensorLine f L + aluffiTensorLine g L := by
  rw [aluffiTensorLine_eq_subst, aluffiTensorLine_eq_subst, aluffiTensorLine_eq_subst,
    PowerSeries.subst_add (PowerSeries.hasSubst_twistSubstSeries L)]

/-- Aluffi's line-bundle tensor twist is multiplicative:
$(f \cdot g) \otimes L = (f \otimes L) \cdot (g \otimes L)$. -/
theorem aluffiTensorLine_mul (f g : PowerSeries R) (L : R) :
    aluffiTensorLine (f * g) L = aluffiTensorLine f L * aluffiTensorLine g L := by
  rw [aluffiTensorLine_eq_subst, aluffiTensorLine_eq_subst, aluffiTensorLine_eq_subst,
    PowerSeries.subst_mul (PowerSeries.hasSubst_twistSubstSeries L)]

/-- Aluffi's line-bundle tensor twist commutes with coefficientwise ring homomorphisms. -/
theorem map_aluffiTensorLine (φ : R →+* S) (f : PowerSeries R) (L : R) :
    (aluffiTensorLine f L).map φ = aluffiTensorLine (f.map φ) (φ L) := by
  ext c
  rw [PowerSeries.coeff_map, coeff_aluffiTensorLine, coeff_aluffiTensorLine, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_map, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_mul, map_intCast, map_pow]

/-- Aluffi's dual involution commutes with the line-bundle tensor twist while negating $L$:
$(f \otimes L)^\vee = f^\vee \otimes (-L)$. -/
theorem aluffiDual_aluffiTensorLine (f : PowerSeries R) (L : R) :
    aluffiDual (aluffiTensorLine f L) = aluffiTensorLine (aluffiDual f) (-L) := by
  ext c
  rw [coeff_aluffiDual, coeff_aluffiTensorLine, coeff_aluffiTensorLine, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_le : i ≤ c := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hpow : (-1 : R) ^ c = (-1 : R) ^ (c - i) * (-1 : R) ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi_le]
  rw [coeff_aluffiDual, zsmul_eq_mul, zsmul_eq_mul, hpow, neg_eq_neg_one_mul L, mul_pow]
  ring

private lemma subst_twistSubstSeries_twistSubstSeries (L₁ L₂ : R) :
    (PowerSeries.twistSubstSeries L₁).subst (PowerSeries.twistSubstSeries L₂) =
      PowerSeries.twistSubstSeries (L₁ + L₂) := by
  have h2 := PowerSeries.hasSubst_twistSubstSeries L₂
  have hrel : ∀ L : R,
      ((PowerSeries.oneAddLinearUnit L : (PowerSeries R)ˣ) : PowerSeries R) *
        PowerSeries.twistSubstSeries L = PowerSeries.X := fun L ↦ by
    rw [PowerSeries.twistSubstSeries_def, mul_left_comm, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, mul_one]
  let u₂ : PowerSeries R := (PowerSeries.oneAddLinearUnit L₂ : (PowerSeries R)ˣ)
  let u₁₂ : PowerSeries R := (PowerSeries.oneAddLinearUnit (L₁ + L₂) : (PowerSeries R)ˣ)
  let u₁₂Inv : PowerSeries R := ((PowerSeries.oneAddLinearUnit (L₁ + L₂))⁻¹ : (PowerSeries R)ˣ)
  have hsub := congr_arg (PowerSeries.subst (PowerSeries.twistSubstSeries L₂)) (hrel L₁)
  rw [PowerSeries.subst_mul h2, PowerSeries.subst_X h2, PowerSeries.val_oneAddLinearUnit,
    PowerSeries.subst_add h2, ← PowerSeries.coe_substAlgHom h2, map_one,
    PowerSeries.coe_substAlgHom h2, PowerSeries.subst_mul h2, PowerSeries.subst_C,
    PowerSeries.subst_X h2] at hsub
  have hmul := congr_arg (u₂ * ·) hsub
  rw [hrel L₂, ← mul_assoc] at hmul
  have hcoeff : u₂ * (1 + PowerSeries.C L₁ * PowerSeries.twistSubstSeries L₂) = u₁₂ := by
    rw [mul_add, mul_one, mul_left_comm, hrel L₂]
    simp only [u₂, u₁₂, PowerSeries.val_oneAddLinearUnit, map_add]
    ring
  change u₂ * (1 + PowerSeries.C L₁ * PowerSeries.twistSubstSeries L₂) * _ = _ at hmul
  rw [hcoeff] at hmul
  calc
    (PowerSeries.twistSubstSeries L₁).subst (PowerSeries.twistSubstSeries L₂)
      = (u₁₂Inv * u₁₂) * (PowerSeries.twistSubstSeries L₁).subst
          (PowerSeries.twistSubstSeries L₂) := by
        simp only [u₁₂Inv, u₁₂, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
    _ = u₁₂Inv * (u₁₂ * (PowerSeries.twistSubstSeries L₁).subst
          (PowerSeries.twistSubstSeries L₂)) := by ring
    _ = PowerSeries.twistSubstSeries (L₁ + L₂) := by
        rw [hmul, PowerSeries.twistSubstSeries_def, mul_comm]

/-- Additive group action law for Aluffi's line-bundle tensor twist:
$(f \otimes L_1) \otimes L_2 = f \otimes (L_1 + L_2)$. -/
theorem aluffiTensorLine_aluffiTensorLine (f : PowerSeries R) (L₁ L₂ : R) :
    aluffiTensorLine (aluffiTensorLine f L₁) L₂ = aluffiTensorLine f (L₁ + L₂) := by
  rw [aluffiTensorLine_eq_subst, aluffiTensorLine_eq_subst, aluffiTensorLine_eq_subst,
    PowerSeries.subst_comp_subst_apply (PowerSeries.hasSubst_twistSubstSeries L₁)
      (PowerSeries.hasSubst_twistSubstSeries L₂),
    subst_twistSubstSeries_twistSubstSeries]

/-- Twisting by $L$ and then by $-L$ recovers the original power series. -/
@[simp, grind =] theorem aluffiTensorLine_neg_cancel (f : PowerSeries R) (L : R) :
    aluffiTensorLine (aluffiTensorLine f L) (-L) = f := by
  rw [aluffiTensorLine_aluffiTensorLine, add_neg_cancel, aluffiTensorLine_zero_right]

/-- Twisting by $-L$ and then by $L$ recovers the original power series. -/
@[simp, grind =] theorem aluffiTensorLine_cancel_neg (f : PowerSeries R) (L : R) :
    aluffiTensorLine (aluffiTensorLine f (-L)) L = f := by
  rw [aluffiTensorLine_aluffiTensorLine, neg_add_cancel, aluffiTensorLine_zero_right]

/-- Coefficient formula for multiplying a twisted power series $f \otimes L$ by $(1 + L X)^z$:
the degree-$c$ coefficient of $(1 + L X)^z (f \otimes L)$ is
$\sum_{i=0}^c \binom{z - i}{c - i} L^{c - i} f_i$. -/
theorem coeff_binomialSeries_mul_aluffiTensorLine (L : R) (z : ℤ) (f : PowerSeries R) (c : ℕ) :
    (binomialSeries L z * aluffiTensorLine f L).coeff c =
      ∑ i ∈ Finset.range (c + 1), Ring.choose (z - (i : ℤ)) (c - i) • L ^ (c - i) * f.coeff i := by
  have hz : ((z.toNat : ℤ) - ((-z).toNat : ℤ)) = z := by omega
  have htw : binomialSeries L z * aluffiTensorLine f L =
      f.porteousTwist (-z).toNat z.toNat L := by
    rw [PowerSeries.porteousTwist_def, hz, binomialSeries_eq_zpow_oneAddLinearUnit,
      aluffiTensorLine_eq_subst]
  rw [htw, PowerSeries.coeff_porteousTwist]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hz, ← binomialSeries_eq_zpow_oneAddLinearUnit, coeff_binomialSeries, mul_comm]

/-- Aluffi's codimension-invariance lemma: in degree $c$, multiplying $f \otimes L$ by
$(1 + L X)^{c - 1}$ recovers the original coefficient $f_c$ independently of $L$. -/
@[simp, grind =] theorem coeff_binomialSeries_sub_one_mul_aluffiTensorLine (L : R)
    (f : PowerSeries R) (c : ℕ) :
    (binomialSeries L ((c : ℤ) - 1) * aluffiTensorLine f L).coeff c = f.coeff c := by
  rw [coeff_binomialSeries_mul_aluffiTensorLine, Finset.sum_range_succ, Nat.sub_self,
    Ring.choose_zero_right, pow_zero, one_smul, one_mul]
  have hzero : ∑ i ∈ Finset.range c,
      Ring.choose ((c : ℤ) - 1 - (i : ℤ)) (c - i) • L ^ (c - i) * f.coeff i = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_lt : i < c := Finset.mem_range.mp hi
    have hcast : (c : ℤ) - 1 - (i : ℤ) = ((c - 1 - i : ℕ) : ℤ) := by omega
    rw [hcast, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero,
      zero_smul, zero_mul]
  rw [hzero, zero_add]

/-- Aluffi's degree-cap identity: the degree-$c$ coefficient of $(1 + L X)^{c - 1} f$ equals the
degree-$c$ coefficient of the dual-twisted series $f \otimes (-L)$. -/
theorem coeff_binomialSeries_sub_one_mul_eq_aluffiTensorLine_neg (L : R) (f : PowerSeries R)
    (c : ℕ) :
    (binomialSeries L ((c : ℤ) - 1) * f).coeff c = (aluffiTensorLine f (-L)).coeff c := by
  conv_lhs => rw [← aluffiTensorLine_cancel_neg f L]
  exact coeff_binomialSeries_sub_one_mul_aluffiTensorLine L (aluffiTensorLine f (-L)) c

/-- Aluffi's line-bundle tensor twist commutes with formal Segre inversion `PowerSeries.invOfUnit`
for every power series $f \in R\llbracket X \rrbracket$ with unit constant term $u \in R^\times$. -/
theorem aluffiTensorLine_invOfUnit (f : PowerSeries R) (L : R) (u : Rˣ)
    (hf : PowerSeries.constantCoeff f = u) :
    aluffiTensorLine (f.invOfUnit u) L = (aluffiTensorLine f L).invOfUnit u := by
  have htw : PowerSeries.constantCoeff (aluffiTensorLine f L) = u := by
    rw [constantCoeff_aluffiTensorLine, hf]
  have hmul : aluffiTensorLine f L * aluffiTensorLine (f.invOfUnit u) L = 1 := by
    rw [← aluffiTensorLine_mul, PowerSeries.mul_invOfUnit f u hf, aluffiTensorLine_one]
  calc
    aluffiTensorLine (f.invOfUnit u) L
      = ((aluffiTensorLine f L).invOfUnit u * aluffiTensorLine f L) *
          aluffiTensorLine (f.invOfUnit u) L := by
        rw [PowerSeries.invOfUnit_mul (aluffiTensorLine f L) u htw, one_mul]
    _ = (aluffiTensorLine f L).invOfUnit u *
          (aluffiTensorLine f L * aluffiTensorLine (f.invOfUnit u) L) := by ring
    _ = (aluffiTensorLine f L).invOfUnit u := by rw [hmul, mul_one]

/-- The twisted total Chern power series $c(E \otimes \mathcal{L}) = \sum_{j \ge 0}
(1 + L X)^{r - j} f_j X^j \in R\llbracket X \rrbracket$ of a rank-$r$ bundle with total Chern
series $f$ twisted by a line bundle with first Chern class $L$. -/
noncomputable def chernTensorLine (r : ℕ) (f : PowerSeries R) (L : R) : PowerSeries R :=
  PowerSeries.mk fun c ↦
    ∑ j ∈ Finset.range (c + 1), Ring.choose ((r : ℤ) - j) (c - j) • L ^ (c - j) * f.coeff j

/-- Definitional unfolding of `chernTensorLine`. -/
lemma chernTensorLine_def (r : ℕ) (f : PowerSeries R) (L : R) :
    chernTensorLine r f L = PowerSeries.mk fun c ↦
      ∑ j ∈ Finset.range (c + 1), Ring.choose ((r : ℤ) - j) (c - j) • L ^ (c - j) * f.coeff j :=
  rfl

/-- The degree-$c$ coefficient of `chernTensorLine r f L`. -/
@[simp, grind =] lemma coeff_chernTensorLine (r : ℕ) (f : PowerSeries R) (L : R) (c : ℕ) :
    (chernTensorLine r f L).coeff c =
      ∑ j ∈ Finset.range (c + 1), Ring.choose ((r : ℤ) - j) (c - j) • L ^ (c - j) * f.coeff j := by
  rw [chernTensorLine_def, PowerSeries.coeff_mk]

/-- The twisted total Chern series of a rank-$r$ bundle factors as
$c(E \otimes \mathcal{L}) = (1 + L X)^r \cdot (c(E) \otimes L)$. -/
theorem chernTensorLine_eq_binomialSeries_mul_aluffiTensorLine (r : ℕ) (f : PowerSeries R)
    (L : R) :
    chernTensorLine r f L = binomialSeries L r * aluffiTensorLine f L := by
  ext c
  rw [coeff_chernTensorLine, coeff_binomialSeries_mul_aluffiTensorLine]

end AluffiTensorLineAndChernTwist

section AluffiEulerInvolutionAndSNC

variable {R : Type*} [CommRing R]

/-- Aluffi's CSM–Euler polynomial involution
$\mathcal{I}(p)(X) = (X \cdot p(-X - 1) + p(0)) /_{\mathrm{m}} (X + 1)$ on $R[X]$. -/
noncomputable def aluffiEulerInvolution (p : Polynomial R) : Polynomial R :=
  (Polynomial.X * p.comp (-Polynomial.X - 1) + Polynomial.C (p.eval 0)) /ₘ (Polynomial.X + 1)

/-- Definitional unfolding of `aluffiEulerInvolution`. -/
lemma aluffiEulerInvolution_def (p : Polynomial R) :
    aluffiEulerInvolution p =
      (Polynomial.X * p.comp (-Polynomial.X - 1) + Polynomial.C (p.eval 0)) /ₘ
        (Polynomial.X + 1) := rfl

/-- For every polynomial $p \in R[X]$, the monic linear polynomial $X + 1$ divides the numerator
$X \cdot p(-X - 1) + p(0)$ in $R[X]$. -/
theorem X_add_one_dvd_aluffiEulerNumer (p : Polynomial R) :
    (Polynomial.X + 1 : Polynomial R) ∣
      (Polynomial.X * p.comp (-Polynomial.X - 1) + Polynomial.C (p.eval 0)) := by
  have h : (Polynomial.X + 1 : Polynomial R) = Polynomial.X - Polynomial.C (-1) := by
    simp [sub_neg_eq_add]
  rw [h, Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def]
  simp

/-- Fundamental functional equation $(X + 1) \cdot \mathcal{I}(p)(X) = X \cdot p(-X - 1) + p(0)$
for Aluffi's polynomial involution on $R[X]$. -/
theorem X_add_one_mul_aluffiEulerInvolution (p : Polynomial R) :
    (Polynomial.X + 1) * aluffiEulerInvolution p =
      Polynomial.X * p.comp (-Polynomial.X - 1) + Polynomial.C (p.eval 0) := by
  have hmod :
      (Polynomial.X * p.comp (-Polynomial.X - 1) + Polynomial.C (p.eval 0)) %ₘ
        (Polynomial.X + 1) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (Polynomial.monic_X_add_C (1 : R))).mpr
      (X_add_one_dvd_aluffiEulerNumer p)
  have hdiv := Polynomial.modByMonic_add_div
    (Polynomial.X * p.comp (-Polynomial.X - 1) + Polynomial.C (p.eval 0)) (Polynomial.X + 1)
  rw [hmod, zero_add] at hdiv
  exact hdiv

/-- Aluffi's polynomial involution preserves evaluation at $0$: $\mathcal{I}(p)(0) = p(0)$. -/
@[simp, grind =] theorem eval_zero_aluffiEulerInvolution (p : Polynomial R) :
    (aluffiEulerInvolution p).eval 0 = p.eval 0 := by
  have h := congr_arg (Polynomial.eval 0) (X_add_one_mul_aluffiEulerInvolution p)
  simpa using h

/-- Aluffi's polynomial transformation $\mathcal{I}$ is an involution on $R[X]$:
$\mathcal{I}(\mathcal{I}(p)) = p$. -/
@[simp, grind =] theorem aluffiEulerInvolution_involutive (p : Polynomial R) :
    aluffiEulerInvolution (aluffiEulerInvolution p) = p := by
  have hcomp := congr_arg (fun f : Polynomial R ↦ f.comp (-Polynomial.X - 1))
    (X_add_one_mul_aluffiEulerInvolution p)
  simp only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp,
    Polynomial.comp_assoc, Polynomial.C_comp] at hcomp
  have h1 : (-Polynomial.X - 1 + 1 : Polynomial R) = -Polynomial.X := by ring
  have h2 : (-Polynomial.X - 1 : Polynomial R).comp (-Polynomial.X - 1) = Polynomial.X := by simp
  rw [h1, h2, Polynomial.comp_X] at hcomp
  have hmul :
      (Polynomial.X + 1) * aluffiEulerInvolution (aluffiEulerInvolution p) =
        (Polynomial.X + 1) * p := by
    rw [X_add_one_mul_aluffiEulerInvolution, eval_zero_aluffiEulerInvolution]
    calc
      Polynomial.X * (aluffiEulerInvolution p).comp (-Polynomial.X - 1) + Polynomial.C (p.eval 0)
        = -((-Polynomial.X) * (aluffiEulerInvolution p).comp (-Polynomial.X - 1)) +
            Polynomial.C (p.eval 0) := by ring
      _ = -((-Polynomial.X - 1) * p + Polynomial.C (p.eval 0)) + Polynomial.C (p.eval 0) := by
          rw [hcomp]
      _ = (Polynomial.X + 1) * p := by ring
  exact (Polynomial.monic_X_add_C (1 : R)).isRegular.left hmul

/-- Evaluating Aluffi's polynomial involution at $-1$ yields the sum of the constant term and the
formal derivative at $0$: $\mathcal{I}(p)(-1) = p(0) + p'(0)$. -/
theorem eval_neg_one_aluffiEulerInvolution (p : Polynomial R) :
    (aluffiEulerInvolution p).eval (-1) = p.eval 0 + (Polynomial.derivative p).eval 0 := by
  have hd := congr_arg (fun f : Polynomial R ↦ (Polynomial.derivative f).eval (-1))
    (X_add_one_mul_aluffiEulerInvolution p)
  simp only [Polynomial.derivative_mul, Polynomial.derivative_add, Polynomial.derivative_X,
    Polynomial.derivative_one, add_zero, one_mul, Polynomial.derivative_comp,
    Polynomial.derivative_neg, Polynomial.derivative_sub, sub_zero, Polynomial.derivative_C,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_comp, Polynomial.eval_neg, Polynomial.eval_sub, neg_neg, sub_self] at hd
  calc
    (aluffiEulerInvolution p).eval (-1)
      = (aluffiEulerInvolution p).eval (-1) +
          (-1 + 1) * (Polynomial.derivative (aluffiEulerInvolution p)).eval (-1) := by ring
    _ = p.eval 0 + -1 * (-1 * (Polynomial.derivative p).eval 0) := hd
    _ = p.eval 0 + (Polynomial.derivative p).eval 0 := by ring

/-- Aluffi's CSM–Euler polynomial involution bundled as a self-inverse equivalence
$R[X] \simeq R[X]$. -/
noncomputable def aluffiEulerInvolutionEquiv : Polynomial R ≃ Polynomial R where
  toFun := aluffiEulerInvolution
  invFun := aluffiEulerInvolution
  left_inv := aluffiEulerInvolution_involutive
  right_inv := aluffiEulerInvolution_involutive

/-- Applying `aluffiEulerInvolutionEquiv` to `p` yields `aluffiEulerInvolution p`. -/
@[simp, grind =] lemma aluffiEulerInvolutionEquiv_apply (p : Polynomial R) :
    aluffiEulerInvolutionEquiv p = aluffiEulerInvolution p := rfl

/-- Applying `aluffiEulerInvolutionEquiv.symm` to `p` yields `aluffiEulerInvolution p`. -/
@[simp, grind =] lemma aluffiEulerInvolutionEquiv_symm_apply (p : Polynomial R) :
    aluffiEulerInvolutionEquiv.symm p = aluffiEulerInvolution p := rfl

/-- The cleared-denominator simple normal crossing (SNC) stratum weight
$(-1)^{|I|} (\prod_{i \in I} d_i) (\prod_{i \in s \setminus I} (1 + d_i))$ associated to a subset
$I \subseteq s$ of divisor components with classes $d : \iota \to R$. -/
def sncClearedStratumWeight {ι : Type*} [DecidableEq ι] (s I : Finset ι) (d : ι → R) : R :=
  (-1 : R) ^ I.card * (∏ i ∈ I, d i) * ∏ i ∈ s \ I, (1 + d i)

/-- Definitional unfolding of `sncClearedStratumWeight`. -/
lemma sncClearedStratumWeight_def {ι : Type*} [DecidableEq ι] (s I : Finset ι) (d : ι → R) :
    sncClearedStratumWeight s I d =
      (-1 : R) ^ I.card * (∏ i ∈ I, d i) * ∏ i ∈ s \ I, (1 + d i) := rfl

/-- On the empty stratum $I = \emptyset$, `sncClearedStratumWeight s ∅ d` evaluates to
$\prod_{i \in s} (1 + d_i)$. -/
@[simp, grind =] lemma sncClearedStratumWeight_empty {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (d : ι → R) :
    sncClearedStratumWeight s ∅ d = ∏ i ∈ s, (1 + d i) := by
  simp [sncClearedStratumWeight_def]

/-- Stratum inclusion-exclusion with cleared denominators for a simple normal crossing divisor:
summing `sncClearedStratumWeight s I d` over all strata $I \subseteq s$ yields $1$. -/
theorem sum_sncClearedStratumWeight_eq_one {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (d : ι → R) :
    ∑ I ∈ s.powerset, sncClearedStratumWeight s I d = 1 := by
  have hprod := Finset.prod_add (fun i ↦ -d i) (fun i ↦ 1 + d i) s
  have h1 : ∏ i ∈ s, (-d i + (1 + d i)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by ring
  rw [h1] at hprod
  rw [hprod]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [sncClearedStratumWeight_def, Finset.prod_neg]

/-- Multiplying the cleared-denominator SNC stratum inclusion-exclusion identity by any ambient
class $c \in R$ recovers $c$. -/
theorem sum_mul_sncClearedStratumWeight {ι : Type*} [DecidableEq ι] (c : R) (s : Finset ι)
    (d : ι → R) :
    ∑ I ∈ s.powerset, c * sncClearedStratumWeight s I d = c := by
  rw [← Finset.mul_sum, sum_sncClearedStratumWeight_eq_one, mul_one]

end AluffiEulerInvolutionAndSNC

section ManivelPorteousBridge

/-- Manivel's virtual-rank line-bundle twist coefficient $\binom{f - (m - j)}{j} \in \mathbb{Z}$
for virtual rank $f \in \mathbb{Z}$, degree $m \in \mathbb{N}$, and index $j \in \mathbb{N}$. -/
def manivelTwistCoeff (f : ℤ) (m j : ℕ) : ℤ :=
  Ring.choose (f - ((m : ℤ) - j)) j

/-- Definitional unfolding of `manivelTwistCoeff`. -/
lemma manivelTwistCoeff_def (f : ℤ) (m j : ℕ) :
    manivelTwistCoeff f m j = Ring.choose (f - ((m : ℤ) - j)) j := rfl

/-- At summation index $j = 0$, Manivel's twist coefficient equals $1$. -/
@[simp, grind =] theorem manivelTwistCoeff_zero_right (f : ℤ) (m : ℕ) :
    manivelTwistCoeff f m 0 = 1 := by
  rw [manivelTwistCoeff_def, Ring.choose_zero_right]

/-- At the top virtual degree $m = f$, Manivel's twist coefficient $\binom{j}{j}$ equals $1$. -/
@[simp, grind =] theorem manivelTwistCoeff_self (m j : ℕ) :
    manivelTwistCoeff (m : ℤ) m j = 1 := by
  rw [manivelTwistCoeff_def]
  have hsub : (m : ℤ) - ((m : ℤ) - (j : ℤ)) = (j : ℤ) := by ring
  rw [hsub, Ring.choose_natCast, Nat.choose_self, Nat.cast_one]

/-- In sub-rank degree ($f = m + n$), Manivel's twist coefficient equals the binomial coefficient
$\binom{n + j}{j}$. -/
theorem manivelTwistCoeff_sub_nat (m n j : ℕ) :
    manivelTwistCoeff ((m : ℤ) + (n : ℤ)) m j = (Nat.choose (n + j) j : ℤ) := by
  rw [manivelTwistCoeff_def]
  have hsub : (m : ℤ) + (n : ℤ) - ((m : ℤ) - (j : ℤ)) = ((n + j : ℕ) : ℤ) := by
    push_cast
    ring
  rw [hsub, Ring.choose_natCast]

/-- In excess degree ($f = m - n$ with $n > 0$), Manivel's twist coefficient evaluates to
$(-1)^j \binom{n - 1}{j}$. -/
theorem manivelTwistCoeff_add_pos (m : ℕ) {n : ℕ} (hn : 0 < n) (j : ℕ) :
    manivelTwistCoeff ((m : ℤ) - (n : ℤ)) m j = (-1) ^ j * (Nat.choose (n - 1) j : ℤ) := by
  rw [manivelTwistCoeff_def]
  have hrew : (m : ℤ) - (n : ℤ) - ((m : ℤ) - (j : ℤ)) = -((n : ℤ) - (j : ℤ)) := by ring
  have hidx : (n : ℤ) - (j : ℤ) + (j : ℤ) - 1 = ((n - 1 : ℕ) : ℤ) := by omega
  rw [hrew, Ring.choose_neg, hidx, Ring.choose_natCast, Units.smul_def, zsmul_eq_mul,
    Int.coe_negOnePow, Int.natAbs_natCast]

variable {R : Type*} [CommRing R]

/-- Manivel's $m$-th Chern class $\sum_{j=0}^m \binom{f - (m - j)}{j} H^j c_{m - j}$ of a virtual
bundle of virtual rank $f \in \mathbb{Z}$ with total Chern series $c \in R\llbracket X \rrbracket$
twisted by a line bundle with first Chern class $H \in R$. -/
noncomputable def manivelLineTwistChern (f : ℤ) (c : PowerSeries R) (H : R) (m : ℕ) : R :=
  ∑ j ∈ Finset.range (m + 1), manivelTwistCoeff f m j • H ^ j * c.coeff (m - j)

/-- Definitional unfolding of `manivelLineTwistChern`. -/
lemma manivelLineTwistChern_def (f : ℤ) (c : PowerSeries R) (H : R) (m : ℕ) :
    manivelLineTwistChern f c H m =
      ∑ j ∈ Finset.range (m + 1), manivelTwistCoeff f m j • H ^ j * c.coeff (m - j) := rfl

/-- In degree $m = 0$, Manivel's twisted Chern class equals the constant coefficient of $c$. -/
@[simp, grind =] theorem manivelLineTwistChern_zero (f : ℤ) (c : PowerSeries R) (H : R) :
    manivelLineTwistChern f c H 0 = PowerSeries.constantCoeff c := by
  simp [manivelLineTwistChern_def]

/-- At the top virtual degree $m = w$, Manivel's twisted Chern class simplifies to
$\sum_{j=0}^w H^j c_{w - j}$. -/
theorem manivelLineTwistChern_top (w : ℕ) (c : PowerSeries R) (H : R) :
    manivelLineTwistChern (w : ℤ) c H w =
      ∑ j ∈ Finset.range (w + 1), H ^ j * c.coeff (w - j) := by
  rw [manivelLineTwistChern_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [manivelTwistCoeff_self, one_smul]

/-- Unification of Aluffi's tensor-line calculus and Manivel's virtual-rank twist formula:
for every virtual rank $f \in \mathbb{Z}$ and degree $m \in \mathbb{N}$, the degree-$m$
coefficient of $(1 + H X)^f (c \otimes H)$ equals `manivelLineTwistChern f c H m`. -/
theorem coeff_binomialSeries_mul_aluffiTensorLine_eq_manivel (f : ℤ) (c : PowerSeries R) (H : R)
    (m : ℕ) :
    (binomialSeries H f * aluffiTensorLine c H).coeff m = manivelLineTwistChern f c H m := by
  rw [coeff_binomialSeries_mul_aluffiTensorLine, manivelLineTwistChern_def,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsub1 : m + 1 - 1 - j = m - j := by omega
  have hsub2 : m - (m - j) = j := Nat.sub_sub_self hjm
  have hcast : f - ((m - j : ℕ) : ℤ) = f - ((m : ℤ) - (j : ℤ)) := by omega
  rw [hsub1, hsub2, hcast, manivelTwistCoeff_def]

/-- For every power series $Q \in R\llbracket X \rrbracket$, the order-$(p, 0)$ Hankel Porteous
matrix is upper triangular with diagonal entries $Q(0)$, so $\Delta^{(p)}_0(Q) = Q(0)^p$. -/
theorem porteousDet_zero_right_eq_pow (p : ℕ) (Q : PowerSeries R) :
    PowerSeries.porteousDet p 0 Q = PowerSeries.constantCoeff Q ^ p := by
  rw [PowerSeries.porteousDet_def, Matrix.det_of_isUpperTriangular]
  · simp
  · intro i j hij
    have hlt : (j : ℕ) < (i : ℕ) := hij
    rw [PowerSeries.porteousMatrix_apply, PowerSeries.coeffInt_of_neg _ (by omega)]

/-- When a polynomial $P \in R[X]$ satisfies $\mathrm{natDegree}(P) \le m$, its $r \times r$
Hankel Porteous matrix at degree $m$ is lower triangular with constant diagonal $P_m$, so
$\Delta^{(r)}_m(P) = P_m^r$. -/
theorem porteousDet_coe_poly_of_natDegree_le {P : Polynomial R} {m : ℕ}
    (hP : P.natDegree ≤ m) (r : ℕ) :
    PowerSeries.porteousDet r m (P : PowerSeries R) = P.coeff m ^ r := by
  rw [PowerSeries.porteousDet_def, Matrix.det_of_isLowerTriangular]
  · simp
  · intro i j hij
    have hij' : (i : ℕ) < (j : ℕ) := hij
    have hnonneg : 0 ≤ (m : ℤ) + (j : ℕ) - (i : ℕ) := by omega
    obtain ⟨k, hk⟩ := Int.eq_ofNat_of_zero_le hnonneg
    have hlt : m < k := by omega
    rw [PowerSeries.porteousMatrix_apply, hk, PowerSeries.coeffInt_natCast, Polynomial.coeff_coe,
      Polynomial.coeff_eq_zero_of_natDegree_lt (hP.trans_lt hlt)]

/-- Rank-$1$ compatibility between Fulton's Hankel Porteous determinant and Manivel's top-degree
line-twist formula:
$\Delta^{(1)}_w(c \cdot (1 - H X)^{-1}) = \mathrm{manivelLineTwistChern}(w, c, H, w)$. -/
theorem porteousDet_mul_binomialSeries_neg_one_eq_manivel (c : PowerSeries R) (H : R) (w : ℕ) :
    PowerSeries.porteousDet 1 w (c * binomialSeries (-H) (-1)) =
      manivelLineTwistChern (w : ℤ) c H w := by
  rw [PowerSeries.porteousDet_one_left, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, manivelLineTwistChern_top,
    ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjw : j ≤ w := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsub1 : w + 1 - 1 - j = w - j := by omega
  have hsub2 : w - (w - j) = j := Nat.sub_sub_self hjw
  rw [hsub1, hsub2, binomialSeries_neg_one, PowerSeries.coeff_mk, neg_neg, mul_comm]

end ManivelPorteousBridge

section Witnesses

/-- Non-vacuity witness for Aluffi's line-bundle tensor twist over $\mathbb{Z}$: twisting
$f(X) = 1 + 2 X + 5 X^2$ by $L = 3$ changes the degree-$2$ coefficient from $5$ to $-1$. -/
theorem aluffiTensorLine_sample_coeff_two :
    let f : Polynomial ℤ :=
      1 + Polynomial.C (2 : ℤ) * Polynomial.X + Polynomial.C (5 : ℤ) * Polynomial.X ^ 2
    (aluffiTensorLine (f : PowerSeries ℤ) (3 : ℤ)).coeff 2 = -1 := by
  intro f
  rw [coeff_aluffiTensorLine, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h0 : f.coeff 0 = 1 := by simp [f]
  have h1 : f.coeff 1 = 2 := by simp [f, Polynomial.coeff_one]
  have h2 : f.coeff 2 = 5 := by simp [f, Polynomial.coeff_one, Polynomial.coeff_X]
  simp only [Polynomial.coeff_coe, h0, h1, h2]
  decide

/-- Concrete $\mathbb{Z}$-witness for Aluffi's codimension-invariance lemma at $c = 2$, $L = 3$,
and $f(X) = 1 + 2 X + 5 X^2$: multiplying $f \otimes 3$ by $(1 + 3 X)^{2 - 1}$ recovers
$f_2 = 5$. -/
theorem coeff_binomialSeries_sub_one_mul_aluffiTensorLine_sample :
    let f : Polynomial ℤ :=
      1 + Polynomial.C (2 : ℤ) * Polynomial.X + Polynomial.C (5 : ℤ) * Polynomial.X ^ 2
    (binomialSeries (3 : ℤ) ((2 : ℤ) - 1) *
      aluffiTensorLine (f : PowerSeries ℤ) (3 : ℤ)).coeff 2 = 5 := by
  intro f
  have h := coeff_binomialSeries_sub_one_mul_aluffiTensorLine (3 : ℤ) (f : PowerSeries ℤ) 2
  rw [Polynomial.coeff_coe] at h
  exact h.trans (by simp [f, Polynomial.coeff_one, Polynomial.coeff_X])

/-- Sharpness witness showing that Aluffi's codimension-invariance exponent $c - 1$ cannot be
replaced by $c$: at $c = 2$, $L = 3$, and $f(X) = 1 + 2 X + 5 X^2$, the degree-$2$ coefficient of
$(1 + 3 X)^2 (f \otimes 3)$ is $20 \ne 5 = f_2$. -/
theorem coeff_binomialSeries_mul_aluffiTensorLine_sample_ne :
    let f : Polynomial ℤ :=
      1 + Polynomial.C (2 : ℤ) * Polynomial.X + Polynomial.C (5 : ℤ) * Polynomial.X ^ 2
    (binomialSeries (3 : ℤ) (2 : ℤ) *
      aluffiTensorLine (f : PowerSeries ℤ) (3 : ℤ)).coeff 2 ≠
      (f : PowerSeries ℤ).coeff 2 := by
  intro f
  rw [coeff_binomialSeries_mul_aluffiTensorLine, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  have h0 : f.coeff 0 = 1 := by simp [f]
  have h1 : f.coeff 1 = 2 := by simp [f, Polynomial.coeff_one]
  have h2 : f.coeff 2 = 5 := by simp [f, Polynomial.coeff_one, Polynomial.coeff_X]
  simp only [Polynomial.coeff_coe, h0, h1, h2]
  decide

/-- Concrete $\mathbb{Z}$-witness for `aluffiEulerInvolutionEquiv`: applying $\mathcal{I}$ to
$1 + 2 X + 3 X^2 \in \mathbb{Z}[X]$ produces $1 + X + 3 X^2$. -/
theorem aluffiEulerInvolutionEquiv_sample :
    aluffiEulerInvolutionEquiv
      (1 + Polynomial.C (2 : ℤ) * Polynomial.X + Polynomial.C (3 : ℤ) * Polynomial.X ^ 2) =
      1 + Polynomial.X + Polynomial.C (3 : ℤ) * Polynomial.X ^ 2 := by
  rw [aluffiEulerInvolutionEquiv_apply]
  apply (Polynomial.monic_X_add_C (1 : ℤ)).isRegular.left
  dsimp only
  rw [map_one, X_add_one_mul_aluffiEulerInvolution]
  simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp, Polynomial.C_comp,
    Polynomial.X_comp, Polynomial.pow_comp, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
  norm_num
  ring

/-- Concrete $\mathbb{Z}$-witness for `porteousDet_coe_poly_of_natDegree_le`: for
$P(X) = 1 + 2 X + 3 X^2 \in \mathbb{Z}[X]$ ($\deg P \le 2$), $\Delta^{(3)}_2(P) = 3^3 = 27$. -/
theorem porteousDet_coe_poly_sample :
    PowerSeries.porteousDet 3 2
      ((1 + Polynomial.C (2 : ℤ) * Polynomial.X +
        Polynomial.C (3 : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ) : PowerSeries ℤ) = 27 := by
  have hdeg :
      (1 + Polynomial.C (2 : ℤ) * Polynomial.X +
        Polynomial.C (3 : ℤ) * Polynomial.X ^ 2 : Polynomial ℤ).natDegree ≤ 2 := by
    compute_degree!
  rw [porteousDet_coe_poly_of_natDegree_le hdeg]
  simp [Polynomial.coeff_one, Polynomial.coeff_X]

/-- Sharpness witness showing that the degree hypothesis $\mathrm{natDegree}(P) \le m$ in
`porteousDet_coe_poly_of_natDegree_le` is necessary: for $P(X) = 1 + 2 X + 3 X^2$ and $m = 1$,
$\Delta^{(2)}_1(P) = 2^2 - 3 \cdot 1 = 1 \ne 4 = P_1^2$. -/
theorem porteousDet_coe_poly_sharpness_ne :
    let P : Polynomial ℤ :=
      1 + Polynomial.C (2 : ℤ) * Polynomial.X + Polynomial.C (3 : ℤ) * Polynomial.X ^ 2
    PowerSeries.porteousDet 2 1 (P : PowerSeries ℤ) ≠ P.coeff 1 ^ 2 := by
  intro P
  rw [PowerSeries.porteousDet_two_left]
  have h0 : ((1 : ℕ) : ℤ) - 1 = ((0 : ℕ) : ℤ) := rfl
  have h2 : ((1 : ℕ) : ℤ) + 1 = ((2 : ℕ) : ℤ) := rfl
  rw [h0, h2, PowerSeries.coeffInt_natCast, PowerSeries.coeffInt_natCast,
    PowerSeries.coeffInt_natCast, Polynomial.coeff_coe, Polynomial.coeff_coe,
    Polynomial.coeff_coe]
  simp [P, Polynomial.coeff_one, Polynomial.coeff_X]

end Witnesses

end AlgebraicGeometry
