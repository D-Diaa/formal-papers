module

public import PaperLib.Dynamics.Algebraic.LaurentPolynomial

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MonoidAlgebra.MapDomain
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.GroupTheory.MonoidLocalization.UniqueFactorization
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bivariate Laurent Polynomial Algebra and Discrete Support Geometry

Algebraic structure and discrete Newton-polygon support geometry of the bivariate Laurent
polynomial ring $R[X^{\pm 1}, Y^{\pm 1}] = \mathrm{AddMonoidAlgebra}\ R\ (\mathbb{Z} \times
\mathbb{Z})$, formalized under standard Lean axioms.

## Main declarations

- `PaperLib.SymbolicDynamics.BivariateLaurent`, `PaperLib.SymbolicDynamics.bivMonomial`,
  `PaperLib.SymbolicDynamics.bivUnitMonomial`, `PaperLib.SymbolicDynamics.bivX`,
  `PaperLib.SymbolicDynamics.bivY`, `PaperLib.SymbolicDynamics.bivUnitMonomialUnits`,
  `PaperLib.SymbolicDynamics.mapBivariateLaurent`, `PaperLib.SymbolicDynamics.z2Fin2AddEquiv`,
  `PaperLib.SymbolicDynamics.bivariateLaurentZEquiv`: bivariate Laurent polynomials, monomial and
  unit API, coefficient functoriality, and ring isomorphism with `LaurentPolynomialZ 2`.
- `PaperLib.SymbolicDynamics.twoUniqueSums_z2`,
  `PaperLib.SymbolicDynamics.isDomain_bivariateLaurent`,
  `PaperLib.SymbolicDynamics.card_support_eq_one_iff_exists_bivMonomial`,
  `PaperLib.SymbolicDynamics.isUnit_bivariateLaurent_iff`,
  `PaperLib.SymbolicDynamics.isUnit_bivariateLaurent_iff_card_support_eq_one`,
  `PaperLib.SymbolicDynamics.bivariateLaurent_uniqueFactorizationMonoid`: integral domain,
  monomial-unit characterization, and unique factorization domain structure on
  $R[X^{\pm 1}, Y^{\pm 1}]$.
- `PaperLib.SymbolicDynamics.z2Dot`, `PaperLib.SymbolicDynamics.z2Perp`,
  `PaperLib.SymbolicDynamics.closedHalfPlaneZ2`, `PaperLib.SymbolicDynamics.openHalfPlaneZ2`,
  `PaperLib.SymbolicDynamics.halfPlaneBoundaryZ2`, `PaperLib.SymbolicDynamics.HasOuterEdgePerp`,
  `PaperLib.SymbolicDynamics.HasOuterEdgePerp.mul_support`: integer planar dot product, orthogonal
  rotation, half-planes, outer support edges, and persistence of outer edges under multiplication
  over an integral domain.
- `PaperLib.SymbolicDynamics.IsLinePolynomialInDir`, `PaperLib.SymbolicDynamics.IsLinePolynomial`,
  `PaperLib.SymbolicDynamics.isLinePolynomialInDir_iff_z2Dot_z2Perp`,
  `PaperLib.SymbolicDynamics.IsLinePolynomialInDir.hasOuterEdgePerp_of_dvd`,
  `PaperLib.SymbolicDynamics.IsLinePolynomialInDir.mul`,
  `PaperLib.SymbolicDynamics.card_support_eq_one_or_isLinePolynomialInDir_of_dvd`,
  `PaperLib.SymbolicDynamics.isUnit_or_isLinePolynomialInDir_of_dvd`,
  `PaperLib.SymbolicDynamics.exists_multiset_factors_isLinePolynomialInDir`,
  `PaperLib.SymbolicDynamics.polyXYToBivariateLaurent`,
  `PaperLib.SymbolicDynamics.polyXYToBivariateLaurent_injective`,
  `PaperLib.SymbolicDynamics.exists_polyXY_mul_bivUnitMonomial_of_ne_zero`,
  `PaperLib.SymbolicDynamics.existsUnique_polyXY_mul_bivUnitMonomial_of_ne_zero`,
  `PaperLib.SymbolicDynamics.isRelPrime_polyXY_of_isRelPrime`,
  `PaperLib.SymbolicDynamics.isRelPrime_of_isRelPrime_polyXY`,
  `PaperLib.SymbolicDynamics.isRelPrime_iff_isRelPrime_polyXY`: line Laurent polynomials,
  outer-edge obstructions to line divisors, divisor and UFD line-factorization closure, and
  canonical minimal-exponent clearing into $(R[Y])[X]$ preserving and (over a UFD) reflecting
  relative primality.
-/

public section

open scoped BigOperators

namespace PaperLib.SymbolicDynamics

/-! ### 1. Carrier, Monomials, Ring Homomorphisms, and `LaurentPolynomialZ 2` Bridge -/

/-- The bivariate Laurent polynomial semiring $R[X^{\pm 1}, Y^{\pm 1}]$, realized as the additive
monoid algebra of $\mathbb{Z} \times \mathbb{Z}$ over $R$. -/
abbrev BivariateLaurent (R : Type*) [Semiring R] : Type _ :=
  AddMonoidAlgebra R (ℤ × ℤ)

/-- The monomial $a X^{p_1} Y^{p_2} \in R[X^{\pm 1}, Y^{\pm 1}]$ at exponent $p \in \mathbb{Z}^2$
with coefficient $a \in R$. -/
@[expose] noncomputable def bivMonomial (R : Type*) [Semiring R] (p : ℤ × ℤ) (a : R) :
    BivariateLaurent R :=
  AddMonoidAlgebra.single p a

/-- The monic monomial $X^{p_1} Y^{p_2} \in R[X^{\pm 1}, Y^{\pm 1}]$ at exponent
$p \in \mathbb{Z}^2$. -/
@[expose] noncomputable def bivUnitMonomial (R : Type*) [Semiring R] (p : ℤ × ℤ) :
    BivariateLaurent R :=
  bivMonomial R p 1

/-- The first coordinate Laurent indeterminate $X = X^1 Y^0 \in R[X^{\pm 1}, Y^{\pm 1}]$. -/
@[expose] noncomputable def bivX (R : Type*) [Semiring R] : BivariateLaurent R :=
  bivUnitMonomial R (1, 0)

/-- The second coordinate Laurent indeterminate $Y = X^0 Y^1 \in R[X^{\pm 1}, Y^{\pm 1}]$. -/
@[expose] noncomputable def bivY (R : Type*) [Semiring R] : BivariateLaurent R :=
  bivUnitMonomial R (0, 1)

/-- Unfolding lemma for `bivMonomial`. -/
theorem bivMonomial_def (R : Type*) [Semiring R] (p : ℤ × ℤ) (a : R) :
    bivMonomial R p a = AddMonoidAlgebra.single p a := rfl

/-- Unfolding lemma for `bivUnitMonomial`. -/
theorem bivUnitMonomial_def (R : Type*) [Semiring R] (p : ℤ × ℤ) :
    bivUnitMonomial R p = bivMonomial R p 1 := rfl

/-- Unfolding lemma for `bivX`. -/
theorem bivX_def (R : Type*) [Semiring R] : bivX R = bivUnitMonomial R (1, 0) := rfl

/-- Unfolding lemma for `bivY`. -/
theorem bivY_def (R : Type*) [Semiring R] : bivY R = bivUnitMonomial R (0, 1) := rfl

/-- A monomial with zero coefficient is zero. -/
@[simp, grind =] theorem bivMonomial_zero (R : Type*) [Semiring R] (p : ℤ × ℤ) :
    bivMonomial R p 0 = 0 := by simp [bivMonomial]

/-- Addition of monomials at the same exponent. -/
@[simp, grind =] theorem bivMonomial_add (R : Type*) [Semiring R] (p : ℤ × ℤ) (a b : R) :
    bivMonomial R p (a + b) = bivMonomial R p a + bivMonomial R p b := by simp [bivMonomial]

/-- Negation of a monomial over a ring. -/
@[simp, grind =] theorem bivMonomial_neg (R : Type*) [Ring R] (p : ℤ × ℤ) (a : R) :
    bivMonomial R p (-a) = -bivMonomial R p a := by simp [bivMonomial]

/-- Subtraction of monomials at the same exponent. -/
@[simp, grind =] theorem bivMonomial_sub (R : Type*) [Ring R] (p : ℤ × ℤ) (a b : R) :
    bivMonomial R p (a - b) = bivMonomial R p a - bivMonomial R p b := by
  simp [bivMonomial, sub_eq_add_neg]

/-- Multiplication of monomials adds exponents and multiplies coefficients. -/
@[simp, grind =] theorem bivMonomial_mul (R : Type*) [Semiring R] (p q : ℤ × ℤ) (a b : R) :
    bivMonomial R p a * bivMonomial R q b = bivMonomial R (p + q) (a * b) := by simp [bivMonomial]

/-- The monic monomial at exponent $0$ is the multiplicative identity $1$. -/
theorem bivMonomial_zero_one (R : Type*) [Semiring R] : bivMonomial R 0 1 = 1 :=
  AddMonoidAlgebra.one_def.symm

/-- A monomial vanishes if and only if its coefficient vanishes. -/
@[simp, grind =] theorem bivMonomial_eq_zero_iff {R : Type*} [Semiring R] {p : ℤ × ℤ} {a : R} :
    bivMonomial R p a = 0 ↔ a = 0 := by simp [bivMonomial]

/-- The monic monomial at exponent $0$ equals $1$. -/
@[simp, grind =] theorem bivUnitMonomial_zero (R : Type*) [Semiring R] :
    bivUnitMonomial R 0 = 1 := AddMonoidAlgebra.one_def.symm

/-- A monic monomial at a sum of exponents factors as the product of monic monomials. -/
theorem bivUnitMonomial_add (R : Type*) [Semiring R] (p q : ℤ × ℤ) :
    bivUnitMonomial R (p + q) = bivUnitMonomial R p * bivUnitMonomial R q := by
  simp [bivUnitMonomial]

/-- Product of two monic monomials. -/
@[simp, grind =] theorem bivUnitMonomial_mul (R : Type*) [Semiring R] (p q : ℤ × ℤ) :
    bivUnitMonomial R p * bivUnitMonomial R q = bivUnitMonomial R (p + q) := by
  simp [bivUnitMonomial]

/-- Right inverse identity for monic monomials. -/
theorem bivUnitMonomial_mul_neg (R : Type*) [Semiring R] (p : ℤ × ℤ) :
    bivUnitMonomial R p * bivUnitMonomial R (-p) = 1 := by
  rw [bivUnitMonomial_mul, add_neg_cancel, bivUnitMonomial_zero]

/-- Left inverse identity for monic monomials. -/
theorem bivUnitMonomial_neg_mul (R : Type*) [Semiring R] (p : ℤ × ℤ) :
    bivUnitMonomial R (-p) * bivUnitMonomial R p = 1 := by
  rw [bivUnitMonomial_mul, neg_add_cancel, bivUnitMonomial_zero]

/-- Over a nontrivial semiring, every monic monomial is nonzero. -/
@[simp] theorem bivUnitMonomial_ne_zero {R : Type*} [Semiring R] [Nontrivial R]
    (p : ℤ × ℤ) : bivUnitMonomial R p ≠ 0 := by simp [bivUnitMonomial]

/-- Over a nontrivial semiring, $X$ is nonzero. -/
@[simp] theorem bivX_ne_zero {R : Type*} [Semiring R] [Nontrivial R] : bivX R ≠ 0 :=
  bivUnitMonomial_ne_zero (1, 0)

/-- Over a nontrivial semiring, $Y$ is nonzero. -/
@[simp] theorem bivY_ne_zero {R : Type*} [Semiring R] [Nontrivial R] : bivY R ≠ 0 :=
  bivUnitMonomial_ne_zero (0, 1)

/-- Natural-number power of a monic monomial. -/
@[simp, grind =] theorem bivUnitMonomial_pow (R : Type*) [Semiring R] (p : ℤ × ℤ) (n : ℕ) :
    bivUnitMonomial R p ^ n = bivUnitMonomial R (n • p) := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, bivUnitMonomial_mul, succ_nsmul]

/-- Natural-number power of $X$. -/
@[simp, grind =] theorem bivX_pow (R : Type*) [Semiring R] (n : ℕ) :
    bivX R ^ n = bivUnitMonomial R (n, 0) := by
  rw [bivX, bivUnitMonomial_pow]; congr 1; ext <;> simp

/-- Natural-number power of $Y$. -/
@[simp, grind =] theorem bivY_pow (R : Type*) [Semiring R] (n : ℕ) :
    bivY R ^ n = bivUnitMonomial R (0, n) := by
  rw [bivY, bivUnitMonomial_pow]; congr 1; ext <;> simp

/-- Coefficient extraction for `bivMonomial`. -/
@[simp, grind =] theorem coeff_bivMonomial {R : Type*} [Semiring R] (p q : ℤ × ℤ) (a : R) :
    (bivMonomial R p a).coeff q = if p = q then a else 0 := by
  rw [bivMonomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Coefficient extraction for `bivUnitMonomial`. -/
@[simp, grind =] theorem coeff_bivUnitMonomial {R : Type*} [Semiring R] (p q : ℤ × ℤ) :
    (bivUnitMonomial R p).coeff q = if p = q then 1 else 0 := coeff_bivMonomial p q 1

/-- Coefficient of a left monomial multiple. -/
@[simp, grind =] theorem coeff_bivMonomial_mul {R : Type*} [Semiring R] (p q : ℤ × ℤ) (a : R)
    (f : BivariateLaurent R) :
    (bivMonomial R p a * f).coeff q = a * f.coeff (q - p) := by
  rw [bivMonomial, AddMonoidAlgebra.coeff_single_mul_apply, sub_eq_neg_add]

/-- Coefficient of a right monomial multiple. -/
@[simp, grind =] theorem coeff_mul_bivMonomial {R : Type*} [Semiring R] (f : BivariateLaurent R)
    (p q : ℤ × ℤ) (a : R) :
    (f * bivMonomial R p a).coeff q = f.coeff (q - p) * a := by
  rw [bivMonomial, AddMonoidAlgebra.coeff_mul_single_apply, ← sub_eq_add_neg]

/-- Coefficient of a left monic-monomial shift. -/
@[simp, grind =] theorem coeff_bivUnitMonomial_mul {R : Type*} [Semiring R] (p q : ℤ × ℤ)
    (f : BivariateLaurent R) :
    (bivUnitMonomial R p * f).coeff q = f.coeff (q - p) := by
  rw [bivUnitMonomial, coeff_bivMonomial_mul, one_mul]

/-- Coefficient of a right monic-monomial shift. -/
@[simp, grind =] theorem coeff_mul_bivUnitMonomial {R : Type*} [Semiring R] (f : BivariateLaurent R)
    (p q : ℤ × ℤ) :
    (f * bivUnitMonomial R p).coeff q = f.coeff (q - p) := by
  rw [bivUnitMonomial, coeff_mul_bivMonomial, mul_one]

/-- Support of a nonzero monomial is a singleton. -/
theorem support_bivMonomial_of_ne_zero {R : Type*} [Semiring R] (p : ℤ × ℤ) {a : R} (ha : a ≠ 0) :
    (bivMonomial R p a).coeff.support = {p} := by
  ext q
  simp only [Finsupp.mem_support_iff, coeff_bivMonomial, Finset.mem_singleton]
  split_ifs with hpq
  · exact ⟨fun _ ↦ hpq.symm, fun _ ↦ ha⟩
  · exact ⟨fun h ↦ (h rfl).elim, fun h ↦ (hpq h.symm).elim⟩

/-- Support of a monic monomial over a nontrivial semiring. -/
@[simp, grind =] theorem support_bivUnitMonomial (R : Type*) [Semiring R] [Nontrivial R]
    (p : ℤ × ℤ) : (bivUnitMonomial R p).coeff.support = {p} :=
  support_bivMonomial_of_ne_zero p one_ne_zero

/-- Support of $X$ over a nontrivial semiring. -/
@[simp, grind =] theorem support_bivX (R : Type*) [Semiring R] [Nontrivial R] :
    (bivX R).coeff.support = {(1, 0)} := support_bivUnitMonomial R (1, 0)

/-- Support of $Y$ over a nontrivial semiring. -/
@[simp, grind =] theorem support_bivY (R : Type*) [Semiring R] [Nontrivial R] :
    (bivY R).coeff.support = {(0, 1)} := support_bivUnitMonomial R (0, 1)

/-- The monic monomial $X^{p_1} Y^{p_2}$ packaged as a unit of $R[X^{\pm 1}, Y^{\pm 1}]$, with
inverse $X^{-p_1} Y^{-p_2}$. -/
@[expose] noncomputable def bivUnitMonomialUnits (R : Type*) [Semiring R] (p : ℤ × ℤ) :
    (BivariateLaurent R)ˣ where
  val := bivUnitMonomial R p
  inv := bivUnitMonomial R (-p)
  val_inv := bivUnitMonomial_mul_neg R p
  inv_val := bivUnitMonomial_neg_mul R p

/-- Underlying element of `bivUnitMonomialUnits`. -/
@[simp, grind =] theorem coe_bivUnitMonomialUnits (R : Type*) [Semiring R] (p : ℤ × ℤ) :
    (bivUnitMonomialUnits R p : BivariateLaurent R) = bivUnitMonomial R p := rfl

/-- Underlying element of the inverse of `bivUnitMonomialUnits`. -/
@[simp, grind =] theorem coe_inv_bivUnitMonomialUnits (R : Type*) [Semiring R] (p : ℤ × ℤ) :
    (↑(bivUnitMonomialUnits R p)⁻¹ : BivariateLaurent R) = bivUnitMonomial R (-p) := rfl

/-- Zero-exponent monic monomial unit is $1$. -/
@[simp, grind =] theorem bivUnitMonomialUnits_zero (R : Type*) [Semiring R] :
    bivUnitMonomialUnits R 0 = 1 := by ext; simp

/-- Homomorphism property of `bivUnitMonomialUnits` on sums. -/
@[simp, grind =] theorem bivUnitMonomialUnits_add (R : Type*) [Semiring R] (p q : ℤ × ℤ) :
    bivUnitMonomialUnits R (p + q) = bivUnitMonomialUnits R p * bivUnitMonomialUnits R q := by
  ext; simp

/-- Negation of exponents corresponds to inversion in `(BivariateLaurent R)ˣ`. -/
@[simp, grind =] theorem bivUnitMonomialUnits_neg (R : Type*) [Semiring R] (p : ℤ × ℤ) :
    bivUnitMonomialUnits R (-p) = (bivUnitMonomialUnits R p)⁻¹ := by ext; rfl

/-- Integer power of a monic monomial unit. -/
@[simp, grind =] theorem bivUnitMonomialUnits_zpow (R : Type*) [Semiring R] (p : ℤ × ℤ) (n : ℤ) :
    bivUnitMonomialUnits R p ^ n = bivUnitMonomialUnits R (n • p) := by
  let φ : Multiplicative (ℤ × ℤ) →* (BivariateLaurent R)ˣ :=
    { toFun := fun x ↦ bivUnitMonomialUnits R (Multiplicative.toAdd x)
      map_one' := bivUnitMonomialUnits_zero R
      map_mul' := fun _ _ ↦ bivUnitMonomialUnits_add R _ _ }
  simpa [φ] using (φ.map_zpow (Multiplicative.ofAdd p) n).symm

/-- Every monic monomial is a unit in $R[X^{\pm 1}, Y^{\pm 1}]$. -/
theorem isUnit_bivUnitMonomial (R : Type*) [Semiring R] (p : ℤ × ℤ) :
    IsUnit (bivUnitMonomial R p) := (bivUnitMonomialUnits R p).isUnit

/-- The first coordinate indeterminate $X$ is a unit. -/
theorem isUnit_bivX (R : Type*) [Semiring R] : IsUnit (bivX R) := isUnit_bivUnitMonomial R (1, 0)

/-- The second coordinate indeterminate $Y$ is a unit. -/
theorem isUnit_bivY (R : Type*) [Semiring R] : IsUnit (bivY R) := isUnit_bivUnitMonomial R (0, 1)

/-- Decomposition of any monic Laurent monomial $X^{p_1} Y^{p_2}$ into integer powers of the
coordinate units $X$ and $Y$. -/
theorem bivUnitMonomial_eq_bivX_zpow_mul_bivY_zpow (R : Type*) [Semiring R] (p : ℤ × ℤ) :
    bivUnitMonomial R p =
      ↑(bivUnitMonomialUnits R (1, 0) ^ p.1) * ↑(bivUnitMonomialUnits R (0, 1) ^ p.2) := by
  rw [bivUnitMonomialUnits_zpow, bivUnitMonomialUnits_zpow, coe_bivUnitMonomialUnits,
    coe_bivUnitMonomialUnits, bivUnitMonomial_mul]
  congr 1; ext <;> simp

/-- Coefficientwise ring homomorphism $R[X^{\pm 1}, Y^{\pm 1}] \to S[X^{\pm 1}, Y^{\pm 1}]$
induced by a ring homomorphism $\varphi : R \to S$. -/
@[expose] noncomputable def mapBivariateLaurent {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) : BivariateLaurent R →+* BivariateLaurent S :=
  AddMonoidAlgebra.mapRingHom (ℤ × ℤ) φ

/-- Unfolding lemma for `mapBivariateLaurent`. -/
theorem mapBivariateLaurent_def {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S) :
    mapBivariateLaurent φ = AddMonoidAlgebra.mapRingHom (ℤ × ℤ) φ := rfl

/-- Coefficientwise action of `mapBivariateLaurent`. -/
@[simp, grind =] theorem coeff_mapBivariateLaurent {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (f : BivariateLaurent R) (p : ℤ × ℤ) :
    (mapBivariateLaurent φ f).coeff p = φ (f.coeff p) :=
  AddMonoidAlgebra.coeff_mapRingHom φ f p

/-- Action of `mapBivariateLaurent` on a monomial. -/
@[simp, grind =] theorem mapBivariateLaurent_bivMonomial {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) (p : ℤ × ℤ) (a : R) :
    mapBivariateLaurent φ (bivMonomial R p a) = bivMonomial S p (φ a) :=
  AddMonoidAlgebra.mapRingHom_single φ p a

/-- Action of `mapBivariateLaurent` on a monic monomial. -/
@[simp, grind =] theorem mapBivariateLaurent_bivUnitMonomial {R S : Type*} [Semiring R]
    [Semiring S] (φ : R →+* S) (p : ℤ × ℤ) :
    mapBivariateLaurent φ (bivUnitMonomial R p) = bivUnitMonomial S p := by simp [bivUnitMonomial]

/-- `mapBivariateLaurent` maps $X$ to $X$. -/
@[simp, grind =] theorem mapBivariateLaurent_bivX {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) : mapBivariateLaurent φ (bivX R) = bivX S := by simp [bivX]

/-- `mapBivariateLaurent` maps $Y$ to $Y$. -/
@[simp, grind =] theorem mapBivariateLaurent_bivY {R S : Type*} [Semiring R] [Semiring S]
    (φ : R →+* S) : mapBivariateLaurent φ (bivY R) = bivY S := by simp [bivY]

/-- Functoriality of `mapBivariateLaurent` on the identity ring homomorphism. -/
@[simp] theorem mapBivariateLaurent_id (R : Type*) [Semiring R] :
    mapBivariateLaurent (RingHom.id R) = RingHom.id (BivariateLaurent R) :=
  AddMonoidAlgebra.mapRingHom_id

/-- Functoriality of `mapBivariateLaurent` under ring homomorphism composition. -/
@[simp] theorem mapBivariateLaurent_comp {R S T : Type*} [Semiring R] [Semiring S] [Semiring T]
    (ψ : S →+* T) (φ : R →+* S) :
    mapBivariateLaurent (ψ.comp φ) = (mapBivariateLaurent ψ).comp (mapBivariateLaurent φ) :=
  AddMonoidAlgebra.mapRingHom_comp ψ φ

/-- An injective ring homomorphism induces an injective map on bivariate Laurent polynomials. -/
theorem mapBivariateLaurent_injective {R S : Type*} [Semiring R] [Semiring S] {φ : R →+* S}
    (hφ : Function.Injective φ) : Function.Injective (mapBivariateLaurent φ) :=
  AddMonoidAlgebra.map_injective φ.toAddMonoidHom hφ

/-- Additive equivalence between $\mathbb{Z} \times \mathbb{Z}$ and $\mathrm{Fin}\ 2 \to \mathbb{Z}$
sending $(a, b) \mapsto ![a, b]$. -/
@[expose] def z2Fin2AddEquiv : (ℤ × ℤ) ≃+ (Fin 2 → ℤ) where
  toFun p := ![p.1, p.2]
  invFun m := (m 0, m 1)
  left_inv _ := rfl
  right_inv m := by ext i; fin_cases i <;> rfl
  map_add' _ _ := by ext i; fin_cases i <;> rfl

/-- Evaluation of `z2Fin2AddEquiv`. -/
@[simp, grind =] theorem z2Fin2AddEquiv_apply (p : ℤ × ℤ) : z2Fin2AddEquiv p = ![p.1, p.2] := rfl

/-- First coordinate of `z2Fin2AddEquiv p`. -/
@[simp, grind =] theorem z2Fin2AddEquiv_apply_zero (p : ℤ × ℤ) : z2Fin2AddEquiv p 0 = p.1 := rfl

/-- Second coordinate of `z2Fin2AddEquiv p`. -/
@[simp, grind =] theorem z2Fin2AddEquiv_apply_one (p : ℤ × ℤ) : z2Fin2AddEquiv p 1 = p.2 := rfl

/-- Evaluation of `z2Fin2AddEquiv.symm`. -/
@[simp, grind =] theorem z2Fin2AddEquiv_symm_apply (m : Fin 2 → ℤ) :
    z2Fin2AddEquiv.symm m = (m 0, m 1) := rfl

/-- Canonical ring isomorphism $\mathbb{Z}[X^{\pm 1}, Y^{\pm 1}] \simeq
\mathrm{LaurentPolynomialZ}\ 2$ induced by `z2Fin2AddEquiv`. -/
noncomputable def bivariateLaurentZEquiv : BivariateLaurent ℤ ≃+* LaurentPolynomialZ 2 :=
  AddMonoidAlgebra.mapDomainRingEquiv ℤ z2Fin2AddEquiv

/-- Action of `bivariateLaurentZEquiv` on an integer monomial. -/
@[simp, grind =] theorem bivariateLaurentZEquiv_bivMonomial (p : ℤ × ℤ) (c : ℤ) :
    bivariateLaurentZEquiv (bivMonomial ℤ p c) =
      LaurentPolynomialZ.monomialZ 2 (z2Fin2AddEquiv p) c := by
  simp [bivariateLaurentZEquiv, bivMonomial, LaurentPolynomialZ.monomialZ_def]

/-- Action of `bivariateLaurentZEquiv` on a monic monomial. -/
@[simp, grind =] theorem bivariateLaurentZEquiv_bivUnitMonomial (p : ℤ × ℤ) :
    bivariateLaurentZEquiv (bivUnitMonomial ℤ p) =
      LaurentPolynomialZ.uMonomial 2 (z2Fin2AddEquiv p) := by
  simp [bivUnitMonomial, LaurentPolynomialZ.uMonomial_def]

/-- Action of `bivariateLaurentZEquiv.symm` on `LaurentPolynomialZ.monomialZ`. -/
@[simp, grind =] theorem bivariateLaurentZEquiv_symm_monomialZ (m : Fin 2 → ℤ) (c : ℤ) :
    bivariateLaurentZEquiv.symm (LaurentPolynomialZ.monomialZ 2 m c) =
      bivMonomial ℤ (z2Fin2AddEquiv.symm m) c := by
  simp [bivariateLaurentZEquiv, bivMonomial, LaurentPolynomialZ.monomialZ_def]

/-- Action of `bivariateLaurentZEquiv.symm` on `LaurentPolynomialZ.uMonomial`. -/
@[simp, grind =] theorem bivariateLaurentZEquiv_symm_uMonomial (m : Fin 2 → ℤ) :
    bivariateLaurentZEquiv.symm (LaurentPolynomialZ.uMonomial 2 m) =
      bivUnitMonomial ℤ (z2Fin2AddEquiv.symm m) := by
  simp [bivUnitMonomial, LaurentPolynomialZ.uMonomial_def]

/-- Coefficient transport along `bivariateLaurentZEquiv`. -/
@[simp, grind =] theorem coeff_bivariateLaurentZEquiv (f : BivariateLaurent ℤ) (m : Fin 2 → ℤ) :
    (bivariateLaurentZEquiv f).coeff m = f.coeff (z2Fin2AddEquiv.symm m) := by
  simp [bivariateLaurentZEquiv]

/-- Coefficient transport along `bivariateLaurentZEquiv.symm`. -/
@[simp, grind =] theorem coeff_bivariateLaurentZEquiv_symm (f : LaurentPolynomialZ 2)
    (p : ℤ × ℤ) : (bivariateLaurentZEquiv.symm f).coeff p = f.coeff (z2Fin2AddEquiv p) := by
  simp [bivariateLaurentZEquiv]

/-! ### 2. Domain, Units, and Unique Factorization Structure -/

/-- The lattice $\mathbb{Z} \times \mathbb{Z}$ has the two-unique-sums property. -/
theorem twoUniqueSums_z2 : TwoUniqueSums (ℤ × ℤ) := inferInstance

/-- Over any commutative integral domain $R$, the bivariate Laurent polynomial ring
$R[X^{\pm 1}, Y^{\pm 1}]$ is an integral domain. -/
theorem isDomain_bivariateLaurent (R : Type*) [CommRing R] [IsDomain R] :
    IsDomain (BivariateLaurent R) := inferInstance

/-- A bivariate Laurent polynomial has singleton support if and only if it is a single nonzero
monomial. -/
theorem card_support_eq_one_iff_exists_bivMonomial {R : Type*} [Semiring R]
    {f : BivariateLaurent R} :
    f.coeff.support.card = 1 ↔ ∃ (p : ℤ × ℤ) (a : R), a ≠ 0 ∧ f = bivMonomial R p a := by
  constructor
  · intro hcard
    obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hcard
    refine ⟨p, f.coeff p, Finsupp.mem_support_iff.mp (hp ▸ Finset.mem_singleton_self p), ?_⟩
    ext q
    rw [coeff_bivMonomial]
    split_ifs with hpq
    · rw [hpq]
    · exact Finsupp.notMem_support_iff.mp (by rw [hp]; simp [Ne.symm hpq])
  · rintro ⟨p, a, ha, rfl⟩
    rw [support_bivMonomial_of_ne_zero p ha, Finset.card_singleton]

private theorem bivMonomial_factors_of_mul_eq_bivMonomial {R : Type*} [CommRing R] [IsDomain R]
    {f g : BivariateLaurent R} {p : ℤ × ℤ} {a : R} (ha : a ≠ 0)
    (hfg : f * g = bivMonomial R p a) :
    ∃ (p₁ p₂ : ℤ × ℤ) (a₁ a₂ : R), p₁ + p₂ = p ∧ a₁ * a₂ = a ∧
      f = bivMonomial R p₁ a₁ ∧ g = bivMonomial R p₂ a₂ := by
  classical
  have hpos : ∀ {h₁ h₂ : BivariateLaurent R},
      h₁ * h₂ = bivMonomial R p a → 0 < h₁.coeff.support.card := fun hh ↦
    Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr fun h0 ↦ ha (by
      have hc := congr_arg (fun q : BivariateLaurent R ↦ q.coeff p) hh
      simp [AddMonoidAlgebra.coeff_eq_zero.mp h0] at hc
      exact hc.symm))
  have hle : f.coeff.support.card * g.coeff.support.card ≤ 1 := by
    by_contra hlt
    push Not at hlt
    obtain ⟨q₁, hq₁, q₂, hq₂, hne, hu₁, hu₂⟩ := TwoUniqueSums.uniqueAdd_of_one_lt_card hlt
    have hmem : ∀ q ∈ f.coeff.support ×ˢ g.coeff.support,
        UniqueAdd f.coeff.support g.coeff.support q.1 q.2 → p = q.1 + q.2 := fun q hq hu ↦ by
      rw [Finset.mem_product] at hq
      have hc : (f * g).coeff (q.1 + q.2) ≠ 0 := by
        rw [AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp hq.1) (Finsupp.mem_support_iff.mp hq.2)
      rw [hfg, coeff_bivMonomial] at hc
      by_contra h'
      simp [h'] at hc
    rw [Finset.mem_product] at hq₂
    have heq := (hmem q₁ hq₁ hu₁).symm.trans (hmem q₂ (Finset.mem_product.mpr hq₂) hu₂)
    exact hne (Prod.ext (hu₁ hq₂.1 hq₂.2 heq.symm).1.symm (hu₁ hq₂.1 hq₂.2 heq.symm).2.symm)
  have hf1 : f.coeff.support.card = 1 := by nlinarith [hpos hfg, hpos (mul_comm f g ▸ hfg)]
  have hg1 : g.coeff.support.card = 1 := by nlinarith [hpos hfg, hpos (mul_comm f g ▸ hfg)]
  obtain ⟨p₁, a₁, _, rfl⟩ := card_support_eq_one_iff_exists_bivMonomial.mp hf1
  obtain ⟨p₂, a₂, _, rfl⟩ := card_support_eq_one_iff_exists_bivMonomial.mp hg1
  rw [bivMonomial_mul] at hfg
  have hc := congr_arg (fun q : BivariateLaurent R ↦ q.coeff p) hfg
  simp only [coeff_bivMonomial, ↓reduceIte] at hc
  have hpeq : p₁ + p₂ = p := by by_contra h'; simp [h'] at hc; exact ha hc.symm
  simp only [hpeq, ↓reduceIte] at hc
  exact ⟨p₁, p₂, a₁, a₂, hpeq, hc, rfl, rfl⟩

/-- Over an integral domain $R$, the units of $R[X^{\pm 1}, Y^{\pm 1}]$ are precisely the monomials
$u X^{p_1} Y^{p_2}$ with $p \in \mathbb{Z}^2$ and $u \in R^\times$. -/
theorem isUnit_bivariateLaurent_iff {R : Type*} [CommRing R] [IsDomain R]
    {f : BivariateLaurent R} :
    IsUnit f ↔ ∃ (p : ℤ × ℤ) (u : Rˣ), f = bivMonomial R p (u : R) := by
  constructor
  · rintro ⟨v, rfl⟩
    have hv_mul : (v : BivariateLaurent R) * ↑v⁻¹ = bivMonomial R 0 1 := by
      rw [Units.mul_inv, bivMonomial_zero_one]
    obtain ⟨p₁, _, a₁, a₂, _, ha, hv, _⟩ :=
      bivMonomial_factors_of_mul_eq_bivMonomial (one_ne_zero (α := R)) hv_mul
    exact ⟨p₁, Units.mkOfMulEqOne a₁ a₂ ha, hv⟩
  · rintro ⟨p, u, rfl⟩
    refine isUnit_iff_exists_inv.mpr ⟨bivMonomial R (-p) ((u⁻¹ : Rˣ) : R), ?_⟩
    rw [bivMonomial_mul, add_neg_cancel, Units.mul_inv, bivMonomial_zero_one]

/-- Over a field $K$, an element of $K[X^{\pm 1}, Y^{\pm 1}]$ is a unit if and only if its support
has cardinality $1$. -/
theorem isUnit_bivariateLaurent_iff_card_support_eq_one {K : Type*} [Field K]
    {f : BivariateLaurent K} :
    IsUnit f ↔ f.coeff.support.card = 1 := by
  rw [isUnit_bivariateLaurent_iff, card_support_eq_one_iff_exists_bivMonomial]
  exact ⟨fun ⟨p, u, hf⟩ ↦ ⟨p, u, u.ne_zero, hf⟩, fun ⟨p, a, ha, hf⟩ ↦ ⟨p, Units.mk0 a ha, hf⟩⟩

/-- If $R$ is a unique factorization domain, then $R[X^{\pm 1}, Y^{\pm 1}]$ is a unique
factorization monoid, obtained by two iterated polynomial localizations via
$R[X^{\pm 1}, Y^{\pm 1}] \simeq (R[Y^{\pm 1}])[X^{\pm 1}]$. -/
theorem bivariateLaurent_uniqueFactorizationMonoid {R : Type*} [CommRing R]
    [UniqueFactorizationMonoid R] : UniqueFactorizationMonoid (BivariateLaurent R) := by
  have h1 : UniqueFactorizationMonoid (LaurentPolynomial R) :=
    UniqueFactorizationMonoid.of_isLocalization
      (Submonoid.powers (Polynomial.X : Polynomial R)) (LaurentPolynomial R)
  have h2 : UniqueFactorizationMonoid (LaurentPolynomial (LaurentPolynomial R)) :=
    UniqueFactorizationMonoid.of_isLocalization
      (Submonoid.powers (Polynomial.X : Polynomial (LaurentPolynomial R)))
      (LaurentPolynomial (LaurentPolynomial R))
  exact (AddMonoidAlgebra.curryRingEquiv :
    BivariateLaurent R ≃+* LaurentPolynomial (LaurentPolynomial R)).symm.toMulEquiv
      |>.uniqueFactorizationMonoid h2

/-! ### 3. Discrete Support Geometry: Dot Product, Half-Planes, and Outer Edges -/

/-- Standard integer dot product on $\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def z2Dot (x v : ℤ × ℤ) : ℤ := x.1 * v.1 + x.2 * v.2

/-- Counterclockwise $90^\circ$ rotation $(u_1, u_2) \mapsto (-u_2, u_1)$ on
$\mathbb{Z} \times \mathbb{Z}$. -/
@[expose] def z2Perp (u : ℤ × ℤ) : ℤ × ℤ := (-u.2, u.1)

/-- Unfolding lemma for `z2Dot`. -/
theorem z2Dot_def (x v : ℤ × ℤ) : z2Dot x v = x.1 * v.1 + x.2 * v.2 := rfl

/-- Unfolding lemma for `z2Perp`. -/
theorem z2Perp_def (u : ℤ × ℤ) : z2Perp u = (-u.2, u.1) := rfl

/-- First coordinate of `z2Perp u`. -/
@[simp, grind =] theorem z2Perp_fst (u : ℤ × ℤ) : (z2Perp u).1 = -u.2 := rfl

/-- Second coordinate of `z2Perp u`. -/
@[simp, grind =] theorem z2Perp_snd (u : ℤ × ℤ) : (z2Perp u).2 = u.1 := rfl

/-- Symmetry of the integer dot product on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem z2Dot_comm (x v : ℤ × ℤ) : z2Dot x v = z2Dot v x := by simp [z2Dot, mul_comm]

/-- Left zero law for `z2Dot`. -/
@[simp, grind =] theorem z2Dot_zero_left (v : ℤ × ℤ) : z2Dot 0 v = 0 := by simp [z2Dot]

/-- Right zero law for `z2Dot`. -/
@[simp, grind =] theorem z2Dot_zero_right (x : ℤ × ℤ) : z2Dot x 0 = 0 := by simp [z2Dot]

/-- Left additivity of `z2Dot`. -/
@[simp, grind =] theorem z2Dot_add_left (x y v : ℤ × ℤ) :
    z2Dot (x + y) v = z2Dot x v + z2Dot y v := by simp [z2Dot]; ring

/-- Right additivity of `z2Dot`. -/
@[simp, grind =] theorem z2Dot_add_right (x u v : ℤ × ℤ) :
    z2Dot x (u + v) = z2Dot x u + z2Dot x v := by simp [z2Dot]; ring

/-- Left negation law for `z2Dot`. -/
@[simp, grind =] theorem z2Dot_neg_left (x v : ℤ × ℤ) : z2Dot (-x) v = -z2Dot x v := by
  simp [z2Dot]; ring

/-- Right negation law for `z2Dot`. -/
@[simp, grind =] theorem z2Dot_neg_right (x v : ℤ × ℤ) : z2Dot x (-v) = -z2Dot x v := by
  simp [z2Dot]; ring

/-- Left subtraction law for `z2Dot`. -/
@[simp, grind =] theorem z2Dot_sub_left (x y v : ℤ × ℤ) :
    z2Dot (x - y) v = z2Dot x v - z2Dot y v := by simp [z2Dot]; ring

/-- Right subtraction law for `z2Dot`. -/
@[simp, grind =] theorem z2Dot_sub_right (x u v : ℤ × ℤ) :
    z2Dot x (u - v) = z2Dot x u - z2Dot x v := by simp [z2Dot]; ring

/-- `z2Perp` maps $0$ to $0$. -/
@[simp, grind =] theorem z2Perp_zero : z2Perp 0 = 0 := rfl

/-- `z2Perp` commutes with negation. -/
@[simp, grind =] theorem z2Perp_neg (u : ℤ × ℤ) : z2Perp (-u) = -z2Perp u := by
  ext <;> simp [z2Perp]

/-- Applying `z2Perp` twice negates a vector. -/
@[simp, grind =] theorem z2Perp_z2Perp (u : ℤ × ℤ) : z2Perp (z2Perp u) = -u := by
  ext <;> simp [z2Perp]

/-- `z2Perp u` vanishes if and only if $u = 0$. -/
@[simp, grind =] theorem z2Perp_eq_zero_iff {u : ℤ × ℤ} : z2Perp u = 0 ↔ u = 0 := by
  constructor <;> intro h
  · ext
    · simpa [z2Perp] using congr_arg Prod.snd h
    · simpa [z2Perp] using congr_arg Prod.fst h
  · simp [h]

/-- Every vector $u \in \mathbb{Z}^2$ is orthogonal to `z2Perp u` on the right. -/
@[simp, grind =] theorem z2Dot_z2Perp_right (u : ℤ × ℤ) : z2Dot u (z2Perp u) = 0 := by
  simp [z2Dot, z2Perp]; ring

/-- Every vector $u \in \mathbb{Z}^2$ is orthogonal to `z2Perp u` on the left. -/
@[simp, grind =] theorem z2Dot_z2Perp_left (u : ℤ × ℤ) : z2Dot (z2Perp u) u = 0 := by
  simp [z2Dot, z2Perp]; ring

/-- For any nonzero $v \in \mathbb{Z}^2$, a point $x \in \mathbb{Z}^2$ is uniquely determined by
its inner products with $v$ and $v^\perp$. -/
theorem eq_of_z2Dot_eq_of_z2Dot_z2Perp_eq {v x y : ℤ × ℤ} (hv : v ≠ 0)
    (h1 : z2Dot x v = z2Dot y v) (h2 : z2Dot x (z2Perp v) = z2Dot y (z2Perp v)) :
    x = y := by
  have hv_pos : 0 < v.1 ^ 2 + v.2 ^ 2 := by
    by_cases hv1 : v.1 = 0
    · have hv2 : v.2 ≠ 0 := fun hv2 ↦ hv (Prod.ext hv1 hv2)
      nlinarith [sq_pos_of_ne_zero hv2]
    · nlinarith [sq_pos_of_ne_zero hv1, sq_nonneg v.2]
  simp only [z2Dot, z2Perp] at h1 h2
  have hx1 : (v.1 ^ 2 + v.2 ^ 2) * (x.1 - y.1) = 0 := by linear_combination v.1 * h1 - v.2 * h2
  have hx2 : (v.1 ^ 2 + v.2 ^ 2) * (x.2 - y.2) = 0 := by linear_combination v.2 * h1 + v.1 * h2
  ext <;> nlinarith

/-- Closed discrete half-plane $\{x \in \mathbb{Z}^2 \mid \langle x, v \rangle \ge 0\}$. -/
@[expose] def closedHalfPlaneZ2 (v : ℤ × ℤ) : Set (ℤ × ℤ) := {x | 0 ≤ z2Dot x v}

/-- Open discrete half-plane $\{x \in \mathbb{Z}^2 \mid \langle x, v \rangle > 0\}$. -/
@[expose] def openHalfPlaneZ2 (v : ℤ × ℤ) : Set (ℤ × ℤ) := {x | 0 < z2Dot x v}

/-- Boundary line $\{x \in \mathbb{Z}^2 \mid \langle x, v \rangle = 0\}$ of `closedHalfPlaneZ2 v`.
-/
@[expose] def halfPlaneBoundaryZ2 (v : ℤ × ℤ) : Set (ℤ × ℤ) :=
  closedHalfPlaneZ2 v \ openHalfPlaneZ2 v

/-- Decidability of membership in `closedHalfPlaneZ2 v`. -/
instance instDecidablePredMemClosedHalfPlaneZ2 (v : ℤ × ℤ) :
    DecidablePred (· ∈ closedHalfPlaneZ2 v) :=
  fun x ↦ inferInstanceAs (Decidable (0 ≤ z2Dot x v))

/-- Decidability of membership in `openHalfPlaneZ2 v`. -/
instance instDecidablePredMemOpenHalfPlaneZ2 (v : ℤ × ℤ) :
    DecidablePred (· ∈ openHalfPlaneZ2 v) :=
  fun x ↦ inferInstanceAs (Decidable (0 < z2Dot x v))

/-- Decidability of membership in `halfPlaneBoundaryZ2 v`. -/
instance instDecidablePredMemHalfPlaneBoundaryZ2 (v : ℤ × ℤ) :
    DecidablePred (· ∈ halfPlaneBoundaryZ2 v) :=
  fun x ↦ inferInstanceAs (Decidable (0 ≤ z2Dot x v ∧ ¬ 0 < z2Dot x v))

/-- Membership characterization for `closedHalfPlaneZ2`. -/
@[simp, grind =] theorem mem_closedHalfPlaneZ2_iff {v x : ℤ × ℤ} :
    x ∈ closedHalfPlaneZ2 v ↔ 0 ≤ z2Dot x v := Iff.rfl

/-- Membership characterization for `openHalfPlaneZ2`. -/
@[simp, grind =] theorem mem_openHalfPlaneZ2_iff {v x : ℤ × ℤ} :
    x ∈ openHalfPlaneZ2 v ↔ 0 < z2Dot x v := Iff.rfl

/-- Membership in `halfPlaneBoundaryZ2 v` is equivalent to orthogonality $\langle x, v \rangle = 0$.
-/
@[simp, grind =] theorem mem_halfPlaneBoundaryZ2_iff {v x : ℤ × ℤ} :
    x ∈ halfPlaneBoundaryZ2 v ↔ z2Dot x v = 0 := by
  simp only [halfPlaneBoundaryZ2, Set.mem_sdiff, mem_closedHalfPlaneZ2_iff, mem_openHalfPlaneZ2_iff]
  omega

/-- A finite subset $D \subseteq \mathbb{Z}^2$ has an outer edge perpendicular to $v \ne 0$ if $D$
is contained in a translate $x + H_v$ ($x \in D$) whose boundary line $x + \partial H_v$ contains at
least two points of $D$. -/
@[expose] def HasOuterEdgePerp (v : ℤ × ℤ) (D : Finset (ℤ × ℤ)) : Prop :=
  v ≠ 0 ∧ ∃ x ∈ D, (∀ y ∈ D, y - x ∈ closedHalfPlaneZ2 v) ∧
    2 ≤ (D.filter fun y ↦ y - x ∈ halfPlaneBoundaryZ2 v).card

/-- Unfolding lemma for `HasOuterEdgePerp`. -/
theorem hasOuterEdgePerp_def (v : ℤ × ℤ) (D : Finset (ℤ × ℤ)) :
    HasOuterEdgePerp v D = (v ≠ 0 ∧ ∃ x ∈ D, (∀ y ∈ D, y - x ∈ closedHalfPlaneZ2 v) ∧
      2 ≤ (D.filter fun y ↦ y - x ∈ halfPlaneBoundaryZ2 v).card) := rfl

/-- The normal vector of an outer edge is nonzero. -/
theorem HasOuterEdgePerp.ne_zero {v : ℤ × ℤ} {D : Finset (ℤ × ℤ)} (h : HasOuterEdgePerp v D) :
    v ≠ 0 := h.1

/-- Any finite set with an outer edge has at least two elements. -/
theorem HasOuterEdgePerp.two_le_card {v : ℤ × ℤ} {D : Finset (ℤ × ℤ)}
    (h : HasOuterEdgePerp v D) : 2 ≤ D.card := by
  rcases h with ⟨_, _, _, _, hcard⟩
  exact hcard.trans (Finset.card_filter_le _ _)

/-- Auxiliary extremal-point lemma for products in $R[X^{\pm 1}, Y^{\pm 1}]$: minimizing
$\langle \cdot, v \rangle$ on the supports of $g \ne 0$ and $h \ne 0$ and then minimizing/maximizing
$\langle \cdot, v^\perp \rangle$ along those boundary faces produces uniquely decomposable sums in
$\mathrm{supp}(g h)$ attaining the minimum of $\langle \cdot, v \rangle$ on $\mathrm{supp}(g h)$. -/
private theorem exists_min_boundary_extremals_mul {R : Type*} [CommRing R] [IsDomain R]
    {v : ℤ × ℤ} (hv : v ≠ 0) {g h : BivariateLaurent R} (hg : g ≠ 0) (hh : h ≠ 0) :
    let Dg := g.coeff.support
    let Dh := h.coeff.support
    let mg := (Dg.image fun y ↦ z2Dot y v).min'
      ((Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hg)).image _)
    let mh := (Dh.image fun y ↦ z2Dot y v).min'
      ((Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hh)).image _)
    (∀ z ∈ (g * h).coeff.support, mg + mh ≤ z2Dot z v) ∧
    ∃ a_min ∈ Dg.filter (fun y ↦ z2Dot y v = mg),
    ∃ a_max ∈ Dg.filter (fun y ↦ z2Dot y v = mg),
    ∃ b_min ∈ Dh.filter (fun y ↦ z2Dot y v = mh),
    ∃ b_max ∈ Dh.filter (fun y ↦ z2Dot y v = mh),
      (∀ a ∈ Dg.filter (fun y ↦ z2Dot y v = mg),
        z2Dot a_min (z2Perp v) ≤ z2Dot a (z2Perp v) ∧
        z2Dot a (z2Perp v) ≤ z2Dot a_max (z2Perp v)) ∧
      (∀ b ∈ Dh.filter (fun y ↦ z2Dot y v = mh),
        z2Dot b_min (z2Perp v) ≤ z2Dot b (z2Perp v) ∧
        z2Dot b (z2Perp v) ≤ z2Dot b_max (z2Perp v)) ∧
      a_min + b_min ∈ (g * h).coeff.support ∧
      a_max + b_max ∈ (g * h).coeff.support := by
  classical
  dsimp only
  set Dg := g.coeff.support
  set Dh := h.coeff.support
  have hDg : Dg.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hg)
  have hDh : Dh.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hh)
  let fv : ℤ × ℤ → ℤ := fun y ↦ z2Dot y v
  set mg := (Dg.image fv).min' (hDg.image fv)
  set mh := (Dh.image fv).min' (hDh.image fv)
  have hmg_le : ∀ a ∈ Dg, mg ≤ z2Dot a v := fun a ha ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem fv ha)
  have hmh_le : ∀ b ∈ Dh, mh ≤ z2Dot b v := fun b hb ↦
    Finset.min'_le _ _ (Finset.mem_image_of_mem fv hb)
  have hmul_le : ∀ z ∈ (g * h).coeff.support, mg + mh ≤ z2Dot z v := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset g h hz)
    rw [z2Dot_add_left]
    exact add_le_add (hmg_le a ha) (hmh_le b hb)
  set Bg := Dg.filter fun y ↦ z2Dot y v = mg
  set Bh := Dh.filter fun y ↦ z2Dot y v = mh
  have hBg : Bg.Nonempty := by
    obtain ⟨a, ha, hval⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hDg.image fv))
    exact ⟨a, Finset.mem_filter.mpr ⟨ha, hval⟩⟩
  have hBh : Bh.Nonempty := by
    obtain ⟨b, hb, hval⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hDh.image fv))
    exact ⟨b, Finset.mem_filter.mpr ⟨hb, hval⟩⟩
  let ℓ : ℤ × ℤ → ℤ := fun y ↦ z2Dot y (z2Perp v)
  obtain ⟨a_min, ha_min, hℓ_amin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hBg.image ℓ))
  obtain ⟨a_max, ha_max, hℓ_amax⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hBg.image ℓ))
  obtain ⟨b_min, hb_min, hℓ_bmin⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hBh.image ℓ))
  obtain ⟨b_max, hb_max, hℓ_bmax⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hBh.image ℓ))
  have ha_bounds : ∀ a ∈ Bg, ℓ a_min ≤ ℓ a ∧ ℓ a ≤ ℓ a_max := fun a ha ↦
    ⟨hℓ_amin ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem ℓ ha),
     hℓ_amax ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem ℓ ha)⟩
  have hb_bounds : ∀ b ∈ Bh, ℓ b_min ≤ ℓ b ∧ ℓ b ≤ ℓ b_max := fun b hb ↦
    ⟨hℓ_bmin ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem ℓ hb),
     hℓ_bmax ▸ Finset.le_max' _ _ (Finset.mem_image_of_mem ℓ hb)⟩
  have hu_min : UniqueAdd Dg Dh a_min b_min := by
    intro a b ha hb hab
    have ha' := Finset.mem_filter.mp ha_min
    have hb' := Finset.mem_filter.mp hb_min
    have hv_sum : z2Dot a v + z2Dot b v = mg + mh := by
      rw [← z2Dot_add_left, hab, z2Dot_add_left, ha'.2, hb'.2]
    have ha_mg : z2Dot a v = mg := by linarith [hmg_le a ha, hmh_le b hb]
    have hb_mh : z2Dot b v = mh := by linarith [hmg_le a ha, hmh_le b hb]
    have haB : a ∈ Bg := Finset.mem_filter.mpr ⟨ha, ha_mg⟩
    have hbB : b ∈ Bh := Finset.mem_filter.mpr ⟨hb, hb_mh⟩
    have hℓ_sum : ℓ a + ℓ b = ℓ a_min + ℓ b_min := by simp only [ℓ, ← z2Dot_add_left, hab]
    have hℓa : ℓ a = ℓ a_min := by linarith [(ha_bounds a haB).1, (hb_bounds b hbB).1]
    have hℓb : ℓ b = ℓ b_min := by linarith [(ha_bounds a haB).1, (hb_bounds b hbB).1]
    exact ⟨eq_of_z2Dot_eq_of_z2Dot_z2Perp_eq hv (ha_mg.trans ha'.2.symm) hℓa,
      eq_of_z2Dot_eq_of_z2Dot_z2Perp_eq hv (hb_mh.trans hb'.2.symm) hℓb⟩
  have hu_max : UniqueAdd Dg Dh a_max b_max := by
    intro a b ha hb hab
    have ha' := Finset.mem_filter.mp ha_max
    have hb' := Finset.mem_filter.mp hb_max
    have hv_sum : z2Dot a v + z2Dot b v = mg + mh := by
      rw [← z2Dot_add_left, hab, z2Dot_add_left, ha'.2, hb'.2]
    have ha_mg : z2Dot a v = mg := by linarith [hmg_le a ha, hmh_le b hb]
    have hb_mh : z2Dot b v = mh := by linarith [hmg_le a ha, hmh_le b hb]
    have haB : a ∈ Bg := Finset.mem_filter.mpr ⟨ha, ha_mg⟩
    have hbB : b ∈ Bh := Finset.mem_filter.mpr ⟨hb, hb_mh⟩
    have hℓ_sum : ℓ a + ℓ b = ℓ a_max + ℓ b_max := by simp only [ℓ, ← z2Dot_add_left, hab]
    have hℓa : ℓ a = ℓ a_max := by linarith [(ha_bounds a haB).2, (hb_bounds b hbB).2]
    have hℓb : ℓ b = ℓ b_max := by linarith [(ha_bounds a haB).2, (hb_bounds b hbB).2]
    exact ⟨eq_of_z2Dot_eq_of_z2Dot_z2Perp_eq hv (ha_mg.trans ha'.2.symm) hℓa,
      eq_of_z2Dot_eq_of_z2Dot_z2Perp_eq hv (hb_mh.trans hb'.2.symm) hℓb⟩
  have hmem_min : a_min + b_min ∈ (g * h).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu_min]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp ha_min).1)
      (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hb_min).1)
  have hmem_max : a_max + b_max ∈ (g * h).coeff.support := by
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu_max]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp ha_max).1)
      (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hb_max).1)
  exact ⟨hmul_le, a_min, ha_min, a_max, ha_max, b_min, hb_min, b_max, hb_max,
    ha_bounds, hb_bounds, hmem_min, hmem_max⟩

/-- Persistence of outer support edges under multiplication in $R[X^{\pm 1}, Y^{\pm 1}]$ over an
integral domain: if $g, h \ne 0$ and $\mathrm{supp}(g)$ has an outer edge perpendicular to $v$,
then $\mathrm{supp}(g h)$ also has an outer edge perpendicular to $v$. -/
theorem HasOuterEdgePerp.mul_support {R : Type*} [CommRing R] [IsDomain R] {v : ℤ × ℤ}
    {g h : BivariateLaurent R} (hg : g ≠ 0) (hh : h ≠ 0)
    (houter : HasOuterEdgePerp v g.coeff.support) :
    HasOuterEdgePerp v (g * h).coeff.support := by
  rcases houter with ⟨hv, x₀, hx₀, hx₀_closed, hx₀_card⟩
  obtain ⟨hmul_le, a_min, ha_min, a_max, ha_max, b_min, hb_min, b_max, hb_max,
    ha_bounds, hb_bounds, hmem_min, hmem_max⟩ :=
    exists_min_boundary_extremals_mul hv hg hh
  set Dg := g.coeff.support
  have hDg : Dg.Nonempty := ⟨x₀, hx₀⟩
  let fv : ℤ × ℤ → ℤ := fun y ↦ z2Dot y v
  set mg := (Dg.image fv).min' (hDg.image fv)
  have hx₀_mg : z2Dot x₀ v = mg := by
    apply le_antisymm
    · refine Finset.le_min' _ _ _ fun k hk ↦ ?_
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hk
      have hy0 := mem_closedHalfPlaneZ2_iff.mp (hx₀_closed y hy)
      rw [z2Dot_sub_left] at hy0
      dsimp only [fv]
      omega
    · exact Finset.min'_le _ _ (Finset.mem_image_of_mem fv hx₀)
  have hfilter_eq :
      (Dg.filter fun y ↦ y - x₀ ∈ halfPlaneBoundaryZ2 v) =
        Dg.filter fun y ↦ z2Dot y v = mg := by
    ext y
    simp only [Finset.mem_filter, mem_halfPlaneBoundaryZ2_iff, z2Dot_sub_left]
    exact ⟨fun ⟨hy, _h⟩ ↦ ⟨hy, by omega⟩, fun ⟨hy, _h⟩ ↦ ⟨hy, by omega⟩⟩
  rw [hfilter_eq] at hx₀_card
  have hcard_gt : 1 < (Dg.filter fun y ↦ z2Dot y v = mg).card := by omega
  obtain ⟨y₁, hy₁, y₂, hy₂, hy_ne⟩ := Finset.one_lt_card.mp hcard_gt
  have hℓ_lt : z2Dot a_min (z2Perp v) < z2Dot a_max (z2Perp v) := by
    by_contra hge
    push Not at hge
    have h1 := ha_bounds y₁ hy₁
    have h2 := ha_bounds y₂ hy₂
    have hℓ_eq : z2Dot y₁ (z2Perp v) = z2Dot y₂ (z2Perp v) := by omega
    have hv_eq : z2Dot y₁ v = z2Dot y₂ v :=
      (Finset.mem_filter.mp hy₁).2.trans (Finset.mem_filter.mp hy₂).2.symm
    exact hy_ne (eq_of_z2Dot_eq_of_z2Dot_z2Perp_eq hv hv_eq hℓ_eq)
  have hb_le : z2Dot b_min (z2Perp v) ≤ z2Dot b_max (z2Perp v) := (hb_bounds b_max hb_max).1
  have hsum_ne : a_min + b_min ≠ a_max + b_max := by
    intro heq
    have hℓ_sum := congr_arg (fun z ↦ z2Dot z (z2Perp v)) heq
    simp only [z2Dot_add_left] at hℓ_sum
    omega
  refine ⟨hv, a_min + b_min, hmem_min, ?_, ?_⟩
  · intro z hz
    rw [mem_closedHalfPlaneZ2_iff, z2Dot_sub_left, z2Dot_add_left,
      (Finset.mem_filter.mp ha_min).2, (Finset.mem_filter.mp hb_min).2]
    linarith [hmul_le z hz]
  · refine Finset.one_lt_card.mpr ⟨a_min + b_min, ?_, a_max + b_max, ?_, hsum_ne⟩
    · simp [hmem_min]
    · rw [Finset.mem_filter]
      refine ⟨hmem_max, ?_⟩
      rw [mem_halfPlaneBoundaryZ2_iff, z2Dot_sub_left, z2Dot_add_left, z2Dot_add_left,
        (Finset.mem_filter.mp ha_max).2, (Finset.mem_filter.mp hb_max).2,
        (Finset.mem_filter.mp ha_min).2, (Finset.mem_filter.mp hb_min).2, sub_self]

/-! ### 4. Line Polynomials, Divisors, Products, and Proper-Polynomial Clearing -/

/-- A bivariate Laurent polynomial $f \in R[X^{\pm 1}, Y^{\pm 1}]$ is a line polynomial in direction
$u \in \mathbb{Z}^2$ if $u \ne 0$, $\#\mathrm{supp}(f) \ge 2$, and $\mathrm{supp}(f)$ lies on a
rational line $n + \mathbb{Q} u$ for some $n \in \mathbb{Z}^2$. -/
@[expose] def IsLinePolynomialInDir {R : Type*} [Semiring R] (u : ℤ × ℤ)
    (f : BivariateLaurent R) : Prop :=
  u ≠ 0 ∧ 2 ≤ f.coeff.support.card ∧
    ∃ n : ℤ × ℤ, ∀ x ∈ f.coeff.support,
      ∃ r : ℚ, (x.1 : ℚ) = n.1 + r * u.1 ∧ (x.2 : ℚ) = n.2 + r * u.2

/-- Unfolding lemma for `IsLinePolynomialInDir`. -/
theorem isLinePolynomialInDir_def {R : Type*} [Semiring R] (u : ℤ × ℤ) (f : BivariateLaurent R) :
    IsLinePolynomialInDir u f =
      (u ≠ 0 ∧ 2 ≤ f.coeff.support.card ∧
        ∃ n : ℤ × ℤ, ∀ x ∈ f.coeff.support,
          ∃ r : ℚ, (x.1 : ℚ) = n.1 + r * u.1 ∧ (x.2 : ℚ) = n.2 + r * u.2) := rfl

/-- Integer cross-product characterization of `IsLinePolynomialInDir`: rational collinearity along
$u \ne 0$ is equivalent to $\langle x - n, u^\perp \rangle = 0$ on $\mathrm{supp}(f)$. -/
theorem isLinePolynomialInDir_iff_z2Dot_z2Perp {R : Type*} [Semiring R] {u : ℤ × ℤ}
    {f : BivariateLaurent R} :
    IsLinePolynomialInDir u f ↔
      u ≠ 0 ∧ 2 ≤ f.coeff.support.card ∧
        ∃ n : ℤ × ℤ, ∀ x ∈ f.coeff.support, z2Dot (x - n) (z2Perp u) = 0 := by
  refine and_congr_right fun hu ↦ and_congr_right fun _ ↦ exists_congr fun n ↦
    forall₂_congr fun x _ ↦ ?_
  constructor
  · rintro ⟨r, hr1, hr2⟩
    have hq : ((z2Dot (x - n) (z2Perp u) : ℤ) : ℚ) = 0 := by
      simp only [z2Dot, z2Perp, Prod.fst_sub, Prod.snd_sub, Int.cast_add, Int.cast_mul,
        Int.cast_sub, Int.cast_neg]
      linear_combination -u.2 * hr1 + u.1 * hr2
    exact Int.cast_eq_zero.mp hq
  · intro hdot
    simp only [z2Dot, z2Perp, Prod.fst_sub, Prod.snd_sub] at hdot
    by_cases hu1 : u.1 = 0
    · have hu2 : u.2 ≠ 0 := fun hu2 ↦ hu (Prod.ext hu1 hu2)
      have hmul : (x.1 - n.1) * u.2 = 0 := by linear_combination -hdot + (x.2 - n.2) * hu1
      have hx1 : x.1 = n.1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hu2)
      have hu2q : (u.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu2
      refine ⟨((x.2 : ℚ) - n.2) / u.2, by simp [hu1, hx1], ?_⟩
      field_simp [hu2q]; ring
    · have hu1q : (u.1 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hu1
      have hdotq : ((x.1 : ℚ) - n.1) * (-u.2) + ((x.2 : ℚ) - n.2) * u.1 = 0 := by
        exact_mod_cast hdot
      refine ⟨((x.1 : ℚ) - n.1) / u.1, by field_simp [hu1q]; ring, ?_⟩
      apply mul_right_cancel₀ hu1q
      calc (x.2 : ℚ) * u.1
          = n.2 * u.1 + ((x.1 : ℚ) - n.1) * u.2 := by linarith
        _ = (n.2 + ((x.1 : ℚ) - n.1) / u.1 * u.2) * u.1 := by field_simp [hu1q]

/-- Pairwise constant inner-product characterization of `IsLinePolynomialInDir`. -/
theorem isLinePolynomialInDir_iff_forall_z2Dot_z2Perp_eq {R : Type*} [Semiring R] {u : ℤ × ℤ}
    {f : BivariateLaurent R} :
    IsLinePolynomialInDir u f ↔
      u ≠ 0 ∧ 2 ≤ f.coeff.support.card ∧
        ∀ x ∈ f.coeff.support, ∀ y ∈ f.coeff.support,
          z2Dot x (z2Perp u) = z2Dot y (z2Perp u) := by
  rw [isLinePolynomialInDir_iff_z2Dot_z2Perp]
  refine and_congr_right fun _ ↦ and_congr_right fun hcard ↦ ?_
  constructor
  · rintro ⟨n, hn⟩ x hx y hy
    have hx' := hn x hx
    have hy' := hn y hy
    rw [z2Dot_sub_left] at hx' hy'
    omega
  · intro hall
    obtain ⟨n, hn⟩ := Finset.card_pos.mp (by omega : 0 < f.coeff.support.card)
    exact ⟨n, fun x hx ↦ by rw [z2Dot_sub_left, hall x hx n hn, sub_self]⟩

/-- A bivariate Laurent polynomial is a line polynomial if it is a line polynomial in some nonzero
direction $u \in \mathbb{Z}^2$. -/
@[expose] def IsLinePolynomial {R : Type*} [Semiring R] (f : BivariateLaurent R) : Prop :=
  ∃ u : ℤ × ℤ, IsLinePolynomialInDir u f

/-- Unfolding lemma for `IsLinePolynomial`. -/
theorem isLinePolynomial_def {R : Type*} [Semiring R] (f : BivariateLaurent R) :
    IsLinePolynomial f = ∃ u : ℤ × ℤ, IsLinePolynomialInDir u f := rfl

/-- Every line polynomial in direction $u$ is a line polynomial. -/
theorem IsLinePolynomialInDir.isLinePolynomial {R : Type*} [Semiring R] {u : ℤ × ℤ}
    {f : BivariateLaurent R} (h : IsLinePolynomialInDir u f) : IsLinePolynomial f := ⟨u, h⟩

/-- Every line polynomial in direction $u$ is nonzero. -/
theorem IsLinePolynomialInDir.ne_zero {R : Type*} [Semiring R] {u : ℤ × ℤ}
    {f : BivariateLaurent R} (h : IsLinePolynomialInDir u f) : f ≠ 0 := by
  intro hf
  have hcard := h.2.1
  rw [hf, AddMonoidAlgebra.coeff_zero, Finsupp.support_zero, Finset.card_empty] at hcard
  omega

/-- Every line polynomial is nonzero. -/
theorem IsLinePolynomial.ne_zero {R : Type*} [Semiring R] {f : BivariateLaurent R}
    (h : IsLinePolynomial f) : f ≠ 0 := by rcases h with ⟨_, hu⟩; exact hu.ne_zero

/-- Over any nontrivial ring $R$, the binomial $X^{v_1} Y^{v_2} - 1$ for $v \ne 0$ is a line
polynomial in direction $v$. -/
theorem isLinePolynomialInDir_bivUnitMonomial_sub_one {R : Type*} [Ring R] [Nontrivial R]
    {v : ℤ × ℤ} (hv : v ≠ 0) :
    IsLinePolynomialInDir v (bivUnitMonomial R v - 1) := by
  classical
  rw [isLinePolynomialInDir_iff_z2Dot_z2Perp]
  have hsupp : (bivUnitMonomial R v - 1).coeff.support = {v, 0} := by
    rw [← bivUnitMonomial_zero R]
    ext x
    simp only [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
      coeff_bivUnitMonomial, Finset.mem_insert, Finset.mem_singleton]
    by_cases hxv : x = v
    · subst hxv; simp [hv.symm]
    · by_cases hx0 : x = 0
      · subst hx0; simp [hv]
      · simp [hxv, hx0, Ne.symm hxv, Ne.symm hx0]
  refine ⟨hv, by rw [hsupp, Finset.card_pair hv], 0, fun x hx ↦ ?_⟩
  rw [hsupp, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl <;> simp

/-- Any two directions witnessing `IsLinePolynomialInDir` for the same polynomial $f$ are parallel
in $\mathbb{Z}^2$. -/
theorem IsLinePolynomialInDir.parallel_of_isLinePolynomialInDir {R : Type*} [Semiring R]
    {u₁ u₂ : ℤ × ℤ} {f : BivariateLaurent R} (h₁ : IsLinePolynomialInDir u₁ f)
    (h₂ : IsLinePolynomialInDir u₂ f) :
    u₁.1 * u₂.2 = u₁.2 * u₂.1 := by
  rw [isLinePolynomialInDir_iff_forall_z2Dot_z2Perp_eq] at h₁ h₂
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < f.coeff.support.card)
  have hd1 : z2Dot (x - y) (z2Perp u₁) = 0 := by rw [z2Dot_sub_left, h₁.2.2 x hx y hy, sub_self]
  have hd2 : z2Dot (x - y) (z2Perp u₂) = 0 := by rw [z2Dot_sub_left, h₂.2.2 x hx y hy, sub_self]
  simp only [z2Dot, z2Perp, Prod.fst_sub, Prod.snd_sub] at hd1 hd2
  by_cases hfst : x.1 = y.1
  · have hsnd : x.2 - y.2 ≠ 0 := fun h0 ↦ hxy (Prod.ext hfst (sub_eq_zero.mp h0))
    have hcomb : (x.2 - y.2) * (u₁.1 * u₂.2 - u₁.2 * u₂.1) = 0 := by
      linear_combination u₂.2 * hd1 - u₁.2 * hd2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hsnd)
  · have hfst' : x.1 - y.1 ≠ 0 := sub_ne_zero.mpr hfst
    have hcomb : (x.1 - y.1) * (u₁.1 * u₂.2 - u₁.2 * u₂.1) = 0 := by
      linear_combination u₂.1 * hd1 - u₁.1 * hd2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_left hfst')

/-- Invariance of `IsLinePolynomialInDir` under replacing $u$ by any nonzero parallel vector
$v \in \mathbb{Z}^2$. -/
theorem IsLinePolynomialInDir.of_parallel {R : Type*} [Semiring R] {u v : ℤ × ℤ}
    {f : BivariateLaurent R} (hv : v ≠ 0) (hpar : u.1 * v.2 = u.2 * v.1)
    (hu : IsLinePolynomialInDir u f) :
    IsLinePolynomialInDir v f := by
  rw [isLinePolynomialInDir_iff_z2Dot_z2Perp] at hu ⊢
  rcases hu with ⟨hu0, hcard, n, hn⟩
  refine ⟨hv, hcard, n, fun x hx ↦ ?_⟩
  have hdot := hn x hx
  simp only [z2Dot, z2Perp, Prod.fst_sub, Prod.snd_sub] at hdot ⊢
  by_cases hu1 : u.1 = 0
  · have hu2 : u.2 ≠ 0 := fun hu2 ↦ hu0 (Prod.ext hu1 hu2)
    have hcomb : u.2 * ((x.1 - n.1) * (-v.2) + (x.2 - n.2) * v.1) = 0 := by
      linear_combination v.2 * hdot - (x.2 - n.2) * hpar
    exact (mul_eq_zero.mp hcomb).resolve_left hu2
  · have hcomb : u.1 * ((x.1 - n.1) * (-v.2) + (x.2 - n.2) * v.1) = 0 := by
      linear_combination v.1 * hdot - (x.1 - n.1) * hpar
    exact (mul_eq_zero.mp hcomb).resolve_left hu1

/-- Every line polynomial in direction $u$ has an outer support edge perpendicular to every nonzero
vector $v$ orthogonal to $u$. -/
theorem IsLinePolynomialInDir.hasOuterEdgePerp_support {R : Type*} [Semiring R] {u v : ℤ × ℤ}
    {f : BivariateLaurent R} (hf : IsLinePolynomialInDir u f) (hv : v ≠ 0) (huv : z2Dot u v = 0) :
    HasOuterEdgePerp v f.coeff.support := by
  have hpar : u.1 * (z2Perp v).2 = u.2 * (z2Perp v).1 := by
    simp only [z2Dot, z2Perp] at huv ⊢; linarith
  have hf_perp : IsLinePolynomialInDir (z2Perp v) f :=
    hf.of_parallel (z2Perp_eq_zero_iff.not.mpr hv) hpar
  rw [isLinePolynomialInDir_iff_forall_z2Dot_z2Perp_eq] at hf_perp
  rcases hf_perp with ⟨_, hcard, hall⟩
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < f.coeff.support.card)
  have hzero : ∀ y ∈ f.coeff.support, z2Dot (y - x) v = 0 := by
    intro y hy
    have hyeq := hall y hy x hx
    simp only [z2Perp_z2Perp, z2Dot_neg_right, neg_inj] at hyeq
    rw [z2Dot_sub_left, hyeq, sub_self]
  refine ⟨hv, x, hx, fun y hy ↦ by rw [mem_closedHalfPlaneZ2_iff, hzero y hy], ?_⟩
  have hfilt : (f.coeff.support.filter fun y ↦ y - x ∈ halfPlaneBoundaryZ2 v) =
      f.coeff.support :=
    Finset.filter_eq_self.mpr fun y hy ↦ mem_halfPlaneBoundaryZ2_iff.mpr (hzero y hy)
  rw [hfilt]; exact hcard

/-- If a line polynomial $g$ in direction $u$ divides a nonzero polynomial $f$ over an integral
domain, then $\mathrm{supp}(f)$ has outer edges perpendicular to both $v$ and $-v$ for every nonzero
vector $v$ orthogonal to $u$. -/
theorem IsLinePolynomialInDir.hasOuterEdgePerp_of_dvd {R : Type*} [CommRing R] [IsDomain R]
    {u v : ℤ × ℤ} {f g : BivariateLaurent R} (hf : f ≠ 0) (hdvd : g ∣ f)
    (hg : IsLinePolynomialInDir u g) (hv : v ≠ 0) (huv : z2Dot u v = 0) :
    HasOuterEdgePerp v f.coeff.support ∧ HasOuterEdgePerp (-v) f.coeff.support := by
  rcases hdvd with ⟨q, rfl⟩
  have hg0 : g ≠ 0 := left_ne_zero_of_mul hf
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hf
  have hv_neg : -v ≠ 0 := neg_ne_zero.mpr hv
  have huv_neg : z2Dot u (-v) = 0 := by rw [z2Dot_neg_right, huv, neg_zero]
  exact ⟨(hg.hasOuterEdgePerp_support hv huv).mul_support hg0 hq0,
    (hg.hasOuterEdgePerp_support hv_neg huv_neg).mul_support hg0 hq0⟩

/-- Multiplying a line polynomial in direction $u$ by a nonzero monomial preserves
`IsLinePolynomialInDir u`. -/
theorem IsLinePolynomialInDir.mul_bivMonomial {R : Type*} [CommRing R] [IsDomain R] {u p : ℤ × ℤ}
    {a : R} {f : BivariateLaurent R} (ha : a ≠ 0) (hf : IsLinePolynomialInDir u f) :
    IsLinePolynomialInDir u (bivMonomial R p a * f) := by
  rw [isLinePolynomialInDir_iff_z2Dot_z2Perp] at hf ⊢
  rcases hf with ⟨hu, hcard, n, hn⟩
  have hsupp : (bivMonomial R p a * f).coeff.support =
      f.coeff.support.map ⟨(p + ·), add_right_injective p⟩ := by
    ext q
    simp only [Finsupp.mem_support_iff, coeff_bivMonomial_mul, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    exact ⟨fun h ↦ ⟨q - p, (mul_ne_zero_iff.mp h).2, add_sub_cancel p q⟩,
      by rintro ⟨x, hx, rfl⟩; simpa [mul_ne_zero_iff, ha] using hx⟩
  refine ⟨hu, by rw [hsupp, Finset.card_map]; exact hcard, p + n, fun q hq ↦ ?_⟩
  rw [hsupp] at hq
  simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hq
  rcases hq with ⟨x, hx, rfl⟩
  have hsub : p + x - (p + n) = x - n := by abel
  rw [hsub]
  exact hn x hx

/-- Over an integral domain, the product of two line polynomials in the same direction $u$ is again
a line polynomial in direction $u$. -/
theorem IsLinePolynomialInDir.mul {R : Type*} [CommRing R] [IsDomain R] {u : ℤ × ℤ}
    {g h : BivariateLaurent R} (hg : IsLinePolynomialInDir u g)
    (hh : IsLinePolynomialInDir u h) :
    IsLinePolynomialInDir u (g * h) := by
  classical
  have hv : z2Perp u ≠ 0 := z2Perp_eq_zero_iff.not.mpr hg.1
  have houter : HasOuterEdgePerp (z2Perp u) (g * h).coeff.support :=
    (hg.hasOuterEdgePerp_support hv (z2Dot_z2Perp_right u)).mul_support hg.ne_zero hh.ne_zero
  rw [isLinePolynomialInDir_iff_z2Dot_z2Perp] at hg hh ⊢
  rcases hg with ⟨hu, _, ng, hng⟩
  rcases hh with ⟨_, _, nh, hnh⟩
  refine ⟨hu, houter.two_le_card, ng + nh, fun z hz ↦ ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset g h hz)
  have hsub : a + b - (ng + nh) = (a - ng) + (b - nh) := by abel
  rw [hsub, z2Dot_add_left, hng a ha, hnh b hb, add_zero]

/-- Over an integral domain, every divisor $d$ of a line polynomial $f$ in direction $u$ either has
singleton support (a single nonzero monomial) or is itself a line polynomial in direction $u$. -/
theorem card_support_eq_one_or_isLinePolynomialInDir_of_dvd {R : Type*} [CommRing R] [IsDomain R]
    {u : ℤ × ℤ} {f d : BivariateLaurent R} (hf : IsLinePolynomialInDir u f) (hdvd : d ∣ f) :
    d.coeff.support.card = 1 ∨ IsLinePolynomialInDir u d := by
  rcases hdvd with ⟨q, rfl⟩
  have hd0 : d ≠ 0 := left_ne_zero_of_mul hf.ne_zero
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hf.ne_zero
  have hd_pos : 0 < d.coeff.support.card :=
    Finset.card_pos.mpr
      (Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hd0))
  by_cases hd1 : d.coeff.support.card = 1
  · exact Or.inl hd1
  · right
    have hd2 : 2 ≤ d.coeff.support.card := by omega
    rw [isLinePolynomialInDir_iff_forall_z2Dot_z2Perp_eq] at hf ⊢
    rcases hf with ⟨hu, _, hf_const⟩
    refine ⟨hu, hd2, fun x hx y hy ↦ ?_⟩
    set v := z2Perp u
    have hv : v ≠ 0 := z2Perp_eq_zero_iff.not.mpr hu
    have hv_neg : -v ≠ 0 := neg_ne_zero.mpr hv
    obtain ⟨_, a₁, ha₁, _, _, b₁, hb₁, _, _, _, _, hmem₁, _⟩ :=
      exists_min_boundary_extremals_mul hv hd0 hq0
    obtain ⟨_, a₂, ha₂, _, _, b₂, hb₂, _, _, _, _, hmem₂, _⟩ :=
      exists_min_boundary_extremals_mul hv_neg hd0 hq0
    have hmin_d : ∀ z ∈ d.coeff.support, z2Dot a₁ v ≤ z2Dot z v := fun z hz ↦ by
      rw [(Finset.mem_filter.mp ha₁).2]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz)
    have hmin_q : ∀ w ∈ q.coeff.support, z2Dot b₁ v ≤ z2Dot w v := fun w hw ↦ by
      rw [(Finset.mem_filter.mp hb₁).2]
      exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hw)
    have hmax_d : ∀ z ∈ d.coeff.support, z2Dot z v ≤ z2Dot a₂ v := fun z hz ↦ by
      have hle : z2Dot a₂ (-v) ≤ z2Dot z (-v) := by
        rw [(Finset.mem_filter.mp ha₂).2]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hz)
      rw [z2Dot_neg_right, z2Dot_neg_right] at hle; omega
    have hf_eq := hf_const (a₁ + b₁) hmem₁ (a₂ + b₂) hmem₂
    simp only [z2Dot_add_left] at hf_eq
    have ha₂_in : a₂ ∈ d.coeff.support := (Finset.mem_filter.mp ha₂).1
    have hb₂_in : b₂ ∈ q.coeff.support := (Finset.mem_filter.mp hb₂).1
    have hd_eq : z2Dot a₁ v = z2Dot a₂ v := by
      linarith [hmin_d a₂ ha₂_in, hmin_q b₂ hb₂_in]
    linarith [hmin_d x hx, hmax_d x hx, hmin_d y hy, hmax_d y hy]

/-- Over a field $K$, every divisor of a line polynomial in direction $u$ is either a unit or a
line polynomial in direction $u$. -/
theorem isUnit_or_isLinePolynomialInDir_of_dvd {K : Type*} [Field K] {u : ℤ × ℤ}
    {f d : BivariateLaurent K} (hf : IsLinePolynomialInDir u f) (hdvd : d ∣ f) :
    IsUnit d ∨ IsLinePolynomialInDir u d := by
  rw [isUnit_bivariateLaurent_iff_card_support_eq_one]
  exact card_support_eq_one_or_isLinePolynomialInDir_of_dvd hf hdvd

/-- Over a field $K$, every UFD irreducible factor of a line polynomial in direction $u$ is an
irreducible line polynomial in direction $u$, yielding a factorization $f = c \cdot \prod p$ into
irreducible line polynomials in direction $u$. -/
theorem exists_multiset_factors_isLinePolynomialInDir {K : Type*} [Field K] {u : ℤ × ℤ}
    {f : BivariateLaurent K} (hf : IsLinePolynomialInDir u f) :
    ∃ (c : (BivariateLaurent K)ˣ) (M : Multiset (BivariateLaurent K)),
      M ≠ 0 ∧ (∀ p ∈ M, Irreducible p ∧ IsLinePolynomialInDir u p) ∧
        (c : BivariateLaurent K) * M.prod = f := by
  classical
  have : UniqueFactorizationMonoid (BivariateLaurent K) :=
    bivariateLaurent_uniqueFactorizationMonoid
  have hf_not_unit : ¬ IsUnit f := by
    rw [isUnit_bivariateLaurent_iff_card_support_eq_one]
    have := hf.2.1; omega
  obtain ⟨c, hc⟩ := UniqueFactorizationMonoid.factors_prod hf.ne_zero
  refine ⟨c, UniqueFactorizationMonoid.factors f, ?_, ?_, by rw [mul_comm, hc]⟩
  · intro hM0
    rw [hM0, Multiset.prod_zero, one_mul] at hc
    exact hf_not_unit (hc ▸ c.isUnit)
  · intro p hp
    have hirr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp
    have hdvd : p ∣ f := UniqueFactorizationMonoid.dvd_of_mem_factors hp
    exact ⟨hirr, (isUnit_or_isLinePolynomialInDir_of_dvd hf hdvd).resolve_left hirr.not_isUnit⟩

/-- Canonical ring embedding $(R[Y])[X] \hookrightarrow R[X^{\pm 1}, Y^{\pm 1}]$ sending the inner
indeterminate $Y$ to `bivY R` and the outer indeterminate $X$ to `bivX R`. -/
noncomputable def polyXYToBivariateLaurent (R : Type*) [CommRing R] :
    Polynomial (Polynomial R) →+* BivariateLaurent R :=
  Polynomial.eval₂RingHom
    (Polynomial.eval₂RingHom AddMonoidAlgebra.singleZeroRingHom (bivY R))
    (bivX R)

/-- Image of the outer indeterminate $X$ under `polyXYToBivariateLaurent`. -/
@[simp, grind =] theorem polyXYToBivariateLaurent_X (R : Type*) [CommRing R] :
    polyXYToBivariateLaurent R Polynomial.X = bivX R := by simp [polyXYToBivariateLaurent]

/-- Image of the inner indeterminate $Y = C(X)$ under `polyXYToBivariateLaurent`. -/
@[simp, grind =] theorem polyXYToBivariateLaurent_C_X (R : Type*) [CommRing R] :
    polyXYToBivariateLaurent R (Polynomial.C Polynomial.X) = bivY R := by
  simp [polyXYToBivariateLaurent]

/-- Image of a scalar constant $C(C(a))$ under `polyXYToBivariateLaurent`. -/
@[simp, grind =] theorem polyXYToBivariateLaurent_C_C (R : Type*) [CommRing R] (a : R) :
    polyXYToBivariateLaurent R (Polynomial.C (Polynomial.C a)) = bivMonomial R (0, 0) a := by
  simp [polyXYToBivariateLaurent, bivMonomial, Prod.zero_eq_mk]

/-- Image of a bivariate polynomial monomial $a X^i Y^j$ under `polyXYToBivariateLaurent`. -/
@[simp, grind =] theorem polyXYToBivariateLaurent_monomial_monomial (R : Type*) [CommRing R]
    (i j : ℕ) (a : R) :
    polyXYToBivariateLaurent R (Polynomial.monomial i (Polynomial.monomial j a)) =
      bivMonomial R (i, j) a := by
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul,
    map_pow, polyXYToBivariateLaurent_X, bivX_pow, Polynomial.C_mul, Polynomial.C_pow, map_mul,
    polyXYToBivariateLaurent_C_C, map_pow, polyXYToBivariateLaurent_C_X, bivY_pow,
    bivUnitMonomial, bivUnitMonomial, bivMonomial_mul, bivMonomial_mul]
  congr 1
  · ext <;> simp
  · simp

/-- Complete coefficient formula for `polyXYToBivariateLaurent R` on $\mathbb{Z} \times \mathbb{Z}$.
-/
theorem coeff_polyXYToBivariateLaurent (R : Type*) [CommRing R] (P : Polynomial (Polynomial R))
    (p : ℤ × ℤ) :
    (polyXYToBivariateLaurent R P).coeff p =
      if 0 ≤ p.1 ∧ 0 ≤ p.2 then (P.coeff p.1.toNat).coeff p.2.toNat else 0 := by
  induction P using Polynomial.induction_on' with
  | add P₁ P₂ ih₁ ih₂ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ih₁, ih₂, Polynomial.coeff_add,
      Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial i q =>
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ ihq₁ ihq₂ =>
      rw [map_add (Polynomial.monomial i), map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
        ihq₁, ihq₂]
      split_ifs with hp
      · simp [Polynomial.coeff_monomial]
      · simp
    | monomial j a =>
      rw [polyXYToBivariateLaurent_monomial_monomial, coeff_bivMonomial]
      by_cases heq : ((i : ℤ), (j : ℤ)) = p
      · subst heq; simp
      · rw [ite_eq_right (fun h ↦ (heq h).elim)]
        split_ifs with hp
        · rcases hp with ⟨hp1, hp2⟩
          by_cases hi : i = p.1.toNat
          · rw [Polynomial.coeff_monomial, Finsupp.single_apply, ite_eq_left hi]
            by_cases hj : j = p.2.toNat
            · exfalso
              apply heq
              ext
              · exact (congr_arg Nat.cast hi).trans (Int.toNat_of_nonneg hp1)
              · exact (congr_arg Nat.cast hj).trans (Int.toNat_of_nonneg hp2)
            · rw [Polynomial.coeff_monomial, Finsupp.single_apply,
                ite_eq_right (fun h ↦ (hj h).elim)]
          · rw [Polynomial.coeff_monomial, Finsupp.single_apply,
              ite_eq_right (fun h ↦ (hi h).elim), Polynomial.coeff_zero]
        · rfl

/-- Coefficient of `polyXYToBivariateLaurent R P` at natural-number exponents $(i, j)$. -/
@[simp, grind =] theorem coeff_polyXYToBivariateLaurent_nat (R : Type*) [CommRing R]
    (P : Polynomial (Polynomial R)) (i j : ℕ) :
    (polyXYToBivariateLaurent R P).coeff (i, j) = (P.coeff i).coeff j := by
  simp [coeff_polyXYToBivariateLaurent]

/-- Coefficients of `polyXYToBivariateLaurent R P` vanish whenever either exponent is negative. -/
theorem coeff_polyXYToBivariateLaurent_of_neg (R : Type*) [CommRing R]
    (P : Polynomial (Polynomial R)) {i j : ℤ} (h : i < 0 ∨ j < 0) :
    (polyXYToBivariateLaurent R P).coeff (i, j) = 0 := by
  rw [coeff_polyXYToBivariateLaurent]
  rcases h with hi | hj <;> simp [not_le.mpr ‹_›]

/-- The canonical embedding $(R[Y])[X] \to R[X^{\pm 1}, Y^{\pm 1}]$ is injective. -/
theorem polyXYToBivariateLaurent_injective (R : Type*) [CommRing R] :
    Function.Injective (polyXYToBivariateLaurent R) := by
  intro P Q hPQ
  refine AddMonoidAlgebra.ext (Finsupp.ext fun i ↦ AddMonoidAlgebra.ext (Finsupp.ext fun j ↦ ?_))
  rw [← coeff_polyXYToBivariateLaurent_nat R P i j,
    ← coeff_polyXYToBivariateLaurent_nat R Q i j, hPQ]

/-- Minimal-exponent clearing for nonzero bivariate Laurent polynomials: for every nonzero
$f \in R[X^{\pm 1}, Y^{\pm 1}]$, multiplying by a suitable monic monomial $X^{m_1} Y^{m_2}$ places
$f$ in the image of $(R[Y])[X]$ as a nonzero polynomial $P$ divisible by neither $X$ nor $Y$. -/
theorem exists_polyXY_mul_bivUnitMonomial_of_ne_zero {R : Type*} [CommRing R]
    {f : BivariateLaurent R} (hf : f ≠ 0) :
    ∃ (m : ℤ × ℤ) (P : Polynomial (Polynomial R)),
      P ≠ 0 ∧ polyXYToBivariateLaurent R P = bivUnitMonomial R m * f ∧
        ¬ Polynomial.X ∣ P ∧ ¬ Polynomial.C Polynomial.X ∣ P := by
  classical
  set S := f.coeff.support
  have hS : S.Nonempty :=
    Finsupp.support_nonempty_iff.mpr (mt AddMonoidAlgebra.coeff_eq_zero.mp hf)
  set i_min := (S.image Prod.fst).min' (hS.image Prod.fst)
  set j_min := (S.image Prod.snd).min' (hS.image Prod.snd)
  set m : ℤ × ℤ := (-i_min, -j_min)
  set g : BivariateLaurent R := bivUnitMonomial R m * f
  have hg_ne_zero : g ≠ 0 := fun hg0 ↦ hf <| by
    calc f = bivUnitMonomial R (-m) * g := by rw [← mul_assoc, bivUnitMonomial_neg_mul, one_mul]
      _ = 0 := by rw [hg0, mul_zero]
  have hg_nonneg : ∀ p ∈ g.coeff.support, 0 ≤ p.1 ∧ 0 ≤ p.2 := by
    intro p hp
    rw [Finsupp.mem_support_iff, coeff_bivUnitMonomial_mul, ← Finsupp.mem_support_iff] at hp
    have h1 : i_min ≤ (p - m).1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hp)
    have h2 : j_min ≤ (p - m).2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hp)
    simp only [m, Prod.fst_sub, Prod.snd_sub, sub_neg_eq_add] at h1 h2
    exact ⟨by omega, by omega⟩
  set P : Polynomial (Polynomial R) := ∑ p ∈ g.coeff.support,
    Polynomial.monomial p.1.toNat (Polynomial.monomial p.2.toNat (g.coeff p))
  have hP_eq : polyXYToBivariateLaurent R P = g := by
    rw [map_sum]
    calc ∑ x ∈ g.coeff.support, polyXYToBivariateLaurent R
          (Polynomial.monomial x.1.toNat (Polynomial.monomial x.2.toNat (g.coeff x)))
        = ∑ x ∈ g.coeff.support, AddMonoidAlgebra.single x (g.coeff x) := by
          refine Finset.sum_congr rfl fun x hx ↦ ?_
          rcases hg_nonneg x hx with ⟨hx1, hx2⟩
          have hx_nat : ((x.1.toNat : ℤ), (x.2.toNat : ℤ)) = x :=
            Prod.ext (Int.toNat_of_nonneg hx1) (Int.toNat_of_nonneg hx2)
          rw [polyXYToBivariateLaurent_monomial_monomial, bivMonomial_def, hx_nat]
      _ = g.coeff.sum AddMonoidAlgebra.single := rfl
      _ = g := AddMonoidAlgebra.sum_coeff_single g
  have hP_ne_zero : P ≠ 0 := fun hP0 ↦ hg_ne_zero (by rw [← hP_eq, hP0, map_zero])
  obtain ⟨p₁, hp₁, hp₁_fst⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image Prod.fst))
  obtain ⟨p₂, hp₂, hp₂_snd⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hS.image Prod.snd))
  have hp₁_snd : j_min ≤ p₁.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hp₁)
  have hp₂_fst : i_min ≤ p₂.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hp₂)
  have hnot_X : ¬ Polynomial.X ∣ P := by
    rintro ⟨Q, hQ⟩
    set b₀ : ℕ := (p₁.2 - j_min).toNat
    have hc0 : (P.coeff 0).coeff b₀ = 0 := by simp [hQ]
    rw [← coeff_polyXYToBivariateLaurent_nat R P 0 b₀, hP_eq, coeff_bivUnitMonomial_mul] at hc0
    have hshift : (((0 : ℕ) : ℤ), (b₀ : ℤ)) - m = p₁ := by
      ext
      · simp only [m, Prod.fst_sub, Nat.cast_zero, zero_sub, neg_neg]; exact hp₁_fst.symm
      · simp only [m, b₀, Prod.snd_sub, sub_neg_eq_add]; omega
    exact Finsupp.mem_support_iff.mp hp₁ (hshift ▸ hc0)
  have hnot_Y : ¬ Polynomial.C Polynomial.X ∣ P := by
    rintro ⟨Q, hQ⟩
    set a₀ : ℕ := (p₂.1 - i_min).toNat
    have hc0 : (P.coeff a₀).coeff 0 = 0 := by simp [hQ, Polynomial.coeff_C_mul]
    rw [← coeff_polyXYToBivariateLaurent_nat R P a₀ 0, hP_eq, coeff_bivUnitMonomial_mul] at hc0
    have hshift : ((a₀ : ℤ), ((0 : ℕ) : ℤ)) - m = p₂ := by
      ext
      · simp only [m, a₀, Prod.fst_sub, sub_neg_eq_add]; omega
      · simp only [m, Prod.snd_sub, Nat.cast_zero, zero_sub, neg_neg]; exact hp₂_snd.symm
    exact Finsupp.mem_support_iff.mp hp₂ (hshift ▸ hc0)
  exact ⟨m, P, hP_ne_zero, hP_eq, hnot_X, hnot_Y⟩

/-- Uniqueness of minimal-exponent clearing: the exponents $m \in \mathbb{Z}^2$ and cleared
polynomial $P \in (R[Y])[X]$ satisfying $\iota(P) = X^{m_1} Y^{m_2} f$, $X \nmid P$, and
$Y \nmid P$ are uniquely determined by $f \neq 0$. -/
theorem existsUnique_polyXY_mul_bivUnitMonomial_of_ne_zero {R : Type*} [CommRing R]
    {f : BivariateLaurent R} (hf : f ≠ 0) :
    ∃! mp : (ℤ × ℤ) × Polynomial (Polynomial R),
      mp.2 ≠ 0 ∧ polyXYToBivariateLaurent R mp.2 = bivUnitMonomial R mp.1 * f ∧
        ¬ Polynomial.X ∣ mp.2 ∧ ¬ Polynomial.C Polynomial.X ∣ mp.2 := by
  obtain ⟨m, P, hP0, hP, hXP, hYP⟩ := exists_polyXY_mul_bivUnitMonomial_of_ne_zero hf
  refine ⟨(m, P), ⟨hP0, hP, hXP, hYP⟩, ?_⟩
  rintro ⟨m', P'⟩ ⟨_, hP', hXP', hYP'⟩
  have hle : ∀ {k₁ k₂ : ℤ × ℤ} {Q₁ Q₂ : Polynomial (Polynomial R)},
      polyXYToBivariateLaurent R Q₁ = bivUnitMonomial R k₁ * f → ¬ Polynomial.X ∣ Q₁ →
      ¬ Polynomial.C Polynomial.X ∣ Q₁ →
      polyXYToBivariateLaurent R Q₂ = bivUnitMonomial R k₂ * f → k₁.1 ≤ k₂.1 ∧ k₁.2 ≤ k₂.2 := by
    intro k₁ k₂ Q₁ Q₂ hQ₁ hXQ₁ hYQ₁ hQ₂
    have hmin : ∀ q ∈ f.coeff.support, -q.1 ≤ k₂.1 ∧ -q.2 ≤ k₂.2 := fun q hq ↦ by
      have hc : (polyXYToBivariateLaurent R Q₂).coeff (k₂ + q) ≠ 0 := by
        rw [hQ₂, coeff_bivUnitMonomial_mul, add_sub_cancel_left]
        exact Finsupp.mem_support_iff.mp hq
      by_contra hneg; exact hc (coeff_polyXYToBivariateLaurent_of_neg R Q₂ (by dsimp at *; omega))
    obtain ⟨j₀, hj₀⟩ := Polynomial.support_nonempty.mpr (mt Polynomial.X_dvd_iff.mpr hXQ₁)
    have hq₁ : ((0 : ℤ), (j₀ : ℤ)) - k₁ ∈ f.coeff.support := by
      rw [Finsupp.mem_support_iff, ← coeff_bivUnitMonomial_mul k₁ (0, (j₀ : ℤ)) f, ← hQ₁,
        ← Nat.cast_zero, coeff_polyXYToBivariateLaurent_nat]
      exact Polynomial.mem_support_iff.mp hj₀
    have h0y : ∃ i₀ : ℕ, ¬ Polynomial.X ∣ Q₁.coeff i₀ := by
      by_contra hall; push Not at hall
      exact hYQ₁ ((Polynomial.C_dvd_iff_dvd_coeff Polynomial.X Q₁).mpr hall)
    obtain ⟨i₀, hi₀⟩ := h0y
    have hq₂ : ((i₀ : ℤ), (0 : ℤ)) - k₁ ∈ f.coeff.support := by
      rw [Finsupp.mem_support_iff, ← coeff_bivUnitMonomial_mul k₁ ((i₀ : ℤ), 0) f, ← hQ₁,
        ← Nat.cast_zero, coeff_polyXYToBivariateLaurent_nat]; exact mt Polynomial.X_dvd_iff.mpr hi₀
    have hb₁ := (hmin _ hq₁).1; have hb₂ := (hmin _ hq₂).2
    simp only [Prod.fst_sub, Prod.snd_sub] at hb₁ hb₂; exact ⟨by omega, by omega⟩
  have h1 := hle hP hXP hYP hP'; have h2 := hle hP' hXP' hYP' hP
  have hm : m' = m := Prod.ext (le_antisymm h2.1 h1.1) (le_antisymm h2.2 h1.2)
  exact Prod.ext hm (polyXYToBivariateLaurent_injective R (by rw [hP', hm, hP]))

private theorem dvd_of_dvd_bivUnitMonomial_mul {R : Type*} [CommSemiring R] {m : ℤ × ℤ}
    {d f : BivariateLaurent R} (h : d ∣ bivUnitMonomial R m * f) : d ∣ f := by
  rcases h with ⟨r, hr⟩; refine ⟨bivUnitMonomial R (-m) * r, ?_⟩
  calc f = bivUnitMonomial R (-m) * (bivUnitMonomial R m * f) := by
          rw [← mul_assoc, bivUnitMonomial_neg_mul, one_mul]
    _ = d * (bivUnitMonomial R (-m) * r) := by rw [hr]; ring

/-- Clearing negative exponents preserves relative primality: if $f, g \in R[X^{\pm 1}, Y^{\pm 1}]$
are relatively prime over an integral domain $R$, and $P, Q \in (R[Y])[X]$ satisfy
$\iota(P) = X^{m_1} Y^{n_1} f$ and $\iota(Q) = X^{m_2} Y^{n_2} g$ with $X \nmid P$ and
$Y \nmid P$, then $P$ and $Q$ are relatively prime in $(R[Y])[X]$. -/
theorem isRelPrime_polyXY_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    {f g : BivariateLaurent R} {m₁ m₂ : ℤ × ℤ} {P Q : Polynomial (Polynomial R)}
    (hrel : IsRelPrime f g) (hP : polyXYToBivariateLaurent R P = bivUnitMonomial R m₁ * f)
    (hQ : polyXYToBivariateLaurent R Q = bivUnitMonomial R m₂ * g)
    (hXP : ¬ Polynomial.X ∣ P) (hYP : ¬ Polynomial.C Polynomial.X ∣ P) : IsRelPrime P Q := by
  intro D hDP hDQ
  have hDf := dvd_of_dvd_bivUnitMonomial_mul (hP ▸ map_dvd (polyXYToBivariateLaurent R) hDP)
  have hDg := dvd_of_dvd_bivUnitMonomial_mul (hQ ▸ map_dvd (polyXYToBivariateLaurent R) hDQ)
  obtain ⟨⟨a, b⟩, u, huD⟩ := isUnit_bivariateLaurent_iff.mp (hrel hDf hDg)
  have hcoeff_u : (polyXYToBivariateLaurent R D).coeff (a, b) = (u : R) := by simp [huD]
  have hab_nonneg : 0 ≤ a ∧ 0 ≤ b := by
    by_contra hneg
    rw [coeff_polyXYToBivariateLaurent_of_neg R D (by omega)] at hcoeff_u
    exact u.ne_zero hcoeff_u.symm
  set i : ℕ := a.toNat; set j : ℕ := b.toNat
  have hD_form : D = Polynomial.monomial i (Polynomial.monomial j (u : R)) := by
    apply polyXYToBivariateLaurent_injective R
    rw [polyXYToBivariateLaurent_monomial_monomial, Int.toNat_of_nonneg hab_nonneg.1,
      Int.toNat_of_nonneg hab_nonneg.2, huD]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.C_mul_X_pow_eq_monomial] at hD_form
  have hi0 : i = 0 := by
    by_contra hi_ne
    exact hXP (dvd_trans (hD_form ▸ dvd_mul_of_dvd_right (dvd_pow_self Polynomial.X hi_ne) _) hDP)
  have hj0 : j = 0 := by
    by_contra hj_ne; apply hYP; refine dvd_trans ?_ hDP
    rw [hD_form, hi0, pow_zero, mul_one, Polynomial.C_mul, map_pow]
    exact dvd_mul_of_dvd_right (dvd_pow_self (Polynomial.C Polynomial.X) hj_ne) _
  rw [hD_form, hi0, hj0, pow_zero, pow_zero, mul_one, mul_one]
  exact u.isUnit.map (Polynomial.C.comp Polynomial.C)

private theorem isRelPrime_of_not_dvd_X_and_C_X {R : Type*} [CommRing R] [IsDomain R]
    {H : Polynomial (Polynomial R)} (hXH : ¬ Polynomial.X ∣ H)
    (hYH : ¬ Polynomial.C Polynomial.X ∣ H) :
    IsRelPrime H Polynomial.X ∧ IsRelPrime H (Polynomial.C Polynomial.X) := by
  refine ⟨fun D hDH ⟨E, hE⟩ ↦ ?_, fun D hDH ⟨E, hE⟩ ↦ ?_⟩
  · rcases Polynomial.irreducible_X.isUnit_or_isUnit hE with hu | ⟨u, hu⟩
    · exact hu
    · exact absurd (dvd_trans ⟨↑u⁻¹, by rw [hE, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩ hDH) hXH
  · have hdeg : D.natDegree = 0 := Nat.eq_zero_of_le_zero
      ((Polynomial.natDegree_le_of_dvd ⟨E, hE⟩ (by simp)).trans (by simp))
    have hd₀ := Polynomial.eq_C_of_natDegree_eq_zero hdeg; rw [hd₀] at hE hDH
    have hc0 := congr_arg (fun p ↦ p.coeff 0) hE
    simp only [Polynomial.coeff_C_zero, Polynomial.coeff_C_mul] at hc0
    rcases Polynomial.irreducible_X.isUnit_or_isUnit hc0 with hu | ⟨u, hu⟩
    · exact hd₀ ▸ hu.map Polynomial.C
    · exact absurd (dvd_trans (map_dvd Polynomial.C
        ⟨↑u⁻¹, by rw [hc0, ← hu, mul_assoc, Units.mul_inv, mul_one]⟩) hDH) hYH

/-- Over a unique factorization domain $R$, clearing negative exponents reflects relative
primality for nonzero $f, g \in R[X^{\pm 1}, Y^{\pm 1}]$. -/
theorem isRelPrime_of_isRelPrime_polyXY {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f g : BivariateLaurent R} (hf : f ≠ 0) (hg : g ≠ 0)
    {m₁ m₂ : ℤ × ℤ} {P Q : Polynomial (Polynomial R)}
    (hP : polyXYToBivariateLaurent R P = bivUnitMonomial R m₁ * f)
    (hQ : polyXYToBivariateLaurent R Q = bivUnitMonomial R m₂ * g)
    (hrel : IsRelPrime P Q) : IsRelPrime f g := by
  intro h ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩
  obtain ⟨r, H, _, hH, hXH, hYH⟩ :=
    exists_polyXY_mul_bivUnitMonomial_of_ne_zero (left_ne_zero_of_mul (hu₁ ▸ hf))
  obtain ⟨s₁, U₁, _, hU₁, _, _⟩ :=
    exists_polyXY_mul_bivUnitMonomial_of_ne_zero (right_ne_zero_of_mul (hu₁ ▸ hf))
  obtain ⟨s₂, U₂, _, hU₂, _, _⟩ :=
    exists_polyXY_mul_bivUnitMonomial_of_ne_zero (right_ne_zero_of_mul (hu₂ ▸ hg))
  have hrelXY := isRelPrime_of_not_dvd_X_and_C_X hXH hYH
  have hdvd_clear : ∀ {k t : ℤ × ℤ} {A C : Polynomial (Polynomial R)} {x u : BivariateLaurent R},
      x = h * u → polyXYToBivariateLaurent R A = bivUnitMonomial R k * x →
      polyXYToBivariateLaurent R C = bivUnitMonomial R t * u → H ∣ A := by
    intro k t A C x u hxu hA hC
    set a : ℕ := (r.1 + t.1 - k.1).natAbs; set b : ℕ := (r.2 + t.2 - k.2).natAbs
    have ha : r.1 + t.1 - k.1 ≤ (a : ℤ) := Int.le_natAbs
    have hb : r.2 + t.2 - k.2 ≤ (b : ℤ) := Int.le_natAbs
    let c : ℤ × ℤ := ((a : ℤ) + k.1 - (r.1 + t.1), (b : ℤ) + k.2 - (r.2 + t.2))
    have hc0 : 0 ≤ c.1 ∧ 0 ≤ c.2 := ⟨by dsimp [c]; omega, by dsimp [c]; omega⟩
    let M : Polynomial (Polynomial R) :=
      Polynomial.X ^ c.1.toNat * (Polynomial.C Polynomial.X) ^ c.2.toNat
    have hM : polyXYToBivariateLaurent R M = bivUnitMonomial R c := by
      simp [M, map_mul, map_pow, bivX_pow, bivY_pow, bivUnitMonomial_mul,
        Int.toNat_of_nonneg hc0.1, Int.toNat_of_nonneg hc0.2]
    have heq : H * (C * M) = Polynomial.X ^ a * (Polynomial.C Polynomial.X) ^ b * A := by
      apply polyXYToBivariateLaurent_injective R
      have hsum : r + t + c = ((a : ℤ), (0 : ℤ)) + ((0 : ℤ), (b : ℤ)) + k := by ext <;> simp [c]
      simp only [map_mul, map_pow, polyXYToBivariateLaurent_X, polyXYToBivariateLaurent_C_X,
        bivX_pow, bivY_pow, hH, hC, hM, hA, hxu]
      calc (bivUnitMonomial R r * h) * (bivUnitMonomial R t * u * bivUnitMonomial R c)
          = (bivUnitMonomial R r * bivUnitMonomial R t * bivUnitMonomial R c) * (h * u) := by ring
        _ = bivUnitMonomial R (r + t + c) * (h * u) := by simp only [bivUnitMonomial_mul]
        _ = _ := by rw [hsum, bivUnitMonomial_add, bivUnitMonomial_add, mul_assoc]
    exact (hrelXY.1.pow_right.mul_right hrelXY.2.pow_right).dvd_of_dvd_mul_left ⟨C * M, heq.symm⟩
  have hHu : IsUnit H := hrel (hdvd_clear hu₁ hP hU₁) (hdvd_clear hu₂ hQ hU₂)
  exact (IsUnit.mul_iff.mp (hH ▸ hHu.map (polyXYToBivariateLaurent R))).2

/-- Over a unique factorization domain $R$, nonzero $f, g \in R[X^{\pm 1}, Y^{\pm 1}]$ are
relatively prime if and only if their cleared polynomials $P, Q \in (R[Y])[X]$ are relatively
prime. -/
theorem isRelPrime_iff_isRelPrime_polyXY {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {f g : BivariateLaurent R} (hf : f ≠ 0) (hg : g ≠ 0)
    {m₁ m₂ : ℤ × ℤ} {P Q : Polynomial (Polynomial R)}
    (hP : polyXYToBivariateLaurent R P = bivUnitMonomial R m₁ * f)
    (hQ : polyXYToBivariateLaurent R Q = bivUnitMonomial R m₂ * g)
    (hXP : ¬ Polynomial.X ∣ P) (hYP : ¬ Polynomial.C Polynomial.X ∣ P) :
    IsRelPrime f g ↔ IsRelPrime P Q :=
  ⟨fun h ↦ isRelPrime_polyXY_of_isRelPrime h hP hQ hXP hYP,
   fun h ↦ isRelPrime_of_isRelPrime_polyXY hf hg hP hQ h⟩

/-- Combined existential form of relative-primality clearing from $R[X^{\pm 1}, Y^{\pm 1}]$ into
$(R[Y])[X]$ for nonzero relatively prime Laurent polynomials $f, g$. -/
theorem exists_relPrime_polyXY_of_isRelPrime {R : Type*} [CommRing R] [IsDomain R]
    {f g : BivariateLaurent R} (hf : f ≠ 0) (hg : g ≠ 0) (hrel : IsRelPrime f g) :
    ∃ (m₁ m₂ : ℤ × ℤ) (P Q : Polynomial (Polynomial R)), P ≠ 0 ∧ Q ≠ 0 ∧
      polyXYToBivariateLaurent R P = bivUnitMonomial R m₁ * f ∧
      polyXYToBivariateLaurent R Q = bivUnitMonomial R m₂ * g ∧
      ¬ Polynomial.X ∣ P ∧ ¬ Polynomial.C Polynomial.X ∣ P ∧
      ¬ Polynomial.X ∣ Q ∧ ¬ Polynomial.C Polynomial.X ∣ Q ∧ IsRelPrime P Q := by
  obtain ⟨m₁, P, hP0, hP, hXP, hYP⟩ := exists_polyXY_mul_bivUnitMonomial_of_ne_zero hf
  obtain ⟨m₂, Q, hQ0, hQ, hXQ, hYQ⟩ := exists_polyXY_mul_bivUnitMonomial_of_ne_zero hg
  exact ⟨m₁, m₂, P, Q, hP0, hQ0, hP, hQ, hXP, hYP, hXQ, hYQ,
    isRelPrime_polyXY_of_isRelPrime hrel hP hQ hXP hYP⟩

end PaperLib.SymbolicDynamics
