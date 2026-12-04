module

public import Mathlib.Algebra.CharP.Defs
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Tactic.Ring

/-!
# Ordinary and Mu-Ordinary p-Adic Theta Weight-Shift Operators

This module develops the algebraic and $p$-adic integral theory of weight-raising differential
operators on formal $q$-expansions and Serre-Tate coordinate power series modeled on the Igusa
tower over unitary PEL Shimura varieties of signature $(a, b)$.

## Mathematical overview

Following E. Eischen (2015, *J. Reine Angew. Math.* 699, 111-142, and 2016, *Compos. Math.* 152,
1-37, Theorem 1.2) and E. Eischen and E. Mantovan (2021, *Amer. J. Math.* 143, 1-52,
Theorem 1.1), algebraic representations of the Levi subgroup $\mathrm{GL}_a \times \mathrm{GL}_b$
carry dominant weight pairs $(\kappa^+, \kappa^-) \in \mathbb{Z}^a \times \mathbb{Z}^b$, and
iterated determinantal differential operators shift weights in parallel along
$(\kappa^+ + r, \kappa^- + r)$. Over any commutative base ring $R$ (including Witt rings
$W(\overline{\mathbb{F}}_p)$ and torsion quotients $W(\overline{\mathbb{F}}_p)/(p^m)$), both the
Fourier $q$-expansion polynomial differential operators $\Theta_P$ (specializing to the
determinantal operator $\Theta_{\det}$ and its iterates $\Theta_{\det}^{[r]}$) and the
Serre-Tate Cayley-Capelli partial differential operator $\partial_{\det} = \det(\partial_{i, j})$
preserve $R$-integrality, commute functorially with arbitrary ring homomorphisms, and rescale
invertibly on the $\mu$-ordinary locus via local Hasse-Kodaira frames.

On formal expansions, the Atkin operator $U_p$, Frobenius Verschiebung $V_p$, and $p$-depletion
projector $f^{[p]} = f - V_p(U_p(f))$ satisfy $U_p \circ V_p = \mathrm{id}$,
$(f^{[p]})^{[p]} = f^{[p]}$, and $U_p(f^{[p]}) = 0$. The weight-raising derivation
$\Theta = q \frac{d}{dq}$ satisfies $\Theta \circ V_p = p \cdot V_p \circ \Theta$ and
$U_p \circ \Theta = p \cdot \Theta \circ U_p$ (scaling by $p^n$ for $n \times n$ matrix
determinantal operators), commutes with $p$-depletion, kills the kernel on $p$-depleted series in
characteristic $p$ and across prime-power torsion rings $\mathbb{Z}/p^e\mathbb{Z}$, and satisfies
twisted prime-to-$p$ Hecke commutation
$T_\ell^{(w + 2r)} \circ \Theta^{[r]} = \ell^r \cdot \Theta^{[r]} \circ T_\ell^{(w)}$.

## Main declarations

- `UnitaryWeight`, `shiftWeight`, `totalWeight`, `IsDominant`, `IsHolomorphic`:
  signature-$(a, b)$ unitary Levi weights and parallel determinant shifts.
- `HasseFrame`, `IsKodairaInvertible`, `frameScale`, `mapFrame`:
  $\mu$-ordinary Hasse units paired with left and right Kodaira-Spencer trivialization matrices.
- `eulerDeriv`, `thetaPoly`, `detPoly`, `thetaDet`, `thetaDetIter`, `hasseThetaDet`:
  invariant derivations, polynomial weight-raising operators, determinantal iterates, and
  $\mu$-ordinary Hasse-scaled operators on multivariate formal series.
- `cayleyDet`, `rowFormProd`: Serre-Tate Cayley-Capelli partial differential determinant and its
  exact determinantal evaluation on products of linear row forms.
- `mvUp`, `upOp`, `vpOp`, `pDeplete`, `qTheta`, `qThetaIter`, `heckeOp`:
  multivariate and univariate $U_p$, $V_p$, $p$-depletion, $\Theta^{[r]}$, kernel-killing,
  prime-to-$p$ twisted Hecke commutation, and sharpness counterexamples.

## Source correspondence

- E. Eischen, *A $p$-adic Eisenstein measure for unitary groups*, J. Reine Angew. Math. 699
  (2015), 111-142.
- E. Eischen, *Differential operators, pullbacks, and $p$-adic $L$-functions for unitary groups*,
  Compos. Math. 152 (2016), 1-37, Theorem 1.2.
- E. Eischen and E. Mantovan, *$p$-adic families of automorphic forms in the $\mu$-ordinary
  setting*, Amer. J. Math. 143 (2021), 1-52, Theorem 1.1.
-/

@[expose] public section

namespace NumberTheory.ShimuraVarieties.ThetaWeightShift

open scoped BigOperators

/-! ### Unitary Signature $(a, b)$ Automorphic Weights -/

/-- Automorphic weight tuple $(\kappa^+, \kappa^-) \in \mathbb{Z}^a \times \mathbb{Z}^b$ for the
Levi subgroup $\mathrm{GL}_a \times \mathrm{GL}_b$ of a unitary PEL Shimura variety of signature
$(a, b)$. -/
structure UnitaryWeight (a b : ℕ) where
  /-- Integer weight coordinates on the rank-$a$ Levi factor $\mathrm{GL}_a$. -/
  posTuple : Fin a → ℤ
  /-- Integer weight coordinates on the rank-$b$ Levi factor $\mathrm{GL}_b$. -/
  negTuple : Fin b → ℤ

/-- Extensionality for signature-$(a, b)$ unitary weights by equality of both tuple components. -/
theorem unitaryWeight_ext {a b : ℕ} {κ₁ κ₂ : UnitaryWeight a b}
    (hpos : κ₁.posTuple = κ₂.posTuple) (hneg : κ₁.negTuple = κ₂.negTuple) :
    κ₁ = κ₂ := by
  cases κ₁
  cases κ₂
  simp only [UnitaryWeight.mk.injEq]
  exact ⟨hpos, hneg⟩

/-- Zero automorphic weight of signature $(a, b)$ with vanishing Levi coordinates. -/
scoped instance instZeroUnitaryWeight (a b : ℕ) : Zero (UnitaryWeight a b) where
  zero := { posTuple := 0, negTuple := 0 }

/-- Componentwise addition of signature-$(a, b)$ unitary automorphic weights. -/
scoped instance instAddUnitaryWeight (a b : ℕ) : Add (UnitaryWeight a b) where
  add κ₁ κ₂ :=
    { posTuple := κ₁.posTuple + κ₂.posTuple, negTuple := κ₁.negTuple + κ₂.negTuple }

/-- The positive Levi tuple of the zero weight vanishes at every coordinate. -/
@[scoped simp]
theorem zero_posTuple {a b : ℕ} (i : Fin a) : (0 : UnitaryWeight a b).posTuple i = 0 := rfl

/-- The negative Levi tuple of the zero weight vanishes at every coordinate. -/
@[scoped simp]
theorem zero_negTuple {a b : ℕ} (j : Fin b) : (0 : UnitaryWeight a b).negTuple j = 0 := rfl

/-- Componentwise evaluation of the positive Levi tuple of a sum of unitary weights. -/
@[scoped simp]
theorem add_posTuple {a b : ℕ} (κ₁ κ₂ : UnitaryWeight a b) (i : Fin a) :
    (κ₁ + κ₂).posTuple i = κ₁.posTuple i + κ₂.posTuple i := rfl

/-- Componentwise evaluation of the negative Levi tuple of a sum of unitary weights. -/
@[scoped simp]
theorem add_negTuple {a b : ℕ} (κ₁ κ₂ : UnitaryWeight a b) (j : Fin b) :
    (κ₁ + κ₂).negTuple j = κ₁.negTuple j + κ₂.negTuple j := rfl

/-- Parallel determinant weight shift $(\kappa^+ + r, \kappa^- + r)$ induced by $r$-fold
application of the determinantal weight-raising operator $\Theta_{\det}^{[r]}$. -/
def shiftWeight {a b : ℕ} (κ : UnitaryWeight a b) (r : ℤ) : UnitaryWeight a b where
  posTuple i := κ.posTuple i + r
  negTuple j := κ.negTuple j + r

/-- Positive Levi coordinate of a parallel determinant weight shift. -/
@[scoped simp]
theorem shiftWeight_posTuple {a b : ℕ} (κ : UnitaryWeight a b) (r : ℤ) (i : Fin a) :
    (shiftWeight κ r).posTuple i = κ.posTuple i + r := rfl

/-- Negative Levi coordinate of a parallel determinant weight shift. -/
@[scoped simp]
theorem shiftWeight_negTuple {a b : ℕ} (κ : UnitaryWeight a b) (r : ℤ) (j : Fin b) :
    (shiftWeight κ r).negTuple j = κ.negTuple j + r := rfl

/-- Shifting a unitary weight by $0$ acts as the identity. -/
@[scoped simp]
theorem shiftWeight_zero {a b : ℕ} (κ : UnitaryWeight a b) : shiftWeight κ 0 = κ := by
  apply unitaryWeight_ext
  · funext i
    exact add_zero (κ.posTuple i)
  · funext j
    exact add_zero (κ.negTuple j)

/-- Iterated parallel determinant shifts add their integer shift parameters. -/
theorem shiftWeight_add {a b : ℕ} (κ : UnitaryWeight a b) (r s : ℤ) :
    shiftWeight (shiftWeight κ r) s = shiftWeight κ (r + s) := by
  apply unitaryWeight_ext
  · funext i
    exact add_assoc (κ.posTuple i) r s
  · funext j
    exact add_assoc (κ.negTuple j) r s

/-- Total scalar degree $\sum_{i=1}^a \kappa^+_i + \sum_{j=1}^b \kappa^-_j$ of a unitary weight. -/
def totalWeight {a b : ℕ} (κ : UnitaryWeight a b) : ℤ :=
  (∑ i : Fin a, κ.posTuple i) + (∑ j : Fin b, κ.negTuple j)

/-- The total scalar degree is additive under componentwise weight addition. -/
theorem totalWeight_add {a b : ℕ} (κ₁ κ₂ : UnitaryWeight a b) :
    totalWeight (κ₁ + κ₂) = totalWeight κ₁ + totalWeight κ₂ := by
  unfold totalWeight
  simp only [add_posTuple, add_negTuple, Finset.sum_add_distrib]
  ring

/-- A parallel shift by $r$ increments `totalWeight` by $(a + b) r$. -/
theorem totalWeight_shiftWeight {a b : ℕ} (κ : UnitaryWeight a b) (r : ℤ) :
    totalWeight (shiftWeight κ r) = totalWeight κ + ((a : ℤ) + (b : ℤ)) * r := by
  unfold totalWeight
  simp only [shiftWeight_posTuple, shiftWeight_negTuple, Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Dominance condition $\kappa^+_0 \ge \dots \ge \kappa^+_{a-1}$ and
$\kappa^-_0 \ge \dots \ge \kappa^-_{b-1}$ for algebraic $\mathrm{GL}_a \times \mathrm{GL}_b$
representations. -/
def IsDominant {a b : ℕ} (κ : UnitaryWeight a b) : Prop :=
  Antitone κ.posTuple ∧ Antitone κ.negTuple

/-- Nonnegative holomorphic range $\kappa^+_i \ge 0$ and $\kappa^-_j \ge 0$ for polynomial
representations of the Hodge bundle. -/
def IsHolomorphic {a b : ℕ} (κ : UnitaryWeight a b) : Prop :=
  (∀ i : Fin a, 0 ≤ κ.posTuple i) ∧ (∀ j : Fin b, 0 ≤ κ.negTuple j)

/-- Parallel determinant shifts preserve Levi dominance for every integer $r \in \mathbb{Z}$. -/
theorem isDominant_shiftWeight_iff {a b : ℕ} (κ : UnitaryWeight a b) (r : ℤ) :
    IsDominant (shiftWeight κ r) ↔ IsDominant κ := by
  refine ⟨fun h ↦ ⟨fun _ _ hi ↦ le_of_add_le_add_right (h.1 hi),
    fun _ _ hj ↦ le_of_add_le_add_right (h.2 hj)⟩,
    fun h ↦ ⟨fun _ _ hi ↦ add_le_add_left (h.1 hi) r,
      fun _ _ hj ↦ add_le_add_left (h.2 hj) r⟩⟩

/-- Nonnegative parallel determinant shifts preserve the holomorphic polynomial weight cone. -/
theorem isHolomorphic_shiftWeight {a b : ℕ} {κ : UnitaryWeight a b} (hκ : IsHolomorphic κ)
    {r : ℤ} (hr : 0 ≤ r) : IsHolomorphic (shiftWeight κ r) :=
  ⟨fun i ↦ add_nonneg (hκ.1 i) hr, fun j ↦ add_nonneg (hκ.2 j) hr⟩

/-- Closed signature-$(2, 2)$ dominant holomorphic unitary weight $((5, 2), (4, 1))$. -/
def weightTwoTwo : UnitaryWeight 2 2 where
  posTuple := ![5, 2]
  negTuple := ![4, 1]

/-- Closed signature-$(3, 2)$ dominant holomorphic unitary weight $((7, 4, 2), (6, 3))$. -/
def weightThreeTwo : UnitaryWeight 3 2 where
  posTuple := ![7, 4, 2]
  negTuple := ![6, 3]

/-- Standalone dominance witness for the signature-$(2, 2)$ weight `weightTwoTwo`. -/
theorem isDominant_weightTwoTwo : IsDominant weightTwoTwo := by
  unfold IsDominant
  decide

/-- Standalone dominance witness for the signature-$(3, 2)$ weight `weightThreeTwo`. -/
theorem isDominant_weightThreeTwo : IsDominant weightThreeTwo := by
  unfold IsDominant
  decide

/-- Ground verification that `weightTwoTwo` is dominant, holomorphic, and has total degree $12$. -/
theorem weightTwoTwo_dominant_holomorphic :
    IsDominant weightTwoTwo ∧ IsHolomorphic weightTwoTwo ∧ totalWeight weightTwoTwo = 12 := by
  unfold IsDominant IsHolomorphic
  decide

/-- Ground verification that `weightThreeTwo` is dominant, holomorphic, and shifts to degree $32$
under $r = 2$. -/
theorem weightThreeTwo_dominant_shift :
    IsDominant weightThreeTwo ∧ IsHolomorphic weightThreeTwo ∧
      totalWeight (shiftWeight weightThreeTwo 2) = 32 := by
  unfold IsDominant IsHolomorphic
  decide

/-- Ground verification exercising additive structure and zero identity on `UnitaryWeight 2 2`. -/
theorem weightTwoTwo_add_zero_total :
    totalWeight (weightTwoTwo + shiftWeight weightTwoTwo 1) = 28 ∧
      weightTwoTwo + (0 : UnitaryWeight 2 2) = weightTwoTwo := by
  refine ⟨by decide, ?_⟩
  apply unitaryWeight_ext
  · funext i
    exact add_zero (weightTwoTwo.posTuple i)
  · funext j
    exact add_zero (weightTwoTwo.negTuple j)

/-! ### Mu-Ordinary Hasse Units and Kodaira-Spencer Frames -/

/-- Local $\mu$-ordinary Hasse-Kodaira frame of signature $(a, b)$ over a commutative ring $R$,
consisting of an invertible Hasse invariant $h \in R^\times$ together with left and right
Kodaira-Spencer trivialization matrices on the rank-$a$ and rank-$b$ Hodge summands. -/
structure HasseFrame (R : Type*) [CommRing R] (a b : ℕ) where
  /-- Invertible $\mu$-ordinary Hasse invariant $h \in R^\times$. -/
  hasseUnit : Rˣ
  /-- Left Kodaira-Spencer matrix $A_+ \in M_a(R)$ on the positive Hodge summand. -/
  kodairaLeft : Matrix (Fin a) (Fin a) R
  /-- Right Kodaira-Spencer matrix $A_- \in M_b(R)$ on the negative Hodge summand. -/
  kodairaRight : Matrix (Fin b) (Fin b) R

/-- Extensionality for $\mu$-ordinary Hasse-Kodaira frames over $R$. -/
theorem hasseFrame_ext {R : Type*} [CommRing R] {a b : ℕ} {F₁ F₂ : HasseFrame R a b}
    (hh : F₁.hasseUnit = F₂.hasseUnit) (hL : F₁.kodairaLeft = F₂.kodairaLeft)
    (hR : F₁.kodairaRight = F₂.kodairaRight) :
    F₁ = F₂ := by
  cases F₁
  cases F₂
  simp only [HasseFrame.mk.injEq]
  exact ⟨hh, hL, hR⟩

/-- Invertibility condition $\det(A_+) \in R^\times$ and $\det(A_-) \in R^\times$ ensuring that
both Kodaira-Spencer matrices define $\mathrm{GL}_a(R) \times \mathrm{GL}_b(R)$ trivializations. -/
def IsKodairaInvertible {R : Type*} [CommRing R] {a b : ℕ} (F : HasseFrame R a b) : Prop :=
  IsUnit F.kodairaLeft.det ∧ IsUnit F.kodairaRight.det

/-- Integral Hasse-divided Kodaira-Spencer scaling factor
$h^{-r} (\det A_+ \cdot \det A_-)^r \in R$ for the $r$-th determinantal weight shift on the
$\mu$-ordinary locus. -/
def frameScale {R : Type*} [CommRing R] {a b : ℕ} (F : HasseFrame R a b) (r : ℕ) : R :=
  ((F.hasseUnit⁻¹ : Rˣ) : R) ^ r * (F.kodairaLeft.det * F.kodairaRight.det) ^ r

/-- Base change of a $\mu$-ordinary Hasse-Kodaira frame along a ring homomorphism $\pi : R \to+* S$
(such as reduction modulo $p^m$ on Witt rings). -/
def mapFrame {R S : Type*} [CommRing R] [CommRing S] {a b : ℕ}
    (π : R →+* S) (F : HasseFrame R a b) : HasseFrame S a b where
  hasseUnit := Units.map π.toMonoidHom F.hasseUnit
  kodairaLeft := π.mapMatrix F.kodairaLeft
  kodairaRight := π.mapMatrix F.kodairaRight

/-- At iteration order $r = 0$, the Hasse-Kodaira scaling factor equals $1$. -/
@[scoped simp]
theorem frameScale_zero {R : Type*} [CommRing R] {a b : ℕ} (F : HasseFrame R a b) :
    frameScale F 0 = 1 := by
  simp [frameScale]

/-- Multiplicativity of the Hasse-Kodaira scaling factor across iteration exponents $r + s$. -/
theorem frameScale_add {R : Type*} [CommRing R] {a b : ℕ} (F : HasseFrame R a b) (r s : ℕ) :
    frameScale F (r + s) = frameScale F r * frameScale F s := by
  unfold frameScale
  rw [pow_add, pow_add]
  ring

/-- When both Kodaira-Spencer matrices have invertible determinants, `frameScale F r` is a unit
in $R$ for every $r \in \mathbb{N}$. -/
theorem isUnit_frameScale {R : Type*} [CommRing R] {a b : ℕ} {F : HasseFrame R a b}
    (hF : IsKodairaInvertible F) (r : ℕ) :
    IsUnit (frameScale F r) := by
  unfold frameScale
  exact (Units.isUnit F.hasseUnit⁻¹).pow r |>.mul ((hF.1.mul hF.2).pow r)

/-- Functorial compatibility of `frameScale` with base-change homomorphisms $\pi : R \to+* S$. -/
theorem frameScale_mapFrame {R S : Type*} [CommRing R] [CommRing S] {a b : ℕ}
    (π : R →+* S) (F : HasseFrame R a b) (r : ℕ) :
    frameScale (mapFrame π F) r = π (frameScale F r) := by
  unfold frameScale mapFrame
  have hu : (((Units.map π.toMonoidHom F.hasseUnit)⁻¹ : Sˣ) : S) =
      π ((F.hasseUnit⁻¹ : Rˣ) : R) := by
    rw [← map_inv]
    rfl
  rw [hu, ← RingHom.map_det, ← RingHom.map_det]
  simp only [map_mul, map_pow]

/-- Base change along any ring homomorphism preserves Kodaira-Spencer determinant invertibility. -/
theorem isKodairaInvertible_mapFrame {R S : Type*} [CommRing R] [CommRing S] {a b : ℕ}
    (π : R →+* S) {F : HasseFrame R a b} (hF : IsKodairaInvertible F) :
    IsKodairaInvertible (mapFrame π F) := by
  unfold IsKodairaInvertible mapFrame
  dsimp only
  rw [← RingHom.map_det, ← RingHom.map_det]
  exact ⟨hF.1.map π, hF.2.map π⟩

/-- Non-scalar asymmetric $\mu$-ordinary Hasse-Kodaira frame of signature $(2, 2)$ over
$\mathbb{Z}/25\mathbb{Z}$ with Hasse unit $2 \in (\mathbb{Z}/25\mathbb{Z})^\times$. -/
def frameMod25 : HasseFrame (ZMod 25) 2 2 where
  hasseUnit := Units.mkOfMulEqOne 2 13 (by decide)
  kodairaLeft := Matrix.of ![![2, 1], ![3, 2]]
  kodairaRight := Matrix.of ![![3, 1], ![2, 1]]

/-- Non-scalar asymmetric $\mu$-ordinary Hasse-Kodaira frame of signature $(2, 2)$ over
$\mathbb{Z}/7\mathbb{Z}$ with Hasse unit $3 \in (\mathbb{Z}/7\mathbb{Z})^\times$. -/
def frameMod7 : HasseFrame (ZMod 7) 2 2 where
  hasseUnit := Units.mkOfMulEqOne 3 5 (by decide)
  kodairaLeft := Matrix.of ![![2, 3], ![1, 2]]
  kodairaRight := Matrix.of ![![3, 2], ![4, 3]]

/-- Non-scalar asymmetric integral $\mu$-ordinary Hasse-Kodaira frame of signature $(2, 2)$ over
$\mathbb{Z}$ with Hasse unit $-1 \in \mathbb{Z}^\times$. -/
def frameInt : HasseFrame ℤ 2 2 where
  hasseUnit := -1
  kodairaLeft := Matrix.of ![![2, 1], ![5, 3]]
  kodairaRight := Matrix.of ![![3, 2], ![4, 3]]

/-- Standalone Kodaira-Spencer invertibility for `frameMod25` over $\mathbb{Z}/25\mathbb{Z}$. -/
theorem isKodairaInvertible_frameMod25 : IsKodairaInvertible frameMod25 := by
  have hL : frameMod25.kodairaLeft.det = 1 := by decide
  have hR : frameMod25.kodairaRight.det = 1 := by decide
  exact ⟨hL ▸ isUnit_one, hR ▸ isUnit_one⟩

/-- Standalone Kodaira-Spencer invertibility for `frameMod7` over $\mathbb{Z}/7\mathbb{Z}$. -/
theorem isKodairaInvertible_frameMod7 : IsKodairaInvertible frameMod7 := by
  have hL : frameMod7.kodairaLeft.det = 1 := by decide
  have hR : frameMod7.kodairaRight.det = 1 := by decide
  exact ⟨hL ▸ isUnit_one, hR ▸ isUnit_one⟩

/-- Ground verification of Kodaira invertibility, scale $13 \in \mathbb{Z}/25\mathbb{Z}$, and
off-diagonal entries of `frameMod25`. -/
theorem frameMod25_properties :
    IsKodairaInvertible frameMod25 ∧ frameScale frameMod25 1 = 13 ∧
      frameMod25.kodairaLeft 0 1 = 1 ∧ frameMod25.kodairaRight 1 0 = 2 :=
  ⟨isKodairaInvertible_frameMod25, by decide, rfl, rfl⟩

/-- Ground verification of Kodaira invertibility, squared scale $4 \in \mathbb{Z}/7\mathbb{Z}$,
and off-diagonal entries of `frameMod7`. -/
theorem frameMod7_properties :
    IsKodairaInvertible frameMod7 ∧ frameScale frameMod7 2 = 4 ∧
      frameMod7.kodairaLeft 0 1 = 3 ∧ frameMod7.kodairaRight 1 0 = 4 :=
  ⟨isKodairaInvertible_frameMod7, by decide, rfl, rfl⟩

/-- Ground verification of `frameInt` and its modulo-$25$ base-change scale $24$. -/
theorem frameInt_reduction_mod25 :
    IsKodairaInvertible frameInt ∧
      frameScale (mapFrame (Int.castRingHom (ZMod 25)) frameInt) 1 = 24 ∧
      frameInt.kodairaLeft 1 0 = 5 ∧ frameInt.kodairaRight 0 1 = 2 := by
  have hL : frameInt.kodairaLeft.det = 1 := by decide
  have hR : frameInt.kodairaRight.det = 1 := by decide
  refine ⟨⟨hL ▸ isUnit_one, hR ▸ isUnit_one⟩, ?_, rfl, rfl⟩
  rw [frameScale_mapFrame]
  have hs : frameScale frameInt 1 = -1 := by decide
  rw [hs]
  decide

/-! ### Multivariate Invariant Derivations and Determinantal Theta Operators -/

/-- Logarithmic $q$-expansion Euler derivation $\theta_s = X_s \frac{\partial}{\partial X_s}$ on
multivariate formal power series `MvPowerSeries σ R`. -/
noncomputable def eulerDeriv {σ R : Type*} [CommRing R] (s : σ) :
    Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R) :=
  (MvPowerSeries.X s : MvPowerSeries σ R) • MvPowerSeries.pderiv (R := R) s

/-- Coefficient formula $\mathrm{coeff}_d(\theta_s f) = d(s) \cdot \mathrm{coeff}_d(f)$ for the
multivariate Euler derivation $\theta_s = X_s \partial_s$. -/
@[scoped simp]
theorem coeff_eulerDeriv {σ R : Type*} [CommRing R] (s : σ)
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (eulerDeriv s f) = (d s : R) * MvPowerSeries.coeff d f := by
  classical
  unfold eulerDeriv
  rw [smul_apply, smul_eq_mul, MvPowerSeries.X_def]
  cases hd : d s with
  | zero =>
    rw [MvPowerSeries.coeff_monomial_mul, ite_eq_right, Nat.cast_zero, zero_mul]
    intro hle
    have h1 : (1 : ℕ) ≤ 0 := by
      simpa [Finsupp.single_eq_same, hd] using hle s
    exact Nat.not_succ_le_zero 0 h1
  | succ k =>
    let e : σ →₀ ℕ := d.update s k
    have hde : d = Finsupp.single s 1 + e := by
      ext t
      by_cases hts : t = s
      · subst hts
        simp [e, hd, Nat.add_comm]
      · simp [e, hts]
    have hes : e s = k := by simp [e]
    rw [hde, MvPowerSeries.coeff_add_monomial_mul, one_mul, MvPowerSeries.coeff_pderiv,
      add_comm e (Finsupp.single s 1), hes, Nat.cast_succ]
    ring

/-- Leibniz product rule for the invariant derivation $\theta_s = X_s \partial_s$. -/
theorem eulerDeriv_leibniz {σ R : Type*} [CommRing R] (s : σ) (f g : MvPowerSeries σ R) :
    eulerDeriv s (f * g) = f * eulerDeriv s g + g * eulerDeriv s f := by
  simpa only [smul_eq_mul] using (eulerDeriv (R := R) s).leibniz f g

/-- Pairwise commutativity $\theta_s(\theta_t f) = \theta_t(\theta_s f)$ of multivariate Euler
derivations. -/
theorem eulerDeriv_comm {σ R : Type*} [CommRing R] (s t : σ) (f : MvPowerSeries σ R) :
    eulerDeriv s (eulerDeriv t f) = eulerDeriv t (eulerDeriv s f) := by
  ext d
  simp only [coeff_eulerDeriv]
  ring

/-- Ring-homomorphism functoriality of the multivariate Euler derivation $\theta_s$. -/
theorem map_eulerDeriv {σ R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (s : σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.map π (eulerDeriv s f) = eulerDeriv s (MvPowerSeries.map π f) := by
  ext d
  simp only [MvPowerSeries.coeff_map, coeff_eulerDeriv, map_mul, map_natCast]

/-- Polynomial differential weight-shift operator $\Theta_P$ associated to any polynomial
representation weight $P \in R[X_s]_{s \in \sigma}$, acting on the $d$-th Fourier coefficient by
evaluating $P$ at $s \mapsto d(s)$. -/
noncomputable def thetaPoly {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) :
    MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f d := MvPolynomial.eval (fun s ↦ (d s : R)) P * MvPowerSeries.coeff d f
  map_add' f g := by
    refine MvPowerSeries.ext fun d ↦ ?_
    change MvPolynomial.eval (fun s ↦ (d s : R)) P * MvPowerSeries.coeff d (f + g) =
      MvPolynomial.eval (fun s ↦ (d s : R)) P * MvPowerSeries.coeff d f +
        MvPolynomial.eval (fun s ↦ (d s : R)) P * MvPowerSeries.coeff d g
    rw [map_add, mul_add]
  map_smul' c f := by
    refine MvPowerSeries.ext fun d ↦ ?_
    change MvPolynomial.eval (fun s ↦ (d s : R)) P * MvPowerSeries.coeff d (c • f) =
      c * (MvPolynomial.eval (fun s ↦ (d s : R)) P * MvPowerSeries.coeff d f)
    rw [MvPowerSeries.coeff_smul]
    ring

/-- Coefficient evaluation formula for the polynomial weight-shift operator $\Theta_P$. -/
@[scoped simp]
theorem coeff_thetaPoly {σ R : Type*} [CommRing R] (P : MvPolynomial σ R)
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    MvPowerSeries.coeff d (thetaPoly P f) =
      MvPolynomial.eval (fun s ↦ (d s : R)) P * MvPowerSeries.coeff d f := rfl

/-- On generators $X_s$, $\Theta_{X_s}$ coincides with the Euler derivation $\theta_s$. -/
theorem thetaPoly_X {σ R : Type*} [CommRing R] (s : σ) (f : MvPowerSeries σ R) :
    thetaPoly (MvPolynomial.X s) f = eulerDeriv s f := by
  ext d
  simp only [coeff_thetaPoly, MvPolynomial.eval_X, coeff_eulerDeriv]

/-- On scalar constants $C(c)$, $\Theta_{C(c)}$ acts by scalar multiplication by $c$. -/
@[scoped simp]
theorem thetaPoly_C {σ R : Type*} [CommRing R] (c : R) (f : MvPowerSeries σ R) :
    thetaPoly (MvPolynomial.C c) f = c • f := by
  ext d
  simp only [coeff_thetaPoly, MvPolynomial.eval_C, MvPowerSeries.coeff_smul]

/-- Additivity $P \mapsto \Theta_P$ in the polynomial symbol $P$. -/
theorem thetaPoly_add {σ R : Type*} [CommRing R] (P Q : MvPolynomial σ R)
    (f : MvPowerSeries σ R) : thetaPoly (P + Q) f = thetaPoly P f + thetaPoly Q f := by
  ext d
  simp only [coeff_thetaPoly, map_add, add_mul]

/-- Multiplicativity $\Theta_{P Q}(f) = \Theta_P(\Theta_Q(f))$ of the polynomial calculus. -/
theorem thetaPoly_mul {σ R : Type*} [CommRing R] (P Q : MvPolynomial σ R)
    (f : MvPowerSeries σ R) : thetaPoly (P * Q) f = thetaPoly P (thetaPoly Q f) := by
  ext d
  simp only [coeff_thetaPoly, map_mul, mul_assoc]

/-- Helper commuting ring homomorphisms past polynomial evaluation at natural multi-indices. -/
private theorem eval_map_natIndex {σ R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (P : MvPolynomial σ R) (d : σ →₀ ℕ) :
    MvPolynomial.eval (fun s ↦ (d s : S)) (MvPolynomial.map π P) =
      π (MvPolynomial.eval (fun s ↦ (d s : R)) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p s hp => simp [map_mul, hp]

/-- Exact functoriality of $\Theta_P$ under arbitrary ring homomorphisms $\pi : R \to+* S$. -/
theorem map_thetaPoly {σ R S : Type*} [CommRing R] [CommRing S] (π : R →+* S)
    (P : MvPolynomial σ R) (f : MvPowerSeries σ R) :
    MvPowerSeries.map π (thetaPoly P f) =
      thetaPoly (MvPolynomial.map π P) (MvPowerSeries.map π f) := by
  ext d
  simp only [MvPowerSeries.coeff_map, coeff_thetaPoly, map_mul, eval_map_natIndex]

/-- Congruence preservation modulo any ideal $I \triangleleft R$: coefficientwise congruence
$f \equiv g \pmod{I}$ implies $\Theta_P(f) \equiv \Theta_P(g) \pmod{I}$. -/
theorem thetaPoly_congr_ideal {σ R : Type*} [CommRing R] (I : Ideal R) (P : MvPolynomial σ R)
    {f g : MvPowerSeries σ R} (hfg : ∀ d : σ →₀ ℕ, MvPowerSeries.coeff d (f - g) ∈ I)
    (d : σ →₀ ℕ) : MvPowerSeries.coeff d (thetaPoly P f - thetaPoly P g) ∈ I := by
  rw [← map_sub (thetaPoly P), coeff_thetaPoly]
  exact Ideal.mul_mem_left I _ (hfg d)

/-- Modulo-$p^m$ congruence preservation: if $p^m$ divides every Fourier coefficient of $f - g$,
then $p^m$ divides every Fourier coefficient of $\Theta_P(f) - \Theta_P(g)$. -/
theorem thetaPoly_dvd_sub_coeff {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) (p : R)
    (m : ℕ) {f g : MvPowerSeries σ R}
    (hfg : ∀ d : σ →₀ ℕ, p ^ m ∣ MvPowerSeries.coeff d (f - g)) (d : σ →₀ ℕ) :
    p ^ m ∣ MvPowerSeries.coeff d (thetaPoly P f - thetaPoly P g) := by
  rw [← map_sub (thetaPoly P), coeff_thetaPoly]
  exact dvd_mul_of_dvd_right (hfg d) _

/-- Generic $n \times n$ determinantal polynomial $\det(X_{i, j}) \in R[X_{i, j}]$ over $R$. -/
noncomputable def detPoly (R : Type*) [CommRing R] (n : ℕ) : MvPolynomial (Fin n × Fin n) R :=
  (Matrix.of fun i j : Fin n ↦ MvPolynomial.X (i, j)).det

/-- Eischen-Mantovan determinantal $q$-expansion weight-raising operator $\Theta_{\det}$ of matrix
rank $n$ over a commutative ring $R$. -/
noncomputable def thetaDet {R : Type*} [CommRing R] (n : ℕ) :
    MvPowerSeries (Fin n × Fin n) R →ₗ[R] MvPowerSeries (Fin n × Fin n) R :=
  thetaPoly (detPoly R n)

/-- Iterated determinantal weight-raising operator $\Theta_{\det}^{[r]}$ shifting parallel unitary
weights by $(\kappa^+ + r, \kappa^- + r)$. -/
noncomputable def thetaDetIter {R : Type*} [CommRing R] (n r : ℕ) :
    MvPowerSeries (Fin n × Fin n) R →ₗ[R] MvPowerSeries (Fin n × Fin n) R :=
  thetaPoly (detPoly R n ^ r)

/-- Evaluating `detPoly R n` on any matrix $N \in M_n(R)$ recovers $\det(N)$. -/
theorem eval_detPoly {R : Type*} [CommRing R] {n : ℕ} (N : Matrix (Fin n) (Fin n) R) :
    MvPolynomial.eval (fun s : Fin n × Fin n ↦ N s.1 s.2) (detPoly R n) = N.det := by
  unfold detPoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Base-change invariance of `detPoly` under any ring homomorphism $\pi : R \to+* S$. -/
theorem map_detPoly {R S : Type*} [CommRing R] [CommRing S] (π : R →+* S) (n : ℕ) :
    MvPolynomial.map π (detPoly R n) = detPoly S n := by
  unfold detPoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Coefficient formula for $\Theta_{\det}$ scaling the $d$-th mode by $\det(d_{i, j})$. -/
@[scoped simp]
theorem coeff_thetaDet {R : Type*} [CommRing R] (n : ℕ)
    (f : MvPowerSeries (Fin n × Fin n) R) (d : (Fin n × Fin n) →₀ ℕ) :
    MvPowerSeries.coeff d (thetaDet n f) =
      (Matrix.of fun i j : Fin n ↦ (d (i, j) : R)).det * MvPowerSeries.coeff d f := by
  unfold thetaDet
  rw [coeff_thetaPoly, ← eval_detPoly (Matrix.of fun i j : Fin n ↦ (d (i, j) : R))]
  rfl

/-- Coefficient formula $\mathrm{coeff}_d(\Theta_{\det}^{[r]} f) = \det(d_{i, j})^r \,
\mathrm{coeff}_d(f)$. -/
@[scoped simp]
theorem coeff_thetaDetIter {R : Type*} [CommRing R] (n r : ℕ)
    (f : MvPowerSeries (Fin n × Fin n) R) (d : (Fin n × Fin n) →₀ ℕ) :
    MvPowerSeries.coeff d (thetaDetIter n r f) =
      (Matrix.of fun i j : Fin n ↦ (d (i, j) : R)).det ^ r * MvPowerSeries.coeff d f := by
  unfold thetaDetIter
  rw [coeff_thetaPoly, map_pow, ← eval_detPoly (Matrix.of fun i j : Fin n ↦ (d (i, j) : R))]
  rfl

/-- At iteration order $r = 0$, $\Theta_{\det}^{[0]}$ is the identity on formal series. -/
@[scoped simp]
theorem thetaDetIter_zero {R : Type*} [CommRing R] (n : ℕ)
    (f : MvPowerSeries (Fin n × Fin n) R) : thetaDetIter n 0 f = f := by
  ext d
  simp [coeff_thetaDetIter]

/-- Stepwise recursion $\Theta_{\det}^{[r + 1]}(f) = \Theta_{\det}(\Theta_{\det}^{[r]}(f))$. -/
theorem thetaDetIter_succ {R : Type*} [CommRing R] (n r : ℕ)
    (f : MvPowerSeries (Fin n × Fin n) R) :
    thetaDetIter n (r + 1) f = thetaDet n (thetaDetIter n r f) := by
  unfold thetaDetIter thetaDet
  rw [pow_succ', thetaPoly_mul]

/-- Exact eigenvalue action of $\Theta_{\det}^{[r]}$ on Fourier monomials $c \cdot q^\nu$. -/
theorem thetaDetIter_monomial {R : Type*} [CommRing R] (n r : ℕ)
    (ν : (Fin n × Fin n) →₀ ℕ) (c : R) :
    thetaDetIter n r (MvPowerSeries.monomial ν c) =
      MvPowerSeries.monomial ν ((Matrix.of fun i j : Fin n ↦ (ν (i, j) : R)).det ^ r * c) := by
  classical
  ext d
  rw [coeff_thetaDetIter, MvPowerSeries.coeff_monomial, MvPowerSeries.coeff_monomial]
  split_ifs with hd
  · subst hd
    rfl
  · exact mul_zero _

/-- Ring-homomorphism functoriality of $\Theta_{\det}^{[r]}$ under $\pi : R \to+* S$. -/
theorem map_thetaDetIter {R S : Type*} [CommRing R] [CommRing S] (π : R →+* S) (n r : ℕ)
    (f : MvPowerSeries (Fin n × Fin n) R) :
    MvPowerSeries.map π (thetaDetIter n r f) = thetaDetIter n r (MvPowerSeries.map π f) := by
  ext d
  simp only [MvPowerSeries.coeff_map, coeff_thetaDetIter, map_mul, map_pow]
  congr 2
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Mu-ordinary Hasse-divided determinantal operator $\Theta_{\det, F}^{[r]} =
\sigma_F(r) \Theta_{\det}^{[r]}$. -/
noncomputable def hasseThetaDet {R : Type*} [CommRing R] {n : ℕ}
    (F : HasseFrame R n n) (r : ℕ) :
    MvPowerSeries (Fin n × Fin n) R →ₗ[R] MvPowerSeries (Fin n × Fin n) R where
  toFun f := frameScale F r • thetaDetIter n r f
  map_add' f g := by rw [map_add, smul_add]
  map_smul' c f := by
    rw [map_smul, smul_comm]
    rfl

/-- Coefficient formula for the $\mu$-ordinary Hasse-divided operator `hasseThetaDet`. -/
@[scoped simp]
theorem coeff_hasseThetaDet {R : Type*} [CommRing R] {n : ℕ}
    (F : HasseFrame R n n) (r : ℕ) (f : MvPowerSeries (Fin n × Fin n) R)
    (d : (Fin n × Fin n) →₀ ℕ) :
    MvPowerSeries.coeff d (hasseThetaDet F r f) =
      frameScale F r * (Matrix.of fun i j : Fin n ↦ (d (i, j) : R)).det ^ r *
        MvPowerSeries.coeff d f := by
  simp only [hasseThetaDet, LinearMap.coe_mk, AddHom.coe_mk, MvPowerSeries.coeff_smul,
    coeff_thetaDetIter, mul_assoc]

/-- Base-change compatibility of `hasseThetaDet` under ring homomorphisms $\pi : R \to+* S$. -/
theorem map_hasseThetaDet {R S : Type*} [CommRing R] [CommRing S] {n : ℕ} (π : R →+* S)
    (F : HasseFrame R n n) (r : ℕ) (f : MvPowerSeries (Fin n × Fin n) R) :
    MvPowerSeries.map π (hasseThetaDet F r f) =
      hasseThetaDet (mapFrame π F) r (MvPowerSeries.map π f) := by
  ext d
  simp only [MvPowerSeries.coeff_map, coeff_hasseThetaDet, map_mul, map_pow, frameScale_mapFrame]
  congr 3
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp

/-- Modulo-$p^m$ congruence preservation under division by $h^r$ when $h \in R^\times$. -/
theorem hasseThetaDet_dvd_sub_coeff {R : Type*} [CommRing R] {n : ℕ} (F : HasseFrame R n n)
    (r : ℕ) (p : R) (m : ℕ) {f g : MvPowerSeries (Fin n × Fin n) R}
    (hfg : ∀ d : (Fin n × Fin n) →₀ ℕ, p ^ m ∣ MvPowerSeries.coeff d (f - g))
    (d : (Fin n × Fin n) →₀ ℕ) :
    p ^ m ∣ MvPowerSeries.coeff d (hasseThetaDet F r f - hasseThetaDet F r g) := by
  rw [← map_sub (hasseThetaDet F r), coeff_hasseThetaDet]
  exact dvd_mul_of_dvd_right (hfg d) _

/-! ### Serre-Tate Cayley-Capelli Partial Differential Determinant -/

/-- Pairwise commutativity $\partial_s(\partial_t f) = \partial_t(\partial_s f)$ of formal
partial derivations. -/
theorem mvPDeriv_comm {σ R : Type*} [CommRing R] (s t : σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.pderiv s (MvPowerSeries.pderiv t f) =
      MvPowerSeries.pderiv t (MvPowerSeries.pderiv s f) := by
  classical
  by_cases hst : s = t
  · subst hst
    rfl
  · ext d
    rw [MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv,
      MvPowerSeries.coeff_pderiv, MvPowerSeries.coeff_pderiv]
    have h1 : ((d + Finsupp.single s 1 : σ →₀ ℕ) t) = d t := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hst), add_zero]
    have h2 : ((d + Finsupp.single t 1 : σ →₀ ℕ) s) = d s := by
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne hst, add_zero]
    have h3 : d + Finsupp.single s 1 + Finsupp.single t 1 =
        d + Finsupp.single t 1 + Finsupp.single s 1 := by
      rw [add_assoc, add_assoc, add_comm (Finsupp.single s 1)]
    rw [h1, h2, h3]
    ring

/-- Ring-homomorphism functoriality of formal partial derivations on `MvPowerSeries σ R`. -/
theorem map_mvPDeriv {σ R S : Type*} [CommRing R] [CommRing S] (π : R →+* S) (s : σ)
    (f : MvPowerSeries σ R) :
    MvPowerSeries.map π (MvPowerSeries.pderiv s f) =
      MvPowerSeries.pderiv s (MvPowerSeries.map π f) := by
  ext d
  simp only [MvPowerSeries.coeff_map, MvPowerSeries.coeff_pderiv, map_mul, map_add,
    map_natCast, map_one]

/-- Additivity of a folded formal partial derivative chain along `s : Fin m → σ`. -/
private theorem foldl_pderiv_add {σ R : Type*} [CommRing R] {m : ℕ}
    (s : Fin m → σ) (f g : MvPowerSeries σ R) :
    Fin.foldl m (fun h i ↦ MvPowerSeries.pderiv (s i) h) (f + g) =
      Fin.foldl m (fun h i ↦ MvPowerSeries.pderiv (s i) h) f +
        Fin.foldl m (fun h i ↦ MvPowerSeries.pderiv (s i) h) g := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, Fin.foldl_succ_last,
      ih (fun i ↦ s i.castSucc), map_add]

/-- Scalar-multiplication linearity of a folded formal partial derivative chain. -/
private theorem foldl_pderiv_smul {σ R : Type*} [CommRing R] {m : ℕ}
    (s : Fin m → σ) (c : R) (f : MvPowerSeries σ R) :
    Fin.foldl m (fun h i ↦ MvPowerSeries.pderiv (s i) h) (c • f) =
      c • Fin.foldl m (fun h i ↦ MvPowerSeries.pderiv (s i) h) f := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, ih (fun i ↦ s i.castSucc),
      (MvPowerSeries.pderiv (R := R) (s (Fin.last k))).map_smul]

/-- Ring-homomorphism compatibility of a folded formal partial derivative chain. -/
private theorem map_foldl_pderiv {σ R S : Type*} [CommRing R] [CommRing S] {m : ℕ}
    (π : R →+* S) (s : Fin m → σ) (f : MvPowerSeries σ R) :
    MvPowerSeries.map π (Fin.foldl m (fun h i ↦ MvPowerSeries.pderiv (s i) h) f) =
      Fin.foldl m (fun h i ↦ MvPowerSeries.pderiv (s i) h) (MvPowerSeries.map π f) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last, map_mvPDeriv, ih (fun i ↦ s i.castSucc)]

/-- Serre-Tate Cayley-Capelli determinantal partial differential operator
$\partial_{\det} = \sum_{\sigma \in S_n} \mathrm{sign}(\sigma)\,
\partial_{n - 1, \sigma(n - 1)} \cdots \partial_{0, \sigma(0)}$ acting on
`MvPowerSeries (Fin n × Fin n) R`. -/
noncomputable def cayleyDet {R : Type*} [CommRing R] (n : ℕ) :
    MvPowerSeries (Fin n × Fin n) R →ₗ[R] MvPowerSeries (Fin n × Fin n) R where
  toFun f :=
    ∑ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ • Fin.foldl n (fun h i ↦ MvPowerSeries.pderiv (i, σ i) h) f
  map_add' f g := by
    simp only [foldl_pderiv_add (fun i ↦ (i, _)), smul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [foldl_pderiv_smul (fun i ↦ (i, _)), RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [smul_comm]

/-- Base-change functoriality of the Serre-Tate determinantal operator `cayleyDet` along any
ring homomorphism $\pi : R \to+* S$. -/
theorem map_cayleyDet {R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (n : ℕ) (f : MvPowerSeries (Fin n × Fin n) R) :
    MvPowerSeries.map π (cayleyDet n f) = cayleyDet n (MvPowerSeries.map π f) := by
  simp only [cayleyDet, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, Units.smul_def, zsmul_eq_mul, zsmul_eq_mul, map_mul, map_intCast,
    map_foldl_pderiv π (fun i ↦ (i, σ i)) f]

/-- Explicit $2 \times 2$ expansion $\partial_{\det}(f) = \partial_{1,1}\partial_{0,0} f -
\partial_{1,0}\partial_{0,1} f$ of the Serre-Tate determinantal operator. -/
theorem cayleyDet_two_apply {R : Type*} [CommRing R]
    (f : MvPowerSeries (Fin 2 × Fin 2) R) :
    cayleyDet 2 f =
      MvPowerSeries.pderiv (1, 1) (MvPowerSeries.pderiv (0, 0) f) -
        MvPowerSeries.pderiv (1, 0) (MvPowerSeries.pderiv (0, 1) f) := by
  simp only [cayleyDet, LinearMap.coe_mk, AddHom.coe_mk]
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hs : Equiv.Perm.sign (Equiv.swap (0 : Fin 2) 1) = -1 := by decide
  have hsw0 : Equiv.swap (0 : Fin 2) 1 0 = 1 := by decide
  have hsw1 : Equiv.swap (0 : Fin 2) 1 1 = 0 := by decide
  rw [huniv, Finset.sum_pair hne, Equiv.Perm.sign_one, one_smul, hs, Units.neg_smul, one_smul]
  simp only [Fin.foldl_succ_last, Fin.foldl_zero, Fin.last, Equiv.Perm.coe_one, id_eq]
  have h0 : Fin.castSucc ⟨0, Nat.zero_lt_one⟩ = (0 : Fin 2) := rfl
  have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
  rw [h0, h1, hsw0, hsw1, sub_eq_add_neg]

/-- Product of $n$ linear Serre-Tate row forms $\prod_i \sum_j N_{i, j} T_{i, j}$ associated to a
coefficient matrix $N \in M_n(R)$. -/
noncomputable def rowFormProd {R : Type*} [CommRing R] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) R) : MvPowerSeries (Fin n × Fin n) R :=
  ∏ i : Fin n, ∑ j : Fin n, MvPowerSeries.C (N i j) * MvPowerSeries.X (i, j)

/-- Helper linear row form $\sum_{j} N_{i, j} X_{i, j}$ for row $i$. -/
private noncomputable def rowLin {R : Type*} [CommRing R] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) R) (i : Fin n) : MvPowerSeries (Fin n × Fin n) R :=
  ∑ j : Fin n, MvPowerSeries.C (N i j) * MvPowerSeries.X (i, j)

/-- Partial derivative of `rowLin N i` with respect to $X_{a, b}$ when $i = a$. -/
private theorem pderiv_rowLin_same {R : Type*} [CommRing R] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) R) (a b : Fin n) :
    MvPowerSeries.pderiv (a, b) (rowLin N a) = MvPowerSeries.C (N a b) := by
  unfold rowLin
  rw [map_sum, Finset.sum_eq_single b]
  · rw [Derivation.leibniz, MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_C,
      smul_zero, add_zero, smul_eq_mul, mul_one]
  · intro j _ hjb
    have hne : (a, j) ≠ (a, b) := fun h ↦ hjb (Prod.mk.inj h).2
    rw [Derivation.leibniz, MvPowerSeries.pderiv_X_of_ne hne, MvPowerSeries.pderiv_C,
      smul_zero, smul_zero, add_zero]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

/-- Partial derivative of `rowLin N i` with respect to $X_{a, b}$ vanishes when $i \ne a$. -/
private theorem pderiv_rowLin_of_ne {R : Type*} [CommRing R] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) R) {i a : Fin n} (hia : i ≠ a) (b : Fin n) :
    MvPowerSeries.pderiv (a, b) (rowLin N i) = 0 := by
  unfold rowLin
  rw [map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hne : (i, j) ≠ (a, b) := fun h ↦ hia (Prod.mk.inj h).1
  rw [Derivation.leibniz, MvPowerSeries.pderiv_X_of_ne hne, MvPowerSeries.pderiv_C,
    smul_zero, smul_zero, add_zero]

/-- Any partial derivative in row $a$ annihilates a product over a subset of rows avoiding $a$. -/
private theorem pderiv_prod_rows_eq_zero {R : Type*} [CommRing R] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) R) (a b : Fin n) (s : Finset (Fin n))
    (hs : ∀ i ∈ s, i ≠ a) :
    MvPowerSeries.pderiv (a, b) (∏ i ∈ s, rowLin N i) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.prod_insert hxt, Derivation.leibniz,
      pderiv_rowLin_of_ne N (hs x (Finset.mem_insert_self x t)) b,
      ih (fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)),
      smul_zero, smul_zero, add_zero]

/-- Inductive evaluation of the first $k$ partial derivatives of `rowFormProd N` along $\sigma$. -/
private theorem foldl_pderiv_prod_sdiff {R : Type*} [CommRing R] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) R) (σ : Fin n → Fin n) :
    ∀ (k : ℕ) (hk : k ≤ n),
      Fin.foldl k (fun h (i : Fin k) ↦
        MvPowerSeries.pderiv (⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
          σ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) h)
        (∏ m : Fin n, rowLin N m) =
      MvPowerSeries.C (∏ i : Fin k,
        N ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ (σ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩)) *
        ∏ m ∈ Finset.univ.filter (fun m : Fin n ↦ k ≤ m.val), rowLin N m
  | 0, _ => by
    have hfilt : Finset.univ.filter (fun m : Fin n ↦ 0 ≤ m.val) = Finset.univ := by
      ext m
      simp
    rw [Fin.foldl_zero, Fin.prod_univ_zero, map_one, one_mul, hfilt]
  | k + 1, hk => by
    rw [Fin.foldl_succ_last]
    have hprev := foldl_pderiv_prod_sdiff N σ k (Nat.le_of_succ_le hk)
    have hfun : (fun (h : MvPowerSeries (Fin n × Fin n) R) (i : Fin k) ↦
        MvPowerSeries.pderiv (⟨(i.castSucc).val, lt_of_lt_of_le i.castSucc.isLt hk⟩,
          σ ⟨(i.castSucc).val, lt_of_lt_of_le i.castSucc.isLt hk⟩) h) =
      (fun (h : MvPowerSeries (Fin n × Fin n) R) (i : Fin k) ↦
        MvPowerSeries.pderiv (⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩,
          σ ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩) h) := by
      funext h i
      simp only [Fin.val_castSucc]
    rw [hfun, hprev]
    let xk : Fin n := ⟨k, hk⟩
    have hsplit : Finset.univ.filter (fun m : Fin n ↦ k ≤ m.val) =
        insert xk (Finset.univ.filter (fun m : Fin n ↦ k + 1 ≤ m.val)) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hm
        rcases eq_or_lt_of_le hm with heq | hlt
        · left
          exact Fin.ext heq.symm
        · right
          exact hlt
      · rintro (rfl | hm)
        · exact le_rfl
        · exact Nat.le_of_succ_le hm
    have hnotmem : xk ∉ Finset.univ.filter (fun m : Fin n ↦ k + 1 ≤ m.val) := by
      simp [xk]
    have hlast : (⟨(Fin.last k).val, lt_of_lt_of_le (Fin.last k).isLt hk⟩ : Fin n) = xk := rfl
    rw [hlast, hsplit, Finset.prod_insert hnotmem, ← MvPowerSeries.smul_eq_C_mul,
      (MvPowerSeries.pderiv (R := R) (xk, σ xk)).map_smul,
      Derivation.leibniz, pderiv_rowLin_same,
      pderiv_prod_rows_eq_zero N xk (σ xk) _ (by
        intro m hm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
        intro hmx
        have hv : m.val = k := congrArg Fin.val hmx
        omega),
      smul_zero, zero_add, smul_eq_mul, MvPowerSeries.smul_eq_C_mul]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, map_mul]
    ring

/-- Cayley's determinantal identity on Serre-Tate series: applying $\partial_{\det}$ to the product
of linear row forms $\prod_{i=0}^{n-1} \sum_{j=0}^{n-1} N_{i, j} T_{i, j}$ recovers the constant
series $\det(N)$ over any commutative ring $R$. -/
theorem cayleyDet_rowFormProd {R : Type*} [CommRing R] {n : ℕ}
    (N : Matrix (Fin n) (Fin n) R) :
    cayleyDet n (rowFormProd N) = MvPowerSeries.C N.det := by
  simp only [cayleyDet, LinearMap.coe_mk, AddHom.coe_mk]
  let CMap : R →+* MvPowerSeries (Fin n × Fin n) R := MvPowerSeries.C
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      Equiv.Perm.sign σ •
          Fin.foldl n (fun h i ↦ MvPowerSeries.pderiv (i, σ i) h) (rowFormProd N) =
        CMap ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, N.transpose (σ i) i) := by
    intro σ
    have hfull := foldl_pderiv_prod_sdiff N σ n le_rfl
    have hemp : Finset.univ.filter (fun m : Fin n ↦ n ≤ m.val) = ∅ := by
      ext m
      simp [Nat.not_le_of_gt m.isLt]
    rw [hemp, Finset.prod_empty, mul_one] at hfull
    change Equiv.Perm.sign σ •
        Fin.foldl n (fun h i ↦ MvPowerSeries.pderiv (i, σ i) h) (∏ m : Fin n, rowLin N m) = _
    rw [hfull, Units.smul_def, zsmul_eq_mul]
    change (Equiv.Perm.sign σ : ℤ) * CMap (∏ i : Fin n, N i (σ i)) =
      CMap ((Equiv.Perm.sign σ : ℤ) * ∏ i : Fin n, N.transpose (σ i) i)
    rw [← map_intCast CMap, ← map_mul]
    rfl
  simp only [hterm, ← map_sum]
  congr 1
  rw [← Matrix.det_apply', Matrix.det_transpose]

/-! ### Multivariate and Univariate $U_p$, Frobenius $V_p$, and $p$-Depletion -/

/-- Multivariate index-dividing operator $U_p$ on `MvPowerSeries σ R`, extracting coefficients
at $p$-scaled multi-indices $p \cdot d$. -/
noncomputable def mvUp {σ R : Type*} [CommRing R] (p : ℕ) :
    MvPowerSeries σ R →ₗ[R] MvPowerSeries σ R where
  toFun f d := MvPowerSeries.coeff (p • d) f
  map_add' f g := by
    refine MvPowerSeries.ext fun d ↦ ?_
    change MvPowerSeries.coeff (p • d) (f + g) =
      MvPowerSeries.coeff (p • d) f + MvPowerSeries.coeff (p • d) g
    exact map_add _ f g
  map_smul' c f := by
    refine MvPowerSeries.ext fun d ↦ ?_
    change MvPowerSeries.coeff (p • d) (c • f) = c * MvPowerSeries.coeff (p • d) f
    exact MvPowerSeries.coeff_smul f (p • d) c

/-- Coefficient formula $\mathrm{coeff}_d(U_p f) = \mathrm{coeff}_{p \cdot d}(f)$ for `mvUp`. -/
@[scoped simp]
theorem coeff_mvUp {σ R : Type*} [CommRing R] (p : ℕ) (f : MvPowerSeries σ R)
    (d : σ →₀ ℕ) : MvPowerSeries.coeff d (mvUp p f) = MvPowerSeries.coeff (p • d) f := rfl

/-- Rank-$n$ determinantal scaling law $U_p(\Theta_{\det} f) = p^n \cdot \Theta_{\det}(U_p f)$ on
$n \times n$ matrix-indexed formal Fourier series. -/
theorem mvUp_thetaDet {R : Type*} [CommRing R] (n p : ℕ)
    (f : MvPowerSeries (Fin n × Fin n) R) :
    mvUp p (thetaDet n f) = (p : R) ^ n • thetaDet n (mvUp p f) := by
  ext d
  rw [coeff_mvUp, coeff_thetaDet, MvPowerSeries.coeff_smul, coeff_thetaDet, coeff_mvUp]
  have hmat : (Matrix.of fun i j : Fin n ↦ (((p • d) (i, j) : ℕ) : R)) =
      (p : R) • Matrix.of fun i j : Fin n ↦ (d (i, j) : R) := by
    ext i j
    simp [Finsupp.smul_apply, smul_eq_mul]
  rw [hmat, Matrix.det_smul, Fintype.card_fin, mul_assoc]

/-- Univariate Atkin operator $U_p$ on `PowerSeries R` defined by $(U_p f)_m = f_{p m}$. -/
noncomputable def upOp {R : Type*} [CommRing R] (p : ℕ) :
    PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun m ↦ PowerSeries.coeff (p * m) f
  map_add' f g := PowerSeries.ext fun m ↦ by simp only [PowerSeries.coeff_mk, map_add]
  map_smul' c f := PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, RingHom.id_apply]

/-- Univariate Frobenius operator $V_p$ on `PowerSeries R` with guarded division $m / p$. -/
noncomputable def vpOp {R : Type*} [CommRing R] (p : ℕ) :
    PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := PowerSeries.mk fun m ↦ if p ∣ m then PowerSeries.coeff (m / p) f else 0
  map_add' f g := PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, map_add]
    split_ifs with h
    · rfl
    · simp
  map_smul' c f := PowerSeries.ext fun m ↦ by
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_smul, RingHom.id_apply, smul_eq_mul]
    split_ifs with h
    · rfl
    · simp

/-- Univariate $p$-depletion projector $f^{[p]} = f - V_p(U_p(f))$ annihilating all Fourier modes
whose index is divisible by $p$. -/
noncomputable def pDeplete {R : Type*} [CommRing R] (p : ℕ) :
    PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := f - vpOp p (upOp p f)
  map_add' f g := by
    simp only [map_add]
    abel
  map_smul' c f := by simp only [map_smul, RingHom.id_apply, smul_sub]

/-- Coefficient formula $\mathrm{coeff}_m(U_p f) = \mathrm{coeff}_{p m}(f)$. -/
@[scoped simp]
theorem coeff_upOp {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (upOp p f) = PowerSeries.coeff (p * m) f :=
  PowerSeries.coeff_mk m (fun k ↦ PowerSeries.coeff (p * k) f)

/-- Coefficient formula $\mathrm{coeff}_{p m}(V_p f) = \mathrm{coeff}_m(f)$ for $p > 0$. -/
theorem coeff_vpOp_mul {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)
    (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff (p * m) (vpOp p f) = PowerSeries.coeff m f := by
  unfold vpOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, dvd_mul_right, ↓reduceIte,
    Nat.mul_div_right m hp]

/-- Vanishing $\mathrm{coeff}_m(V_p f) = 0$ at indices $m$ not divisible by $p$. -/
theorem coeff_vpOp_of_not_dvd {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R)
    {m : ℕ} (hm : ¬ p ∣ m) :
    PowerSeries.coeff m (vpOp p f) = 0 := by
  unfold vpOp
  simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, hm, ↓reduceIte]

/-- Action of Frobenius $V_p$ on monomial powers $X^m \mapsto X^{p m}$ for $p > 0$. -/
theorem vpOp_X_pow {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    vpOp p ((PowerSeries.X : PowerSeries R) ^ m) = (PowerSeries.X : PowerSeries R) ^ (p * m) := by
  ext n
  by_cases hpn : p ∣ n
  · rcases hpn with ⟨k, rfl⟩
    rw [coeff_vpOp_mul hp, PowerSeries.coeff_X_pow, PowerSeries.coeff_X_pow]
    simp [Nat.mul_left_cancel_iff hp]
  · rw [coeff_vpOp_of_not_dvd p _ hpn, PowerSeries.coeff_X_pow, eq_comm, ite_eq_right_iff]
    rintro rfl
    exact absurd (dvd_mul_right p m) hpn

/-- Exact section identity $U_p(V_p(f)) = f$ for every $p > 0$. -/
@[scoped simp]
theorem upOp_vpOp {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (f : PowerSeries R) :
    upOp p (vpOp p f) = f := by
  ext m
  rw [coeff_upOp, coeff_vpOp_mul hp]

/-- Injectivity of the Frobenius operator $V_p$ on `PowerSeries R` for $p > 0$. -/
theorem vpOp_injective {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) :
    Function.Injective (vpOp (R := R) p) := by
  intro f g hfg
  rw [← upOp_vpOp hp f, hfg, upOp_vpOp hp g]

/-- Coefficient characterization of $p$-depletion: $(f^{[p]})_m = 0$ if $p \mid m$ and $f_m$
otherwise, for $p > 0$. -/
theorem coeff_pDeplete {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)
    (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (pDeplete p f) = if p ∣ m then 0 else PowerSeries.coeff m f := by
  unfold pDeplete
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sub]
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨k, rfl⟩
    rw [ite_eq_left (dvd_mul_right p k), coeff_vpOp_mul hp, coeff_upOp, sub_self]
  · rw [ite_eq_right hpm, coeff_vpOp_of_not_dvd p _ hpm, sub_zero]

/-- Idempotence $(f^{[p]})^{[p]} = f^{[p]}$ of the $p$-depletion projector for $p > 0$. -/
@[scoped simp]
theorem pDeplete_idem {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (f : PowerSeries R) :
    pDeplete p (pDeplete p f) = pDeplete p f := by
  ext m
  rw [coeff_pDeplete hp, coeff_pDeplete hp]
  split_ifs with hpm
  · rfl
  · rfl

/-- Exact kernel property $U_p(f^{[p]}) = 0$ for every $p > 0$. -/
@[scoped simp]
theorem upOp_pDeplete {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (f : PowerSeries R) :
    upOp p (pDeplete p f) = 0 := by
  ext m
  rw [coeff_upOp, coeff_pDeplete hp, ite_eq_left (dvd_mul_right p m), map_zero]

/-- Fixed-point characterization of $p$-depletion: $f^{[p]} = f$ if and only if $U_p(f) = 0$. -/
theorem pDeplete_eq_self_iff {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p)
    (f : PowerSeries R) : pDeplete p f = f ↔ upOp p f = 0 := by
  refine ⟨fun hf ↦ by rw [← hf, upOp_pDeplete hp], fun huf ↦ ?_⟩
  unfold pDeplete
  simp only [LinearMap.coe_mk, AddHom.coe_mk, huf, map_zero, sub_zero]

/-- Univariate Ramanujan-Atkin-Serre $q$-expansion weight-raising derivation
$\Theta = X \frac{d}{dX}$ on `PowerSeries R`. -/
noncomputable def qTheta {R : Type*} [CommRing R] :
    Derivation R (PowerSeries R) (PowerSeries R) :=
  (PowerSeries.X : PowerSeries R) • PowerSeries.derivative (R := R)

/-- Iterated univariate weight-raising operator $\Theta^{[r]}$ on `PowerSeries R`. -/
noncomputable def qThetaIter {R : Type*} [CommRing R] (r : ℕ) :
    PowerSeries R →ₗ[R] PowerSeries R :=
  ((qTheta (R := R)).toLinearMap) ^ r

/-- Coefficient formula $\mathrm{coeff}_m(\Theta f) = m \cdot \mathrm{coeff}_m(f)$. -/
@[scoped simp]
theorem coeff_qTheta {R : Type*} [CommRing R] (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (qTheta f) = (m : R) * PowerSeries.coeff m f := by
  unfold qTheta
  rw [smul_apply, smul_eq_mul]
  cases m with
  | zero =>
    rw [Nat.cast_zero, zero_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
      PowerSeries.constantCoeff_X, zero_mul]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, Nat.cast_succ]
    ring

/-- Coefficient formula $\mathrm{coeff}_m(\Theta^{[r]} f) = m^r \cdot \mathrm{coeff}_m(f)$ for
iterated weight shifts. -/
@[scoped simp]
theorem coeff_qThetaIter {R : Type*} [CommRing R] (r : ℕ) (f : PowerSeries R) (m : ℕ) :
    PowerSeries.coeff m (qThetaIter r f) = (m : R) ^ r * PowerSeries.coeff m f := by
  induction r with
  | zero => simp [qThetaIter]
  | succ k ih =>
    have hstep : qThetaIter (k + 1) f = qTheta (qThetaIter k f) := by
      unfold qThetaIter
      rw [pow_succ']
      rfl
    rw [hstep, coeff_qTheta, ih]
    ring

/-- Functoriality of $\Theta$ under ring homomorphisms $\pi : R \to+* S$ on `PowerSeries`. -/
theorem map_qTheta {R S : Type*} [CommRing R] [CommRing S]
    (π : R →+* S) (f : PowerSeries R) :
    PowerSeries.map π (qTheta f) = qTheta (PowerSeries.map π f) := by
  ext m
  simp only [PowerSeries.coeff_map, coeff_qTheta, map_mul, map_natCast]

/-- Exact intertwining $\Theta(V_p(f)) = p \cdot V_p(\Theta(f))$ for $p > 0$. -/
theorem qTheta_vpOp {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (f : PowerSeries R) :
    qTheta (vpOp p f) = (p : R) • vpOp p (qTheta f) := by
  ext m
  rw [coeff_qTheta, PowerSeries.coeff_smul, smul_eq_mul]
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨k, rfl⟩
    rw [coeff_vpOp_mul hp, coeff_vpOp_mul hp, coeff_qTheta, Nat.cast_mul]
    ring
  · rw [coeff_vpOp_of_not_dvd p _ hpm, coeff_vpOp_of_not_dvd p _ hpm, mul_zero, mul_zero]

/-- Exact intertwining $U_p(\Theta(f)) = p \cdot \Theta(U_p(f))$ over any commutative ring $R$. -/
theorem upOp_qTheta {R : Type*} [CommRing R] (p : ℕ) (f : PowerSeries R) :
    upOp p (qTheta f) = (p : R) • qTheta (upOp p f) := by
  ext m
  rw [coeff_upOp, coeff_qTheta, PowerSeries.coeff_smul, smul_eq_mul, coeff_qTheta, coeff_upOp,
    Nat.cast_mul]
  ring

/-- Exact commutation $(\Theta f)^{[p]} = \Theta(f^{[p]})$ of $\Theta$ with $p$-depletion for
every $p > 0$. -/
theorem pDeplete_qTheta {R : Type*} [CommRing R] {p : ℕ} (hp : 0 < p) (f : PowerSeries R) :
    pDeplete p (qTheta f) = qTheta (pDeplete p f) := by
  ext m
  rw [coeff_pDeplete hp, coeff_qTheta, coeff_qTheta, coeff_pDeplete hp]
  split_ifs with hpm
  · simp
  · rfl

/-! ### Kernel Killing on $p$-Depleted Series and Prime-to-$p$ Hecke Commutation -/

/-- In characteristic $p > 0$, $\Theta$ annihilates the entire image of Frobenius $V_p$. -/
theorem qTheta_vpOp_charP {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : 0 < p) (f : PowerSeries R) : qTheta (vpOp p f) = 0 := by
  rw [qTheta_vpOp hp, CharP.cast_eq_zero, zero_smul]

/-- In characteristic $p$, every $\Theta$-image lies in the kernel of $U_p$. -/
theorem upOp_qTheta_charP {R : Type*} [CommRing R] (p : ℕ) [CharP R p]
    (f : PowerSeries R) : upOp p (qTheta f) = 0 := by
  rw [upOp_qTheta, CharP.cast_eq_zero, zero_smul]

/-- In characteristic $p > 0$, $\Theta(f^{[p]}) = \Theta(f)$ so $\Theta(f)$ is automatically
$p$-depleted. -/
theorem qTheta_pDeplete_charP {R : Type*} [CommRing R] {p : ℕ} [CharP R p]
    (hp : 0 < p) (f : PowerSeries R) : qTheta (pDeplete p f) = qTheta f := by
  unfold pDeplete
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sub, qTheta_vpOp_charP hp, sub_zero]

/-- Kernel-killing on $p$-depleted formal expansions over a field $k$ of characteristic $p$:
if $U_p(f) = 0$ and $\Theta(f) = 0$, then $f = 0$. -/
theorem qTheta_eq_zero_of_pDepleted {k : Type*} [Field k] {p : ℕ} [CharP k p]
    {f : PowerSeries k} (hdep : upOp p f = 0) (hth : qTheta f = 0) : f = 0 := by
  ext m
  rw [map_zero]
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨d, rfl⟩
    simpa only [coeff_upOp, map_zero] using congr_arg (PowerSeries.coeff d) hdep
  · have hm0 : (m : k) ≠ 0 := fun hc ↦ hpm ((CharP.cast_eq_zero_iff k p m).mp hc)
    have ht := congr_arg (PowerSeries.coeff m) hth
    rw [coeff_qTheta, map_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left hm0

/-- Injectivity of the iterated weight-raising operator $\Theta^{[r]}$ on $p$-depleted formal
expansions over a field $k$ of characteristic $p$. -/
theorem qThetaIter_inj_on_pDepleted {k : Type*} [Field k] {p : ℕ} [CharP k p]
    (r : ℕ) {f g : PowerSeries k}
    (hf : upOp p f = 0) (hg : upOp p g = 0) (hfg : qThetaIter r f = qThetaIter r g) :
    f = g := by
  ext m
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨d, rfl⟩
    have h1 := congr_arg (PowerSeries.coeff d) hf
    have h2 := congr_arg (PowerSeries.coeff d) hg
    simp only [coeff_upOp, map_zero] at h1 h2
    rw [h1, h2]
  · have hm0 : (m : k) ≠ 0 := fun hc ↦ hpm ((CharP.cast_eq_zero_iff k p m).mp hc)
    have ht := congr_arg (PowerSeries.coeff m) hfg
    rw [coeff_qThetaIter, coeff_qThetaIter] at ht
    exact mul_left_cancel₀ (pow_ne_zero r hm0) ht

/-- Torsion-tower kernel-killing modulo $p^e$: for every prime $p$ and $e, r \in \mathbb{N}$,
$\Theta^{[r]}$ is injective on $p$-depleted formal series over $\mathbb{Z}/p^e\mathbb{Z}$. -/
theorem qThetaIter_inj_zmodPow {p : ℕ} (hp : Nat.Prime p) (e r : ℕ)
    {f g : PowerSeries (ZMod (p ^ e))}
    (hf : upOp p f = 0) (hg : upOp p g = 0) (hfg : qThetaIter r f = qThetaIter r g) :
    f = g := by
  ext m
  by_cases hpm : p ∣ m
  · rcases hpm with ⟨d, rfl⟩
    have h1 := congr_arg (PowerSeries.coeff d) hf
    have h2 := congr_arg (PowerSeries.coeff d) hg
    simp only [coeff_upOp, map_zero] at h1 h2
    rw [h1, h2]
  · have hcop : Nat.Coprime m (p ^ e) := (hp.coprime_iff_not_dvd.mpr hpm).symm.pow_right e
    have hu : IsUnit ((m : ZMod (p ^ e)) ^ r) :=
      ((ZMod.isUnit_iff_coprime m (p ^ e)).mpr hcop).pow r
    have ht := congr_arg (PowerSeries.coeff m) hfg
    rw [coeff_qThetaIter, coeff_qThetaIter] at ht
    exact hu.mul_left_cancel ht

/-- Formal $q$-expansion Hecke operator $T_\ell^{\langle w \rangle} = U_\ell + \ell^w V_\ell$ at
level-coprime index $\ell$ and Frobenius weight parameter $w$ (classical weight $k = w + 1$). -/
noncomputable def heckeOp {R : Type*} [CommRing R] (ℓ w : ℕ) :
    PowerSeries R →ₗ[R] PowerSeries R where
  toFun f := upOp ℓ f + (ℓ : R) ^ w • vpOp ℓ f
  map_add' f g := by
    simp only [map_add, smul_add]
    abel
  map_smul' c f := by
    simp only [map_smul, RingHom.id_apply, smul_add, smul_comm c ((ℓ : R) ^ w)]

/-- Explicit unfolding $T_\ell^{\langle w \rangle}(f) = U_\ell(f) + \ell^w V_\ell(f)$. -/
theorem heckeOp_apply {R : Type*} [CommRing R] (ℓ w : ℕ) (f : PowerSeries R) :
    heckeOp ℓ w f = upOp ℓ f + (ℓ : R) ^ w • vpOp ℓ f := rfl

/-- Single-step twisted Hecke commutation $T_\ell^{\langle w + 2 \rangle}(\Theta f) =
\ell \cdot \Theta(T_\ell^{\langle w \rangle} f)$ for $\ell > 0$. -/
theorem heckeOp_qTheta {R : Type*} [CommRing R] {ℓ : ℕ} (hℓ : 0 < ℓ) (w : ℕ)
    (f : PowerSeries R) :
    heckeOp ℓ (w + 2) (qTheta f) = (ℓ : R) • qTheta (heckeOp ℓ w f) := by
  rw [heckeOp_apply, heckeOp_apply, map_add, (qTheta (R := R)).map_smul, upOp_qTheta]
  ext m
  have hv := congr_arg (PowerSeries.coeff m) (qTheta_vpOp hℓ f)
  simp only [PowerSeries.coeff_smul, smul_eq_mul] at hv
  simp only [map_add, PowerSeries.coeff_smul, smul_eq_mul]
  rw [hv, pow_add, pow_two]
  ring

/-- Iterated twisted Hecke commutation $T_\ell^{\langle w + 2 r \rangle}(\Theta^{[r]} f) =
\ell^r \cdot \Theta^{[r]}(T_\ell^{\langle w \rangle} f)$ for $\ell > 0$ and $r \in \mathbb{N}$. -/
theorem heckeOp_qThetaIter {R : Type*} [CommRing R] {ℓ : ℕ} (hℓ : 0 < ℓ) (w r : ℕ)
    (f : PowerSeries R) :
    heckeOp ℓ (w + 2 * r) (qThetaIter r f) =
      (ℓ : R) ^ r • qThetaIter r (heckeOp ℓ w f) := by
  induction r with
  | zero => simp [qThetaIter]
  | succ k ih =>
    have hL : qThetaIter (k + 1) f = qTheta (qThetaIter k f) := by
      unfold qThetaIter
      rw [pow_succ']
      rfl
    have hR : qThetaIter (k + 1) (heckeOp ℓ w f) = qTheta (qThetaIter k (heckeOp ℓ w f)) := by
      unfold qThetaIter
      rw [pow_succ']
      rfl
    have hw : w + 2 * (k + 1) = (w + 2 * k) + 2 := by omega
    rw [hL, hR, hw, heckeOp_qTheta hℓ, ih, (qTheta (R := R)).map_smul, smul_smul, pow_succ']

/-- Prime-to-$p$ unit-inverted Hecke commutation: when $\ell$ maps to a unit $u_\ell \in R^\times$,
$\Theta^{[r]}(T_\ell^{\langle w \rangle} f) = u_\ell^{-r} \cdot
T_\ell^{\langle w + 2 r \rangle}(\Theta^{[r]} f)$. -/
theorem qThetaIter_heckeOp_unit {R : Type*} [CommRing R] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (uℓ : Rˣ) (hu : (uℓ : R) = (ℓ : R)) (w r : ℕ) (f : PowerSeries R) :
    qThetaIter r (heckeOp ℓ w f) =
      ((uℓ⁻¹ : Rˣ) : R) ^ r • heckeOp ℓ (w + 2 * r) (qThetaIter r f) := by
  rw [heckeOp_qThetaIter hℓ, ← hu, smul_smul, ← mul_pow, Units.inv_mul, one_pow, one_smul]

/-- Prime-to-$p$ integers $\ell$ with $\gcd(\ell, p) = 1$ define units in $\mathbb{Z}/p^e\mathbb{Z}$
for every $e \in \mathbb{N}$. -/
theorem isUnit_primeToP_zmodPow {ℓ p : ℕ} (hcop : Nat.Coprime ℓ p) (e : ℕ) :
    IsUnit (ℓ : ZMod (p ^ e)) :=
  (ZMod.isUnit_iff_coprime ℓ (p ^ e)).mpr (hcop.pow_right e)

/-- Exact commutation $U_p(V_\ell f) = V_\ell(U_p f)$ for coprime indices $\gcd(\ell, p) = 1$. -/
theorem upOp_vpOp_comm_coprime {R : Type*} [CommRing R] {p ℓ : ℕ}
    (hℓ : 0 < ℓ) (hcop : Nat.Coprime ℓ p) (f : PowerSeries R) :
    upOp p (vpOp ℓ f) = vpOp ℓ (upOp p f) := by
  ext m
  rw [coeff_upOp]
  by_cases hℓm : ℓ ∣ m
  · rcases hℓm with ⟨d, rfl⟩
    have hmul : p * (ℓ * d) = ℓ * (p * d) := by ring
    rw [hmul, coeff_vpOp_mul hℓ, coeff_vpOp_mul hℓ, coeff_upOp]
  · have hnot : ¬ ℓ ∣ p * m := fun hdvd ↦ hℓm (hcop.dvd_of_dvd_mul_left hdvd)
    rw [coeff_vpOp_of_not_dvd ℓ _ hnot, coeff_vpOp_of_not_dvd ℓ _ hℓm]

/-- Commutation $U_p(T_\ell^{\langle w \rangle} f) = T_\ell^{\langle w \rangle}(U_p f)$ between
$U_p$ and every prime-to-$p$ Hecke operator. -/
theorem upOp_heckeOp_comm {R : Type*} [CommRing R] {p ℓ : ℕ}
    (hℓ : 0 < ℓ) (hcop : Nat.Coprime ℓ p) (w : ℕ) (f : PowerSeries R) :
    upOp p (heckeOp ℓ w f) = heckeOp ℓ w (upOp p f) := by
  rw [heckeOp_apply, heckeOp_apply, map_add, map_smul, upOp_vpOp_comm_coprime hℓ hcop]
  congr 1
  ext m
  rw [coeff_upOp, coeff_upOp, coeff_upOp, coeff_upOp, Nat.mul_left_comm]

/-- Commutation $(T_\ell^{\langle w \rangle} f)^{[p]} = T_\ell^{\langle w \rangle}(f^{[p]})$ of
$p$-depletion with every prime-to-$p$ Hecke operator ($\gcd(\ell, p) = 1$). -/
theorem pDeplete_heckeOp_comm {R : Type*} [CommRing R] {p ℓ : ℕ}
    (hp : 0 < p) (hℓ : 0 < ℓ) (hcop : Nat.Coprime ℓ p) (w : ℕ) (f : PowerSeries R) :
    pDeplete p (heckeOp ℓ w f) = heckeOp ℓ w (pDeplete p f) := by
  ext m
  rw [coeff_pDeplete hp, heckeOp_apply, heckeOp_apply, map_add, map_add,
    PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul, smul_eq_mul,
    coeff_upOp, coeff_upOp, coeff_pDeplete hp]
  by_cases hpm : p ∣ m
  · have hpmℓ : p ∣ ℓ * m := dvd_mul_of_dvd_right hpm ℓ
    rw [ite_eq_left hpm, ite_eq_left hpmℓ]
    by_cases hℓm : ℓ ∣ m
    · rcases hℓm with ⟨d, rfl⟩
      have hpd : p ∣ d := hcop.symm.dvd_of_dvd_mul_left hpm
      rw [coeff_vpOp_mul hℓ, coeff_pDeplete hp, ite_eq_left hpd, mul_zero, add_zero]
    · rw [coeff_vpOp_of_not_dvd ℓ _ hℓm, mul_zero, add_zero]
  · have hnotℓm : ¬ p ∣ ℓ * m := fun hd ↦ hpm (hcop.symm.dvd_of_dvd_mul_left hd)
    rw [ite_eq_right hpm, ite_eq_right hnotℓm]
    by_cases hℓm : ℓ ∣ m
    · rcases hℓm with ⟨d, rfl⟩
      have hnotd : ¬ p ∣ d := fun hd ↦ hpm (dvd_mul_of_dvd_right hd ℓ)
      rw [coeff_vpOp_mul hℓ, coeff_vpOp_mul hℓ, coeff_pDeplete hp, ite_eq_right hnotd]
    · rw [coeff_vpOp_of_not_dvd ℓ _ hℓm, coeff_vpOp_of_not_dvd ℓ _ hℓm]

/-! ### Hypothesis-Sharpness Counterexamples -/

/-- Sharpness 1 (Non-$p$-depleted $V_p$-image obstruction): for every $p \ge 2$, over
$\mathbb{Z}/p\mathbb{Z}$ the Frobenius image $V_p(X) = X^p$ is nonzero with $U_p(V_p(X)) = X \ne 0$,
yet $\Theta(V_p(X)) = 0$, proving that $p$-depletion ($U_p f = 0$) is indispensable for
$\ker(\Theta) = 0$ modulo $p$. -/
theorem sharpness_vp_kernel_zmod {p : ℕ} (hp : 2 ≤ p) :
    vpOp p (PowerSeries.X : PowerSeries (ZMod p)) ≠ 0 ∧
      upOp p (vpOp p (PowerSeries.X : PowerSeries (ZMod p))) ≠ 0 ∧
      qTheta (vpOp p (PowerSeries.X : PowerSeries (ZMod p))) = 0 := by
  have hp0 : 0 < p := by omega
  have hnt : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  refine ⟨?_, ?_, qTheta_vpOp_charP hp0 _⟩
  · intro hz
    have hc1 : PowerSeries.coeff (p * 1) (vpOp p (PowerSeries.X : PowerSeries (ZMod p))) = 1 := by
      rw [coeff_vpOp_mul hp0, PowerSeries.coeff_one_X]
    rw [hz, map_zero] at hc1
    exact one_ne_zero hc1.symm
  · rw [upOp_vpOp hp0]
    exact PowerSeries.X_ne_zero

/-- Sharpness 2 (At-$p$ Hecke non-commutation and $p$-depletion failure): when $\ell = p \ge 2$,
$\Theta(U_p(X^p)) = X \ne 0 = U_p(\Theta(X^p))$ over $\mathbb{Z}/p\mathbb{Z}$, and $p$-depletion
fails to commute with the at-$p$ operator $T_p^{\langle 0 \rangle}$ over $\mathbb{Z}$. -/
theorem sharpness_atP_hecke_noncomm {p : ℕ} (hp : 2 ≤ p) :
    qTheta (upOp p ((PowerSeries.X : PowerSeries (ZMod p)) ^ p)) = PowerSeries.X ∧
      upOp p (qTheta ((PowerSeries.X : PowerSeries (ZMod p)) ^ p)) = 0 ∧
      (PowerSeries.X : PowerSeries (ZMod p)) ≠ 0 ∧
      pDeplete p (heckeOp p 0 (PowerSeries.X : PowerSeries ℤ)) ≠
        heckeOp p 0 (pDeplete p (PowerSeries.X : PowerSeries ℤ)) := by
  have hp0 : 0 < p := by omega
  have hnt : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (by omega)
  have hxp : (PowerSeries.X : PowerSeries (ZMod p)) ^ p =
      vpOp p (PowerSeries.X : PowerSeries (ZMod p)) := by
    simpa only [pow_one, Nat.mul_one] using (vpOp_X_pow (R := ZMod p) hp0 1).symm
  refine ⟨?_, upOp_qTheta_charP p _, PowerSeries.X_ne_zero, ?_⟩
  · rw [hxp, upOp_vpOp hp0]
    ext m
    rw [coeff_qTheta, PowerSeries.coeff_X]
    split_ifs with hm
    · subst hm
      simp
    · simp
  · intro heq
    have hc := congr_arg (PowerSeries.coeff (p * 1)) heq
    have hnot1 : ¬ p ∣ 1 := fun hd ↦ by
      have hle := Nat.le_of_dvd (by omega) hd
      omega
    rw [coeff_pDeplete hp0, ite_eq_left (dvd_mul_right p 1), heckeOp_apply, map_add,
      PowerSeries.coeff_smul, pow_zero, one_smul, coeff_upOp, coeff_pDeplete hp0,
      ite_eq_left (dvd_mul_right p (p * 1)), coeff_vpOp_mul hp0, coeff_pDeplete hp0,
      ite_eq_right hnot1, PowerSeries.coeff_one_X, zero_add] at hc
    exact one_ne_zero hc.symm

/-- Sharpness 3 (Supersingular non-unit Hasse obstruction modulo $p^2$): for any prime $p$, a
Hasse value vanishing modulo $p$ such as $h = p \in \mathbb{Z}/p^2\mathbb{Z}$ is nonzero yet
nilpotent ($h^2 = 0$) and non-invertible, obstructing $\mu$-ordinary Hasse division $h^{-r}$. -/
theorem sharpness_supersingular_hasse {p : ℕ} (hp : Nat.Prime p) :
    ¬ IsUnit (p : ZMod (p ^ 2)) ∧ (p : ZMod (p ^ 2)) ≠ 0 ∧ (p : ZMod (p ^ 2)) ^ 2 = 0 := by
  refine ⟨?_, ?_, by rw [← Nat.cast_pow, ZMod.natCast_self]⟩
  · rw [ZMod.isUnit_iff_coprime]
    intro hcop
    have hdvd : p ∣ Nat.gcd p (p ^ 2) := Nat.dvd_gcd (dvd_refl p) (dvd_pow_self p (by decide))
    rw [hcop.gcd_eq_one] at hdvd
    exact hp.not_dvd_one hdvd
  · intro hz
    have hle := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p (p ^ 2)).mp hz)
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith

/-- Sharpness 4 (Rank-deficient $2 \times 2$ monomial annihilation): over any nontrivial
commutative ring $R$, the rank-$1$ quadratic Serre-Tate monomial $T_{0,0} T_{0,1}$ is nonzero yet
annihilated by $\partial_{\det}$, whereas the full-rank diagonal monomial $T_{0,0} T_{1,1}$ maps
to $1$. -/
theorem sharpness_rank_deficient_cayley {R : Type*} [CommRing R] [Nontrivial R] :
    cayleyDet 2
        (MvPowerSeries.X (0, 0) * MvPowerSeries.X (0, 1) :
          MvPowerSeries (Fin 2 × Fin 2) R) = 0 ∧
      cayleyDet 2
        (MvPowerSeries.X (0, 0) * MvPowerSeries.X (1, 1) :
          MvPowerSeries (Fin 2 × Fin 2) R) = 1 ∧
      (MvPowerSeries.X (0, 0) * MvPowerSeries.X (0, 1) :
        MvPowerSeries (Fin 2 × Fin 2) R) ≠ 0 := by
  have h01_00 : ((0 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
  have h11_00 : ((1 : Fin 2), (1 : Fin 2)) ≠ (0, 0) := by decide
  have h01_11 : ((0 : Fin 2), (1 : Fin 2)) ≠ (1, 1) := by decide
  have h00_10 : ((0 : Fin 2), (0 : Fin 2)) ≠ (1, 0) := by decide
  refine ⟨?_, ?_, ?_⟩
  · rw [cayleyDet_two_apply]
    rw [Derivation.leibniz, MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne h01_00,
      smul_zero, zero_add, smul_eq_mul, mul_one, MvPowerSeries.pderiv_X_of_ne h01_11]
    rw [Derivation.leibniz, MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne h01_00.symm,
      smul_zero, add_zero, smul_eq_mul, mul_one, MvPowerSeries.pderiv_X_of_ne h00_10, sub_zero]
  · rw [cayleyDet_two_apply]
    rw [Derivation.leibniz, MvPowerSeries.pderiv_X_self, MvPowerSeries.pderiv_X_of_ne h11_00,
      smul_zero, zero_add, smul_eq_mul, mul_one, MvPowerSeries.pderiv_X_self]
    rw [Derivation.leibniz, MvPowerSeries.pderiv_X_of_ne h01_00.symm,
      MvPowerSeries.pderiv_X_of_ne h01_11.symm, smul_zero, smul_zero, add_zero, map_zero,
      sub_zero]
  · intro hz
    have hc := congr_arg
      (MvPowerSeries.coeff (Finsupp.single ((0 : Fin 2), (0 : Fin 2)) 1 +
        Finsupp.single ((0 : Fin 2), (1 : Fin 2)) 1)) hz
    rw [MvPowerSeries.X_def, MvPowerSeries.X_def, MvPowerSeries.monomial_mul_monomial, one_mul,
      MvPowerSeries.coeff_monomial_same, map_zero] at hc
    exact one_ne_zero hc

end NumberTheory.ShimuraVarieties.ThetaWeightShift
