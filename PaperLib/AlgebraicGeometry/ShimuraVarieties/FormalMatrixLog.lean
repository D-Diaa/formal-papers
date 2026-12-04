module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.WellKnown
public import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
public import TauCeti.RingTheory.MvPowerSeries.Derivative

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Katz Formal-Group Logarithm and Dwork Congruences on Rank-`(r * s)` Serre-Tate Rings

This module formalizes N. M. Katz (*Invent. Math.* 49, 1978, Sections 5.1-5.3; *Lecture Notes
in Math.* 868, 1981, Section 4), E. Eischen (*Ann. Inst. Fourier* 62, 2012, Section 8), and
E. Eischen, M. Harris, J.-S. Li, and C. Skinner (*Forum Math. Pi* 8, e9, 2020, Section 4.5) on
the canonical invariant-differential trivialization, formal-group matrix logarithm, general
linear unit-root basis changes, and Dwork-Frobenius `p`-adic integrality congruences over the
rank-`(r * s)` Serre-Tate deformation ring of ordinary unitary PEL Shimura varieties of
signature `(r, s)` at an odd split prime `p >= 3`:

1. **Unit-root signatures & invariant differential**: `UnitRootSig`, `IsSplitSig`, `invOneAdd`,
   `mulGroupLaw`, and `coordInvDiff` over arbitrary commutative rings with zero division.
2. **Formal logarithm & `[q]^*`-eigenlinearity**: `formalLogCoeff`, `formalLogSeries`,
   `serreTateLog`, `mulEndoSeries`, formal-group additivity, and `[q]^*`-scaling.
3. **Matrix logarithm & `GL_r x GL_s` trivialization**: `torusEndoHom`, `formalLogMatrix`,
   `tangentLinMat`, and `trivLogMatrix` with functoriality and tangent invertibility.
4. **Dwork-Frobenius congruences & `p`-integrality**: mod-`p` Frobenius congruences,
   `dworkLogDiff`, `dworkShiftedLog`, and `dworkLogMatrix` in `Z_{(p)}[[T]]`.
5. **Ground witnesses & sharpness counterexamples**: `(2, 3), p = 5` and `(3, 4), p = 7`
   shears, prime-degree non-integrality, `ZMod 4` failure, and the `p = 2` jump.
-/

@[expose] public section

namespace AlgebraicGeometry.ShimuraVarieties.FormalMatrixLog

/-! ### Section 1: Unitary PEL Unit-Root Signatures and Integral Invariant Differential -/

/-- Pure algebraic signature triple `(r, s, p)` for the ordinary locus of `GU(r, s)` at a split
prime `p`, recording the formal-torus ranks `leftRank = r`, `rightRank = s`, and `splitPrime`. -/
structure UnitRootSig where
  /-- Rank `r` of the formal multiplicative group factor `hat{A}[u^infty]`. -/
  leftRank : ℕ
  /-- Rank `s` of the dual formal multiplicative group factor `hat{A}^vee[bar{u}^infty]`. -/
  rightRank : ℕ
  /-- Rational prime `p` splitting in the underlying CM quadratic field. -/
  splitPrime : ℕ

/-- Extensionality for unitary PEL unit-root signature triples `UnitRootSig`. -/
@[scoped ext]
theorem unitRootSig_ext {S₁ S₂ : UnitRootSig}
    (hl : UnitRootSig.leftRank S₁ = UnitRootSig.leftRank S₂)
    (hr : UnitRootSig.rightRank S₁ = UnitRootSig.rightRank S₂)
    (hp : UnitRootSig.splitPrime S₁ = UnitRootSig.splitPrime S₂) : S₁ = S₂ := by
  cases S₁
  cases S₂
  dsimp only at hl hr hp
  rw [hl, hr, hp]

/-- Total Serre-Tate formal-torus dimension `r * s` of a unitary PEL signature `S`. -/
def serreTateRank (S : UnitRootSig) : ℕ := UnitRootSig.leftRank S * UnitRootSig.rightRank S

/-- Unfolding formula for `serreTateRank S = r * s`. -/
@[scoped simp]
theorem serreTateRank_apply (S : UnitRootSig) :
    serreTateRank S = UnitRootSig.leftRank S * UnitRootSig.rightRank S := rfl

/-- Canonical non-degenerate split unitary PEL signature (`2 <= r`, `2 <= s`, prime `p >= 3`). -/
def IsSplitSig (S : UnitRootSig) : Prop :=
  2 ≤ UnitRootSig.leftRank S ∧ 2 ≤ UnitRootSig.rightRank S ∧
    Nat.Prime (UnitRootSig.splitPrime S) ∧ 3 ≤ UnitRootSig.splitPrime S

/-- Every canonical split unitary PEL signature satisfies `4 <= serreTateRank S`. -/
theorem four_le_serreTateRank (S : UnitRootSig) (hS : IsSplitSig S) : 4 ≤ serreTateRank S :=
  Nat.mul_le_mul hS.1 hS.2.1

/-- For every canonical split unitary PEL signature `S`, the split prime `p` is odd. -/
theorem odd_splitPrime_of_isSplitSig (S : UnitRootSig) (hS : IsSplitSig S) :
    Odd (UnitRootSig.splitPrime S) := by
  rcases hS with ⟨_, _, hprime, hthree⟩
  exact hprime.odd_of_ne_two (by omega)

/-- For every canonical split unitary PEL signature `S`, `3 < r + s`. -/
theorem three_lt_rank_sum_of_isSplitSig (S : UnitRootSig) (hS : IsSplitSig S) :
    3 < UnitRootSig.leftRank S + UnitRootSig.rightRank S := by
  rcases hS with ⟨hr, hs, _, _⟩
  omega

/-- Ground unitary PEL unit-root signature `(r, s, p) = (2, 3, 5)` on `GU(2, 3)` at `p = 5`. -/
def unitSig23 : UnitRootSig := { leftRank := 2, rightRank := 3, splitPrime := 5 }

/-- Ground unitary PEL unit-root signature `(r, s, p) = (3, 4, 7)` on `GU(3, 4)` at `p = 7`. -/
def unitSig34 : UnitRootSig := { leftRank := 3, rightRank := 4, splitPrime := 7 }

/-- Canonical `Inhabited` instance on `UnitRootSig` witnessed by `(2, 3, 5)`. -/
scoped instance instInhabitedSig : Inhabited UnitRootSig := ⟨unitSig23⟩

/-- The ground signature `unitSig23 = (2, 3, 5)` satisfies `IsSplitSig`. -/
theorem isSplitSig_unitSig23 : IsSplitSig unitSig23 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- The ground signature `unitSig34 = (3, 4, 7)` satisfies `IsSplitSig`. -/
theorem isSplitSig_unitSig34 : IsSplitSig unitSig34 :=
  ⟨by decide, by decide, by decide, by decide⟩

/-- Strict chain `1 < 2 < 3 < 5 < 6` exercising every field of `unitSig23` and `serreTateRank`. -/
theorem unitSig23_strict_chain :
    1 < UnitRootSig.leftRank unitSig23 ∧
      UnitRootSig.leftRank unitSig23 < UnitRootSig.rightRank unitSig23 ∧
      UnitRootSig.rightRank unitSig23 < UnitRootSig.splitPrime unitSig23 ∧
      UnitRootSig.splitPrime unitSig23 < serreTateRank unitSig23 := by
  decide

/-- Strict chain `2 < 3 < 4 < 7 < 12` exercising every field of `unitSig34` and `serreTateRank`. -/
theorem unitSig34_strict_chain :
    2 < UnitRootSig.leftRank unitSig34 ∧
      UnitRootSig.leftRank unitSig34 < UnitRootSig.rightRank unitSig34 ∧
      UnitRootSig.rightRank unitSig34 < UnitRootSig.splitPrime unitSig34 ∧
      UnitRootSig.splitPrime unitSig34 < serreTateRank unitSig34 := by
  decide

/-- Strict Serre-Tate rank separation `6 < 12` between `unitSig23` and `unitSig34`. -/
theorem serreTateRank_unitSig23_lt : serreTateRank unitSig23 < serreTateRank unitSig34 := by
  decide

/-- Integral formal power series `sum_{n >= 0} (-1)^n X^n` representing `(1 + X)^{-1}` over any
commutative ring `R` with zero division. -/
def invOneAdd (R : Type*) [CommRing R] : PowerSeries R :=
  PowerSeries.mk fun n => (-1 : R) ^ n

/-- The `n`-th coefficient of `invOneAdd R` is `(-1)^n`. -/
@[scoped simp]
theorem coeff_invOneAdd (R : Type*) [CommRing R] (n : ℕ) :
    PowerSeries.coeff n (invOneAdd R) = (-1 : R) ^ n :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `invOneAdd R` is `1`. -/
@[scoped simp]
theorem constantCoeff_invOneAdd (R : Type*) [CommRing R] :
    PowerSeries.constantCoeff (invOneAdd R) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_invOneAdd, pow_zero]

/-- Right inverse identity `invOneAdd R * (1 + X) = 1` in `PowerSeries R`. -/
theorem invOneAdd_mul_one_add (R : Type*) [CommRing R] :
    invOneAdd R * (1 + PowerSeries.X) = 1 :=
  PowerSeries.mk_neg_one_pow_mul_one_add_eq_one R

/-- Left inverse identity `(1 + X) * invOneAdd R = 1` in `PowerSeries R`. -/
theorem one_add_mul_invOneAdd (R : Type*) [CommRing R] :
    (1 + PowerSeries.X) * invOneAdd R = 1 := by
  rw [mul_comm]
  exact invOneAdd_mul_one_add R

/-- `invOneAdd R` is a unit in `PowerSeries R` over any commutative ring `R`. -/
theorem isUnit_invOneAdd (R : Type*) [CommRing R] : IsUnit (invOneAdd R) :=
  IsUnit.of_mul_eq_one (1 + PowerSeries.X) (invOneAdd_mul_one_add R)

/-- Functoriality of `invOneAdd` under arbitrary ring homomorphisms `R ->+* S`. -/
theorem map_invOneAdd {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    PowerSeries.map φ (invOneAdd R) = invOneAdd S := by
  ext n
  simp [coeff_invOneAdd]

/-- Identification of `invOneAdd R` with `(FormalGroup.G_m).invariantDifferential`. -/
theorem invOneAdd_eq_gm_invDiff (R : Type*) [CommRing R] :
    invOneAdd R = (FormalGroup.𝔾ₘ (R := R)).invariantDifferential := by
  have hleft : invOneAdd R * (1 + PowerSeries.X) = 1 := invOneAdd_mul_one_add R
  have hderiv :
      MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
        (MvPowerSeries.pderiv 0 (FormalGroup.𝔾ₘ (R := R)).toPowerSeries) =
        1 + PowerSeries.X := by
    have hs : MvPowerSeries.HasSubst ![(0 : PowerSeries R), PowerSeries.X] :=
      MvPowerSeries.HasSubst.zero_X
    change MvPowerSeries.subst ![(0 : PowerSeries R), PowerSeries.X]
      (MvPowerSeries.pderiv (0 : Fin 2)
        (MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1)) =
      1 + PowerSeries.X
    simp only [map_add, Derivation.leibniz, smul_eq_mul, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero, mul_one]
    rw [MvPowerSeries.subst_add hs, ← MvPowerSeries.coe_substAlgHom hs, map_one,
      MvPowerSeries.coe_substAlgHom hs, zero_add, MvPowerSeries.subst_X hs]
    rfl
  have hright : (1 + PowerSeries.X) * (FormalGroup.𝔾ₘ (R := R)).invariantDifferential = 1 := by
    rw [mul_comm, ← hderiv]
    exact (FormalGroup.𝔾ₘ (R := R)).invariantDifferential_mul_subst_pderiv
  exact left_inv_eq_right_inv hleft hright

/-- Bivariate formal multiplicative group law `X_0 (+) X_1 = X_0 + X_1 + X_0 * X_1`. -/
noncomputable def mulGroupLaw (R : Type*) [CommRing R] : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.X 0 + MvPowerSeries.X 1 + MvPowerSeries.X 0 * MvPowerSeries.X 1

/-- Constant coefficient of `mulGroupLaw R` vanishes. -/
@[scoped simp]
theorem constantCoeff_mulGroupLaw (R : Type*) [CommRing R] :
    MvPowerSeries.constantCoeff (mulGroupLaw R) = 0 := by
  simp [mulGroupLaw]

/-- `mulGroupLaw R` satisfies `PowerSeries.HasSubst` over every commutative ring `R`. -/
theorem hasSubst_mulGroupLaw (R : Type*) [CommRing R] :
    PowerSeries.HasSubst (mulGroupLaw R) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_mulGroupLaw R)

/-- Factorization `1 + mulGroupLaw R = (1 + X_0) * (1 + X_1)`. -/
theorem one_add_mulGroupLaw (R : Type*) [CommRing R] :
    1 + mulGroupLaw R = (1 + MvPowerSeries.X 0) * (1 + MvPowerSeries.X 1) := by
  rw [mulGroupLaw]
  ring

/-- Multiplicative splitting of `invOneAdd R` along `mulGroupLaw R`. -/
theorem subst_mulGroupLaw_invOneAdd (R : Type*) [CommRing R] :
    PowerSeries.subst (mulGroupLaw R) (invOneAdd R) =
      PowerSeries.subst (MvPowerSeries.X 0) (invOneAdd R) *
        PowerSeries.subst (MvPowerSeries.X 1) (invOneAdd R) := by
  have hm : PowerSeries.HasSubst (mulGroupLaw R) := hasSubst_mulGroupLaw R
  have hx0 : PowerSeries.HasSubst (MvPowerSeries.X (0 : Fin 2) : MvPowerSeries (Fin 2) R) :=
    PowerSeries.HasSubst.X 0
  have hx1 : PowerSeries.HasSubst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) :=
    PowerSeries.HasSubst.X 1
  have hleft : PowerSeries.subst (mulGroupLaw R) (invOneAdd R) * (1 + mulGroupLaw R) = 1 := by
    have h1 := congrArg (PowerSeries.substAlgHom hm) (invOneAdd_mul_one_add R)
    simpa [map_mul, map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hm] using h1
  have hu0 : ((1 : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 0) *
      PowerSeries.subst (MvPowerSeries.X 0) (invOneAdd R) = 1 := by
    have h0 := congrArg (PowerSeries.substAlgHom hx0) (one_add_mul_invOneAdd R)
    simpa [map_mul, map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hx0] using h0
  have hu1 : ((1 : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 1) *
      PowerSeries.subst (MvPowerSeries.X 1) (invOneAdd R) = 1 := by
    have h1 := congrArg (PowerSeries.substAlgHom hx1) (one_add_mul_invOneAdd R)
    simpa [map_mul, map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hx1] using h1
  have hright : (1 + mulGroupLaw R) *
      (PowerSeries.subst (MvPowerSeries.X 0) (invOneAdd R) *
        PowerSeries.subst (MvPowerSeries.X 1) (invOneAdd R)) = 1 := by
    calc
      (1 + mulGroupLaw R) *
          (PowerSeries.subst (MvPowerSeries.X 0) (invOneAdd R) *
            PowerSeries.subst (MvPowerSeries.X 1) (invOneAdd R))
        = ((1 + MvPowerSeries.X 0) * PowerSeries.subst (MvPowerSeries.X 0) (invOneAdd R)) *
            ((1 + MvPowerSeries.X 1) * PowerSeries.subst (MvPowerSeries.X 1) (invOneAdd R)) := by
          rw [one_add_mulGroupLaw]
          ring
      _ = 1 := by
          rw [hu0, hu1, mul_one]
  exact left_inv_eq_right_inv hleft hright

/-- Katz translation invariance of `(1 + T)^{-1} dT` along `mulGroupLaw R`. -/
theorem invOneAdd_translation_invariance (R : Type*) [CommRing R] :
    PowerSeries.subst (mulGroupLaw R) (invOneAdd R) * MvPowerSeries.pderiv 0 (mulGroupLaw R) =
      PowerSeries.subst (MvPowerSeries.X 0) (invOneAdd R) := by
  have hx1 : PowerSeries.HasSubst (MvPowerSeries.X (1 : Fin 2) : MvPowerSeries (Fin 2) R) :=
    PowerSeries.HasSubst.X 1
  have hu1 : PowerSeries.subst (MvPowerSeries.X (1 : Fin 2)) (invOneAdd R) *
      ((1 : MvPowerSeries (Fin 2) R) + MvPowerSeries.X 1) = 1 := by
    have h1 := congrArg (PowerSeries.substAlgHom hx1) (invOneAdd_mul_one_add R)
    simpa [map_mul, map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hx1] using h1
  have hpd : MvPowerSeries.pderiv 0 (mulGroupLaw R) = 1 + MvPowerSeries.X 1 := by
    rw [mulGroupLaw]
    simp only [map_add, Derivation.leibniz, smul_eq_mul, MvPowerSeries.pderiv_X_self,
      MvPowerSeries.pderiv_X_of_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, add_zero, mul_one]
    ring
  rw [subst_mulGroupLaw_invOneAdd, hpd, mul_assoc, hu1, mul_one]

/-- Serre-Tate `(i, j)`-coordinate invariant differential density `coordInvDiff R ij` in
`MvPowerSeries (Fin r x Fin s) R`, constructed with zero division. -/
noncomputable def coordInvDiff (R : Type*) [CommRing R] {r s : ℕ} (ij : Fin r × Fin s) :
    MvPowerSeries (Fin r × Fin s) R :=
  PowerSeries.subst (MvPowerSeries.X ij) (invOneAdd R)

/-- Constant coefficient of `coordInvDiff R ij` equals `1`. -/
@[scoped simp]
theorem constantCoeff_coordInvDiff (R : Type*) [CommRing R] {r s : ℕ} (ij : Fin r × Fin s) :
    MvPowerSeries.constantCoeff (coordInvDiff R ij) = 1 := by
  rw [coordInvDiff,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero (MvPowerSeries.constantCoeff_X ij),
    constantCoeff_invOneAdd, map_one]

/-- Pure-coordinate monomial coefficient `coeff (single ij m) (coordInvDiff R ij) = (-1)^m`. -/
theorem coeff_single_coordInvDiff (R : Type*) [CommRing R] {r s : ℕ}
    (ij : Fin r × Fin s) (m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single ij m) (coordInvDiff R ij) = (-1 : R) ^ m := by
  rw [coordInvDiff, PowerSeries.coeff_subst_single]
  simp [coeff_invOneAdd]

/-- Coordinatewise inverse identity `(1 + X ij) * coordInvDiff R ij = 1`. -/
theorem one_add_mul_coordInvDiff (R : Type*) [CommRing R] {r s : ℕ} (ij : Fin r × Fin s) :
    (1 + MvPowerSeries.X ij) * coordInvDiff R ij = 1 := by
  have hx : PowerSeries.HasSubst (MvPowerSeries.X ij : MvPowerSeries (Fin r × Fin s) R) :=
    PowerSeries.HasSubst.X ij
  have h := congrArg (PowerSeries.substAlgHom hx) (one_add_mul_invOneAdd R)
  simpa [coordInvDiff, map_mul, map_add, map_one, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_X hx] using h

/-- Every `coordInvDiff R ij` is a unit in `MvPowerSeries (Fin r x Fin s) R`. -/
theorem isUnit_coordInvDiff (R : Type*) [CommRing R] {r s : ℕ} (ij : Fin r × Fin s) :
    IsUnit (coordInvDiff R ij) := by
  refine IsUnit.of_mul_eq_one (1 + MvPowerSeries.X ij) ?_
  rw [mul_comm]
  exact one_add_mul_coordInvDiff R ij

/-! ### Section 2: Formal Multiplicative Group Logarithm and `[q]^*`-Eigenlinearity -/

/-- Subtraction-free and zero-division-free coefficient sequence of `log_{hat{G}_m}(1 + X)` over
a characteristic-zero field `K`. -/
def formalLogCoeff (K : Type*) [Field K] [CharZero K] : ℕ → K
  | 0 => 0
  | n + 1 => (-1 : K) ^ n * ((Units.mk0 ((n + 1 : K)) (Nat.cast_add_one_ne_zero n))⁻¹ : K)

/-- Degree-`0` coefficient of `formalLogCoeff K` vanishes. -/
@[scoped simp]
theorem formalLogCoeff_zero (K : Type*) [Field K] [CharZero K] : formalLogCoeff K 0 = 0 := rfl

/-- Degree-`(n + 1)` coefficient of `formalLogCoeff K`. -/
@[scoped simp]
theorem formalLogCoeff_succ (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    formalLogCoeff K (n + 1) = (-1 : K) ^ n * ((n + 1 : K))⁻¹ := by
  simp [formalLogCoeff]

/-- Degree-`1` coefficient of `formalLogCoeff K` equals `1`. -/
@[scoped simp]
theorem formalLogCoeff_one (K : Type*) [Field K] [CharZero K] : formalLogCoeff K 1 = 1 := by
  simp [formalLogCoeff]

/-- Cleared-denominator identity `((n : K) + 1) * formalLogCoeff K (n + 1) = (-1)^n`. -/
theorem mul_formalLogCoeff_succ (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    ((n : K) + 1) * formalLogCoeff K (n + 1) = (-1 : K) ^ n := by
  rw [formalLogCoeff_succ]
  have hne : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  calc
    ((n : K) + 1) * ((-1 : K) ^ n * ((n : K) + 1)⁻¹)
      = (-1 : K) ^ n * (((n : K) + 1) * ((n : K) + 1)⁻¹) := by ring
    _ = (-1 : K) ^ n := by rw [mul_inv_cancel₀ hne, mul_one]

/-- Every odd-degree rational logarithm coefficient `formalLogCoeff Q (2 * n + 1)` is positive. -/
theorem formalLogCoeff_odd_pos (n : ℕ) : 0 < formalLogCoeff ℚ (2 * n + 1) := by
  rw [formalLogCoeff_succ]
  have hpow : (-1 : ℚ) ^ (2 * n) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
  rw [hpow, one_mul, inv_pos]
  positivity

/-- Every positive even-degree rational logarithm coefficient `formalLogCoeff Q (2 * n + 2)` is
negative. -/
theorem formalLogCoeff_even_neg (n : ℕ) : formalLogCoeff ℚ (2 * n + 2) < 0 := by
  change formalLogCoeff ℚ ((2 * n + 1) + 1) < 0
  rw [formalLogCoeff_succ, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_mul]
  rw [neg_lt_zero, inv_pos]
  positivity

/-- Formal multiplicative group logarithm series `formalLogSeries K` over `K`. -/
def formalLogSeries (K : Type*) [Field K] [CharZero K] : PowerSeries K :=
  PowerSeries.mk (formalLogCoeff K)

/-- `n`-th coefficient of `formalLogSeries K` equals `formalLogCoeff K n`. -/
@[scoped simp]
theorem coeff_formalLogSeries (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    PowerSeries.coeff n (formalLogSeries K) = formalLogCoeff K n :=
  PowerSeries.coeff_mk n (formalLogCoeff K)

/-- Constant coefficient of `formalLogSeries K` equals `0`. -/
@[scoped simp]
theorem constantCoeff_formalLogSeries (K : Type*) [Field K] [CharZero K] :
    PowerSeries.constantCoeff (formalLogSeries K) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_formalLogSeries, formalLogCoeff_zero]

/-- Linear coefficient `coeff 1 (formalLogSeries K) = 1`. -/
@[scoped simp]
theorem coeff_one_formalLogSeries (K : Type*) [Field K] [CharZero K] :
    PowerSeries.coeff 1 (formalLogSeries K) = 1 := by
  rw [coeff_formalLogSeries, formalLogCoeff_one]

/-- Degree-`(n + 1)` coefficient formula for `formalLogSeries K`. -/
theorem coeff_succ_formalLogSeries (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    PowerSeries.coeff (n + 1) (formalLogSeries K) = (-1 : K) ^ n * ((n + 1 : K))⁻¹ := by
  rw [coeff_formalLogSeries, formalLogCoeff_succ]

/-- `formalLogSeries K` satisfies `PowerSeries.HasSubst`. -/
theorem hasSubst_formalLogSeries (K : Type*) [Field K] [CharZero K] :
    PowerSeries.HasSubst (formalLogSeries K) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_formalLogSeries K)

/-- Compatibility of `formalLogSeries K` with `PowerSeries.log K`. -/
theorem formalLogSeries_eq_log (K : Type*) [Field K] [CharZero K] :
    formalLogSeries K = PowerSeries.log K := by
  ext n
  cases n with
  | zero => simp [coeff_formalLogSeries]
  | succ m =>
    rw [coeff_formalLogSeries, formalLogCoeff_succ, PowerSeries.coeff_log,
      ite_eq_right (Nat.succ_ne_zero m), map_div₀, map_pow, map_neg, map_one, map_natCast]
    have hpow : (-1 : K) ^ (m + 1 + 1) = (-1 : K) ^ m := by
      rw [Nat.add_assoc, pow_add, neg_one_sq, mul_one]
    rw [hpow, div_eq_mul_inv]
    push_cast
    rfl

/-- **Katz Invariant-Differential Identity**: `derivative (formalLogSeries K) = invOneAdd K`. -/
theorem deriv_formalLogSeries (K : Type*) [Field K] [CharZero K] :
    PowerSeries.derivative (formalLogSeries K) = invOneAdd K := by
  ext n
  rw [PowerSeries.coeff_derivative, coeff_succ_formalLogSeries, coeff_invOneAdd]
  have hne : ((n : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  calc
    (-1 : K) ^ n * ((n : K) + 1)⁻¹ * ((n : K) + 1)
      = (-1 : K) ^ n * (((n : K) + 1)⁻¹ * ((n : K) + 1)) := by ring
    _ = (-1 : K) ^ n := by rw [inv_mul_cancel₀ hne, mul_one]

/-- Logarithmic differential equation `(1 + X) * derivative (formalLogSeries K) = 1`. -/
theorem one_add_mul_deriv_formalLogSeries (K : Type*) [Field K] [CharZero K] :
    (1 + PowerSeries.X) * PowerSeries.derivative (formalLogSeries K) = 1 := by
  rw [deriv_formalLogSeries]
  exact one_add_mul_invOneAdd K

/-- Multivariate Serre-Tate `(i, j)`-coordinate formal logarithm `serreTateLog K ij`. -/
noncomputable def serreTateLog (K : Type*) [Field K] [CharZero K] {r s : ℕ}
    (ij : Fin r × Fin s) : MvPowerSeries (Fin r × Fin s) K :=
  PowerSeries.subst (MvPowerSeries.X ij) (formalLogSeries K)

/-- Constant coefficient of `serreTateLog K ij` vanishes. -/
@[scoped simp]
theorem constantCoeff_serreTateLog (K : Type*) [Field K] [CharZero K] {r s : ℕ}
    (ij : Fin r × Fin s) : MvPowerSeries.constantCoeff (serreTateLog K ij) = 0 :=
  PowerSeries.constantCoeff_subst_eq_zero
    (MvPowerSeries.constantCoeff_X ij) (formalLogSeries K) (constantCoeff_formalLogSeries K)

/-- `serreTateLog K ij` satisfies `PowerSeries.HasSubst`. -/
theorem hasSubst_serreTateLog (K : Type*) [Field K] [CharZero K] {r s : ℕ}
    (ij : Fin r × Fin s) : PowerSeries.HasSubst (serreTateLog K ij) :=
  PowerSeries.HasSubst.of_constantCoeff_zero (constantCoeff_serreTateLog K ij)

/-- Pure-coordinate coefficient `coeff (single ij m) (serreTateLog K ij) = formalLogCoeff K m`. -/
theorem coeff_single_serreTateLog (K : Type*) [Field K] [CharZero K] {r s : ℕ}
    (ij : Fin r × Fin s) (m : ℕ) :
    MvPowerSeries.coeff (Finsupp.single ij m) (serreTateLog K ij) = formalLogCoeff K m := by
  rw [serreTateLog, PowerSeries.coeff_subst_single]
  simp [coeff_formalLogSeries]

/-- Linear monomial coefficient of `serreTateLog K ij` at `single ab 1`. -/
theorem coeff_linear_serreTateLog (K : Type*) [Field K] [CharZero K] {r s : ℕ}
    (ij ab : Fin r × Fin s) :
    MvPowerSeries.coeff (Finsupp.single ab 1) (serreTateLog K ij) =
      if ab = ij then 1 else 0 := by
  rw [serreTateLog, PowerSeries.coeff_subst_single]
  by_cases hab : ab = ij
  · subst hab
    simp [coeff_formalLogSeries]
  · have hneq : Finsupp.single ab 1 ≠ Finsupp.single ij ((Finsupp.single ab 1) ij) := by
      intro heq
      have hval := DFunLike.congr_fun heq ab
      simp [hab] at hval
    rw [ite_eq_right hneq, ite_eq_right hab]

/-- Own-coordinate partial derivative `pderiv ij (serreTateLog K ij) = coordInvDiff K ij`. -/
theorem pderiv_self_serreTateLog (K : Type*) [Field K] [CharZero K] {r s : ℕ}
    (ij : Fin r × Fin s) :
    MvPowerSeries.pderiv ij (serreTateLog K ij) = coordInvDiff K ij := by
  have hx : PowerSeries.HasSubst (MvPowerSeries.X ij : MvPowerSeries (Fin r × Fin s) K) :=
    PowerSeries.HasSubst.X ij
  rw [serreTateLog, PowerSeries.pderiv_subst hx, deriv_formalLogSeries,
    MvPowerSeries.pderiv_X_self, mul_one, coordInvDiff]

/-- Coordinatewise Katz differential equation `(1 + X ij) * pderiv ij (serreTateLog K ij) = 1`. -/
theorem one_add_mul_pderiv_serreTateLog (K : Type*) [Field K] [CharZero K] {r s : ℕ}
    (ij : Fin r × Fin s) :
    (1 + MvPowerSeries.X ij) * MvPowerSeries.pderiv ij (serreTateLog K ij) = 1 := by
  rw [pderiv_self_serreTateLog]
  exact one_add_mul_coordInvDiff K ij

/-- Cross-coordinate partial derivative vanishing when `ab != ij`. -/
theorem pderiv_ne_serreTateLog (K : Type*) [Field K] [CharZero K] {r s : ℕ}
    {ij ab : Fin r × Fin s} (hab : ab ≠ ij) :
    MvPowerSeries.pderiv ab (serreTateLog K ij) = 0 := by
  have hx : PowerSeries.HasSubst (MvPowerSeries.X ij : MvPowerSeries (Fin r × Fin s) K) :=
    PowerSeries.HasSubst.X ij
  rw [serreTateLog, PowerSeries.pderiv_subst hx, MvPowerSeries.pderiv_X_of_ne hab.symm, mul_zero]

/-- **Formal-Group Logarithm Homomorphism Law**: substituting `a + b + a * b` into
`formalLogSeries K` converts formal-torus multiplication into addition. -/
theorem subst_add_mul_formalLogSeries {σ K : Type*} [Field K] [CharZero K]
    {a b : MvPowerSeries σ K}
    (ha : MvPowerSeries.constantCoeff a = 0) (hb : MvPowerSeries.constantCoeff b = 0) :
    PowerSeries.subst (a + b + a * b) (formalLogSeries K) =
      PowerSeries.subst a (formalLogSeries K) + PowerSeries.subst b (formalLogSeries K) := by
  have hab0 : MvPowerSeries.constantCoeff (a + b + a * b) = 0 := by simp [ha, hb]
  have hsa : PowerSeries.HasSubst a := PowerSeries.HasSubst.of_constantCoeff_zero ha
  have hsb : PowerSeries.HasSubst b := PowerSeries.HasSubst.of_constantCoeff_zero hb
  have hsab : PowerSeries.HasSubst (a + b + a * b) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hab0
  have hinv : ∀ {u : MvPowerSeries σ K} (hu : PowerSeries.HasSubst u),
      (1 + u) * PowerSeries.subst u (PowerSeries.derivative (formalLogSeries K)) = 1 := by
    intro u hu
    have hsub := congrArg (PowerSeries.substAlgHom hu) (one_add_mul_deriv_formalLogSeries K)
    simpa [map_mul, map_add, map_one, PowerSeries.coe_substAlgHom,
      PowerSeries.subst_X hu] using hsub
  refine MvPowerSeries.pderiv.ext (fun i => ?_) ?_
  · rw [map_add, PowerSeries.pderiv_subst hsab, PowerSeries.pderiv_subst hsa,
      PowerSeries.pderiv_subst hsb]
    let Da := PowerSeries.subst a (PowerSeries.derivative (formalLogSeries K))
    let Db := PowerSeries.subst b (PowerSeries.derivative (formalLogSeries K))
    let Dab := PowerSeries.subst (a + b + a * b) (PowerSeries.derivative (formalLogSeries K))
    change Dab * MvPowerSeries.pderiv i (a + b + a * b) =
      Da * MvPowerSeries.pderiv i a + Db * MvPowerSeries.pderiv i b
    have hfac : (1 + a) * (1 + b) = 1 + (a + b + a * b) := by ring
    have hunit : (1 + a) * (1 + b) * Dab = 1 := by
      rw [hfac]
      exact hinv hsab
    have hpd : MvPowerSeries.pderiv i (a + b + a * b) =
        (1 + b) * MvPowerSeries.pderiv i a + (1 + a) * MvPowerSeries.pderiv i b := by
      simp only [map_add, Derivation.leibniz, smul_eq_mul]
      ring
    have hmul : ((1 + a) * (1 + b)) * (Dab * MvPowerSeries.pderiv i (a + b + a * b)) =
        ((1 + a) * (1 + b)) * (Da * MvPowerSeries.pderiv i a + Db * MvPowerSeries.pderiv i b) := by
      have ha1 : (1 + a) * Da = 1 := hinv hsa
      have hb1 : (1 + b) * Db = 1 := hinv hsb
      calc
        ((1 + a) * (1 + b)) * (Dab * MvPowerSeries.pderiv i (a + b + a * b))
          = (((1 + a) * (1 + b)) * Dab) * MvPowerSeries.pderiv i (a + b + a * b) := by ring
        _ = (1 + b) * (1 * MvPowerSeries.pderiv i a) +
              (1 + a) * (1 * MvPowerSeries.pderiv i b) := by
            rw [hunit, one_mul, hpd]
            ring
        _ = (1 + b) * (((1 + a) * Da) * MvPowerSeries.pderiv i a) +
              (1 + a) * (((1 + b) * Db) * MvPowerSeries.pderiv i b) := by rw [ha1, hb1]
        _ = ((1 + a) * (1 + b)) *
              (Da * MvPowerSeries.pderiv i a + Db * MvPowerSeries.pderiv i b) := by ring
    have hunit' : Dab * ((1 + a) * (1 + b)) = 1 := by
      rw [mul_comm, hunit]
    calc
      Dab * MvPowerSeries.pderiv i (a + b + a * b)
        = (Dab * ((1 + a) * (1 + b))) * (Dab * MvPowerSeries.pderiv i (a + b + a * b)) := by
          rw [hunit', one_mul]
      _ = Dab * (((1 + a) * (1 + b)) * (Dab * MvPowerSeries.pderiv i (a + b + a * b))) := by ring
      _ = Dab * (((1 + a) * (1 + b)) *
            (Da * MvPowerSeries.pderiv i a + Db * MvPowerSeries.pderiv i b)) := by rw [hmul]
      _ = (((1 + a) * (1 + b)) * Dab) *
            (Da * MvPowerSeries.pderiv i a + Db * MvPowerSeries.pderiv i b) := by ring
      _ = Da * MvPowerSeries.pderiv i a + Db * MvPowerSeries.pderiv i b := by rw [hunit, one_mul]
  · have hc0 : PowerSeries.constantCoeff (formalLogSeries K) = 0 :=
      constantCoeff_formalLogSeries K
    rw [map_add, PowerSeries.constantCoeff_subst_eq_zero hab0 _ hc0,
      PowerSeries.constantCoeff_subst_eq_zero ha _ hc0,
      PowerSeries.constantCoeff_subst_eq_zero hb _ hc0, add_zero]

/-- Bivariate formal-group logarithm homomorphism identity along `mulGroupLaw K`. -/
theorem subst_mulGroupLaw_formalLogSeries (K : Type*) [Field K] [CharZero K] :
    PowerSeries.subst (mulGroupLaw K) (formalLogSeries K) =
      PowerSeries.subst (MvPowerSeries.X 0) (formalLogSeries K) +
        PowerSeries.subst (MvPowerSeries.X 1) (formalLogSeries K) :=
  subst_add_mul_formalLogSeries (MvPowerSeries.constantCoeff_X 0) (MvPowerSeries.constantCoeff_X 1)

/-- Multiplicative formal-group `[q]`-endomorphism power series `(1 + X)^q - 1`. -/
noncomputable def mulEndoSeries (R : Type*) [CommRing R] (q : ℕ) : PowerSeries R :=
  (1 + PowerSeries.X) ^ q - 1

/-- Constant coefficient of `mulEndoSeries R q` vanishes for every `q : Nat`. -/
@[scoped simp]
theorem constantCoeff_mulEndoSeries (R : Type*) [CommRing R] (q : ℕ) :
    PowerSeries.constantCoeff (mulEndoSeries R q) = 0 := by
  simp [mulEndoSeries]

/-- `mulEndoSeries R q` satisfies `PowerSeries.HasSubst` for every `q : Nat`. -/
theorem hasSubst_mulEndoSeries (R : Type*) [CommRing R] (q : ℕ) :
    PowerSeries.HasSubst (mulEndoSeries R q) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_mulEndoSeries R q)

/-- `[0]_{hat{G}_m}(X) = 0`. -/
@[scoped simp]
theorem mulEndoSeries_zero (R : Type*) [CommRing R] : mulEndoSeries R 0 = 0 := by
  simp [mulEndoSeries]

/-- `[1]_{hat{G}_m}(X) = X`. -/
@[scoped simp]
theorem mulEndoSeries_one (R : Type*) [CommRing R] : mulEndoSeries R 1 = PowerSeries.X := by
  simp [mulEndoSeries]

/-- Recurrence `[q + 1]_{hat{G}_m}(X) = [q](X) + X + [q](X) * X`. -/
theorem mulEndoSeries_succ (R : Type*) [CommRing R] (q : ℕ) :
    mulEndoSeries R (q + 1) =
      mulEndoSeries R q + PowerSeries.X + mulEndoSeries R q * PowerSeries.X := by
  simp only [mulEndoSeries, pow_succ]
  ring

/-- Semigroup composition law `[q_2]([q_1](X)) = [q_1 * q_2](X)`. -/
theorem subst_mulEndoSeries_comp (R : Type*) [CommRing R] (q₁ q₂ : ℕ) :
    PowerSeries.subst (mulEndoSeries R q₁) (mulEndoSeries R q₂) = mulEndoSeries R (q₁ * q₂) := by
  have hs : PowerSeries.HasSubst (mulEndoSeries R q₁) := hasSubst_mulEndoSeries R q₁
  nth_rw 2 [mulEndoSeries]
  rw [PowerSeries.subst_sub hs, PowerSeries.subst_pow hs,
    PowerSeries.subst_add hs, PowerSeries.subst_X hs, ← PowerSeries.coe_substAlgHom hs, map_one]
  have h1 : (1 : PowerSeries R) + mulEndoSeries R q₁ = (1 + PowerSeries.X) ^ q₁ := by
    rw [mulEndoSeries]
    ring
  rw [h1, ← pow_mul, mulEndoSeries]

/-- **`[q]^*`-Eigenlinearity of the Formal Logarithm**: pulling back `formalLogSeries K` along
`(1 + X)^q - 1` multiplies `formalLogSeries K` by `(q : K)`. -/
theorem subst_mulEndoSeries_formalLogSeries (K : Type*) [Field K] [CharZero K] (q : ℕ) :
    PowerSeries.subst (mulEndoSeries K q) (formalLogSeries K) = (q : K) • formalLogSeries K := by
  induction q with
  | zero =>
    rw [mulEndoSeries_zero,
      PowerSeries.subst_zero_of_constantCoeff_zero (constantCoeff_formalLogSeries K),
      Nat.cast_zero, zero_smul]
  | succ q ih =>
    rw [mulEndoSeries_succ]
    have hq0 : MvPowerSeries.constantCoeff (mulEndoSeries K q) = 0 :=
      constantCoeff_mulEndoSeries K q
    have hx0 : MvPowerSeries.constantCoeff (PowerSeries.X : PowerSeries K) = 0 :=
      PowerSeries.constantCoeff_X
    rw [subst_add_mul_formalLogSeries hq0 hx0, ih, PowerSeries.X_subst,
      Nat.cast_add, Nat.cast_one, add_smul, one_smul]

/-! ### Section 3: Rank-`(r x s)` Serre-Tate Formal Matrix Logarithm and `GL_r x GL_s` Action -/

/-- Coordinatewise Serre-Tate `[q]^*` torus endomorphism algebra homomorphism on
`MvPowerSeries (Fin r x Fin s) R`, sending each `T_{a, b}` to `(1 + T_{a, b})^q - 1`. -/
noncomputable def torusEndoHom (R : Type*) [CommRing R] {r s : ℕ} (q : ℕ) :
    MvPowerSeries (Fin r × Fin s) R →ₐ[R] MvPowerSeries (Fin r × Fin s) R :=
  MvPowerSeries.substAlgHom
    (MvPowerSeries.hasSubst_of_constantCoeff_zero fun ab =>
      PowerSeries.constantCoeff_subst_eq_zero
        (MvPowerSeries.constantCoeff_X ab)
        (mulEndoSeries R q)
        (constantCoeff_mulEndoSeries R q))

/-- Action of `torusEndoHom R q` on the `(i, j)`-th Serre-Tate coordinate variable `X ij`. -/
@[scoped simp]
theorem torusEndoHom_X (R : Type*) [CommRing R] {r s : ℕ} (q : ℕ) (ij : Fin r × Fin s) :
    torusEndoHom R q (MvPowerSeries.X ij) = (1 + MvPowerSeries.X ij) ^ q - 1 := by
  have hx : PowerSeries.HasSubst (MvPowerSeries.X ij : MvPowerSeries (Fin r × Fin s) R) :=
    PowerSeries.HasSubst.X ij
  rw [torusEndoHom, MvPowerSeries.substAlgHom_X]
  rw [mulEndoSeries, PowerSeries.subst_sub hx, PowerSeries.subst_pow hx,
    PowerSeries.subst_add hx, PowerSeries.subst_X hx, ← PowerSeries.coe_substAlgHom hx, map_one]

/-- Action of `torusEndoHom R q` on constant power series `C c`. -/
@[scoped simp]
theorem torusEndoHom_C (R : Type*) [CommRing R] (r s q : ℕ) (c : R) :
    torusEndoHom R (r := r) (s := s) q (MvPowerSeries.C c) = MvPowerSeries.C c := by
  change torusEndoHom R (r := r) (s := s) q
      (algebraMap R (MvPowerSeries (Fin r × Fin s) R) c) =
    algebraMap R (MvPowerSeries (Fin r × Fin s) R) c
  exact AlgHom.commutes (torusEndoHom R (r := r) (s := s) q) c

/-- At `q = 1`, `torusEndoHom R 1` is the identity algebra automorphism of the Serre-Tate ring. -/
theorem torusEndoHom_one_eq_id (R : Type*) [CommRing R] (r s : ℕ) :
    torusEndoHom R (r := r) (s := s) 1 = AlgHom.id R (MvPowerSeries (Fin r × Fin s) R) := by
  ext f d
  have hfam :
      (fun ab : Fin r × Fin s => PowerSeries.subst (MvPowerSeries.X ab) (mulEndoSeries R 1)) =
        (MvPowerSeries.X : Fin r × Fin s → MvPowerSeries (Fin r × Fin s) R) := by
    funext ab
    rw [mulEndoSeries_one, PowerSeries.subst_X (PowerSeries.HasSubst.X ab)]
  simp only [torusEndoHom, MvPowerSeries.substAlgHom_apply, AlgHom.id_apply, hfam,
    MvPowerSeries.subst_self, id_eq]

/-- `torusEndoHom R 1` is bijective on `MvPowerSeries (Fin r x Fin s) R`. -/
theorem bijective_torusEndoHom_one (R : Type*) [CommRing R] (r s : ℕ) :
    Function.Bijective (torusEndoHom R (r := r) (s := s) 1) := by
  rw [torusEndoHom_one_eq_id]
  exact Function.bijective_id

/-- Coordinatewise `[q]^*`-eigenlinearity on Serre-Tate coordinate logarithms. -/
theorem torusEndoHom_serreTateLog (K : Type*) [Field K] [CharZero K] {r s : ℕ}
    (q : ℕ) (ij : Fin r × Fin s) :
    torusEndoHom K q (serreTateLog K ij) = (q : K) • serreTateLog K ij := by
  have hb : MvPowerSeries.HasSubst (fun ab : Fin r × Fin s =>
      PowerSeries.subst (MvPowerSeries.X ab : MvPowerSeries (Fin r × Fin s) K)
        (mulEndoSeries K q)) :=
    MvPowerSeries.hasSubst_of_constantCoeff_zero fun ab =>
      PowerSeries.constantCoeff_subst_eq_zero (MvPowerSeries.constantCoeff_X ab)
        (mulEndoSeries K q) (constantCoeff_mulEndoSeries K q)
  have hx : PowerSeries.HasSubst (MvPowerSeries.X ij : MvPowerSeries (Fin r × Fin s) K) :=
    PowerSeries.HasSubst.X ij
  have hq : PowerSeries.HasSubst (mulEndoSeries K q) := hasSubst_mulEndoSeries K q
  simp only [torusEndoHom, serreTateLog, MvPowerSeries.substAlgHom_apply]
  rw [PowerSeries.subst_def (MvPowerSeries.X ij : MvPowerSeries (Fin r × Fin s) K)
      (formalLogSeries K), MvPowerSeries.subst_comp_subst_apply (R := K) hx.const hb]
  change PowerSeries.subst (MvPowerSeries.subst
      (fun ab => PowerSeries.subst (MvPowerSeries.X ab) (mulEndoSeries K q)) (MvPowerSeries.X ij))
      (formalLogSeries K) = (q : K) • PowerSeries.subst (MvPowerSeries.X ij) (formalLogSeries K)
  rw [MvPowerSeries.subst_X hb, ← PowerSeries.subst_comp_subst_apply hq hx (formalLogSeries K),
    subst_mulEndoSeries_formalLogSeries, PowerSeries.subst_smul hx]

/-- Rank-`(r x s)` Serre-Tate formal matrix logarithm `formalLogMatrix K r s`. -/
noncomputable def formalLogMatrix (K : Type*) [Field K] [CharZero K] (r s : ℕ) :
    Matrix (Fin r) (Fin s) (MvPowerSeries (Fin r × Fin s) K) := fun i j => serreTateLog K (i, j)

/-- Entry unfolding of `formalLogMatrix K r s` at `(i, j)`. -/
@[scoped simp]
theorem formalLogMatrix_apply (K : Type*) [Field K] [CharZero K] (r s : ℕ)
    (i : Fin r) (j : Fin s) : formalLogMatrix K r s i j = serreTateLog K (i, j) := rfl

/-- Every entry of `formalLogMatrix K r s` vanishes at the Serre-Tate origin `T = 0`. -/
@[scoped simp]
theorem constantCoeff_formalLogMatrix (K : Type*) [Field K] [CharZero K] (r s : ℕ)
    (i : Fin r) (j : Fin s) : MvPowerSeries.constantCoeff (formalLogMatrix K r s i j) = 0 :=
  constantCoeff_serreTateLog K (i, j)

/-- Matrix `[q]^*`-eigenlinearity under `torusEndoHom K q`. -/
theorem map_torusEndoHom_formalLogMatrix (K : Type*) [Field K] [CharZero K] (r s q : ℕ) :
    (formalLogMatrix K r s).map (torusEndoHom K q) = (q : K) • formalLogMatrix K r s := by
  ext i j d
  simp [formalLogMatrix_apply, torusEndoHom_serreTateLog]

/-- First-order Zariski tangent linear coefficient matrix `tangentLinMat M`. -/
noncomputable def tangentLinMat {R : Type*} [CommRing R] {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) (MvPowerSeries (Fin r × Fin s) R)) :
    Matrix (Fin r × Fin s) (Fin r × Fin s) R :=
  fun ij ab => MvPowerSeries.coeff (Finsupp.single ab 1) (M ij.1 ij.2)

/-- Entry unfolding for `tangentLinMat M`. -/
@[scoped simp]
theorem tangentLinMat_apply {R : Type*} [CommRing R] {r s : ℕ}
    (M : Matrix (Fin r) (Fin s) (MvPowerSeries (Fin r × Fin s) R)) (ij ab : Fin r × Fin s) :
    tangentLinMat M ij ab = MvPowerSeries.coeff (Finsupp.single ab 1) (M ij.1 ij.2) := rfl

/-- Origin linearization theorem: `tangentLinMat (formalLogMatrix K r s) = 1`. -/
theorem tangentLinMat_formalLogMatrix (K : Type*) [Field K] [CharZero K] (r s : ℕ) :
    tangentLinMat (formalLogMatrix K r s) = 1 := by
  ext ij ab
  rw [tangentLinMat_apply, formalLogMatrix_apply, coeff_linear_serreTateLog, Matrix.one_apply]
  by_cases h : ij = ab
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- Zariski tangent determinant of `formalLogMatrix K r s` is a unit (`det = 1`). -/
theorem isUnit_det_tangent_formalLogMatrix (K : Type*) [Field K] [CharZero K] (r s : ℕ) :
    IsUnit (Matrix.det (tangentLinMat (formalLogMatrix K r s))) := by
  rw [tangentLinMat_formalLogMatrix, Matrix.det_one]
  exact isUnit_one

/-- Katz-Eischen unit-root / invariant-differential change of trivialization
`trivLogMatrix P_L P_R = P_L * formalLogMatrix K r s * P_R^{-1}` under `GL_r(K) x GL_s(K)`. -/
noncomputable def trivLogMatrix {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (P_L : Matrix.GeneralLinearGroup (Fin r) K)
    (P_R : Matrix.GeneralLinearGroup (Fin s) K) :
    Matrix (Fin r) (Fin s) (MvPowerSeries (Fin r × Fin s) K) :=
  ((P_L : Matrix (Fin r) (Fin r) K).map MvPowerSeries.C) * formalLogMatrix K r s *
    (((P_R⁻¹ : Matrix.GeneralLinearGroup (Fin s) K) : Matrix (Fin s) (Fin s) K).map
      MvPowerSeries.C)

/-- Helper: mapping `MvPowerSeries.C` over square matrices preserves multiplication. -/
private theorem matrix_map_C_mul {σ R : Type*} [CommRing R] {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) R) :
    (A * B).map (MvPowerSeries.C (σ := σ) (R := R)) =
      A.map MvPowerSeries.C * B.map MvPowerSeries.C := by
  ext i j
  simp [Matrix.mul_apply]

/-- Helper: mapping `MvPowerSeries.C` over the `m x m` identity matrix gives `1`. -/
private theorem matrix_map_C_one {σ R : Type*} [CommRing R] (m : ℕ) :
    (1 : Matrix (Fin m) (Fin m) R).map (MvPowerSeries.C (σ := σ) (R := R)) = 1 :=
  Matrix.map_one MvPowerSeries.C (map_zero _) (map_one _)

/-- Identity basis change `(1, 1)` leaves `formalLogMatrix K r s` fixed. -/
@[scoped simp]
theorem trivLogMatrix_one (K : Type*) [Field K] [CharZero K] (r s : ℕ) :
    trivLogMatrix (1 : Matrix.GeneralLinearGroup (Fin r) K)
      (1 : Matrix.GeneralLinearGroup (Fin s) K) = formalLogMatrix K r s := by
  rw [trivLogMatrix, inv_one]
  change (1 : Matrix (Fin r) (Fin r) K).map MvPowerSeries.C * formalLogMatrix K r s *
    (1 : Matrix (Fin s) (Fin s) K).map MvPowerSeries.C = formalLogMatrix K r s
  rw [matrix_map_C_one, matrix_map_C_one, Matrix.one_mul, Matrix.mul_one]

/-- Group-action functoriality of `trivLogMatrix` under composition in `GL_r(K) x GL_s(K)`. -/
theorem trivLogMatrix_mul {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (P_L₁ P_L₂ : Matrix.GeneralLinearGroup (Fin r) K)
    (P_R₁ P_R₂ : Matrix.GeneralLinearGroup (Fin s) K) :
    trivLogMatrix (P_L₁ * P_L₂) (P_R₁ * P_R₂) =
      ((P_L₁ : Matrix (Fin r) (Fin r) K).map MvPowerSeries.C) * trivLogMatrix P_L₂ P_R₂ *
        (((P_R₁⁻¹ : Matrix.GeneralLinearGroup (Fin s) K) : Matrix (Fin s) (Fin s) K).map
          MvPowerSeries.C) := by
  rw [trivLogMatrix, trivLogMatrix, mul_inv_rev,
    Units.val_mul, Units.val_mul, matrix_map_C_mul, matrix_map_C_mul]
  simp only [Matrix.mul_assoc]

/-- Two-sided inversion recovering `formalLogMatrix K r s` from `trivLogMatrix P_L P_R`. -/
theorem inv_mul_trivLogMatrix_mul {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (P_L : Matrix.GeneralLinearGroup (Fin r) K) (P_R : Matrix.GeneralLinearGroup (Fin s) K) :
    (((P_L⁻¹ : Matrix.GeneralLinearGroup (Fin r) K) : Matrix (Fin r) (Fin r) K).map
        MvPowerSeries.C) * trivLogMatrix P_L P_R *
      ((P_R : Matrix (Fin s) (Fin s) K).map MvPowerSeries.C) = formalLogMatrix K r s := by
  have h1 := trivLogMatrix_mul P_L⁻¹ P_L P_R⁻¹ P_R
  rw [inv_mul_cancel, inv_mul_cancel, inv_inv, trivLogMatrix_one] at h1
  exact h1.symm

/-- `[q]^*`-equivariance of Katz-Eischen trivialization under `torusEndoHom K q`. -/
theorem map_torusEndoHom_trivLogMatrix {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (P_L : Matrix.GeneralLinearGroup (Fin r) K)
    (P_R : Matrix.GeneralLinearGroup (Fin s) K) (q : ℕ) :
    (trivLogMatrix P_L P_R).map (torusEndoHom K q) = (q : K) • trivLogMatrix P_L P_R := by
  refine Matrix.ext fun i j => ?_
  simp only [trivLogMatrix, Matrix.map_apply, Matrix.smul_apply, Matrix.mul_apply,
    map_sum, map_mul, torusEndoHom_C, formalLogMatrix_apply, torusEndoHom_serreTateLog,
    Finset.smul_sum, mul_smul_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.smul_sum, smul_mul_assoc]

/-- Explicit Kronecker-product formula for `tangentLinMat (trivLogMatrix P_L P_R)`. -/
theorem tangentLinMat_trivLogMatrix_apply {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (P_L : Matrix.GeneralLinearGroup (Fin r) K) (P_R : Matrix.GeneralLinearGroup (Fin s) K)
    (ij ab : Fin r × Fin s) :
    tangentLinMat (trivLogMatrix P_L P_R) ij ab =
      (P_L : Matrix (Fin r) (Fin r) K) ij.1 ab.1 *
        ((P_R⁻¹ : Matrix.GeneralLinearGroup (Fin s) K) : Matrix (Fin s) (Fin s) K) ab.2 ij.2 := by
  let L : Matrix (Fin r) (Fin r) K := P_L
  let Rinv : Matrix (Fin s) (Fin s) K := (P_R⁻¹ : Matrix.GeneralLinearGroup (Fin s) K)
  rw [tangentLinMat_apply, trivLogMatrix]
  simp only [Matrix.mul_apply, Matrix.map_apply, Finset.sum_mul, map_sum]
  change (∑ v : Fin s, ∑ u : Fin r,
      MvPowerSeries.coeff (Finsupp.single ab 1)
        (MvPowerSeries.C (L ij.1 u) * formalLogMatrix K r s u v *
          MvPowerSeries.C (Rinv v ij.2))) =
    L ij.1 ab.1 * Rinv ab.2 ij.2
  have hterm : ∀ v : Fin s, ∀ u : Fin r,
      MvPowerSeries.coeff (Finsupp.single ab 1)
        (MvPowerSeries.C (L ij.1 u) * formalLogMatrix K r s u v *
          MvPowerSeries.C (Rinv v ij.2)) =
      L ij.1 u * MvPowerSeries.coeff (Finsupp.single ab 1) (serreTateLog K (u, v)) *
        Rinv v ij.2 := by
    intro v u
    have hcomm : MvPowerSeries.C (L ij.1 u) * formalLogMatrix K r s u v *
        MvPowerSeries.C (Rinv v ij.2) =
      MvPowerSeries.C (L ij.1 u * Rinv v ij.2) * serreTateLog K (u, v) := by
      rw [formalLogMatrix_apply, map_mul]
      ring
    rw [hcomm, MvPowerSeries.coeff_C_mul]
    ring
  simp_rw [hterm, coeff_linear_serreTateLog]
  rw [Finset.sum_eq_single ab.2]
  · rw [Finset.sum_eq_single ab.1]
    · simp
    · intro u _ hu
      have huv : ab ≠ (u, ab.2) := fun heq => hu (congrArg Prod.fst heq).symm
      rw [ite_eq_right huv]
      ring
    · intro ha
      exact absurd (Finset.mem_univ ab.1) ha
  · intro v _ hv
    refine Finset.sum_eq_zero fun u _ => ?_
    have huv : ab ≠ (u, v) := fun heq => hv (congrArg Prod.snd heq).symm
    rw [ite_eq_right huv]
    ring
  · intro hb
    exact absurd (Finset.mem_univ ab.2) hb

/-- **Preservation of First-Order Zariski Tangent Invertibility**: for every pair
`(P_L, P_R)` in `GL_r(K) x GL_s(K)`, `tangentLinMat (trivLogMatrix P_L P_R)` has unit `det`. -/
theorem isUnit_det_tangent_trivLogMatrix {K : Type*} [Field K] [CharZero K] {r s : ℕ}
    (P_L : Matrix.GeneralLinearGroup (Fin r) K)
    (P_R : Matrix.GeneralLinearGroup (Fin s) K) :
    IsUnit (Matrix.det (tangentLinMat (trivLogMatrix P_L P_R))) := by
  let L : Matrix (Fin r) (Fin r) K := P_L
  let Linv : Matrix (Fin r) (Fin r) K := (P_L⁻¹ : Matrix.GeneralLinearGroup (Fin r) K)
  let R : Matrix (Fin s) (Fin s) K := P_R
  let Rinv : Matrix (Fin s) (Fin s) K := (P_R⁻¹ : Matrix.GeneralLinearGroup (Fin s) K)
  let N : Matrix (Fin r × Fin s) (Fin r × Fin s) K :=
    fun ab uv => Linv ab.1 uv.1 * R uv.2 ab.2
  have hmul : tangentLinMat (trivLogMatrix P_L P_R) * N = 1 := by
    ext ij uv
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hrow :
        (∑ a : Fin r, ∑ b : Fin s,
            tangentLinMat (trivLogMatrix P_L P_R) ij (a, b) * N (a, b) uv) =
          (∑ a : Fin r, L ij.1 a * Linv a uv.1) * (∑ b : Fin s, R uv.2 b * Rinv b ij.2) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [tangentLinMat_trivLogMatrix_apply]
      dsimp only [L, Linv, R, Rinv, N]
      ring
    rw [hrow, ← Matrix.mul_apply, ← Matrix.mul_apply]
    have hL1 : L * Linv = 1 := by
      dsimp only [L, Linv]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hR1 : R * Rinv = 1 := by
      dsimp only [R, Rinv]
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [hL1, hR1, Matrix.one_apply, Matrix.one_apply, Matrix.one_apply]
    by_cases h1 : ij.1 = uv.1
    · by_cases h2 : uv.2 = ij.2
      · have hij : ij = uv := Prod.ext h1 h2.symm
        simp [hij]
      · have hij : ij ≠ uv := fun heq => h2 (congrArg Prod.snd heq).symm
        simp [h2, hij]
    · have hij : ij ≠ uv := fun heq => h1 (congrArg Prod.fst heq)
      simp [h1, hij]
  have hdet : Matrix.det (tangentLinMat (trivLogMatrix P_L P_R)) * Matrix.det N = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact IsUnit.of_mul_eq_one _ hdet

/-! ### Section 4: Dwork-Frobenius Mod-`p` Congruences and Dwork Difference `p`-Integrality -/

/-- **Univariate Frobenius Formal-Torus Congruence**: `(1 + X)^p = 1 + X^p` in
`PowerSeries (ZMod p)` for prime `p`. -/
theorem one_add_X_pow_prime_zmod (p : ℕ) [Fact (Nat.Prime p)] :
    ((1 + PowerSeries.X : PowerSeries (ZMod p)) ^ p) = 1 + PowerSeries.X ^ p := by
  have hpoly : ((1 + Polynomial.X : Polynomial (ZMod p)) ^ p) = 1 + Polynomial.X ^ p := by
    rw [add_pow_char, one_pow]
  have hcoe := congrArg (fun f : Polynomial (ZMod p) => (f : PowerSeries (ZMod p))) hpoly
  simpa using hcoe

/-- Over `ZMod p` for prime `p`, `mulEndoSeries (ZMod p) p = X^p`. -/
@[scoped simp]
theorem mulEndoSeries_prime_zmod (p : ℕ) [Fact (Nat.Prime p)] :
    mulEndoSeries (ZMod p) p = PowerSeries.X ^ p := by
  rw [mulEndoSeries, one_add_X_pow_prime_zmod, add_sub_cancel_left]

/-- **Multivariate Serre-Tate Frobenius Congruence**: `(1 + T_{i, j})^p = 1 + T_{i, j}^p` in
`MvPowerSeries (Fin r x Fin s) (ZMod p)` for prime `p`. -/
theorem serreTate_one_add_X_pow_prime (p : ℕ) [Fact (Nat.Prime p)] {r s : ℕ}
    (ij : Fin r × Fin s) :
    ((1 + MvPowerSeries.X ij : MvPowerSeries (Fin r × Fin s) (ZMod p)) ^ p) =
      1 + MvPowerSeries.X ij ^ p := by
  have hx : PowerSeries.HasSubst (MvPowerSeries.X ij : MvPowerSeries (Fin r × Fin s) (ZMod p)) :=
    PowerSeries.HasSubst.X ij
  have h := congrArg (PowerSeries.substAlgHom hx) (one_add_X_pow_prime_zmod p)
  simpa [map_pow, map_add, map_one, PowerSeries.coe_substAlgHom, PowerSeries.subst_X hx] using h

/-- Over `ZMod p` for prime `p`, `torusEndoHom` acts on `X ij` as `X ij ^ p`. -/
theorem torusEndoHom_prime_X_zmod (p : ℕ) [Fact (Nat.Prime p)] {r s : ℕ}
    (ij : Fin r × Fin s) :
    torusEndoHom (ZMod p) p (MvPowerSeries.X ij) = MvPowerSeries.X ij ^ p := by
  rw [torusEndoHom_X, serreTate_one_add_X_pow_prime, add_sub_cancel_left]

/-- Cleared-denominator Dwork logarithmic difference operator `p • f - subst (X^p) f`. -/
noncomputable def dworkLogDiff (K : Type*) [CommRing K] (p : ℕ) (f : PowerSeries K) :
    PowerSeries K :=
  p • f - PowerSeries.subst (PowerSeries.X ^ p) f

/-- Constant coefficient of `dworkLogDiff K p f` vanishes for `p != 0` and `constantCoeff f = 0`. -/
@[scoped simp]
theorem constantCoeff_dworkLogDiff {K : Type*} [CommRing K] {p : ℕ} (hp : p ≠ 0)
    {f : PowerSeries K} (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.constantCoeff (dworkLogDiff K p f) = 0 := by
  rw [dworkLogDiff, map_sub, map_nsmul, PowerSeries.constantCoeff_subst_X_pow hp,
    hf, smul_zero, map_zero, sub_self]

/-- `dworkLogDiff K p f` satisfies `HasSubst` when `p != 0` and `constantCoeff f = 0`. -/
theorem hasSubst_dworkLogDiff {K : Type*} [CommRing K] {p : ℕ} (hp : p ≠ 0)
    {f : PowerSeries K} (hf : PowerSeries.constantCoeff f = 0) :
    PowerSeries.HasSubst (dworkLogDiff K p f) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_dworkLogDiff hp hf)

/-- Explicit coefficient formula for `dworkLogDiff K p f` when `p != 0`. -/
theorem coeff_dworkLogDiff {K : Type*} [CommRing K] {p : ℕ} (hp : p ≠ 0)
    (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (dworkLogDiff K p f) =
      p • PowerSeries.coeff n f - if p ∣ n then PowerSeries.coeff (n / p) f else 0 := by
  rw [dworkLogDiff, map_sub, map_nsmul, PowerSeries.coeff_subst_X_pow hp]
  simp

/-- **Dwork Operator vs. `[p]^*` Comparison**: `dworkLogDiff K p (formalLogSeries K)` equals
the difference between the `[p]^*` pullback and the `X -> X^p` pullback. -/
theorem dworkLogDiff_formalLogSeries_eq (K : Type*) [Field K] [CharZero K] (p : ℕ) :
    dworkLogDiff K p (formalLogSeries K) =
      PowerSeries.subst (mulEndoSeries K p) (formalLogSeries K) -
        PowerSeries.subst (PowerSeries.X ^ p) (formalLogSeries K) := by
  rw [dworkLogDiff, subst_mulEndoSeries_formalLogSeries, Nat.cast_smul_eq_nsmul]

/-- Rational Dwork-shifted formal logarithm `log(1 + X) - p^{-1} log(1 + X^p)` for `NeZero p`. -/
noncomputable def dworkShiftedLog (p : ℕ) [NeZero p] : PowerSeries ℚ :=
  formalLogSeries ℚ -
    ((Units.mk0 (p : ℚ) (Nat.cast_ne_zero.mpr (NeZero.ne p)))⁻¹ : ℚ) •
      PowerSeries.subst (PowerSeries.X ^ p) (formalLogSeries ℚ)

/-- Scaling `dworkShiftedLog p` by `(p : Q)` recovers `dworkLogDiff Q p (formalLogSeries Q)`. -/
theorem smul_dworkShiftedLog_eq (p : ℕ) [NeZero p] :
    (p : ℚ) • dworkShiftedLog p = dworkLogDiff ℚ p (formalLogSeries ℚ) := by
  have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne p)
  rw [dworkShiftedLog, Units.val_mk0, dworkLogDiff,
    smul_sub, smul_smul, mul_inv_cancel₀ hp, one_smul, Nat.cast_smul_eq_nsmul]

/-- Constant coefficient of `dworkShiftedLog p` equals `0`. -/
@[scoped simp]
theorem constantCoeff_dworkShiftedLog (p : ℕ) [NeZero p] :
    PowerSeries.constantCoeff (dworkShiftedLog p) = 0 := by
  have hp : p ≠ 0 := NeZero.ne p
  rw [dworkShiftedLog, map_sub, constantCoeff_formalLogSeries,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_subst_X_pow hp,
    constantCoeff_formalLogSeries, map_zero, smul_zero, sub_zero]

/-- `dworkShiftedLog p` satisfies `PowerSeries.HasSubst`. -/
theorem hasSubst_dworkShiftedLog (p : ℕ) [NeZero p] :
    PowerSeries.HasSubst (dworkShiftedLog p) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (constantCoeff_dworkShiftedLog p)

/-- Coefficient formula for `dworkShiftedLog p` at arbitrary degree `n`. -/
theorem coeff_dworkShiftedLog (p : ℕ) [NeZero p] (n : ℕ) :
    PowerSeries.coeff n (dworkShiftedLog p) =
      formalLogCoeff ℚ n - if p ∣ n then (p : ℚ)⁻¹ * formalLogCoeff ℚ (n / p) else 0 := by
  have hp : p ≠ 0 := NeZero.ne p
  rw [dworkShiftedLog, Units.val_mk0, map_sub, coeff_formalLogSeries,
    map_smul, PowerSeries.coeff_subst_X_pow hp, coeff_formalLogSeries, smul_eq_mul]
  split_ifs
  · rfl
  · rw [mul_zero]

/-- At degrees `n` not divisible by `p`, `dworkShiftedLog p` agrees with `formalLogSeries Q`. -/
theorem coeff_dworkShiftedLog_of_not_dvd (p : ℕ) [NeZero p] {n : ℕ} (hnd : ¬ p ∣ n) :
    PowerSeries.coeff n (dworkShiftedLog p) = formalLogCoeff ℚ n := by
  rw [coeff_dworkShiftedLog, ite_eq_right hnd, sub_zero]

/-- Linear coefficient `coeff 1 (dworkShiftedLog p) = 1` for every prime `p`. -/
@[scoped simp]
theorem coeff_one_dworkShiftedLog (p : ℕ) [Fact (Nat.Prime p)] :
    PowerSeries.coeff 1 (dworkShiftedLog p) = 1 :=
  (coeff_dworkShiftedLog_of_not_dvd p (Fact.out : Nat.Prime p).not_dvd_one).trans
    (formalLogCoeff_one ℚ)

/-- Raw logarithm non-integrality at every prime degree `p`. -/
theorem raw_formalLogSeries_not_int_at_prime (p : ℕ) [Fact (Nat.Prime p)] :
    ∀ z : ℤ, (z : ℚ) ≠ PowerSeries.coeff p (formalLogSeries ℚ) := by
  intro z hz
  have hp : Nat.Prime p := Fact.out
  obtain ⟨m, hm⟩ : ∃ m, p = m + 1 := Nat.exists_eq_succ_of_ne_zero hp.ne_zero
  have hmul : ((p : ℚ)) * PowerSeries.coeff p (formalLogSeries ℚ) = (-1 : ℚ) ^ m := by
    rw [hm, Nat.cast_add_one, coeff_formalLogSeries]
    exact mul_formalLogCoeff_succ ℚ m
  have heq : ((p : ℤ) * z : ℚ) = ((-1 : ℤ) ^ m : ℚ) := by
    push_cast
    rw [hz, hmul]
  have hint : (p : ℤ) * z = (-1 : ℤ) ^ m := by exact_mod_cast heq
  have hpunit : IsUnit (p : ℤ) :=
    isUnit_of_dvd_unit ⟨z, hint.symm⟩ (IsUnit.pow m (by decide))
  have hp2 : 2 ≤ p := hp.two_le
  rcases Int.isUnit_iff.mp hpunit with hp1 | hpm1
  · omega
  · omega

/-- **Odd-Prime Dwork Exact Vanishing at All `p`-Multiples**: for odd `p` and any `m : Nat`,
`coeff (p * m) (dworkShiftedLog p) = 0`. -/
theorem coeff_mul_dworkShiftedLog_of_odd (p : ℕ) [NeZero p] (hodd : Odd p) (m : ℕ) :
    PowerSeries.coeff (p * m) (dworkShiftedLog p) = 0 := by
  cases m with
  | zero =>
    rw [mul_zero, PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_dworkShiftedLog]
  | succ j =>
    have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
    have hdvd : p ∣ p * (j + 1) := dvd_mul_right p (j + 1)
    rw [coeff_dworkShiftedLog, ite_eq_left hdvd, Nat.mul_div_cancel_left (j + 1) hp_pos]
    obtain ⟨u, hu⟩ := hodd
    let e : ℕ := 2 * (u * j + u) + j
    have hpm : p * (j + 1) = e + 1 := by
      dsimp only [e]
      rw [hu]
      ring
    have hsign : (-1 : ℚ) ^ e = (-1 : ℚ) ^ j := by
      dsimp only [e]
      rw [pow_add, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hpm, formalLogCoeff_succ, formalLogCoeff_succ, hsign]
    have hcast : ((e : ℚ) + 1) = (p : ℚ) * ((j : ℚ) + 1) := by
      have hnat : ((e + 1 : ℕ) : ℚ) = ((p * (j + 1) : ℕ) : ℚ) := congrArg Nat.cast hpm.symm
      push_cast at hnat
      exact hnat
    rw [hcast, mul_inv]
    ring

/-- **Katz-Dwork Odd-Prime Degree-`p` Cancellation**: `coeff p (dworkShiftedLog p) = 0` for
every odd `p`. -/
theorem coeff_self_dworkShiftedLog_of_odd (p : ℕ) [NeZero p] (hodd : Odd p) :
    PowerSeries.coeff p (dworkShiftedLog p) = 0 := by
  simpa using coeff_mul_dworkShiftedLog_of_odd p hodd 1

/-- Rational denominator divisibility helper: `(n : Q) * q = (z : Q)` implies `q.den | n`. -/
private theorem rat_den_dvd_of_mul_eq_int {q : ℚ} {n : ℕ} (hn : n ≠ 0) {z : ℤ}
    (hz : (n : ℚ) * q = (z : ℚ)) : q.den ∣ n := by
  have hnq : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  have hq : q = (z : ℚ) / (n : ℚ) := by
    rw [eq_div_iff hnq, mul_comm]
    exact hz
  have hdiv : (z : ℚ) / (n : ℚ) = Rat.divInt z (n : ℤ) := by
    rw [Rat.divInt_eq_div]
    simp
  rw [hq, hdiv]
  exact Int.ofNat_dvd.mp (Rat.den_dvd z (n : ℤ))

/-- **Katz-Dwork Universal `p`-Local Integrality**: for every prime `p` and every degree `n`,
`Nat.Coprime p (coeff n (dworkShiftedLog p)).den`, placing `dworkShiftedLog p` in `Z_{(p)}[[X]]`. -/
theorem coprime_den_coeff_dworkShiftedLog (p : ℕ) [Fact (Nat.Prime p)] (n : ℕ) :
    Nat.Coprime p (PowerSeries.coeff n (dworkShiftedLog p)).den := by
  have hp : Nat.Prime p := Fact.out
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_dworkShiftedLog]
    exact Nat.coprime_one_right p
  | succ m =>
    by_cases hdvd : p ∣ (m + 1)
    · rcases hp.eq_two_or_odd' with rfl | hodd
      · obtain ⟨k, hk⟩ := hdvd
        cases k with
        | zero => omega
        | succ j =>
          rw [hk]
          have hd2 : (2 : ℕ) ∣ 2 * (j + 1) := dvd_mul_right 2 (j + 1)
          rw [coeff_dworkShiftedLog, ite_eq_left hd2,
            Nat.mul_div_cancel_left (j + 1) (by decide : 0 < 2)]
          have hm2 : 2 * (j + 1) = (2 * j + 1) + 1 := by ring
          rw [hm2, formalLogCoeff_succ, formalLogCoeff_succ]
          have hodd_pow : (-1 : ℚ) ^ (2 * j + 1) = -1 := by
            rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
          have hcast2 : (((2 * j + 1 : ℕ) : ℚ) + 1) = 2 * ((j : ℚ) + 1) := by
            push_cast
            ring
          rw [hodd_pow, hcast2, Nat.cast_ofNat]
          rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
          · have hev : (-1 : ℚ) ^ j = 1 := by rw [hr, ← two_mul, pow_mul, neg_one_sq, one_pow]
            have hj0 : ((j : ℚ) + 1) ≠ 0 := by positivity
            have hval : (-1 : ℚ) * (2 * ((j : ℚ) + 1))⁻¹ -
                (2 : ℚ)⁻¹ * (1 * ((j : ℚ) + 1)⁻¹) = -(((j : ℚ) + 1)⁻¹) := by
              field_simp [hj0]
              ring
            rw [hev, hval]
            have hclear : (((j + 1 : ℕ) : ℚ)) * (-(((j : ℚ) + 1)⁻¹)) = ((-1 : ℤ) : ℚ) := by
              push_cast
              field_simp [hj0]
            have hdvd_j : (-(((j : ℚ) + 1)⁻¹)).den ∣ (j + 1) :=
              rat_den_dvd_of_mul_eq_int (Nat.succ_ne_zero j) hclear
            refine Nat.Prime.coprime_iff_not_dvd (by decide) |>.mpr fun h2den => ?_
            have h2j : 2 ∣ j + 1 := dvd_trans h2den hdvd_j
            omega
          · have hod : (-1 : ℚ) ^ j = -1 := by
              rw [hr, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
            have hj0 : ((j : ℚ) + 1) ≠ 0 := by positivity
            have hzero : (-1 : ℚ) * (2 * ((j : ℚ) + 1))⁻¹ -
                (2 : ℚ)⁻¹ * ((-1 : ℚ) * ((j : ℚ) + 1)⁻¹) = 0 := by
              field_simp [hj0]
              ring
            rw [hod, hzero]
            exact Nat.coprime_one_right 2
      · obtain ⟨k, hk⟩ := hdvd
        rw [hk, coeff_mul_dworkShiftedLog_of_odd p hodd k]
        exact Nat.coprime_one_right p
    · rw [coeff_dworkShiftedLog_of_not_dvd p hdvd]
      have hclear : (((m + 1 : ℕ) : ℚ)) * formalLogCoeff ℚ (m + 1) =
          (((-1 : ℤ) ^ m : ℤ) : ℚ) := by
        rw [Int.cast_pow, Int.cast_neg, Int.cast_one, Nat.cast_add_one]
        exact mul_formalLogCoeff_succ ℚ m
      have hdvd_m : (formalLogCoeff ℚ (m + 1)).den ∣ (m + 1) :=
        rat_den_dvd_of_mul_eq_int (Nat.succ_ne_zero m) hclear
      refine hp.coprime_iff_not_dvd.mpr ?_
      intro hpden
      exact hdvd (dvd_trans hpden hdvd_m)

/-- Rank-`(r x s)` Serre-Tate matrix Dwork-shifted formal logarithm `dworkLogMatrix p r s`. -/
noncomputable def dworkLogMatrix (p : ℕ) [NeZero p] (r s : ℕ) :
    Matrix (Fin r) (Fin s) (MvPowerSeries (Fin r × Fin s) ℚ) :=
  fun i j => PowerSeries.subst (MvPowerSeries.X (i, j)) (dworkShiftedLog p)

/-- Entry unfolding of `dworkLogMatrix p r s`. -/
@[scoped simp]
theorem dworkLogMatrix_apply (p : ℕ) [NeZero p] (r s : ℕ) (i : Fin r) (j : Fin s) :
    dworkLogMatrix p r s i j =
      PowerSeries.subst (MvPowerSeries.X (i, j)) (dworkShiftedLog p) := rfl

/-- First-order Zariski tangent matrix of `dworkLogMatrix p r s` equals `1` for every prime `p`. -/
theorem tangentLinMat_dworkLogMatrix (p : ℕ) [Fact (Nat.Prime p)] (r s : ℕ) :
    tangentLinMat (dworkLogMatrix p r s) = 1 := by
  ext ij ab
  rw [tangentLinMat_apply, dworkLogMatrix_apply, PowerSeries.coeff_subst_single, Matrix.one_apply]
  by_cases h : ab = ij
  · subst h
    simp [coeff_one_dworkShiftedLog]
  · have hneq : Finsupp.single ab 1 ≠ Finsupp.single ij ((Finsupp.single ab 1) ij) := by
      intro heq
      have hval := DFunLike.congr_fun heq ab
      simp [h] at hval
    have hsymm : ij ≠ ab := Ne.symm h
    rw [ite_eq_right hneq, ite_eq_right hsymm]

/-- Zariski tangent determinant of `dworkLogMatrix p r s` is a unit in `Q` for every prime `p`. -/
theorem isUnit_det_tangent_dworkLogMatrix (p : ℕ) [Fact (Nat.Prime p)] (r s : ℕ) :
    IsUnit (Matrix.det (tangentLinMat (dworkLogMatrix p r s))) := by
  rw [tangentLinMat_dworkLogMatrix, Matrix.det_one]
  exact isUnit_one

/-- Every multi-index coefficient of `dworkLogMatrix p r s` is `p`-locally integral. -/
theorem coprime_den_coeff_dworkLogMatrix (p : ℕ) [Fact (Nat.Prime p)] (r s : ℕ)
    (i : Fin r) (j : Fin s) (d : (Fin r × Fin s) →₀ ℕ) :
    Nat.Coprime p (MvPowerSeries.coeff d (dworkLogMatrix p r s i j)).den := by
  rw [dworkLogMatrix_apply, PowerSeries.coeff_subst_single]
  split_ifs
  · exact coprime_den_coeff_dworkShiftedLog p (d (i, j))
  · exact Nat.coprime_one_right p

/-- Pure degree-`p` diagonal monomial vanishes in `dworkLogMatrix p r s` for odd `p`. -/
theorem coeff_single_prime_dworkLogMatrix_of_odd (p : ℕ) [NeZero p] (hodd : Odd p)
    (r s : ℕ) (i : Fin r) (j : Fin s) :
    MvPowerSeries.coeff (Finsupp.single (i, j) p) (dworkLogMatrix p r s i j) = 0 := by
  rw [dworkLogMatrix_apply, PowerSeries.coeff_subst_single]
  simp [coeff_self_dworkShiftedLog_of_odd p hodd]

/-! ### Section 5: Ground `(2, 3), p = 5` & `(3, 4), p = 7` Witnesses and Counterexamples -/

/-- Elementary unitriangular shear inverse identity `(I + t E_{a, b}) * (I - t E_{a, b}) = I`
for distinct indices `a != b` over any commutative ring `R`. -/
theorem unitriangular_shear_mul {R : Type*} [CommRing R] {n : ℕ} {a b : Fin n}
    (hab : a ≠ b) (t : R) :
    (Matrix.of fun i j : Fin n => if i = j then 1 else if i = a ∧ j = b then t else 0) *
      (Matrix.of fun i j : Fin n => if i = j then 1 else if i = a ∧ j = b then -t else 0) = 1 := by
  let E : R → Matrix (Fin n) (Fin n) R := fun c =>
    Matrix.of fun i j => if i = a ∧ j = b then c else 0
  have hsplit : ∀ c : R,
      (Matrix.of fun i j : Fin n => if i = j then 1 else if i = a ∧ j = b then c else 0) =
        1 + E c := by
    intro c
    ext i j
    simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, E]
    by_cases hij : i = j
    · subst hij
      have hnot : ¬ (i = a ∧ i = b) := fun h => hab (h.1.symm.trans h.2)
      simp [hnot]
    · simp [hij]
  have hEmul : E t * E (-t) = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    simp only [Matrix.of_apply, E]
    by_cases h1 : i = a ∧ k = b
    · simp only [h1, and_self, ↓reduceIte]
      have hne : b ≠ a := hab.symm
      simp [hne]
    · simp [h1]
  have hEadd : E t + E (-t) = 0 := by
    ext i j
    simp only [Matrix.add_apply, Matrix.zero_apply, Matrix.of_apply, E]
    split_ifs
    · ring
    · ring
  rw [hsplit t, hsplit (-t)]
  calc
    (1 + E t) * (1 + E (-t))
      = 1 + ((E t + E (-t)) + E t * E (-t)) := by
        simp only [mul_add, add_mul, Matrix.one_mul, Matrix.mul_one, add_assoc]
    _ = 1 := by rw [hEadd, hEmul, add_zero, add_zero]

/-- Explicit non-diagonal upper-unitriangular shear `I_2 + 2 E_{0, 1}` in `GL (Fin 2) Q`. -/
def shearLeft23 : Matrix.GeneralLinearGroup (Fin 2) ℚ where
  val := Matrix.of fun i j : Fin 2 => if i = j then 1 else if i = 0 ∧ j = 1 then 2 else 0
  inv := Matrix.of fun i j : Fin 2 => if i = j then 1 else if i = 0 ∧ j = 1 then -2 else 0
  val_inv := unitriangular_shear_mul (by decide) 2
  inv_val := by
    simpa using unitriangular_shear_mul (R := ℚ) (n := 2) (a := 0) (b := 1) (by decide) (-2)

/-- Explicit non-diagonal upper-unitriangular shear `I_3 + 3 E_{0, 2}` in `GL (Fin 3) Q`. -/
def shearRight23 : Matrix.GeneralLinearGroup (Fin 3) ℚ where
  val := Matrix.of fun i j : Fin 3 => if i = j then 1 else if i = 0 ∧ j = 2 then 3 else 0
  inv := Matrix.of fun i j : Fin 3 => if i = j then 1 else if i = 0 ∧ j = 2 then -3 else 0
  val_inv := unitriangular_shear_mul (by decide) 3
  inv_val := by
    simpa using unitriangular_shear_mul (R := ℚ) (n := 3) (a := 0) (b := 2) (by decide) (-3)

/-- Closed `0`-binder ground theorem: `trivLogMatrix shearLeft23 shearRight23` has invertible
`6 x 6` Zariski tangent matrix. -/
theorem isUnit_det_tangent_shear23 :
    IsUnit (Matrix.det (tangentLinMat (trivLogMatrix shearLeft23 shearRight23))) :=
  isUnit_det_tangent_trivLogMatrix shearLeft23 shearRight23

/-- Closed `0`-binder ground theorem exhibiting off-diagonal coordinate mixing of both shears. -/
theorem shear23_offDiag_mixing :
    0 < tangentLinMat (trivLogMatrix shearLeft23 shearRight23) (0, 0) (1, 0) ∧
      tangentLinMat (trivLogMatrix shearLeft23 shearRight23) (0, 2) (0, 0) < 0 := by
  have h1 : tangentLinMat (trivLogMatrix shearLeft23 shearRight23) (0, 0) (1, 0) = 2 := by
    rw [tangentLinMat_trivLogMatrix_apply]
    have hL : (shearLeft23 : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 2 := by simp [shearLeft23]
    have hR : ((shearRight23⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
        Matrix (Fin 3) (Fin 3) ℚ) 0 0 = 1 := by
      change shearRight23.inv 0 0 = 1
      simp [shearRight23]
    simp only [hL, hR, mul_one]
  have h2 : tangentLinMat (trivLogMatrix shearLeft23 shearRight23) (0, 2) (0, 0) = -3 := by
    rw [tangentLinMat_trivLogMatrix_apply]
    have hL : (shearLeft23 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1 := by simp [shearLeft23]
    have hR : ((shearRight23⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℚ) :
        Matrix (Fin 3) (Fin 3) ℚ) 0 2 = -3 := by
      change shearRight23.inv 0 2 = -3
      simp [shearRight23]
    simp only [hL, hR, one_mul]
  rw [h1, h2]
  norm_num

/-- **Sharpness Counterexample 1a**: at `p = 5`, `coeff 5 (formalLogSeries Q) = 1 / 5` vs `0`. -/
theorem coeff_five_raw_vs_dwork :
    PowerSeries.coeff 5 (formalLogSeries ℚ) = 1 / 5 ∧
      (∀ z : ℤ, (z : ℚ) ≠ PowerSeries.coeff 5 (formalLogSeries ℚ)) ∧
      PowerSeries.coeff 5 (dworkShiftedLog 5) = 0 := by
  have hp5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨?_, raw_formalLogSeries_not_int_at_prime 5,
    coeff_self_dworkShiftedLog_of_odd 5 (by decide)⟩
  rw [coeff_formalLogSeries]
  change formalLogCoeff ℚ (4 + 1) = 1 / 5
  rw [formalLogCoeff_succ]
  norm_num

/-- Ground evaluation on `GU(3, 4)` at `p = 7`: `coeff 7 = 1 / 7` vs `0`. -/
theorem coeff_seven_raw_vs_dwork :
    PowerSeries.coeff 7 (formalLogSeries ℚ) = 1 / 7 ∧
      (∀ z : ℤ, (z : ℚ) ≠ PowerSeries.coeff 7 (formalLogSeries ℚ)) ∧
      PowerSeries.coeff 7 (dworkShiftedLog 7) = 0 := by
  have hp7 : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine ⟨?_, raw_formalLogSeries_not_int_at_prime 7,
    coeff_self_dworkShiftedLog_of_odd 7 (by decide)⟩
  rw [coeff_formalLogSeries]
  change formalLogCoeff ℚ (6 + 1) = 1 / 7
  rw [formalLogCoeff_succ]
  norm_num

/-- **Sharpness Counterexample 2**: `(1 + X)^4 != 1 + X^4` in `PowerSeries (ZMod 4)`. -/
theorem frob_congruence_fails_zmod4 :
    PowerSeries.coeff 2 ((1 + PowerSeries.X : PowerSeries (ZMod 4)) ^ 4) = 2 ∧
      ((1 + PowerSeries.X : PowerSeries (ZMod 4)) ^ 4) ≠ 1 + PowerSeries.X ^ 4 := by
  have hexpand : ((1 + PowerSeries.X : PowerSeries (ZMod 4)) ^ 4) =
      1 + 4 * PowerSeries.X + 6 * PowerSeries.X ^ 2 +
        4 * PowerSeries.X ^ 3 + PowerSeries.X ^ 4 := by ring
  have hc2 : PowerSeries.coeff 2 ((1 + PowerSeries.X : PowerSeries (ZMod 4)) ^ 4) = 2 := by
    rw [hexpand]
    simp only [map_add, PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
    have h4x : PowerSeries.coeff 2 (4 * PowerSeries.X : PowerSeries (ZMod 4)) = 0 := by
      change PowerSeries.coeff 2 (PowerSeries.C (4 : ZMod 4) * PowerSeries.X) = 0
      simp
    have h6x2 : PowerSeries.coeff 2 (6 * PowerSeries.X ^ 2 : PowerSeries (ZMod 4)) = 2 := by
      change PowerSeries.coeff 2 (PowerSeries.C (6 : ZMod 4) * PowerSeries.X ^ 2) = 2
      rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_self]
      decide
    have h4x3 : PowerSeries.coeff 2 (4 * PowerSeries.X ^ 3 : PowerSeries (ZMod 4)) = 0 := by
      change PowerSeries.coeff 2 (PowerSeries.C (4 : ZMod 4) * PowerSeries.X ^ 3) = 0
      simp
    rw [h4x, h6x2, h4x3]
    decide
  refine ⟨hc2, fun heq => (by decide : (2 : ZMod 4) ≠ 0) ?_⟩
  have hrhs : PowerSeries.coeff 2 (1 + PowerSeries.X ^ 4 : PowerSeries (ZMod 4)) = 0 := by
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  rw [← hc2, heq, hrhs]

/-- Multivariate Serre-Tate composite-modulus counterexample on `GU(2, 3)` over `ZMod 4`. -/
theorem serreTate_frob_fails_zmod4 :
    ((1 + MvPowerSeries.X ((0 : Fin 2), (0 : Fin 3)) :
        MvPowerSeries (Fin 2 × Fin 3) (ZMod 4)) ^ 4) ≠
      1 + MvPowerSeries.X ((0 : Fin 2), (0 : Fin 3)) ^ 4 := by
  intro heq
  let ij0 : Fin 2 × Fin 3 := (0, 0)
  have hx : PowerSeries.HasSubst
      (MvPowerSeries.X ij0 : MvPowerSeries (Fin 2 × Fin 3) (ZMod 4)) := PowerSeries.HasSubst.X ij0
  have hexp : ((1 + MvPowerSeries.X ij0 : MvPowerSeries (Fin 2 × Fin 3) (ZMod 4)) ^ 4) =
      PowerSeries.subst (MvPowerSeries.X ij0) ((1 + PowerSeries.X : PowerSeries (ZMod 4)) ^ 4) := by
    rw [PowerSeries.subst_pow hx, PowerSeries.subst_add hx, PowerSeries.subst_X hx,
      ← PowerSeries.coe_substAlgHom hx, map_one]
  have hrhs : (1 + MvPowerSeries.X ij0 ^ 4 : MvPowerSeries (Fin 2 × Fin 3) (ZMod 4)) =
      PowerSeries.subst (MvPowerSeries.X ij0) (1 + PowerSeries.X ^ 4 : PowerSeries (ZMod 4)) := by
    rw [PowerSeries.subst_add hx, PowerSeries.subst_pow hx, PowerSeries.subst_X hx,
      ← PowerSeries.coe_substAlgHom hx, map_one]
  have h2 := congrArg (MvPowerSeries.coeff (Finsupp.single ij0 2)) heq
  rw [hexp, hrhs, PowerSeries.coeff_subst_single, PowerSeries.coeff_subst_single] at h2
  simp only [Finsupp.single_eq_same, ↓reduceIte, frob_congruence_fails_zmod4.1] at h2
  have hc0 : PowerSeries.coeff 2 (1 + PowerSeries.X ^ 4 : PowerSeries (ZMod 4)) = 0 := by
    simp [PowerSeries.coeff_one, PowerSeries.coeff_X_pow]
  exact (by decide : (2 : ZMod 4) ≠ 0) (h2.trans hc0)

/-- **Sharpness Counterexample 3**: `coeff 2 (dworkShiftedLog 2) = -1 != 0`. -/
theorem even_prime_dworkShiftedLog_jump :
    PowerSeries.coeff 2 (dworkShiftedLog 2) = -1 ∧
      PowerSeries.coeff 2 (dworkShiftedLog 2) ≠ 0 := by
  have hc2 : PowerSeries.coeff 2 (dworkShiftedLog 2) = -1 := by
    rw [coeff_dworkShiftedLog, ite_eq_left (dvd_refl 2), Nat.div_self (by decide : 0 < 2)]
    change formalLogCoeff ℚ (1 + 1) - (2 : ℚ)⁻¹ * formalLogCoeff ℚ 1 = -1
    rw [formalLogCoeff_succ, formalLogCoeff_one]
    norm_num
  exact ⟨hc2, hc2.symm ▸ by norm_num⟩

end AlgebraicGeometry.ShimuraVarieties.FormalMatrixLog
