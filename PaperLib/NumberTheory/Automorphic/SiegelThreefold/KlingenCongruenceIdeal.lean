/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.AndrianovSpinorEuler
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenConstantTerm
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenEisensteinCongruence
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.UrbanSymplecticGma
public import PaperLib.NumberTheory.ShimuraVarieties.BoundaryEisenGsp4
public import Mathlib.RingTheory.Ideal.Cotangent

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Klingen Boundary Ray Lift, Simultaneous Spinor Eigenforms, and Quadruple Congruence Ideal

Develops the exact Klingen boundary ray section `klingenRayLift`, simultaneous spinor Hecke
eigenforms over arbitrary commutative rings, Andrianov Satake and `BoundaryEisenGsp4` weight
matching, the genuine `SiegelQExp`-valued Klingen boundary carrier `klingenQExpCarrier`, quadruple
congruence-ideal equality, the Wiles--Hida cotangent/congruence colength identity, and
unit-constant-term collapse sharpness, proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `klingenRayLift`: exact `R`-algebra section `PowerSeries R →ₐ[R] SiegelQExp R` of
  `SiegelQExp.phi1`.
* `gl2EisensteinIntQExp`, `klingenBoundaryEigenLift`: cleared `ℤ`-integral genus-$1$ Eisenstein
  series and its simultaneous scalar-weight `spinorHeckeOp (2 * m + 2) 1 q`-eigenform lift.
* `klingenThreefoldSatake`, `klingenGspWeight`: canonical Klingen threefold Satake parameter and
  dominant `GSp₄` coefficient weight matching `BoundaryEisenGsp4`.
* `cuspDiagOneQExp`, `KlingenModuleSpace`, `klingenQExpOf`, `klingenQExpCarrier`: genuine
  `SiegelQExp R`-valued `KlingenBoundaryCarrier` over `CongruenceHeckeAlgebra R η`.

## Main results

* `spinorHeckeOp_klingenRayLift`, `spinorHeckeOp_klingenBoundaryEigenLift`: exact global spinor
  Hecke intertwining on `HalfIntSym2Pos` and simultaneous eigenform law for every prime `q`.
* `spinorHeckeTrace_klingenThreefoldSatake`, `klingenGspWeight_bridge`: exact quartic spinor Euler
  factorization and Kostant boundary-weight bridge to `AndrianovSpinorEuler` and
  `BoundaryEisenGsp4`.
* `klingenQExpCarrier_quadruple_congruenceIdeal_eq`, `klingenCotangent_length_eq_hidaCongruence`,
  `klingenQExpCarrier_unit_collapse_sharpness`: quadruple congruence-ideal equality, Wiles--Hida
  cotangent/congruence colength identity in `ℕ∞`, and unit-collapse sharpness.

## References

* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer, Berlin, 1987.
* E. Urban, *Selmer groups and the Eisenstein--Klingen ideal*, Duke Math. J. **106** (2001),
  485--525.
* A. Wiles, *Modular elliptic curves and Fermat's Last Theorem*, Ann. of Math. (2) **141** (1995),
  443--551.
-/

public section

noncomputable section

open NumberField Polynomial
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.AndrianovSpinorEuler
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenConstantTerm
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenEisensteinCongruence
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenFourierIntegral
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelQExpansion
open PaperLib.NumberTheory.Automorphic.SiegelThreefold.UrbanSymplecticGma
open NumberTheory.ShimuraVarieties.BoundaryEisenGsp4
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenCongruenceIdeal

/-! ### 1. Exact Klingen Boundary Ray Section and Simultaneous Spinor Hecke Eigenform -/

section RayLiftAndEigenform

/-- Canonical `R`-algebra boundary ray section `PowerSeries R →ₐ[R] SiegelQExp R` embedding a
genus-$1$ `q`-expansion along the Klingen ray `T = diag(n, 0)` (`T.m = 0`). -/
@[expose]
def klingenRayLift {R : Type*} [CommRing R] : PowerSeries R →ₐ[R] SiegelQExp R where
  toFun f := ⟨fun T ↦ if T.m = 0 then PowerSeries.coeff T.n f else 0⟩
  map_one' := by
    ext T
    by_cases hT : T = 0
    · subst hT; simp
    · simp only [SiegelQExp.coeff_one, hT, ↓reduceIte]
      split_ifs with hm
      · have hn0 : T.n ≠ 0 := fun hn ↦
          hT (HalfIntSym2Pos.ext hn (HalfIntSym2Pos.r_eq_zero_of_m_eq_zero hm) hm)
        simp [PowerSeries.coeff_one, hn0]
      · rfl
  map_mul' f g := by
    ext T
    rw [SiegelQExp.coeff_mul]
    dsimp only
    by_cases hm : T.m = 0
    · rw [ite_eq_left hm, PowerSeries.coeff_mul]
      have hT : T = HalfIntSym2Pos.klingenDiag T.n := HalfIntSym2Pos.eq_klingenDiag_of_m_eq_zero hm
      rw [hT]
      symm
      refine Finset.sum_nbij'
        (fun p ↦ (p.1.n, p.2.n))
        (fun q ↦ (HalfIntSym2Pos.klingenDiag q.1, HalfIntSym2Pos.klingenDiag q.2))
        ?_ ?_ ?_ ?_ ?_
      · intro p hp
        rw [HalfIntSym2Pos.mem_antidiagonal] at hp
        rw [Finset.mem_antidiagonal]
        exact congrArg HalfIntSym2Pos.n hp
      · intro q hq
        rw [Finset.mem_antidiagonal] at hq
        rw [HalfIntSym2Pos.mem_antidiagonal, ← HalfIntSym2Pos.klingenDiag_add, hq]
        rfl
      · intro p hp
        rw [HalfIntSym2Pos.mem_antidiagonal] at hp
        have hm' : p.1.m + p.2.m = 0 := congrArg HalfIntSym2Pos.m hp
        exact Prod.ext
          (HalfIntSym2Pos.eq_klingenDiag_of_m_eq_zero (Nat.add_eq_zero_iff.mp hm').1).symm
          (HalfIntSym2Pos.eq_klingenDiag_of_m_eq_zero (Nat.add_eq_zero_iff.mp hm').2).symm
      · intro q _; rfl
      · intro p hp
        rw [HalfIntSym2Pos.mem_antidiagonal] at hp
        have hm' : p.1.m + p.2.m = 0 := congrArg HalfIntSym2Pos.m hp
        simp [(Nat.add_eq_zero_iff.mp hm').1, (Nat.add_eq_zero_iff.mp hm').2]
    · rw [ite_eq_right hm]
      symm
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [HalfIntSym2Pos.mem_antidiagonal] at hp
      have hm_sum : p.1.m + p.2.m = T.m := congrArg HalfIntSym2Pos.m hp
      by_cases hm1 : p.1.m = 0
      · have hm2 : p.2.m ≠ 0 := by omega
        simp [hm2]
      · simp [hm1]
  map_zero' := by ext T; simp
  map_add' f g := by ext T; rw [SiegelQExp.coeff_add]; dsimp only; split_ifs <;> simp
  commutes' c := by
    ext T
    simp only [SiegelQExp.algebraMap_apply, SiegelQExp.coeff_C, PowerSeries.algebraMap_apply]
    by_cases hT : T = 0
    · subst hT; simp
    · simp only [hT, ↓reduceIte]
      split_ifs with hm
      · have hn0 : T.n ≠ 0 := fun hn ↦
          hT (HalfIntSym2Pos.ext hn (HalfIntSym2Pos.r_eq_zero_of_m_eq_zero hm) hm)
        simp [PowerSeries.coeff_C, hn0]
      · rfl

@[simp]
theorem coeff_klingenRayLift {R : Type*} [CommRing R] (f : PowerSeries R) (T : HalfIntSym2Pos) :
    (klingenRayLift f).coeff T = if T.m = 0 then PowerSeries.coeff T.n f else 0 := rfl

@[simp]
theorem phi1_klingenRayLift {R : Type*} [CommRing R] (f : PowerSeries R) :
    SiegelQExp.phi1 (klingenRayLift f) = f := by
  ext n
  simp

theorem phi0_klingenRayLift {R : Type*} [CommRing R] (f : PowerSeries R) :
    SiegelQExp.phi0 (klingenRayLift f) = PowerSeries.constantCoeff f := by
  rw [← SiegelQExp.constantCoeff_phi1, phi1_klingenRayLift]

/-- Base change commutes with `klingenRayLift`. -/
theorem map_klingenRayLift {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : PowerSeries R) :
    SiegelQExp.map φ (klingenRayLift f) = klingenRayLift (PowerSeries.map φ f) := by
  ext T
  simp only [SiegelQExp.coeff_map, coeff_klingenRayLift]
  split_ifs <;> simp

/-- **Exact Global Spinor Hecke Intertwining for `klingenRayLift`**: on ALL of `HalfIntSym2Pos`,
the $\mathrm{SL}_2(\mathbb{Z})$-equivariant scalar-weight operator
`spinorHeckeOp k χq q (klingenRayLift f)` equals
`klingenRayLift ((1 + q ^ (k - 2) * χq) • gl2HeckeOp k χq q f)`. -/
theorem spinorHeckeOp_klingenRayLift {R : Type*} [CommRing R] {q : ℕ} (hq : 0 < q)
    {k : ℕ} (hk : 2 ≤ k) (χq : R) (f : PowerSeries R) :
    spinorHeckeOp k χq q (klingenRayLift f) =
      klingenRayLift ((1 + (q : R) ^ (k - 2) * χq) • gl2HeckeOp k χq q f) := by
  ext T
  by_cases hm : T.m = 0
  · have hT : T = HalfIntSym2Pos.klingenDiag T.n := HalfIntSym2Pos.eq_klingenDiag_of_m_eq_zero hm
    rw [hT, ← SiegelQExp.coeff_phi1, phi1_spinorHeckeOp hq hk, phi1_klingenRayLift,
      coeff_klingenRayLift]
    simp
  · rw [coeff_spinorHeckeOp hq]
    conv_rhs => rw [coeff_klingenRayLift, ite_eq_right hm]
    have h1 : (klingenRayLift f).coeff (scaleMat q T) = 0 := by
      change (if q * T.m = 0 then _ else 0) = 0
      rw [ite_eq_right (mul_ne_zero hq.ne' hm)]
    have h2 : (if hqm : q ∣ T.m then
        (klingenRayLift f).coeff (divMMat q T hqm) else 0) = 0 := by
      split_ifs with hqm
      · have hdiv : T.m / q ≠ 0 :=
          Nat.div_ne_zero_iff.mpr ⟨hq.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hqm⟩
        rw [coeff_klingenRayLift, divMMat_m, ite_eq_right hdiv]
      · rfl
    have h3 : (∑ c : Fin q,
        if hc : (q : ℤ) ∣ shearN c.1 T then
          (klingenRayLift f).coeff (shearDivNMat hq c.1 T hc) else 0) = 0 := by
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      split_ifs with hc
      · rw [coeff_klingenRayLift, shearDivNMat_m, ite_eq_right (mul_ne_zero hq.ne' hm)]
      · rfl
    have h4 : (if hall : q ∣ T.n ∧ (q : ℤ) ∣ T.r ∧ q ∣ T.m then
        (q : R) ^ (2 * k - 3) * χq ^ 2 *
          (klingenRayLift f).coeff (divAllMat hq T hall.1 hall.2.1 hall.2.2) else 0) = 0 := by
      split_ifs with hall
      · have hdiv : T.m / q ≠ 0 :=
          Nat.div_ne_zero_iff.mpr ⟨hq.ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hall.2.2⟩
        rw [coeff_klingenRayLift, divAllMat_m, ite_eq_right hdiv, mul_zero]
      · rfl
    rw [h1, h2, h3, h4]
    ring

/-- Cleared `ℤ`-integral genus-$1$ Eisenstein series
`-(B_k).num + 2 k (B_k).den ∑_{n ≥ 1} σ_{k-1}(n) q^n ∈ PowerSeries ℤ`. -/
@[expose]
def gl2EisensteinIntQExp (k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦
    if n = 0 then -(_root_.bernoulli k).num
    else ((2 * k * (_root_.bernoulli k).den : ℕ) : ℤ) *
      (ArithmeticFunction.sigma (k - 1) n : ℤ)

/-- Base change of `gl2EisensteinIntQExp k` to `ℚ` equals
`2 k (B_k).den • gl2EisensteinQExp k` for every `k ≥ 1`. -/
theorem map_gl2EisensteinIntQExp {k : ℕ} (hk : 1 ≤ k) :
    PowerSeries.map (Int.castRingHom ℚ) (gl2EisensteinIntQExp k) =
      ((2 * k * (_root_.bernoulli k).den : ℕ) : ℚ) • gl2EisensteinQExp k := by
  ext n
  rw [PowerSeries.coeff_map, map_smul, smul_eq_mul]
  simp only [Int.coe_castRingHom]
  dsimp only [gl2EisensteinIntQExp]
  rw [PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst hn
    rw [ite_eq_left rfl, coeff_gl2EisensteinQExp_zero]
    have hden0 : ((_root_.bernoulli k).den : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (_root_.bernoulli k).den_nz
    have hk0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnd : _root_.bernoulli k * ((_root_.bernoulli k).den : ℚ) =
        ((_root_.bernoulli k).num : ℚ) :=
      (congrArg (· * ((_root_.bernoulli k).den : ℚ)) (Rat.num_div_den _).symm).trans
        (div_mul_cancel₀ _ hden0)
    push_cast
    field_simp
    linear_combination hnd
  · rw [ite_eq_right hn, coeff_gl2EisensteinQExp_of_ne_zero k hn]
    push_cast
    ring

/-- Exact `GL₂` Hecke eigenform property of `gl2EisensteinIntQExp k` over `ℤ` and over any
commutative ring `R`. -/
theorem gl2HeckeOp_gl2EisensteinIntQExp (R : Type*) [CommRing R] {k q : ℕ} (hk : 1 ≤ k)
    (hq : q.Prime) :
    gl2HeckeOp k (1 : R) q (PowerSeries.map (Int.castRingHom R) (gl2EisensteinIntQExp k)) =
      (1 + (q : R) ^ (k - 1)) •
        PowerSeries.map (Int.castRingHom R) (gl2EisensteinIntQExp k) := by
  have hZ : gl2HeckeOp k (1 : ℤ) q (gl2EisensteinIntQExp k) =
      (1 + (q : ℤ) ^ (k - 1)) • gl2EisensteinIntQExp k := by
    ext n
    apply Int.cast_injective (α := ℚ)
    have hQ := congrArg (PowerSeries.coeff n) (gl2HeckeOp_gl2EisensteinQExp k hq)
    rw [coeff_gl2HeckeOp, map_smul, smul_eq_mul]
    rw [coeff_gl2HeckeOp, map_smul, smul_eq_mul] at hQ
    have hcoeff : ∀ m : ℕ, ((PowerSeries.coeff m (gl2EisensteinIntQExp k) : ℤ) : ℚ) =
        ((2 * k * (_root_.bernoulli k).den : ℕ) : ℚ) *
          PowerSeries.coeff m (gl2EisensteinQExp k) := fun m ↦ by
      have hm := congrArg (PowerSeries.coeff m) (map_gl2EisensteinIntQExp hk)
      simpa only [PowerSeries.coeff_map, Int.coe_castRingHom, map_smul, smul_eq_mul] using hm
    push_cast
    rw [hcoeff (q * n), hcoeff n]
    split_ifs with hqn
    · rw [ite_eq_left hqn] at hQ
      rw [hcoeff (n / q)]
      linear_combination ((2 * k * (_root_.bernoulli k).den : ℕ) : ℚ) * hQ
    · rw [ite_eq_right hqn] at hQ
      linear_combination ((2 * k * (_root_.bernoulli k).den : ℕ) : ℚ) * hQ
  ext n
  have hZn := congrArg (fun p ↦ ((PowerSeries.coeff n p : ℤ) : R)) hZ
  rw [coeff_gl2HeckeOp, map_smul, smul_eq_mul] at hZn
  simp only [coeff_gl2HeckeOp, map_smul, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_pow,
    Int.cast_one, Int.cast_natCast, PowerSeries.coeff_map, Int.coe_castRingHom] at hZn ⊢
  split_ifs at hZn ⊢ <;> simpa using hZn

/-- **Exact Simultaneous Spinor Hecke Eigenform Lift**: lifts `η • gl2EisensteinIntQExp (2m+2)`
into `SiegelQExp R` via `klingenRayLift`, producing a concrete `SiegelQExp R` that is an exact
eigenform of the $\mathrm{SL}_2(\mathbb{Z})$-equivariant scalar-weight operator
`spinorHeckeOp (2 * m + 2) 1 q` for every prime `q`. -/
@[expose]
def klingenBoundaryEigenLift (R : Type*) [CommRing R] (η : R) (m : ℕ) : SiegelQExp R :=
  klingenRayLift (η • PowerSeries.map (Int.castRingHom R) (gl2EisensteinIntQExp (2 * m + 2)))

/-- Exact simultaneous spinor Hecke eigenform theorem for `klingenBoundaryEigenLift` at every prime
`q`, with eigenvalue `siegelEisensteinEigenvalue (2 * m + 2) 1 q`. -/
theorem spinorHeckeOp_klingenBoundaryEigenLift
    {R : Type*} [CommRing R] (η : R) (m : ℕ) {q : ℕ} (hq : q.Prime) :
    spinorHeckeOp (2 * m + 2) (1 : R) q (klingenBoundaryEigenLift R η m) =
      siegelEisensteinEigenvalue (2 * m + 2) (1 : R) q •
        klingenBoundaryEigenLift R η m := by
  dsimp only [klingenBoundaryEigenLift]
  rw [spinorHeckeOp_klingenRayLift hq.pos (by omega),
    map_smul (gl2HeckeOp (2 * m + 2) 1 q),
    gl2HeckeOp_gl2EisensteinIntQExp R (by omega) hq,
    smul_comm η, smul_smul, show (1 + (q : R) ^ (2 * m + 2 - 2) * (1 : R)) *
        (1 + (q : R) ^ (2 * m + 2 - 1)) =
      siegelEisensteinEigenvalue (2 * m + 2) (1 : R) q by
      rw [siegelEisensteinEigenvalue_eq_mul (by omega)]; ring, map_smul]

/-- Klingen threefold spinor eigenvalue `1 + q ψ_q + q^{2m+1} + q^{2m+2} ψ_q` at weight
`(2 * m + 2, 3)` and Klingen character value `ψ_q`. -/
@[expose]
def klingenThreefoldEigenvalue {R : Type*} [CommRing R] (m : ℕ) (ψq : R) (q : ℕ) : R :=
  1 + (q : R) * ψq + (q : R) ^ (2 * m + 1) + (q : R) ^ (2 * m + 2) * ψq

end RayLiftAndEigenform

/-! ### 2. Andrianov Satake Parameters, `BoundaryEisenGsp4` Bridge, and Congruence Ideal -/

section SatakeAndBoundaryCarrier

/-- Canonical Siegel threefold Klingen Eisenstein Satake parameter at weight `(2 * m + 2, 3)` with
spinor roots `(1, q ψ_q, q^{2m+1}, q^{2m+2} ψ_q)` and similitude `q^{2m+2} ψ_q`. -/
@[expose]
def klingenThreefoldSatake {R : Type*} [CommRing R] (q ψq : Rˣ) (m : ℕ) :
    SatakeParameters R :=
  ⟨1, q * ψq, q ^ (2 * m + 1)⟩

/-- **Exact Andrianov Spinor Euler Polynomial and Trace Identity for `klingenThreefoldSatake`**:
matches `klingenThreefoldEigenvalue m ψq q` and factors the
quartic spinor Euler polynomial into four explicit linear factors. -/
theorem spinorHeckeTrace_klingenThreefoldSatake {R : Type*} [CommRing R] (q ψq : Rˣ) (m : ℕ) :
    let s := klingenThreefoldSatake q ψq m
    spinorHeckeTrace s =
        1 + (q : R) * (ψq : R) + (q : R) ^ (2 * m + 1) + (q : R) ^ (2 * m + 2) * (ψq : R) ∧
      s.similitude = (q : R) ^ (2 * m + 2) * (ψq : R) ∧
      spinorPoly s =
        (1 - X) * (1 - C ((q : R) * (ψq : R)) * X) *
          (1 - C ((q : R) ^ (2 * m + 1)) * X) *
          (1 - C ((q : R) ^ (2 * m + 2) * (ψq : R)) * X) := by
  dsimp only
  have hpow : (q : R) * (q : R) ^ (2 * m + 1) = (q : R) ^ (2 * m + 2) := (pow_succ' _ _).symm
  have hb0 : (klingenThreefoldSatake q ψq m).spinorRoot 0 = 1 := rfl
  have hb1 : (klingenThreefoldSatake q ψq m).spinorRoot 1 = (q : R) * (ψq : R) := by
    change (1 : R) * ((q : R) * (ψq : R)) = _; rw [one_mul]
  have hb2 : (klingenThreefoldSatake q ψq m).spinorRoot 2 = (q : R) ^ (2 * m + 1) := by
    change (1 : R) * ((q ^ (2 * m + 1) : Rˣ) : R) = _
    rw [one_mul, Units.val_pow_eq_pow_val]
  have hb3 : (klingenThreefoldSatake q ψq m).spinorRoot 3 = (q : R) ^ (2 * m + 2) * (ψq : R) := by
    change (1 : R) * ((q : R) * (ψq : R)) * ((q ^ (2 * m + 1) : Rˣ) : R) = _
    rw [one_mul, Units.val_pow_eq_pow_val]
    linear_combination (ψq : R) * hpow
  refine ⟨?_, ?_, ?_⟩
  · change ∑ i : Fin 4, (klingenThreefoldSatake q ψq m).spinorRoot i = _
    rw [Fin.sum_univ_four, hb0, hb1, hb2, hb3]
  · change (1 : R) ^ 2 * ((q : R) * (ψq : R)) * ((q ^ (2 * m + 1) : Rˣ) : R) = _
    rw [one_pow, one_mul, Units.val_pow_eq_pow_val]
    linear_combination (ψq : R) * hpow
  · change ∏ i : Fin 4, (1 - C ((klingenThreefoldSatake q ψq m).spinorRoot i) * X) = _
    rw [Fin.prod_univ_four, hb0, hb1, hb2, hb3, map_one, one_mul]

/-- Dominant `GSp₄` algebraic coefficient weight `{ a := 2 * m - 1, b := 0, central := 2 * m - 1 }`
corresponding via Kostant's theorem in `BoundaryEisenGsp4` to Klingen weight `2 * m + 2`
(for `m ≥ 1`). -/
@[expose]
def klingenGspWeight (m : ℕ) : GspWeight :=
  { a := 2 * m - 1, b := 0, central := ((2 * m - 1 : ℕ) : ℤ) }

/-- **Exact Bridge to `BoundaryEisenGsp4`**: for `m ≥ 1`, `klingenGspWeight m` is dominant and
parity-compatible, has Harder--Weissauer Klingen weight `2 * m + 2` and Siegel weight `2`, and its
`GL₂` boundary Euler factor `modHeckePoly R (2 * m - 1) q (1 + q^(2*m+1))` splits as
`(1 - X)(1 - q^(2*m+1) X)`. -/
theorem klingenGspWeight_bridge (R : Type*) [CommRing R] {m : ℕ} (hm : 1 ≤ m) (q : ℕ) :
    IsDominant (klingenGspWeight m) ∧
    IsParityCompat (klingenGspWeight m) ∧
    klingenWeight (klingenGspWeight m) = 2 * m + 2 ∧
    siegelWeight (klingenGspWeight m) = 2 ∧
    modHeckePoly R (klingenGspWeight m).a q (1 + (q : R) ^ (2 * m + 1)) =
      (1 - X) * (1 - C ((q : R) ^ (2 * m + 1)) * X) := by
  have ha : (klingenGspWeight m).a + 2 = 2 * m + 1 := by dsimp [klingenGspWeight]; omega
  refine ⟨Nat.zero_le _, ⟨0, by dsimp [klingenGspWeight]; omega⟩,
    by change (klingenGspWeight m).a + 3 = 2 * m + 2; dsimp [klingenGspWeight]; omega, rfl, ?_⟩
  have hsat := modHeckePoly_satake R (klingenGspWeight m).a q
    (cp := 1 + (q : R) ^ (2 * m + 1)) (αp := 1) (βp := (q : R) ^ (2 * m + 1)) rfl
    (by rw [one_mul, ha])
  simpa using hsat

/-- Genuine cuspidal genus-$2$ Siegel `q`-expansion supported at `diagOne = diag(1, 1) ∈ Λ₂^{>0}`.
-/
@[expose]
def cuspDiagOneQExp (R : Type*) [CommRing R] : SiegelQExp R :=
  ⟨fun T ↦ if T = HalfIntSym2Pos.diagOne then 1 else 0⟩

@[simp]
theorem coeff_cuspDiagOneQExp (R : Type*) [CommRing R] (T : HalfIntSym2Pos) :
    (cuspDiagOneQExp R).coeff T = if T = HalfIntSym2Pos.diagOne then 1 else 0 := rfl

/-- `cuspDiagOneQExp R` is genuinely cuspidal (`SiegelQExp.IsCuspidal`). -/
theorem isCuspidal_cuspDiagOneQExp (R : Type*) [CommRing R] :
    SiegelQExp.IsCuspidal (cuspDiagOneQExp R) := fun T hT ↦ by
  have hne : T ≠ HalfIntSym2Pos.diagOne := fun h ↦ hT (h ▸ HalfIntSym2Pos.isPosDef_diagOne)
  simp [hne]

/-- Concrete rank-$2$ Klingen--cuspidal Hecke module carrier over `CongruenceHeckeAlgebra R η`,
realizing `E_Kl = (η, 1)` as `η • klingenRayLift f_bdry + cuspDiagOneQExp R`. -/
@[ext]
structure KlingenModuleSpace (R : Type*) (_η : R) where
  /-- Klingen boundary coordinate (coefficient of `klingenRayLift f_bdry`). -/
  bdryCoord : R
  /-- Cuspidal coordinate (coefficient of `cuspDiagOneQExp R`). -/
  cuspCoord : R

namespace KlingenModuleSpace

variable {R : Type*} [CommRing R] {η : R}

instance : AddCommGroup (KlingenModuleSpace R η) where
  zero := ⟨0, 0⟩
  add u v := ⟨u.bdryCoord + v.bdryCoord, u.cuspCoord + v.cuspCoord⟩
  neg u := ⟨-u.bdryCoord, -u.cuspCoord⟩
  sub u v := ⟨u.bdryCoord - v.bdryCoord, u.cuspCoord - v.cuspCoord⟩
  nsmul n u := ⟨n • u.bdryCoord, n • u.cuspCoord⟩
  zsmul n u := ⟨n • u.bdryCoord, n • u.cuspCoord⟩
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  nsmul_zero _ := by ext <;> exact zero_smul ℕ _
  nsmul_succ n _ := by ext <;> exact succ_nsmul _ n
  zsmul_zero' _ := by ext <;> exact zero_smul ℤ _
  zsmul_succ' n _ := by ext <;> exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by ext <;> exact SubNegMonoid.zsmul_neg' n _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _

instance : Module R (KlingenModuleSpace R η) where
  smul r u := ⟨r * u.bdryCoord, r * u.cuspCoord⟩
  one_smul _ := by ext <;> exact one_mul _
  mul_smul _ _ _ := by ext <;> exact mul_assoc _ _ _
  smul_zero _ := by ext <;> exact mul_zero _
  smul_add _ _ _ := by ext <;> exact mul_add _ _ _
  add_smul _ _ _ := by ext <;> exact add_mul _ _ _
  zero_smul _ := by ext <;> exact zero_mul _

instance : Module (CongruenceHeckeAlgebra R η) (KlingenModuleSpace R η) where
  smul t u :=
    ⟨t.augVal * u.bdryCoord,
      (t.augVal + η * t.cuspSlope) * u.cuspCoord - t.cuspSlope * u.bdryCoord⟩
  one_smul u := by
    ext
    · change 1 * u.bdryCoord = u.bdryCoord; ring
    · change (1 + η * 0) * u.cuspCoord - 0 * u.bdryCoord = u.cuspCoord; ring
  mul_smul s t u := by
    ext
    · change (s.augVal * t.augVal) * u.bdryCoord = s.augVal * (t.augVal * u.bdryCoord); ring
    · change (s.augVal * t.augVal + η *
          (s.augVal * t.cuspSlope + s.cuspSlope * t.augVal + η * s.cuspSlope * t.cuspSlope)) *
            u.cuspCoord -
          (s.augVal * t.cuspSlope + s.cuspSlope * t.augVal + η * s.cuspSlope * t.cuspSlope) *
            u.bdryCoord =
        (s.augVal + η * s.cuspSlope) *
            ((t.augVal + η * t.cuspSlope) * u.cuspCoord - t.cuspSlope * u.bdryCoord) -
          s.cuspSlope * (t.augVal * u.bdryCoord); ring
  smul_zero t := by
    ext
    · change t.augVal * 0 = 0; ring
    · change (t.augVal + η * t.cuspSlope) * 0 - t.cuspSlope * 0 = 0; ring
  smul_add t u v := by
    ext
    · change t.augVal * (u.bdryCoord + v.bdryCoord) =
        t.augVal * u.bdryCoord + t.augVal * v.bdryCoord; ring
    · change (t.augVal + η * t.cuspSlope) * (u.cuspCoord + v.cuspCoord) -
          t.cuspSlope * (u.bdryCoord + v.bdryCoord) =
        ((t.augVal + η * t.cuspSlope) * u.cuspCoord - t.cuspSlope * u.bdryCoord) +
          ((t.augVal + η * t.cuspSlope) * v.cuspCoord - t.cuspSlope * v.bdryCoord); ring
  add_smul s t u := by
    ext
    · change (s.augVal + t.augVal) * u.bdryCoord =
        s.augVal * u.bdryCoord + t.augVal * u.bdryCoord; ring
    · change ((s.augVal + t.augVal) + η * (s.cuspSlope + t.cuspSlope)) * u.cuspCoord -
          (s.cuspSlope + t.cuspSlope) * u.bdryCoord =
        ((s.augVal + η * s.cuspSlope) * u.cuspCoord - s.cuspSlope * u.bdryCoord) +
          ((t.augVal + η * t.cuspSlope) * u.cuspCoord - t.cuspSlope * u.bdryCoord); ring
  zero_smul u := by
    ext
    · change 0 * u.bdryCoord = 0; ring
    · change (0 + η * 0) * u.cuspCoord - 0 * u.bdryCoord = 0; ring

instance : IsScalarTower R (CongruenceHeckeAlgebra R η) (KlingenModuleSpace R η) where
  smul_assoc r t u := by
    ext
    · change (r * t.augVal) * u.bdryCoord = r * (t.augVal * u.bdryCoord); ring
    · change (r * t.augVal + η * (r * t.cuspSlope)) * u.cuspCoord -
          (r * t.cuspSlope) * u.bdryCoord =
        r * ((t.augVal + η * t.cuspSlope) * u.cuspCoord - t.cuspSlope * u.bdryCoord); ring

/-- Boundary `PowerSeries R` wrapped with the `congruenceAugHom R η` Hecke module action. -/
@[ext]
structure BoundarySeriesSpace (R : Type*) (_η : R) where
  /-- Underlying formal genus-$1$ power series in `PowerSeries R`. -/
  series : PowerSeries R

instance : AddCommGroup (BoundarySeriesSpace R η) where
  zero := ⟨0⟩
  add u v := ⟨u.series + v.series⟩
  neg u := ⟨-u.series⟩
  sub u v := ⟨u.series - v.series⟩
  nsmul n u := ⟨n • u.series⟩
  zsmul n u := ⟨n • u.series⟩
  add_assoc _ _ _ := by apply BoundarySeriesSpace.ext; exact add_assoc _ _ _
  zero_add _ := by apply BoundarySeriesSpace.ext; exact zero_add _
  add_zero _ := by apply BoundarySeriesSpace.ext; exact add_zero _
  nsmul_zero _ := by apply BoundarySeriesSpace.ext; exact zero_smul ℕ _
  nsmul_succ n _ := by apply BoundarySeriesSpace.ext; exact succ_nsmul _ n
  zsmul_zero' _ := by apply BoundarySeriesSpace.ext; exact zero_smul ℤ _
  zsmul_succ' n _ := by apply BoundarySeriesSpace.ext; exact SubNegMonoid.zsmul_succ' n _
  zsmul_neg' n _ := by apply BoundarySeriesSpace.ext; exact SubNegMonoid.zsmul_neg' n _
  sub_eq_add_neg _ _ := by apply BoundarySeriesSpace.ext; exact sub_eq_add_neg _ _
  neg_add_cancel _ := by apply BoundarySeriesSpace.ext; exact neg_add_cancel _
  add_comm _ _ := by apply BoundarySeriesSpace.ext; exact add_comm _ _

instance : Module R (BoundarySeriesSpace R η) where
  smul r u := ⟨r • u.series⟩
  one_smul _ := by apply BoundarySeriesSpace.ext; exact one_smul R _
  mul_smul _ _ _ := by apply BoundarySeriesSpace.ext; exact mul_smul _ _ _
  smul_zero _ := by apply BoundarySeriesSpace.ext; exact smul_zero _
  smul_add _ _ _ := by apply BoundarySeriesSpace.ext; exact smul_add _ _ _
  add_smul _ _ _ := by apply BoundarySeriesSpace.ext; exact add_smul _ _ _
  zero_smul _ := by apply BoundarySeriesSpace.ext; exact zero_smul R _

instance : Module (CongruenceHeckeAlgebra R η) (BoundarySeriesSpace R η) where
  smul t u := ⟨t.augVal • u.series⟩
  one_smul _ := by apply BoundarySeriesSpace.ext; exact one_smul R _
  mul_smul _ _ _ := by apply BoundarySeriesSpace.ext; exact mul_smul _ _ _
  smul_zero _ := by apply BoundarySeriesSpace.ext; exact smul_zero _
  smul_add _ _ _ := by apply BoundarySeriesSpace.ext; exact smul_add _ _ _
  add_smul _ _ _ := by apply BoundarySeriesSpace.ext; exact add_smul _ _ _
  zero_smul _ := by apply BoundarySeriesSpace.ext; exact zero_smul R _

instance : IsScalarTower R (CongruenceHeckeAlgebra R η) (BoundarySeriesSpace R η) where
  smul_assoc r t u := by
    apply BoundarySeriesSpace.ext
    exact mul_smul r t.augVal u.series

end KlingenModuleSpace

/-- Genuine `SiegelQExp R` attached to `u ∈ KlingenModuleSpace R η` and normalized boundary series
`f_bdry : PowerSeries R`: `u.bdryCoord • klingenRayLift f_bdry + u.cuspCoord • cuspDiagOneQExp R`.
-/
@[expose]
def klingenQExpOf {R : Type*} [CommRing R] (η : R) (f_bdry : PowerSeries R)
    (u : KlingenModuleSpace R η) : SiegelQExp R :=
  u.bdryCoord • klingenRayLift f_bdry + u.cuspCoord • cuspDiagOneQExp R

/-- **Genuine `SiegelQExp R`-Valued `KlingenBoundaryCarrier`**:
its `qExp` extracts `SiegelQExp.coeff` over `HalfIntSym2Pos`, its `phiOne` is literally
`SiegelQExp.phi1`, its `ellipticLeadCoeff` is `PowerSeries.constantCoeff` (so `leadConstTermEval`
is literally `SiegelQExp.phi0`), its `eisensteinClass` is `(η, 1)` with genuine `Phi_0 = η` and
primitive positive-definite tail `a(diagOne) = 1`, and its Hecke character is
`congruenceAugHom R η`. -/
@[expose]
def klingenQExpCarrier (R : Type*) [CommRing R] (η : R) (f_bdry : PowerSeries R) :
    KlingenBoundaryCarrier R (CongruenceHeckeAlgebra R η) HalfIntSym2Pos
      (KlingenModuleSpace R η) (KlingenModuleSpace.BoundarySeriesSpace R η) where
  qExp :=
    { toFun := fun u ↦ (klingenQExpOf η f_bdry u).coeff
      map_add' := fun u v ↦ funext fun T ↦ by
        simp only [klingenQExpOf, SiegelQExp.coeff_add, SiegelQExp.coeff_smul, Pi.add_apply]
        change (u.bdryCoord + v.bdryCoord) * _ + (u.cuspCoord + v.cuspCoord) * _ = _
        ring
      map_smul' := fun r u ↦ funext fun T ↦ by
        simp only [klingenQExpOf, SiegelQExp.coeff_add, SiegelQExp.coeff_smul, Pi.smul_apply,
          smul_eq_mul, RingHom.id_apply]
        change (r * u.bdryCoord) * _ + (r * u.cuspCoord) * _ = _
        ring }
  phiOne :=
    { toFun := fun u ↦ ⟨SiegelQExp.phi1 (klingenQExpOf η f_bdry u)⟩
      map_add' := fun u v ↦ by
        apply KlingenModuleSpace.BoundarySeriesSpace.ext
        change SiegelQExp.phi1 (klingenQExpOf η f_bdry (u + v)) =
          SiegelQExp.phi1 (klingenQExpOf η f_bdry u) + SiegelQExp.phi1 (klingenQExpOf η f_bdry v)
        simp only [klingenQExpOf, map_add, map_smul, phi1_klingenRayLift,
          SiegelQExp.phi1_eq_zero_of_isCuspidal (isCuspidal_cuspDiagOneQExp R), smul_zero,
          add_zero]
        exact add_smul u.bdryCoord v.bdryCoord f_bdry
      map_smul' := fun t u ↦ by
        apply KlingenModuleSpace.BoundarySeriesSpace.ext
        change SiegelQExp.phi1 (klingenQExpOf η f_bdry (t • u)) =
          t.augVal • SiegelQExp.phi1 (klingenQExpOf η f_bdry u)
        simp only [klingenQExpOf, map_add, map_smul, phi1_klingenRayLift,
          SiegelQExp.phi1_eq_zero_of_isCuspidal (isCuspidal_cuspDiagOneQExp R), smul_zero,
          add_zero]
        exact mul_smul t.augVal u.bdryCoord f_bdry }
  ellipticLeadCoeff :=
    { toFun := fun b ↦ PowerSeries.constantCoeff b.series
      map_add' := fun b₁ b₂ ↦ map_add PowerSeries.constantCoeff b₁.series b₂.series
      map_smul' := fun r b ↦ by
        change PowerSeries.constantCoeff (r • b.series) = r * PowerSeries.constantCoeff b.series
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, map_smul, smul_eq_mul,
          PowerSeries.coeff_zero_eq_constantCoeff_apply] }
  eisensteinClass := ⟨η, 1⟩
  klingenChar := congruenceAugHom R η

/-- **Quadruple Congruence Ideal Equality and Exact `SiegelQExp` Boundary Control**:
for any integral domain `R`, `η : R`, and normalized boundary series `f_bdry`
(`PowerSeries.constantCoeff f_bdry = 1`), on `B := klingenQExpCarrier R η f_bdry`:
1. `B.leadConstTermEval u = SiegelQExp.phi0 (klingenQExpOf η f_bdry u)` and
   `B.constTermFactor = SiegelQExp.phi0 (klingenQExpOf η f_bdry B.eisensteinClass) = η`.
2. Every cusp class `u ∈ B.cuspMod` has `u.bdryCoord = 0` and genuine cuspidal expansion
   `SiegelQExp.IsCuspidal (klingenQExpOf η f_bdry u)`.
3. `B.eisensteinClass` is a genuine `CongruenceHeckeAlgebra R η`-eigenclass for `congruenceAugHom`
   with primitive positive-definite coefficient `a(diagOne) = 1`.
4. **Quadruple Ideal Equality**:
   `B.congruenceIdeal = UrbanSymplecticGma.hidaCongruenceIdeal lam`
   `= KlingenFourierIntegral.hidaCongruenceIdeal lam`
   `= Ideal.span {SiegelQExp.phi0 (klingenQExpOf η f_bdry B.eisensteinClass)}`
   `= Ideal.span {η}`. -/
theorem klingenQExpCarrier_quadruple_congruenceIdeal_eq
    (R : Type*) [CommRing R] (η : R) (f_bdry : PowerSeries R)
    (hf0 : PowerSeries.constantCoeff f_bdry = 1) :
    let B := klingenQExpCarrier R η f_bdry
    let lam := congruenceAugHom R η
    (∀ u, B.leadConstTermEval u = SiegelQExp.phi0 (klingenQExpOf η f_bdry u)) ∧
    B.constTermFactor = η ∧
    SiegelQExp.phi0 (klingenQExpOf η f_bdry B.eisensteinClass) = η ∧
    (klingenQExpOf η f_bdry B.eisensteinClass).coeff HalfIntSym2Pos.diagOne = 1 ∧
    (∀ u ∈ B.cuspMod, u.bdryCoord = 0 ∧ SiegelQExp.IsCuspidal (klingenQExpOf η f_bdry u)) ∧
    (∀ t : CongruenceHeckeAlgebra R η, t • B.eisensteinClass = lam t • B.eisensteinClass) ∧
    B.congruenceIdeal = UrbanSymplecticGma.hidaCongruenceIdeal lam ∧
    B.congruenceIdeal = KlingenFourierIntegral.hidaCongruenceIdeal lam ∧
    B.congruenceIdeal = Ideal.span {SiegelQExp.phi0 (klingenQExpOf η f_bdry B.eisensteinClass)} ∧
    B.congruenceIdeal = Ideal.span {η} := by
  dsimp only
  let B := klingenQExpCarrier R η f_bdry
  let lam := congruenceAugHom R η
  have hlead : ∀ u, B.leadConstTermEval u = SiegelQExp.phi0 (klingenQExpOf η f_bdry u) := fun u ↦ by
    change PowerSeries.constantCoeff (SiegelQExp.phi1 (klingenQExpOf η f_bdry u)) = _
    exact SiegelQExp.constantCoeff_phi1 _
  have hphi0_E : SiegelQExp.phi0 (klingenQExpOf η f_bdry B.eisensteinClass) = η := by
    have h0_ne : (0 : HalfIntSym2Pos) ≠ HalfIntSym2Pos.diagOne := fun h ↦ by
      have hm : (0 : ℕ) = 1 := congrArg HalfIntSym2Pos.m h
      omega
    simp [B, klingenQExpCarrier, klingenQExpOf, hf0, h0_ne]
  have hconst : B.constTermFactor = η := (hlead B.eisensteinClass).trans hphi0_E
  have hdiag : (klingenQExpOf η f_bdry B.eisensteinClass).coeff HalfIntSym2Pos.diagOne = 1 := by
    simp [B, klingenQExpCarrier, klingenQExpOf]
  have hcusp_iff : ∀ u : KlingenModuleSpace R η, u ∈ B.cuspMod ↔ u.bdryCoord = 0 := fun u ↦ by
    change (⟨SiegelQExp.phi1 (klingenQExpOf η f_bdry u)⟩ :
      KlingenModuleSpace.BoundarySeriesSpace R η) = 0 ↔ u.bdryCoord = 0
    constructor
    · intro h0
      have hser : SiegelQExp.phi1 (klingenQExpOf η f_bdry u) = 0 :=
        congrArg KlingenModuleSpace.BoundarySeriesSpace.series h0
      have hc0 := congrArg PowerSeries.constantCoeff hser
      rw [SiegelQExp.constantCoeff_phi1, map_zero] at hc0
      simp only [klingenQExpOf, map_add, map_smul, phi0_klingenRayLift, hf0, smul_eq_mul, mul_one,
        SiegelQExp.phi0_eq_zero_of_isCuspidal (isCuspidal_cuspDiagOneQExp R), mul_zero,
        add_zero] at hc0
      exact hc0
    · intro hb0
      apply KlingenModuleSpace.BoundarySeriesSpace.ext
      change SiegelQExp.phi1 (klingenQExpOf η f_bdry u) = 0
      simp [klingenQExpOf, hb0,
        SiegelQExp.phi1_eq_zero_of_isCuspidal (isCuspidal_cuspDiagOneQExp R)]
  have hcusp_prop : ∀ u ∈ B.cuspMod,
      u.bdryCoord = 0 ∧ SiegelQExp.IsCuspidal (klingenQExpOf η f_bdry u) := fun u hu ↦ by
    have hb0 : u.bdryCoord = 0 := (hcusp_iff u).mp hu
    refine ⟨hb0, ?_⟩
    rw [klingenQExpOf, hb0, zero_smul, zero_add]
    exact SiegelQExp.isCuspidal_smul u.cuspCoord (isCuspidal_cuspDiagOneQExp R)
  have heigen : ∀ t : CongruenceHeckeAlgebra R η,
      t • B.eisensteinClass = lam t • B.eisensteinClass := fun t ↦ by
    ext
    · rfl
    · change (t.augVal + η * t.cuspSlope) * 1 - t.cuspSlope * η = t.augVal * 1; ring
  have hann : B.cuspAnnihilator = (augmentationIdeal lam).annihilator := by
    rw [annihilator_augmentationIdeal_congruenceAugHom R η]
    ext t
    change t ∈ B.cuspMod.annihilator ↔ t ∈ RingHom.ker (congruenceCuspHom R η).toRingHom
    rw [Submodule.mem_annihilator, RingHom.mem_ker,
      AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, congruenceCuspHom_apply]
    constructor
    · intro ht
      have h01 : (⟨0, 1⟩ : KlingenModuleSpace R η) ∈ B.cuspMod := (hcusp_iff ⟨0, 1⟩).mpr rfl
      have hk := congrArg KlingenModuleSpace.cuspCoord (ht ⟨0, 1⟩ h01)
      change (t.augVal + η * t.cuspSlope) * 1 - t.cuspSlope * 0 = 0 at hk
      simpa using hk
    · intro hcusp u hu
      have hb0 : u.bdryCoord = 0 := (hcusp_iff u).mp hu
      ext
      · change t.augVal * u.bdryCoord = 0; rw [hb0, mul_zero]
      · change (t.augVal + η * t.cuspSlope) * u.cuspCoord - t.cuspSlope * u.bdryCoord = 0
        rw [hb0, hcusp, zero_mul, mul_zero, sub_zero]
  have hcong_eq : B.congruenceIdeal = UrbanSymplecticGma.hidaCongruenceIdeal lam := by
    change B.cuspAnnihilator.map lam.toRingHom = _
    rw [hann]
    rfl
  have hcong_kfi : B.congruenceIdeal = KlingenFourierIntegral.hidaCongruenceIdeal lam := hcong_eq
  have hcong_span : B.congruenceIdeal = Ideal.span {η} :=
    hcong_eq.trans (hidaCongruenceIdeal_congruenceHeckeAlgebra_eq_span R η)
  exact ⟨hlead, hconst, hphi0_E, hdiag, hcusp_prop, heigen, hcong_eq, hcong_kfi,
    hphi0_E.symm ▸ hcong_span, hcong_span⟩

/-- **Exact Wiles--Hida Cotangent / Congruence Colength Identity**:
for any integral domain `R` and `η : R`, the augmentation `lam = congruenceAugHom R η` satisfies
`Module.length R (Ideal.Cotangent (RingHom.ker lam.toRingHom)) =`
`Module.length R (R ⧸ hidaCongruenceIdeal lam)`, both equal to
`Module.length R (R ⧸ Ideal.span {η})`. -/
theorem klingenCotangent_length_eq_hidaCongruence (R : Type*) [CommRing R] (η : R) :
    let lam := congruenceAugHom R η
    Module.length R (Ideal.Cotangent (RingHom.ker lam.toRingHom)) =
      Module.length R (R ⧸ UrbanSymplecticGma.hidaCongruenceIdeal lam) ∧
    Module.length R (Ideal.Cotangent (RingHom.ker lam.toRingHom)) =
      Module.length R (R ⧸ Ideal.span {η}) := by
  dsimp only
  have hcot : Module.length R (Ideal.Cotangent (RingHom.ker (congruenceAugHom R η).toRingHom)) =
      Module.length R (R ⧸ Ideal.span {η}) :=
    (congruenceAugCotangentEquiv R η).length_eq
  have hhida : UrbanSymplecticGma.hidaCongruenceIdeal (congruenceAugHom R η) = Ideal.span {η} :=
    hidaCongruenceIdeal_congruenceHeckeAlgebra_eq_span R η
  exact ⟨by rw [hhida, hcot], hcot⟩

/-- **Sharpness (Unit Constant-Term Collapse)**: whenever the Siegel--Phi constant term `η ∈ R`
is a unit (`IsUnit η`), the congruence ideal of `klingenQExpCarrier R η f_bdry` collapses to `⊤`,
both `R ⧸ congruenceIdeal` and the augmentation cotangent module are subsingleton of length `0`,
and no nontrivial Klingen congruence exists. -/
theorem klingenQExpCarrier_unit_collapse_sharpness
    (R : Type*) [CommRing R] {η : R} (hu : IsUnit η)
    (f_bdry : PowerSeries R) (hf0 : PowerSeries.constantCoeff f_bdry = 1) :
    let B := klingenQExpCarrier R η f_bdry
    let lam := congruenceAugHom R η
    B.congruenceIdeal = ⊤ ∧
    UrbanSymplecticGma.hidaCongruenceIdeal lam = ⊤ ∧
    Module.length R (R ⧸ B.congruenceIdeal) = 0 ∧
    Module.length R (Ideal.Cotangent (RingHom.ker lam.toRingHom)) = 0 := by
  dsimp only
  have hq := klingenQExpCarrier_quadruple_congruenceIdeal_eq R η f_bdry hf0
  have htop : Ideal.span {η} = ⊤ := Ideal.span_singleton_eq_top.mpr hu
  have hB_top : (klingenQExpCarrier R η f_bdry).congruenceIdeal = ⊤ :=
    hq.2.2.2.2.2.2.2.2.2.trans htop
  have hh_top : UrbanSymplecticGma.hidaCongruenceIdeal (congruenceAugHom R η) = ⊤ :=
    (hidaCongruenceIdeal_congruenceHeckeAlgebra_eq_span R η).trans htop
  have hlen0 : Module.length R (R ⧸ (⊤ : Ideal R)) = 0 :=
    Module.length_eq_zero_iff.mpr (Submodule.Quotient.subsingleton_iff.mpr rfl)
  refine ⟨hB_top, hh_top, ?_, ?_⟩
  · rw [hB_top]; exact hlen0
  · rw [(klingenCotangent_length_eq_hidaCongruence R η).2, htop]; exact hlen0

end SatakeAndBoundaryCarrier

end PaperLib.NumberTheory.Automorphic.SiegelThreefold.KlingenCongruenceIdeal

end
