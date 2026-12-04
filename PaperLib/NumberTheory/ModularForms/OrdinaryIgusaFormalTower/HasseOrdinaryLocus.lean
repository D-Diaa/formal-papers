/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.WittVector.Truncated
public import PaperLib.RingTheory.FormalGroup.Verschiebung
public import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Basic

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.FormalGroup.NSMul.Basic

/-!
# Hasse Invariant, Formal Ordinary Locus, and Level-`p^n` Igusa Trivializations

This module develops the foundational arithmetic theory of the Hasse invariant on the formal
ordinary locus over `W / p^m W` and the finite level-`p^n` Igusa trivializations of ordinary
one-dimensional formal groups:

1. **Elliptic curve Hasse invariant and ordinarity (`hasseInvariantElliptic`)**: the degree-`p`
   coefficient of `[p]_{W.formalGroup}` detecting ordinarity (`FormalGroup.IsOrdinary p`),
   equivalently invertibility of Verschiebung in characteristic `p`, height `1` over fields, and
   the modulo-`p` transformation law along formal group homomorphisms.
2. **Formal ordinary base `S_m^{ord}` over `W / p^m W` (`OrdinaryBaseRing`)**: localization
   of `R / p^m R` (including truncated Witt algebras `W_m(k)`) away from a lift `A` of the
   Hasse invariant, compatible reduction maps `ordinaryBaseTransition`, surjectivity along
   truncations, and Katz--Hida uniqueness of canonical `p^{m - 1}`-power Hasse lifts modulo `p^m`.
3. **Multiplicative `p^n`-torsion `\mu_{p^n}` and level-`p^n` Igusa trivializations (`IgusaTriv`)**:
   genuine coordinate-ring trivializations `\phi_n : \mu_{p^n} \xrightarrow{\sim} F[p^n]^0` on
   formal groups (induced in particular by any `TauCeti.FormalGroupIso 𝔾ₘ F`) and tower
   restrictions `n₁ ≤ n₂`.
4. **Finite étale `(Z/pZ)^×`-Galois level-one Igusa cover (`IgusaLevelOneAlg`)**:
   explicit rank-`(p - 1)` free algebra `R[T]/(T^{p-1} - A)` with `(Z/pZ)^×`-automorphisms
   `igusaLevelOneAut` and full Galois descent back to `R`.

## Main definitions

* `PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.HasseOrdinaryLocus`:
  * `hasseInvariantElliptic`: the Hasse invariant of `W.formalGroup` at `p`.
  * `OrdinaryBaseRing`: the formal ordinary base `S_m^{ord} = (R / p^m R)[A⁻¹]`.
  * `ordinaryBaseTransition`: reduction homomorphisms `S_{m₂}^{ord} →+* S_{m₁}^{ord}` (`m₁ ≤ m₂`).
  * `IgusaTriv`: level-`p^n` Igusa trivializations `\mu_{p^n} \xrightarrow{\sim} F[p^n]^0`.
  * `IgusaLevelOneAlg`: the finite free rank-`(p - 1)` `(Z/pZ)^×`-Galois level-one Igusa cover.

## Main results

* `isOrdinary_elliptic_iff_isUnit_hasseInvariant`, `isOrdinary_elliptic_iff_verschiebungIso`,
  `isOrdinary_elliptic_iff_height_eq_one`: characterization of ordinariness via the Hasse
  invariant.
* `canonicalHasseLift_pow_eq_of_sub_mem_span`: Katz--Hida canonical `p^{m - 1}`-power lift
  uniqueness modulo `p^m`.
* `igusaLevelOneAut_invariant_iff`: Galois descent `Ig_{1,1}^{(Z/pZ)^×} = R` over any
  `F_p`-algebra.

## References

* N. M. Katz, *p-adic properties of modular schemes and modular forms*, in *Modular Functions of
  One Variable III*, Lecture Notes in Math. 350, Springer, 1973, 69–190.
* N. M. Katz, *Higher congruences between modular forms*, Ann. of Math. (2) 101 (1975), 332–367.
* F. Q. Gouvêa, *Arithmetic of p-adic Modular Forms*, Lecture Notes in Math. 1304, Springer, 1988,
  Ch. I.
* H. Hida, *p-Adic Automorphic Forms on Shimura Varieties*, Springer Monographs in Mathematics,
  2004, Ch. 8.1.
-/

public section

namespace PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.HasseOrdinaryLocus

/-! ### 1. Elliptic Curve Hasse Invariant and Ordinariness -/

section EllipticHasseInvariant

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The mod-`p` Hasse invariant of a Weierstrass elliptic curve `W`, defined as the degree-`p`
coefficient of `[p]_{W.formalGroup}`. -/
@[expose] noncomputable def hasseInvariantElliptic (W : WeierstrassCurve R) (p : ℕ) : R :=
  W.formalGroup.hasseInvariant p

@[scoped simp]
theorem hasseInvariantElliptic_map (W : WeierstrassCurve R) (φ : R →+* S) (p : ℕ) :
    hasseInvariantElliptic (W.map φ) p = φ (hasseInvariantElliptic W p) := by
  simp [hasseInvariantElliptic, WeierstrassCurve.map_formalGroup]

@[scoped simp]
theorem hasseInvariantElliptic_baseChange [Algebra R S] (W : WeierstrassCurve R) (p : ℕ) :
    hasseInvariantElliptic (W.baseChange S) p = algebraMap R S (hasseInvariantElliptic W p) :=
  hasseInvariantElliptic_map W (algebraMap R S) p

/-- A Weierstrass curve's formal group is `p`-ordinary if and only if its Hasse invariant is a
unit in the base ring `R`. -/
theorem isOrdinary_elliptic_iff_isUnit_hasseInvariant (W : WeierstrassCurve R) (p : ℕ) :
    W.formalGroup.IsOrdinary p ↔ IsUnit (hasseInvariantElliptic W p) :=
  FormalGroup.isOrdinary_iff

/-- Over a commutative ring of prime characteristic `p`, `W.formalGroup` is `p`-ordinary if and
only if its Verschiebung homomorphism is an isomorphism of formal group laws. -/
theorem isOrdinary_elliptic_iff_verschiebungIso {p : ℕ} [Fact p.Prime] [CharP R p]
    (W : WeierstrassCurve R) :
    W.formalGroup.IsOrdinary p ↔
      ∃ e : TauCeti.FormalGroupIso (W.formalGroup.map (frobenius R p)) W.formalGroup,
        e.toHom = W.formalGroup.verschiebungHom p :=
  FormalGroup.isOrdinary_iff_exists_formalGroupIso_verschiebungHom W.formalGroup

/-- Over a field `K` of characteristic `p`, `W.formalGroup` is `p`-ordinary if and only if its
formal-group height equals `1`. -/
theorem isOrdinary_elliptic_iff_height_eq_one {K : Type*} [Field K] {p : ℕ} [CharP K p]
    (W : WeierstrassCurve K) :
    W.formalGroup.IsOrdinary p ↔ W.formalGroup.height p = 1 :=
  FormalGroup.isOrdinary_iff_height_eq_one W.formalGroup

/-- Over any commutative ring `R` and prime `p`, a formal group homomorphism `f : W₁.formalGroup →
W₂.formalGroup` relates their Hasse invariants modulo `p R` by
`A(W₂) * u ^ p ≡ u * A(W₁) (mod p R)`, where `u = f'(0)`. -/
theorem hasseInvariantElliptic_congr_of_formalGroupHom {W₁ W₂ : WeierstrassCurve R}
    (f : TauCeti.FormalGroupHom W₁.formalGroup W₂.formalGroup) {p : ℕ} (hp : p.Prime) :
    hasseInvariantElliptic W₂ p * (PowerSeries.coeff 1 f.toPowerSeries) ^ p -
        PowerSeries.coeff 1 f.toPowerSeries * hasseInvariantElliptic W₁ p ∈
      Ideal.span {(p : R)} :=
  TauCeti.FormalGroupHom.hasseInvariant_mul_coeff_one_pow_sub_mem_span f hp

end EllipticHasseInvariant

/-! ### 2. Formal Ordinary Base `S_m^{ord}` over `W / p^m W` and Canonical Hasse Lifts -/

section OrdinaryBase

/-- Quotient ring `R / (p^m)` modeling the mod-`p^m` reduction of a base ring `R`. -/
abbrev ModPowQuot (R : Type*) [CommRing R] (p m : ℕ) : Type _ :=
  R ⧸ Ideal.span {(p : R) ^ m}

/-- Canonical quotient projection `R →+* R / (p^m)`. -/
def modPowMk (R : Type*) [CommRing R] (p m : ℕ) : R →+* ModPowQuot R p m :=
  Ideal.Quotient.mk (Ideal.span {(p : R) ^ m})

theorem modPowMk_surjective (R : Type*) [CommRing R] (p m : ℕ) :
    Function.Surjective (modPowMk R p m) :=
  Ideal.Quotient.mk_surjective

theorem modPowMk_eq_zero_iff (R : Type*) [CommRing R] (p m : ℕ) (r : R) :
    modPowMk R p m r = 0 ↔ r ∈ Ideal.span {(p : R) ^ m} :=
  Ideal.Quotient.eq_zero_iff_mem

theorem natCast_pow_modPowMk (R : Type*) [CommRing R] (p m : ℕ) :
    (p : ModPowQuot R p m) ^ m = 0 := by
  change (Ideal.Quotient.mk (Ideal.span {(p : R) ^ m})) ((p : R) ^ m) = 0
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)

/-- Transition homomorphism `R / (p^{m₂}) →+* R / (p^{m₁})` for `m₁ ≤ m₂`. -/
def modPowTransition (R : Type*) [CommRing R] (p : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    ModPowQuot R p m₂ →+* ModPowQuot R p m₁ :=
  Ideal.quotientMap (Ideal.span {(p : R) ^ m₁}) (RingHom.id R) fun x hx ↦ by
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hx
    change (p : R) ^ m₂ * q ∈ Ideal.span {(p : R) ^ m₁}
    exact Ideal.mem_span_singleton.mpr
      ⟨(p : R) ^ (m₂ - m₁) * q, by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le h]⟩

@[scoped simp]
theorem modPowTransition_mk (R : Type*) [CommRing R] (p : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : R) :
    modPowTransition R p h (modPowMk R p m₂ x) = modPowMk R p m₁ x :=
  Ideal.quotientMap_mk

theorem modPowTransition_surjective (R : Type*) [CommRing R] (p : ℕ) {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Function.Surjective (modPowTransition R p h) := fun y ↦ by
  obtain ⟨x, rfl⟩ := modPowMk_surjective R p m₁ y
  exact ⟨modPowMk R p m₂ x, modPowTransition_mk R p h x⟩

/-- Formal ordinary base ring `S_m^{ord} = (R / p^m R)[A⁻¹]`, obtained by inverting the mod-`p^m`
image of a Hasse lift `A : R`. -/
abbrev OrdinaryBaseRing (R : Type*) [CommRing R] (p : ℕ) (A : R) (m : ℕ) : Type _ :=
  Localization.Away (modPowMk R p m A)

/-- Structure homomorphism `R →+* S_m^{ord}`. -/
noncomputable def ordinaryBaseStructureMap (R : Type*) [CommRing R] (p : ℕ) (A : R) (m : ℕ) :
    R →+* OrdinaryBaseRing R p A m :=
  (algebraMap (ModPowQuot R p m) (OrdinaryBaseRing R p A m)).comp (modPowMk R p m)

@[scoped simp]
theorem ordinaryBaseStructureMap_apply (R : Type*) [CommRing R] (p : ℕ) (A : R) (m : ℕ) (x : R) :
    ordinaryBaseStructureMap R p A m x =
      algebraMap (ModPowQuot R p m) (OrdinaryBaseRing R p A m) (modPowMk R p m x) := by
  simp [ordinaryBaseStructureMap]

/-- The invertible Hasse invariant element in `S_m^{ord}` as a unit. -/
noncomputable def ordinaryHasseUnit (R : Type*) [CommRing R] (p : ℕ) (A : R) (m : ℕ) :
    (OrdinaryBaseRing R p A m)ˣ :=
  (IsLocalization.Away.algebraMap_isUnit (S := OrdinaryBaseRing R p A m)
    (modPowMk R p m A)).unit

theorem coe_ordinaryHasseUnit (R : Type*) [CommRing R] (p : ℕ) (A : R) (m : ℕ) :
    (ordinaryHasseUnit R p A m : OrdinaryBaseRing R p A m) =
      ordinaryBaseStructureMap R p A m A :=
  IsUnit.unit_spec _

theorem natCast_pow_eq_zero_ordinaryBaseRing (R : Type*) [CommRing R] (p : ℕ) (A : R) (m : ℕ) :
    (p : OrdinaryBaseRing R p A m) ^ m = 0 := by
  have h1 : (p : OrdinaryBaseRing R p A m) ^ m =
      algebraMap (ModPowQuot R p m) (OrdinaryBaseRing R p A m) ((p : ModPowQuot R p m) ^ m) := by
    simp
  rw [h1, natCast_pow_modPowMk, map_zero]

/-- Reduction transition ring homomorphism `S_{m₂}^{ord} →+* S_{m₁}^{ord}` for `m₁ ≤ m₂`. -/
noncomputable def ordinaryBaseTransition (R : Type*) [CommRing R] (p : ℕ) (A : R)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    OrdinaryBaseRing R p A m₂ →+* OrdinaryBaseRing R p A m₁ :=
  IsLocalization.Away.lift (modPowMk R p m₂ A)
    (g := (algebraMap (ModPowQuot R p m₁) (OrdinaryBaseRing R p A m₁)).comp
      (modPowTransition R p h)) <| by
    rw [RingHom.comp_apply, modPowTransition_mk]
    exact IsLocalization.Away.algebraMap_isUnit (modPowMk R p m₁ A)

@[scoped simp]
theorem ordinaryBaseTransition_algebraMap (R : Type*) [CommRing R] (p : ℕ) (A : R)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) (x : ModPowQuot R p m₂) :
    ordinaryBaseTransition R p A h (algebraMap (ModPowQuot R p m₂) _ x) =
      algebraMap (ModPowQuot R p m₁) _ (modPowTransition R p h x) := by
  simp [ordinaryBaseTransition]

theorem ordinaryBaseTransition_self (R : Type*) [CommRing R] (p : ℕ) (A : R) (m : ℕ) :
    ordinaryBaseTransition R p A (le_refl m) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (modPowMk R p m A)) ?_
  ext x
  change ordinaryBaseTransition R p A (le_refl m)
      (algebraMap (ModPowQuot R p m) _ (modPowMk R p m x)) =
    algebraMap (ModPowQuot R p m) _ (modPowMk R p m x)
  simp

theorem ordinaryBaseTransition_comp (R : Type*) [CommRing R] (p : ℕ) (A : R)
    {m₁ m₂ m₃ : ℕ} (h₁₂ : m₁ ≤ m₂) (h₂₃ : m₂ ≤ m₃) :
    (ordinaryBaseTransition R p A h₁₂).comp (ordinaryBaseTransition R p A h₂₃) =
      ordinaryBaseTransition R p A (h₁₂.trans h₂₃) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers (modPowMk R p m₃ A)) ?_
  ext x
  change ((ordinaryBaseTransition R p A h₁₂).comp (ordinaryBaseTransition R p A h₂₃))
      (algebraMap (ModPowQuot R p m₃) _ (modPowMk R p m₃ x)) =
    ordinaryBaseTransition R p A (h₁₂.trans h₂₃)
      (algebraMap (ModPowQuot R p m₃) _ (modPowMk R p m₃ x))
  simp

/-- Every reduction map `S_{m₂}^{ord} → S_{m₁}^{ord}` is surjective (`m₁ ≤ m₂`). -/
theorem ordinaryBaseTransition_surjective (R : Type*) [CommRing R] (p : ℕ) (A : R)
    {m₁ m₂ : ℕ} (h : m₁ ≤ m₂) :
    Function.Surjective (ordinaryBaseTransition R p A h) := by
  intro y
  obtain ⟨⟨z, s, hs⟩, hy⟩ := IsLocalization.surj (Submonoid.powers (modPowMk R p m₁ A)) y
  obtain ⟨k, rfl⟩ := hs
  obtain ⟨x, rfl⟩ := modPowTransition_surjective R p h z
  let num := algebraMap (ModPowQuot R p m₂) (OrdinaryBaseRing R p A m₂) x
  let den := (ordinaryHasseUnit R p A m₂)⁻¹ ^ k
  refine ⟨num * (den : OrdinaryBaseRing R p A m₂), ?_⟩
  have hunit : IsUnit (algebraMap (ModPowQuot R p m₁) (OrdinaryBaseRing R p A m₁)
      (modPowMk R p m₁ A) ^ k) :=
    (IsLocalization.Away.algebraMap_isUnit (modPowMk R p m₁ A)).pow k
  apply hunit.mul_left_injective
  dsimp only
  have hden_one : (den : OrdinaryBaseRing R p A m₂) *
      algebraMap (ModPowQuot R p m₂) (OrdinaryBaseRing R p A m₂) (modPowMk R p m₂ A ^ k) = 1 := by
    simp only [den, Units.val_pow_eq_pow_val]
    have hinv : ((ordinaryHasseUnit R p A m₂)⁻¹ : (OrdinaryBaseRing R p A m₂)ˣ).val *
        (ordinaryHasseUnit R p A m₂ : OrdinaryBaseRing R p A m₂) = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [coe_ordinaryHasseUnit, ordinaryBaseStructureMap, RingHom.comp_apply] at hinv
    rw [map_pow, ← mul_pow, hinv, one_pow]
  have hpow_map : algebraMap (ModPowQuot R p m₁) (OrdinaryBaseRing R p A m₁)
      (modPowMk R p m₁ A) ^ k =
      algebraMap (ModPowQuot R p m₁) (OrdinaryBaseRing R p A m₁) (modPowMk R p m₁ A ^ k) :=
    (map_pow _ _ k).symm
  calc
    ordinaryBaseTransition R p A h (num * (den : OrdinaryBaseRing R p A m₂)) *
        algebraMap (ModPowQuot R p m₁) _ (modPowMk R p m₁ A) ^ k
      = ordinaryBaseTransition R p A h num *
          (ordinaryBaseTransition R p A h (den : OrdinaryBaseRing R p A m₂) *
            ordinaryBaseTransition R p A h
              (algebraMap (ModPowQuot R p m₂) _ (modPowMk R p m₂ A ^ k))) := by
          simp only [map_mul, map_pow, ordinaryBaseTransition_algebraMap, modPowTransition_mk]
          ring
    _ = ordinaryBaseTransition R p A h num * 1 := by
          rw [← map_mul, hden_one, map_one]
    _ = y * algebraMap (ModPowQuot R p m₁) _ (modPowMk R p m₁ A) ^ k := by
          rw [mul_one, ordinaryBaseTransition_algebraMap, ← hy, hpow_map, mul_comm]

/-- Formal ordinary base over the Witt ring `WittVector p k` and its truncations `W_m(k)`. -/
abbrev WittOrdinaryBaseRing (p : ℕ) [Fact p.Prime] (k : Type*) [CommRing k]
    (A : WittVector p k) (m : ℕ) : Type _ :=
  OrdinaryBaseRing (WittVector p k) p A m

/-- Over any commutative ring `B` and prime `p`, if `x - y ∈ (p^k)` for `k ≥ 1`, then
`x^p - y^p ∈ (p^{k+1})`. -/
theorem pow_prime_sub_pow_prime_mem_span {B : Type*} [CommRing B] (p : ℕ) [hp : Fact p.Prime]
    {k : ℕ} (hk : 1 ≤ k) {x y : B} (hxy : x - y ∈ Ideal.span {(p : B) ^ k}) :
    x ^ p - y ^ p ∈ Ideal.span {(p : B) ^ (k + 1)} := by
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hxy
  have hxp : x = y + (p : B) ^ k * t := by linear_combination ht
  rw [hxp, add_pow]
  have hsplit :
      ∑ i ∈ Finset.range (p + 1), y ^ i * ((p : B) ^ k * t) ^ (p - i) * (p.choose i : B) =
        ∑ i ∈ Finset.range p, y ^ i * ((p : B) ^ k * t) ^ (p - i) * (p.choose i : B) +
          y ^ p := by
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one,
      mul_one]
  rw [hsplit, add_sub_cancel_right]
  refine Ideal.sum_mem _ fun i hi ↦ ?_
  have hip : i < p := Finset.mem_range.mp hi
  rcases eq_or_ne i 0 with rfl | hi0
  · rw [Nat.sub_zero, mul_pow, ← pow_mul]
    have hpow_le : k + 1 ≤ k * p := by
      have hp2 : 2 ≤ p := hp.out.two_le
      nlinarith
    rw [show k * p = (k + 1) + (k * p - (k + 1)) by omega, pow_add]
    exact Ideal.mem_span_singleton.mpr ⟨y ^ 0 * (p : B) ^ (k * p - (k + 1)) * t ^ p *
      (p.choose 0 : B), by ring⟩
  · have hdvd : p ∣ p.choose i := hp.out.dvd_choose_self hi0 hip
    obtain ⟨c, hc⟩ := hdvd
    have hpi : 1 ≤ p - i := by omega
    have hexp : k * (p - i) = k + k * (p - i - 1) := by
      calc
        k * (p - i) = k * (1 + (p - i - 1)) := by congr 1; omega
        _ = k + k * (p - i - 1) := by rw [mul_add, mul_one]
    rw [hc, Nat.cast_mul, mul_pow, ← pow_mul, hexp, pow_add]
    refine Ideal.mem_span_singleton.mpr
      ⟨y ^ i * ((p : B) ^ (k * (p - i - 1)) * t ^ (p - i)) * (c : B), ?_⟩
    rw [pow_succ']
    ring

/-- **Katz--Hida canonical Hasse lift uniqueness**: in any commutative ring `B` where `p^m = 0`,
two lifts `A₁, A₂ : B` that agree modulo `p B` satisfy `A₁ ^ (p ^ (m - 1)) = A₂ ^ (p ^ (m - 1))`. -/
theorem canonicalHasseLift_pow_eq_of_sub_mem_span {B : Type*} [CommRing B] (p : ℕ) [Fact p.Prime]
    {m : ℕ} (hm : 1 ≤ m) (hpm : (p : B) ^ m = 0) {A₁ A₂ : B}
    (hcong : A₁ - A₂ ∈ Ideal.span {(p : B)}) :
    A₁ ^ (p ^ (m - 1)) = A₂ ^ (p ^ (m - 1)) := by
  have hstep : ∀ j : ℕ, A₁ ^ (p ^ j) - A₂ ^ (p ^ j) ∈ Ideal.span {(p : B) ^ (j + 1)} := by
    intro j
    induction j with
    | zero => simpa using hcong
    | succ j ih =>
      rw [pow_succ p j, pow_mul, pow_mul]
      exact pow_prime_sub_pow_prime_mem_span p (by omega) ih
  have hm1 := hstep (m - 1)
  rw [Nat.sub_add_cancel hm, hpm, Ideal.span_singleton_zero, Ideal.mem_bot] at hm1
  exact sub_eq_zero.mp hm1

end OrdinaryBase

/-! ### 3. Multiplicative Torsion `\mu_{p^n}` and Level-`p^n` Igusa Trivializations -/

section IgusaTrivializations

/-- Coordinate ring of the finite flat group scheme `\mu_{p^n}` over `R`:
`R[T] / ((1 + T)^{p^n} - 1)`. -/
abbrev MuPowCoordRing (R : Type*) [CommRing R] (p n : ℕ) : Type _ :=
  AdjoinRoot ((1 + Polynomial.X : Polynomial R) ^ (p ^ n) - 1)

/-- Canonical coordinate generator `T` of `\mu_{p^n}`, satisfying `(1 + T)^{p^n} = 1`. -/
noncomputable def muPowGen (R : Type*) [CommRing R] (p n : ℕ) : MuPowCoordRing R p n :=
  AdjoinRoot.root ((1 + Polynomial.X : Polynomial R) ^ (p ^ n) - 1)

theorem one_add_muPowGen_pow_eq_one (R : Type*) [CommRing R] (p n : ℕ) :
    (1 + muPowGen R p n) ^ (p ^ n) = 1 := by
  have hroot : Polynomial.aeval (muPowGen R p n)
      ((1 + Polynomial.X : Polynomial R) ^ (p ^ n) - 1) = 0 := by
    change Polynomial.aeval (AdjoinRoot.root _) _ = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [map_sub, map_pow, map_add, map_one, Polynomial.aeval_X] at hroot
  exact sub_eq_zero.mp hroot

theorem monic_shiftedBinom (R : Type*) [CommRing R] {N : ℕ} (hN : 1 ≤ N) :
    ((1 + Polynomial.X : Polynomial R) ^ N - 1).Monic := by
  rcases subsingleton_or_nontrivial R with hsub | hnt
  · exact Subsingleton.elim _ _
  · have h1 : (1 + Polynomial.X : Polynomial R).Monic := by
      rw [add_comm]; exact Polynomial.monic_X_add_C 1
    have hpow : ((1 + Polynomial.X : Polynomial R) ^ N).Monic := h1.pow N
    have hdeg : (1 : Polynomial R).degree < ((1 + Polynomial.X : Polynomial R) ^ N).degree := by
      rw [Polynomial.degree_eq_natDegree hpow.ne_zero, h1.natDegree_pow]
      have hdeg1 : (1 + Polynomial.X : Polynomial R).natDegree = 1 := by
        rw [add_comm]
        exact Polynomial.natDegree_X_add_C 1
      rw [hdeg1, mul_one, Polynomial.degree_one]
      exact WithBot.coe_lt_coe.mpr hN
    exact hpow.sub_of_left hdeg

/-- Over any commutative ring `R`, the coordinate ring of `\mu_{p^n}` (for `p^n ≥ 1`) is finite
free over `R` of rank `p^n`. -/
noncomputable def muPowPowerBasis (R : Type*) [CommRing R] {p n : ℕ} (hpn : 1 ≤ p ^ n) :
    PowerBasis R (MuPowCoordRing R p n) :=
  AdjoinRoot.powerBasis' (monic_shiftedBinom R hpn)

theorem muPowPowerBasis_gen (R : Type*) [CommRing R] {p n : ℕ} (hpn : 1 ≤ p ^ n) :
    (muPowPowerBasis R hpn).gen = muPowGen R p n :=
  AdjoinRoot.powerBasis'_gen _

theorem muPowPowerBasis_dim (R : Type*) [CommRing R] [Nontrivial R] {p n : ℕ}
    (hpn : 1 ≤ p ^ n) :
    (muPowPowerBasis R hpn).dim = p ^ n := by
  rw [muPowPowerBasis, AdjoinRoot.powerBasis'_dim]
  have h1 : (1 + Polynomial.X : Polynomial R).Monic := by
    rw [add_comm]
    exact Polynomial.monic_X_add_C 1
  have hdeg1 : (1 + Polynomial.X : Polynomial R).natDegree = 1 := by
    rw [add_comm]
    exact Polynomial.natDegree_X_add_C 1
  have hdeg_pow : ((1 + Polynomial.X : Polynomial R) ^ (p ^ n)).natDegree = p ^ n := by
    rw [h1.natDegree_pow, hdeg1, mul_one]
  have hlt : (1 : Polynomial R).natDegree <
      ((1 + Polynomial.X : Polynomial R) ^ (p ^ n)).natDegree := by
    rw [Polynomial.natDegree_one, hdeg_pow]
    exact hpn
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg_pow]

/-- Multiplication-by-`a` endomorphism on the coordinate ring of `\mu_{p^n}` for `a : ZMod (p^n)`,
sending `1 + T ↦ (1 + T)^{a.val}`. -/
noncomputable def muPowMulEndo (R : Type*) [CommRing R] (p n : ℕ)
    (a : ZMod (p ^ n)) :
    MuPowCoordRing R p n →ₐ[R] MuPowCoordRing R p n :=
  AdjoinRoot.liftAlgHom ((1 + Polynomial.X : Polynomial R) ^ (p ^ n) - 1)
    (Algebra.ofId R _) ((1 + muPowGen R p n) ^ a.val - 1) <| by
    rw [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_X, add_sub_cancel, ← pow_mul, mul_comm, pow_mul,
      one_add_muPowGen_pow_eq_one, one_pow, sub_self]

@[scoped simp]
theorem muPowMulEndo_gen (R : Type*) [CommRing R] (p n : ℕ)
    (a : ZMod (p ^ n)) :
    muPowMulEndo R p n a (muPowGen R p n) = (1 + muPowGen R p n) ^ a.val - 1 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem muPowMulEndo_one (R : Type*) [CommRing R] {p n : ℕ} (hp2 : 2 ≤ p ^ n) :
    muPowMulEndo R p n (1 : ZMod (p ^ n)) = AlgHom.id R _ := by
  have : NeZero (p ^ n) := ⟨by omega⟩
  apply AdjoinRoot.algHom_ext
  change muPowMulEndo R p n 1 (muPowGen R p n) = AlgHom.id R _ (muPowGen R p n)
  rw [muPowMulEndo_gen, ZMod.val_one'' (by omega), pow_one, add_sub_cancel_left, AlgHom.id_apply]

theorem muPowMulEndo_mul (R : Type*) [CommRing R] {p n : ℕ} (hpn : 1 ≤ p ^ n)
    (a b : ZMod (p ^ n)) :
    muPowMulEndo R p n (a * b) = (muPowMulEndo R p n a).comp (muPowMulEndo R p n b) := by
  have : NeZero (p ^ n) := ⟨Nat.ne_of_gt hpn⟩
  apply AdjoinRoot.algHom_ext
  change muPowMulEndo R p n (a * b) (muPowGen R p n) =
    (muPowMulEndo R p n a).comp (muPowMulEndo R p n b) (muPowGen R p n)
  rw [AlgHom.comp_apply, muPowMulEndo_gen, muPowMulEndo_gen, map_sub, map_pow, map_add, map_one,
    muPowMulEndo_gen, add_sub_cancel, ← pow_mul]
  have hmod : a.val * b.val = (a * b).val + p ^ n * ((a.val * b.val) / p ^ n) := by
    rw [ZMod.val_mul]
    exact (Nat.mod_add_div (a.val * b.val) (p ^ n)).symm
  rw [hmod, pow_add, pow_mul, one_add_muPowGen_pow_eq_one, one_pow, mul_one]

/-- A level-`p^n` Igusa trivialization `\phi_n : \mu_{p^n} \xrightarrow{\sim} F[p^n]^0` of a
commutative formal group law `F` over `R`. -/
@[ext]
structure IgusaTriv {R : Type*} [CommRing R] (F : FormalGroup R) (p n : ℕ) where
  /-- Coordinate power series of `\phi_n : \mu_{p^n} \to F[p^n]`. -/
  toSeries : PowerSeries R
  /-- Inverse coordinate power series `\psi_n : F[p^n] \to \mu_{p^n}`. -/
  invSeries : PowerSeries R
  constantCoeff_toSeries : PowerSeries.constantCoeff toSeries = 0
  constantCoeff_invSeries : PowerSeries.constantCoeff invSeries = 0
  isUnit_coeff_one : IsUnit (PowerSeries.coeff 1 toSeries)
  hom_law :
    PowerSeries.subst (FormalGroup.𝔾ₘ : FormalGroup R).toPowerSeries toSeries -
      MvPowerSeries.subst (fun i ↦ PowerSeries.toMvPowerSeries i toSeries) F.toPowerSeries ∈
      Ideal.span
        {PowerSeries.toMvPowerSeries 0 ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)),
         PowerSeries.toMvPowerSeries 1 ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n))}
  nsmul_compat_toSeries : ∀ m : ℕ,
    PowerSeries.subst toSeries (F.nsmulSeries m) -
      PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) toSeries ∈
      Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)}
  nsmul_compat_invSeries : ∀ m : ℕ,
    PowerSeries.subst invSeries ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries m) -
      PowerSeries.subst (F.nsmulSeries m) invSeries ∈
      Ideal.span {F.nsmulSeries (p ^ n)}
  left_inv_mod :
    PowerSeries.subst toSeries invSeries - PowerSeries.X ∈
      Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)}
  right_inv_mod :
    PowerSeries.subst invSeries toSeries - PowerSeries.X ∈
      Ideal.span {F.nsmulSeries (p ^ n)}

/-- Two level-`p^n` Igusa trivializations are equivalent if their forward series agree modulo the
`p^n`-torsion ideal `((1 + X)^{p^n} - 1)` of `\mu_{p^n}`. -/
@[expose]
def IgusaTriv.Equiv {R : Type*} [CommRing R] {F : FormalGroup R} {p n : ℕ}
    (φ₁ φ₂ : IgusaTriv F p n) : Prop :=
  φ₁.toSeries - φ₂.toSeries ∈
    Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)}

theorem IgusaTriv.equiv_refl {R : Type*} [CommRing R] {F : FormalGroup R} {p n : ℕ}
    (φ : IgusaTriv F p n) : φ.Equiv φ := by
  simp [IgusaTriv.Equiv]

theorem IgusaTriv.equiv_symm {R : Type*} [CommRing R] {F : FormalGroup R} {p n : ℕ}
    {φ₁ φ₂ : IgusaTriv F p n} (h : φ₁.Equiv φ₂) : φ₂.Equiv φ₁ := by
  simpa [IgusaTriv.Equiv, neg_sub] using Submodule.neg_mem _ h

theorem IgusaTriv.equiv_trans {R : Type*} [CommRing R] {F : FormalGroup R} {p n : ℕ}
    {φ₁ φ₂ φ₃ : IgusaTriv F p n} (h₁₂ : φ₁.Equiv φ₂) (h₂₃ : φ₂.Equiv φ₃) :
    φ₁.Equiv φ₃ := by
  have heq : φ₁.toSeries - φ₃.toSeries =
      (φ₁.toSeries - φ₂.toSeries) + (φ₂.toSeries - φ₃.toSeries) := by
    ring
  rw [IgusaTriv.Equiv, heq]
  exact Ideal.add_mem _ h₁₂ h₂₃

/-- Setoid of level-`p^n` Igusa trivializations modulo `((1 + X)^{p^n} - 1)`. -/
@[expose]
def IgusaTriv.setoid {R : Type*} [CommRing R] (F : FormalGroup R) (p n : ℕ) :
    Setoid (IgusaTriv F p n) where
  r := IgusaTriv.Equiv
  iseqv := ⟨IgusaTriv.equiv_refl, IgusaTriv.equiv_symm, IgusaTriv.equiv_trans⟩

/-- Quotient of level-`p^n` Igusa trivializations modulo `((1 + X)^{p^n} - 1)`. -/
abbrev IgusaTrivClass {R : Type*} [CommRing R] (F : FormalGroup R) (p n : ℕ) : Type _ :=
  Quotient (IgusaTriv.setoid F p n)

/-- Any global formal group isomorphism `\phi : \widehat{\mathbb{G}}_m \xrightarrow{\sim} F`
induces a level-`p^n` Igusa trivialization for every `n : ℕ`. -/
noncomputable def IgusaTriv.ofFormalGroupIso {R : Type*} [CommRing R] {F : FormalGroup R}
    [F.IsComm] (e : TauCeti.FormalGroupIso (FormalGroup.𝔾ₘ : FormalGroup R) F) (p n : ℕ) :
    IgusaTriv F p n where
  toSeries := e.toHom.toPowerSeries
  invSeries := e.invHom.toPowerSeries
  constantCoeff_toSeries := e.toHom.zero_constantCoeff
  constantCoeff_invSeries := e.invHom.zero_constantCoeff
  isUnit_coeff_one := e.isUnit_coeff_one
  hom_law := by
    rw [e.toHom.hom, sub_self]
    exact Ideal.zero_mem _
  nsmul_compat_toSeries m := by
    have h := congrArg TauCeti.FormalGroupHom.toPowerSeries (e.toHom.comp_nsmulHom m)
    rw [TauCeti.FormalGroupHom.comp_toPowerSeries, TauCeti.FormalGroupHom.comp_toPowerSeries,
      FormalGroup.nsmulHom_toPowerSeries, FormalGroup.nsmulHom_toPowerSeries] at h
    rw [h, sub_self]
    exact Ideal.zero_mem _
  nsmul_compat_invSeries m := by
    have h := congrArg TauCeti.FormalGroupHom.toPowerSeries (e.invHom.comp_nsmulHom m)
    rw [TauCeti.FormalGroupHom.comp_toPowerSeries, TauCeti.FormalGroupHom.comp_toPowerSeries,
      FormalGroup.nsmulHom_toPowerSeries, FormalGroup.nsmulHom_toPowerSeries] at h
    rw [h, sub_self]
    exact Ideal.zero_mem _
  left_inv_mod := by
    have h := congrArg TauCeti.FormalGroupHom.toPowerSeries e.invHom_comp_toHom
    rw [TauCeti.FormalGroupHom.comp_toPowerSeries, TauCeti.FormalGroupHom.id_toPowerSeries] at h
    rw [h, sub_self]
    exact Ideal.zero_mem _
  right_inv_mod := by
    have h := congrArg TauCeti.FormalGroupHom.toPowerSeries e.toHom_comp_invHom
    rw [TauCeti.FormalGroupHom.comp_toPowerSeries, TauCeti.FormalGroupHom.id_toPowerSeries] at h
    rw [h, sub_self]
    exact Ideal.zero_mem _

/-- Canonical identity trivialization on `\widehat{\mathbb{G}}_m` at level `p^n`. -/
noncomputable def IgusaTriv.reflGm (R : Type*) [CommRing R] (p n : ℕ) :
    IgusaTriv (FormalGroup.𝔾ₘ : FormalGroup R) p n :=
  IgusaTriv.ofFormalGroupIso (TauCeti.FormalGroupIso.refl _) p n

private theorem nsmulSeries_dvd_of_dvd {R : Type*} [CommRing R] (F : FormalGroup R)
    {a b : ℕ} (hab : a ∣ b) :
    F.nsmulSeries a ∣ F.nsmulSeries b := by
  obtain ⟨k, rfl⟩ := hab
  rw [mul_comm a k, F.nsmulSeries_mul k a]
  have h0 : PowerSeries.constantCoeff (F.nsmulSeries k) = 0 := F.constantCoeff_nsmulSeries k
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr h0
  have ha0 : MvPowerSeries.constantCoeff (F.nsmulSeries a) = 0 := by
    simpa [PowerSeries.constantCoeff] using F.constantCoeff_nsmulSeries a
  have hsubst_ha : PowerSeries.HasSubst (F.nsmulSeries a) :=
    PowerSeries.HasSubst.of_constantCoeff_zero ha0
  rw [hq, PowerSeries.subst_mul hsubst_ha, PowerSeries.subst_X hsubst_ha]
  exact dvd_mul_right _ _

/-- Restrict a level-`p^{n₂}` Igusa trivialization to level `p^{n₁}` (`n₁ ≤ n₂`). -/
def IgusaTriv.restrictLevel {R : Type*} [CommRing R] {F : FormalGroup R}
    {p n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (φ : IgusaTriv F p n₂) : IgusaTriv F p n₁ :=
  have hdvd_gm : (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n₁) ∣
      (FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n₂) :=
    nsmulSeries_dvd_of_dvd (FormalGroup.𝔾ₘ : FormalGroup R) (Nat.pow_dvd_pow p h)
  have hdvd_F : F.nsmulSeries (p ^ n₁) ∣ F.nsmulSeries (p ^ n₂) :=
    nsmulSeries_dvd_of_dvd F (Nat.pow_dvd_pow p h)
  { toSeries := φ.toSeries
    invSeries := φ.invSeries
    constantCoeff_toSeries := φ.constantCoeff_toSeries
    constantCoeff_invSeries := φ.constantCoeff_invSeries
    isUnit_coeff_one := φ.isUnit_coeff_one
    hom_law := by
      refine Ideal.span_le.mpr ?_ φ.hom_law
      rintro z (rfl | rfl)
      · obtain ⟨q, hq⟩ := hdvd_gm
        exact SetLike.mem_coe.mpr
          (Ideal.mem_span_pair.mpr ⟨PowerSeries.toMvPowerSeries 0 q, 0, by
            rw [hq, map_mul, zero_mul, add_zero, mul_comm]⟩)
      · obtain ⟨q, hq⟩ := hdvd_gm
        exact SetLike.mem_coe.mpr
          (Ideal.mem_span_pair.mpr ⟨0, PowerSeries.toMvPowerSeries 1 q, by
            rw [hq, map_mul, zero_mul, zero_add, mul_comm]⟩)
    nsmul_compat_toSeries m :=
      (Ideal.span_singleton_le_span_singleton.mpr hdvd_gm) (φ.nsmul_compat_toSeries m)
    nsmul_compat_invSeries m :=
      (Ideal.span_singleton_le_span_singleton.mpr hdvd_F) (φ.nsmul_compat_invSeries m)
    left_inv_mod := (Ideal.span_singleton_le_span_singleton.mpr hdvd_gm) φ.left_inv_mod
    right_inv_mod := (Ideal.span_singleton_le_span_singleton.mpr hdvd_F) φ.right_inv_mod }

@[scoped simp]
theorem IgusaTriv.restrictLevel_toSeries {R : Type*} [CommRing R] {F : FormalGroup R}
    {p n₁ n₂ : ℕ} (h : n₁ ≤ n₂) (φ : IgusaTriv F p n₂) :
    (φ.restrictLevel h).toSeries = φ.toSeries := by
  unfold IgusaTriv.restrictLevel
  rfl

theorem IgusaTriv.torsion_fwd {R : Type*} [CommRing R] {F : FormalGroup R} {p n : ℕ}
    (φ : IgusaTriv F p n) :
    PowerSeries.subst φ.toSeries (F.nsmulSeries (p ^ n)) ∈
      Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)} := by
  have hcompat := φ.nsmul_compat_toSeries (p ^ n)
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr φ.constantCoeff_toSeries
  have hgm0 : MvPowerSeries.constantCoeff
      ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)) = 0 := by
    simpa [PowerSeries.constantCoeff] using
      (FormalGroup.𝔾ₘ : FormalGroup R).constantCoeff_nsmulSeries (p ^ n)
  have hsubst_gm :
      PowerSeries.HasSubst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero hgm0
  have hsub : PowerSeries.subst ((FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)) φ.toSeries ∈
      Ideal.span {(FormalGroup.𝔾ₘ : FormalGroup R).nsmulSeries (p ^ n)} := by
    rw [hq, PowerSeries.subst_mul hsubst_gm, PowerSeries.subst_X hsubst_gm]
    exact Ideal.mem_span_singleton.mpr (dvd_mul_right _ _)
  simpa using Ideal.add_mem _ hcompat hsub

end IgusaTrivializations

/-! ### 4. Level-One Igusa Galois Cover `Ig_{1, 1} = R[T]/(T^{p-1} - A)` and Galois Descent -/

section LevelOneGalois

/-- The defining polynomial `T^{p - 1} - A` of the level-one Igusa cover over `R`. -/
noncomputable def igusaLevelOnePoly (R : Type*) [CommRing R] (A : R) (p : ℕ) : Polynomial R :=
  Polynomial.X ^ (p - 1) - Polynomial.C A

theorem monic_igusaLevelOnePoly (R : Type*) [CommRing R] (A : R) {p : ℕ} (hp : 2 ≤ p) :
    (igusaLevelOnePoly R A p).Monic :=
  Polynomial.monic_X_pow_sub_C A (by omega)

theorem natDegree_igusaLevelOnePoly (R : Type*) [CommRing R] [Nontrivial R] (A : R) (p : ℕ) :
    (igusaLevelOnePoly R A p).natDegree = p - 1 := by
  simp [igusaLevelOnePoly]

/-- Level-one Igusa algebra `Ig_{1, 1} = R[T] / (T^{p - 1} - A)`. -/
abbrev IgusaLevelOneAlg (R : Type*) [CommRing R] (A : R) (p : ℕ) : Type _ :=
  AdjoinRoot (igusaLevelOnePoly R A p)

/-- Canonical generator `T` of `Ig_{1, 1}`, satisfying `T^{p - 1} = A`. -/
noncomputable def igusaLevelOneGen (R : Type*) [CommRing R] (A : R) (p : ℕ) :
    IgusaLevelOneAlg R A p :=
  AdjoinRoot.root (igusaLevelOnePoly R A p)

theorem igusaLevelOneGen_pow (R : Type*) [CommRing R] (A : R) (p : ℕ) :
    igusaLevelOneGen R A p ^ (p - 1) = algebraMap R _ A := by
  have hroot : Polynomial.aeval (igusaLevelOneGen R A p) (igusaLevelOnePoly R A p) = 0 := by
    change Polynomial.aeval (AdjoinRoot.root _) _ = 0
    rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  simp only [igusaLevelOnePoly, map_sub, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C] at hroot
  exact sub_eq_zero.mp hroot

theorem isUnit_igusaLevelOneGen {R : Type*} [CommRing R] {A : R} (hA : IsUnit A) {p : ℕ}
    (hp : 2 ≤ p) :
    IsUnit (igusaLevelOneGen R A p) := by
  let u := hA.unit
  have hu : (u : R) = A := hA.unit_spec
  refine isUnit_iff_exists_inv.mpr
    ⟨algebraMap R _ (u⁻¹ : Rˣ) * igusaLevelOneGen R A p ^ (p - 2), ?_⟩
  calc
    igusaLevelOneGen R A p * (algebraMap R _ (u⁻¹ : Rˣ) * igusaLevelOneGen R A p ^ (p - 2))
      = algebraMap R _ (u⁻¹ : Rˣ) *
          (igusaLevelOneGen R A p * igusaLevelOneGen R A p ^ (p - 2)) := by
        ring
    _ = algebraMap R _ (u⁻¹ : Rˣ) * igusaLevelOneGen R A p ^ (p - 1) := by
        rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    _ = algebraMap R _ (u⁻¹ : Rˣ) * algebraMap R _ u := by
        rw [igusaLevelOneGen_pow, hu]
    _ = 1 := by rw [← map_mul, Units.inv_mul, map_one]

/-- Power basis `{1, T, ..., T^{p-2}}` exhibiting `Ig_{1, 1}` as a finite free `R`-module of rank
`p - 1`. -/
noncomputable def igusaLevelOnePowerBasis (R : Type*) [CommRing R] (A : R) {p : ℕ} (hp : 2 ≤ p) :
    PowerBasis R (IgusaLevelOneAlg R A p) :=
  AdjoinRoot.powerBasis' (monic_igusaLevelOnePoly R A hp)

theorem igusaLevelOnePowerBasis_dim (R : Type*) [CommRing R] [Nontrivial R] (A : R)
    {p : ℕ} (hp : 2 ≤ p) :
    (igusaLevelOnePowerBasis R A hp).dim = p - 1 := by
  simp [igusaLevelOnePowerBasis, AdjoinRoot.powerBasis'_dim, natDegree_igusaLevelOnePoly]

/-- Over any `F_p`-algebra `R`, `a ∈ (ZMod p)ˣ` acts on `Ig_{1, 1}` by the `R`-algebra
endomorphism `T ↦ a · T`. -/
noncomputable def igusaLevelOneHom (R : Type*) [CommRing R] (A : R) (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] (a : (ZMod p)ˣ) :
    IgusaLevelOneAlg R A p →ₐ[R] IgusaLevelOneAlg R A p :=
  AdjoinRoot.liftAlgHom (igusaLevelOnePoly R A p) (Algebra.ofId R _)
    (((a : ZMod p).val : R) • igusaLevelOneGen R A p) <| by
    change Polynomial.aeval (((a : ZMod p).val : R) • igusaLevelOneGen R A p)
      (igusaLevelOnePoly R A p) = 0
    simp only [igusaLevelOnePoly, map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C]
    have hsmul : ((a : ZMod p).val : R) • igusaLevelOneGen R A p =
        algebraMap R _ ((a : ZMod p).val : R) * igusaLevelOneGen R A p :=
      Algebra.smul_def _ _
    rw [hsmul, mul_pow, ← map_pow, igusaLevelOneGen_pow]
    have ha_pow : ((a : ZMod p).val : R) ^ (p - 1) = 1 := by
      have hz : ((a : ZMod p) ^ (p - 1)) = 1 :=
        ZMod.pow_card_sub_one_eq_one (Units.ne_zero a)
      have hz_nat : (((a : ZMod p).val ^ (p - 1) : ℕ) : ZMod p) = 1 := by
        simpa [Nat.cast_pow, ZMod.natCast_zmod_val] using hz
      have hcast := congrArg (ZMod.castHom (dvd_refl p) R) hz_nat
      simpa using hcast
    rw [ha_pow, map_one, one_mul, Algebra.algebraMap_eq_smul_one, sub_self]

@[scoped simp]
theorem igusaLevelOneHom_gen (R : Type*) [CommRing R] (A : R) (p : ℕ) [Fact p.Prime]
    [CharP R p] (a : (ZMod p)ˣ) :
    igusaLevelOneHom R A p a (igusaLevelOneGen R A p) =
      ((a : ZMod p).val : R) • igusaLevelOneGen R A p :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem igusaLevelOneHom_one (R : Type*) [CommRing R] (A : R) (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] :
    igusaLevelOneHom R A p 1 = AlgHom.id R _ := by
  apply AdjoinRoot.algHom_ext
  change igusaLevelOneHom R A p 1 (igusaLevelOneGen R A p) = AlgHom.id R _ (igusaLevelOneGen R A p)
  rw [igusaLevelOneHom_gen, Units.val_one, ZMod.val_one'' hp.out.ne_one, Nat.cast_one, one_smul,
    AlgHom.id_apply]

theorem igusaLevelOneHom_mul (R : Type*) [CommRing R] (A : R) (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] (a b : (ZMod p)ˣ) :
    igusaLevelOneHom R A p (a * b) =
      (igusaLevelOneHom R A p a).comp (igusaLevelOneHom R A p b) := by
  apply AdjoinRoot.algHom_ext
  change igusaLevelOneHom R A p (a * b) (igusaLevelOneGen R A p) =
    (igusaLevelOneHom R A p a).comp (igusaLevelOneHom R A p b) (igusaLevelOneGen R A p)
  rw [AlgHom.comp_apply, igusaLevelOneHom_gen, igusaLevelOneHom_gen, map_smul,
    igusaLevelOneHom_gen, smul_smul]
  congr 1
  have hba : (((b : ZMod p).val * (a : ZMod p).val : ℕ) : ZMod p) =
      (((a * b : (ZMod p)ˣ) : ZMod p).val : ZMod p) := by
    simp [mul_comm]
  have hcast := congrArg (ZMod.castHom (dvd_refl p) R) hba.symm
  simpa using hcast

/-- `(ZMod p)ˣ`-Galois automorphism group action on `Ig_{1, 1}` over any `F_p`-algebra `R`. -/
noncomputable def igusaLevelOneAut (R : Type*) [CommRing R] (A : R) (p : ℕ) [Fact p.Prime]
    [CharP R p] :
    (ZMod p)ˣ →* (IgusaLevelOneAlg R A p ≃ₐ[R] IgusaLevelOneAlg R A p) where
  toFun a :=
    AlgEquiv.ofAlgHom (igusaLevelOneHom R A p a) (igusaLevelOneHom R A p a⁻¹)
      (by rw [← igusaLevelOneHom_mul, mul_inv_cancel, igusaLevelOneHom_one])
      (by rw [← igusaLevelOneHom_mul, inv_mul_cancel, igusaLevelOneHom_one])
  map_one' := by ext x; simp [igusaLevelOneHom_one]
  map_mul' a b := by ext x; simp [igusaLevelOneHom_mul]

/-- **Galois descent on `Ig_{1, 1}`**: over any commutative `F_p`-algebra `R`, an element of
`Ig_{1, 1}` is fixed by the `(ZMod p)ˣ`-action if and only if it lies in the base ring `R`. -/
theorem igusaLevelOneAut_invariant_iff {R : Type*} [CommRing R] (A : R) (p : ℕ) [hp : Fact p.Prime]
    [CharP R p] (x : IgusaLevelOneAlg R A p) :
    (∀ a : (ZMod p)ˣ, igusaLevelOneAut R A p a x = x) ↔
      ∃ r : R, algebraMap R (IgusaLevelOneAlg R A p) r = x := by
  constructor
  · intro hfix
    rcases subsingleton_or_nontrivial R with hsub | hnt
    · obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective x
      have hq0 : q = 0 := Subsingleton.elim q 0
      exact ⟨0, by rw [hq0, map_zero, map_zero]⟩
    · let pb := igusaLevelOnePowerBasis R A hp.out.two_le
      have hx := pb.basis.sum_repr x
      have hdim : pb.dim = p - 1 := igusaLevelOnePowerBasis_dim R A hp.out.two_le
      have hcoeff_zero : ∀ i : Fin pb.dim, i.val ≠ 0 → pb.basis.repr x i = 0 := by
        intro i hi0
        have him : 0 < i.val ∧ i.val < p - 1 := ⟨Nat.pos_of_ne_zero hi0, hdim ▸ i.isLt⟩
        obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
        have hord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card,
            ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
        have hgi_ne : g ^ i.val ≠ 1 := fun heq ↦ by
          have hdvd := orderOf_dvd_iff_pow_eq_one.mpr heq
          rw [hord] at hdvd
          exact (Nat.le_of_dvd him.1 hdvd).not_gt him.2
        have hdiff_ne : ((g : ZMod p) ^ i.val - 1 : ZMod p) ≠ 0 := by
          intro h0
          apply hgi_ne
          ext
          exact sub_eq_zero.mp h0
        have hunit_zmod : IsUnit ((g : ZMod p) ^ i.val - 1) := isUnit_iff_ne_zero.mpr hdiff_ne
        have hunit_R : IsUnit ((((g : ZMod p).val : R) ^ i.val - 1)) := by
          have hmap := hunit_zmod.map (ZMod.castHom (dvd_refl p) R)
          simpa [ZMod.natCast_zmod_val] using hmap
        have hact_basis : ∀ j : Fin pb.dim,
            igusaLevelOneAut R A p g (pb.basis j) =
              ((g : ZMod p).val : R) ^ j.val • pb.basis j := by
          intro j
          rw [pb.basis_eq_pow]
          change igusaLevelOneHom R A p g (pb.gen ^ j.val) = _
          have hgen : pb.gen = igusaLevelOneGen R A p := AdjoinRoot.powerBasis'_gen _
          rw [hgen, map_pow, igusaLevelOneHom_gen, smul_pow]
        have hfx := hfix g
        conv_lhs at hfx => rw [← hx, map_sum]
        conv_rhs at hfx => rw [← hx]
        have hcomb : ∀ j : Fin pb.dim,
            igusaLevelOneAut R A p g ((pb.basis.repr x j) • pb.basis j) =
              (((g : ZMod p).val : R) ^ j.val * pb.basis.repr x j) • pb.basis j := by
          intro j
          rw [map_smul, hact_basis j, smul_smul, mul_comm]
        simp_rw [hcomb] at hfx
        have hcoeff := congrArg (fun z ↦ pb.basis.repr z i) hfx
        have hrepr (f : Fin pb.dim → R) :
            pb.basis.repr (∑ j : Fin pb.dim, f j • pb.basis j) i = f i := by
          rw [map_sum]
          simp_rw [map_smul, Module.Basis.repr_self]
          simp [Finsupp.single_apply]
        rw [hrepr, hrepr] at hcoeff
        have hzero : (((g : ZMod p).val : R) ^ i.val - 1) * pb.basis.repr x i = 0 := by
          linear_combination hcoeff
        exact hunit_R.mul_right_eq_zero.mp hzero
      refine ⟨pb.basis.repr x ⟨0, hdim ▸ Nat.sub_pos_of_lt hp.out.one_lt⟩, ?_⟩
      conv_rhs => rw [← hx]
      rw [Finset.sum_eq_single ⟨0, hdim ▸ Nat.sub_pos_of_lt hp.out.one_lt⟩]
      · rw [pb.basis_eq_pow, Fin.val_mk, pow_zero, Algebra.algebraMap_eq_smul_one]
      · intro j _ hjne
        have hj0 : j.val ≠ 0 := fun h ↦ hjne (Fin.ext h)
        rw [hcoeff_zero j hj0, zero_smul]
      · simp
  · rintro ⟨r, rfl⟩ a
    exact AlgEquiv.commutes _ r

end LevelOneGalois

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/- Non-vacuity witness: over `ZMod 5`, `𝔾ₘ` is `5`-ordinary with Hasse invariant `1`, whereas
`𝔾ₐ` has Hasse invariant `0` and is not `5`-ordinary. -/
example :
    (FormalGroup.𝔾ₘ : FormalGroup (ZMod 5)).IsOrdinary 5 ∧
      (FormalGroup.𝔾ₘ : FormalGroup (ZMod 5)).hasseInvariant 5 = 1 ∧
      ¬ (FormalGroup.𝔾ₐ : FormalGroup (ZMod 5)).IsOrdinary 5 ∧
      (FormalGroup.𝔾ₐ : FormalGroup (ZMod 5)).hasseInvariant 5 = 0 :=
  ⟨FormalGroup.isOrdinary_𝔾ₘ (by decide), FormalGroup.hasseInvariant_𝔾ₘ (by decide),
    FormalGroup.not_isOrdinary_𝔾ₐ (by decide), FormalGroup.hasseInvariant_𝔾ₐ (by decide)⟩

/- Canonical Hasse lift witness in `ZMod 25`: `1` and `6` agree modulo `5`, and their `5`-th
powers agree in `ZMod 25` (`1^5 = 6^5 = 1`), illustrating Katz--Hida uniqueness. -/
example :
    ((1 : ZMod 25) - (6 : ZMod 25) ∈ Ideal.span {(5 : ZMod 25)}) ∧
      (1 : ZMod 25) ^ (5 ^ (2 - 1)) = (6 : ZMod 25) ^ (5 ^ (2 - 1)) := by
  have h5 : (5 : ZMod 25) ^ 2 = 0 := by decide
  have hcong : (1 : ZMod 25) - (6 : ZMod 25) ∈ Ideal.span {(5 : ZMod 25)} :=
    Ideal.mem_span_singleton.mpr ⟨-1, by decide⟩
  exact ⟨hcong, canonicalHasseLift_pow_eq_of_sub_mem_span 5 (by decide) h5 hcong⟩

/- Level-one Igusa non-split Galois cover witness over `ZMod 5` for `A = 2`: `Ig_{1,1}` has
rank `4` over `ZMod 5` (`T^4 - 2` has no root in `ZMod 5`) and `T` is a unit. -/
example :
    (igusaLevelOnePowerBasis (ZMod 5) (2 : ZMod 5) (by decide : 2 ≤ 5)).dim = 4 ∧
      IsUnit (igusaLevelOneGen (ZMod 5) (2 : ZMod 5) 5) ∧
      ∀ x : ZMod 5, x ^ 4 ≠ 2 :=
  ⟨igusaLevelOnePowerBasis_dim (ZMod 5) 2 (by decide),
    isUnit_igusaLevelOneGen (by decide : IsUnit (2 : ZMod 5)) (by decide),
    by decide⟩

end Witnesses

end PaperLib.NumberTheory.ModularForms.OrdinaryIgusaFormalTower.HasseOrdinaryLocus
