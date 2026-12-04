/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.Localization.FractionRing
public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.Geom.ExactOrder.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.Comparison
public import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Basic
public import TauCeti.FieldTheory.FunctionField.Basic
public import TauCeti.RingTheory.IntegralClosure.IntegrallyClosed

import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.OrderOfElement
import TauCeti.AlgebraicGeometry.ResidueField
import TauCeti.CategoryTheory.Aut.Representable

/-!
# Chinese Remainder Isomorphism for Simultaneous Modular Curves `Y₁(M; q) ≅ Y₁(M * q)`

Let `B` be a scheme, and let `M, q : ℕ` be coprime positive integers that are invertible on `B`
with `4 ≤ M`. This module establishes the Chinese Remainder isomorphism of moduli problems
`[Γ₁(q)] ⊗ [Γ₁(M)] ≅ [Γ₁(M * q)]` over `Ell/B`, deduces the canonical isomorphism
`yOneSimTarget B M q ≅ EllObj.yOne B (M * q)` of fine moduli schemes together with its base-change
naturality along arbitrary morphisms `B' ⟶ B`, and transports coordinate-ring and function-field
properties (`IsDomain`, `IsFunctionField`, `IsIntegrallyClosedIn`) between `Y₁(M; q)` and
`Y₁(M * q)` over any field `k` in which `M` and `q` are invertible (including `k = ZMod ℓ` and
`k = ℚ`).

## Main definitions

* `crtIdempotentLeft`, `crtIdempotentRight`: canonical Chinese Remainder idempotent exponents
  splitting `ℤ/(M * q)ℤ` into `ℤ/Mℤ` and `ℤ/qℤ`.
* `naiveExactOrderCrtEquiv`: bijection `(Q, P) ↦ Q * P` between pairs of points of naive exact
  orders `q` and `M` and points of naive exact order `M * q`.
* `gammaOneNaiveCrtIso`, `gammaOneCrtIso`: Chinese Remainder isomorphisms
  `[Γ₁(q)]_naive ⊗ [Γ₁(M)]_naive ≅ [Γ₁(M * q)]_naive` and `[Γ₁(q)] ⊗ [Γ₁(M)] ≅ [Γ₁(M * q)]`.
* `yOneSimTarget`: the simultaneous moduli object representing `[Γ₁(q)] ⊗ [Γ₁(M)]` over `B`.
* `yOneSimEllIsoYOneProd`, `yOneSimBaseIsoYOneProd`: the canonical isomorphisms
  `yOneSimTarget B M q ≅ EllObj.yOne B (M * q)` in `Ell/B` and on underlying `B`-schemes.
* `yOneSimCoordRingEquivY1Prod`: the induced `R`-algebra isomorphism between the coordinate rings
  of `Y₁(M; q)_R` and `Y₁(M * q)_R`.
* `yOneSimFuncFieldEquivY1Prod`: the induced function-field isomorphism over any field `k` in which
  `M` and `q` are invertible.

## Main results

* `isOfNaiveExactOrder_mul_of_coprime`, `isOfNaiveExactOrder_pow_crtIdempotentRight`,
  `isOfNaiveExactOrder_pow_crtIdempotentLeft`: Chinese Remainder decomposition of points of naive
  exact order on an elliptic curve over an arbitrary base scheme.
* `yOneSimEllIsoYOneProd_naturality`, `yOneSimCoordRingEquivY1Prod_naturality`: compatibility of
  the CRT isomorphism with base change along any scheme morphism `B' ⟶ B` and ring homomorphism
  `R →+* S`.
* `isDomain_yOneSimCoordRing_of_prod`, `isFunctionField_yOneSim_of_prod`,
  `isIntegrallyClosedIn_yOneSim_of_prod` (and specializations to `ZMod ℓ` and `ℚ`): transport of
  integrality, one-variable function-field structure, and exact constant field from `Y₁(M * q)` to
  `Y₁(M; q)`.

All results are proved under standard Lean axioms.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies
  108, Princeton University Press, 1985, Chapters 2–4.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Mathematics 349, Springer, 1973, Chapter IV.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., Graduate Texts in Mathematics
  254, Springer, 2009, Chapter 1.
-/

public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  MonObj TauCeti TauCeti.AlgebraicGeometry

universe u

namespace PaperLib.GaloisRepresentation.ModularNewform.SimCurveCrt

/-! ### Section 1: Chinese Remainder Idempotents and Naive Exact Order -/

section NaiveExactOrderCrt

/-- The canonical natural number `u_M` with `u_M ≡ 1 [MOD M]` and `u_M ≡ 0 [MOD q]`. -/
def crtIdempotentLeft (M q : ℕ) (hcop : Nat.Coprime M q) : ℕ :=
  (Nat.chineseRemainder hcop 1 0).val

/-- The canonical natural number `u_q` with `u_q ≡ 0 [MOD M]` and `u_q ≡ 1 [MOD q]`. -/
def crtIdempotentRight (M q : ℕ) (hcop : Nat.Coprime M q) : ℕ :=
  (Nat.chineseRemainder hcop 0 1).val

theorem crtIdempotentLeft_modEq_one (M q : ℕ) (hcop : Nat.Coprime M q) :
    crtIdempotentLeft M q hcop ≡ 1 [MOD M] :=
  (Nat.chineseRemainder hcop 1 0).property.1

theorem crtIdempotentLeft_modEq_zero (M q : ℕ) (hcop : Nat.Coprime M q) :
    crtIdempotentLeft M q hcop ≡ 0 [MOD q] :=
  (Nat.chineseRemainder hcop 1 0).property.2

theorem dvd_crtIdempotentLeft (M q : ℕ) (hcop : Nat.Coprime M q) :
    q ∣ crtIdempotentLeft M q hcop :=
  Nat.dvd_of_mod_eq_zero (crtIdempotentLeft_modEq_zero M q hcop)

theorem crtIdempotentRight_modEq_zero (M q : ℕ) (hcop : Nat.Coprime M q) :
    crtIdempotentRight M q hcop ≡ 0 [MOD M] :=
  (Nat.chineseRemainder hcop 0 1).property.1

theorem crtIdempotentRight_modEq_one (M q : ℕ) (hcop : Nat.Coprime M q) :
    crtIdempotentRight M q hcop ≡ 1 [MOD q] :=
  (Nat.chineseRemainder hcop 0 1).property.2

theorem dvd_crtIdempotentRight (M q : ℕ) (hcop : Nat.Coprime M q) :
    M ∣ crtIdempotentRight M q hcop :=
  Nat.dvd_of_mod_eq_zero (crtIdempotentRight_modEq_zero M q hcop)

theorem crtIdempotentRight_add_crtIdempotentLeft_modEq_one (M q : ℕ) (hcop : Nat.Coprime M q) :
    crtIdempotentRight M q hcop + crtIdempotentLeft M q hcop ≡ 1 [MOD M * q] := by
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hcop]
  refine ⟨?_, ?_⟩
  · simpa using (crtIdempotentRight_modEq_zero M q hcop).add
      (crtIdempotentLeft_modEq_one M q hcop)
  · simpa using (crtIdempotentRight_modEq_one M q hcop).add
      (crtIdempotentLeft_modEq_zero M q hcop)

private theorem pow_eq_pow_of_modEq {G : Type*} [Monoid G] {x : G} {n a b : ℕ}
    (hx : x ^ n = 1) (hab : a ≡ b [MOD n]) : x ^ a = x ^ b := by
  have hmod (k : ℕ) : x ^ k = x ^ (k % n) := by
    conv_lhs => rw [← Nat.div_add_mod k n]
    rw [pow_add, pow_mul, hx, one_pow, _root_.one_mul]
  rw [hmod a, hmod b, hab]

private theorem coprime_of_modEq_one {a n : ℕ} (h : a ≡ 1 [MOD n]) : n.Coprime a := by
  rw [Nat.Coprime, Nat.gcd_comm, Nat.ModEq.gcd_eq h]
  exact Nat.gcd_one_left n

/-- An `S`-point `P` of an elliptic curve `E/S` has naive exact order `N` if and only if
`P ^ N = 1` and its restriction to the fibre `E_{κ(s)}` has group order `N` at every `s : S`. -/
theorem isOfNaiveExactOrder_iff_forall_orderOf_residueField {S : Scheme.{u}}
    {E : EllipticCurveGeom S} {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} {N : ℕ} :
    E.IsOfNaiveExactOrder P N ↔
      P ^ N = 1 ∧ ∀ s : S,
        orderOf (EllipticCurveGeom.pointsPullback
          (E.isPullback_baseChange (S.fromSpecResidueField s)) (by simp) P) = N := by
  constructor
  · intro hP
    refine ⟨hP.pow_eq_one, fun s ↦ ?_⟩
    exact EllipticCurveGeom.isOfNaiveExactOrder_iff_orderOf_eq.mp
      (hP.pointsPullback (E.isPullback_baseChange (S.fromSpecResidueField s)) (by simp))
  · rintro ⟨hpow, hord⟩
    refine EllipticCurveGeom.isOfNaiveExactOrder_iff.mpr ⟨hpow, fun d hd hdN ↦ ?_⟩
    rw [EllipticCurveGeom.isEmpty_equalizer_one_iff]
    intro s hs
    obtain ⟨p⟩ : Nonempty (Spec (S.residueField s)) := inferInstance
    have hρd : (EllipticCurveGeom.pointsPullback
        (E.isPullback_baseChange (S.fromSpecResidueField s)) (by simp) P) ^ d = 1 := by
      rw [← map_pow]
      exact (EllipticCurveGeom.eq_one_iff_left_apply_eq_zero _ _ p).mpr
        ((EllipticCurveGeom.pointsPullback_left_apply_eq_zero_iff _ _ _ p).mpr
          (by rwa [Scheme.fromSpecResidueField_apply]))
    have hdvd : N ∣ d := by
      rw [← hord s]
      exact orderOf_dvd_of_pow_eq_one hρd
    exact hdN (Nat.dvd_antisymm hd hdvd)

/-- **Chinese Remainder product of naive exact-order points.** If `Q` has naive exact order `q`,
`P` has naive exact order `M`, and `Nat.Coprime M q`, then `Q * P` has naive exact order `M * q`. -/
theorem isOfNaiveExactOrder_mul_of_coprime {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {M q : ℕ} (hcop : Nat.Coprime M q)
    {Q P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap}
    (hQ : E.IsOfNaiveExactOrder Q q) (hP : E.IsOfNaiveExactOrder P M) :
    E.IsOfNaiveExactOrder (Q * P) (M * q) := by
  rw [isOfNaiveExactOrder_iff_forall_orderOf_residueField]
  refine ⟨?_, fun s ↦ ?_⟩
  · rw [mul_pow, mul_comm M q, pow_mul Q q M, hQ.pow_eq_one, one_pow, _root_.one_mul,
      mul_comm q M, pow_mul P M q, hP.pow_eq_one, one_pow]
  · rw [map_mul]
    have hQs : orderOf (EllipticCurveGeom.pointsPullback
        (E.isPullback_baseChange (S.fromSpecResidueField s)) (by simp) Q) = q :=
      (isOfNaiveExactOrder_iff_forall_orderOf_residueField.mp hQ).2 s
    have hPs : orderOf (EllipticCurveGeom.pointsPullback
        (E.isPullback_baseChange (S.fromSpecResidueField s)) (by simp) P) = M :=
      (isOfNaiveExactOrder_iff_forall_orderOf_residueField.mp hP).2 s
    rw [(Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime (by rw [hQs, hPs]; exact hcop.symm),
      hQs, hPs, mul_comm]

private theorem isOfNaiveExactOrder_pow_of_dvd_of_modEq_one {S : Scheme.{u}}
    {E : EllipticCurveGeom S} {m n k : ℕ} (hmk : m ∣ k) (hkn : k ≡ 1 [MOD n])
    {R : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hR : E.IsOfNaiveExactOrder R (m * n)) :
    E.IsOfNaiveExactOrder (R ^ k) n := by
  have hpow : (R ^ k) ^ n = 1 := by
    obtain ⟨t, rfl⟩ := hmk
    rw [← pow_mul, mul_right_comm, pow_mul, hR.pow_eq_one, one_pow]
  refine EllipticCurveGeom.isOfNaiveExactOrder_iff.mpr ⟨hpow, fun d hd hdn ↦ ?_⟩
  rw [EllipticCurveGeom.isEmpty_equalizer_one_iff]
  intro s hs
  obtain ⟨p⟩ : Nonempty (Spec (S.residueField s)) := inferInstance
  have hord : orderOf (EllipticCurveGeom.pointsPullback
      (E.isPullback_baseChange (S.fromSpecResidueField s)) (by simp) R) = m * n :=
    (isOfNaiveExactOrder_iff_forall_orderOf_residueField.mp hR).2 s
  have hρd : (EllipticCurveGeom.pointsPullback
      (E.isPullback_baseChange (S.fromSpecResidueField s)) (by simp) R) ^ (k * d) = 1 := by
    rw [pow_mul, ← map_pow, ← map_pow]
    exact (EllipticCurveGeom.eq_one_iff_left_apply_eq_zero _ _ p).mpr
      ((EllipticCurveGeom.pointsPullback_left_apply_eq_zero_iff _ _ _ p).mpr
        (by rwa [Scheme.fromSpecResidueField_apply]))
  have hmn_dvd : m * n ∣ k * d := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one hρd
  have hn_d : n ∣ d :=
    (coprime_of_modEq_one hkn).dvd_of_dvd_mul_left ((dvd_mul_left n m).trans hmn_dvd)
  exact hdn (Nat.dvd_antisymm hd hn_d)

/-- **Chinese Remainder projection to order `q`.** If `R` has naive exact order `M * q` with
`Nat.Coprime M q`, then `R ^ crtIdempotentRight M q hcop` has naive exact order `q`. -/
theorem isOfNaiveExactOrder_pow_crtIdempotentRight {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {M q : ℕ} (hcop : Nat.Coprime M q)
    {R : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hR : E.IsOfNaiveExactOrder R (M * q)) :
    E.IsOfNaiveExactOrder (R ^ crtIdempotentRight M q hcop) q :=
  isOfNaiveExactOrder_pow_of_dvd_of_modEq_one (dvd_crtIdempotentRight M q hcop)
    (crtIdempotentRight_modEq_one M q hcop) hR

/-- **Chinese Remainder projection to order `M`.** If `R` has naive exact order `M * q` with
`Nat.Coprime M q`, then `R ^ crtIdempotentLeft M q hcop` has naive exact order `M`. -/
theorem isOfNaiveExactOrder_pow_crtIdempotentLeft {S : Scheme.{u}} {E : EllipticCurveGeom S}
    {M q : ℕ} (hcop : Nat.Coprime M q)
    {R : 𝟙_ (Over S) ⟶ Over.mk E.structureMap} (hR : E.IsOfNaiveExactOrder R (M * q)) :
    E.IsOfNaiveExactOrder (R ^ crtIdempotentLeft M q hcop) M :=
  isOfNaiveExactOrder_pow_of_dvd_of_modEq_one (dvd_crtIdempotentLeft M q hcop)
    (crtIdempotentLeft_modEq_one M q hcop) (mul_comm M q ▸ hR)

/-- Reconstructing an `(M * q)`-torsion point from its Chinese Remainder components. -/
theorem pow_crtIdempotentRight_mul_pow_crtIdempotentLeft {G : Type*} [Monoid G]
    {M q : ℕ} (hcop : Nat.Coprime M q) {R : G} (hR : R ^ (M * q) = 1) :
    R ^ crtIdempotentRight M q hcop * R ^ crtIdempotentLeft M q hcop = R := by
  rw [← pow_add,
    pow_eq_pow_of_modEq hR (crtIdempotentRight_add_crtIdempotentLeft_modEq_one M q hcop), pow_one]

/-- Extracting the `q`-torsion component of `Q * P` via `crtIdempotentRight`. -/
theorem mul_pow_crtIdempotentRight {G : Type*} [CommMonoid G]
    {M q : ℕ} (hcop : Nat.Coprime M q) {Q P : G} (hQ : Q ^ q = 1) (hP : P ^ M = 1) :
    (Q * P) ^ crtIdempotentRight M q hcop = Q := by
  rw [mul_pow, pow_eq_pow_of_modEq hQ (crtIdempotentRight_modEq_one M q hcop),
    pow_eq_pow_of_modEq hP (crtIdempotentRight_modEq_zero M q hcop), pow_one, pow_zero,
    _root_.mul_one]

/-- Extracting the `M`-torsion component of `Q * P` via `crtIdempotentLeft`. -/
theorem mul_pow_crtIdempotentLeft {G : Type*} [CommMonoid G]
    {M q : ℕ} (hcop : Nat.Coprime M q) {Q P : G} (hQ : Q ^ q = 1) (hP : P ^ M = 1) :
    (Q * P) ^ crtIdempotentLeft M q hcop = P := by
  rw [mul_pow, pow_eq_pow_of_modEq hQ (crtIdempotentLeft_modEq_zero M q hcop),
    pow_eq_pow_of_modEq hP (crtIdempotentLeft_modEq_one M q hcop), pow_zero, pow_one,
    _root_.one_mul]

/-- **Chinese Remainder equivalence on points of naive exact order.** Over any base scheme `S`,
pairs of `S`-points of naive exact orders `q` and `M` correspond bijectively via `(Q, P) ↦ Q * P`
to `S`-points of naive exact order `M * q`. -/
def naiveExactOrderCrtEquiv {S : Scheme.{u}} (E : EllipticCurveGeom S) {M q : ℕ}
    (hcop : Nat.Coprime M q) :
    {Q : 𝟙_ (Over S) ⟶ Over.mk E.structureMap // E.IsOfNaiveExactOrder Q q} ×
      {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap // E.IsOfNaiveExactOrder P M} ≃
      {R : 𝟙_ (Over S) ⟶ Over.mk E.structureMap // E.IsOfNaiveExactOrder R (M * q)} where
  toFun QP := ⟨QP.1.1 * QP.2.1, isOfNaiveExactOrder_mul_of_coprime hcop QP.1.2 QP.2.2⟩
  invFun R :=
    (⟨R.1 ^ crtIdempotentRight M q hcop, isOfNaiveExactOrder_pow_crtIdempotentRight hcop R.2⟩,
      ⟨R.1 ^ crtIdempotentLeft M q hcop, isOfNaiveExactOrder_pow_crtIdempotentLeft hcop R.2⟩)
  left_inv QP := Prod.ext
    (Subtype.ext (mul_pow_crtIdempotentRight hcop QP.1.2.pow_eq_one QP.2.2.pow_eq_one))
    (Subtype.ext (mul_pow_crtIdempotentLeft hcop QP.1.2.pow_eq_one QP.2.2.pow_eq_one))
  right_inv R := Subtype.ext (pow_crtIdempotentRight_mul_pow_crtIdempotentLeft hcop R.2.pow_eq_one)

@[simp]
theorem naiveExactOrderCrtEquiv_apply {S : Scheme.{u}} (E : EllipticCurveGeom S) {M q : ℕ}
    (hcop : Nat.Coprime M q)
    (QP : {Q : 𝟙_ (Over S) ⟶ Over.mk E.structureMap // E.IsOfNaiveExactOrder Q q} ×
      {P : 𝟙_ (Over S) ⟶ Over.mk E.structureMap // E.IsOfNaiveExactOrder P M}) :
    (naiveExactOrderCrtEquiv E hcop QP).1 = QP.1.1 * QP.2.1 :=
  (rfl)

@[simp]
theorem naiveExactOrderCrtEquiv_symm_apply_fst {S : Scheme.{u}} (E : EllipticCurveGeom S) {M q : ℕ}
    (hcop : Nat.Coprime M q)
    (R : {R : 𝟙_ (Over S) ⟶ Over.mk E.structureMap // E.IsOfNaiveExactOrder R (M * q)}) :
    ((naiveExactOrderCrtEquiv E hcop).symm R).1.1 = R.1 ^ crtIdempotentRight M q hcop :=
  (rfl)

@[simp]
theorem naiveExactOrderCrtEquiv_symm_apply_snd {S : Scheme.{u}} (E : EllipticCurveGeom S) {M q : ℕ}
    (hcop : Nat.Coprime M q)
    (R : {R : 𝟙_ (Over S) ⟶ Over.mk E.structureMap // E.IsOfNaiveExactOrder R (M * q)}) :
    ((naiveExactOrderCrtEquiv E hcop).symm R).2.1 = R.1 ^ crtIdempotentLeft M q hcop :=
  (rfl)

end NaiveExactOrderCrt

/-! ### Section 2: Chinese Remainder Isomorphism of `[Γ₁]` Moduli Problems -/

section ModuliProblemCrt

/-- Product of two invertible natural numbers on a scheme `B` remains invertible on `B`. -/
theorem natCast_residueField_mul_ne_zero {B : Scheme.{u}} {M q : ℕ}
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) (b : B) :
    ((M * q : ℕ) : B.residueField b) ≠ 0 := by
  rw [Nat.cast_mul]
  exact mul_ne_zero (hMB b) (hqB b)

private def gammaOneNaiveOfPoint {B : Scheme.{u}} {N : ℕ} [NeZero N] {X : EllObj B}
    {P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap}
    (hP : X.curve.IsOfNaiveExactOrder P N) : (ModuliProblem.gammaOneNaive B N).obj (op X) :=
  (ModuliProblem.naiveLevelEquiv X).symm
    ⟨(zmodMonoidHomEquiv N _).symm ⟨P, hP.pow_eq_one⟩,
      EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mpr (by
        rw [zmodMonoidHomEquiv_symm_apply_ofAdd_one]
        exact hP)⟩

private theorem naiveLevelEquiv_gammaOneNaiveOfPoint {B : Scheme.{u}} {N : ℕ} [NeZero N]
    {X : EllObj B} {P : 𝟙_ (Over X.base) ⟶ Over.mk X.curve.structureMap}
    (hP : X.curve.IsOfNaiveExactOrder P N) :
    (ModuliProblem.naiveLevelEquiv X (gammaOneNaiveOfPoint hP)).1 (.ofAdd 1) = P := by
  rw [gammaOneNaiveOfPoint, Equiv.apply_symm_apply, zmodMonoidHomEquiv_symm_apply_ofAdd_one]

private theorem gammaOneNaive_ext {B : Scheme.{u}} {N : ℕ} [NeZero N] {X : EllObj B}
    {α β : (ModuliProblem.gammaOneNaive B N).obj (op X)}
    (h : (ModuliProblem.naiveLevelEquiv X α).1 (.ofAdd 1) =
      (ModuliProblem.naiveLevelEquiv X β).1 (.ofAdd 1)) : α = β := by
  apply (ModuliProblem.naiveLevelEquiv X).injective
  apply Subtype.ext
  apply (zmodMonoidHomEquiv N _).injective
  apply Subtype.ext
  simpa only [coe_zmodMonoidHomEquiv_apply] using h

private def gammaOneNaiveCrtEquiv (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (hcop : Nat.Coprime M q) (X : EllObj B) :
    (ModuliProblem.gammaOneNaive B q ⊗ ModuliProblem.gammaOneNaive B M).obj (op X) ≃
      (ModuliProblem.gammaOneNaive B (M * q)).obj (op X) where
  toFun p :=
    gammaOneNaiveOfPoint
      (isOfNaiveExactOrder_mul_of_coprime hcop
        (EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
          (ModuliProblem.naiveLevelEquiv X p.1).2)
        (EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
          (ModuliProblem.naiveLevelEquiv X p.2).2))
  invFun γ :=
    (gammaOneNaiveOfPoint
        (isOfNaiveExactOrder_pow_crtIdempotentRight hcop
          (EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
            (ModuliProblem.naiveLevelEquiv X γ).2)),
      gammaOneNaiveOfPoint
        (isOfNaiveExactOrder_pow_crtIdempotentLeft hcop
          (EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
            (ModuliProblem.naiveLevelEquiv X γ).2)))
  left_inv p := Prod.ext
    (gammaOneNaive_ext <| by
      rw [naiveLevelEquiv_gammaOneNaiveOfPoint, naiveLevelEquiv_gammaOneNaiveOfPoint]
      exact mul_pow_crtIdempotentRight hcop
        (EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
          (ModuliProblem.naiveLevelEquiv X p.1).2).pow_eq_one
        (EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
          (ModuliProblem.naiveLevelEquiv X p.2).2).pow_eq_one)
    (gammaOneNaive_ext <| by
      rw [naiveLevelEquiv_gammaOneNaiveOfPoint, naiveLevelEquiv_gammaOneNaiveOfPoint]
      exact mul_pow_crtIdempotentLeft hcop
        (EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
          (ModuliProblem.naiveLevelEquiv X p.1).2).pow_eq_one
        (EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
          (ModuliProblem.naiveLevelEquiv X p.2).2).pow_eq_one)
  right_inv γ := gammaOneNaive_ext <| by
    rw [naiveLevelEquiv_gammaOneNaiveOfPoint, naiveLevelEquiv_gammaOneNaiveOfPoint,
      naiveLevelEquiv_gammaOneNaiveOfPoint]
    exact pow_crtIdempotentRight_mul_pow_crtIdempotentLeft hcop
      (EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
        (ModuliProblem.naiveLevelEquiv X γ).2).pow_eq_one

private theorem naiveLevelEquiv_gammaOneNaiveCrtEquiv (B : Scheme.{u}) (M q : ℕ)
    [NeZero M] [NeZero q] (hcop : Nat.Coprime M q) (X : EllObj B)
    (p : (ModuliProblem.gammaOneNaive B q ⊗ ModuliProblem.gammaOneNaive B M).obj (op X)) :
    (ModuliProblem.naiveLevelEquiv X
      (gammaOneNaiveCrtEquiv B M q hcop X p)).1 (.ofAdd 1) =
      (ModuliProblem.naiveLevelEquiv X p.1).1 (.ofAdd 1) *
        (ModuliProblem.naiveLevelEquiv X p.2).1 (.ofAdd 1) :=
  naiveLevelEquiv_gammaOneNaiveOfPoint
    (isOfNaiveExactOrder_mul_of_coprime hcop
      (EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
        (ModuliProblem.naiveLevelEquiv X p.1).2)
      (EllipticCurveGeom.isFiberwiseInjective_iff_isOfNaiveExactOrder.mp
        (ModuliProblem.naiveLevelEquiv X p.2).2))

/-- **Chinese Remainder isomorphism of naive `[Γ₁]` moduli problems** over an arbitrary base
scheme `B`: `[Γ₁(q)]_naive ⊗ [Γ₁(M)]_naive ≅ [Γ₁(M * q)]_naive` whenever `Nat.Coprime M q`. -/
def gammaOneNaiveCrtIso (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (hcop : Nat.Coprime M q) :
    ModuliProblem.gammaOneNaive B q ⊗ ModuliProblem.gammaOneNaive B M ≅
      ModuliProblem.gammaOneNaive B (M * q) :=
  NatIso.ofComponents
    (fun X ↦ (gammaOneNaiveCrtEquiv B M q hcop X.unop).toIso)
    (fun {X Y} φ ↦ by
      ext p
      refine gammaOneNaive_ext ?_
      change (ModuliProblem.naiveLevelEquiv Y.unop
          (gammaOneNaiveCrtEquiv B M q hcop Y.unop
            ((ModuliProblem.gammaOneNaive B q ⊗ ModuliProblem.gammaOneNaive B M).map φ p))).1
              (.ofAdd 1) =
        (ModuliProblem.naiveLevelEquiv Y.unop
          ((ModuliProblem.gammaOneNaive B (M * q)).map φ
            (gammaOneNaiveCrtEquiv B M q hcop X.unop p))).1 (.ofAdd 1)
      rw [naiveLevelEquiv_gammaOneNaiveCrtEquiv, ← Quiver.Hom.op_unop φ,
        ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply,
        naiveLevelEquiv_gammaOneNaiveCrtEquiv, map_mul]
      change (ModuliProblem.naiveLevelEquiv Y.unop
            ((ModuliProblem.gammaOneNaive B q).map φ.unop.op p.1)).1 (.ofAdd 1) *
          (ModuliProblem.naiveLevelEquiv Y.unop
            ((ModuliProblem.gammaOneNaive B M).map φ.unop.op p.2)).1 (.ofAdd 1) = _
      rw [ModuliProblem.naiveLevelEquiv_map, ModuliProblem.naiveLevelEquiv_map,
        MonoidHom.comp_apply, MonoidHom.comp_apply])

theorem naiveLevelEquiv_gammaOneNaiveCrtIso_hom_app (B : Scheme.{u}) (M q : ℕ)
    [NeZero M] [NeZero q] (hcop : Nat.Coprime M q) (X : EllObj B)
    (p : (ModuliProblem.gammaOneNaive B q ⊗ ModuliProblem.gammaOneNaive B M).obj (op X)) :
    (ModuliProblem.naiveLevelEquiv X
      ((gammaOneNaiveCrtIso B M q hcop).hom.app (op X) p)).1 (.ofAdd 1) =
      (ModuliProblem.naiveLevelEquiv X p.1).1 (.ofAdd 1) *
        (ModuliProblem.naiveLevelEquiv X p.2).1 (.ofAdd 1) := by
  exact naiveLevelEquiv_gammaOneNaiveCrtEquiv B M q hcop X p

private def gammaOneCrtEquiv (B : Scheme.{u}) (M q : ℕ)
    (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) (X : EllObj B) :
    (ModuliProblem.gammaOne B q ⊗ ModuliProblem.gammaOne B M).obj (op X) ≃
      (ModuliProblem.gammaOne B (M * q)).obj (op X) where
  toFun p :=
    (ModuliProblem.gammaOneEquiv X).symm
      ⟨(ModuliProblem.gammaOneEquiv X p.1).1 * (ModuliProblem.gammaOneEquiv X p.2).1,
        (isOfNaiveExactOrder_mul_of_coprime hcop
          ((EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder
            fun _ ↦ X.structureMap.natCast_residueField_ne_zero (hqB _)).mp
            (ModuliProblem.gammaOneEquiv X p.1).2)
          ((EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder
            fun _ ↦ X.structureMap.natCast_residueField_ne_zero (hMB _)).mp
            (ModuliProblem.gammaOneEquiv X p.2).2)).isOfExactOrder
          fun _ ↦ X.structureMap.natCast_residueField_ne_zero
            (natCast_residueField_mul_ne_zero hMB hqB _)⟩
  invFun γ :=
    ((ModuliProblem.gammaOneEquiv X).symm
        ⟨(ModuliProblem.gammaOneEquiv X γ).1 ^ crtIdempotentRight M q hcop,
          (isOfNaiveExactOrder_pow_crtIdempotentRight hcop
            ((EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder
              fun _ ↦ X.structureMap.natCast_residueField_ne_zero
                (natCast_residueField_mul_ne_zero hMB hqB _)).mp
              (ModuliProblem.gammaOneEquiv X γ).2)).isOfExactOrder
            fun _ ↦ X.structureMap.natCast_residueField_ne_zero (hqB _)⟩,
      (ModuliProblem.gammaOneEquiv X).symm
        ⟨(ModuliProblem.gammaOneEquiv X γ).1 ^ crtIdempotentLeft M q hcop,
          (isOfNaiveExactOrder_pow_crtIdempotentLeft hcop
            ((EllipticCurveGeom.isOfExactOrder_iff_isOfNaiveExactOrder
              fun _ ↦ X.structureMap.natCast_residueField_ne_zero
                (natCast_residueField_mul_ne_zero hMB hqB _)).mp
              (ModuliProblem.gammaOneEquiv X γ).2)).isOfExactOrder
            fun _ ↦ X.structureMap.natCast_residueField_ne_zero (hMB _)⟩)
  left_inv p := Prod.ext
    ((ModuliProblem.gammaOneEquiv X).injective <| Subtype.ext <| by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact mul_pow_crtIdempotentRight hcop
        (ModuliProblem.gammaOneEquiv X p.1).2.pow_eq_one
        (ModuliProblem.gammaOneEquiv X p.2).2.pow_eq_one)
    ((ModuliProblem.gammaOneEquiv X).injective <| Subtype.ext <| by
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      exact mul_pow_crtIdempotentLeft hcop
        (ModuliProblem.gammaOneEquiv X p.1).2.pow_eq_one
        (ModuliProblem.gammaOneEquiv X p.2).2.pow_eq_one)
  right_inv γ := (ModuliProblem.gammaOneEquiv X).injective <| Subtype.ext <| by
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact pow_crtIdempotentRight_mul_pow_crtIdempotentLeft hcop
      (ModuliProblem.gammaOneEquiv X γ).2.pow_eq_one

/-- **Chinese Remainder isomorphism of Drinfeld `[Γ₁]` moduli problems** over any base `B` on
which coprime levels `M` and `q` are invertible:
`ModuliProblem.gammaOne B q ⊗ ModuliProblem.gammaOne B M ≅ ModuliProblem.gammaOne B (M * q)`. -/
def gammaOneCrtIso (B : Scheme.{u}) (M q : ℕ)
    (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    ModuliProblem.gammaOne B q ⊗ ModuliProblem.gammaOne B M ≅
      ModuliProblem.gammaOne B (M * q) :=
  NatIso.ofComponents
    (fun X ↦ (gammaOneCrtEquiv B M q hcop hMB hqB X.unop).toIso)
    (fun {X Y} φ ↦ by
      ext p
      apply (ModuliProblem.gammaOneEquiv _).injective
      apply Subtype.ext
      have h1 : (ModuliProblem.gammaOneEquiv Y.unop
          (gammaOneCrtEquiv B M q hcop hMB hqB Y.unop
            ((ModuliProblem.gammaOne B q ⊗ ModuliProblem.gammaOne B M).map φ p))).1 =
          (ModuliProblem.gammaOneEquiv Y.unop
            ((ModuliProblem.gammaOne B q).map φ p.1)).1 *
          (ModuliProblem.gammaOneEquiv Y.unop
            ((ModuliProblem.gammaOne B M).map φ p.2)).1 :=
        congrArg Subtype.val (Equiv.apply_symm_apply (ModuliProblem.gammaOneEquiv Y.unop) _)
      have h2 : (ModuliProblem.gammaOneEquiv X.unop
          (gammaOneCrtEquiv B M q hcop hMB hqB X.unop p)).1 =
          (ModuliProblem.gammaOneEquiv X.unop p.1).1 *
          (ModuliProblem.gammaOneEquiv X.unop p.2).1 :=
        congrArg Subtype.val (Equiv.apply_symm_apply (ModuliProblem.gammaOneEquiv X.unop) _)
      change (ModuliProblem.gammaOneEquiv Y.unop
          (gammaOneCrtEquiv B M q hcop hMB hqB Y.unop
            ((ModuliProblem.gammaOne B q ⊗ ModuliProblem.gammaOne B M).map φ p))).1 =
        (ModuliProblem.gammaOneEquiv Y.unop
          ((ModuliProblem.gammaOne B (M * q)).map φ
            (gammaOneCrtEquiv B M q hcop hMB hqB X.unop p))).1
      rw [h1, ← Quiver.Hom.op_unop φ, ModuliProblem.gammaOneEquiv_map,
        ModuliProblem.gammaOneEquiv_map, ModuliProblem.gammaOneEquiv_map, h2, map_mul])

theorem gammaOneEquiv_gammaOneCrtIso_hom_app (B : Scheme.{u}) (M q : ℕ)
    (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) (X : EllObj B)
    (p : (ModuliProblem.gammaOne B q ⊗ ModuliProblem.gammaOne B M).obj (op X)) :
    (ModuliProblem.gammaOneEquiv X ((gammaOneCrtIso B M q hcop hMB hqB).hom.app (op X) p)).1 =
      (ModuliProblem.gammaOneEquiv X p.1).1 * (ModuliProblem.gammaOneEquiv X p.2).1 := by
  exact congrArg Subtype.val (Equiv.apply_symm_apply (ModuliProblem.gammaOneEquiv X) _)

theorem gammaOneEquiv_gammaOneCrtIso_inv_app_fst (B : Scheme.{u}) (M q : ℕ)
    (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) (X : EllObj B)
    (γ : (ModuliProblem.gammaOne B (M * q)).obj (op X)) :
    (ModuliProblem.gammaOneEquiv X
      ((gammaOneCrtIso B M q hcop hMB hqB).inv.app (op X) γ).1).1 =
      (ModuliProblem.gammaOneEquiv X γ).1 ^ crtIdempotentRight M q hcop := by
  exact congrArg Subtype.val (Equiv.apply_symm_apply (ModuliProblem.gammaOneEquiv X) _)

theorem gammaOneEquiv_gammaOneCrtIso_inv_app_snd (B : Scheme.{u}) (M q : ℕ)
    (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) (X : EllObj B)
    (γ : (ModuliProblem.gammaOne B (M * q)).obj (op X)) :
    (ModuliProblem.gammaOneEquiv X
      ((gammaOneCrtIso B M q hcop hMB hqB).inv.app (op X) γ).2).1 =
      (ModuliProblem.gammaOneEquiv X γ).1 ^ crtIdempotentLeft M q hcop := by
  exact congrArg Subtype.val (Equiv.apply_symm_apply (ModuliProblem.gammaOneEquiv X) _)

end ModuliProblemCrt

/-! ### Section 3: Simultaneous Moduli Curve `yOneSimTarget` and `Y₁(M; q) ≅ Y₁(M * q)` -/

section SimultaneousCurveIso

/-- The fine simultaneous moduli object in `Ell/B` obtained by base-changing `EllObj.yOne B M`
along the Drinfeld exact-order-`q` scheme `(ModuliProblem.gammaOneRelRepData B q).rep`. -/
abbrev yOneSimTarget (B : Scheme.{u}) (M q : ℕ) [NeZero M] : EllObj B :=
  (EllObj.yOne B M).baseChangeFunctor.obj
    ((ModuliProblem.gammaOneRelRepData B q).rep (EllObj.yOne B M))

/-- The forgetful morphism `yOneSimTarget B M q ⟶ EllObj.yOne B M` forgetting the order-`q`
point. -/
def yOneSimForget (B : Scheme.{u}) (M q : ℕ) [NeZero M] :
    yOneSimTarget B M q ⟶ EllObj.yOne B M :=
  (EllObj.yOne B M).baseChangeFunctorHom
    ((ModuliProblem.gammaOneRelRepData B q).rep (EllObj.yOne B M))

/-- The universal point `Q` of Drinfeld exact order `q` on `yOneSimTarget B M q`. -/
def yOneSimUniversalQ (B : Scheme.{u}) (M q : ℕ) [NeZero M] :
    𝟙_ (Over (yOneSimTarget B M q).base) ⟶ Over.mk (yOneSimTarget B M q).curve.structureMap :=
  (ModuliProblem.gammaOneEquiv (yOneSimTarget B M q)
    ((ModuliProblem.gammaOneRelRepData B q).universal (EllObj.yOne B M))).1

/-- The universal point `P` of order `M` on `yOneSimTarget B M q`, pulled back from
`EllObj.yOnePoint`. -/
def yOneSimUniversalP (B : Scheme.{u}) (M q : ℕ) [NeZero M] :
    𝟙_ (Over (yOneSimTarget B M q).base) ⟶ Over.mk (yOneSimTarget B M q).curve.structureMap :=
  EllipticCurveGeom.pointsPullback (yOneSimForget B M q).isPullback
    (yOneSimForget B M q).zero_total EllObj.yOnePoint

theorem isOfExactOrder_yOneSimUniversalQ (B : Scheme.{u}) (M q : ℕ) [NeZero M] :
    (yOneSimTarget B M q).curve.IsOfExactOrder (yOneSimUniversalQ B M q) q :=
  (ModuliProblem.gammaOneEquiv (yOneSimTarget B M q)
    ((ModuliProblem.gammaOneRelRepData B q).universal (EllObj.yOne B M))).2

theorem isOfNaiveExactOrder_yOneSimUniversalP (B : Scheme.{u}) (M q : ℕ) [NeZero M] :
    (yOneSimTarget B M q).curve.IsOfNaiveExactOrder (yOneSimUniversalP B M q) M :=
  EllObj.isOfNaiveExactOrder_yOnePoint.pointsPullback
    (yOneSimForget B M q).isPullback (yOneSimForget B M q).zero_total

theorem isOfExactOrder_yOneSimUniversalP (B : Scheme.{u}) (M q : ℕ) [NeZero M]
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0) :
    (yOneSimTarget B M q).curve.IsOfExactOrder (yOneSimUniversalP B M q) M :=
  (isOfNaiveExactOrder_yOneSimUniversalP B M q).isOfExactOrder fun _ ↦
    (yOneSimTarget B M q).structureMap.natCast_residueField_ne_zero (hMB _)

/-- Representability of `ModuliProblem.gammaOne B q ⊗ ModuliProblem.gammaOne B M` by
`yOneSimTarget B M q` when `4 ≤ M` and `M` is invertible on `B`. -/
def yOneSimTargetRepresentableBy (B : Scheme.{u}) (M q : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0) :
    (ModuliProblem.gammaOne B q ⊗ ModuliProblem.gammaOne B M).RepresentableBy
      (yOneSimTarget B M q) :=
  (ModuliProblem.gammaOneRelRepData B q).tensorRepresentableBy
    (ModuliProblem.gammaOneRepresentableBy (B := B) (N := M) (hN := hMB) h4)

private theorem pointsPullback_yOnePoint_eq {B : Scheme.{u}} {N : ℕ} [NeZero N] (h4 : 4 ≤ N)
    {X : EllObj B} (k : X ⟶ EllObj.yOne B N) :
    EllipticCurveGeom.pointsPullback k.isPullback k.zero_total EllObj.yOnePoint =
      EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι B N).isPullback
        (k ≫ EllObj.yOneι B N).zero_total (EllObj.universalTatePoint B) := by
  let R := ModuliProblem.gammaOneNaiveRepresentableBy (B := B) h4
  have h := congrArg (fun α ↦ (ModuliProblem.naiveLevelEquiv X α).1 (.ofAdd 1))
    (R.homEquiv_comp k (𝟙 _))
  rw [Category.comp_id, ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv h4 k,
    ModuliProblem.naiveLevelEquiv_map, MonoidHom.comp_apply,
    ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id h4] at h
  exact h.symm

theorem gammaOneEquiv_yOneSimTargetRepresentableBy_homEquiv_fst {B : Scheme.{u}} {M q : ℕ}
    [NeZero M] (h4 : 4 ≤ M) (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    {X : EllObj B} (f : X ⟶ yOneSimTarget B M q) :
    (ModuliProblem.gammaOneEquiv X
      ((yOneSimTargetRepresentableBy B M q h4 hMB).homEquiv f).1).1 =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total (yOneSimUniversalQ B M q) := by
  rw [yOneSimTargetRepresentableBy, ModuliProblem.RelRepData.tensorRepresentableBy_homEquiv]
  exact ModuliProblem.gammaOneEquiv_map f _

theorem gammaOneEquiv_yOneSimTargetRepresentableBy_homEquiv_snd {B : Scheme.{u}} {M q : ℕ}
    [NeZero M] (h4 : 4 ≤ M) (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    {X : EllObj B} (f : X ⟶ yOneSimTarget B M q) :
    (ModuliProblem.gammaOneEquiv X
      ((yOneSimTargetRepresentableBy B M q h4 hMB).homEquiv f).2).1 =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total (yOneSimUniversalP B M q) := by
  rw [yOneSimTargetRepresentableBy, ModuliProblem.RelRepData.tensorRepresentableBy_homEquiv,
    ModuliProblem.gammaOneEquiv_gammaOneRepresentableBy_homEquiv h4,
    ← pointsPullback_yOnePoint_eq h4]
  exact EllipticCurveGeom.pointsPullback_comp (yOneSimForget B M q).isPullback
    (yOneSimForget B M q).zero_total f.isPullback f.zero_total EllObj.yOnePoint

/-- **Chinese Remainder isomorphism of fine moduli objects `Y₁(M; q) ≅ Y₁(M * q)`** in `Ell/B`,
for `4 ≤ M`, `Nat.Coprime M q`, and both `M` and `q` invertible on `B`. -/
def yOneSimEllIsoYOneProd (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    yOneSimTarget B M q ≅ EllObj.yOne B (M * q) :=
  ((yOneSimTargetRepresentableBy B M q h4 hMB).ofIso
      (gammaOneCrtIso B M q hcop hMB hqB)).uniqueUpToIso
    (ModuliProblem.gammaOneRepresentableBy (B := B) (N := M * q)
      (hN := natCast_residueField_mul_ne_zero hMB hqB)
      (h4.trans (Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero (NeZero.ne q)))))

/-- The induced isomorphism of underlying `B`-schemes
`(yOneSimTarget B M q).base ≅ (EllObj.yOne B (M * q)).base`. -/
def yOneSimBaseIsoYOneProd (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    (yOneSimTarget B M q).base ≅ (EllObj.yOne B (M * q)).base :=
  (Over.forget B).mapIso ((EllObj.forget B).mapIso
    (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB))

@[simp]
theorem yOneSimBaseIsoYOneProd_hom (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    (yOneSimBaseIsoYOneProd B M q h4 hcop hMB hqB).hom =
      (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).hom.base :=
  (rfl)

@[simp]
theorem yOneSimBaseIsoYOneProd_inv (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    (yOneSimBaseIsoYOneProd B M q h4 hcop hMB hqB).inv =
      (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).inv.base :=
  (rfl)

/-- Under `(yOneSimEllIsoYOneProd B M q ...).hom`, the universal `(M * q)`-torsion point pulls
back to `Q * P`. -/
theorem pointsPullback_yOneSimEllIsoYOneProd_hom_yOnePoint (B : Scheme.{u}) (M q : ℕ)
    [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    EllipticCurveGeom.pointsPullback
        (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).hom.isPullback
        (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).hom.zero_total
        (EllObj.yOnePoint (B := B) (N := M * q)) =
      yOneSimUniversalQ B M q * yOneSimUniversalP B M q := by
  have h4Mq : 4 ≤ M * q :=
    h4.trans (Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero (NeZero.ne q)))
  let R₁ := (yOneSimTargetRepresentableBy B M q h4 hMB).ofIso
    (gammaOneCrtIso B M q hcop hMB hqB)
  let R₂ := ModuliProblem.gammaOneRepresentableBy (B := B) (N := M * q)
    (hN := natCast_residueField_mul_ne_zero hMB hqB) h4Mq
  have h := congrArg (fun α ↦ (ModuliProblem.gammaOneEquiv (yOneSimTarget B M q) α).1)
    (R₁.homEquiv_uniqueUpToIso_hom R₂)
  rw [ModuliProblem.gammaOneEquiv_gammaOneRepresentableBy_homEquiv h4Mq,
    ← pointsPullback_yOnePoint_eq h4Mq] at h
  rw [show (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).hom = (R₁.uniqueUpToIso R₂).hom from rfl,
    h, TauCeti.homEquiv_ofIso, gammaOneEquiv_gammaOneCrtIso_hom_app,
    gammaOneEquiv_yOneSimTargetRepresentableBy_homEquiv_fst,
    gammaOneEquiv_yOneSimTargetRepresentableBy_homEquiv_snd]
  simp [EllipticCurveGeom.pointsPullback_id]

private theorem pointsPullback_yOneSimEllIsoYOneProd_inv_mul (B : Scheme.{u}) (M q : ℕ)
    [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    EllipticCurveGeom.pointsPullback
        (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).inv.isPullback
        (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).inv.zero_total
        (yOneSimUniversalQ B M q * yOneSimUniversalP B M q) =
      EllObj.yOnePoint (B := B) (N := M * q) := by
  let e := yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB
  rw [← pointsPullback_yOneSimEllIsoYOneProd_hom_yOnePoint B M q h4 hcop hMB hqB,
    ← EllipticCurveGeom.pointsPullback_comp]
  have hid : e.inv ≫ e.hom = 𝟙 (EllObj.yOne B (M * q)) := e.inv_hom_id
  have hpt : EllipticCurveGeom.pointsPullback (e.inv ≫ e.hom).isPullback
      (e.inv ≫ e.hom).zero_total (EllObj.yOnePoint (B := B) (N := M * q)) =
      EllObj.yOnePoint (B := B) (N := M * q) := by
    rw [hid, EllipticCurveGeom.pointsPullback_id]
  exact hpt

/-- Under `(yOneSimEllIsoYOneProd B M q ...).inv`, the universal `q`-torsion point pulls back to
`EllObj.yOnePoint ^ crtIdempotentRight M q hcop`. -/
theorem pointsPullback_yOneSimEllIsoYOneProd_inv_universalQ (B : Scheme.{u}) (M q : ℕ)
    [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    EllipticCurveGeom.pointsPullback
        (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).inv.isPullback
        (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).inv.zero_total
        (yOneSimUniversalQ B M q) =
      (EllObj.yOnePoint (B := B) (N := M * q)) ^ crtIdempotentRight M q hcop := by
  let e := yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB
  rw [← pointsPullback_yOneSimEllIsoYOneProd_inv_mul B M q h4 hcop hMB hqB, map_mul]
  exact (mul_pow_crtIdempotentRight hcop
    ((isOfExactOrder_yOneSimUniversalQ B M q).pointsPullback e.inv.isPullback
      e.inv.zero_total).pow_eq_one
    ((isOfNaiveExactOrder_yOneSimUniversalP B M q).pointsPullback e.inv.isPullback
      e.inv.zero_total).pow_eq_one).symm

/-- Under `(yOneSimEllIsoYOneProd B M q ...).inv`, the universal `M`-torsion point pulls back to
`EllObj.yOnePoint ^ crtIdempotentLeft M q hcop`. -/
theorem pointsPullback_yOneSimEllIsoYOneProd_inv_universalP (B : Scheme.{u}) (M q : ℕ)
    [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    EllipticCurveGeom.pointsPullback
        (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).inv.isPullback
        (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).inv.zero_total
        (yOneSimUniversalP B M q) =
      (EllObj.yOnePoint (B := B) (N := M * q)) ^ crtIdempotentLeft M q hcop := by
  let e := yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB
  rw [← pointsPullback_yOneSimEllIsoYOneProd_inv_mul B M q h4 hcop hMB hqB, map_mul]
  exact (mul_pow_crtIdempotentLeft hcop
    ((isOfExactOrder_yOneSimUniversalQ B M q).pointsPullback e.inv.isPullback
      e.inv.zero_total).pow_eq_one
    ((isOfNaiveExactOrder_yOneSimUniversalP B M q).pointsPullback e.inv.isPullback
      e.inv.zero_total).pow_eq_one).symm

/-- `yOneSimTarget B M q` is affine over `B` when `4 ≤ M`, `Nat.Coprime M q`, and `M, q` are
invertible on `B`. -/
theorem isAffineHom_yOneSimTarget_structureMap (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    IsAffineHom (yOneSimTarget B M q).structureMap := by
  have _ : IsAffineHom (EllObj.yOne B (M * q)).structureMap :=
    EllObj.isAffineHom_yOne_structureMap B (M * q) (natCast_residueField_mul_ne_zero hMB hqB)
  rw [← (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).hom.base_structureMap]
  infer_instance

/-- `yOneSimTarget B M q` is affine when `B` is affine, `4 ≤ M`, `Nat.Coprime M q`, and `M, q`
are invertible on `B`. -/
theorem isAffine_yOneSimTarget_base (B : Scheme.{u}) [IsAffine B] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    IsAffine (yOneSimTarget B M q).base :=
  have _ := isAffineHom_yOneSimTarget_structureMap B M q h4 hcop hMB hqB
  isAffine_of_isAffineHom (yOneSimTarget B M q).structureMap

/-- `yOneSimTarget B M q` is smooth over `B` when `4 ≤ M`, `Nat.Coprime M q`, and `M, q` are
invertible on `B`. -/
theorem smooth_yOneSimTarget_structureMap (B : Scheme.{u}) (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    Smooth (yOneSimTarget B M q).structureMap := by
  have _ : Smooth (EllObj.yOne B (M * q)).structureMap :=
    EllObj.smooth_yOne_structureMap B (M * q)
      (natCast_residueField_mul_ne_zero hMB hqB)
      (h4.trans (Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero (NeZero.ne q))))
  rw [← (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).hom.base_structureMap]
  infer_instance

end SimultaneousCurveIso

/-! ### Section 4: Base-Change Naturality Along Any Scheme Morphism `B' ⟶ B` -/

section BaseChangeNaturality

/-- The forgetful functor `Ell/B' ⥤ Ell/B` induced by postcomposing the base structure morphism
with `f : B' ⟶ B`. -/
abbrev forgetBaseFunctor {B B' : Scheme.{u}} (f : B' ⟶ B) : EllObj B' ⥤ EllObj B where
  obj X := ⟨X.base, X.structureMap ≫ f, X.curve⟩
  map k :=
    { base := k.base
      base_structureMap := by simp [reassoc_of% k.base_structureMap]
      total := k.total
      isPullback := k.isPullback
      zero_total := k.zero_total }
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Canonical base-change morphism `(forgetBaseFunctor f).obj (EllObj.yOne B' N) ⟶ EllObj.yOne B N`
for any morphism `f : B' ⟶ B` and `4 ≤ N`. -/
def yOneBaseChangeHom {B B' : Scheme.{u}} (f : B' ⟶ B) (N : ℕ) [NeZero N] (h4 : 4 ≤ N) :
    (forgetBaseFunctor f).obj (EllObj.yOne B' N) ⟶ EllObj.yOne B N :=
  (EllObj.existsUnique_hom_yOne (B := B) (N := N)
    (X := (forgetBaseFunctor f).obj (EllObj.yOne B' N)) h4
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := B') (N := N))).choose

/-- Under `yOneBaseChangeHom f N h4`, the universal `N`-torsion point on `Y₁(N)_B` pulls back to
the universal `N`-torsion point on `Y₁(N)_{B'}`. -/
theorem pointsPullback_yOneBaseChangeHom_yOnePoint {B B' : Scheme.{u}} (f : B' ⟶ B) (N : ℕ)
    [NeZero N] (h4 : 4 ≤ N) :
    EllipticCurveGeom.pointsPullback
        (yOneBaseChangeHom f N h4).isPullback (yOneBaseChangeHom f N h4).zero_total
        (EllObj.yOnePoint (B := B) (N := N)) =
      EllObj.yOnePoint (B := B') (N := N) := by
  rw [pointsPullback_yOnePoint_eq h4]
  exact (EllObj.existsUnique_hom_yOne (B := B) (N := N)
    (X := (forgetBaseFunctor f).obj (EllObj.yOne B' N)) h4
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := B') (N := N))).choose_spec.1

/-- Canonical base-change morphism
`(forgetBaseFunctor f).obj (yOneSimTarget B' M q) ⟶ yOneSimTarget B M q` for `4 ≤ M` with `M`
invertible on `B`. -/
def yOneSimBaseChangeHom {B B' : Scheme.{u}} (f : B' ⟶ B) (M q : ℕ) [NeZero M] (h4 : 4 ≤ M)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0) :
    (forgetBaseFunctor f).obj (yOneSimTarget B' M q) ⟶ yOneSimTarget B M q :=
  (yOneSimTargetRepresentableBy B M q h4 hMB).homEquiv.symm
    ((ModuliProblem.gammaOneEquiv ((forgetBaseFunctor f).obj (yOneSimTarget B' M q))).symm
        ⟨yOneSimUniversalQ B' M q, isOfExactOrder_yOneSimUniversalQ B' M q⟩,
      (ModuliProblem.gammaOneEquiv ((forgetBaseFunctor f).obj (yOneSimTarget B' M q))).symm
        ⟨yOneSimUniversalP B' M q,
          isOfExactOrder_yOneSimUniversalP B' M q
            (fun b' ↦ f.natCast_residueField_ne_zero (hMB (f b')))⟩)

/-- Under `yOneSimBaseChangeHom`, the universal `q`-torsion point pulls back to
`yOneSimUniversalQ B' M q`. -/
theorem pointsPullback_yOneSimBaseChangeHom_universalQ {B B' : Scheme.{u}} (f : B' ⟶ B)
    (M q : ℕ) [NeZero M] (h4 : 4 ≤ M) (hMB : ∀ b : B, (M : B.residueField b) ≠ 0) :
    EllipticCurveGeom.pointsPullback
        (yOneSimBaseChangeHom f M q h4 hMB).isPullback
        (yOneSimBaseChangeHom f M q h4 hMB).zero_total
        (yOneSimUniversalQ B M q) =
      yOneSimUniversalQ B' M q := by
  rw [← gammaOneEquiv_yOneSimTargetRepresentableBy_homEquiv_fst h4 hMB]
  have h := (yOneSimTargetRepresentableBy B M q h4 hMB).homEquiv.apply_symm_apply
    ((ModuliProblem.gammaOneEquiv ((forgetBaseFunctor f).obj (yOneSimTarget B' M q))).symm
        ⟨yOneSimUniversalQ B' M q, isOfExactOrder_yOneSimUniversalQ B' M q⟩,
      (ModuliProblem.gammaOneEquiv ((forgetBaseFunctor f).obj (yOneSimTarget B' M q))).symm
        ⟨yOneSimUniversalP B' M q,
          isOfExactOrder_yOneSimUniversalP B' M q
            (fun b' ↦ f.natCast_residueField_ne_zero (hMB (f b')))⟩)
  change (ModuliProblem.gammaOneEquiv ((forgetBaseFunctor f).obj (yOneSimTarget B' M q))
    ((yOneSimTargetRepresentableBy B M q h4 hMB).homEquiv
      (yOneSimBaseChangeHom f M q h4 hMB)).1).1 = _
  rw [show (yOneSimTargetRepresentableBy B M q h4 hMB).homEquiv
      (yOneSimBaseChangeHom f M q h4 hMB) = _ from h, Equiv.apply_symm_apply]

/-- Under `yOneSimBaseChangeHom`, the universal `M`-torsion point pulls back to
`yOneSimUniversalP B' M q`. -/
theorem pointsPullback_yOneSimBaseChangeHom_universalP {B B' : Scheme.{u}} (f : B' ⟶ B)
    (M q : ℕ) [NeZero M] (h4 : 4 ≤ M) (hMB : ∀ b : B, (M : B.residueField b) ≠ 0) :
    EllipticCurveGeom.pointsPullback
        (yOneSimBaseChangeHom f M q h4 hMB).isPullback
        (yOneSimBaseChangeHom f M q h4 hMB).zero_total
        (yOneSimUniversalP B M q) =
      yOneSimUniversalP B' M q := by
  rw [← gammaOneEquiv_yOneSimTargetRepresentableBy_homEquiv_snd h4 hMB]
  have h := (yOneSimTargetRepresentableBy B M q h4 hMB).homEquiv.apply_symm_apply
    ((ModuliProblem.gammaOneEquiv ((forgetBaseFunctor f).obj (yOneSimTarget B' M q))).symm
        ⟨yOneSimUniversalQ B' M q, isOfExactOrder_yOneSimUniversalQ B' M q⟩,
      (ModuliProblem.gammaOneEquiv ((forgetBaseFunctor f).obj (yOneSimTarget B' M q))).symm
        ⟨yOneSimUniversalP B' M q,
          isOfExactOrder_yOneSimUniversalP B' M q
            (fun b' ↦ f.natCast_residueField_ne_zero (hMB (f b')))⟩)
  change (ModuliProblem.gammaOneEquiv ((forgetBaseFunctor f).obj (yOneSimTarget B' M q))
    ((yOneSimTargetRepresentableBy B M q h4 hMB).homEquiv
      (yOneSimBaseChangeHom f M q h4 hMB)).2).1 = _
  rw [show (yOneSimTargetRepresentableBy B M q h4 hMB).homEquiv
      (yOneSimBaseChangeHom f M q h4 hMB) = _ from h, Equiv.apply_symm_apply]

/-- **Base-change naturality of `yOneSimEllIsoYOneProd` along any scheme morphism `f : B' ⟶ B`.**
-/
theorem yOneSimEllIsoYOneProd_naturality {B B' : Scheme.{u}} (f : B' ⟶ B)
    (M q : ℕ) [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    (forgetBaseFunctor f).map
        (yOneSimEllIsoYOneProd B' M q h4 hcop
          (fun b' ↦ f.natCast_residueField_ne_zero (hMB (f b')))
          (fun b' ↦ f.natCast_residueField_ne_zero (hqB (f b')))).hom ≫
        yOneBaseChangeHom f (M * q)
          (h4.trans (Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero (NeZero.ne q)))) =
      yOneSimBaseChangeHom f M q h4 hMB ≫
        (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).hom := by
  have h4Mq : 4 ≤ M * q :=
    h4.trans (Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero (NeZero.ne q)))
  have hMB' : ∀ b' : B', (M : B'.residueField b') ≠ 0 :=
    fun b' ↦ f.natCast_residueField_ne_zero (hMB (f b'))
  have hqB' : ∀ b' : B', (q : B'.residueField b') ≠ 0 :=
    fun b' ↦ f.natCast_residueField_ne_zero (hqB (f b'))
  let R := ModuliProblem.gammaOneRepresentableBy (B := B) (N := M * q)
    (hN := natCast_residueField_mul_ne_zero hMB hqB) h4Mq
  apply R.homEquiv.injective
  apply (ModuliProblem.gammaOneEquiv _).injective
  apply Subtype.ext
  rw [ModuliProblem.gammaOneEquiv_gammaOneRepresentableBy_homEquiv h4Mq,
    ModuliProblem.gammaOneEquiv_gammaOneRepresentableBy_homEquiv h4Mq,
    ← pointsPullback_yOnePoint_eq h4Mq, ← pointsPullback_yOnePoint_eq h4Mq]
  rw [EllipticCurveGeom.pointsPullback_comp
      (yOneBaseChangeHom f (M * q) h4Mq).isPullback
      (yOneBaseChangeHom f (M * q) h4Mq).zero_total
      ((forgetBaseFunctor f).map (yOneSimEllIsoYOneProd B' M q h4 hcop hMB' hqB').hom).isPullback
      ((forgetBaseFunctor f).map (yOneSimEllIsoYOneProd B' M q h4 hcop hMB' hqB').hom).zero_total,
    pointsPullback_yOneBaseChangeHom_yOnePoint,
    EllipticCurveGeom.pointsPullback_comp
      (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).hom.isPullback
      (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).hom.zero_total
      (yOneSimBaseChangeHom f M q h4 hMB).isPullback
      (yOneSimBaseChangeHom f M q h4 hMB).zero_total,
    pointsPullback_yOneSimEllIsoYOneProd_hom_yOnePoint B M q h4 hcop hMB hqB,
    map_mul, pointsPullback_yOneSimBaseChangeHom_universalQ,
    pointsPullback_yOneSimBaseChangeHom_universalP]
  exact pointsPullback_yOneSimEllIsoYOneProd_hom_yOnePoint B' M q h4 hcop hMB' hqB'

/-- **Base-change naturality of `(yOneSimEllIsoYOneProd ...).inv` along any `f : B' ⟶ B`.** -/
theorem yOneSimEllIsoYOneProd_inv_naturality {B B' : Scheme.{u}} (f : B' ⟶ B)
    (M q : ℕ) [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    (forgetBaseFunctor f).map
        (yOneSimEllIsoYOneProd B' M q h4 hcop
          (fun b' ↦ f.natCast_residueField_ne_zero (hMB (f b')))
          (fun b' ↦ f.natCast_residueField_ne_zero (hqB (f b')))).inv ≫
        yOneSimBaseChangeHom f M q h4 hMB =
      yOneBaseChangeHom f (M * q)
          (h4.trans (Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero (NeZero.ne q)))) ≫
        (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).inv := by
  let e' := (forgetBaseFunctor f).mapIso
    (yOneSimEllIsoYOneProd B' M q h4 hcop
      (fun b' ↦ f.natCast_residueField_ne_zero (hMB (f b')))
      (fun b' ↦ f.natCast_residueField_ne_zero (hqB (f b'))))
  let e := yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB
  change e'.inv ≫ yOneSimBaseChangeHom f M q h4 hMB =
    yOneBaseChangeHom f (M * q)
      (h4.trans (Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero (NeZero.ne q)))) ≫ e.inv
  rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
  exact (yOneSimEllIsoYOneProd_naturality f M q h4 hcop hMB hqB).symm

/-- **Base-change pullback square for `Y₁(N)`** along any scheme morphism `f : B' ⟶ B` for
`4 ≤ N`. -/
theorem isPullback_yOne_baseChange {B B' : Scheme.{u}} (f : B' ⟶ B) (N : ℕ) [NeZero N]
    (h4 : 4 ≤ N) :
    IsPullback (yOneBaseChangeHom f N h4).base (EllObj.yOne B' N).structureMap
      (EllObj.yOne B N).structureMap f := by
  refine ⟨⟨(yOneBaseChangeHom f N h4).base_structureMap⟩,
    ⟨PullbackCone.isLimitAux' _ fun s ↦ ?_⟩⟩
  let g : s.pt ⟶ (EllObj.yOne B N).base := s.fst
  let h : s.pt ⟶ B' := s.snd
  have hcomm : g ≫ (EllObj.yOne B N).structureMap = h ≫ f := s.condition
  let gObj := (EllObj.yOne B N).baseChangeFunctor.obj (Over.mk g)
  let gHom : gObj ⟶ EllObj.yOne B N := (EllObj.yOne B N).baseChangeFunctorHom (Over.mk g)
  have hgHom_base : gHom.base = g := EllObj.baseChangeFunctorHom_base _
  let Y : EllObj B' := ⟨s.pt, h, gObj.curve⟩
  let gHomY : (forgetBaseFunctor f).obj Y ⟶ EllObj.yOne B N :=
    { base := gHom.base
      base_structureMap := by
        change gHom.base ≫ (EllObj.yOne B N).structureMap = h ≫ f
        rw [hgHom_base]
        exact hcomm
      total := gHom.total
      isPullback := gHom.isPullback
      zero_total := gHom.zero_total }
  let P_Y : 𝟙_ (Over Y.base) ⟶ Over.mk Y.curve.structureMap :=
    EllipticCurveGeom.pointsPullback gHomY.isPullback gHomY.zero_total
      (EllObj.yOnePoint (B := B) (N := N))
  have hP_Y : Y.curve.IsOfNaiveExactOrder P_Y N :=
    (EllObj.isOfNaiveExactOrder_yOnePoint (B := B) (N := N)).pointsPullback
      gHomY.isPullback gHomY.zero_total
  let hEx := EllObj.existsUnique_hom_yOne (B := B') (N := N) (X := Y) h4 hP_Y
  let k : Y ⟶ EllObj.yOne B' N := hEx.choose
  have hk : EllipticCurveGeom.pointsPullback (k ≫ EllObj.yOneι B' N).isPullback
      (k ≫ EllObj.yOneι B' N).zero_total (EllObj.universalTatePoint B') = P_Y :=
    hEx.choose_spec.1
  have hk_uniq := hEx.choose_spec.2
  have hk_comp : (forgetBaseFunctor f).map k ≫ yOneBaseChangeHom f N h4 = gHomY := by
    refine (EllObj.existsUnique_hom_yOne (B := B) (N := N)
      (X := (forgetBaseFunctor f).obj Y) h4 hP_Y).unique ?_ ?_
    · rw [← pointsPullback_yOnePoint_eq h4,
        EllipticCurveGeom.pointsPullback_comp (yOneBaseChangeHom f N h4).isPullback
          (yOneBaseChangeHom f N h4).zero_total
          ((forgetBaseFunctor f).map k).isPullback ((forgetBaseFunctor f).map k).zero_total,
        pointsPullback_yOneBaseChangeHom_yOnePoint]
      exact (pointsPullback_yOnePoint_eq h4 k).trans hk
    · exact (pointsPullback_yOnePoint_eq h4 gHomY).symm
  refine ⟨k.base, ?_, k.base_structureMap, fun {m} hm₁ hm₂ ↦ ?_⟩
  · have hbase : k.base ≫ (yOneBaseChangeHom f N h4).base = g := by
      simpa [gHomY, hgHom_base] using congrArg EllObj.Hom.base hk_comp
    exact hbase
  · let mB : (forgetBaseFunctor f).obj Y ⟶ (forgetBaseFunctor f).obj (EllObj.yOne B' N) :=
      EllObj.Hom.lift (yOneBaseChangeHom f N h4) gHomY m (hm₁.trans hgHom_base.symm)
    let m' : Y ⟶ EllObj.yOne B' N :=
      { base := mB.base
        base_structureMap := by
          change mB.base ≫ (EllObj.yOne B' N).structureMap = h
          rw [EllObj.Hom.lift_base]
          simpa [h] using hm₂
        total := mB.total
        isPullback := mB.isPullback
        zero_total := mB.zero_total }
    have hm'_eq : m' = k := hk_uniq m' <| by
      dsimp only
      rw [← pointsPullback_yOnePoint_eq h4]
      have hlift : mB ≫ yOneBaseChangeHom f N h4 = gHomY := EllObj.Hom.lift_comp _ _ _ _
      have h1 := congrArg (fun u : (forgetBaseFunctor f).obj Y ⟶ EllObj.yOne B N ↦
        EllipticCurveGeom.pointsPullback u.isPullback u.zero_total
          (EllObj.yOnePoint (B := B) (N := N))) hlift
      rw [EllipticCurveGeom.pointsPullback_comp (yOneBaseChangeHom f N h4).isPullback
          (yOneBaseChangeHom f N h4).zero_total mB.isPullback mB.zero_total,
        pointsPullback_yOneBaseChangeHom_yOnePoint] at h1
      exact h1
    have hmb : m'.base = m := EllObj.Hom.lift_base _ _ _ _
    exact hmb.symm.trans (congrArg EllObj.Hom.base hm'_eq)

/-- **Base-change pullback square for `yOneSimTarget B M q`** along any scheme morphism
`f : B' ⟶ B`, for `4 ≤ M`, `Nat.Coprime M q`, and `M, q` invertible on `B`. -/
theorem isPullback_yOneSimTarget_baseChange {B B' : Scheme.{u}} (f : B' ⟶ B)
    (M q : ℕ) [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMB : ∀ b : B, (M : B.residueField b) ≠ 0)
    (hqB : ∀ b : B, (q : B.residueField b) ≠ 0) :
    IsPullback (yOneSimBaseChangeHom f M q h4 hMB).base
      (yOneSimTarget B' M q).structureMap (yOneSimTarget B M q).structureMap f := by
  have hMB' : ∀ b' : B', (M : B'.residueField b') ≠ 0 :=
    fun b' ↦ f.natCast_residueField_ne_zero (hMB (f b'))
  have hqB' : ∀ b' : B', (q : B'.residueField b') ≠ 0 :=
    fun b' ↦ f.natCast_residueField_ne_zero (hqB (f b'))
  refine (isPullback_yOne_baseChange f (M * q)
      (h4.trans (Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero (NeZero.ne q))))).of_iso
    (yOneSimBaseIsoYOneProd B' M q h4 hcop hMB' hqB').symm
    (yOneSimBaseIsoYOneProd B M q h4 hcop hMB hqB).symm
    (Iso.refl B') (Iso.refl B) ?_ ?_ ?_ ?_
  · simpa using (congrArg EllObj.Hom.base
      (yOneSimEllIsoYOneProd_inv_naturality f M q h4 hcop hMB hqB)).symm
  · exact (Category.comp_id _).trans
      (yOneSimEllIsoYOneProd B' M q h4 hcop hMB' hqB').inv.base_structureMap.symm
  · exact (Category.comp_id _).trans
      (yOneSimEllIsoYOneProd B M q h4 hcop hMB hqB).inv.base_structureMap.symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end BaseChangeNaturality

/-! ### Section 5: Coordinate-Ring Isomorphism and Function-Field Transport -/

section CoordinateRingAndFunctionField

/-- If `(M : R)` is a unit in a commutative ring `R`, then `M` is nonzero in every residue field
of `Spec (.of R)`. -/
theorem natCast_residueField_spec_ne_zero_of_isUnit {R : Type u} [CommRing R] {M : ℕ}
    (hM : IsUnit (M : R)) (b : Spec (.of R)) :
    (M : (Spec (.of R)).residueField b) ≠ 0 := by
  let ψ : R →+* (Spec (.of R)).residueField b :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ (Spec (.of R)).presheaf.germ ⊤ b trivial ≫
      (Spec (.of R)).residue b).hom
  simpa only [map_natCast] using (hM.map ψ).ne_zero

/-- The canonical `R`-algebra structure on global sections `Γ(X, ⊤)` of a scheme over
`Spec (.of R)`. -/
@[expose, instance_reducible]
def algebraOfSpec {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (.of R)) :
    Algebra R Γ(X, ⊤) :=
  ((Scheme.ΓSpecIso (.of R)).inv ≫ f.appTop).hom.toAlgebra

/-- Canonical `R`-algebra structure on `Γ((EllObj.yOne (Spec (.of R)) N).base, ⊤)`. -/
scoped instance instAlgebraYOneCoordRing (R : Type u) [CommRing R] (N : ℕ) [NeZero N] :
    Algebra R Γ((EllObj.yOne (Spec (.of R)) N).base, ⊤) :=
  algebraOfSpec (EllObj.yOne (Spec (.of R)) N).structureMap

/-- Canonical `R`-algebra structure on `Γ((yOneSimTarget (Spec (.of R)) M q).base, ⊤)`. -/
instance instAlgebraYOneSimTargetCoordRing (R : Type u) [CommRing R] (M q : ℕ) [NeZero M] :
    Algebra R Γ((yOneSimTarget (Spec (.of R)) M q).base, ⊤) :=
  algebraOfSpec (yOneSimTarget (Spec (.of R)) M q).structureMap

/-- Any isomorphism `e : X ≅ Y` in `Ell/(Spec R)` induces an `R`-algebra isomorphism
`Γ(X.base, ⊤) ≃ₐ[R] Γ(Y.base, ⊤)` via `e.inv.base.appTop`. -/
def coordRingEquivOfEllIso {R : Type u} [CommRing R] {X Y : EllObj (Spec (.of R))}
    [Algebra R Γ(X.base, ⊤)] [Algebra R Γ(Y.base, ⊤)]
    (hX : algebraMap R Γ(X.base, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ X.structureMap.appTop).hom)
    (hY : algebraMap R Γ(Y.base, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ Y.structureMap.appTop).hom)
    (e : X ≅ Y) : Γ(X.base, ⊤) ≃ₐ[R] Γ(Y.base, ⊤) where
  toFun := e.inv.base.appTop
  invFun := e.hom.base.appTop
  left_inv x := by
    change (e.inv.base.appTop ≫ e.hom.base.appTop) x = x
    rw [← Scheme.Hom.comp_appTop, ← EllObj.comp_base, e.hom_inv_id, EllObj.id_base,
      Scheme.Hom.id_appTop]
    rfl
  right_inv y := by
    change (e.hom.base.appTop ≫ e.inv.base.appTop) y = y
    rw [← Scheme.Hom.comp_appTop, ← EllObj.comp_base, e.inv_hom_id, EllObj.id_base,
      Scheme.Hom.id_appTop]
    rfl
  map_mul' := map_mul e.inv.base.appTop.hom
  map_add' := map_add e.inv.base.appTop.hom
  commutes' r := by
    rw [hX, hY]
    change ((Scheme.ΓSpecIso (.of R)).inv ≫ X.structureMap.appTop ≫ e.inv.base.appTop) r =
      ((Scheme.ΓSpecIso (.of R)).inv ≫ Y.structureMap.appTop) r
    rw [← Scheme.Hom.comp_appTop, e.inv.base_structureMap]

@[simp]
theorem coordRingEquivOfEllIso_apply {R : Type u} [CommRing R] {X Y : EllObj (Spec (.of R))}
    [Algebra R Γ(X.base, ⊤)] [Algebra R Γ(Y.base, ⊤)]
    (hX : algebraMap R Γ(X.base, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ X.structureMap.appTop).hom)
    (hY : algebraMap R Γ(Y.base, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ Y.structureMap.appTop).hom)
    (e : X ≅ Y) (x : Γ(X.base, ⊤)) :
    coordRingEquivOfEllIso hX hY e x = e.inv.base.appTop x :=
  (rfl)

@[simp]
theorem coordRingEquivOfEllIso_symm_apply {R : Type u} [CommRing R] {X Y : EllObj (Spec (.of R))}
    [Algebra R Γ(X.base, ⊤)] [Algebra R Γ(Y.base, ⊤)]
    (hX : algebraMap R Γ(X.base, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ X.structureMap.appTop).hom)
    (hY : algebraMap R Γ(Y.base, ⊤) = ((Scheme.ΓSpecIso (.of R)).inv ≫ Y.structureMap.appTop).hom)
    (e : X ≅ Y) (y : Γ(Y.base, ⊤)) :
    (coordRingEquivOfEllIso hX hY e).symm y = e.hom.base.appTop y :=
  (rfl)

/-- **Chinese Remainder coordinate-ring isomorphism `Y₁(M; q)_R ≅ Y₁(M * q)_R`** over any
commutative ring `R` in which `M` and `q` are invertible (`4 ≤ M`, `Nat.Coprime M q`). -/
def yOneSimCoordRingEquivY1Prod (R : Type u) [CommRing R] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q) (hMR : IsUnit (M : R)) (hqR : IsUnit (q : R)) :
    Γ((yOneSimTarget (Spec (.of R)) M q).base, ⊤) ≃ₐ[R]
      Γ((EllObj.yOne (Spec (.of R)) (M * q)).base, ⊤) :=
  coordRingEquivOfEllIso rfl rfl
    (yOneSimEllIsoYOneProd (Spec (.of R)) M q h4 hcop
      (natCast_residueField_spec_ne_zero_of_isUnit hMR)
      (natCast_residueField_spec_ne_zero_of_isUnit hqR))

/-- Base-change ring homomorphism on global sections of `Y₁(N)` induced by `φ : R →+* S`. -/
def yOneBaseChangeCoordHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (N : ℕ)
    [NeZero N] (h4 : 4 ≤ N) :
    Γ((EllObj.yOne (Spec (.of R)) N).base, ⊤) →+* Γ((EllObj.yOne (Spec (.of S)) N).base, ⊤) :=
  (yOneBaseChangeHom (Spec.map (CommRingCat.ofHom φ)) N h4).base.appTop.hom

/-- Base-change ring homomorphism on global sections of `yOneSimTarget` induced by `φ : R →+* S`. -/
def yOneSimBaseChangeCoordHom {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S) (M q : ℕ)
    [NeZero M] (h4 : 4 ≤ M) (hMR : IsUnit (M : R)) :
    Γ((yOneSimTarget (Spec (.of R)) M q).base, ⊤) →+*
      Γ((yOneSimTarget (Spec (.of S)) M q).base, ⊤) :=
  (yOneSimBaseChangeHom (Spec.map (CommRingCat.ofHom φ)) M q h4
    (natCast_residueField_spec_ne_zero_of_isUnit hMR)).base.appTop.hom

/-- **Ring-homomorphism base-change naturality of `yOneSimCoordRingEquivY1Prod`.** -/
theorem yOneSimCoordRingEquivY1Prod_naturality {R S : Type u} [CommRing R] [CommRing S]
    (φ : R →+* S) (M q : ℕ) [NeZero M] [NeZero q] (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hMR : IsUnit (M : R)) (hqR : IsUnit (q : R))
    (x : Γ((yOneSimTarget (Spec (.of R)) M q).base, ⊤)) :
    yOneSimCoordRingEquivY1Prod S M q h4 hcop (map_natCast φ M ▸ hMR.map φ)
        (map_natCast φ q ▸ hqR.map φ)
        (yOneSimBaseChangeCoordHom φ M q h4 hMR x) =
      yOneBaseChangeCoordHom φ (M * q)
        (h4.trans (Nat.le_mul_of_pos_right M (Nat.pos_of_ne_zero (NeZero.ne q))))
        (yOneSimCoordRingEquivY1Prod R M q h4 hcop hMR hqR x) := by
  have hnat := congrArg (fun k ↦ k.base.appTop x)
    (yOneSimEllIsoYOneProd_inv_naturality (Spec.map (CommRingCat.ofHom φ)) M q h4 hcop
      (natCast_residueField_spec_ne_zero_of_isUnit hMR)
      (natCast_residueField_spec_ne_zero_of_isUnit hqR))
  rw [EllObj.comp_base, EllObj.comp_base, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop] at hnat
  exact hnat

/-- Transporting an `R`-algebra isomorphism `A ≃ₐ[R] B` to `FractionRing A ≃ₐ[R] FractionRing B`. -/
def fractionRingAlgEquivOfAlgEquiv {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) :
    FractionRing A ≃ₐ[R] FractionRing B :=
  { IsFractionRing.ringEquivOfRingEquiv (K := FractionRing A) (L := FractionRing B)
      e.toRingEquiv with
    commutes' := fun r ↦ by
      rw [IsScalarTower.algebraMap_apply R A (FractionRing A),
        IsScalarTower.algebraMap_apply R B (FractionRing B)]
      simp [e.commutes r] }

@[simp]
theorem fractionRingAlgEquivOfAlgEquiv_algebraMap {R A B : Type*} [CommRing R] [CommRing A]
    [CommRing B] [Algebra R A] [Algebra R B] (e : A ≃ₐ[R] B) (a : A) :
    fractionRingAlgEquivOfAlgEquiv e (algebraMap A (FractionRing A) a) =
      algebraMap B (FractionRing B) (e a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (K := FractionRing A) (L := FractionRing B)
    e.toRingEquiv a

/-- One-variable algebraic function-field structure is preserved under `k`-algebra isomorphisms. -/
theorem isFunctionField_of_algEquiv {k F₁ F₂ : Type*} [Field k] [Field F₁] [Field F₂]
    [Algebra k F₁] [Algebra k F₂] (e : F₁ ≃ₐ[k] F₂) (h : IsFunctionField k F₁) :
    IsFunctionField k F₂ := by
  let _ : Algebra F₁ F₂ := e.toRingHom.toAlgebra
  have _ : IsScalarTower k F₁ F₂ :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (e.commutes c).symm
  have _ : FiniteDimensional F₁ F₂ :=
    Module.Finite.of_surjective (Algebra.linearMap F₁ F₂) e.surjective
  exact h.finite_extension

/-- **Domain transport to `Y₁(M; q)` over any field `k`.** -/
theorem isDomain_yOneSimCoordRing_of_prod (k : Type u) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain Γ((EllObj.yOne (Spec (.of k)) (M * q)).base, ⊤)] :
    IsDomain Γ((yOneSimTarget (Spec (.of k)) M q).base, ⊤) :=
  Function.Injective.isDomain (yOneSimCoordRingEquivY1Prod k M q h4 hcop hMk hqk).toRingHom
    (yOneSimCoordRingEquivY1Prod k M q h4 hcop hMk hqk).injective

/-- **Function-field CRT isomorphism `Frac(Γ(Y₁(M; q)_k)) ≃ₐ[k] Frac(Γ(Y₁(M * q)_k))`.** -/
def yOneSimFuncFieldEquivY1Prod (k : Type u) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k)) :
    FractionRing Γ((yOneSimTarget (Spec (.of k)) M q).base, ⊤) ≃ₐ[k]
      FractionRing Γ((EllObj.yOne (Spec (.of k)) (M * q)).base, ⊤) :=
  fractionRingAlgEquivOfAlgEquiv (yOneSimCoordRingEquivY1Prod k M q h4 hcop hMk hqk)

/-- **Function-field transport to `Y₁(M; q)` over any field `k`.** -/
theorem isFunctionField_yOneSim_of_prod (k : Type u) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    [IsDomain Γ((EllObj.yOne (Spec (.of k)) (M * q)).base, ⊤)]
    (hFF : IsFunctionField k (FractionRing Γ((EllObj.yOne (Spec (.of k)) (M * q)).base, ⊤))) :
    let _ := isDomain_yOneSimCoordRing_of_prod k M q h4 hcop hMk hqk
    IsFunctionField k (FractionRing Γ((yOneSimTarget (Spec (.of k)) M q).base, ⊤)) := by
  let _ := isDomain_yOneSimCoordRing_of_prod k M q h4 hcop hMk hqk
  exact isFunctionField_of_algEquiv (yOneSimFuncFieldEquivY1Prod k M q h4 hcop hMk hqk).symm hFF

/-- **Exact constant-field transport (`IsIntegrallyClosedIn`) to `Y₁(M; q)` over any field `k`.** -/
theorem isIntegrallyClosedIn_yOneSim_of_prod (k : Type u) [Field k] (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q) (hMk : IsUnit (M : k)) (hqk : IsUnit (q : k))
    (hIC : IsIntegrallyClosedIn k
      (FractionRing Γ((EllObj.yOne (Spec (.of k)) (M * q)).base, ⊤))) :
    IsIntegrallyClosedIn k (FractionRing Γ((yOneSimTarget (Spec (.of k)) M q).base, ⊤)) :=
  IsIntegrallyClosedIn.of_ringEquiv hIC (RingEquiv.refl k)
    (yOneSimFuncFieldEquivY1Prod k M q h4 hcop hMk hqk).symm.toRingEquiv
    fun c ↦ (yOneSimFuncFieldEquivY1Prod k M q h4 hcop hMk hqk).symm.commutes c

/-! #### Specializations to `k = ZMod ℓ` and `k = ℚ` -/

private theorem coprime_of_prime_not_dvd_mul {M q ℓ : ℕ} (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ) :
    Nat.Coprime M q :=
  (hq.coprime_iff_not_dvd.mpr fun h ↦ hqMℓ (dvd_mul_of_dvd_left h ℓ)).symm

private theorem isUnit_natCast_zmod_of_not_dvd {M ℓ : ℕ} [Fact ℓ.Prime] (hℓM : ¬ ℓ ∣ M) :
    IsUnit (M : ZMod ℓ) :=
  Ne.isUnit ((ZMod.natCast_eq_zero_iff M ℓ).not.mpr hℓM)

private theorem isUnit_prime_zmod_of_not_dvd_mul {M q ℓ : ℕ} [Fact ℓ.Prime] (hq : q.Prime)
    (hqMℓ : ¬ q ∣ M * ℓ) : IsUnit (q : ZMod ℓ) := by
  have hℓ : ℓ.Prime := Fact.out
  refine isUnit_natCast_zmod_of_not_dvd fun hℓq ↦ hqMℓ ?_
  have heq : ℓ = q := ((hq.dvd_iff_eq hℓ.ne_one).mp hℓq).symm
  exact heq ▸ dvd_mul_left ℓ M

/-- Coordinate-ring CRT isomorphism over `ZMod ℓ` for primes `ℓ, q` with `¬ ℓ ∣ M`, `¬ q ∣ M * ℓ`,
and `4 ≤ M`. -/
def yOneSimCoordRingEquivY1ProdZMod (ℓ M q : ℕ) [Fact ℓ.Prime] [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ) :
    Γ((yOneSimTarget (Spec (.of (ZMod ℓ))) M q).base, ⊤) ≃ₐ[ZMod ℓ]
      Γ((EllObj.yOne (Spec (.of (ZMod ℓ))) (M * q)).base, ⊤) :=
  yOneSimCoordRingEquivY1Prod (ZMod ℓ) M q h4 (coprime_of_prime_not_dvd_mul hq hqMℓ)
    (isUnit_natCast_zmod_of_not_dvd hℓM) (isUnit_prime_zmod_of_not_dvd_mul hq hqMℓ)

/-- Domain transport to `Y₁(M; q)` over `ZMod ℓ`. -/
theorem isDomain_yOneSimCoordRing_zmod_of_prod (ℓ M q : ℕ) [Fact ℓ.Prime] [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ)
    [IsDomain Γ((EllObj.yOne (Spec (.of (ZMod ℓ))) (M * q)).base, ⊤)] :
    IsDomain Γ((yOneSimTarget (Spec (.of (ZMod ℓ))) M q).base, ⊤) :=
  isDomain_yOneSimCoordRing_of_prod (ZMod ℓ) M q h4 (coprime_of_prime_not_dvd_mul hq hqMℓ)
    (isUnit_natCast_zmod_of_not_dvd hℓM) (isUnit_prime_zmod_of_not_dvd_mul hq hqMℓ)

/-- Function-field CRT isomorphism over `ZMod ℓ`. -/
def yOneSimFuncFieldEquivY1ProdZMod (ℓ M q : ℕ) [Fact ℓ.Prime] [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ) :
    FractionRing Γ((yOneSimTarget (Spec (.of (ZMod ℓ))) M q).base, ⊤) ≃ₐ[ZMod ℓ]
      FractionRing Γ((EllObj.yOne (Spec (.of (ZMod ℓ))) (M * q)).base, ⊤) :=
  yOneSimFuncFieldEquivY1Prod (ZMod ℓ) M q h4 (coprime_of_prime_not_dvd_mul hq hqMℓ)
    (isUnit_natCast_zmod_of_not_dvd hℓM) (isUnit_prime_zmod_of_not_dvd_mul hq hqMℓ)

/-- Function-field transport to `Y₁(M; q)` over `ZMod ℓ`. -/
theorem isFunctionField_yOneSim_zmod_of_prod (ℓ M q : ℕ) [Fact ℓ.Prime] [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ)
    [IsDomain Γ((EllObj.yOne (Spec (.of (ZMod ℓ))) (M * q)).base, ⊤)]
    (hFF : IsFunctionField (ZMod ℓ)
      (FractionRing Γ((EllObj.yOne (Spec (.of (ZMod ℓ))) (M * q)).base, ⊤))) :
    let _ := isDomain_yOneSimCoordRing_zmod_of_prod ℓ M q h4 hℓM hq hqMℓ
    IsFunctionField (ZMod ℓ)
      (FractionRing Γ((yOneSimTarget (Spec (.of (ZMod ℓ))) M q).base, ⊤)) :=
  isFunctionField_yOneSim_of_prod (ZMod ℓ) M q h4 (coprime_of_prime_not_dvd_mul hq hqMℓ)
    (isUnit_natCast_zmod_of_not_dvd hℓM) (isUnit_prime_zmod_of_not_dvd_mul hq hqMℓ) hFF

/-- Exact constant-field transport (`IsIntegrallyClosedIn`) to `Y₁(M; q)` over `ZMod ℓ`. -/
theorem isIntegrallyClosedIn_yOneSim_zmod_of_prod (ℓ M q : ℕ) [Fact ℓ.Prime] [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hℓM : ¬ ℓ ∣ M) (hq : q.Prime) (hqMℓ : ¬ q ∣ M * ℓ)
    (hIC : IsIntegrallyClosedIn (ZMod ℓ)
      (FractionRing Γ((EllObj.yOne (Spec (.of (ZMod ℓ))) (M * q)).base, ⊤))) :
    IsIntegrallyClosedIn (ZMod ℓ)
      (FractionRing Γ((yOneSimTarget (Spec (.of (ZMod ℓ))) M q).base, ⊤)) :=
  isIntegrallyClosedIn_yOneSim_of_prod (ZMod ℓ) M q h4 (coprime_of_prime_not_dvd_mul hq hqMℓ)
    (isUnit_natCast_zmod_of_not_dvd hℓM) (isUnit_prime_zmod_of_not_dvd_mul hq hqMℓ) hIC

/-- Coordinate-ring CRT isomorphism over `ℚ` for `4 ≤ M` and `Nat.Coprime M q`. -/
def yOneSimCoordRingEquivY1ProdRat (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q) :
    Γ((yOneSimTarget (Spec (.of ℚ)) M q).base, ⊤) ≃ₐ[ℚ]
      Γ((EllObj.yOne (Spec (.of ℚ)) (M * q)).base, ⊤) :=
  yOneSimCoordRingEquivY1Prod ℚ M q h4 hcop
    (Nat.cast_ne_zero.mpr (NeZero.ne M)).isUnit
    (Nat.cast_ne_zero.mpr (NeZero.ne q)).isUnit

/-- Domain transport to `Y₁(M; q)` over `ℚ`. -/
theorem isDomain_yOneSimCoordRing_rat_of_prod (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    [IsDomain Γ((EllObj.yOne (Spec (.of ℚ)) (M * q)).base, ⊤)] :
    IsDomain Γ((yOneSimTarget (Spec (.of ℚ)) M q).base, ⊤) :=
  isDomain_yOneSimCoordRing_of_prod ℚ M q h4 hcop
    (Nat.cast_ne_zero.mpr (NeZero.ne M)).isUnit
    (Nat.cast_ne_zero.mpr (NeZero.ne q)).isUnit

/-- Function-field CRT isomorphism over `ℚ`. -/
def yOneSimFuncFieldEquivY1ProdRat (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q) :
    FractionRing Γ((yOneSimTarget (Spec (.of ℚ)) M q).base, ⊤) ≃ₐ[ℚ]
      FractionRing Γ((EllObj.yOne (Spec (.of ℚ)) (M * q)).base, ⊤) :=
  yOneSimFuncFieldEquivY1Prod ℚ M q h4 hcop
    (Nat.cast_ne_zero.mpr (NeZero.ne M)).isUnit
    (Nat.cast_ne_zero.mpr (NeZero.ne q)).isUnit

/-- Function-field transport to `Y₁(M; q)` over `ℚ`. -/
theorem isFunctionField_yOneSim_rat_of_prod (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    [IsDomain Γ((EllObj.yOne (Spec (.of ℚ)) (M * q)).base, ⊤)]
    (hFF : IsFunctionField ℚ (FractionRing Γ((EllObj.yOne (Spec (.of ℚ)) (M * q)).base, ⊤))) :
    let _ := isDomain_yOneSimCoordRing_rat_of_prod M q h4 hcop
    IsFunctionField ℚ (FractionRing Γ((yOneSimTarget (Spec (.of ℚ)) M q).base, ⊤)) :=
  isFunctionField_yOneSim_of_prod ℚ M q h4 hcop
    (Nat.cast_ne_zero.mpr (NeZero.ne M)).isUnit
    (Nat.cast_ne_zero.mpr (NeZero.ne q)).isUnit hFF

/-- Exact constant-field transport (`IsIntegrallyClosedIn`) to `Y₁(M; q)` over `ℚ`. -/
theorem isIntegrallyClosedIn_yOneSim_rat_of_prod (M q : ℕ) [NeZero M] [NeZero q]
    (h4 : 4 ≤ M) (hcop : Nat.Coprime M q)
    (hIC : IsIntegrallyClosedIn ℚ
      (FractionRing Γ((EllObj.yOne (Spec (.of ℚ)) (M * q)).base, ⊤))) :
    IsIntegrallyClosedIn ℚ (FractionRing Γ((yOneSimTarget (Spec (.of ℚ)) M q).base, ⊤)) :=
  isIntegrallyClosedIn_yOneSim_of_prod ℚ M q h4 hcop
    (Nat.cast_ne_zero.mpr (NeZero.ne M)).isUnit
    (Nat.cast_ne_zero.mpr (NeZero.ne q)).isUnit hIC

end CoordinateRingAndFunctionField

end PaperLib.GaloisRepresentation.ModularNewform.SimCurveCrt
