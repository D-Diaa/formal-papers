module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularLevelThree

import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.NormNum
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree
import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Projections

/-!
# Modular `j`-Line: Gluing over `ℤ[1/L]`, Base Change, and Function Fields

Building on `ModularRigidifier` and `ModularLevelThree`, this module completes the `j`-line cover
theory for `Y₁(L)` (`4 ≤ L`):

1. **Gluing over `ℤ[1/L]` and arbitrary base change**: gluing the `D(2)` and `D(3)` covers via
   `(-1) * 2 + 1 * 3 = 1` gives `finite_y1JAlgHom` and `etale_y1JAlgHom_away` over every
   commutative ring `R` with `IsUnit (L : R)`.
2. **Field injectivity and function fields**: `injective_y1JAlgHom` over every field `K` with
   `IsUnit (L : K)`, transcendence `transcendental_y1JInvariant`, and
   `isFunctionField_y1FunctionField_of_isDomain` for
   `Y1FunctionField K L := FractionRing (Y1CoordRing K L)`, instantiated in characteristic zero at
   `AlgebraicClosure ℚ` (`isFunctionField_y1FunctionField_algClosure`).

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§2.2, 4.7, 8.2.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), 143–316.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite Polynomial TensorProduct
open scoped IntermediateField
open TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier
open PaperLib.GaloisRepresentation.ModularNewform.ModularLevelThree

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularJLine

universe u

/-! ### 2. Gluing over `ℤ[1/L]`, Arbitrary Base Change, Injectivity, and Function Fields -/

section GluingAndFunctionField

/-- Base-change comparison of `y1JAlgHom` along a ring homomorphism `R →+* S` (`IsUnit (L : R)`). -/
private theorem y1JAlgHom_baseChange_comm {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    ((y1CoordRingBaseChangeEquiv R S L h4 hLR).toRingHom.comp
      (Algebra.TensorProduct.map (AlgHom.id R S) (y1JAlgHom R L h4)).toRingHom) =
      (y1JAlgHom S L h4).toRingHom.comp (polyEquivTensor' R S).symm.toRingHom := by
  apply RingHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x1 x2 h1 h2 => simp only [map_add, h1, h2]
  | tmul s p =>
    induction p using Polynomial.induction_on' with
    | add p1 p2 h1 h2 =>
      simp only [TensorProduct.tmul_add, map_add, h1, h2]
    | monomial n r =>
      simp only [← Polynomial.C_mul_X_pow_eq_monomial, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
        RingEquiv.toRingHom_eq_coe, AlgEquiv.coe_toRingEquiv, RingHom.coe_coe,
        Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_mul, map_pow, y1JAlgHom_C, y1JAlgHom_X,
        y1CoordRingBaseChangeEquiv_tmul, coe_polyEquivTensor'_symm,
        polyEquivTensor_symm_apply_tmul_eq_smul, Polynomial.smul_eq_C_mul, Polynomial.map_mul,
        Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X, y1CoordRingMap_algebraMap,
        y1CoordRingMap_y1JInvariant]

/-- Base-change equivalence `S[X] ⊗[R[X]] Y1CoordRing R L ≃ₐ[S[X]] Y1CoordRing S L`. -/
private theorem exists_y1CoordRingBaseChangeOverPolyEquiv {R S : Type u} [CommRing R]
    [CommRing S] [Algebra R S] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    let : Algebra R[X] S[X] := Polynomial.algebra R S
    let : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L h4).toRingHom.toAlgebra
    let : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L h4).toRingHom.toAlgebra
    ∃ e : S[X] ⊗[R[X]] Y1CoordRing R L ≃ₐ[S[X]] Y1CoordRing S L,
      ∀ p y, e (p ⊗ₜ[R[X]] y) =
        y1JAlgHom S L h4 p * y1CoordRingMap (algebraMap R S) L h4 y := by
  let : Algebra R[X] S[X] := Polynomial.algebra R S
  let : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L h4).toRingHom.toAlgebra
  let : Algebra S[X] (Y1CoordRing S L) := (y1JAlgHom S L h4).toRingHom.toAlgebra
  let : Algebra R (Y1CoordRing S L) :=
    ((algebraMap S (Y1CoordRing S L)).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S (Y1CoordRing S L) := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower R R[X] (Y1CoordRing R L) :=
    IsScalarTower.of_algebraMap_eq' (y1JAlgHom R L h4).comp_algebraMap.symm
  have : IsScalarTower R R[X] S[X] :=
    IsScalarTower.of_algebraMap_eq' (by ext r; simp [RingHom.algebraMap_toAlgebra])
  have : IsScalarTower R S[X] (Y1CoordRing S L) :=
    IsScalarTower.of_algebraMap_eq' (by
      ext r
      change algebraMap R (Y1CoordRing S L) r = y1JAlgHom S L h4 (C (algebraMap R S r))
      rw [y1JAlgHom_C, ← IsScalarTower.algebraMap_apply R S (Y1CoordRing S L)])
  let : Algebra R[X] (Y1CoordRing S L) :=
    ((y1JAlgHom S L h4).toRingHom.comp (Polynomial.mapRingHom (algebraMap R S))).toAlgebra
  have : IsScalarTower R[X] S[X] (Y1CoordRing S L) :=
    IsScalarTower.of_algebraMap_eq' rfl
  let yMap : Y1CoordRing R L →ₐ[R[X]] Y1CoordRing S L :=
    { toRingHom := y1CoordRingMap (algebraMap R S) L h4
      commutes' := fun p ↦ congrArg (fun g : R[X] →+* Y1CoordRing S L ↦ g p)
        (y1JAlgHom_naturality (algebraMap R S) L h4) }
  let fwd : S[X] ⊗[R[X]] Y1CoordRing R L →ₐ[S[X]] Y1CoordRing S L :=
    Algebra.TensorProduct.lift (Algebra.ofId S[X] (Y1CoordRing S L)) yMap
      (fun _ _ ↦ Commute.all _ _)
  let sToT : S →ₐ[R] S[X] ⊗[R[X]] Y1CoordRing R L :=
    { toRingHom := (Algebra.TensorProduct.includeLeftRingHom (R := R[X]) (A := S[X])
          (B := Y1CoordRing R L)).comp C
      commutes' := fun r ↦ by
        change (C (algebraMap R S r) : S[X]) ⊗ₜ[R[X]] (1 : Y1CoordRing R L) =
          algebraMap R (S[X] ⊗[R[X]] Y1CoordRing R L) r
        rw [IsScalarTower.algebraMap_apply R R[X] (S[X] ⊗[R[X]] Y1CoordRing R L),
          IsScalarTower.algebraMap_apply R[X] S[X] (S[X] ⊗[R[X]] Y1CoordRing R L)]
        change (C (algebraMap R S r) : S[X]) ⊗ₜ[R[X]] (1 : Y1CoordRing R L) =
          (Polynomial.map (algebraMap R S) (C r)) ⊗ₜ[R[X]] (1 : Y1CoordRing R L)
        rw [Polynomial.map_C] }
  let yToT : Y1CoordRing R L →ₐ[R] S[X] ⊗[R[X]] Y1CoordRing R L :=
    (Algebra.TensorProduct.includeRight (R := R[X]) (A := S[X])
      (B := Y1CoordRing R L)).restrictScalars R
  let bwd0 : S ⊗[R] Y1CoordRing R L →ₐ[R] S[X] ⊗[R[X]] Y1CoordRing R L :=
    Algebra.TensorProduct.lift sToT yToT (fun _ _ ↦ Commute.all _ _)
  let bwd_ring : Y1CoordRing S L →+* S[X] ⊗[R[X]] Y1CoordRing R L :=
    bwd0.toRingHom.comp (y1CoordRingBaseChangeEquiv R S L h4 hLR).symm.toRingHom
  have hbwd_comm : ∀ p : S[X],
      bwd_ring (y1JAlgHom S L h4 p) = p ⊗ₜ[R[X]] (1 : Y1CoordRing R L) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 h1 h2 => simp only [map_add, TensorProduct.add_tmul, h1, h2]
    | monomial n s =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, y1JAlgHom_C, y1JAlgHom_X,
        map_mul, map_pow]
      have hs : (y1CoordRingBaseChangeEquiv R S L h4 hLR).symm
          (algebraMap S (Y1CoordRing S L) s) = s ⊗ₜ[R] (1 : Y1CoordRing R L) := by
        apply (y1CoordRingBaseChangeEquiv R S L h4 hLR).injective
        rw [AlgEquiv.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.mul_one]
      have hj : (y1CoordRingBaseChangeEquiv R S L h4 hLR).symm (y1JInvariant S L) =
          1 ⊗ₜ[R] y1JInvariant R L := by
        apply (y1CoordRingBaseChangeEquiv R S L h4 hLR).injective
        rw [AlgEquiv.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.one_mul,
          y1CoordRingMap_y1JInvariant]
      change bwd0 ((y1CoordRingBaseChangeEquiv R S L h4 hLR).symm (algebraMap S _ s)) *
          bwd0 ((y1CoordRingBaseChangeEquiv R S L h4 hLR).symm (y1JInvariant S L)) ^ n = _
      rw [hs, hj]
      simp only [bwd0, Algebra.TensorProduct.lift_tmul, sToT, yToT, AlgHom.coe_mk,
        RingHom.comp_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.includeRight_apply, map_one, _root_.mul_one, _root_.one_mul]
      have hX : ((1 : S[X]) ⊗ₜ[R[X]] y1JInvariant R L) =
          (X : S[X]) ⊗ₜ[R[X]] (1 : Y1CoordRing R L) := by
        have h1 : y1JInvariant R L = algebraMap R[X] (Y1CoordRing R L) X :=
          (y1JAlgHom_X R L h4).symm
        rw [h1, ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
        change (Polynomial.map (algebraMap R S) X) ⊗ₜ[R[X]] (1 : Y1CoordRing R L) = _
        rw [Polynomial.map_X]
      rw [hX]
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, pow_succ, ← _root_.mul_assoc, ih, Algebra.TensorProduct.tmul_mul_tmul,
          _root_.mul_one, _root_.mul_assoc]
  let bwd : Y1CoordRing S L →ₐ[S[X]] S[X] ⊗[R[X]] Y1CoordRing R L :=
    { toRingHom := bwd_ring
      commutes' := hbwd_comm }
  refine ⟨AlgEquiv.ofAlgHom fwd bwd ?_ ?_, fun p y ↦ ?_⟩
  · apply AlgHom.toRingHom_injective
    apply RingHom.ext
    intro y0
    obtain ⟨t, rfl⟩ := (y1CoordRingBaseChangeEquiv R S L h4 hLR).surjective y0
    induction t using TensorProduct.inductionOn with
    | add t1 t2 h1 h2 => simp only [map_add, h1, h2]
    | tmul s y =>
      change fwd (bwd0 ((y1CoordRingBaseChangeEquiv R S L h4 hLR).symm
        (y1CoordRingBaseChangeEquiv R S L h4 hLR (s ⊗ₜ[R] y)))) =
        y1CoordRingBaseChangeEquiv R S L h4 hLR (s ⊗ₜ[R] y)
      rw [AlgEquiv.symm_apply_apply, y1CoordRingBaseChangeEquiv_tmul]
      simp only [bwd0, Algebra.TensorProduct.lift_tmul, map_mul, sToT, yToT, AlgHom.coe_mk,
        RingHom.comp_apply, AlgHom.coe_restrictScalars',
        Algebra.TensorProduct.includeRight_apply, fwd, yMap, map_one, _root_.one_mul]
      change Algebra.TensorProduct.lift (Algebra.ofId S[X] (Y1CoordRing S L)) yMap _
          ((C s : S[X]) ⊗ₜ[R[X]] (1 : Y1CoordRing R L)) *
          y1CoordRingMap (algebraMap R S) L h4 y = _
      rw [Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, map_one, _root_.mul_one]
      exact congrArg (· * _) (y1JAlgHom_C S L h4 s)
  · apply Algebra.TensorProduct.ext'
    intro p y
    change bwd (fwd (p ⊗ₜ[R[X]] y)) = p ⊗ₜ[R[X]] y
    have hfwd : fwd (p ⊗ₜ[R[X]] y) =
        y1JAlgHom S L h4 p * y1CoordRingMap (algebraMap R S) L h4 y := by
      simp only [fwd, Algebra.TensorProduct.lift_tmul, Algebra.ofId_apply, yMap, AlgHom.coe_mk]
      rfl
    rw [hfwd, map_mul]
    have hp : bwd (y1JAlgHom S L h4 p) = p ⊗ₜ[R[X]] (1 : Y1CoordRing R L) := hbwd_comm p
    rw [hp]
    have hy : bwd (y1CoordRingMap (algebraMap R S) L h4 y) = (1 : S[X]) ⊗ₜ[R[X]] y := by
      have h1 : (y1CoordRingBaseChangeEquiv R S L h4 hLR).symm
          (y1CoordRingMap (algebraMap R S) L h4 y) = 1 ⊗ₜ[R] y := by
        apply (y1CoordRingBaseChangeEquiv R S L h4 hLR).injective
        rw [AlgEquiv.apply_symm_apply, y1CoordRingBaseChangeEquiv_tmul, map_one, _root_.one_mul]
      change bwd0 ((y1CoordRingBaseChangeEquiv R S L h4 hLR).symm _) = _
      rw [h1]
      simp [bwd0, sToT, yToT]
    rw [hy]
    change (p ⊗ₜ[R[X]] (1 : Y1CoordRing R L)) * ((1 : S[X]) ⊗ₜ[R[X]] y) = p ⊗ₜ[R[X]] y
    rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
  · simp only [AlgEquiv.ofAlgHom_apply, fwd, Algebra.TensorProduct.lift_tmul,
      Algebra.ofId_apply, yMap, AlgHom.coe_mk]
    rfl

/-- Canonical identification `A[c⁻¹] ≃+* R[c⁻¹] ⊗[R] A` for an `R`-algebra `A`. -/
private noncomputable def localizationAwayTensorEquiv {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (c : R) :
    Localization.Away (algebraMap R A c) ≃+* Localization.Away c ⊗[R] A :=
  (IsLocalization.ringEquivOfRingEquiv
    (M := Submonoid.powers (algebraMap R A c))
    (T := Algebra.algebraMapSubmonoid A (Submonoid.powers c))
    (Localization.Away (algebraMap R A c))
    (Localization (Algebra.algebraMapSubmonoid A (Submonoid.powers c)))
    (RingEquiv.refl A) (by
      ext x
      simp only [Submonoid.mem_map, Submonoid.mem_powers_iff, Algebra.algebraMapSubmonoid]
      constructor
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨c ^ n, ⟨n, rfl⟩, map_pow (algebraMap R A) c n⟩
      · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
        exact ⟨_, ⟨n, rfl⟩, (map_pow (algebraMap R A) c n).symm⟩)).trans
    (Localization.tensorRightAlgEquiv (Submonoid.powers c) A).symm.toRingEquiv

private theorem localizationAwayTensorEquiv_algebraMap {R A : Type u} [CommRing R] [CommRing A]
    [Algebra R A] (c : R) (a : A) :
    localizationAwayTensorEquiv c (algebraMap A (Localization.Away (algebraMap R A c)) a) =
      1 ⊗ₜ[R] a := by
  dsimp only [localizationAwayTensorEquiv, RingEquiv.trans_apply]
  rw [IsLocalization.ringEquivOfRingEquiv_eq]
  change (Localization.tensorRightAlgEquiv (Submonoid.powers c) A).symm (algebraMap A _ a) = _
  apply (Localization.tensorRightAlgEquiv (Submonoid.powers c) A).injective
  rw [AlgEquiv.apply_symm_apply, Localization.tensorRightAlgEquiv_apply_one_tmul]

/-- Localization of `y1JAlgHom R L h4` away from a scalar `c : R` is isomorphic to
`y1JAlgHom (Localization.Away c) L h4`. -/
private noncomputable def y1CoordRingAwayEquiv {R : Type u} [CommRing R] (c : R)
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (hLR : IsUnit (L : R)) :
    Localization.Away (algebraMap R (Y1CoordRing R L) c) ≃+*
      Y1CoordRing (Localization.Away c) L :=
  (localizationAwayTensorEquiv c).trans
    (y1CoordRingBaseChangeEquiv R (Localization.Away c) L h4 hLR).toRingEquiv

/-- Commutativity of iterated `Localization.Away`: `R[b⁻¹][a⁻¹] ≃+* R[a⁻¹][b⁻¹]`. -/
private noncomputable def localizationAwayCommEquiv {R : Type u} [CommRing R] (a b : R) :
    Localization.Away (algebraMap R (Localization.Away b) a) ≃+*
      Localization.Away (algebraMap R (Localization.Away a) b) := by
  let Ra := Localization.Away a
  let Rb := Localization.Away b
  let Rab := Localization.Away (algebraMap R Rb a)
  let Rba := Localization.Away (algebraMap R Ra b)
  have hb_ba : IsUnit (algebraMap R Rba b) := by
    rw [IsScalarTower.algebraMap_apply R Ra Rba]
    exact IsLocalization.Away.algebraMap_isUnit (S := Rba) (algebraMap R Ra b)
  have ha_ba : IsUnit (algebraMap R Rba a) := by
    rw [IsScalarTower.algebraMap_apply R Ra Rba]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Ra) a).map (algebraMap Ra Rba)
  have ha_ab : IsUnit (algebraMap R Rab a) := by
    rw [IsScalarTower.algebraMap_apply R Rb Rab]
    exact IsLocalization.Away.algebraMap_isUnit (S := Rab) (algebraMap R Rb a)
  have hb_ab : IsUnit (algebraMap R Rab b) := by
    rw [IsScalarTower.algebraMap_apply R Rb Rab]
    exact (IsLocalization.Away.algebraMap_isUnit (S := Rb) b).map (algebraMap Rb Rab)
  let f1 : Rb →+* Rba := IsLocalization.Away.lift b (g := algebraMap R Rba) hb_ba
  let fwd : Rab →+* Rba :=
    IsLocalization.Away.lift (algebraMap R Rb a) (g := f1) (by
      have h : f1 (algebraMap R Rb a) = algebraMap R Rba a := IsLocalization.Away.lift_eq b hb_ba a
      rwa [h])
  let g1 : Ra →+* Rab := IsLocalization.Away.lift a (g := algebraMap R Rab) ha_ab
  let bwd : Rba →+* Rab :=
    IsLocalization.Away.lift (algebraMap R Ra b) (g := g1) (by
      have h : g1 (algebraMap R Ra b) = algebraMap R Rab b := IsLocalization.Away.lift_eq a ha_ab b
      rwa [h])
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R Ra b))
    apply IsLocalization.ringHom_ext (Submonoid.powers a)
    apply RingHom.ext
    intro r
    change fwd (bwd (algebraMap Ra Rba (algebraMap R Ra r))) =
      algebraMap Ra Rba (algebraMap R Ra r)
    have h1 : bwd (algebraMap Ra Rba (algebraMap R Ra r)) = g1 (algebraMap R Ra r) :=
      IsLocalization.Away.lift_eq (algebraMap R Ra b) _ (algebraMap R Ra r)
    have h2 : g1 (algebraMap R Ra r) = algebraMap R Rab r :=
      IsLocalization.Away.lift_eq a ha_ab r
    have h3 : fwd (algebraMap Rb Rab (algebraMap R Rb r)) = f1 (algebraMap R Rb r) :=
      IsLocalization.Away.lift_eq (algebraMap R Rb a) _ (algebraMap R Rb r)
    have h4 : f1 (algebraMap R Rb r) = algebraMap R Rba r :=
      IsLocalization.Away.lift_eq b hb_ba r
    rw [h1, h2, IsScalarTower.algebraMap_apply R Rb Rab, h3, h4,
      IsScalarTower.algebraMap_apply R Ra Rba]
  · apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R Rb a))
    apply IsLocalization.ringHom_ext (Submonoid.powers b)
    apply RingHom.ext
    intro r
    change bwd (fwd (algebraMap Rb Rab (algebraMap R Rb r))) =
      algebraMap Rb Rab (algebraMap R Rb r)
    have h1 : fwd (algebraMap Rb Rab (algebraMap R Rb r)) = f1 (algebraMap R Rb r) :=
      IsLocalization.Away.lift_eq (algebraMap R Rb a) _ (algebraMap R Rb r)
    have h2 : f1 (algebraMap R Rb r) = algebraMap R Rba r :=
      IsLocalization.Away.lift_eq b hb_ba r
    have h3 : bwd (algebraMap Ra Rba (algebraMap R Ra r)) = g1 (algebraMap R Ra r) :=
      IsLocalization.Away.lift_eq (algebraMap R Ra b) _ (algebraMap R Ra r)
    have h4 : g1 (algebraMap R Ra r) = algebraMap R Rab r :=
      IsLocalization.Away.lift_eq a ha_ab r
    rw [h1, h2, IsScalarTower.algebraMap_apply R Ra Rba, h3, h4,
      IsScalarTower.algebraMap_apply R Rb Rab]

private theorem localizationAwayCommEquiv_algebraMap {R : Type u} [CommRing R] (a b r : R) :
    localizationAwayCommEquiv a b
      (algebraMap (Localization.Away b) _ (algebraMap R (Localization.Away b) r)) =
      algebraMap (Localization.Away a) _ (algebraMap R (Localization.Away a) r) := by
  rw [localizationAwayCommEquiv, RingEquiv.ofRingHom_apply, IsLocalization.Away.lift_eq,
    IsLocalization.Away.lift_eq]
  exact IsScalarTower.algebraMap_apply R (Localization.Away a) _ r

private theorem etale_awayMap_of_comm {A B A' B' : Type u} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] (f : A →+* B) (f' : A' →+* B') (c d : A) (d' : A')
    (eDom : Localization.Away c ≃+* A') (eCod : Localization.Away (f c) ≃+* B')
    (hcomm : eCod.toRingHom.comp (Localization.awayMap f c) = f'.comp eDom.toRingHom)
    (heDom_d : eDom (algebraMap A (Localization.Away c) d) = d')
    (hf' : (IsLocalization.Away.map (Localization.Away d')
      (Localization.Away (f' d')) f' d').Etale) :
    (Localization.awayMap
      (IsLocalization.Away.map (Localization.Away d) (Localization.Away (f d)) f d)
      (algebraMap A (Localization.Away d) c)).Etale := by
  let fLoc := IsLocalization.Away.map (Localization.Away d) (Localization.Away (f d)) f d
  have heCod_d : eCod (algebraMap B (Localization.Away (f c)) (f d)) = f' d' := by
    have h := congrArg (fun g ↦ g (algebraMap A (Localization.Away c) d)) hcomm
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq, heDom_d] at h
    exact h
  have hfLoc_c : fLoc (algebraMap A (Localization.Away d) c) =
      algebraMap B (Localization.Away (f d)) (f c) :=
    IsLocalization.map_eq _ _
  let eA2 : Localization.Away (algebraMap A (Localization.Away c) d) ≃+* Localization.Away d' :=
    IsLocalization.ringEquivOfRingEquiv
      (M := Submonoid.powers (algebraMap A (Localization.Away c) d))
      (T := Submonoid.powers d') _ _ eDom (by
        ext x
        simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
        constructor
        · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
          exact ⟨n, by rw [map_pow]; change _ = eDom _ ^ n; rw [heDom_d]⟩
        · rintro ⟨n, rfl⟩
          exact ⟨_, ⟨n, rfl⟩, by rw [map_pow]; change eDom _ ^ n = _; rw [heDom_d]⟩)
  let eA : Localization.Away (algebraMap A (Localization.Away d) c) ≃+* Localization.Away d' :=
    (localizationAwayCommEquiv c d).trans eA2
  let eB0 : Localization.Away (fLoc (algebraMap A (Localization.Away d) c)) ≃+*
      Localization.Away (algebraMap B (Localization.Away (f d)) (f c)) :=
    IsLocalization.ringEquivOfRingEquiv
      (M := Submonoid.powers (fLoc (algebraMap A (Localization.Away d) c)))
      (T := Submonoid.powers (algebraMap B (Localization.Away (f d)) (f c)))
      _ _ (RingEquiv.refl _) (by rw [hfLoc_c]; ext; simp)
  let eB2 : Localization.Away (algebraMap B (Localization.Away (f c)) (f d)) ≃+*
      Localization.Away (f' d') :=
    IsLocalization.ringEquivOfRingEquiv
      (M := Submonoid.powers (algebraMap B (Localization.Away (f c)) (f d)))
      (T := Submonoid.powers (f' d')) _ _ eCod (by
        ext x
        simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
        constructor
        · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
          exact ⟨n, by rw [map_pow]; change _ = eCod _ ^ n; rw [heCod_d]⟩
        · rintro ⟨n, rfl⟩
          exact ⟨_, ⟨n, rfl⟩, by rw [map_pow]; change eCod _ ^ n = _; rw [heCod_d]⟩)
  let eB : Localization.Away (fLoc (algebraMap A (Localization.Away d) c)) ≃+*
      Localization.Away (f' d') :=
    eB0.trans ((localizationAwayCommEquiv (f c) (f d)).trans eB2)
  have hcomm2 : eB.toRingHom.comp
      (Localization.awayMap fLoc (algebraMap A (Localization.Away d) c)) =
      (IsLocalization.Away.map (Localization.Away d') (Localization.Away (f' d')) f' d').comp
        eA.toRingHom := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A (Localization.Away d) c))
    apply IsLocalization.ringHom_ext (Submonoid.powers d)
    apply RingHom.ext
    intro p
    have hs1 : (Localization.awayMap fLoc (algebraMap A (Localization.Away d) c))
        (algebraMap (Localization.Away d) _ (algebraMap A (Localization.Away d) p)) =
        algebraMap (Localization.Away (f d)) _ (algebraMap B (Localization.Away (f d)) (f p)) := by
      rw [Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq]
      exact congrArg (algebraMap (Localization.Away (f d)) _) (IsLocalization.map_eq _ p)
    have heB0 : eB0 (algebraMap (Localization.Away (f d)) _
          (algebraMap B (Localization.Away (f d)) (f p))) =
        algebraMap (Localization.Away (f d)) _
          (algebraMap B (Localization.Away (f d)) (f p)) :=
      IsLocalization.ringEquivOfRingEquiv_eq _ _
    have hLHS : (eB.toRingHom.comp
        (Localization.awayMap fLoc (algebraMap A (Localization.Away d) c)))
        (algebraMap (Localization.Away d) _ (algebraMap A (Localization.Away d) p)) =
        algebraMap B' (Localization.Away (f' d'))
          (eCod (algebraMap B (Localization.Away (f c)) (f p))) := by
      rw [RingHom.comp_apply, hs1]
      change eB2 (localizationAwayCommEquiv (f c) (f d) (eB0 _)) = _
      rw [heB0, localizationAwayCommEquiv_algebraMap, IsLocalization.ringEquivOfRingEquiv_eq]
    have hRHS : ((IsLocalization.Away.map (Localization.Away d') (Localization.Away (f' d'))
        f' d').comp eA.toRingHom)
        (algebraMap (Localization.Away d) _ (algebraMap A (Localization.Away d) p)) =
        algebraMap B' (Localization.Away (f' d'))
          (f' (eDom (algebraMap A (Localization.Away c) p))) := by
      rw [RingHom.comp_apply]
      have heA : eA (algebraMap (Localization.Away d) _ (algebraMap A (Localization.Away d) p)) =
          algebraMap A' (Localization.Away d') (eDom (algebraMap A (Localization.Away c) p)) := by
        change eA2 (localizationAwayCommEquiv c d _) = _
        rw [localizationAwayCommEquiv_algebraMap, IsLocalization.ringEquivOfRingEquiv_eq]
      rw [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, heA, IsLocalization.Away.map,
        IsLocalization.map_eq]
    simp only [RingHom.comp_apply]
    change (eB.toRingHom.comp
        (Localization.awayMap fLoc (algebraMap A (Localization.Away d) c)))
        (algebraMap (Localization.Away d) _ (algebraMap A (Localization.Away d) p)) =
      ((IsLocalization.Away.map (Localization.Away d') (Localization.Away (f' d'))
        f' d').comp eA.toRingHom)
        (algebraMap (Localization.Away d) _ (algebraMap A (Localization.Away d) p))
    rw [hLHS, hRHS]
    have hp := congrArg (fun g ↦ g (algebraMap A (Localization.Away c) p)) hcomm
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq] at hp
    exact congrArg (algebraMap B' (Localization.Away (f' d'))) hp
  have h1 : ((IsLocalization.Away.map (Localization.Away d') (Localization.Away (f' d')) f' d').comp
      eA.toRingHom).Etale :=
    RingHom.Etale.stableUnderComposition _ _ (RingHom.Etale.of_bijective eA.bijective) hf'
  rw [← hcomm2] at h1
  have hcancel : eB.symm.toRingHom.comp
      (eB.toRingHom.comp (Localization.awayMap fLoc (algebraMap A (Localization.Away d) c))) =
      Localization.awayMap fLoc (algebraMap A (Localization.Away d) c) := by
    apply RingHom.ext; intro x; exact eB.symm_apply_apply _
  rw [← hcancel]
  exact RingHom.Etale.stableUnderComposition _ _ h1
    (RingHom.Etale.of_bijective (f := eB.symm.toRingHom) eB.symm.bijective)

/-- Over `(ULift ℤ)[1/L]` (`4 ≤ L`), `y1JAlgHom` is finite and étale away from `X * (X - 1728)`. -/
private theorem finite_and_etale_over_intAway (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let R0 := Localization.Away (L : ULift.{u} ℤ)
    (y1JAlgHom R0 L h4).toRingHom.Finite ∧
    (IsLocalization.Away.map
      (Localization.Away (X * (X - 1728) : R0[X]))
      (Localization.Away (y1JAlgHom R0 L h4 (X * (X - 1728))))
      (y1JAlgHom R0 L h4).toRingHom (X * (X - 1728))).Etale := by
  let R0 := Localization.Away (L : ULift.{u} ℤ)
  let _ : CommRing R0 := inferInstance
  let _ : CommSemiring R0 := inferInstance
  let _ : CommSemiring R0[X] := inferInstance
  have : IsDomain (ULift.{u} ℤ) := ULift.ringEquiv.injective.isDomain ULift.ringEquiv.toRingHom
  have : IsNoetherianRing (ULift.{u} ℤ) :=
    isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have : IsDomain R0 := IsLocalization.isDomain_localization (by
    rintro _ ⟨n, rfl⟩
    rw [mem_nonZeroDivisors_iff_ne_zero]
    have hLne : (L : ULift.{u} ℤ) ≠ 0 := by
      intro h; exact NeZero.ne L (by simpa using congrArg ULift.down h)
    exact pow_ne_zero n hLne)
  have : IsNoetherianRing R0 :=
    IsLocalization.isNoetherianRing (Submonoid.powers (L : ULift.{u} ℤ)) R0 inferInstance
  have hL0 : IsUnit (L : R0) := by
    simpa [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R0) (L : ULift.{u} ℤ)
  have hspan : Ideal.span ({(2 : R0[X]), (3 : R0[X])} : Set R0[X]) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    have h2 : (2 : R0[X]) ∈ Ideal.span ({(2 : R0[X]), (3 : R0[X])} : Set R0[X]) :=
      Ideal.subset_span (Set.mem_insert _ _)
    have h3 : (3 : R0[X]) ∈ Ideal.span ({(2 : R0[X]), (3 : R0[X])} : Set R0[X]) :=
      Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
    convert Ideal.sub_mem (Ideal.span ({(2 : R0[X]), (3 : R0[X])} : Set R0[X])) h3 h2 using 1
    norm_num
  let d : R0[X] := X * (X - 1728)
  let fLoc := IsLocalization.Away.map (Localization.Away d)
    (Localization.Away (y1JAlgHom R0 L h4 d)) (y1JAlgHom R0 L h4).toRingHom d
  have hstep : ∀ c : R0, (c = 2 ∨ c = 3) →
      (Localization.awayMap (y1JAlgHom R0 L h4).toRingHom (algebraMap R0 R0[X] c)).Finite ∧
      (Localization.awayMap fLoc
        (algebraMap R0[X] (Localization.Away d) (algebraMap R0 R0[X] c))).Etale := by
    intro c hc
    let Rc := Localization.Away c
    let _ : CommRing Rc := inferInstance
    let _ : CommSemiring Rc := inferInstance
    let _ : CommSemiring Rc[X] := inferInstance
    have : IsDomain Rc := IsLocalization.isDomain_localization (by
      rintro _ ⟨n, rfl⟩
      rw [mem_nonZeroDivisors_iff_ne_zero]
      have hne : c ≠ 0 := by
        intro hc0
        have hinj : Function.Injective (algebraMap (ULift.{u} ℤ) R0) :=
          IsLocalization.injective (M := Submonoid.powers (L : ULift.{u} ℤ)) R0 (by
            rintro _ ⟨k, rfl⟩
            rw [mem_nonZeroDivisors_iff_ne_zero]
            have hLne : (L : ULift.{u} ℤ) ≠ 0 := by
              intro h; exact NeZero.ne L (by simpa using congrArg ULift.down h)
            exact pow_ne_zero k hLne)
        rcases hc with rfl | rfl
        · have h2 : algebraMap (ULift.{u} ℤ) R0 2 = algebraMap (ULift.{u} ℤ) R0 0 := by
            simpa [map_ofNat, map_zero] using hc0
          exact absurd (congrArg ULift.down (hinj h2)) (by decide)
        · have h3 : algebraMap (ULift.{u} ℤ) R0 3 = algebraMap (ULift.{u} ℤ) R0 0 := by
            simpa [map_ofNat, map_zero] using hc0
          exact absurd (congrArg ULift.down (hinj h3)) (by decide)
      exact pow_ne_zero n hne)
    have : IsNoetherianRing Rc :=
      IsLocalization.isNoetherianRing (Submonoid.powers c) Rc inferInstance
    have hLc : IsUnit (L : Rc) := by simpa [map_natCast] using hL0.map (algebraMap R0 Rc)
    have hpair : (y1JAlgHom Rc L h4).toRingHom.Finite ∧
        (IsLocalization.Away.map
          (Localization.Away (X * (X - 1728) : Rc[X]))
          (Localization.Away (y1JAlgHom Rc L h4 (X * (X - 1728))))
          (y1JAlgHom Rc L h4).toRingHom (X * (X - 1728))).Etale := by
      rcases hc with rfl | rfl
      · exact finite_and_etale_of_isUnit_two Rc L h4
          (by simpa [map_ofNat] using IsLocalization.Away.algebraMap_isUnit (S := Rc) (2 : R0)) hLc
      · exact finite_and_etale_of_isUnit_three Rc L h4
          (by simpa [map_ofNat] using IsLocalization.Away.algebraMap_isUnit (S := Rc) (3 : R0)) hLc
    let eDom : Localization.Away (algebraMap R0 R0[X] c) ≃+* Rc[X] :=
      (localizationAwayTensorEquiv (A := R0[X]) c).trans
        (polyEquivTensor' R0 Rc).symm.toRingEquiv
    let eCod : Localization.Away ((y1JAlgHom R0 L h4).toRingHom (algebraMap R0 R0[X] c)) ≃+*
        Y1CoordRing Rc L :=
      (IsLocalization.ringEquivOfRingEquiv
        (M := Submonoid.powers ((y1JAlgHom R0 L h4).toRingHom (algebraMap R0 R0[X] c)))
        (T := Submonoid.powers (algebraMap R0 (Y1CoordRing R0 L) c))
        _ _ (RingEquiv.refl _) (by
          have hC : (y1JAlgHom R0 L h4).toRingHom (algebraMap R0 R0[X] c) =
              algebraMap R0 (Y1CoordRing R0 L) c := (y1JAlgHom R0 L h4).commutes c
          rw [hC]; ext; simp)).trans
        (y1CoordRingAwayEquiv c L h4 hL0)
    have hcomm : eCod.toRingHom.comp
        (Localization.awayMap (y1JAlgHom R0 L h4).toRingHom (algebraMap R0 R0[X] c)) =
        (y1JAlgHom Rc L h4).toRingHom.comp eDom.toRingHom := by
      apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R0 R0[X] c))
      apply RingHom.ext
      intro p
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        Localization.awayMap, IsLocalization.Away.map, IsLocalization.map_eq, eCod,
        y1CoordRingAwayEquiv, eDom, RingEquiv.trans_apply, IsLocalization.ringEquivOfRingEquiv_eq,
        RingEquiv.coe_refl, id_eq, localizationAwayTensorEquiv_algebraMap]
      have h := congrArg (fun g : Rc ⊗[R0] R0[X] →+* Y1CoordRing Rc L ↦ g (1 ⊗ₜ[R0] p))
        (y1JAlgHom_baseChange_comm (R := R0) (S := Rc) L h4 hL0)
      simpa only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
        AlgEquiv.coe_toRingEquiv] using h
    refine ⟨?_, ?_⟩
    · have h1 : ((y1JAlgHom Rc L h4).toRingHom.comp eDom.toRingHom).Finite :=
        RingHom.finite_stableUnderComposition _ _
          (RingHom.Finite.of_surjective eDom.toRingHom eDom.surjective) hpair.1
      rw [← hcomm] at h1
      have hcancel : eCod.symm.toRingHom.comp
          (eCod.toRingHom.comp
            (Localization.awayMap (y1JAlgHom R0 L h4).toRingHom (algebraMap R0 R0[X] c))) =
          Localization.awayMap (y1JAlgHom R0 L h4).toRingHom (algebraMap R0 R0[X] c) := by
        apply RingHom.ext; intro x; exact eCod.symm_apply_apply _
      rw [← hcancel]
      exact RingHom.finite_stableUnderComposition _ _ h1
        (RingHom.Finite.of_surjective eCod.symm.toRingHom eCod.symm.surjective)
    · let d' : Rc[X] := X * (X - 1728)
      have heDom_d :
          eDom (algebraMap R0[X] (Localization.Away (algebraMap R0 R0[X] c)) d) = d' := by
        dsimp only [eDom, RingEquiv.trans_apply]
        rw [localizationAwayTensorEquiv_algebraMap]
        change (polyEquivTensor R0 Rc).symm (1 ⊗ₜ[R0] d) = d'
        rw [polyEquivTensor_symm_apply_tmul_eq_smul, _root_.one_smul Rc]
        simp [d, d']
      exact etale_awayMap_of_comm (y1JAlgHom R0 L h4).toRingHom (y1JAlgHom Rc L h4).toRingHom
        (algebraMap R0 R0[X] c) d d' eDom eCod hcomm heDom_d hpair.2
  refine ⟨?_, ?_⟩
  · apply RingHom.finite_ofLocalizationSpan (y1JAlgHom R0 L h4).toRingHom
      ({(2 : R0[X]), (3 : R0[X])} : Set R0[X]) hspan
    rintro ⟨r, hr⟩
    rcases hr with rfl | rfl
    · have h2 : algebraMap R0 R0[X] (2 : R0) = (2 : R0[X]) := map_ofNat _ 2
      have h := (hstep 2 (Or.inl rfl)).1
      rwa [h2] at h
    · have h3 : algebraMap R0 R0[X] (3 : R0) = (3 : R0[X]) := map_ofNat _ 3
      have h := (hstep 3 (Or.inr rfl)).1
      rwa [h3] at h
  · have hspanLoc : Ideal.span ({algebraMap R0[X] (Localization.Away d) (2 : R0[X]),
        algebraMap R0[X] (Localization.Away d) (3 : R0[X])} : Set (Localization.Away d)) = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have h2 := Ideal.subset_span (s := ({algebraMap R0[X] (Localization.Away d) (2 : R0[X]),
        algebraMap R0[X] (Localization.Away d) (3 : R0[X])} : Set (Localization.Away d)))
        (Set.mem_insert _ _)
      have h3 := Ideal.subset_span (s := ({algebraMap R0[X] (Localization.Away d) (2 : R0[X]),
        algebraMap R0[X] (Localization.Away d) (3 : R0[X])} : Set (Localization.Away d)))
        (Set.mem_insert_of_mem _ rfl)
      convert Ideal.sub_mem _ h3 h2 using 1
      simp only [map_ofNat]
      norm_num
    apply RingHom.Etale.ofLocalizationSpan fLoc
      {algebraMap R0[X] (Localization.Away d) (2 : R0[X]),
        algebraMap R0[X] (Localization.Away d) (3 : R0[X])} hspanLoc
    rintro ⟨r, hr⟩
    rcases hr with rfl | rfl
    · have h2 : algebraMap R0 R0[X] (2 : R0) = (2 : R0[X]) := map_ofNat _ 2
      have h := (hstep 2 (Or.inl rfl)).2
      rwa [h2] at h
    · have h3 : algebraMap R0 R0[X] (3 : R0) = (3 : R0[X]) := map_ofNat _ 3
      have h := (hstep 3 (Or.inr rfl)).2
      rwa [h3] at h

/-- For every commutative ring `R` in which `(L : R)` is invertible (`4 ≤ L`), `y1JAlgHom R L h4`
is finite: `Y1CoordRing R L` is a finitely generated `R[X]`-module. -/
theorem finite_y1JAlgHom (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) : (y1JAlgHom R L h4).toRingHom.Finite := by
  let R0 := Localization.Away (L : ULift.{u} ℤ)
  let _ : CommRing R0 := inferInstance
  let _ : CommSemiring R0 := inferInstance
  let _ : CommSemiring R0[X] := inferInstance
  have hL0 : IsUnit (L : R0) := by
    simpa [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R0) (L : ULift.{u} ℤ)
  let φ0 : R0 →+* R :=
    IsLocalization.Away.lift (L : ULift.{u} ℤ)
      (g := (Int.castRingHom R).comp ULift.ringEquiv.toRingHom) (by simpa using hLR)
  let _ : Algebra R0 R := φ0.toAlgebra
  let _ : Algebra R0[X] R[X] := Polynomial.algebra R0 R
  let _ : Algebra R0[X] (Y1CoordRing R0 L) := (y1JAlgHom R0 L h4).toRingHom.toAlgebra
  let _ : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L h4).toRingHom.toAlgebra
  have : Module.Finite R0[X] (Y1CoordRing R0 L) :=
    RingHom.finite_algebraMap.mp (finite_and_etale_over_intAway.{u} L h4).1
  obtain ⟨eBC, -⟩ := exists_y1CoordRingBaseChangeOverPolyEquiv (R := R0) (S := R) L h4 hL0
  have : Module.Finite R[X] (R[X] ⊗[R0[X]] Y1CoordRing R0 L) := inferInstance
  have : Module.Finite R[X] (Y1CoordRing R L) := Module.Finite.equiv eBC.toLinearEquiv
  exact RingHom.finite_algebraMap.mpr inferInstance

/-- Étale base change for localizations away from a single element: if `B[1/f(d)]` is étale over
`A[1/d]` and `B' ≃ₐ[A'] A' ⊗[A] B`, then `B'[1/f'(d')]` is étale over `A'[1/d']`. -/
private theorem etale_localizationAway_baseChange {A B A' B' : Type u} [CommRing A] [CommRing B]
    [CommRing A'] [CommRing B'] [Algebra A A'] [Algebra A B] [Algebra A' B']
    (d : A) (d' : A') (hd : algebraMap A A' d = d') (h : B →+* B')
    (hcomm : ∀ a : A, h (algebraMap A B a) = algebraMap A' B' (algebraMap A A' a))
    (eBC : A' ⊗[A] B ≃ₐ[A'] B') (heBC : ∀ p y, eBC (p ⊗ₜ[A] y) = algebraMap A' B' p * h y)
    (het0 : (IsLocalization.Away.map (Localization.Away d)
      (Localization.Away (algebraMap A B d)) (algebraMap A B) d).Etale) :
    (IsLocalization.Away.map (Localization.Away d')
      (Localization.Away (algebraMap A' B' d')) (algebraMap A' B') d').Etale := by
  subst hd
  let A0 := Localization.Away d
  let B0 := Localization.Away (algebraMap A B d)
  let AR := Localization.Away (algebraMap A A' d)
  let BR := Localization.Away (algebraMap A' B' (algebraMap A A' d))
  let : Algebra A0 B0 := (IsLocalization.Away.map A0 B0 (algebraMap A B) d).toAlgebra
  let : Algebra A0 AR := (IsLocalization.Away.map A0 AR (algebraMap A A') d).toAlgebra
  let : Algebra AR BR :=
    (IsLocalization.Away.map AR BR (algebraMap A' B') (algebraMap A A' d)).toAlgebra
  let : Algebra A0 BR := ((algebraMap AR BR).comp (algebraMap A0 AR)).toAlgebra
  have : IsScalarTower A0 AR BR := IsScalarTower.of_algebraMap_eq' rfl
  have : Algebra.Etale A0 B0 := RingHom.etale_algebraMap.mp het0
  have : Algebra.Etale AR (AR ⊗[A0] B0) := inferInstance
  have : IsScalarTower A A0 AR :=
    IsScalarTower.of_algebraMap_eq'
      (IsLocalization.map_comp (Submonoid.powers d).le_comap_map).symm
  have : IsScalarTower A A0 B0 :=
    IsScalarTower.of_algebraMap_eq'
      (IsLocalization.map_comp (Submonoid.powers d).le_comap_map).symm
  have : IsScalarTower A' AR BR :=
    IsScalarTower.of_algebraMap_eq'
      (IsLocalization.map_comp (Submonoid.powers (algebraMap A A' d)).le_comap_map).symm
  have hb0_unit : IsUnit (algebraMap B' BR (h (algebraMap A B d))) := by
    rw [hcomm d]
    exact IsLocalization.Away.algebraMap_isUnit (S := BR) (algebraMap A' B' (algebraMap A A' d))
  let b0ToBR_ring : B0 →+* BR :=
    IsLocalization.Away.lift (algebraMap A B d) (g := (algebraMap B' BR).comp h) hb0_unit
  let b0ToBR : B0 →ₐ[A0] BR :=
    { toRingHom := b0ToBR_ring
      commutes' := fun a ↦ by
        obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, ha⟩ := IsLocalization.surj (Submonoid.powers d) a
        have hu : IsUnit (algebraMap A0 BR (algebraMap A A0 (d ^ n))) := by
          rw [map_pow]
          exact ((IsLocalization.Away.algebraMap_isUnit (S := A0) d).pow n).map (algebraMap A0 BR)
        apply hu.mul_right_cancel
        have h_base : ∀ q : A,
            b0ToBR_ring (algebraMap A0 B0 (algebraMap A A0 q)) =
              algebraMap A0 BR (algebraMap A A0 q) := by
          intro q
          rw [← IsScalarTower.algebraMap_apply A A0 B0, IsScalarTower.algebraMap_apply A B B0]
          change IsLocalization.Away.lift (algebraMap A B d) hb0_unit
            (algebraMap B B0 (algebraMap A B q)) = _
          rw [IsLocalization.Away.lift_eq]
          simp only [RingHom.comp_apply, hcomm q]
          rw [← IsScalarTower.algebraMap_apply A' B' BR, IsScalarTower.algebraMap_apply A' AR BR,
            IsScalarTower.algebraMap_apply A0 AR BR, ← IsScalarTower.algebraMap_apply A A0 AR]
          rfl
        have hl : b0ToBR_ring (algebraMap A0 B0 a) *
              algebraMap A0 BR (algebraMap A A0 (d ^ n)) =
            b0ToBR_ring (algebraMap A0 B0 (a * algebraMap A A0 (d ^ n))) := by
          rw [← h_base (d ^ n), ← map_mul b0ToBR_ring, ← map_mul (algebraMap A0 B0)]
        change b0ToBR_ring (algebraMap A0 B0 a) * algebraMap A0 BR (algebraMap A A0 (d ^ n)) = _
        rw [hl, ha, h_base p, ← ha, map_mul (algebraMap A0 BR)] }
  let fwd : AR ⊗[A0] B0 →ₐ[AR] BR :=
    Algebra.TensorProduct.lift (Algebra.ofId AR BR) b0ToBR (fun _ _ ↦ Commute.all _ _)
  let bwdPoly : A' ⊗[A] B →ₐ[A'] AR ⊗[A0] B0 :=
    Algebra.TensorProduct.lift
      (Algebra.ofId A' (AR ⊗[A0] B0))
      ({ toRingHom :=
           (Algebra.TensorProduct.includeRight (R := A0) (A := AR) (B := B0)).toRingHom.comp
             (algebraMap B B0)
         commutes' := fun p ↦ by
           change (1 : AR) ⊗ₜ[A0] algebraMap B B0 (algebraMap A B p) =
             algebraMap A (AR ⊗[A0] B0) p
           rw [← IsScalarTower.algebraMap_apply A B B0, IsScalarTower.algebraMap_apply A A0 B0,
             ← Algebra.TensorProduct.tmul_one_eq_one_tmul]
           change algebraMap A0 AR (algebraMap A A0 p) ⊗ₜ[A0] (1 : B0) = _
           rw [← IsScalarTower.algebraMap_apply A A0 AR]
           rfl } : B →ₐ[A] AR ⊗[A0] B0)
      (fun _ _ ↦ Commute.all _ _)
  let bwdY : B' →ₐ[A'] AR ⊗[A0] B0 := bwdPoly.comp eBC.symm.toAlgHom
  have hbwdY_d : IsUnit (bwdY (algebraMap A' B' (algebraMap A A' d))) := by
    rw [bwdY.commutes (algebraMap A A' d)]
    exact (IsLocalization.Away.algebraMap_isUnit (S := AR) (algebraMap A A' d)).map
      (Algebra.TensorProduct.includeLeftRingHom (R := A0) (A := AR) (B := B0))
  let bwd_ring : BR →+* AR ⊗[A0] B0 :=
    IsLocalization.Away.lift (algebraMap A' B' (algebraMap A A' d)) (g := bwdY.toRingHom) hbwdY_d
  let bwd : BR →ₐ[AR] AR ⊗[A0] B0 :=
    { toRingHom := bwd_ring
      commutes' := fun a ↦ by
        obtain ⟨⟨p, ⟨_, n, rfl⟩⟩, ha⟩ :=
          IsLocalization.surj (Submonoid.powers (algebraMap A A' d)) a
        have hu : IsUnit (algebraMap AR (AR ⊗[A0] B0)
            (algebraMap A' AR ((algebraMap A A' d) ^ n))) := by
          rw [map_pow]
          exact ((IsLocalization.Away.algebraMap_isUnit (S := AR) (algebraMap A A' d)).pow n).map
            (algebraMap AR (AR ⊗[A0] B0))
        apply hu.mul_right_cancel
        have h_base : ∀ q : A', bwd_ring (algebraMap AR BR (algebraMap A' AR q)) =
            algebraMap AR (AR ⊗[A0] B0) (algebraMap A' AR q) := by
          intro q
          rw [← IsScalarTower.algebraMap_apply A' AR BR, IsScalarTower.algebraMap_apply A' B' BR]
          change IsLocalization.Away.lift (algebraMap A' B' (algebraMap A A' d)) hbwdY_d
            (algebraMap B' BR (algebraMap A' B' q)) = _
          rw [IsLocalization.Away.lift_eq]
          exact bwdY.commutes q
        have hl : bwd_ring (algebraMap AR BR a) *
              algebraMap AR (AR ⊗[A0] B0) (algebraMap A' AR ((algebraMap A A' d) ^ n)) =
            bwd_ring (algebraMap AR BR (a * algebraMap A' AR ((algebraMap A A' d) ^ n))) := by
          rw [← h_base ((algebraMap A A' d) ^ n), ← map_mul bwd_ring, ← map_mul (algebraMap AR BR)]
        change bwd_ring (algebraMap AR BR a) *
            algebraMap AR (AR ⊗[A0] B0) (algebraMap A' AR ((algebraMap A A' d) ^ n)) = _
        rw [hl, ha, h_base p, ← ha, map_mul (algebraMap AR (AR ⊗[A0] B0))] }
  have hbwdPoly_tmul (p : A') (y : B) :
      bwdPoly (p ⊗ₜ[A] y) = algebraMap A' AR p ⊗ₜ[A0] algebraMap B B0 y := by
    rw [Algebra.TensorProduct.lift_tmul]
    change (algebraMap A' AR p ⊗ₜ[A0] (1 : B0)) * ((1 : AR) ⊗ₜ[A0] algebraMap B B0 y) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]
  have hfwd_tmul (a : AR) (b : B0) :
      fwd (a ⊗ₜ[A0] b) = algebraMap AR BR a * b0ToBR_ring b := by
    rw [Algebra.TensorProduct.lift_tmul]
    rfl
  let eAR : AR ⊗[A0] B0 ≃ₐ[AR] BR := AlgEquiv.ofAlgHom fwd bwd (by
    apply AlgHom.toRingHom_injective
    apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A' B' (algebraMap A A' d)))
    have h_on_Y : (fwd.toRingHom.comp bwdY.toRingHom) = algebraMap B' BR := by
      apply RingHom.ext
      intro y0
      obtain ⟨t, rfl⟩ := eBC.surjective y0
      induction t using TensorProduct.inductionOn with
      | add t1 t2 h1 h2 =>
        rw [map_add eBC, map_add (fwd.toRingHom.comp bwdY.toRingHom),
          map_add (algebraMap B' BR), h1, h2]
      | tmul p y =>
        change fwd (bwdPoly (eBC.symm (eBC (p ⊗ₜ[A] y)))) =
          algebraMap B' BR (eBC (p ⊗ₜ[A] y))
        rw [eBC.symm_apply_apply, hbwdPoly_tmul, hfwd_tmul, heBC p y, map_mul (algebraMap B' BR)]
        congr 1
        · rw [← IsScalarTower.algebraMap_apply A' AR BR, IsScalarTower.algebraMap_apply A' B' BR]
        · exact IsLocalization.Away.lift_eq (algebraMap A B d) hb0_unit y
    apply RingHom.ext
    intro y
    change fwd (bwd_ring (algebraMap B' BR y)) = algebraMap B' BR y
    rw [IsLocalization.Away.lift_eq]
    exact congrArg (fun g : B' →+* BR ↦ g y) h_on_Y)
    (by
      apply Algebra.TensorProduct.ext'
      intro a b
      have hdecomp : (a ⊗ₜ[A0] b : AR ⊗[A0] B0) =
          algebraMap AR (AR ⊗[A0] B0) a * (1 ⊗ₜ[A0] b) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hdecomp, map_mul, map_mul, (bwd.comp fwd).commutes a, (AlgHom.id AR _).commutes a]
      congr 1
      have hright : ((bwd.comp fwd).toRingHom.comp
          (Algebra.TensorProduct.includeRight (R := A0) (A := AR) (B := B0)).toRingHom) =
          (Algebra.TensorProduct.includeRight (R := A0) (A := AR) (B := B0)).toRingHom := by
        apply IsLocalization.ringHom_ext (Submonoid.powers (algebraMap A B d))
        apply RingHom.ext
        intro y
        change bwd_ring (fwd (1 ⊗ₜ[A0] algebraMap B B0 y)) = 1 ⊗ₜ[A0] algebraMap B B0 y
        rw [hfwd_tmul, map_one, _root_.one_mul, IsLocalization.Away.lift_eq]
        change bwd_ring (algebraMap B' BR (h y)) = _
        rw [IsLocalization.Away.lift_eq]
        have hy : eBC (1 ⊗ₜ[A] y) = h y := by simpa [map_one, _root_.one_mul] using heBC 1 y
        rw [← hy]
        change bwdPoly (eBC.symm (eBC (1 ⊗ₜ[A] y))) = _
        rw [eBC.symm_apply_apply, hbwdPoly_tmul, map_one]
      exact congrArg (fun g : B0 →+* AR ⊗[A0] B0 ↦ g b) hright)
  have : Algebra.Etale AR BR := Algebra.Etale.of_equiv eAR
  exact RingHom.etale_algebraMap.mpr inferInstance

/-- For every commutative ring `R` in which `(L : R)` is invertible (`4 ≤ L`), the localization of
`y1JAlgHom R L h4` away from `X * (X - 1728)` is étale. -/
theorem etale_y1JAlgHom_away (R : Type u) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLR : IsUnit (L : R)) :
    (IsLocalization.Away.map
      (Localization.Away (X * (X - 1728) : R[X]))
      (Localization.Away (y1JAlgHom R L h4 (X * (X - 1728))))
      (y1JAlgHom R L h4).toRingHom (X * (X - 1728))).Etale := by
  let R0 := Localization.Away (L : ULift.{u} ℤ)
  let _ : CommRing R0 := inferInstance
  let _ : CommSemiring R0 := inferInstance
  let _ : CommSemiring R0[X] := inferInstance
  have hL0 : IsUnit (L : R0) := by
    simpa [map_natCast] using IsLocalization.Away.algebraMap_isUnit (S := R0) (L : ULift.{u} ℤ)
  let φ0 : R0 →+* R :=
    IsLocalization.Away.lift (L : ULift.{u} ℤ)
      (g := (Int.castRingHom R).comp ULift.ringEquiv.toRingHom) (by simpa using hLR)
  let _ : Algebra R0 R := φ0.toAlgebra
  let _ : Algebra R0[X] R[X] := Polynomial.algebra R0 R
  let _ : Algebra R0[X] (Y1CoordRing R0 L) := (y1JAlgHom R0 L h4).toRingHom.toAlgebra
  let _ : Algebra R[X] (Y1CoordRing R L) := (y1JAlgHom R L h4).toRingHom.toAlgebra
  obtain ⟨eBC, heBC⟩ := exists_y1CoordRingBaseChangeOverPolyEquiv (R := R0) (S := R) L h4 hL0
  have hd_map : algebraMap R0[X] R[X] (X * (X - 1728)) = (X * (X - 1728) : R[X]) := by
    change Polynomial.map (algebraMap R0 R) (X * (X - 1728)) = _
    simp
  exact etale_localizationAway_baseChange (A := R0[X]) (B := Y1CoordRing R0 L)
    (A' := R[X]) (B' := Y1CoordRing R L) (X * (X - 1728)) (X * (X - 1728)) hd_map
    (y1CoordRingMap (algebraMap R0 R) L h4)
    (fun a ↦ congrArg (fun g : R0[X] →+* Y1CoordRing R L ↦ g a)
      (y1JAlgHom_naturality (algebraMap R0 R) L h4))
    eBC heBC (finite_and_etale_over_intAway.{u} L h4).2

/-- Over every field `K` in which `(L : K)` is invertible (`4 ≤ L`), `y1JAlgHom K L h4` is
injective. -/
theorem injective_y1JAlgHom (K : Type u) [Field K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLK : IsUnit (L : K)) : Function.Injective (y1JAlgHom K L h4) := by
  have hKB : ∀ b : Spec (.of K), (L : (Spec (.of K)).residueField b) ≠ 0 := fun b ↦ by
    simpa [map_natCast] using (hLK.map (algebraMap K ((Spec (.of K)).residueField b))).ne_zero
  by_cases h2 : (2 : K) ≠ 0
  · have h2u : IsUnit (2 : K) := isUnit_iff_ne_zero.mpr h2
    have h4u : IsUnit (4 : K) := by convert h2u.pow 2 using 1; norm_num
    have h4B : ∀ b : Spec (.of K), (4 : (Spec (.of K)).residueField b) ≠ 0 := fun b ↦ by
      simpa [map_ofNat] using (h4u.map (algebraMap K ((Spec (.of K)).residueField b))).ne_zero
    let B := Spec (.of K)
    let Y := EllObj.yOne B L
    let U := EllObj.yOne B 4
    have : IsAffine Y.base := isAffine_yOne_of_isUnit K L hLK
    have : IsAffine U.base := isAffine_yOne_of_isUnit K 4 h4u
    let RP := ModuliProblem.gammaOneNaiveRepresentableBy (B := B) (N := L) h4
    let RQ := ModuliProblem.gammaOneNaiveRepresentableBy (B := B) (N := 4) (le_refl 4)
    let DP := ModuliProblem.gammaOneNaiveRelRepData (B := B) (N := L)
    let DQ := ModuliProblem.gammaOneNaiveRelRepData (B := B) (N := 4)
    let V := Y.baseChangeFunctor.obj (DQ.rep Y)
    let S := DQ.tensorRepresentableBy RP
    let π₁ : V ⟶ Y := Y.baseChangeFunctorHom (DQ.rep Y)
    let π₂ : V ⟶ U := RQ.homEquiv.symm (S.homEquiv (𝟙 V)).1
    have hπ₂_eq : RQ.homEquiv π₂ = (S.homEquiv (𝟙 V)).1 := RQ.homEquiv.apply_symm_apply _
    have : MorphismProperty.RespectsIso @Etale.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : MorphismProperty.RespectsIso @Surjective.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : IsFinite π₁.base := by
      rw [EllObj.baseChangeFunctorHom_base]
      exact (DQ.hasProperty_iff.mp
        (ModuliProblem.hasProperty_isFinite_gammaOneNaiveRelRepData h4B)) Y
    have : IsAffine V.base := isAffine_of_isAffineHom π₁.base
    have : Etale π₂.base :=
      DP.mem_base_of_forget_snd RQ S π₂ hπ₂_eq
        ((DP.hasProperty_iff.mp (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData hKB)) U)
    have : Surjective π₂.base :=
      DP.mem_base_of_forget_snd RQ S π₂ hπ₂_eq
        ((DP.hasProperty_iff.mp
          (ModuliProblem.hasProperty_surjective_gammaOneNaiveRelRepData hKB)) U)
    have hπ₂_inj : Function.Injective (π₂.base.appTop).hom :=
      injective_appTop_of_etale_surjective π₂.base
    let : Algebra K[X] (Y1CoordRing K 4) := (y1JAlgHom K 4 (le_refl 4)).toRingHom.toAlgebra
    let e4 := yOneFourRingEquivY1CoordRing K h2u
    have : Module.Free K[X] (YOneFourRing K h2u) := (monic_yOneFourPoly K h2u).free_adjoinRoot
    have : Nontrivial (YOneFourRing K h2u) := by
      have hfin : Module.finrank K[X] (YOneFourRing K h2u) = 6 := by
        rw [← natDegree_yOneFourPoly K h2u]
        exact (AdjoinRoot.isAdjoinRootMonic _ (monic_yOneFourPoly K h2u)).finrank
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have h0 : Module.finrank K[X] (YOneFourRing K h2u) = 0 := Module.finrank_zero_of_subsingleton
      omega
    have hU_inj : Function.Injective (ellObjJRingHom U) := by
      rw [ellObjJRingHom_yOne K 4 (le_refl 4)]
      have heq : (y1JAlgHom K 4 (le_refl 4)).toRingHom =
          e4.toRingHom.comp (algebraMap K[X] (YOneFourRing K h2u)) := by
        apply RingHom.ext; intro p; exact (e4.commutes p).symm
      rw [heq]
      exact e4.injective.comp (FaithfulSMul.algebraMap_injective K[X] (YOneFourRing K h2u))
    have hV_inj : Function.Injective (ellObjJRingHom V) := by
      rw [← appTop_comp_ellObjJRingHom π₂]
      exact hπ₂_inj.comp hU_inj
    have hfac : (π₁.base.appTop).hom.comp (y1JAlgHom K L h4).toRingHom = ellObjJRingHom V := by
      rw [← ellObjJRingHom_yOne K L h4]
      exact appTop_comp_ellObjJRingHom π₁
    exact Function.Injective.of_comp (f := (π₁.base.appTop).hom) (by
      change Function.Injective ((π₁.base.appTop).hom.comp (y1JAlgHom K L h4).toRingHom)
      rwa [hfac])
  · push Not at h2
    have h3 : (3 : K) ≠ 0 := by
      intro h3
      have h1 : (1 : K) = 0 := by
        calc (1 : K) = 3 - 2 := by norm_num
          _ = 0 := by rw [h3, h2, sub_self]
      exact one_ne_zero h1
    have h3u : IsUnit (3 : K) := isUnit_iff_ne_zero.mpr h3
    have h3B : ∀ b : Spec (.of K), (3 : (Spec (.of K)).residueField b) ≠ 0 := fun b ↦ by
      simpa [map_ofNat] using (h3u.map (algebraMap K ((Spec (.of K)).residueField b))).ne_zero
    let B := Spec (.of K)
    let Y := EllObj.yOne B L
    let U3 := EllObj.universalLevelThree B
    have : IsAffine Y.base := isAffine_yOne_of_isUnit K L hLK
    have : IsAffine U3.base := EllObj.isAffine_prodCurve_base _ _
    let RP := ModuliProblem.gammaOneNaiveRepresentableBy (B := B) (N := L) h4
    let RQ := ModuliProblem.gammaNaiveThreeRepresentableBy B
    let DP := ModuliProblem.gammaOneNaiveRelRepData (B := B) (N := L)
    let DQ := ModuliProblem.gammaNaiveRelRepData (B := B) (N := 3)
    let V := Y.baseChangeFunctor.obj (DQ.rep Y)
    let S := DQ.tensorRepresentableBy RP
    let π₁ : V ⟶ Y := Y.baseChangeFunctorHom (DQ.rep Y)
    let π₂ : V ⟶ U3 := RQ.homEquiv.symm (S.homEquiv (𝟙 V)).1
    have hπ₂_eq : RQ.homEquiv π₂ = (S.homEquiv (𝟙 V)).1 := RQ.homEquiv.apply_symm_apply _
    have : MorphismProperty.RespectsIso @Etale.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : MorphismProperty.RespectsIso @Surjective.{u} :=
      MorphismProperty.IsStableUnderBaseChange.respectsIso
    have : IsFinite π₁.base := by
      rw [EllObj.baseChangeFunctorHom_base]
      exact (DQ.hasProperty_iff.mp (ModuliProblem.hasProperty_isFinite_gammaNaiveRelRepData h3B)) Y
    have : IsAffine V.base := isAffine_of_isAffineHom π₁.base
    have : Etale π₂.base :=
      DP.mem_base_of_forget_snd RQ S π₂ hπ₂_eq
        ((DP.hasProperty_iff.mp (ModuliProblem.hasProperty_etale_gammaOneNaiveRelRepData hKB)) U3)
    have : Surjective π₂.base :=
      DP.mem_base_of_forget_snd RQ S π₂ hπ₂_eq
        ((DP.hasProperty_iff.mp
          (ModuliProblem.hasProperty_surjective_gammaOneNaiveRelRepData hKB)) U3)
    have hπ₂_inj : Function.Injective (π₂.base.appTop).hom :=
      injective_appTop_of_etale_surjective π₂.base
    have hU3_inj : Function.Injective (ellObjJRingHom U3) :=
      injective_ellObjJRingHom_universalLevelThree K h3u
    have hV_inj : Function.Injective (ellObjJRingHom V) := by
      rw [← appTop_comp_ellObjJRingHom π₂]
      exact hπ₂_inj.comp hU3_inj
    have hfac : (π₁.base.appTop).hom.comp (y1JAlgHom K L h4).toRingHom = ellObjJRingHom V := by
      rw [← ellObjJRingHom_yOne K L h4]
      exact appTop_comp_ellObjJRingHom π₁
    exact Function.Injective.of_comp (f := (π₁.base.appTop).hom) (by
      change Function.Injective ((π₁.base.appTop).hom.comp (y1JAlgHom K L h4).toRingHom)
      rwa [hfac])

/-- Function field of `Y₁(L)_K` over a field `K` where `Y1CoordRing K L` is an integral domain. -/
abbrev Y1FunctionField (K : Type u) [Field K] (L : ℕ) [NeZero L] : Type u :=
  FractionRing (Y1CoordRing K L)

/-- The `j`-invariant is transcendental over `K` in `Y1FunctionField K L`
(`4 ≤ L`, `IsUnit (L : K)`). -/
theorem transcendental_y1JInvariant (K : Type u) [Field K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (hLK : IsUnit (L : K)) :
    Transcendental K
      (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JInvariant K L)) := by
  rw [transcendental_iff_injective]
  have hcomp : Polynomial.aeval
      (algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JInvariant K L)) =
      (IsScalarTower.toAlgHom K (Y1CoordRing K L) (Y1FunctionField K L)).comp
        (y1JAlgHom K L h4) := by
    apply Polynomial.algHom_ext
    simp
  rw [hcomp]
  exact (IsFractionRing.injective (Y1CoordRing K L) (Y1FunctionField K L)).comp
    (injective_y1JAlgHom K L h4 hLK)

/-- Whenever `Y1CoordRing K L` is an integral domain (`4 ≤ L`, `IsUnit (L : K)`),
`Y1FunctionField K L` is an algebraic function field of one variable over `K`. -/
theorem isFunctionField_y1FunctionField_of_isDomain (K : Type u) [Field K] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (hLK : IsUnit (L : K)) [IsDomain (Y1CoordRing K L)] :
    TauCeti.IsFunctionField K (Y1FunctionField K L) := by
  let jF : Y1FunctionField K L :=
    algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JInvariant K L)
  have hj_tr : Transcendental K jF := transcendental_y1JInvariant K L h4 hLK
  have : FiniteDimensional K⟮jF⟯ (Y1FunctionField K L) := by
    let : Algebra K[X] (Y1CoordRing K L) := (y1JAlgHom K L h4).toRingHom.toAlgebra
    have : IsScalarTower K K[X] (Y1CoordRing K L) :=
      IsScalarTower.of_algebraMap_eq' (y1JAlgHom K L h4).comp_algebraMap.symm
    have : Module.Finite K[X] (Y1CoordRing K L) :=
      RingHom.finite_algebraMap.mp (finite_y1JAlgHom K L h4 hLK)
    obtain ⟨S, hS⟩ := Module.Finite.fg_top (R := K[X]) (M := Y1CoordRing K L)
    let T : Set (Y1FunctionField K L) :=
      algebraMap (Y1CoordRing K L) (Y1FunctionField K L) '' (S : Set (Y1CoordRing K L))
    have : Finite T := S.finite_toSet.image _
    have hint : ∀ x ∈ T, IsIntegral K⟮jF⟯ x := by
      rintro _ ⟨a, -, rfl⟩
      have ha : IsIntegral K[X] a := Algebra.IsIntegral.isIntegral a
      obtain ⟨p, hp_monic, hp_eval⟩ := ha
      let φ : K[X] →+* K⟮jF⟯ :=
        (Polynomial.aeval (IntermediateField.AdjoinSimple.gen K jF)).toRingHom
      refine ⟨p.map φ, hp_monic.map φ, ?_⟩
      have hcomp : (algebraMap K⟮jF⟯ (Y1FunctionField K L)).comp φ =
          (algebraMap (Y1CoordRing K L) (Y1FunctionField K L)).comp
            (y1JAlgHom K L h4).toRingHom := by
        apply Polynomial.ringHom_ext
        · intro c
          simp only [RingHom.comp_apply, φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_C,
            y1JAlgHom_C]
          exact IsScalarTower.algebraMap_apply K (Y1CoordRing K L) (Y1FunctionField K L) c
        · simp [φ, jF]
      have h1 := congrArg (algebraMap (Y1CoordRing K L) (Y1FunctionField K L)) hp_eval
      rw [map_zero, Polynomial.hom_eval₂] at h1
      rw [Polynomial.eval₂_map, hcomp]
      exact h1
    let E : IntermediateField K⟮jF⟯ (Y1FunctionField K L) :=
      IntermediateField.adjoin K⟮jF⟯ T
    have : FiniteDimensional K⟮jF⟯ E := IntermediateField.finiteDimensional_adjoin hint
    have hE_top : E = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := Y1CoordRing K L) z
      have hmem_A : ∀ y : Y1CoordRing K L,
          algebraMap (Y1CoordRing K L) (Y1FunctionField K L) y ∈ E := by
        intro y
        have hy : y ∈ Submodule.span K[X] (S : Set (Y1CoordRing K L)) := by rw [hS]; trivial
        refine Submodule.span_induction (p := fun y _ ↦
          algebraMap (Y1CoordRing K L) (Y1FunctionField K L) y ∈ E) ?_ ?_ ?_ ?_ hy
        · intro s hs
          exact IntermediateField.subset_adjoin _ _ ⟨s, hs, rfl⟩
        · rw [map_zero]; exact E.zero_mem
        · intro u v _ _ hu hv; rw [map_add]; exact E.add_mem hu hv
        · intro p u _ hu
          change algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JAlgHom K L h4 p * u) ∈ E
          rw [map_mul]
          refine E.mul_mem ?_ hu
          have hp_mem : algebraMap (Y1CoordRing K L) (Y1FunctionField K L) (y1JAlgHom K L h4 p) ∈
              K⟮jF⟯ := by
            induction p using Polynomial.induction_on' with
            | add p1 p2 h1 h2 => rw [map_add, map_add]; exact K⟮jF⟯.add_mem h1 h2
            | monomial n c =>
              rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, y1JAlgHom_C, y1JAlgHom_X,
                map_mul, map_pow, ← IsScalarTower.algebraMap_apply K (Y1CoordRing K L)]
              exact K⟮jF⟯.mul_mem (K⟮jF⟯.algebraMap_mem c)
                (K⟮jF⟯.pow_mem (IntermediateField.mem_adjoin_simple_self K jF) n)
          exact E.algebraMap_mem ⟨_, hp_mem⟩
      exact E.div_mem (hmem_A a) (hmem_A b)
    exact Module.Finite.equiv
      ((IntermediateField.equivOfEq hE_top).trans IntermediateField.topEquiv).toLinearEquiv
  exact TauCeti.IsFunctionField.of_finiteDimensional_adjoin hj_tr

/-- In characteristic zero, `Y1FunctionField (AlgebraicClosure ℚ) L` (`4 ≤ L`) is an algebraic
function field of one variable over `AlgebraicClosure ℚ`. -/
theorem isFunctionField_y1FunctionField_algClosure (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    let : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) := isDomain_y1CoordRing_algClosure L h4
    TauCeti.IsFunctionField (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L) := by
  let : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) := isDomain_y1CoordRing_algClosure L h4
  have hL : IsUnit (L : AlgebraicClosure ℚ) :=
    isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))
  exact isFunctionField_y1FunctionField_of_isDomain (AlgebraicClosure ℚ) L h4 hL

end GluingAndFunctionField

end PaperLib.GaloisRepresentation.ModularNewform.ModularJLine

