module

public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularRigidifier
public import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree

import Mathlib.RingTheory.IsAdjoinRoot
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.RingHom.Finite
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.NormNum
import TauCeti.AlgebraicGeometry.ModularCurve.LevelThreeLine
import TauCeti.AlgebraicGeometry.ModularCurve.Simultaneous.Projections

/-!
# Modular `j`-Line: Level-Three Rigidifier over `D(3)`

Building on `ModularRigidifier`, this module establishes the level-three rigidifier half of the
`j`-line cover theory for `Y₁(L)` (`4 ≤ L`):

1. **Cyclotomic and Hesse level-three cover**: `CyclotomicThreeRing`, `etale_levelThreeRing_away`,
   and the canonical base identification `universalLevelThreeBaseEquiv`.
2. **Finiteness and étaleness away from `3`**: `finite_and_etale_of_isUnit_three` over every
   Noetherian ring `R` in which `3` and `L` are invertible.
3. **Field injectivity on `U₃`**: `injective_ellObjJRingHom_universalLevelThree` over every field
   `K` with `IsUnit (3 : K)`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Math. Studies **108**,
  Princeton Univ. Press (1985), §§2.2, 4.7, 8.2.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Math. **349**, Springer (1973), 143–316.
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
  Opposite Polynomial TensorProduct
open TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveReduction
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveCover
open PaperLib.GaloisRepresentation.ModularNewform.ModularRigidifier

namespace PaperLib.GaloisRepresentation.ModularNewform.ModularLevelThree

universe u

/-! ### 1. Level-Three Rigidifier over Rings Where `3` Is Invertible -/

section LevelThreeModel

/-- Quadratic cyclotomic extension `R[ζ₃] := R[X] / (X² + X + 1)`. -/
private abbrev CyclotomicThreeRing (R : Type u) [CommRing R] : Type u :=
  AdjoinRoot (X ^ 2 + X + 1 : R[X])

private theorem monic_cyclotomicThreePoly (R : Type u) [CommRing R] :
    (X ^ 2 + X + 1 : R[X]).Monic := by
  have : (X ^ 2 + X + 1 : R[X]) = X ^ 2 + (X + 1) := by ring
  rw [this]
  by_cases hnt : Nontrivial R
  · refine monic_X_pow_add ?_
    exact lt_of_le_of_lt (degree_add_le _ _)
      (max_lt (by rw [degree_X]; decide) (lt_of_le_of_lt degree_one_le (by decide)))
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

private theorem etale_cyclotomicThreeRing (R : Type u) [CommRing R] (h3 : IsUnit (3 : R)) :
    Algebra.Etale R (CyclotomicThreeRing R) := by
  apply etale_adjoinRoot_of_isUnit_derivative (monic_cyclotomicThreePoly R)
  set ζ := AdjoinRoot.root (X ^ 2 + X + 1 : R[X])
  have hζ : ζ ^ 2 + ζ + 1 = 0 := by
    have h := AdjoinRoot.eval₂_root (X ^ 2 + X + 1 : R[X])
    simpa only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
      Polynomial.eval₂_one] using h
  have hd : aeval ζ (X ^ 2 + X + 1 : R[X]).derivative = 2 * ζ + 1 := by
    simp [derivative_add, derivative_pow, derivative_X, derivative_one, map_ofNat]
  rw [hd]
  refine (isUnit_pow_iff two_ne_zero).mp ?_
  have hsq : (2 * ζ + 1) ^ 2 = -(3 : CyclotomicThreeRing R) := by
    linear_combination 4 * hζ
  rw [hsq]
  simpa [map_ofNat] using (h3.map (algebraMap R (CyclotomicThreeRing R))).neg

/-- Level-three coordinate ring over `S = R[ζ₃]` viewed as an `R[j]`-algebra via `j ↦ 27 u`. -/
private noncomputable def levelThreeJRingHom (R : Type u) [CommRing R] (_h3 : IsUnit (3 : R)) :
    R[X] →+* TauCeti.LevelThreeRing (CyclotomicThreeRing R) :=
  Polynomial.eval₂RingHom
    ((algebraMap (CyclotomicThreeRing R) (TauCeti.LevelThreeRing (CyclotomicThreeRing R))).comp
      (algebraMap R (CyclotomicThreeRing R)))
    (27 * algebraMap (CyclotomicThreeRing R)[X]
      (TauCeti.LevelThreeRing (CyclotomicThreeRing R)) X)

/-- Explicit defining polynomial `T³ (T³ + 8)³ - u (T³ - 1)³` of `LevelThreeRing S`. -/
private noncomputable def levelThreePoly (S : Type u) [CommRing S] : S[X][X] :=
  X ^ 3 * (X ^ 3 + 8) ^ 3 - C X * (X ^ 3 - 1) ^ 3

private theorem monic_levelThreePoly (S : Type u) [CommRing S] : (levelThreePoly S).Monic := by
  by_cases hnt : Nontrivial S
  · have h1 : (X ^ 3 * (X ^ 3 + 8) ^ 3 : S[X][X]).Monic :=
      (monic_X_pow 3).mul ((monic_X_pow_add (by
        exact lt_of_le_of_lt degree_C_le (by decide))).pow 3)
    have h2 : (C (X : S[X]) * (X ^ 3 - 1) ^ 3 : S[X][X]).degree <
        (X ^ 3 * (X ^ 3 + 8) ^ 3 : S[X][X]).degree := by
      have hdeg1 : (X ^ 3 * (X ^ 3 + 8) ^ 3 : S[X][X]).degree = 12 := by compute_degree!
      have hdeg2 : (C (X : S[X]) * (X ^ 3 - 1) ^ 3 : S[X][X]).degree ≤ 9 := by compute_degree!
      rw [hdeg1]
      exact lt_of_le_of_lt hdeg2 (by decide)
    exact h1.sub_of_left h2
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

/-- `S[X]`-algebra equivalence `LevelThreeRing S ≃ₐ[S[X]] AdjoinRoot (levelThreePoly S)` when `3`
is invertible in `S`. -/
private noncomputable def levelThreeRingEquivAdjoinRoot (S : Type u) [CommRing S]
    (h3S : IsUnit (3 : S)) :
    TauCeti.LevelThreeRing S ≃ₐ[S[X]] AdjoinRoot (levelThreePoly S) := by
  let A := TauCeti.LevelThreeRing S
  let B := AdjoinRoot (levelThreePoly S)
  set muB := AdjoinRoot.root (levelThreePoly S)
  have hrelB : muB ^ 3 * (muB ^ 3 + 8) ^ 3 = algebraMap S[X] B X * (muB ^ 3 - 1) ^ 3 := by
    have h : aeval muB (X ^ 3 * (X ^ 3 + 8) ^ 3 - C X * (X ^ 3 - 1) ^ 3 : S[X][X]) = 0 :=
      AdjoinRoot.eval₂_root (levelThreePoly S)
    simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C, map_one, map_ofNat] at h
    exact sub_eq_zero.mp h
  have hmuB_unit : IsUnit (muB ^ 3 - 1) := by
    set d := muB ^ 3 - 1
    set u := algebraMap S[X] B X
    refine isUnit_of_mul_isUnit_left (y := -(d ^ 3 + (28 - u) * d ^ 2 + 270 * d + 972)) ?_
    convert (h3S.map (algebraMap S B)).pow 6 using 1
    rw [map_ofNat]
    linear_combination -hrelB
  let fwdS : A →ₐ[S] B := TauCeti.LevelThreeRing.lift muB hmuB_unit
  have hfwd_X : fwdS (algebraMap S[X] A X) = algebraMap S[X] B X := by
    rw [TauCeti.LevelThreeRing.lift_algebraMap_X]
    apply (hmuB_unit.pow 3).mul_right_cancel
    rw [_root_.mul_assoc, ← mul_pow (↑hmuB_unit.unit⁻¹ : B), hmuB_unit.val_inv_mul, one_pow,
      _root_.mul_one, hrelB]
  let fwd : A →ₐ[S[X]] B :=
    { toRingHom := fwdS.toRingHom
      commutes' := fun p ↦ by
        have h : fwdS.toRingHom.comp (algebraMap S[X] A) = algebraMap S[X] B := by
          apply Polynomial.ringHom_ext
          · intro s
            change fwdS (algebraMap S[X] A (C s)) = algebraMap S[X] B (C s)
            rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply S S[X] A,
              ← IsScalarTower.algebraMap_apply S S[X] B, fwdS.commutes]
          · exact hfwd_X
        exact congrArg (fun g : S[X] →+* B ↦ g p) h }
  let bwd : B →ₐ[S[X]] A :=
    AdjoinRoot.liftAlgHom (levelThreePoly S) (Algebra.ofId S[X] A)
      (TauCeti.LevelThreeRing.mu S) (by
        change aeval (TauCeti.LevelThreeRing.mu S)
          (X ^ 3 * (X ^ 3 + 8) ^ 3 - C X * (X ^ 3 - 1) ^ 3 : S[X][X]) = 0
        simp only [map_sub, map_mul, map_pow, map_add, map_one, map_ofNat, aeval_X, aeval_C]
        exact sub_eq_zero.mpr
          (TauCeti.LevelThreeRing.mu_pow_three_mul_mu_pow_three_add_eight_pow_three S))
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AdjoinRoot.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply, bwd, AdjoinRoot.liftAlgHom_root]
    exact TauCeti.LevelThreeRing.lift_mu muB hmuB_unit
  · apply TauCeti.LevelThreeRing.algHom_ext'
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change bwd (fwdS (TauCeti.LevelThreeRing.mu S)) = TauCeti.LevelThreeRing.mu S
    rw [TauCeti.LevelThreeRing.lift_mu]
    exact AdjoinRoot.liftAlgHom_root _ _ _ _

/-- `LevelThreeRing (R[ζ₃])` is étale over `R[j]` away from `j(j - 1728)` when `3` is a unit. -/
private theorem etale_levelThreeRing_away (R : Type u) [CommRing R] (h3 : IsUnit (3 : R)) :
    let φ := levelThreeJRingHom R h3
    (IsLocalization.Away.map
      (Localization.Away (X * (X - 1728) : R[X]))
      (Localization.Away (φ (X * (X - 1728))))
      φ (X * (X - 1728))).Etale := by
  let S := CyclotomicThreeRing R
  let A := TauCeti.LevelThreeRing S
  let φ := levelThreeJRingHom R h3
  have h3S : IsUnit (3 : S) := by simpa [map_ofNat] using h3.map (algebraMap R S)
  have h27S : IsUnit (27 : S) := by convert h3S.pow 3 using 1; norm_num
  let ψ : R[X] →+* S[X] := Polynomial.eval₂RingHom (C.comp (algebraMap R S)) (C (27 : S) * X)
  have hfac : (algebraMap S[X] A).comp ψ = φ := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, ψ, φ, levelThreeJRingHom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply S S[X] A]
    · simp only [RingHom.comp_apply, ψ, φ, levelThreeJRingHom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, map_mul, map_ofNat]
      rfl
  have hψ_et : ψ.Etale := by
    have : Algebra.Etale R S := etale_cyclotomicThreeRing R h3
    have hmap : (Polynomial.mapRingHom (algebraMap R S)).Etale := by
      have : Algebra.Etale R[X] (R[X] ⊗[R] S) := inferInstance
      have h1 : (algebraMap R[X] (R[X] ⊗[R] S)).Etale :=
        RingHom.etale_algebraMap.mpr inferInstance
      let eR : R[X] ⊗[R] S ≃+* S[X] :=
        (Algebra.TensorProduct.comm R R[X] S).toRingEquiv.trans
          (polyEquivTensor R S).symm.toRingEquiv
      have hcomm : eR.toRingHom.comp (algebraMap R[X] (R[X] ⊗[R] S)) =
          Polynomial.mapRingHom (algebraMap R S) := by
        apply Polynomial.ringHom_ext
        · intro r
          simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
          change (polyEquivTensor R S).symm (1 ⊗ₜ[R] C r) = C (algebraMap R S r)
          rw [polyEquivTensor_symm_apply_tmul_eq_smul, _root_.one_smul, map_C]
        · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
          change (polyEquivTensor R S).symm (1 ⊗ₜ[R] X) = X
          rw [polyEquivTensor_symm_apply_tmul_eq_smul, _root_.one_smul, map_X]
      rw [← hcomm]
      exact RingHom.Etale.stableUnderComposition _ _ h1
        (RingHom.Etale.of_bijective eR.bijective)
    let scale : S[X] ≃ₐ[S] S[X] := AlgEquiv.ofAlgHom
      (Polynomial.aeval (C (27 : S) * X))
      (Polynomial.aeval (C (↑h27S.unit⁻¹ : S) * X))
      (Polynomial.algHom_ext (by
        simp [← _root_.mul_assoc, ← C_mul, _root_.one_mul]))
      (Polynomial.algHom_ext (by
        simp [← _root_.mul_assoc, ← C_mul, _root_.one_mul]))
    have hcomp : scale.toRingHom.comp (Polynomial.mapRingHom (algebraMap R S)) = ψ := by
      apply Polynomial.ringHom_ext
      · intro r; simp [scale, ψ]
      · simp [scale, ψ]
    rw [← hcomp]
    exact RingHom.Etale.stableUnderComposition _ _ hmap
      (RingHom.Etale.of_bijective scale.bijective)
  let dR : R[X] := X * (X - 1728)
  let dS : S[X] := ψ dR
  have hS_et : (IsLocalization.Away.map (Localization.Away dS)
      (Localization.Away (algebraMap S[X] A dS)) (algebraMap S[X] A) dS).Etale := by
    let eAdj : A ≃ₐ[S[X]] AdjoinRoot (levelThreePoly S) := levelThreeRingEquivAdjoinRoot S h3S
    let B := AdjoinRoot (levelThreePoly S)
    set mu := AdjoinRoot.root (levelThreePoly S)
    set u := algebraMap S[X] B X
    set j := (27 : B) * u
    have hrel : mu ^ 3 * (mu ^ 3 + 8) ^ 3 = u * (mu ^ 3 - 1) ^ 3 := by
      have h : aeval mu (X ^ 3 * (X ^ 3 + 8) ^ 3 - C X * (X ^ 3 - 1) ^ 3 : S[X][X]) = 0 :=
        AdjoinRoot.eval₂_root (levelThreePoly S)
      simp only [map_sub, map_mul, map_pow, map_add, aeval_X, aeval_C, map_one, map_ofNat] at h
      exact sub_eq_zero.mp h
    have hderiv : aeval mu (levelThreePoly S).derivative * (mu ^ 3 - 1) =
        3 * mu ^ 2 * (mu ^ 3 + 8) ^ 2 * (mu ^ 6 - 20 * mu ^ 3 - 8) := by
      have hdp : (levelThreePoly S).derivative =
          3 * X ^ 2 * (X ^ 3 + 8) ^ 3 + X ^ 3 * (3 * (X ^ 3 + 8) ^ 2 * (3 * X ^ 2)) -
            C X * (3 * (X ^ 3 - 1) ^ 2 * (3 * X ^ 2)) := by
        dsimp only [levelThreePoly]
        simp only [derivative_sub, derivative_mul, derivative_pow, derivative_add, derivative_X,
          derivative_C, derivative_one, derivative_ofNat, Nat.cast_ofNat, map_ofNat]
        ring
      rw [hdp]
      simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat, aeval_X, aeval_C]
      linear_combination 9 * mu ^ 2 * hrel
    set c4 := 9 * mu * (mu ^ 3 + 8)
    set c6 := -27 * (mu ^ 6 - 20 * mu ^ 3 - 8)
    set Δ := 27 * (mu ^ 3 - 1) ^ 3
    have hc4_cube : c4 ^ 3 = j * Δ := by
      dsimp [c4, j, Δ]; linear_combination 729 * hrel
    have hc6_sq : c6 ^ 2 = (j - 1728) * Δ := by
      have hid : c4 ^ 3 - c6 ^ 2 = 1728 * Δ := by dsimp [c4, c6, Δ]; ring
      linear_combination hc4_cube - hid
    have hQ : (2187 : B) * (aeval mu (levelThreePoly S).derivative * (mu ^ 3 - 1)) =
        -3 * c4 ^ 2 * c6 := by
      rw [hderiv]; dsimp [c4, c6]; ring
    have hpow6 : ((2187 : B) * (aeval mu (levelThreePoly S).derivative *
        (mu ^ 3 - 1))) ^ 6 = 729 * j ^ 4 * (j - 1728) ^ 3 * Δ ^ 7 := by
      rw [hQ]
      calc (-3 * c4 ^ 2 * c6) ^ 6 = 729 * (c4 ^ 3) ^ 4 * (c6 ^ 2) ^ 3 := by ring
        _ = 729 * (j * Δ) ^ 4 * ((j - 1728) * Δ) ^ 3 := by rw [hc4_cube, hc6_sq]
        _ = 729 * j ^ 4 * (j - 1728) ^ 3 * Δ ^ 7 := by ring
    have h3B : IsUnit (3 : B) := by simpa [map_ofNat] using h3S.map (algebraMap S B)
    have h729 : IsUnit (729 : B) := by convert h3B.pow 6 using 1; norm_num
    have hmu_unit : IsUnit (mu ^ 3 - 1) := by
      set d := mu ^ 3 - 1
      refine isUnit_of_mul_isUnit_left (y := -(d ^ 3 + (28 - u) * d ^ 2 + 270 * d + 972)) ?_
      convert h3B.pow 6 using 1
      linear_combination -hrel
    have hΔ_unit : IsUnit Δ := by
      dsimp [Δ]
      exact (by convert h3B.pow 3 using 1; norm_num : IsUnit (27 : B)).mul (hmu_unit.pow 3)
    have hdS_eq : algebraMap S[X] B (dS ^ 4) = j ^ 4 * (j - 1728) ^ 4 := by
      have h1 : algebraMap S[X] B dS = j * (j - 1728) := by
        have h2 : eAdj (algebraMap S[X] A dS) = algebraMap S[X] B dS := eAdj.commutes dS
        rw [← h2]
        have h3 : algebraMap S[X] A dS =
            (27 * algebraMap S[X] A X) * (27 * algebraMap S[X] A X - 1728) := by
          change ((algebraMap S[X] A).comp ψ) (X * (X - 1728)) = _
          rw [hfac]
          simp only [φ, levelThreeJRingHom, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul,
            Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_ofNat]
          rfl
        rw [h3]
        simp only [map_mul, map_sub, map_ofNat, eAdj.commutes, j, u]
        rfl
      rw [map_pow, h1]; ring
    have hB_et : (IsLocalization.Away.map (Localization.Away dS)
        (Localization.Away (algebraMap S[X] B dS)) (algebraMap S[X] B) dS).Etale := by
      refine etale_localizationAway_adjoinRoot_of_dvd_pow (monic_levelThreePoly S) dS (n := 4)
        (u := ((2187 : B) ^ 6 * aeval mu (levelThreePoly S).derivative ^ 5 *
          (mu ^ 3 - 1) ^ 6) * (↑h729.unit⁻¹ : B) * (↑(hΔ_unit.pow 7).unit⁻¹ : B) * (j - 1728)) ?_
      rw [hdS_eq]
      have hinv1 := h729.mul_val_inv
      have hinv2 := (hΔ_unit.pow 7).mul_val_inv
      have hlhs : aeval mu (levelThreePoly S).derivative *
          ((2187 : B) ^ 6 * aeval mu (levelThreePoly S).derivative ^ 5 *
            (mu ^ 3 - 1) ^ 6) =
          ((2187 : B) * (aeval mu (levelThreePoly S).derivative * (mu ^ 3 - 1))) ^ 6 := by
        ring
      calc aeval mu (levelThreePoly S).derivative *
            (((2187 : B) ^ 6 * aeval mu (levelThreePoly S).derivative ^ 5 *
              (mu ^ 3 - 1) ^ 6) * (↑h729.unit⁻¹ : B) * (↑(hΔ_unit.pow 7).unit⁻¹ : B) *
              (j - 1728))
          = ((2187 : B) * (aeval mu (levelThreePoly S).derivative * (mu ^ 3 - 1))) ^ 6 *
              (↑h729.unit⁻¹ : B) * (↑(hΔ_unit.pow 7).unit⁻¹ : B) * (j - 1728) := by
                rw [← hlhs]; ring
        _ = (729 * j ^ 4 * (j - 1728) ^ 3 * Δ ^ 7) *
              (↑h729.unit⁻¹ : B) * (↑(hΔ_unit.pow 7).unit⁻¹ : B) * (j - 1728) := by rw [hpow6]
        _ = j ^ 4 * (j - 1728) ^ 4 * (729 * (↑h729.unit⁻¹ : B)) *
              (Δ ^ 7 * (↑(hΔ_unit.pow 7).unit⁻¹ : B)) := by ring
        _ = j ^ 4 * (j - 1728) ^ 4 := by rw [hinv1, hinv2, _root_.mul_one, _root_.mul_one]
    let eLoc : Localization.Away (algebraMap S[X] B dS) ≃+*
        Localization.Away (algebraMap S[X] A dS) :=
      IsLocalization.ringEquivOfRingEquiv
        (M := Submonoid.powers (algebraMap S[X] B dS))
        (T := Submonoid.powers (algebraMap S[X] A dS))
        _ _ eAdj.symm.toRingEquiv (by
          ext x
          simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
          constructor
          · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
            exact ⟨n, by
              rw [map_pow]
              change _ = eAdj.symm (algebraMap S[X] B dS) ^ n
              rw [eAdj.symm.commutes]⟩
          · rintro ⟨n, rfl⟩
            exact ⟨_, ⟨n, rfl⟩, by
              rw [map_pow]
              change eAdj.symm (algebraMap S[X] B dS) ^ n = _
              rw [eAdj.symm.commutes]⟩)
    have hcommB : eLoc.toRingHom.comp
        (IsLocalization.Away.map (Localization.Away dS)
          (Localization.Away (algebraMap S[X] B dS)) (algebraMap S[X] B) dS) =
        IsLocalization.Away.map (Localization.Away dS)
          (Localization.Away (algebraMap S[X] A dS)) (algebraMap S[X] A) dS := by
      apply IsLocalization.ringHom_ext (Submonoid.powers dS)
      apply RingHom.ext
      intro p
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        IsLocalization.Away.map, IsLocalization.map_eq, eLoc]
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      congr 1
      exact eAdj.symm.commutes p
    rw [← hcommB]
    exact RingHom.Etale.stableUnderComposition _ _ hB_et
      (RingHom.Etale.of_bijective eLoc.bijective)
  have hψ_loc : (IsLocalization.Away.map (Localization.Away dR)
      (Localization.Away dS) ψ dR).Etale :=
    RingHom.Etale.isStableUnderBaseChange.localizationPreserves.away ψ dR _ _ hψ_et
  let eA := IsLocalization.ringEquivOfRingEquiv (M := Submonoid.powers (φ dR))
    (T := Submonoid.powers (algebraMap S[X] A dS))
    (Localization.Away (φ dR))
    (Localization.Away (algebraMap S[X] A dS)) (RingEquiv.refl A) (by
      have : algebraMap S[X] A dS = φ dR := congrArg (fun g : R[X] →+* A ↦ g dR) hfac
      rw [this]; ext; simp; rfl)
  have hcomp_loc :
      (IsLocalization.Away.map (Localization.Away dS)
          (Localization.Away (algebraMap S[X] A dS)) (algebraMap S[X] A) dS).comp
        (IsLocalization.Away.map (Localization.Away dR) (Localization.Away dS) ψ dR) =
      eA.toRingHom.comp
        (IsLocalization.Away.map (Localization.Away dR) (Localization.Away (φ dR)) φ dR) := by
    apply IsLocalization.ringHom_ext (Submonoid.powers dR)
    apply RingHom.ext
    intro p
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      IsLocalization.Away.map, IsLocalization.map_eq, eA, IsLocalization.ringEquivOfRingEquiv_eq]
    exact congrArg (fun g : R[X] →+* A ↦ algebraMap A _ (g p)) hfac
  have hcomp_et : ((IsLocalization.Away.map (Localization.Away dS)
        (Localization.Away (algebraMap S[X] A dS)) (algebraMap S[X] A) dS).comp
      (IsLocalization.Away.map (Localization.Away dR) (Localization.Away dS) ψ dR)).Etale :=
    RingHom.Etale.stableUnderComposition _ _ hψ_loc hS_et
  rw [hcomp_loc] at hcomp_et
  have hcancel : eA.symm.toRingHom.comp
      (eA.toRingHom.comp
        (IsLocalization.Away.map (Localization.Away dR) (Localization.Away (φ dR)) φ dR)) =
      IsLocalization.Away.map (Localization.Away dR) (Localization.Away (φ dR)) φ dR := by
    ext x
    exact eA.symm_apply_apply _
  change (IsLocalization.Away.map (Localization.Away dR) (Localization.Away (φ dR)) φ dR).Etale
  rw [← hcancel]
  exact RingHom.Etale.stableUnderComposition _ _ hcomp_et
    (RingHom.Etale.of_bijective eA.symm.bijective)


/-- `Γ((EllObj.universalLevelThree (Spec R)).base, ⊤)` is canonically `R[j]`-isomorphic to
`LevelThreeRing (R[ζ₃])` whenever `3` is invertible in `R`. -/
private theorem exists_universalLevelThreeBaseEquiv (R : Type u) [CommRing R]
    (h3 : IsUnit (3 : R)) :
    let S := CyclotomicThreeRing R
    ∃ e : Γ((EllObj.universalLevelThree (Spec (.of R))).base, ⊤) ≃+* TauCeti.LevelThreeRing S,
      e.toRingHom.comp (ellObjJRingHom (EllObj.universalLevelThree (Spec (.of R)))) =
        levelThreeJRingHom R h3 := by
  let S := CyclotomicThreeRing R
  let A := TauCeti.LevelThreeRing S
  let U3 := EllObj.universalLevelThree (Spec (.of R))
  have : IsAffine U3.base := EllObj.isAffine_prodCurve_base _ _
  have h3S : IsUnit (3 : S) := by simpa [map_ofNat] using h3.map (algebraMap R S)
  let B := ULift.{u} WeierstrassCurve.UniversalLevelThree.Ring
  let eB : B ≃+* WeierstrassCurve.UniversalLevelThree.Ring := ULift.ringEquiv
  let G := Γ(U3.base, ⊤)
  let rToG : R →+* G :=
    ((prod.fst : Spec (.of R) ⨯ Spec (.of B) ⟶ Spec (.of R)).appTop).hom.comp
      (Scheme.ΓSpecIso (.of R)).inv.hom
  let bToG : B →+* G :=
    ((prod.snd : Spec (.of R) ⨯ Spec (.of B) ⟶ Spec (.of B)).appTop).hom.comp
      (Scheme.ΓSpecIso (.of B)).inv.hom
  let rToA : R →+* A := (algebraMap S A).comp (algebraMap R S)
  have hζS : (AdjoinRoot.root (X ^ 2 + X + 1 : R[X])) ^ 2 +
      AdjoinRoot.root (X ^ 2 + X + 1 : R[X]) + 1 = 0 := by
    have h : aeval (AdjoinRoot.root (X ^ 2 + X + 1 : R[X])) (X ^ 2 + X + 1 : R[X]) = 0 :=
      AdjoinRoot.eval₂_root (X ^ 2 + X + 1 : R[X])
    simpa only [map_add, map_pow, aeval_X, map_one] using h
  have hEllA : (WeierstrassCurve.levelThreeNormalForm (TauCeti.LevelThreeRing.mu S)).IsElliptic :=
    (WeierstrassCurve.isElliptic_levelThreeNormalForm_iff _).mpr
      ⟨by simpa [map_ofNat] using h3S.map (algebraMap S A),
        TauCeti.LevelThreeRing.isUnit_mu_pow_three_sub_one S h3S⟩
  have hΔA : IsUnit (WeierstrassCurve.levelThreeNormalForm (TauCeti.LevelThreeRing.mu S)).Δ :=
    WeierstrassCurve.isUnit_Δ (W := WeierstrassCurve.levelThreeNormalForm _)
  have hζA : (algebraMap S A (AdjoinRoot.root (X ^ 2 + X + 1 : R[X]))) ^ 2 +
      algebraMap S A (AdjoinRoot.root (X ^ 2 + X + 1 : R[X])) + 1 = 0 := by
    have h := congrArg (algebraMap S A) hζS
    simpa only [map_add, map_pow, map_one, map_zero] using h
  let bToA : B →+* A :=
    (WeierstrassCurve.UniversalLevelThree.lift hΔA hζA).comp eB.toRingHom
  let specAToU3 : Spec (.of A) ⟶ U3.base :=
    prod.lift (Spec.map (CommRingCat.ofHom rToA)) (Spec.map (CommRingCat.ofHom bToA))
  let fwd : G →+* A := (Scheme.ΓSpecIso (.of A)).hom.hom.comp specAToU3.appTop.hom
  have hfwd_r : fwd.comp rToG = rToA := by
    ext r
    change (Scheme.ΓSpecIso (.of A)).hom.hom
        (((prod.fst : Spec (.of R) ⨯ Spec (.of B) ⟶ Spec (.of R)).appTop ≫
          specAToU3.appTop).hom ((Scheme.ΓSpecIso (.of R)).inv.hom r)) = rToA r
    rw [← Scheme.Hom.comp_appTop, prod.lift_fst]
    have hnat : ((Spec.map (CommRingCat.ofHom rToA)).appTop).hom
        ((Scheme.ΓSpecIso (.of R)).inv.hom r) = (Scheme.ΓSpecIso (.of A)).inv.hom (rToA r) :=
      (congrArg (fun g : CommRingCat.of R ⟶ _ ↦ g.hom r)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom rToA))).symm
    rw [hnat]
    exact congrArg (fun g : CommRingCat.of A ⟶ _ ↦ g.hom (rToA r))
      (Scheme.ΓSpecIso (.of A)).inv_hom_id
  have hfwd_b : fwd.comp bToG = bToA := by
    ext b
    change (Scheme.ΓSpecIso (.of A)).hom.hom
        (((prod.snd : Spec (.of R) ⨯ Spec (.of B) ⟶ Spec (.of B)).appTop ≫
          specAToU3.appTop).hom ((Scheme.ΓSpecIso (.of B)).inv.hom b)) = bToA b
    rw [← Scheme.Hom.comp_appTop, prod.lift_snd]
    have hnat : ((Spec.map (CommRingCat.ofHom bToA)).appTop).hom
        ((Scheme.ΓSpecIso (.of B)).inv.hom b) = (Scheme.ΓSpecIso (.of A)).inv.hom (bToA b) :=
      (congrArg (fun g : CommRingCat.of B ⟶ _ ↦ g.hom b)
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom bToA))).symm
    rw [hnat]
    exact congrArg (fun g : CommRingCat.of A ⟶ _ ↦ g.hom (bToA b))
      (Scheme.ΓSpecIso (.of A)).inv_hom_id
  let : Algebra R G := rToG.toAlgebra
  let sToG : S →ₐ[R] G :=
    AdjoinRoot.liftAlgHom (X ^ 2 + X + 1 : R[X]) (Algebra.ofId R G)
      (bToG (eB.symm WeierstrassCurve.UniversalLevelThree.rootOfUnity)) (by
        change aeval (bToG (eB.symm WeierstrassCurve.UniversalLevelThree.rootOfUnity))
          (X ^ 2 + X + 1 : R[X]) = 0
        simp only [map_add, map_pow, aeval_X, map_one]
        have h := congrArg (bToG.comp eB.symm.toRingHom)
          WeierstrassCurve.UniversalLevelThree.rootOfUnity_sq_add_rootOfUnity_add_one
        simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          map_add, map_pow, map_one, map_zero] using h)
  let : Algebra S G := sToG.toRingHom.toAlgebra
  have hparam_unit : IsUnit (bToG (eB.symm WeierstrassCurve.UniversalLevelThree.parameter) ^ 3 -
      (1 : G)) := by
    have hu : IsUnit (WeierstrassCurve.UniversalLevelThree.parameter ^ 3 - 1) := by
      have h := WeierstrassCurve.UniversalLevelThree.curve.isUnit_Δ
      rw [WeierstrassCurve.UniversalLevelThree.curve_eq] at h
      exact ((WeierstrassCurve.isElliptic_levelThreeNormalForm_iff _).mp ⟨h⟩).2
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      map_sub, map_pow, map_one] using hu.map (bToG.comp eB.symm.toRingHom)
  let bwdS : A →ₐ[S] G :=
    TauCeti.LevelThreeRing.lift (R := S)
      (bToG (eB.symm WeierstrassCurve.UniversalLevelThree.parameter)) hparam_unit
  let bwd : A →+* G := bwdS.toRingHom
  have hbwd_r : bwd.comp rToA = rToG := by
    ext r
    change bwdS (algebraMap S A (algebraMap R S r)) = rToG r
    rw [bwdS.commutes]
    exact sToG.commutes r
  have hbwd_b : bwd.comp bToA = bToG := by
    have hring : (bwd.comp (WeierstrassCurve.UniversalLevelThree.lift hΔA hζA)) =
        bToG.comp eB.symm.toRingHom := by
      apply WeierstrassCurve.UniversalLevelThree.Ring.ringHom_ext
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          WeierstrassCurve.UniversalLevelThree.lift_parameter, bwd]
        exact TauCeti.LevelThreeRing.lift_mu _ hparam_unit
      · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          WeierstrassCurve.UniversalLevelThree.lift_rootOfUnity, bwd]
        change bwdS (algebraMap S A (AdjoinRoot.root _)) = _
        rw [bwdS.commutes]
        exact AdjoinRoot.liftAlgHom_root _ _ _ _
    ext b
    have hb := congrArg (fun g : WeierstrassCurve.UniversalLevelThree.Ring →+* G ↦ g (eB b)) hring
    simpa only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, bToA,
      eB.symm_apply_apply] using hb
  have hfg : fwd.comp bwd = RingHom.id A := by
    let f1 : A →ₐ[S] A :=
      { toRingHom := fwd.comp bwd
        commutes' := fun s ↦ by
          change fwd (bwdS (algebraMap S A s)) = algebraMap S A s
          rw [bwdS.commutes]
          induction s using AdjoinRoot.induction_on with
          | ih p =>
            have hp : AdjoinRoot.mk (X ^ 2 + X + 1 : R[X]) p = aeval (AdjoinRoot.root _) p :=
              (AdjoinRoot.aeval_eq p).symm
            rw [hp]
            clear hp
            induction p using Polynomial.induction_on' with
            | add p1 p2 h1 h2 => simp only [map_add, h1, h2]
            | monomial n r =>
              simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]
              congr 1
              · change fwd (sToG (algebraMap R S r)) = rToA r
                rw [sToG.commutes]
                exact congrArg (fun g : R →+* A ↦ g r) hfwd_r
              · congr 1
                change fwd (sToG (AdjoinRoot.root _)) = _
                rw [AdjoinRoot.liftAlgHom_root]
                have h := congrArg (fun g : B →+* A ↦
                  g (eB.symm WeierstrassCurve.UniversalLevelThree.rootOfUnity)) hfwd_b
                simpa only [RingHom.comp_apply, bToA, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
                  eB.apply_symm_apply, WeierstrassCurve.UniversalLevelThree.lift_rootOfUnity]
                  using h }
    have hmu : f1 (TauCeti.LevelThreeRing.mu S) = TauCeti.LevelThreeRing.mu S := by
      change fwd (bwdS (TauCeti.LevelThreeRing.mu S)) = _
      rw [TauCeti.LevelThreeRing.lift_mu]
      have h := congrArg (fun g : B →+* A ↦
        g (eB.symm WeierstrassCurve.UniversalLevelThree.parameter)) hfwd_b
      simpa only [RingHom.comp_apply, bToA, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        eB.apply_symm_apply, WeierstrassCurve.UniversalLevelThree.lift_parameter] using h
    exact congrArg AlgHom.toRingHom (TauCeti.LevelThreeRing.algHom_ext
      (φ := f1) (ψ := AlgHom.id S A)
      (hmu.symm ▸ TauCeti.LevelThreeRing.isUnit_mu_pow_three_sub_one S h3S) hmu)
  have hgf : bwd.comp fwd = RingHom.id G := by
    let u3ToSpecA : U3.base ⟶ Spec (.of A) :=
      U3.base.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom bwd)
    have hcomp_id : u3ToSpecA ≫ specAToU3 = 𝟙 U3.base := by
      apply prod.hom_ext
      · rw [Category.assoc, prod.lift_fst, Category.id_comp, Category.assoc, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, hbwd_r]
        change U3.base.toSpecΓ ≫
            Spec.map ((Scheme.ΓSpecIso (.of R)).inv ≫ (prod.fst : U3.base ⟶ Spec (.of R)).appTop) =
          prod.fst
        rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
          ← Scheme.isoSpec_Spec_inv, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
      · rw [Category.assoc, prod.lift_snd, Category.id_comp, Category.assoc, ← Spec.map_comp,
          ← CommRingCat.ofHom_comp, hbwd_b]
        change U3.base.toSpecΓ ≫
            Spec.map ((Scheme.ΓSpecIso (.of B)).inv ≫ (prod.snd : U3.base ⟶ Spec (.of B)).appTop) =
          prod.snd
        rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality, Category.assoc,
          ← Scheme.isoSpec_Spec_inv, Scheme.toSpecΓ_isoSpec_inv, Category.comp_id]
    have happ := congrArg Scheme.Hom.appTop hcomp_id
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at happ
    ext g
    have hg := congrArg (fun k : Γ(U3.base, ⊤) ⟶ Γ(U3.base, ⊤) ↦ k.hom g) happ
    simp only [CommRingCat.comp_apply, CommRingCat.id_apply, u3ToSpecA, Scheme.Hom.comp_appTop]
      at hg
    have hnat : (U3.base.isoSpec.hom.appTop).hom
        (((Spec.map (CommRingCat.ofHom bwd)).appTop).hom
          ((Scheme.ΓSpecIso (.of A)).inv.hom (fwd g))) =
        (U3.base.isoSpec.hom.appTop).hom
          ((Scheme.ΓSpecIso (.of G)).inv.hom (bwd (fwd g))) := by
      have h := congrArg (fun k : CommRingCat.of A ⟶ _ ↦
        (U3.base.isoSpec.hom.appTop).hom (k.hom (fwd g)))
        (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom bwd))
      exact h.symm
    have hspec : (U3.base.isoSpec.hom.appTop).hom
        ((Scheme.ΓSpecIso (.of G)).inv.hom (bwd (fwd g))) = bwd (fwd g) := by
      have h1 : (Scheme.ΓSpecIso (.of G)).inv ≫ U3.base.isoSpec.hom.appTop = 𝟙 _ := by
        change (Scheme.ΓSpecIso Γ(U3.base, ⊤)).inv ≫ U3.base.toSpecΓ.appTop = 𝟙 _
        rw [Scheme.toSpecΓ_appTop, Iso.inv_hom_id]
      exact congrArg (fun k : Γ(U3.base, ⊤) ⟶ Γ(U3.base, ⊤) ↦ k.hom (bwd (fwd g))) h1
    have hinv : (Scheme.ΓSpecIso (.of A)).inv.hom (fwd g) = specAToU3.appTop.hom g := by
      change (Scheme.ΓSpecIso (.of A)).inv.hom ((Scheme.ΓSpecIso (.of A)).hom.hom _) = _
      exact congrArg (fun k : Γ(Spec (.of A), ⊤) ⟶ _ ↦ k.hom (specAToU3.appTop.hom g))
        (Scheme.ΓSpecIso (.of A)).hom_inv_id
    change bwd (fwd g) = g
    rw [← hspec, ← hnat, hinv]
    exact hg
  refine ⟨RingEquiv.ofRingHom fwd bwd hfg hgf, ?_⟩
  apply Polynomial.ringHom_ext
  · intro r
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.ofRingHom_apply, levelThreeJRingHom, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C]
    rw [ellObjJRingHom_C]
    exact congrArg (fun g : R →+* A ↦ g r) hfwd_r
  · simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      RingEquiv.ofRingHom_apply, levelThreeJRingHom, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X]
    rw [ellObjJRingHom_X]
    have hj_prod : U3.curve.j = bToG (eB.symm WeierstrassCurve.UniversalLevelThree.curve.j) := by
      have h1 := EllipticCurveGeom.appTop_j_of_isPullback
        (EllObj.isPullback_prodCurveProj (Spec (.of R)) UniversalLevelThree.curveGeom.{u})
        (EllObj.zero_prodCurveProj (Spec (.of R)) UniversalLevelThree.curveGeom.{u})
      rw [← h1]
      change ((prod.snd : Spec (.of R) ⨯ Spec (.of B) ⟶ Spec (.of B)).appTop).hom _ =
        ((prod.snd : Spec (.of R) ⨯ Spec (.of B) ⟶ Spec (.of B)).appTop).hom _
      congr 1
      have h2 := WeierstrassCurve.j_toEllipticCurveGeom
        WeierstrassCurve.UniversalLevelThree.curveULift.{u}
      change UniversalLevelThree.curveGeom.{u}.j = _
      have h3j : WeierstrassCurve.UniversalLevelThree.curveULift.{u}.j =
          eB.symm WeierstrassCurve.UniversalLevelThree.curve.j := by
        have hmap := WeierstrassCurve.UniversalLevelThree.curveULift_eq.{u}
        have hΔ : WeierstrassCurve.UniversalLevelThree.curveULift.{u}.Δ =
            eB.symm WeierstrassCurve.UniversalLevelThree.curve.Δ := by
          rw [hmap, WeierstrassCurve.map_Δ]; rfl
        have hc4 : WeierstrassCurve.UniversalLevelThree.curveULift.{u}.c₄ =
            eB.symm WeierstrassCurve.UniversalLevelThree.curve.c₄ := by
          rw [hmap, WeierstrassCurve.map_c₄]; rfl
        have hinv_u : (↑WeierstrassCurve.UniversalLevelThree.curveULift.{u}.Δ'⁻¹ : B) *
            WeierstrassCurve.UniversalLevelThree.curveULift.{u}.Δ = 1 := by
          have h := WeierstrassCurve.UniversalLevelThree.curveULift.{u}.Δ'.inv_mul
          rwa [WeierstrassCurve.coe_Δ'] at h
        have hinv_c : (↑WeierstrassCurve.UniversalLevelThree.curve.Δ'⁻¹ :
            WeierstrassCurve.UniversalLevelThree.Ring) *
            WeierstrassCurve.UniversalLevelThree.curve.Δ = 1 := by
          have h := WeierstrassCurve.UniversalLevelThree.curve.Δ'.inv_mul
          rwa [WeierstrassCurve.coe_Δ'] at h
        apply WeierstrassCurve.UniversalLevelThree.curveULift.{u}.isUnit_Δ.mul_right_cancel
        rw [WeierstrassCurve.j, _root_.mul_assoc,
          mul_comm _ WeierstrassCurve.UniversalLevelThree.curveULift.{u}.Δ, ← _root_.mul_assoc,
          hinv_u, _root_.one_mul, hΔ, hc4, ← map_mul, ← map_pow]
        congr 1
        rw [WeierstrassCurve.j, _root_.mul_assoc,
          mul_comm _ WeierstrassCurve.UniversalLevelThree.curve.Δ, ← _root_.mul_assoc,
          hinv_c, _root_.one_mul]
      rw [← h3j]
      exact h2
    rw [show (EllObj.universalLevelThree (Spec (.of R))).curve.j = U3.curve.j from rfl, hj_prod]
    have hbj := congrArg (fun g : B →+* A ↦
      g (eB.symm WeierstrassCurve.UniversalLevelThree.curve.j)) hfwd_b
    rw [RingHom.comp_apply] at hbj
    rw [hbj]
    simp only [bToA, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
      eB.apply_symm_apply, ← WeierstrassCurve.map_j, WeierstrassCurve.UniversalLevelThree.map_lift]
    let W := WeierstrassCurve.levelThreeNormalForm (TauCeti.LevelThreeRing.mu S)
    have hinv_W : (↑W.Δ'⁻¹ : A) * W.Δ = 1 := by
      have h := W.Δ'.inv_mul
      rwa [WeierstrassCurve.coe_Δ'] at h
    apply hΔA.mul_right_cancel
    change W.j * W.Δ = 27 * algebraMap S[X] A X * W.Δ
    rw [WeierstrassCurve.j, _root_.mul_assoc, mul_comm _ W.Δ, ← _root_.mul_assoc,
      hinv_W, _root_.one_mul]
    simp only [W, WeierstrassCurve.levelThreeNormalForm_c₄, WeierstrassCurve.levelThreeNormalForm_Δ]
    have hrel := TauCeti.LevelThreeRing.mu_pow_three_mul_mu_pow_three_add_eight_pow_three S
    linear_combination 729 * hrel

/-- Over a Noetherian ring `R` with `IsUnit (3 : R)` and `IsUnit (L : R)` (`4 ≤ L`),
`y1JAlgHom R L h4` is finite and étale away from `X * (X - 1728)`. -/
theorem finite_and_etale_of_isUnit_three (R : Type u) [CommRing R] [IsNoetherianRing R]
    (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (h3 : IsUnit (3 : R)) (hLR : IsUnit (L : R)) :
    (y1JAlgHom R L h4).toRingHom.Finite ∧
    (IsLocalization.Away.map
      (Localization.Away (X * (X - 1728) : R[X]))
      (Localization.Away (y1JAlgHom R L h4 (X * (X - 1728))))
      (y1JAlgHom R L h4).toRingHom (X * (X - 1728))).Etale := by
  have h3B : ∀ b : Spec (.of R), (3 : (Spec (.of R)).residueField b) ≠ 0 := fun b ↦ by
    simpa [map_ofNat] using (h3.map (algebraMap R ((Spec (.of R)).residueField b))).ne_zero
  let S := CyclotomicThreeRing R
  let A := TauCeti.LevelThreeRing S
  let U3 := EllObj.universalLevelThree (Spec (.of R))
  have : IsAffine U3.base := EllObj.isAffine_prodCurve_base _ _
  obtain ⟨e3, he3⟩ := exists_universalLevelThreeBaseEquiv R h3
  have hUfin : (ellObjJRingHom U3).Finite := by
    have h27S : IsUnit (27 : S) := by
      have h3S : IsUnit (3 : S) := by simpa [map_ofNat] using h3.map (algebraMap R S)
      convert h3S.pow 3 using 1; norm_num
    let ψ : R[X] →+* S[X] := Polynomial.eval₂RingHom (C.comp (algebraMap R S)) (C (27 : S) * X)
    have hfac : (algebraMap S[X] A).comp ψ = levelThreeJRingHom R h3 := by
      apply Polynomial.ringHom_ext
      · intro r
        simp only [RingHom.comp_apply, ψ, levelThreeJRingHom, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_C]
        rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply S S[X] A]
      · simp only [RingHom.comp_apply, ψ, levelThreeJRingHom, Polynomial.coe_eval₂RingHom,
          Polynomial.eval₂_X, map_mul, map_ofNat]
        rfl
    have hψ_fin : ψ.Finite := by
      have : Module.Finite R S := (monic_cyclotomicThreePoly R).finite_adjoinRoot
      have hmap : (Polynomial.mapRingHom (algebraMap R S)).Finite := by
        have : Module.Finite R[X] (R[X] ⊗[R] S) := inferInstance
        have h1 : (algebraMap R[X] (R[X] ⊗[R] S)).Finite :=
          RingHom.finite_algebraMap.mpr inferInstance
        let eR : R[X] ⊗[R] S ≃+* S[X] :=
          (Algebra.TensorProduct.comm R R[X] S).toRingEquiv.trans
            (polyEquivTensor R S).symm.toRingEquiv
        have hcomm : eR.toRingHom.comp (algebraMap R[X] (R[X] ⊗[R] S)) =
            Polynomial.mapRingHom (algebraMap R S) := by
          apply Polynomial.ringHom_ext
          · intro r
            simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C]
            change (polyEquivTensor R S).symm (1 ⊗ₜ[R] C r) = C (algebraMap R S r)
            rw [polyEquivTensor_symm_apply_tmul_eq_smul, _root_.one_smul, map_C]
          · simp only [RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X]
            change (polyEquivTensor R S).symm (1 ⊗ₜ[R] X) = X
            rw [polyEquivTensor_symm_apply_tmul_eq_smul, _root_.one_smul, map_X]
        rw [← hcomm]
        exact RingHom.finite_stableUnderComposition _ _ h1
          (RingHom.Finite.of_surjective eR.toRingHom eR.surjective)
      let scale : S[X] ≃ₐ[S] S[X] := AlgEquiv.ofAlgHom
        (Polynomial.aeval (C (27 : S) * X))
        (Polynomial.aeval (C (↑h27S.unit⁻¹ : S) * X))
        (Polynomial.algHom_ext (by
          simp [← _root_.mul_assoc, ← C_mul, _root_.one_mul]))
        (Polynomial.algHom_ext (by
          simp [← _root_.mul_assoc, ← C_mul, _root_.one_mul]))
      have hcomp : scale.toRingHom.comp (Polynomial.mapRingHom (algebraMap R S)) = ψ := by
        apply Polynomial.ringHom_ext
        · intro r; simp [scale, ψ]
        · simp [scale, ψ]
      rw [← hcomp]
      exact RingHom.finite_stableUnderComposition _ _ hmap
        (RingHom.Finite.of_surjective _ scale.surjective)
    have hA_fin : (levelThreeJRingHom R h3).Finite := by
      rw [← hfac]
      exact RingHom.finite_stableUnderComposition _ _ hψ_fin
        (RingHom.finite_algebraMap.mpr inferInstance)
    have hback : ellObjJRingHom U3 = e3.symm.toRingHom.comp (levelThreeJRingHom R h3) := by
      rw [← he3, ← RingHom.comp_assoc, RingEquiv.toRingHom_eq_coe, RingEquiv.toRingHom_eq_coe,
        RingEquiv.symm_comp, RingHom.id_comp]
    rw [hback]
    exact RingHom.finite_stableUnderComposition _ _ hA_fin
      (RingHom.Finite.of_surjective e3.symm.toRingHom e3.symm.surjective)
  have hUet : (IsLocalization.Away.map
      (Localization.Away (X * (X - 1728) : R[X]))
      (Localization.Away (ellObjJRingHom U3 (X * (X - 1728))))
      (ellObjJRingHom U3) (X * (X - 1728))).Etale := by
    let d : R[X] := X * (X - 1728)
    have hd_eq : e3 (ellObjJRingHom U3 d) = levelThreeJRingHom R h3 d :=
      congrArg (fun g : R[X] →+* A ↦ g d) he3
    let eLoc : Localization.Away (levelThreeJRingHom R h3 d) ≃+*
        Localization.Away (ellObjJRingHom U3 d) :=
      IsLocalization.ringEquivOfRingEquiv
        (M := Submonoid.powers (levelThreeJRingHom R h3 d))
        (T := Submonoid.powers (ellObjJRingHom U3 d))
        _ _ e3.symm (by
        ext x
        simp only [Submonoid.mem_map, Submonoid.mem_powers_iff]
        constructor
        · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
          exact ⟨n, by
            rw [map_pow]
            change _ = e3.symm (levelThreeJRingHom R h3 d) ^ n
            rw [← hd_eq, e3.symm_apply_apply]⟩
        · rintro ⟨n, rfl⟩
          exact ⟨_, ⟨n, rfl⟩, by
            rw [map_pow]
            change e3.symm (levelThreeJRingHom R h3 d) ^ n = _
            rw [← hd_eq, e3.symm_apply_apply]⟩)
    have hcomm : eLoc.toRingHom.comp
        (IsLocalization.Away.map (Localization.Away d)
          (Localization.Away (levelThreeJRingHom R h3 d))
          (levelThreeJRingHom R h3) d) =
        IsLocalization.Away.map (Localization.Away d)
          (Localization.Away (ellObjJRingHom U3 d)) (ellObjJRingHom U3) d := by
      apply IsLocalization.ringHom_ext (Submonoid.powers d)
      apply RingHom.ext
      intro p
      simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        IsLocalization.Away.map, IsLocalization.map_eq, eLoc]
      rw [IsLocalization.ringEquivOfRingEquiv_eq]
      congr 1
      have hp := congrArg (fun g : R[X] →+* A ↦ e3.symm (g p)) he3
      rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
        e3.symm_apply_apply] at hp
      exact hp.symm
    rw [← hcomm]
    exact RingHom.Etale.stableUnderComposition _ _ (etale_levelThreeRing_away R h3)
      (RingHom.Etale.of_bijective eLoc.bijective)
  exact finite_and_etale_of_rigidifier h4 hLR
    (ModuliProblem.gammaNaiveThreeRepresentableBy (Spec (.of R)))
    (ModuliProblem.gammaNaiveRelRepData (B := Spec (.of R)) (N := 3))
    (ModuliProblem.hasProperty_isFinite_gammaNaiveRelRepData h3B)
    (ModuliProblem.hasProperty_etale_gammaNaiveRelRepData)
    (ModuliProblem.hasProperty_surjective_gammaNaiveRelRepData h3B)
    hUfin hUet

/-- Over any field `K` in which `3` is invertible, the `j`-line homomorphism of the universal
level-three elliptic curve `EllObj.universalLevelThree (Spec K)` is injective. -/
theorem injective_ellObjJRingHom_universalLevelThree (K : Type u) [Field K]
    (h3u : IsUnit (3 : K)) :
    Function.Injective (ellObjJRingHom (EllObj.universalLevelThree (Spec (.of K)))) := by
  let U3 := EllObj.universalLevelThree (Spec (.of K))
  obtain ⟨e3, he3⟩ := exists_universalLevelThreeBaseEquiv K h3u
  let C3 := CyclotomicThreeRing K
  have : Module.Free K C3 := (monic_cyclotomicThreePoly K).free_adjoinRoot
  have : Nontrivial C3 := by
    have hfin : Module.finrank K C3 = 2 := calc
      Module.finrank K C3 = (X ^ 2 + X + 1 : K[X]).natDegree :=
        (AdjoinRoot.isAdjoinRootMonic _ (monic_cyclotomicThreePoly K)).finrank
      _ = 2 := by compute_degree!
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 : Module.finrank K C3 = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hKC3_inj : Function.Injective (algebraMap K C3) :=
    FaithfulSMul.algebraMap_injective K C3
  have h27C3 : IsUnit (27 : C3) := by
    have h3C3 : IsUnit (3 : C3) := by simpa [map_ofNat] using h3u.map (algebraMap K C3)
    convert h3C3.pow 3 using 1; norm_num
  let ψ : K[X] →+* C3[X] := Polynomial.eval₂RingHom (C.comp (algebraMap K C3)) (C (27 : C3) * X)
  have hψ_inj : Function.Injective ψ := by
    let scale : C3[X] ≃ₐ[C3] C3[X] := AlgEquiv.ofAlgHom
      (Polynomial.aeval (C (27 : C3) * X))
      (Polynomial.aeval (C (↑h27C3.unit⁻¹ : C3) * X))
      (Polynomial.algHom_ext (by
        simp [← _root_.mul_assoc, ← C_mul, _root_.one_mul]))
      (Polynomial.algHom_ext (by
        simp [← _root_.mul_assoc, ← C_mul, _root_.one_mul]))
    have hcomp : scale.toRingHom.comp (Polynomial.mapRingHom (algebraMap K C3)) = ψ := by
      apply Polynomial.ringHom_ext
      · intro r; simp [scale, ψ]
      · simp [scale, ψ]
    rw [← hcomp]
    exact scale.injective.comp (Polynomial.map_injective (algebraMap K C3) hKC3_inj)
  have hL3_inj : Function.Injective (algebraMap C3[X] (TauCeti.LevelThreeRing C3)) := by
    have hfin : Module.finrank C3[X] (TauCeti.LevelThreeRing C3) = 12 :=
      TauCeti.finrank_levelThreeRing C3
    have : Nontrivial (TauCeti.LevelThreeRing C3) := by
      by_contra h
      rw [not_nontrivial_iff_subsingleton] at h
      have h0 : Module.finrank C3[X] (TauCeti.LevelThreeRing C3) = 0 :=
        Module.finrank_zero_of_subsingleton
      omega
    exact FaithfulSMul.algebraMap_injective C3[X] (TauCeti.LevelThreeRing C3)
  have hfac3 : (algebraMap C3[X] (TauCeti.LevelThreeRing C3)).comp ψ =
      levelThreeJRingHom K h3u := by
    apply Polynomial.ringHom_ext
    · intro r
      simp only [RingHom.comp_apply, ψ, levelThreeJRingHom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_C]
      rw [← Polynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply C3 C3[X] (TauCeti.LevelThreeRing C3)]
    · simp only [RingHom.comp_apply, ψ, levelThreeJRingHom, Polynomial.coe_eval₂RingHom,
        Polynomial.eval₂_X, map_mul, map_ofNat]
      rfl
  have h1 : Function.Injective (e3.toRingHom.comp (ellObjJRingHom U3)) := by
    rw [he3, ← hfac3]
    exact hL3_inj.comp hψ_inj
  exact Function.Injective.of_comp (f := e3.toRingHom) h1

end LevelThreeModel

end PaperLib.GaloisRepresentation.ModularNewform.ModularLevelThree
