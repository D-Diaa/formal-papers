/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Balanced
public import TauCeti.CategoryTheory.Monoidal.Pivotal.Spherical
public import PaperLib.CategoryTheory.ModularTensorExtension.SoOddCategory

/-!
# Self-Dual Rigid, Pivotal, and Spherical Structure on `SoOddCat`

This file equips the braided `ℂ`-linear monoidal category `SoOddCat r k hr hk` with:

1. Self-dual `RigidCategory` structure (`aᘁ = a`, `ᘁa = a`) induced by `spinorPowEps` and
   `spinorPowEta`, matching `spinorPowMate` for right adjoint mates.
2. `PivotalCategory` structure via `spinorPowPivotal` (`((-1)^{r(r+1)/2})^n • 𝟙`).
3. `SphericalCategory` structure via `soOdd_spherical_trace_eq`.
4. Explicit evaluation formulas linking `End (𝟙_ _)` to `ℂ` (`soOddUnitEndAlgEquiv`),
   `trace` to `spinorPowPivotalTrace` (`soOddCat_trace_eq`), the induced balanced twist to
   `spinorPowTwist` (`soOddCat_twist_hom`), and the cut-down double braiding trace to the Hopf link
   matrix trace (`soOddCat_trace_doubleBraid_comp_tensorHom`).
-/

@[expose] public section

namespace CategoryTheory

open MonoidalCategory BraidedCategory ExactPairing TauCeti
open scoped Matrix Kronecker

section BaseChangeHelpers

private lemma ringHom_map_unit_inv {R R' : Type*} [CommRing R] [CommRing R']
    (φ : R →+* R') (u : Rˣ) :
    φ ((u⁻¹ : Rˣ) : R) = (((Units.map φ.toMonoidHom u)⁻¹ : R'ˣ) : R') := by
  have h := Units.coe_map φ.toMonoidHom u⁻¹
  rw [map_inv] at h
  exact h.symm

private lemma spinorPowEps_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (r : ℕ) (s : Rˣ) (n : ℕ) :
    (spinorPowEps r R s n).toMatrix.map φ =
      (spinorPowEps r R' (Units.map φ.toMonoidHom s) n).toMatrix := by
  ext u p
  simp only [Matrix.map_apply, spinorPowEps_toMatrix]
  split_ifs
  · rw [← spinorPowDualCoeff_map r φ s n p.1]; rfl
  · exact map_zero φ

private lemma spinorPowEta_map {R R' : Type*} [CommRing R] [CommRing R'] (φ : R →+* R')
    (r : ℕ) (s : Rˣ) (n : ℕ) :
    (spinorPowEta r R s n).toMatrix.map φ =
      (spinorPowEta r R' (Units.map φ.toMonoidHom s) n).toMatrix := by
  ext p u
  simp only [Matrix.map_apply, spinorPowEta_toMatrix]
  split_ifs
  · rw [ringHom_map_unit_inv φ (spinorPowDualCoeff r s n p.2), spinorPowDualCoeff_map]
  · exact map_zero φ


private lemma spinorPowDualCoeff_eq {r : ℕ} {R : Type*} [CommRing R] {s : Rˣ} {n : ℕ}
    (f : Fin n → Fin r → Bool) :
    spinorPowDualCoeff r s n f = ∏ j : Fin n, spinorDualCoeff r s (f j) := rfl

private lemma spinorPowTwist_eq (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    let X := SoOddQMod.spinorPow r R s n
    spinorPowTwist r R s n =
      (SoOddQHom.tensorOneRight X).comp
        ((SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowEps r R s n)).comp
          ((SoOddQHom.tensorAssoc X X X).comp
            ((SoOddQHom.tensorHom (spinorPowBraid r R s n n) (SoOddQHom.id X)).comp
              ((SoOddQHom.tensorAssocInv X X X).comp
                ((SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowEta r R s n)).comp
                  ((SoOddQHom.tensorOneRightInv X).comp (spinorPowPivotal r R s n))))))) := rfl

end BaseChangeHelpers

/-! ### 4. Self-Dual Rigid, Pivotal, and Spherical Structures -/

section RigidPivotalSpherical

variable {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}

/-- Conjugated coevaluation $S^{\otimes 0} \to S^{\otimes(n+n)}$. -/
def spinorPowCatEta (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom (SoOddQMod.spinorPow r R s 0) (SoOddQMod.spinorPow r R s (n + n)) :=
  (spinorPowAddIso r R s n n).comp
    ((spinorPowEta r R s n).comp (spinorPowZeroIso r R s))

/-- Conjugated evaluation $S^{\otimes(n+n)} \to S^{\otimes 0}$. -/
def spinorPowCatEps (r : ℕ) (R : Type*) [CommRing R] (s : Rˣ) (n : ℕ) :
    SoOddQHom (SoOddQMod.spinorPow r R s (n + n)) (SoOddQMod.spinorPow r R s 0) :=
  (spinorPowZeroIsoInv r R s).comp
    ((spinorPowEps r R s n).comp (spinorPowAddIsoInv r R s n n))

/-- Regular evaluation of `spinorPowCatEta` at `soOddRootVal r k`. -/
lemma soOddEvRoot_catEta (n : ℕ) :
    soOddEvRoot (spinorPowCatEta r (SoOddRegAt (soOddRootVal r k))
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n) =
    spinorPowCatEta r ℂ (soOddRootUnit r k) n := by
  ext y x
  rw [soOddEvRoot_toMatrix]
  unfold spinorPowCatEta
  simp only [SoOddQHom.comp_toMatrix, Matrix.map_mul]
  have h1 := spinorPowAddIso_map (soOddEvAt (soOddRootVal r k)).toRingHom r
    (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n n
  have h2 := spinorPowEta_map (soOddEvAt (soOddRootVal r k)).toRingHom r
    (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n
  have h3 := spinorPowZeroIso_map (soOddEvAt (soOddRootVal r k)).toRingHom r
    (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k))
  change (((spinorPowAddIso r _ _ n n).toMatrix.map (soOddEvAt (soOddRootVal r k)).toRingHom) *
      (((spinorPowEta r _ _ n).toMatrix.map (soOddEvAt (soOddRootVal r k)).toRingHom) *
        ((spinorPowZeroIso r _ _).toMatrix.map
          (soOddEvAt (soOddRootVal r k)).toRingHom))) y x = _
  rw [h1, h2, h3]
  have hu : Units.map (soOddEvAt (soOddRootVal r k)).toRingHom.toMonoidHom
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) = soOddRootUnit r k :=
    soOddRegXUnit_map_evAt _ _
  rw [hu]

/-- Regular evaluation of `spinorPowCatEps` at `soOddRootVal r k`. -/
lemma soOddEvRoot_catEps (n : ℕ) :
    soOddEvRoot (spinorPowCatEps r (SoOddRegAt (soOddRootVal r k))
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n) =
    spinorPowCatEps r ℂ (soOddRootUnit r k) n := by
  ext y x
  rw [soOddEvRoot_toMatrix]
  unfold spinorPowCatEps
  simp only [SoOddQHom.comp_toMatrix, Matrix.map_mul]
  have h1 := spinorPowZeroIsoInv_map (soOddEvAt (soOddRootVal r k)).toRingHom r
    (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k))
  have h2 := spinorPowEps_map (soOddEvAt (soOddRootVal r k)).toRingHom r
    (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n
  have h3 := spinorPowAddIsoInv_map (soOddEvAt (soOddRootVal r k)).toRingHom r
    (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) n n
  change (((spinorPowZeroIsoInv r _ _).toMatrix.map (soOddEvAt (soOddRootVal r k)).toRingHom) *
      (((spinorPowEps r _ _ n).toMatrix.map (soOddEvAt (soOddRootVal r k)).toRingHom) *
        ((spinorPowAddIsoInv r _ _ n n).toMatrix.map
          (soOddEvAt (soOddRootVal r k)).toRingHom))) y x = _
  rw [h1, h2, h3]
  have hu : Units.map (soOddEvAt (soOddRootVal r k)).toRingHom.toMonoidHom
      (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) = soOddRootUnit r k :=
    soOddRegXUnit_map_evAt _ _
  rw [hu]

private lemma spinorPowCatEta_toMatrix {R : Type*} [CommRing R] {s : Rˣ} (n : ℕ)
    (y : Fin (n + n) → Fin r → Bool) (x : Fin 0 → Fin r → Bool) :
    (spinorPowCatEta r R s n).toMatrix y x =
      (spinorPowEta r R s n).toMatrix ((finAppendEquiv n n _).symm y) PUnit.unit := by
  unfold spinorPowCatEta
  simp only [SoOddQHom.comp_toMatrix, Matrix.mul_apply, spinorPowAddIso_toMatrix,
    spinorPowZeroIso_toMatrix]
  rw [Finset.sum_eq_single ((finAppendEquiv n n _).symm y)]
  · rw [Finset.sum_eq_single PUnit.unit]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul, mul_one]
    · intro u _ hu; exact (hu (Subsingleton.elim _ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro q _ hq
    have hne : y ≠ finAppendEquiv n n _ q := fun h ↦
      hq ((Equiv.eq_symm_apply _).mpr h.symm)
    simp only [hne, ↓reduceIte, zero_mul]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma spinorPowCatEps_toMatrix {R : Type*} [CommRing R] {s : Rˣ} (n : ℕ)
    (y : Fin 0 → Fin r → Bool) (x : Fin (n + n) → Fin r → Bool) :
    (spinorPowCatEps r R s n).toMatrix y x =
      (spinorPowEps r R s n).toMatrix PUnit.unit ((finAppendEquiv n n _).symm x) := by
  unfold spinorPowCatEps
  simp only [SoOddQHom.comp_toMatrix, Matrix.mul_apply, spinorPowZeroIsoInv_toMatrix,
    spinorPowAddIsoInv_toMatrix]
  rw [Finset.sum_eq_single PUnit.unit]
  · rw [Finset.sum_eq_single ((finAppendEquiv n n _).symm x)]
    · simp only [↓reduceIte, one_mul, mul_one]
    · intro q _ hq; simp only [hq, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  · intro u _ hu; exact (hu (Subsingleton.elim _ _)).elim
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma spinorPowAddIsoInv_comp_cast_add_zero {R : Type*} [CommRing R] {s : Rˣ} (n : ℕ) :
    (spinorPowAddIsoInv r R s n 0).comp (spinorPowCastIso r R s (Nat.add_zero n).symm) =
      (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s n))
        (spinorPowZeroIsoInv r R s)).comp
        (SoOddQHom.tensorOneRightInv (SoOddQMod.spinorPow r R s n)) := by
  let X := SoOddQMod.spinorPow r R s n
  have h0 := spinorPowCastIso_comp_addIso_zero_right (r := r) (R := R) (s := s) n
  have hinv : (spinorPowCastIso r R s (Nat.add_zero n).symm).comp
      ((spinorPowCastIso r R s (Nat.add_zero n)).comp (spinorPowAddIso r R s n 0)) =
      spinorPowAddIso r R s n 0 := by
    rw [← SoOddQHom.comp_assoc, spinorPowCastIso_comp_symm, SoOddQHom.id_comp]
  have h1 := congrArg (fun f ↦ ((spinorPowAddIsoInv r R s n 0).comp
    (spinorPowCastIso r R s (Nat.add_zero n).symm)).comp f) h0
  simp only [SoOddQHom.comp_assoc] at h1
  rw [hinv, spinorPowAddIsoInv_comp] at h1
  have h2 := congrArg (fun f ↦ f.comp ((SoOddQHom.tensorHom (SoOddQHom.id X)
    (spinorPowZeroIsoInv r R s)).comp (SoOddQHom.tensorOneRightInv X))) h1
  simp only [SoOddQHom.comp_assoc, SoOddQHom.id_comp] at h2
  rw [← SoOddQHom.comp_assoc (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowZeroIso r R s)),
    spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp, spinorPowZeroIso_comp_inv] at h2
  have hid : SoOddQHom.tensorHom (SoOddQHom.id X)
      (SoOddQHom.id (SoOddQMod.trivial r R s)) = SoOddQHom.id _ := by
    apply SoOddQHom.ext; exact Matrix.one_kronecker_one
  rw [hid, SoOddQHom.id_comp, SoOddQHom.tensorOneRight_comp_inv, SoOddQHom.comp_id] at h2
  exact h2.symm

private lemma spinorPowCastIso_comp_addIso_assoc_inv {R : Type*} [CommRing R] {s : Rˣ} (n : ℕ) :
    (spinorPowCastIso r R s (Nat.add_assoc n n n).symm).comp
      ((spinorPowAddIso r R s n (n + n)).comp
        (SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.spinorPow r R s n))
          (spinorPowAddIso r R s n n))) =
      ((spinorPowAddIso r R s (n + n) n).comp
        (SoOddQHom.tensorHom (spinorPowAddIso r R s n n)
          (SoOddQHom.id (SoOddQMod.spinorPow r R s n)))).comp
        (SoOddQHom.tensorAssocInv (SoOddQMod.spinorPow r R s n)
          (SoOddQMod.spinorPow r R s n) (SoOddQMod.spinorPow r R s n)) := by
  let X := SoOddQMod.spinorPow r R s n
  have h0 := spinorPowCastIso_comp_addIso_assoc (r := r) (R := R) (s := s) n n n
  have h1 := congrArg (fun f ↦ (spinorPowCastIso r R s (Nat.add_assoc n n n).symm).comp
    (f.comp (SoOddQHom.tensorAssocInv X X X))) h0
  simp only [SoOddQHom.comp_assoc] at h1
  rw [← SoOddQHom.comp_assoc (spinorPowCastIso r R s (Nat.add_assoc n n n).symm),
    spinorPowCastIso_comp_symm, SoOddQHom.id_comp,
    SoOddQHom.tensorAssoc_comp_inv, SoOddQHom.comp_id] at h1
  rw [← SoOddQHom.comp_assoc] at h1
  exact h1.symm

/-- Self-duality exact pairing `(a, a)` in `SoOddCat r k hr hk`. -/
@[instance_reducible]
noncomputable def soOddExactPairing (a : SoOddCat r k hr hk) : ExactPairing a a where
  coevaluation' := ⟨spinorPowCatEta r ℂ (soOddRootUnit r k) a.len,
    spinorPowCatEta r _ _ a.len, soOddEvRoot_catEta a.len⟩
  evaluation' := ⟨spinorPowCatEps r ℂ (soOddRootUnit r k) a.len,
    spinorPowCatEps r _ _ a.len, soOddEvRoot_catEps a.len⟩
  coevaluation_evaluation' := by
    apply SoOddMor.ext
    let s := soOddRootUnit r k
    let n := a.len
    let X := SoOddQMod.spinorPow r ℂ s n
    have hZ := spinorPow_zigzag_right r ℂ s n
    -- Simplify `tensorOneRightInv` and `tensorOneLeft` via `spinorPowCastIso`
    have hL : (spinorPowCastIso r ℂ s (Nat.zero_add n)).comp
        ((spinorPowTensorHom (spinorPowCatEps r ℂ s n) (SoOddQHom.id X)).comp
          ((spinorPowCastIso r ℂ s (Nat.add_assoc n n n).symm).comp
            ((spinorPowTensorHom (SoOddQHom.id X) (spinorPowCatEta r ℂ s n)).comp
              (spinorPowCastIso r ℂ s (Nat.add_zero n).symm)))) =
        SoOddQHom.id X := by
      have hR_inv := spinorPowAddIsoInv_comp_cast_add_zero (r := r) (R := ℂ) (s := s) n
      have hA_inv := spinorPowCastIso_comp_addIso_assoc_inv (r := r) (R := ℂ) (s := s) n
      rw [← spinorPowTensorHom_eq_addIso_comp, ← spinorPowTensorHom_eq_addIso_comp]
      dsimp only [spinorPowCatEps, spinorPowCatEta]
      simp only [SoOddQHom.comp_assoc]
      rw [hR_inv]
      have h1 : (SoOddQHom.tensorHom (SoOddQHom.id X)
          ((spinorPowAddIso r ℂ s n n).comp
            ((spinorPowEta r ℂ s n).comp (spinorPowZeroIso r ℂ s)))).comp
          (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowZeroIsoInv r ℂ s)) =
          (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowAddIso r ℂ s n n)).comp
            (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowEta r ℂ s n)) := by
        rw [spinorPowTensorHom_comp_tensorHom_eq, spinorPowTensorHom_comp_tensorHom_eq]
        simp only [SoOddQHom.comp_assoc, spinorPowZeroIso_comp_inv,
          SoOddQHom.comp_id]
      rw [← SoOddQHom.comp_assoc (SoOddQHom.tensorHom (SoOddQHom.id X)
          ((spinorPowAddIso r ℂ s n n).comp _)), h1]
      simp only [SoOddQHom.comp_assoc]
      rw [← SoOddQHom.comp_assoc (spinorPowAddIso r ℂ s n (n + n)),
        ← SoOddQHom.comp_assoc (spinorPowCastIso r ℂ s (Nat.add_assoc n n n).symm), hA_inv]
      simp only [SoOddQHom.comp_assoc]
      rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ s (n + n) n), spinorPowAddIsoInv_comp,
        SoOddQHom.id_comp,
        ← SoOddQHom.comp_assoc (SoOddQHom.tensorHom ((spinorPowZeroIsoInv r ℂ s).comp _) _),
        spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
      simp only [SoOddQHom.comp_assoc]
      rw [spinorPowAddIsoInv_comp, SoOddQHom.comp_id]
      have h2 : SoOddQHom.tensorHom ((spinorPowZeroIsoInv r ℂ s).comp (spinorPowEps r ℂ s n))
          (SoOddQHom.id X) =
          (SoOddQHom.tensorHom (spinorPowZeroIsoInv r ℂ s) (SoOddQHom.id X)).comp
            (SoOddQHom.tensorHom (spinorPowEps r ℂ s n) (SoOddQHom.id X)) := by
        rw [spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
      rw [h2]
      simp only [SoOddQHom.comp_assoc]
      rw [← SoOddQHom.comp_assoc (spinorPowCastIso r ℂ s (Nat.zero_add n)),
        spinorPowCastIso_comp_addIso_zero_left]
      simp only [SoOddQHom.comp_assoc]
      rw [← SoOddQHom.comp_assoc
            (SoOddQHom.tensorHom (spinorPowZeroIso r ℂ s) (SoOddQHom.id X)),
        spinorPowTensorHom_comp_tensorHom_eq, spinorPowZeroIso_comp_inv, SoOddQHom.id_comp]
      have hid : SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.trivial r ℂ s))
          (SoOddQHom.id X) = SoOddQHom.id _ := by
        apply SoOddQHom.ext; exact Matrix.one_kronecker_one
      rw [hid, SoOddQHom.id_comp]
      exact hZ
    have hstep := congrArg (fun f ↦
      (spinorPowCastIso r ℂ s (Nat.zero_add n).symm).comp
        (f.comp (spinorPowCastIso r ℂ s (Nat.add_zero n)))) hL
    simp only [SoOddQHom.comp_assoc] at hstep
    rw [← SoOddQHom.comp_assoc (spinorPowCastIso r ℂ s (Nat.zero_add n).symm),
      spinorPowCastIso_comp_symm, SoOddQHom.id_comp,
      spinorPowCastIso_comp_symm, SoOddQHom.comp_id, SoOddQHom.id_comp] at hstep
    simp only [SoOddCat.comp_hom, SoOddCat.whiskerLeft_hom, SoOddCat.whiskerRight_hom,
      SoOddCat.associator_inv_hom, SoOddCat.rightUnitor_hom_hom, SoOddCat.leftUnitor_inv_hom,
      SoOddQHom.comp_assoc]
    exact hstep
  evaluation_coevaluation' := by
    apply SoOddMor.ext
    let s := soOddRootUnit r k
    let n := a.len
    let X := SoOddQMod.spinorPow r ℂ s n
    have hZ := spinorPow_zigzag_left r ℂ s n
    have hL : (spinorPowCastIso r ℂ s (Nat.add_zero n)).comp
        ((spinorPowTensorHom (SoOddQHom.id X) (spinorPowCatEps r ℂ s n)).comp
          ((spinorPowCastIso r ℂ s (Nat.add_assoc n n n)).comp
            ((spinorPowTensorHom (spinorPowCatEta r ℂ s n) (SoOddQHom.id X)).comp
              (spinorPowCastIso r ℂ s (Nat.zero_add n).symm)))) =
        SoOddQHom.id X := by
      have hL_inv : (spinorPowAddIsoInv r ℂ s 0 n).comp
          (spinorPowCastIso r ℂ s (Nat.zero_add n).symm) =
          (SoOddQHom.tensorHom (spinorPowZeroIsoInv r ℂ s) (SoOddQHom.id X)).comp
            (SoOddQHom.tensorOneLeftInv X) := by
        have h0 := spinorPowCastIso_comp_addIso_zero_left (r := r) (R := ℂ) (s := s) n
        have hinv : (spinorPowCastIso r ℂ s (Nat.zero_add n).symm).comp
            ((spinorPowCastIso r ℂ s (Nat.zero_add n)).comp (spinorPowAddIso r ℂ s 0 n)) =
            spinorPowAddIso r ℂ s 0 n := by
          rw [← SoOddQHom.comp_assoc, spinorPowCastIso_comp_symm, SoOddQHom.id_comp]
        have h1 := congrArg (fun f ↦ ((spinorPowAddIsoInv r ℂ s 0 n).comp
          (spinorPowCastIso r ℂ s (Nat.zero_add n).symm)).comp f) h0
        simp only [SoOddQHom.comp_assoc] at h1
        rw [hinv, spinorPowAddIsoInv_comp] at h1
        have h2 := congrArg (fun f ↦ f.comp ((SoOddQHom.tensorHom (spinorPowZeroIsoInv r ℂ s)
          (SoOddQHom.id X)).comp (SoOddQHom.tensorOneLeftInv X))) h1
        simp only [SoOddQHom.comp_assoc, SoOddQHom.id_comp] at h2
        rw [← SoOddQHom.comp_assoc
            (SoOddQHom.tensorHom (spinorPowZeroIso r ℂ s) (SoOddQHom.id X)),
          spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp,
          spinorPowZeroIso_comp_inv] at h2
        have hid : SoOddQHom.tensorHom (SoOddQHom.id (SoOddQMod.trivial r ℂ s))
            (SoOddQHom.id X) = SoOddQHom.id _ := by
          apply SoOddQHom.ext; exact Matrix.one_kronecker_one
        rw [hid, SoOddQHom.id_comp, SoOddQHom.tensorOneLeft_comp_inv, SoOddQHom.comp_id] at h2
        exact h2.symm
      rw [← spinorPowTensorHom_eq_addIso_comp, ← spinorPowTensorHom_eq_addIso_comp]
      dsimp only [spinorPowCatEps, spinorPowCatEta]
      simp only [SoOddQHom.comp_assoc]
      rw [hL_inv]
      have h1 : (SoOddQHom.tensorHom
          ((spinorPowAddIso r ℂ s n n).comp
            ((spinorPowEta r ℂ s n).comp (spinorPowZeroIso r ℂ s))) (SoOddQHom.id X)).comp
          (SoOddQHom.tensorHom (spinorPowZeroIsoInv r ℂ s) (SoOddQHom.id X)) =
          (SoOddQHom.tensorHom (spinorPowAddIso r ℂ s n n) (SoOddQHom.id X)).comp
            (SoOddQHom.tensorHom (spinorPowEta r ℂ s n) (SoOddQHom.id X)) := by
        rw [spinorPowTensorHom_comp_tensorHom_eq, spinorPowTensorHom_comp_tensorHom_eq]
        simp only [SoOddQHom.comp_assoc, spinorPowZeroIso_comp_inv,
          SoOddQHom.comp_id]
      rw [← SoOddQHom.comp_assoc
          (SoOddQHom.tensorHom ((spinorPowAddIso r ℂ s n n).comp _) _), h1]
      simp only [SoOddQHom.comp_assoc]
      rw [← SoOddQHom.comp_assoc (spinorPowAddIso r ℂ s (n + n) n),
        ← SoOddQHom.comp_assoc (spinorPowCastIso r ℂ s (Nat.add_assoc n n n)),
        spinorPowCastIso_comp_addIso_assoc]
      simp only [SoOddQHom.comp_assoc]
      rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ s n (n + n)), spinorPowAddIsoInv_comp,
        SoOddQHom.id_comp,
        ← SoOddQHom.comp_assoc (SoOddQHom.tensorHom (SoOddQHom.id X) _),
        spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
      simp only [SoOddQHom.comp_assoc]
      rw [spinorPowAddIsoInv_comp, SoOddQHom.comp_id]
      have h2 : SoOddQHom.tensorHom (SoOddQHom.id X)
          ((spinorPowZeroIsoInv r ℂ s).comp (spinorPowEps r ℂ s n)) =
          (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowZeroIsoInv r ℂ s)).comp
            (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowEps r ℂ s n)) := by
        rw [spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
      rw [h2]
      simp only [SoOddQHom.comp_assoc]
      rw [← SoOddQHom.comp_assoc (spinorPowCastIso r ℂ s (Nat.add_zero n)),
        spinorPowCastIso_comp_addIso_zero_right]
      simp only [SoOddQHom.comp_assoc]
      rw [← SoOddQHom.comp_assoc
            (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowZeroIso r ℂ s)),
        spinorPowTensorHom_comp_tensorHom_eq, spinorPowZeroIso_comp_inv, SoOddQHom.id_comp]
      have hid : SoOddQHom.tensorHom (SoOddQHom.id X)
          (SoOddQHom.id (SoOddQMod.trivial r ℂ s)) = SoOddQHom.id _ := by
        apply SoOddQHom.ext; exact Matrix.one_kronecker_one
      rw [hid, SoOddQHom.id_comp]
      exact hZ
    have hstep := congrArg (fun f ↦
      (spinorPowCastIso r ℂ s (Nat.add_zero n).symm).comp
        (f.comp (spinorPowCastIso r ℂ s (Nat.zero_add n)))) hL
    simp only [SoOddQHom.comp_assoc] at hstep
    rw [← SoOddQHom.comp_assoc (spinorPowCastIso r ℂ s (Nat.add_zero n).symm),
      spinorPowCastIso_comp_symm, SoOddQHom.id_comp,
      spinorPowCastIso_comp_symm, SoOddQHom.comp_id, SoOddQHom.id_comp] at hstep
    simp only [SoOddCat.comp_hom, SoOddCat.whiskerLeft_hom, SoOddCat.whiskerRight_hom,
      SoOddCat.associator_hom_hom, SoOddCat.leftUnitor_hom_hom, SoOddCat.rightUnitor_inv_hom,
      SoOddQHom.comp_assoc]
    exact hstep

noncomputable instance SoOddCat.instHasRightDual (a : SoOddCat r k hr hk) : HasRightDual a where
  rightDual := a
  exact := soOddExactPairing a

noncomputable instance SoOddCat.instHasLeftDual (a : SoOddCat r k hr hk) : HasLeftDual a where
  leftDual := a
  exact := soOddExactPairing a

noncomputable instance SoOddCat.instRigidCategory : RigidCategory (SoOddCat r k hr hk) where

@[simp]
lemma SoOddCat.rightDual_eq (a : SoOddCat r k hr hk) : aᘁ = a := rfl

@[simp]
lemma SoOddCat.leftDual_eq (a : SoOddCat r k hr hk) : (ᘁa : SoOddCat r k hr hk) = a := rfl

lemma SoOddCat.evaluation_hom (a : SoOddCat r k hr hk) :
    (ε_ a aᘁ).hom = spinorPowCatEps r ℂ (soOddRootUnit r k) a.len := rfl

lemma SoOddCat.coevaluation_hom (a : SoOddCat r k hr hk) :
    (η_ a aᘁ).hom = spinorPowCatEta r ℂ (soOddRootUnit r k) a.len := rfl

/-- The categorical right adjoint mate `fᘁ` in `SoOddCat` equals `spinorPowMate f.hom`. -/
lemma SoOddCat.rightAdjointMate_hom {a b : SoOddCat r k hr hk} (f : a ⟶ b) :
    (fᘁ).hom = spinorPowMate f.hom := by
  let g_reg : SoOddQHom
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) b.len)
      (SoOddQMod.spinorPow r (SoOddRegAt (soOddRootVal r k))
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) a.len) :=
    spinorPowMate f.hasReg.choose
  have hmap : soOddEvRoot g_reg = spinorPowMate f.hom := by
    ext y x
    rw [soOddEvRoot_toMatrix, Matrix.map_apply, spinorPowMate_toMatrix, spinorPowMate_toMatrix]
    have hfm : (soOddEvRoot f.hasReg.choose).toMatrix = f.hom.toMatrix :=
      congrArg SoOddQHom.toMatrix f.hasReg.choose_spec
    have hu : Units.map (soOddEvAt (soOddRootVal r k)).toRingHom.toMonoidHom
        (soOddRegXUnit (soOddRootVal r k) (soOddRootVal_ne_zero r k)) = soOddRootUnit r k :=
      soOddRegXUnit_map_evAt _ _
    have hinv : (soOddEvAt (soOddRootVal r k))
        ((spinorPowDualCoeff r (soOddRegXUnit (soOddRootVal r k)
          (soOddRootVal_ne_zero r k)) a.len y)⁻¹ : _) =
        ((spinorPowDualCoeff r (soOddRootUnit r k) a.len y)⁻¹ : ℂˣ) := by
      change (soOddEvAt (soOddRootVal r k)).toRingHom _ = _
      rw [ringHom_map_unit_inv, spinorPowDualCoeff_map, hu]
    have h1 : (soOddEvAt (soOddRootVal r k))
        ((spinorPowDualCoeff r (soOddRegXUnit (soOddRootVal r k)
          (soOddRootVal_ne_zero r k)) b.len x : _) : SoOddRegAt (soOddRootVal r k)) =
        (spinorPowDualCoeff r (soOddRootUnit r k) b.len x : ℂ) := by
      change (soOddEvAt (soOddRootVal r k)).toRingHom _ = _
      rw [← hu, ← spinorPowDualCoeff_map]; rfl
    have h2 : (soOddEvAt (soOddRootVal r k))
        (f.hasReg.choose.toMatrix (spinorPowRevNot b.len r x) (spinorPowRevNot a.len r y)) =
        f.hom.toMatrix (spinorPowRevNot b.len r x) (spinorPowRevNot a.len r y) := by
      rw [← hfm, soOddEvRoot_toMatrix, Matrix.map_apply]
    simp only [map_mul]
    rw [h1, hinv, h2]
  let g : bᘁ ⟶ aᘁ := ⟨spinorPowMate f.hom, g_reg, hmap⟩
  suffices h : fᘁ = g from congrArg SoOddMor.hom h
  apply ExactPairing.rightHom_ext (X := a) (Y := aᘁ)
  rw [rightAdjointMate_comp_evaluation]
  apply SoOddMor.ext
  change ((spinorPowCatEps r ℂ (soOddRootUnit r k) b.len).comp
      (spinorPowTensorHom (SoOddQHom.id _) f.hom)) =
    ((spinorPowCatEps r ℂ (soOddRootUnit r k) a.len).comp
      (spinorPowTensorHom (spinorPowMate f.hom) (SoOddQHom.id _)))
  ext y x
  simp only [SoOddQHom.comp_toMatrix, Matrix.mul_apply]
  have hLHS : ∑ z : Fin (b.len + b.len) → Fin r → Bool,
      (spinorPowCatEps r ℂ (soOddRootUnit r k) b.len).toMatrix y z *
        (spinorPowTensorHom (SoOddQHom.id _) f.hom).toMatrix z x =
      (spinorPowDualCoeff r (soOddRootUnit r k) b.len
          ((finAppendEquiv b.len a.len _).symm x).1 : ℂ) *
        f.hom.toMatrix (spinorPowRevNot b.len r ((finAppendEquiv b.len a.len _).symm x).1)
          ((finAppendEquiv b.len a.len _).symm x).2 := by
    let p := (finAppendEquiv b.len a.len (Fin r → Bool)).symm x
    let z0 := finAppendEquiv b.len b.len (Fin r → Bool) (p.1, spinorPowRevNot b.len r p.1)
    rw [Finset.sum_eq_single z0]
    · simp only [spinorPowCatEps_toMatrix, spinorPowEps_toMatrix, spinorPowTensorHom_toMatrix,
        SoOddQHom.id_toMatrix, Matrix.one_apply, z0, Equiv.symm_apply_apply,
        ↓reduceIte, one_mul, p]
    · intro z _ hz
      simp only [spinorPowCatEps_toMatrix, spinorPowEps_toMatrix, spinorPowTensorHom_toMatrix,
        SoOddQHom.id_toMatrix, Matrix.one_apply]
      by_cases h1 : ((finAppendEquiv b.len b.len _).symm z).1 = p.1
      · have h2 : ((finAppendEquiv b.len b.len _).symm z).2 ≠ spinorPowRevNot b.len r
            ((finAppendEquiv b.len b.len _).symm z).1 := fun h2 ↦ hz (by
          apply (finAppendEquiv b.len b.len _).symm.injective
          simp only [z0, Equiv.symm_apply_apply]
          exact Prod.ext h1 (by rw [h2, h1]))
        simp only [h2, ↓reduceIte, zero_mul]
      · dsimp only [p] at h1
        simp only [h1, ↓reduceIte, zero_mul, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hRHS : ∑ z : Fin (a.len + a.len) → Fin r → Bool,
      (spinorPowCatEps r ℂ (soOddRootUnit r k) a.len).toMatrix y z *
        (spinorPowTensorHom (spinorPowMate f.hom) (SoOddQHom.id _)).toMatrix z x =
      (spinorPowDualCoeff r (soOddRootUnit r k) b.len
          ((finAppendEquiv b.len a.len _).symm x).1 : ℂ) *
        f.hom.toMatrix (spinorPowRevNot b.len r ((finAppendEquiv b.len a.len _).symm x).1)
          ((finAppendEquiv b.len a.len _).symm x).2 := by
    let p := (finAppendEquiv b.len a.len (Fin r → Bool)).symm x
    let z0 := finAppendEquiv a.len a.len (Fin r → Bool) (spinorPowRevNot a.len r p.2, p.2)
    rw [Finset.sum_eq_single z0]
    · simp only [spinorPowCatEps_toMatrix, spinorPowEps_toMatrix, spinorPowTensorHom_toMatrix,
        SoOddQHom.id_toMatrix, Matrix.one_apply, z0, Equiv.symm_apply_apply,
        show spinorPowRevNot a.len r (spinorPowRevNot a.len r p.2) = p.2 from
          (spinorPowRevNot a.len r).left_inv p.2,
        ↓reduceIte, mul_one, spinorPowMate_toMatrix, p]
      have hcancel : (spinorPowDualCoeff r (soOddRootUnit r k) a.len
          (spinorPowRevNot a.len r p.2) : ℂ) *
          ((spinorPowDualCoeff r (soOddRootUnit r k) a.len
            (spinorPowRevNot a.len r p.2))⁻¹ : ℂˣ) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      calc (spinorPowDualCoeff r (soOddRootUnit r k) a.len (spinorPowRevNot a.len r p.2) : ℂ) *
            ((spinorPowDualCoeff r (soOddRootUnit r k) b.len p.1 : ℂ) *
              ((spinorPowDualCoeff r (soOddRootUnit r k) a.len
                (spinorPowRevNot a.len r p.2))⁻¹ : ℂˣ) *
              f.hom.toMatrix (spinorPowRevNot b.len r p.1) p.2)
          = ((spinorPowDualCoeff r (soOddRootUnit r k) a.len (spinorPowRevNot a.len r p.2) : ℂ) *
              ((spinorPowDualCoeff r (soOddRootUnit r k) a.len
                (spinorPowRevNot a.len r p.2))⁻¹ : ℂˣ)) *
              ((spinorPowDualCoeff r (soOddRootUnit r k) b.len p.1 : ℂ) *
                f.hom.toMatrix (spinorPowRevNot b.len r p.1) p.2) := by ring
        _ = _ := by rw [hcancel, one_mul]
    · intro z _ hz
      simp only [spinorPowCatEps_toMatrix, spinorPowEps_toMatrix, spinorPowTensorHom_toMatrix,
        SoOddQHom.id_toMatrix, Matrix.one_apply]
      by_cases h2 : ((finAppendEquiv a.len a.len _).symm z).2 = p.2
      · have h1 : ((finAppendEquiv a.len a.len _).symm z).2 ≠
            spinorPowRevNot a.len r ((finAppendEquiv a.len a.len _).symm z).1 := fun heq ↦ hz (by
          apply (finAppendEquiv a.len a.len _).symm.injective
          simp only [z0, Equiv.symm_apply_apply]
          refine Prod.ext ?_ h2
          have := congrArg (spinorPowRevNot a.len r) heq
          rw [show spinorPowRevNot a.len r
            (spinorPowRevNot a.len r ((finAppendEquiv a.len a.len _).symm z).1) =
              ((finAppendEquiv a.len a.len _).symm z).1 from
            (spinorPowRevNot a.len r).left_inv _] at this
          rw [← h2, ← this])
        simp only [h1, ↓reduceIte, zero_mul]
      · dsimp only [p] at h2
        simp only [h2, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hLHS, hRHS]

private lemma spinorPowCat_rightDualTensorIso_hom (a b : SoOddCat r k hr hk) :
    (rightDualTensorIso a b).hom = (soOddCatCastIso (Nat.add_comm a.len b.len)).hom := by
  apply ExactPairing.rightHom_ext (X := a ⊗ b) (Y := bᘁ ⊗ aᘁ)
  rw [rightDualTensorIso_hom_whiskerRight_evaluation]
  let e_ev : (bᘁ ⊗ aᘁ) ⊗ (a ⊗ b) ⟶ 𝟙_ (SoOddCat r k hr hk) :=
    ε_ (a ⊗ b) (bᘁ ⊗ aᘁ)
  have hev_def : e_ev =
      (α_ (bᘁ ⊗ aᘁ) a b).inv ≫ (α_ bᘁ aᘁ a).hom ▷ b ≫
        (bᘁ ◁ ε_ a aᘁ) ▷ b ≫ (ρ_ bᘁ).hom ▷ b ≫ ε_ b bᘁ := by
    dsimp only [e_ev]; rw [ExactPairing.tensor_evaluation]; monoidal
  apply SoOddMor.ext
  change (spinorPowCatEps r ℂ (soOddRootUnit r k) (a.len + b.len)) =
    ((((soOddCatCastIso (hr := hr) (hk := hk)
      (Nat.add_comm a.len b.len)).hom ▷ (a ⊗ b)) ≫ e_ev)).hom
  ext y x
  symm
  let p := (finAppendEquiv (a.len + b.len) (a.len + b.len) (Fin r → Bool)).symm x
  let w := Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr (Nat.add_comm a.len b.len)) p.1
  let uv := (finAppendEquiv b.len a.len (Fin r → Bool)).symm w
  let xy := (finAppendEquiv a.len b.len (Fin r → Bool)).symm p.2
  have hchain : ((((soOddCatCastIso (hr := hr) (hk := hk)
      (Nat.add_comm a.len b.len)).hom ▷ (a ⊗ b)) ≫ e_ev)).hom.toMatrix y x =
      (spinorPowEps r ℂ (soOddRootUnit r k) b.len).toMatrix PUnit.unit (uv.1, xy.2) *
        (spinorPowEps r ℂ (soOddRootUnit r k) a.len).toMatrix PUnit.unit (uv.2, xy.1) := by
    rw [hev_def]
    let s := soOddRootUnit r k
    simp only [SoOddCat.comp_hom, SoOddCat.whiskerRight_hom, SoOddCat.whiskerLeft_hom,
      SoOddCat.associator_inv_hom, SoOddCat.associator_hom_hom, SoOddCat.rightUnitor_hom_hom,
      SoOddCat.evaluation_hom, soOddCatCastIso_hom_hom, SoOddQHom.comp_toMatrix]
    change ((((((spinorPowCatEps r ℂ s b.len).toMatrix *
        (spinorPowTensorHom (spinorPowCastIso r ℂ s (Nat.add_zero b.len))
          (SoOddQHom.id (SoOddQMod.spinorPow r ℂ s b.len))).toMatrix) *
        (spinorPowTensorHom
          (spinorPowTensorHom (SoOddQHom.id (SoOddQMod.spinorPow r ℂ s b.len))
            (spinorPowCatEps r ℂ s a.len))
          (SoOddQHom.id (SoOddQMod.spinorPow r ℂ s b.len))).toMatrix) *
        (spinorPowTensorHom (spinorPowCastIso r ℂ s (Nat.add_assoc b.len a.len a.len))
          (SoOddQHom.id (SoOddQMod.spinorPow r ℂ s b.len))).toMatrix) *
        (spinorPowCastIso r ℂ s (Nat.add_assoc (b.len + a.len) a.len b.len).symm).toMatrix) *
        (spinorPowTensorHom (spinorPowCastIso r ℂ s (Nat.add_comm a.len b.len))
          (SoOddQHom.id (SoOddQMod.spinorPow r ℂ s (a.len + b.len)))).toMatrix) y x = _
    have hmul_eval : ∀ {m₁ m₂ : ℕ}
        (M : Matrix (Fin 0 → Fin r → Bool) (Fin m₂ → Fin r → Bool) ℂ)
        (e : (Fin m₁ → Fin r → Bool) ≃ (Fin m₂ → Fin r → Bool))
        (P : Matrix (Fin m₂ → Fin r → Bool) (Fin m₁ → Fin r → Bool) ℂ)
        (hP : ∀ u v, P u v = if u = e v then 1 else 0) (v : Fin m₁ → Fin r → Bool),
        (M * P) y v = M y (e v) := fun M e P hP v ↦ by
      rw [Matrix.mul_apply, Finset.sum_eq_single (e v)]
      · simp [hP]
      · intro z _ hz; simp [hP, hz]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hcastP : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : Fin m₂ → Fin r → Bool)
        (v : Fin m₁ → Fin r → Bool),
        (spinorPowCastIso r ℂ s h).toMatrix u v =
          if u = Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr h) v then 1 else 0 :=
      fun _ _ _ ↦ rfl
    have hstep1 : ∀ {m₁ m₂ n : ℕ} (h : m₁ = m₂)
        (u : Fin (m₂ + n) → Fin r → Bool)
        (v : Fin (m₁ + n) → Fin r → Bool),
        (spinorPowTensorHom (spinorPowCastIso r ℂ s h)
          (SoOddQHom.id (SoOddQMod.spinorPow r ℂ s n))).toMatrix u v =
        if u = finAppendEquiv m₂ n _ (Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr h)
            ((finAppendEquiv m₁ n _).symm v).1, ((finAppendEquiv m₁ n _).symm v).2)
          then 1 else 0 := by
      intro m₁ m₂ n h u v
      rw [spinorPowTensorHom_toMatrix, spinorPowCastIso_toMatrix, SoOddQHom.id_toMatrix,
        Matrix.one_apply]
      have hiff : (u = finAppendEquiv m₂ n _ (Equiv.piCongrLeft' _ (finCongr h)
            ((finAppendEquiv m₁ n _).symm v).1, ((finAppendEquiv m₁ n _).symm v).2)) ↔
          (((finAppendEquiv m₂ n _).symm u).1 = Equiv.piCongrLeft' _ (finCongr h)
              ((finAppendEquiv m₁ n _).symm v).1 ∧
            ((finAppendEquiv m₂ n _).symm u).2 = ((finAppendEquiv m₁ n _).symm v).2) := by
        constructor
        · intro hu; rw [hu, Equiv.symm_apply_apply]; exact ⟨rfl, rfl⟩
        · rintro ⟨h1, h2⟩
          apply (finAppendEquiv m₂ n _).symm.injective
          rw [Equiv.symm_apply_apply]; exact Prod.ext h1 h2
      simp only [hiff]
      by_cases h1 : ((finAppendEquiv m₂ n _).symm u).1 =
          Equiv.piCongrLeft' _ (finCongr h) ((finAppendEquiv m₁ n _).symm v).1
      · by_cases h2 : ((finAppendEquiv m₂ n _).symm u).2 = ((finAppendEquiv m₁ n _).symm v).2
        · simp only [h1, h2, and_self, ↓reduceIte, mul_one]
        · simp only [h1, h2, and_false, ↓reduceIte, mul_zero]
      · simp only [h1, false_and, ↓reduceIte, zero_mul]
    let e1 : (Fin ((a.len + b.len) + (a.len + b.len)) → Fin r → Bool) ≃
        (Fin ((b.len + a.len) + (a.len + b.len)) → Fin r → Bool) :=
      ((finAppendEquiv (a.len + b.len) (a.len + b.len) _).symm.trans
        (Equiv.prodCongr (Equiv.piCongrLeft' _ (finCongr (Nat.add_comm a.len b.len)))
          (Equiv.refl _))).trans (finAppendEquiv (b.len + a.len) (a.len + b.len) _)
    rw [hmul_eval _ e1 _ (hstep1 (Nat.add_comm a.len b.len))]
    rw [hmul_eval _
      (Equiv.piCongrLeft' _ (finCongr (Nat.add_assoc (b.len + a.len) a.len b.len)).symm)
      _ (hcastP _)]
    let e2 : (Fin (((b.len + a.len) + a.len) + b.len) → Fin r → Bool) ≃
        (Fin ((b.len + (a.len + a.len)) + b.len) → Fin r → Bool) :=
      ((finAppendEquiv ((b.len + a.len) + a.len) b.len _).symm.trans
        (Equiv.prodCongr (Equiv.piCongrLeft' _ (finCongr (Nat.add_assoc b.len a.len a.len)))
          (Equiv.refl _))).trans (finAppendEquiv (b.len + (a.len + a.len)) b.len _)
    rw [hmul_eval _ e2 _ (hstep1 (Nat.add_assoc b.len a.len a.len))]
    -- Extract the vector `v_mid : Fin ((b + (a+a)) + b) → ...`
    have hL : ∀ {m n : ℕ} (f : Fin m → Fin r → Bool) (g : Fin n → Fin r → Bool)
        (k : Fin (m + n)) (hk : k.1 < m) (c : Fin r), Fin.append f g k c = f ⟨k.1, hk⟩ c :=
      fun {m n} f g k hk c ↦ by
        have : k = Fin.castAdd n ⟨k.1, hk⟩ := Fin.ext rfl
        conv_lhs => rw [this, Fin.append_left]
    have hR : ∀ {m n : ℕ} (f : Fin m → Fin r → Bool) (g : Fin n → Fin r → Bool)
        (k : Fin (m + n)) (hk : m ≤ k.1) (c : Fin r),
        Fin.append f g k c = g ⟨k.1 - m, by omega⟩ c :=
      fun {m n} f g k hk c ↦ by
        have : k = Fin.natAdd m ⟨k.1 - m, by omega⟩ := Fin.ext (by simp; omega)
        conv_lhs => rw [this, Fin.append_right]
    have hvmid : (finAppendEquiv (b.len + (a.len + a.len)) b.len _).symm
        (e2 ((Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
          (finCongr (Nat.add_assoc (b.len + a.len) a.len b.len)).symm) (e1 x))) =
        (finAppendEquiv b.len (a.len + a.len) _ (uv.1, finAppendEquiv a.len a.len _ (uv.2, xy.1)),
          xy.2) := by
      simp only [e2, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply]
      apply Prod.ext
      · apply (finAppendEquiv b.len (a.len + a.len) _).symm.injective
        simp only [Equiv.symm_apply_apply]
        apply Prod.ext
        · ext j c
          simp only [e1, uv, w, p, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
            Equiv.piCongrLeft', finCongr, Prod.map_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
            Equiv.coe_fn_symm_mk, finAppendEquiv_apply, finAppendEquiv_symm_apply]
          refine (hL _ _ _ (by simp; omega) c).trans ?_
          exact congrArg (fun k ↦ x k c) (Fin.ext (by simp))
        · ext j c
          refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
          · simp only [e1, uv, w, p, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
              Equiv.piCongrLeft', finCongr, Prod.map_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
              Equiv.coe_fn_symm_mk, finAppendEquiv_apply, finAppendEquiv_symm_apply,
              Fin.append_left]
            refine (hL _ _ _ (by simp) c).trans ?_
            exact congrArg (fun k ↦ x k c) (Fin.ext (by simp; omega))
          · simp only [e1, xy, p, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
              Equiv.piCongrLeft', finCongr, Prod.map_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
              Equiv.coe_fn_symm_mk, finAppendEquiv_apply, finAppendEquiv_symm_apply,
              Fin.append_right]
            refine (hR _ _ _ (by simp) c).trans ?_
            exact congrArg (fun k ↦ x k c) (Fin.ext (by simp; omega))
      · ext j c
        simp only [e1, xy, p, Equiv.trans_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
          Equiv.piCongrLeft', finCongr, Prod.map_apply, Equiv.symm_symm, Equiv.coe_fn_mk,
          Equiv.coe_fn_symm_mk, finAppendEquiv_apply, finAppendEquiv_symm_apply]
        refine (hR _ _ _ (by simp; omega) c).trans ?_
        exact congrArg (fun k ↦ x k c) (Fin.ext (by simp; omega))
    let e3 : (Fin ((b.len + 0) + b.len) → Fin r → Bool) ≃
        (Fin (b.len + b.len) → Fin r → Bool) :=
      ((finAppendEquiv (b.len + 0) b.len _).symm.trans
        (Equiv.prodCongr (Equiv.piCongrLeft' _ (finCongr (Nat.add_zero b.len)))
          (Equiv.refl _))).trans (finAppendEquiv b.len b.len _)
    rw [Matrix.mul_apply]
    let z0 := finAppendEquiv (b.len + 0) b.len (Fin r → Bool)
      (finAppendEquiv b.len 0 _ (uv.1, Fin.elim0), xy.2)
    rw [Finset.sum_eq_single z0]
    · rw [hmul_eval _ e3 _ (hstep1 (Nat.add_zero b.len))]
      simp only [spinorPowTensorHom_toMatrix, SoOddQHom.id_toMatrix, Matrix.one_apply,
        spinorPowCatEps_toMatrix, hvmid, z0, Equiv.symm_apply_apply,
        ↓reduceIte, mul_one, one_mul]
      have he3 : (finAppendEquiv b.len b.len _).symm (e3 z0) = (uv.1, xy.2) := by
        simp only [e3, z0, Equiv.trans_apply, Equiv.symm_apply_apply, Equiv.prodCongr_apply,
          Prod.map_apply, Equiv.refl_apply]
        refine Prod.ext ?_ rfl
        ext j c
        simp only [Equiv.piCongrLeft', finCongr, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
          finAppendEquiv_apply]
        exact (hL _ _ _ (by simp) c).trans (congrArg (fun k ↦ uv.1 k c) (Fin.ext (by simp)))
      rw [he3]
    · intro z _ hz
      simp only [spinorPowTensorHom_toMatrix, SoOddQHom.id_toMatrix, Matrix.one_apply, hvmid,
        Equiv.symm_apply_apply]
      by_cases h2 : ((finAppendEquiv (b.len + 0) b.len _).symm z).2 = xy.2
      · by_cases h1 : ((finAppendEquiv b.len 0 _).symm
            ((finAppendEquiv (b.len + 0) b.len _).symm z).1).1 = uv.1
        · exfalso; apply hz
          apply (finAppendEquiv (b.len + 0) b.len _).symm.injective
          simp only [z0, Equiv.symm_apply_apply]
          refine Prod.ext ?_ h2
          apply (finAppendEquiv b.len 0 _).symm.injective
          simp only [Equiv.symm_apply_apply]
          exact Prod.ext h1 (Subsingleton.elim _ _)
        · simp only [h1, ↓reduceIte, zero_mul, mul_zero]
      · simp only [h2, ↓reduceIte, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hchain, spinorPowCatEps_toMatrix, spinorPowEps_toMatrix, spinorPowEps_toMatrix,
    spinorPowEps_toMatrix]
  have hcond : p.2 = spinorPowRevNot (a.len + b.len) r p.1 ↔
      xy.2 = spinorPowRevNot b.len r uv.1 ∧ xy.1 = spinorPowRevNot a.len r uv.2 := by
    have hrn : spinorPowRevNot (a.len + b.len) r p.1 =
        finAppendEquiv a.len b.len _
          (spinorPowRevNot a.len r uv.2, spinorPowRevNot b.len r uv.1) := by
      ext j c
      refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) j
      · simp only [finAppendEquiv_apply, Fin.append_left, spinorPowRevNot_apply]
        have h1 : p.1 (Fin.rev (Fin.castAdd b.len i)) c = uv.2 (Fin.rev i) c := by
          simp only [uv, w, finAppendEquiv_symm_apply, Equiv.piCongrLeft', finCongr,
            Equiv.coe_fn_mk]
          exact congrArg (fun k ↦ p.1 k c) (Fin.ext (by simp; omega))
        rw [h1]
      · simp only [finAppendEquiv_apply, Fin.append_right, spinorPowRevNot_apply]
        have h1 : p.1 (Fin.rev (Fin.natAdd a.len i)) c = uv.1 (Fin.rev i) c := by
          simp only [uv, w, finAppendEquiv_symm_apply, Equiv.piCongrLeft', finCongr,
            Equiv.coe_fn_mk]
          exact congrArg (fun k ↦ p.1 k c) (Fin.ext (by simp; omega))
        rw [h1]
    rw [hrn]
    constructor
    · intro hp
      have := congrArg (finAppendEquiv a.len b.len _).symm hp
      rw [Equiv.symm_apply_apply] at this
      change xy = (spinorPowRevNot a.len r uv.2, spinorPowRevNot b.len r uv.1) at this
      exact ⟨by rw [this], by rw [this]⟩
    · rintro ⟨h2, h1⟩
      apply (finAppendEquiv a.len b.len _).symm.injective
      rw [Equiv.symm_apply_apply]; exact Prod.ext h1 h2
  change _ = if p.2 = spinorPowRevNot (a.len + b.len) r p.1 then
      (spinorPowDualCoeff r (soOddRootUnit r k) (a.len + b.len) p.1 : ℂ) else 0
  by_cases h1 : xy.2 = spinorPowRevNot b.len r uv.1 <;>
    by_cases h2 : xy.1 = spinorPowRevNot a.len r uv.2
  · have hp : p.2 = spinorPowRevNot (a.len + b.len) r p.1 := hcond.mpr ⟨h1, h2⟩
    simp only [h1, h2, hp, ↓reduceIte]
    have hprod : spinorPowDualCoeff r (soOddRootUnit r k) b.len uv.1 *
        spinorPowDualCoeff r (soOddRootUnit r k) a.len uv.2 =
        spinorPowDualCoeff r (soOddRootUnit r k) (a.len + b.len) p.1 := by
      rw [spinorPowDualCoeff_eq, spinorPowDualCoeff_eq, spinorPowDualCoeff_eq]
      have hw_prod : (∏ j : Fin b.len, spinorDualCoeff r (soOddRootUnit r k) (uv.1 j)) *
          (∏ j : Fin a.len, spinorDualCoeff r (soOddRootUnit r k) (uv.2 j)) =
          ∏ j : Fin (b.len + a.len), spinorDualCoeff r (soOddRootUnit r k) (w j) := by
        rw [Fin.prod_univ_add]; rfl
      rw [hw_prod]
      exact Fintype.prod_equiv (finCongr (Nat.add_comm b.len a.len)) _ _ fun j ↦ by
        simp [w, Equiv.piCongrLeft', finCongr]
    rw [← Units.val_mul, hprod]
  · have hp : p.2 ≠ spinorPowRevNot (a.len + b.len) r p.1 := fun h ↦ h2 (hcond.mp h).2
    simp only [h1, h2, hp, ↓reduceIte, mul_zero]
  · have hp : p.2 ≠ spinorPowRevNot (a.len + b.len) r p.1 := fun h ↦ h1 (hcond.mp h).1
    simp only [h1, h2, hp, ↓reduceIte, zero_mul]
  · have hp : p.2 ≠ spinorPowRevNot (a.len + b.len) r p.1 := fun h ↦ h1 (hcond.mp h).1
    simp only [h1, h2, hp, ↓reduceIte, zero_mul]

private lemma spinorPowCat_doubleRightDual_ε :
    Functor.LaxMonoidal.ε (doubleRightDualFunctor (SoOddCat r k hr hk)) =
      𝟙 (𝟙_ (SoOddCat r k hr hk)) := by
  have hu : rightDualIso (RightRigidCategory.rightDual (𝟙_ (SoOddCat r k hr hk))).exact
      exactPairingUnit = Iso.refl (𝟙_ (SoOddCat r k hr hk)) := by
    apply Iso.ext
    apply ExactPairing.rightHom_ext
      (X := 𝟙_ (SoOddCat r k hr hk)) (Y := 𝟙_ (SoOddCat r k hr hk))
    rw [rightDualIso_hom_whiskerRight_evaluation]
    apply SoOddMor.ext
    change spinorPowCatEps r ℂ (soOddRootUnit r k) 0 =
      (spinorPowCastIso r ℂ (soOddRootUnit r k) (Nat.zero_add 0)).comp
        (spinorPowTensorHom (SoOddQHom.id _) (SoOddQHom.id _))
    ext y x
    have hy : y = Fin.elim0 := funext fun i ↦ Fin.elim0 i
    have hx : x = Fin.elim0 := funext fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_add 0) i)
    subst hy; subst hx
    rw [spinorPowCatEps_toMatrix, spinorPowEps_toMatrix]
    have hp : ((finAppendEquiv 0 0 (Fin r → Bool)).symm Fin.elim0).2 =
        spinorPowRevNot 0 r ((finAppendEquiv 0 0 (Fin r → Bool)).symm Fin.elim0).1 :=
      funext fun i ↦ Fin.elim0 i
    simp only [hp, ↓reduceIte, spinorPowDualCoeff_eq, Finset.univ_eq_empty, Finset.prod_empty,
      Units.val_one, SoOddQHom.comp_toMatrix, Matrix.mul_apply, spinorPowCastIso_toMatrix,
      spinorPowTensorHom_toMatrix, SoOddQHom.id_toMatrix, Matrix.one_apply]
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [hp]
    · intro z _ hz
      exact (hz (funext fun i ↦ Fin.elim0 (Fin.cast (Nat.zero_add 0) i))).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [doubleRightDualFunctor_ε, hu]
  simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp]
  exact ExactPairing.rightMate_id HasRightDual.exact

private lemma spinorPowCat_doubleRightDual_μ (a b : SoOddCat r k hr hk) :
    Functor.LaxMonoidal.μ (doubleRightDualFunctor (SoOddCat r k hr hk)) a b = 𝟙 (a ⊗ b) := by
  rw [doubleRightDualFunctor_μ]
  have hr1 : (rightDualTensorIso bᘁ aᘁ).inv =
      (soOddCatCastIso (hr := hr) (hk := hk) (Nat.add_comm a.len b.len)).hom := by
    symm; apply Iso.inv_ext'
    rw [spinorPowCat_rightDualTensorIso_hom]
    apply SoOddMor.ext
    exact spinorPowCastIso_comp_symm r ℂ (soOddRootUnit r k) (Nat.add_comm a.len b.len)
  rw [hr1, spinorPowCat_rightDualTensorIso_hom]
  apply SoOddMor.ext
  rw [SoOddCat.comp_hom, SoOddCat.rightAdjointMate_hom, soOddCatCastIso_hom_hom]
  have hmate : spinorPowMate (spinorPowCastIso r ℂ (soOddRootUnit r k)
      (Nat.add_comm a.len b.len)) =
      spinorPowCastIso r ℂ (soOddRootUnit r k) (Nat.add_comm b.len a.len) := by
    ext y x
    rw [spinorPowMate_toMatrix, spinorPowCastIso_toMatrix, spinorPowCastIso_toMatrix]
    have hiff : spinorPowRevNot (b.len + a.len) r x =
        Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool) (finCongr (Nat.add_comm a.len b.len))
          (spinorPowRevNot (a.len + b.len) r y) ↔
        y = Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
          (finCongr (Nat.add_comm b.len a.len)) x := by
      constructor
      · intro h; ext j c
        have hj := congrFun (congrFun h (Fin.rev (finCongr (Nat.add_comm b.len a.len).symm j))) c
        simp only [spinorPowRevNot_apply, Equiv.piCongrLeft', finCongr, Equiv.coe_fn_mk,
          Fin.rev_rev, Bool.not_inj_iff] at hj
        change y j c = x (Fin.cast (Nat.add_comm b.len a.len).symm j) c
        have hidx : (Fin.cast (Nat.add_comm a.len b.len).symm
            (Fin.rev (Fin.cast (Nat.add_comm b.len a.len).symm j))).rev = j := by
          ext; simp; omega
        convert hj.symm using 1
        exact congrArg (fun k ↦ y k c) hidx.symm
      · intro h; subst h; ext j c
        simp only [spinorPowRevNot_apply, Equiv.piCongrLeft', finCongr, Equiv.coe_fn_mk]
        congr 2; ext; simp; omega
    simp only [hiff]
    split_ifs with hy
    · subst hy
      have hcoef : spinorPowDualCoeff r (soOddRootUnit r k) (b.len + a.len) x =
          spinorPowDualCoeff r (soOddRootUnit r k) (a.len + b.len)
            (Equiv.piCongrLeft' (fun _ ↦ Fin r → Bool)
              (finCongr (Nat.add_comm b.len a.len)) x) := by
        rw [spinorPowDualCoeff_eq, spinorPowDualCoeff_eq]
        exact Fintype.prod_equiv (finCongr (Nat.add_comm b.len a.len)) _ _ fun j ↦ by
          simp [Equiv.piCongrLeft', finCongr]
      rw [hcoef, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
    · simp
  rw [hmate, spinorPowCastIso_comp, spinorPowCastIso_refl]; rfl

/-- The pivotal isomorphism component `φ_a : a ≅ aᘁᘁ`
(`((-1)^{r(r+1)/2})^a.len • 𝟙 a`). -/
noncomputable def soOddPivotalIsoApp (a : SoOddCat r k hr hk) :
    a ≅ (doubleRightDualFunctor (SoOddCat r k hr hk)).obj a where
  hom := ⟨spinorPowPivotal r ℂ (soOddRootUnit r k) a.len,
    spinorPowPivotal r _ _ a.len, soOddEvRoot_pivotal⟩
  inv := ⟨spinorPowPivotal r ℂ (soOddRootUnit r k) a.len,
    spinorPowPivotal r _ _ a.len, soOddEvRoot_pivotal⟩
  hom_inv_id := by
    apply SoOddMor.ext; exact spinorPowPivotal_comp_self r ℂ (soOddRootUnit r k) a.len
  inv_hom_id := by
    apply SoOddMor.ext; exact spinorPowPivotal_comp_self r ℂ (soOddRootUnit r k) a.len

noncomputable instance SoOddCat.instPivotalCategory :
    PivotalCategory (SoOddCat r k hr hk) where
  pivotalIso := NatIso.ofComponents soOddPivotalIsoApp fun f ↦ by
    apply SoOddMor.ext
    change (spinorPowPivotal r ℂ (soOddRootUnit r k) _).comp f.hom =
      ((fᘁ)ᘁ).hom.comp (spinorPowPivotal r ℂ (soOddRootUnit r k) _)
    rw [SoOddCat.rightAdjointMate_hom, SoOddCat.rightAdjointMate_hom]
    exact spinorPowPivotal_naturality f.hom
  pivotalIso_isMonoidal :=
    { unit := by
        rw [Functor.LaxMonoidal.id_ε, Category.id_comp, spinorPowCat_doubleRightDual_ε]
        apply SoOddMor.ext
        change spinorPowPivotal r ℂ (soOddRootUnit r k) 0 = SoOddQHom.id _
        ext y x
        simp only [spinorPowPivotal_toMatrix, SoOddQHom.id_toMatrix, pow_zero, Units.val_one,
          one_smul]
      tensor := fun a b ↦ by
        rw [Functor.LaxMonoidal.id_μ, Category.id_comp]
        change (soOddPivotalIsoApp (a ⊗ b)).hom =
          ((soOddPivotalIsoApp a).hom ⊗ₘ (soOddPivotalIsoApp b).hom) ≫
            Functor.LaxMonoidal.μ (doubleRightDualFunctor (SoOddCat r k hr hk)) a b
        apply SoOddMor.ext
        rw [SoOddCat.comp_hom,
          congrArg SoOddMor.hom (spinorPowCat_doubleRightDual_μ a b), SoOddCat.id_hom]
        change (spinorPowPivotal r ℂ (soOddRootUnit r k) (a.len + b.len)) =
          (SoOddQHom.id (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) (a.len + b.len))).comp
            (spinorPowTensorHom (spinorPowPivotal r ℂ (soOddRootUnit r k) a.len)
              (spinorPowPivotal r ℂ (soOddRootUnit r k) b.len))
        rw [SoOddQHom.id_comp]
        ext y x
        simp only [spinorPowPivotal_toMatrix, spinorPowTensorHom_toMatrix, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, pow_add, Units.val_mul]
        by_cases hyx : y = x
        · subst hyx; simp
        · have hne : (finAppendEquiv a.len b.len _).symm y ≠
              (finAppendEquiv a.len b.len _).symm x :=
            fun h ↦ hyx ((finAppendEquiv a.len b.len _).symm.injective h)
          simp only [hyx, ↓reduceIte, mul_zero]
          by_cases h1 : ((finAppendEquiv a.len b.len _).symm y).1 =
              ((finAppendEquiv a.len b.len _).symm x).1
          · have h2 : ((finAppendEquiv a.len b.len _).symm y).2 ≠
                ((finAppendEquiv a.len b.len _).symm x).2 :=
              fun h2 ↦ hne (Prod.ext h1 h2)
            simp only [h1, h2, ↓reduceIte, mul_zero]
          · simp only [h1, ↓reduceIte, mul_zero, zero_mul] }

@[simp]
lemma SoOddCat.pivotalIsoApp_hom_hom (a : SoOddCat r k hr hk) :
    (pivotalIsoApp a).hom.hom = spinorPowPivotal r ℂ (soOddRootUnit r k) a.len := by
  rw [← pivotalIso_hom_app]; rfl

@[simp]
lemma SoOddCat.pivotalIsoApp_inv_hom (a : SoOddCat r k hr hk) :
    (pivotalIsoApp a).inv.hom = spinorPowPivotal r ℂ (soOddRootUnit r k) a.len := by
  rw [← pivotalIso_inv_app]; rfl

private lemma soOddCat_rightTrace_entry {a : SoOddCat r k hr hk} (f : a ⟶ a)
    (y x : Fin 0 → Fin r → Bool) :
    (rightTrace f).hom.toMatrix y x = spinorPowPivotalTrace f.hom := by
  have h1 : (rightTrace f).hom = (spinorPowZeroIsoInv r ℂ (soOddRootUnit r k)).comp
      (((spinorPowEps r ℂ (soOddRootUnit r k) a.len).comp
        ((SoOddQHom.tensorHom
          ((spinorPowPivotal r ℂ (soOddRootUnit r k) a.len).comp f.hom)
          (SoOddQHom.id _)).comp
          (spinorPowEta r ℂ (soOddRootUnit r k) a.len))).comp
        (spinorPowZeroIso r ℂ (soOddRootUnit r k))) := by
    rw [rightTrace_eq_pivotalIsoApp]
    simp only [SoOddCat.comp_hom, SoOddCat.evaluation_hom, SoOddCat.coevaluation_hom,
      SoOddCat.whiskerRight_hom, SoOddCat.pivotalIsoApp_hom_hom]
    simp only [SoOddCat.rightDual_eq]
    rw [← spinorPowTensorHom_eq_addIso_comp, ← spinorPowTensorHom_eq_addIso_comp]
    dsimp only [spinorPowCatEps, spinorPowCatEta]
    simp only [SoOddQHom.comp_assoc]
    rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ _ a.len a.len), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp, ← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ _ a.len a.len),
      spinorPowAddIsoInv_comp, SoOddQHom.id_comp,
      ← SoOddQHom.comp_assoc (SoOddQHom.tensorHom (spinorPowPivotal _ _ _ _) _),
      spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp,
      ← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ _ a.len a.len), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp]
  rw [h1]
  have hmat : ((spinorPowZeroIsoInv r ℂ (soOddRootUnit r k)).comp
      (((spinorPowEps r ℂ (soOddRootUnit r k) a.len).comp
        ((SoOddQHom.tensorHom
          ((spinorPowPivotal r ℂ (soOddRootUnit r k) a.len).comp f.hom)
          (SoOddQHom.id _)).comp
          (spinorPowEta r ℂ (soOddRootUnit r k) a.len))).comp
        (spinorPowZeroIso r ℂ (soOddRootUnit r k)))).toMatrix y x =
      ((spinorPowEps r ℂ (soOddRootUnit r k) a.len).comp
        ((SoOddQHom.tensorHom
          ((spinorPowPivotal r ℂ (soOddRootUnit r k) a.len).comp f.hom)
          (SoOddQHom.id _)).comp
          (spinorPowEta r ℂ (soOddRootUnit r k) a.len))).toMatrix PUnit.unit PUnit.unit := by
    simp only [SoOddQHom.comp_toMatrix, Matrix.mul_apply, Fintype.sum_unique,
      spinorPowZeroIsoInv_toMatrix, spinorPowZeroIso_toMatrix, one_mul, mul_one]
  rw [hmat, spinorPow_rightTrace_eq f.hom, ← spinorPowPivotalTrace_def]

private lemma soOddCat_leftTrace_entry {a : SoOddCat r k hr hk} (f : a ⟶ a)
    (y x : Fin 0 → Fin r → Bool) :
    (leftTrace f).hom.toMatrix y x =
      Matrix.trace ((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a.len).neg.kTwoRhoOp *
        f.hom.toMatrix) := by
  have h1 : (leftTrace f).hom = (spinorPowZeroIsoInv r ℂ (soOddRootUnit r k)).comp
      (((spinorPowEps r ℂ (soOddRootUnit r k) a.len).comp
        ((SoOddQHom.tensorHom (SoOddQHom.id _)
          (f.hom.comp (spinorPowPivotal r ℂ (soOddRootUnit r k) a.len))).comp
          (spinorPowEta r ℂ (soOddRootUnit r k) a.len))).comp
        (spinorPowZeroIso r ℂ (soOddRootUnit r k))) := by
    rw [leftTrace_eq_pivotalIsoApp]
    simp only [SoOddCat.comp_hom, SoOddCat.evaluation_hom, SoOddCat.coevaluation_hom,
      SoOddCat.whiskerLeft_hom, SoOddCat.pivotalIsoApp_inv_hom]
    simp only [SoOddCat.rightDual_eq]
    rw [← spinorPowTensorHom_eq_addIso_comp, ← spinorPowTensorHom_eq_addIso_comp]
    dsimp only [spinorPowCatEps, spinorPowCatEta]
    simp only [SoOddQHom.comp_assoc]
    rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ _ a.len a.len), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp, ← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ _ a.len a.len),
      spinorPowAddIsoInv_comp, SoOddQHom.id_comp,
      ← SoOddQHom.comp_assoc (SoOddQHom.tensorHom _ f.hom),
      spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp,
      ← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ _ a.len a.len), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp]
  have hcomm : f.hom.comp (spinorPowPivotal r ℂ (soOddRootUnit r k) a.len) =
      (spinorPowPivotal r ℂ (soOddRootUnit r k) a.len).comp f.hom := by
    ext u v; simp [spinorPowPivotal_toMatrix]
  rw [h1, hcomm]
  have hmat : ((spinorPowZeroIsoInv r ℂ (soOddRootUnit r k)).comp
      (((spinorPowEps r ℂ (soOddRootUnit r k) a.len).comp
        ((SoOddQHom.tensorHom (SoOddQHom.id _)
          ((spinorPowPivotal r ℂ (soOddRootUnit r k) a.len).comp f.hom)).comp
          (spinorPowEta r ℂ (soOddRootUnit r k) a.len))).comp
        (spinorPowZeroIso r ℂ (soOddRootUnit r k)))).toMatrix y x =
      ((spinorPowEps r ℂ (soOddRootUnit r k) a.len).comp
        ((SoOddQHom.tensorHom (SoOddQHom.id _)
          ((spinorPowPivotal r ℂ (soOddRootUnit r k) a.len).comp f.hom)).comp
          (spinorPowEta r ℂ (soOddRootUnit r k) a.len))).toMatrix PUnit.unit PUnit.unit := by
    simp only [SoOddQHom.comp_toMatrix, Matrix.mul_apply, Fintype.sum_unique,
      spinorPowZeroIsoInv_toMatrix, spinorPowZeroIso_toMatrix, one_mul, mul_one]
  rw [hmat, spinorPow_leftTrace_eq f.hom]

noncomputable instance SoOddCat.instSphericalCategory :
    SphericalCategory (SoOddCat r k hr hk) where
  leftTrace_eq_rightTrace {a} f := by
    apply SoOddMor.ext; ext y x
    rw [soOddCat_leftTrace_entry f y x, soOddCat_rightTrace_entry f y x]
    obtain ⟨fr, hfr⟩ := f.hasReg
    rw [← hfr]
    exact soOdd_spherical_trace_eq hr hk fr

end RigidPivotalSpherical

/-! ### 5. Explicit Scalar, Trace, Twist, and Hopf-Link Evaluations -/

section Evaluations

variable {r k : ℕ} {hr : 2 ≤ r} {hk : 1 ≤ k}

/-- Canonical `ℂ`-algebra isomorphism `End (𝟙_ (SoOddCat r k hr hk)) ≃ₐ[ℂ] ℂ`
reading the unique matrix entry at `Fin.elim0`. -/
noncomputable def soOddUnitEndAlgEquiv :
    End (𝟙_ (SoOddCat r k hr hk)) ≃ₐ[ℂ] ℂ where
  toFun f := f.asHom.hom.toMatrix Fin.elim0 Fin.elim0
  invFun z := End.of (z • 𝟙 (𝟙_ (SoOddCat r k hr hk)))
  left_inv f := by
    apply End.ext; apply SoOddMor.ext
    change SoOddQHom.smul (f.asHom.hom.toMatrix Fin.elim0 Fin.elim0)
      (SoOddQHom.id (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) 0)) = f.asHom.hom
    ext y x
    have hy : y = Fin.elim0 := Subsingleton.elim y _
    have hx : x = Fin.elim0 := Subsingleton.elim x _
    subst hy; subst hx
    simp only [SoOddQHom.smul_toMatrix, SoOddQHom.id_toMatrix, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
  right_inv z := by
    change (SoOddQHom.smul z
      (SoOddQHom.id (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) 0))).toMatrix
      Fin.elim0 Fin.elim0 = z
    simp only [SoOddQHom.smul_toMatrix, SoOddQHom.id_toMatrix, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
  map_mul' f g := by
    change ∑ j : Fin 0 → Fin r → Bool,
        f.asHom.hom.toMatrix Fin.elim0 j * g.asHom.hom.toMatrix j Fin.elim0 =
      f.asHom.hom.toMatrix Fin.elim0 Fin.elim0 * g.asHom.hom.toMatrix Fin.elim0 Fin.elim0
    rw [Finset.sum_eq_single Fin.elim0]
    · intro z _ hz; exact (hz (Subsingleton.elim z _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  map_add' f g := rfl
  commutes' z := by
    change (SoOddQHom.smul z
      (SoOddQHom.id (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) 0))).toMatrix
      Fin.elim0 Fin.elim0 = z
    simp only [SoOddQHom.smul_toMatrix, SoOddQHom.id_toMatrix, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]

@[simp]
lemma soOddUnitEndAlgEquiv_apply (f : End (𝟙_ (SoOddCat r k hr hk))) :
    soOddUnitEndAlgEquiv f = f.asHom.hom.toMatrix Fin.elim0 Fin.elim0 := rfl

@[simp]
lemma soOddUnitEndAlgEquiv_symm_apply (z : ℂ) :
    (soOddUnitEndAlgEquiv (hr := hr) (hk := hk)).symm z =
      End.of (z • 𝟙 (𝟙_ (SoOddCat r k hr hk))) := rfl

/-- The categorical trace on `SoOddCat r k hr hk` equals `spinorPowPivotalTrace`. -/
theorem soOddCat_trace_eq {a : SoOddCat r k hr hk} (f : a ⟶ a) :
    soOddUnitEndAlgEquiv (End.of (trace f)) = spinorPowPivotalTrace f.hom := by
  rw [trace_eq_rightTrace, soOddUnitEndAlgEquiv_apply]
  exact soOddCat_rightTrace_entry f Fin.elim0 Fin.elim0

/-- The categorical trace on `SoOddCat r k hr hk` as a scalar multiple of `𝟙 (𝟙_ _)`. -/
lemma soOddCat_trace_eq_smul {a : SoOddCat r k hr hk} (f : a ⟶ a) :
    trace f = spinorPowPivotalTrace f.hom • 𝟙 (𝟙_ (SoOddCat r k hr hk)) := by
  have h := congrArg (soOddUnitEndAlgEquiv (hr := hr) (hk := hk)).symm (soOddCat_trace_eq f)
  rw [AlgEquiv.symm_apply_apply, soOddUnitEndAlgEquiv_symm_apply] at h
  exact congrArg End.asHom h

/-- The balanced twist induced by `TauCeti.balancedOfBraidedPivotal` on `SoOddCat r k hr hk`
matches `spinorPowTwist` on the nose. -/
theorem soOddCat_twist_hom (a : SoOddCat r k hr hk) :
    ((balancedOfBraidedPivotal (SoOddCat r k hr hk)).twist.hom.app a).hom =
      spinorPowTwist r ℂ (soOddRootUnit r k) a.len := by
  rw [balancedOfBraidedPivotal_twist_hom_app, drinfeldIso_inv_eq]
  simp only [SoOddCat.comp_hom, SoOddCat.pivotalIsoApp_hom_hom, SoOddCat.rightUnitor_hom_hom,
    SoOddCat.rightUnitor_inv_hom, SoOddCat.whiskerLeft_hom, SoOddCat.whiskerRight_hom,
    SoOddCat.associator_hom_hom, SoOddCat.associator_inv_hom, SoOddCat.braiding_hom_hom,
    SoOddCat.evaluation_hom, SoOddCat.coevaluation_hom]
  simp only [SoOddCat.rightDual_eq, SoOddCat.tensorUnit_len, SoOddCat.tensorObj_len]
  let s := soOddRootUnit r k
  let n := a.len
  let X := SoOddQMod.spinorPow r ℂ s n
  rw [spinorPowTwist_eq, ← spinorPowTensorHom_eq_addIso_comp,
    ← spinorPowTensorHom_eq_addIso_comp, ← spinorPowTensorHom_eq_addIso_comp,
    spinorPowCatBraid_def]
  dsimp only [spinorPowCatEps, spinorPowCatEta]
  have hR_inv := spinorPowAddIsoInv_comp_cast_add_zero (r := r) (R := ℂ) (s := s) n
  have hA_inv := spinorPowCastIso_comp_addIso_assoc_inv (r := r) (R := ℂ) (s := s) n
  simp only [SoOddQHom.comp_assoc]
  rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ s n 0), hR_inv]
  have h1 : (SoOddQHom.tensorHom (SoOddQHom.id X)
      ((spinorPowAddIso r ℂ s n n).comp
        ((spinorPowEta r ℂ s n).comp (spinorPowZeroIso r ℂ s)))).comp
      (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowZeroIsoInv r ℂ s)) =
      (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowAddIso r ℂ s n n)).comp
        (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowEta r ℂ s n)) := by
    rw [spinorPowTensorHom_comp_tensorHom_eq, spinorPowTensorHom_comp_tensorHom_eq]
    simp only [SoOddQHom.comp_assoc, spinorPowZeroIso_comp_inv,
      SoOddQHom.comp_id]
  simp only [SoOddQHom.comp_assoc]
  rw [← SoOddQHom.comp_assoc (SoOddQHom.tensorHom (SoOddQHom.id X)
      ((spinorPowAddIso r ℂ s n n).comp _)), h1]
  simp only [SoOddQHom.comp_assoc]
  rw [← SoOddQHom.comp_assoc (spinorPowAddIso r ℂ s n (n + n)),
    ← SoOddQHom.comp_assoc (spinorPowCastIso r ℂ s (Nat.add_assoc n n n).symm), hA_inv]
  simp only [SoOddQHom.comp_assoc]
  rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ s (n + n) n), spinorPowAddIsoInv_comp,
    SoOddQHom.id_comp,
    ← SoOddQHom.comp_assoc (SoOddQHom.tensorHom ((spinorPowAddIso r ℂ s n n).comp _) _),
    spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
  simp only [SoOddQHom.comp_assoc]
  rw [spinorPowAddIsoInv_comp, SoOddQHom.comp_id]
  have h2 : SoOddQHom.tensorHom ((spinorPowAddIso r ℂ s n n).comp (spinorPowBraid r ℂ s n n))
      (SoOddQHom.id X) =
      (SoOddQHom.tensorHom (spinorPowAddIso r ℂ s n n) (SoOddQHom.id X)).comp
        (SoOddQHom.tensorHom (spinorPowBraid r ℂ s n n) (SoOddQHom.id X)) := by
    rw [spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
  rw [h2]
  simp only [SoOddQHom.comp_assoc]
  rw [← SoOddQHom.comp_assoc (spinorPowAddIso r ℂ s (n + n) n),
    ← SoOddQHom.comp_assoc (spinorPowCastIso r ℂ s (Nat.add_assoc n n n)),
    spinorPowCastIso_comp_addIso_assoc]
  simp only [SoOddQHom.comp_assoc]
  rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ s n (n + n)), spinorPowAddIsoInv_comp,
    SoOddQHom.id_comp,
    ← SoOddQHom.comp_assoc (SoOddQHom.tensorHom (SoOddQHom.id X) _),
    spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
  simp only [SoOddQHom.comp_assoc]
  rw [spinorPowAddIsoInv_comp, SoOddQHom.comp_id]
  have h3 : SoOddQHom.tensorHom (SoOddQHom.id X)
      ((spinorPowZeroIsoInv r ℂ s).comp (spinorPowEps r ℂ s n)) =
      (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowZeroIsoInv r ℂ s)).comp
        (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowEps r ℂ s n)) := by
    rw [spinorPowTensorHom_comp_tensorHom_eq, SoOddQHom.id_comp]
  rw [h3]
  simp only [SoOddQHom.comp_assoc]
  rw [← SoOddQHom.comp_assoc (spinorPowCastIso r ℂ s (Nat.add_zero n)),
    spinorPowCastIso_comp_addIso_zero_right]
  simp only [SoOddQHom.comp_assoc]
  rw [← SoOddQHom.comp_assoc
            (SoOddQHom.tensorHom (SoOddQHom.id X) (spinorPowZeroIso r ℂ s)),
    spinorPowTensorHom_comp_tensorHom_eq, spinorPowZeroIso_comp_inv, SoOddQHom.id_comp]
  have hid : SoOddQHom.tensorHom (SoOddQHom.id X)
      (SoOddQHom.id (SoOddQMod.trivial r ℂ s)) = SoOddQHom.id _ := by
    apply SoOddQHom.ext; exact Matrix.one_kronecker_one
  rw [hid, SoOddQHom.id_comp]

/-- The categorical trace of `(β_ a b).hom ≫ (β_ b a).hom ≫ (p ⊗ₘ q)` equals the
Hopf link matrix trace appearing in `soOddRegIrred_hopfLinkC`. -/
theorem soOddCat_trace_doubleBraid_comp_tensorHom {a b : SoOddCat r k hr hk}
    (p : a ⟶ a) (q : b ⟶ b) :
    soOddUnitEndAlgEquiv (End.of (trace ((β_ a b).hom ≫ (β_ b a).hom ≫ (p ⊗ₘ q)))) =
      Matrix.trace
        (((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a.len).tensor
          (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) b.len)).kTwoRhoOp *
          ((SoOddQHom.tensorHom p.hom q.hom).comp
            ((spinorPowBraid r ℂ (soOddRootUnit r k) b.len a.len).comp
              (spinorPowBraid r ℂ (soOddRootUnit r k) a.len b.len))).toMatrix) := by
  rw [soOddCat_trace_eq, spinorPowPivotalTrace_def]
  have hcomp : ((β_ a b).hom ≫ (β_ b a).hom ≫ (p ⊗ₘ q)).hom =
      (spinorPowAddIso r ℂ (soOddRootUnit r k) a.len b.len).comp
        (((SoOddQHom.tensorHom p.hom q.hom).comp
          ((spinorPowBraid r ℂ (soOddRootUnit r k) b.len a.len).comp
            (spinorPowBraid r ℂ (soOddRootUnit r k) a.len b.len))).comp
          (spinorPowAddIsoInv r ℂ (soOddRootUnit r k) a.len b.len)) := by
    simp only [SoOddCat.comp_hom, SoOddCat.braiding_hom_hom, SoOddCat.tensorHom_hom]
    rw [← spinorPowTensorHom_eq_addIso_comp, spinorPowCatBraid_def, spinorPowCatBraid_def]
    simp only [SoOddQHom.comp_assoc]
    rw [← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ _ a.len b.len), spinorPowAddIsoInv_comp,
      SoOddQHom.id_comp, ← SoOddQHom.comp_assoc (spinorPowAddIsoInv r ℂ _ b.len a.len),
      spinorPowAddIsoInv_comp, SoOddQHom.id_comp]
  rw [hcomp]
  let e := finAppendEquiv a.len b.len (Fin r → Bool)
  let A := ((SoOddQHom.tensorHom p.hom q.hom).comp
    ((spinorPowBraid r ℂ (soOddRootUnit r k) b.len a.len).comp
      (spinorPowBraid r ℂ (soOddRootUnit r k) a.len b.len))).toMatrix
  change Matrix.trace ((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) (a.len + b.len)).kTwoRhoOp *
      ((spinorPowAddIso r ℂ (soOddRootUnit r k) a.len b.len).toMatrix *
        (A * (spinorPowAddIsoInv r ℂ (soOddRootUnit r k) a.len b.len).toMatrix))) =
    Matrix.trace (((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a.len).tensor
      (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) b.len)).kTwoRhoOp * A)
  simp only [Matrix.trace, Matrix.diag]
  refine Fintype.sum_equiv e.symm _ _ fun z ↦ ?_
  have hL : ((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) (a.len + b.len)).kTwoRhoOp *
      ((spinorPowAddIso r ℂ (soOddRootUnit r k) a.len b.len).toMatrix *
        (A * (spinorPowAddIsoInv r ℂ (soOddRootUnit r k) a.len b.len).toMatrix))) z z =
      (((soOddRootUnit r k ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
        ((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) (a.len + b.len)).wt z) : ℂˣ) : ℂ) *
        A (e.symm z) (e.symm z) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · simp only [SoOddQMod.kTwoRhoOp_apply, ↓reduceIte]
      congr 1
      rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm z)]
      · rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm z)]
        · simp only [spinorPowAddIso_toMatrix, spinorPowAddIsoInv_toMatrix,
            show finAppendEquiv a.len b.len _ (e.symm z) = z from e.apply_symm_apply z,
            show (finAppendEquiv a.len b.len _).symm z = e.symm z from rfl,
            ↓reduceIte, one_mul, mul_one]
        · intro q _ hq
          simp only [spinorPowAddIsoInv_toMatrix,
            show (finAppendEquiv a.len b.len _).symm z = e.symm z from rfl,
            hq, ↓reduceIte, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro q _ hq
        have hne : z ≠ finAppendEquiv a.len b.len _ q := fun h ↦
          hq ((Equiv.eq_symm_apply e).mpr h.symm)
        simp only [spinorPowAddIso_toMatrix, hne, ↓reduceIte, zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j _ hj; rw [SoOddQMod.kTwoRhoOp_apply]; simp only [Ne.symm hj, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hR : (((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a.len).tensor
        (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) b.len)).kTwoRhoOp * A)
        (e.symm z) (e.symm z) =
      (((soOddRootUnit r k ^ 2) ^ soOddWeightDot r (soOddTwoRho r)
        (((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a.len).tensor
          (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) b.len)).wt (e.symm z)) : ℂˣ) : ℂ) *
        A (e.symm z) (e.symm z) := by
    rw [Matrix.mul_apply, Finset.sum_eq_single (e.symm z)]
    · simp only [SoOddQMod.kTwoRhoOp_apply, ↓reduceIte]
    · intro j _ hj; rw [SoOddQMod.kTwoRhoOp_apply]; simp only [Ne.symm hj, ↓reduceIte, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hL, hR]
  have hwt : (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) (a.len + b.len)).wt z =
      ((SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) a.len).tensor
        (SoOddQMod.spinorPow r ℂ (soOddRootUnit r k) b.len)).wt (e.symm z) := by
    have h := spinorPow_append_wt r ℂ (soOddRootUnit r k) a.len b.len (e.symm z)
    rwa [Equiv.apply_symm_apply] at h
  rw [hwt]

end Evaluations

end CategoryTheory
