/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization.CuspFormalCompletion

/-!
# Flatness of Power Series, Tensor-Localization Equivalences, and Punctured-Disc Descent

This module provides commutative-algebraic descent and base-change primitives used in the formal
cusp completion of the modular curve `X₁(L)`:

* `moduleFlat_polynomial_powerSeries`: flatness of `A[X] → A⟦X⟧` for any Noetherian ring `A`.
* `ringHomTensorLift`, `tensorBaseRingEquiv`: diamond-free ring lifts and base-change equivalences
  for tensor products along ring equivalences.
* `tensorLocalizationAwayEquiv`, `tensorPolyInvEquivOfEquiv`: base-change equivalences for
  localizing away from an element already invertible in the base, and for exchanging a polynomial
  parameter `X` with its reciprocal unit.
* `injective_of_lTensor_tatePuncturedDisc_injective`,
  `exists_pow_smul_mem_range_of_lTensor_tatePuncturedDisc_surjective`: descent of injectivity and
  bounded `X`-power cokernel annihilation from `TatePuncturedDisc A L` to `A⟦X⟧` using the free
  `A⟦X⟧`-projection `tateBranchProj0 A L`.

All results are proved under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`).

## References

* H. Matsumura, *Commutative Ring Theory*, Cambridge Studies in Advanced Mathematics 8, Cambridge
  University Press, 1986, §8.
* P. Deligne and M. Rapoport, *Les schémas de modules de courbes elliptiques*, Lecture Notes in
  Mathematics 349, Springer, 1973, Chapitre VII.
-/

public noncomputable section

open scoped Polynomial PowerSeries NumberField TensorProduct
open CategoryTheory AlgebraicGeometry TauCeti

namespace PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization

instance instNeZeroCuspWidth {L : ℕ} [NeZero L] (c : CuspIndex L) :
    NeZero (cuspWidth c : ℕ) :=
  ⟨(cuspWidth c).ne_zero⟩

instance instNeZeroCuspStabCard {L : ℕ} [NeZero L] (c : CuspIndex L) :
    NeZero (cuspStabCard c : ℕ) :=
  ⟨(cuspStabCard c).ne_zero⟩

/-! ### Section 1: Flatness of `A[X] → A⟦X⟧`, Localization-Tensor, and Punctured-Disc Descent -/

section AbstractHelpers

/-- For any Noetherian commutative ring `A`, `A⟦X⟧` is flat over `A[X]`. -/
theorem moduleFlat_polynomial_powerSeries (A : Type*) [CommRing A] [IsNoetherianRing A] :
    Module.Flat A[X] A⟦X⟧ := by
  have _ : IsNoetherianRing (MvPolynomial Unit A) := inferInstance
  let eP : A[X] ≃ₐ[A] MvPolynomial Unit A := (MvPolynomial.uniqueAlgEquiv A Unit).symm
  let eC : MvPowerSeries Unit A ≃ₐ[MvPolynomial Unit A]
      AdicCompletion (MvPolynomial.idealOfVars Unit A) (MvPolynomial Unit A) :=
    MvPowerSeries.toAdicCompletionAlgEquiv Unit A
  have hflat_mv : RingHom.Flat
      (algebraMap (MvPolynomial Unit A)
        (AdicCompletion (MvPolynomial.idealOfVars Unit A) (MvPolynomial Unit A))) :=
    RingHom.flat_algebraMap_iff.mpr
      (AdicCompletion.flat_of_isNoetherian (MvPolynomial.idealOfVars Unit A))
  have hflat_comp : RingHom.Flat
      (eC.symm.toRingHom.comp
        ((algebraMap (MvPolynomial Unit A)
          (AdicCompletion (MvPolynomial.idealOfVars Unit A) (MvPolynomial Unit A))).comp
          eP.toRingHom)) :=
    ((RingHom.Flat.of_bijective eP.bijective).comp hflat_mv).comp
      (RingHom.Flat.of_bijective eC.symm.bijective)
  have heq : (algebraMap A[X] A⟦X⟧) =
      eC.symm.toRingHom.comp
        ((algebraMap (MvPolynomial Unit A)
          (AdicCompletion (MvPolynomial.idealOfVars Unit A) (MvPolynomial Unit A))).comp
          eP.toRingHom) := by
    refine Polynomial.ringHom_ext (fun a ↦ ?_) ?_
    · have h1 : eP (Polynomial.C a) = MvPolynomial.C a := eP.commutes a
      change (algebraMap A[X] A⟦X⟧) (Polynomial.C a) =
        eC.symm (algebraMap (MvPolynomial Unit A) _ (eP (Polynomial.C a)))
      rw [h1, ← eC.commutes, AlgEquiv.symm_apply_apply]
      change ((Polynomial.C a : A[X]) : A⟦X⟧) =
        ((MvPolynomial.C a : MvPolynomial Unit A) : MvPowerSeries Unit A)
      rw [Polynomial.coe_C, MvPolynomial.coe_C]
      rfl
    · have h1 : eP Polynomial.X = MvPolynomial.X () := by
        apply eP.symm.injective
        rw [AlgEquiv.symm_apply_apply]
        exact (MvPolynomial.eval₂_X Polynomial.C (fun _ : Unit ↦ (Polynomial.X : A[X])) ()).symm
      change (algebraMap A[X] A⟦X⟧) Polynomial.X =
        eC.symm (algebraMap (MvPolynomial Unit A) _ (eP Polynomial.X))
      rw [h1, ← eC.commutes, AlgEquiv.symm_apply_apply]
      change ((Polynomial.X : A[X]) : A⟦X⟧) =
        ((MvPolynomial.X () : MvPolynomial Unit A) : MvPowerSeries Unit A)
      rw [Polynomial.coe_X, MvPolynomial.coe_X]
      rfl
  exact RingHom.flat_algebraMap_iff.mp (heq ▸ hflat_comp)

/-- If `r : R₀` maps to a unit in `T`, then base-changing `M → M[1/r]` along `R₀ → T` yields a
`T`-algebra isomorphism `T ⊗[R₀] M ≃ₐ[T] T ⊗[R₀] M_loc`. -/
def tensorLocalizationAwayEquiv {R₀ T M M_loc : Type*} [CommRing R₀] [CommRing T] [CommRing M]
    [CommRing M_loc] [Algebra R₀ T] [Algebra R₀ M] [Algebra M M_loc] [Algebra R₀ M_loc]
    [IsScalarTower R₀ M M_loc] (r : R₀) (hr : IsUnit (algebraMap R₀ T r))
    [IsLocalization.Away (algebraMap R₀ M r) M_loc] :
    T ⊗[R₀] M ≃ₐ[T] T ⊗[R₀] M_loc := by
  let fwd : T ⊗[R₀] M →ₐ[T] T ⊗[R₀] M_loc :=
    Algebra.TensorProduct.map (AlgHom.id T T) (IsScalarTower.toAlgHom R₀ M M_loc)
  let incL : T →ₐ[R₀] T ⊗[R₀] M :=
    Algebra.TensorProduct.includeLeft (R := R₀) (S := R₀) (A := T) (B := M)
  let incR : M →ₐ[R₀] T ⊗[R₀] M := Algebra.TensorProduct.includeRight
  have hr_unit : IsUnit (incR (algebraMap R₀ M r)) := by
    have heq : incR (algebraMap R₀ M r) = incL (algebraMap R₀ T r) := by
      change (1 : T) ⊗ₜ[R₀] algebraMap R₀ M r = algebraMap R₀ T r ⊗ₜ[R₀] (1 : M)
      rw [Algebra.algebraMap_eq_smul_one (A := M), Algebra.algebraMap_eq_smul_one (A := T),
        TensorProduct.smul_tmul]
    rw [heq]
    exact hr.map incL.toRingHom
  let liftRing : M_loc →+* T ⊗[R₀] M :=
    IsLocalization.Away.lift (algebraMap R₀ M r) (g := incR.toRingHom) hr_unit
  let liftAlg : M_loc →ₐ[R₀] T ⊗[R₀] M :=
    { liftRing with
      commutes' := fun a ↦ by
        rw [IsScalarTower.algebraMap_apply R₀ M M_loc]
        exact (IsLocalization.Away.lift_eq (algebraMap R₀ M r) hr_unit
          (algebraMap R₀ M a)).trans (incR.commutes a) }
  let bwd : T ⊗[R₀] M_loc →ₐ[T] T ⊗[R₀] M :=
    Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft liftAlg
      (fun _ _ ↦ Commute.all _ _)
  have hbwd_one : ∀ z : M_loc, bwd ((1 : T) ⊗ₜ[R₀] z) = liftAlg z := fun z ↦ by
    change Algebra.TensorProduct.lift Algebra.TensorProduct.includeLeft liftAlg _
        ((1 : T) ⊗ₜ[R₀] z) = _
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply AlgHom.toRingHom_injective
    apply Algebra.TensorProduct.ringHom_ext
    · ext t; simp [fwd, bwd]
    · refine IsLocalization.ringHom_ext (Submonoid.powers (algebraMap R₀ M r)) ?_
      ext m
      change fwd (bwd ((1 : T) ⊗ₜ[R₀] algebraMap M M_loc m)) =
        (1 : T) ⊗ₜ[R₀] algebraMap M M_loc m
      rw [hbwd_one]
      have h1 : liftAlg (algebraMap M M_loc m) = (1 : T) ⊗ₜ[R₀] m :=
        IsLocalization.Away.lift_eq (algebraMap R₀ M r) hr_unit m
      rw [h1]
      simp [fwd]
  · apply AlgHom.toRingHom_injective
    apply Algebra.TensorProduct.ringHom_ext
    · ext t; simp [fwd, bwd]
    · ext m
      change bwd (fwd ((1 : T) ⊗ₜ[R₀] m)) = (1 : T) ⊗ₜ[R₀] m
      have hfwd : fwd ((1 : T) ⊗ₜ[R₀] m) = (1 : T) ⊗ₜ[R₀] algebraMap M M_loc m := by simp [fwd]
      rw [hfwd, hbwd_one]
      exact IsLocalization.Away.lift_eq (algebraMap R₀ M r) hr_unit m

@[simp]
theorem tensorLocalizationAwayEquiv_tmul {R₀ T M M_loc : Type*} [CommRing R₀] [CommRing T]
    [CommRing M] [CommRing M_loc] [Algebra R₀ T] [Algebra R₀ M] [Algebra M M_loc]
    [Algebra R₀ M_loc] [IsScalarTower R₀ M M_loc] (r : R₀) (hr : IsUnit (algebraMap R₀ T r))
    [IsLocalization.Away (algebraMap R₀ M r) M_loc] (t : T) (m : M) :
    tensorLocalizationAwayEquiv (M_loc := M_loc) r hr (t ⊗ₜ[R₀] m) =
      t ⊗ₜ[R₀] algebraMap M M_loc m := by
  unfold tensorLocalizationAwayEquiv
  simp

/-- Universal ring-homomorphism lift out of `A ⊗[R] B` into any commutative ring `C`. -/
def ringHomTensorLift {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] (f : A →+* C) (g : B →+* C)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) : A ⊗[R] B →+* C := by
  let _ : Algebra R C := (f.comp (algebraMap R A)).toAlgebra
  exact (Algebra.TensorProduct.lift (R := R) (S := R) (A := A) (B := B) (C := C)
    { toRingHom := f, commutes' := fun _ ↦ rfl }
    { toRingHom := g, commutes' := fun r ↦ (RingHom.congr_fun h r).symm }
    (fun _ _ ↦ Commute.all _ _)).toRingHom

theorem ringHomTensorLift_tmul {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B]
    [CommRing C] [Algebra R A] [Algebra R B] (f : A →+* C) (g : B →+* C)
    (h : f.comp (algebraMap R A) = g.comp (algebraMap R B)) (a : A) (b : B) :
    ringHomTensorLift f g h (a ⊗ₜ[R] b) = f a * g b := by
  let _ : Algebra R C := (f.comp (algebraMap R A)).toAlgebra
  exact Algebra.TensorProduct.lift_tmul _ _ _ a b

/-- Exchanging a polynomial parameter `X` with its reciprocal across ring equivalences
`eS : S₁ ≃ₐ[D] S₂` and `eA : A₁ ≃ₐ[D] A₂` induces a ring equivalence
`S₁ ⊗[D[X]] A₁ ≃+* S₂ ⊗[D[X]] A₂` sending `s ⊗ₜ a ↦ eS s ⊗ₜ eA a`. -/
def tensorPolyInvEquivOfEquiv {D S₁ S₂ A₁ A₂ : Type*} [CommRing D] [CommRing S₁] [CommRing S₂]
    [CommRing A₁] [CommRing A₂] [Algebra D S₁] [Algebra D S₂] [Algebra D A₁] [Algebra D A₂]
    [Algebra D[X] S₁] [Algebra D[X] S₂] [Algebra D[X] A₁] [Algebra D[X] A₂]
    [IsScalarTower D D[X] S₁] [IsScalarTower D D[X] S₂]
    [IsScalarTower D D[X] A₁] [IsScalarTower D D[X] A₂]
    (eS : S₁ ≃ₐ[D] S₂) (eA : A₁ ≃ₐ[D] A₂)
    (hS_inv : eS (algebraMap D[X] S₁ Polynomial.X) * algebraMap D[X] S₂ Polynomial.X = 1)
    (hA_inv : eA (algebraMap D[X] A₁ Polynomial.X) * algebraMap D[X] A₂ Polynomial.X = 1) :
    (S₁ ⊗[D[X]] A₁) ≃+* (S₂ ⊗[D[X]] A₂) := by
  have hX_S₂ : IsUnit (algebraMap D[X] S₂ Polynomial.X) :=
    isUnit_iff_exists_inv'.mpr ⟨_, hS_inv⟩
  have hX_S₁ : IsUnit (algebraMap D[X] S₁ Polynomial.X) := by
    have h1 : IsUnit (eS (algebraMap D[X] S₁ Polynomial.X)) :=
      isUnit_iff_exists_inv.mpr ⟨_, hS_inv⟩
    have h2 := h1.map eS.symm.toRingHom
    rwa [show eS.symm.toRingHom (eS (algebraMap D[X] S₁ Polynomial.X)) =
      algebraMap D[X] S₁ Polynomial.X from eS.symm_apply_apply _] at h2
  have hS_inv' :
      eS.symm (algebraMap D[X] S₂ Polynomial.X) * algebraMap D[X] S₁ Polynomial.X = 1 := by
    apply eS.injective
    rw [map_mul, AlgEquiv.apply_symm_apply, map_one, mul_comm]
    exact hS_inv
  have hA_inv' :
      eA.symm (algebraMap D[X] A₂ Polynomial.X) * algebraMap D[X] A₁ Polynomial.X = 1 := by
    apply eA.injective
    rw [map_mul, AlgEquiv.apply_symm_apply, map_one, mul_comm]
    exact hA_inv
  let incL₂ : S₂ →ₐ[D[X]] (S₂ ⊗[D[X]] A₂) :=
    Algebra.TensorProduct.includeLeft (R := D[X]) (S := D[X]) (A := S₂) (B := A₂)
  let incR₂ : A₂ →ₐ[D[X]] (S₂ ⊗[D[X]] A₂) :=
    Algebra.TensorProduct.includeRight (R := D[X]) (A := S₂) (B := A₂)
  let fwd_S : S₁ →+* (S₂ ⊗[D[X]] A₂) := incL₂.toRingHom.comp eS.toRingHom
  let fwd_A : A₁ →+* (S₂ ⊗[D[X]] A₂) := incR₂.toRingHom.comp eA.toRingHom
  have hfwd_bal : fwd_S.comp (algebraMap D[X] S₁) = fwd_A.comp (algebraMap D[X] A₁) := by
    refine Polynomial.ringHom_ext (fun d ↦ ?_) ?_
    · change eS (algebraMap D[X] S₁ (Polynomial.C d)) ⊗ₜ[D[X]] (1 : A₂) =
        (1 : S₂) ⊗ₜ[D[X]] eA (algebraMap D[X] A₁ (Polynomial.C d))
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply D D[X] S₁,
        ← IsScalarTower.algebraMap_apply D D[X] A₁, eS.commutes, eA.commutes,
        IsScalarTower.algebraMap_apply D D[X] S₂, IsScalarTower.algebraMap_apply D D[X] A₂,
        Algebra.algebraMap_eq_smul_one (A := S₂), Algebra.algebraMap_eq_smul_one (A := A₂),
        TensorProduct.smul_tmul]
    · change eS (algebraMap D[X] S₁ Polynomial.X) ⊗ₜ[D[X]] (1 : A₂) =
        (1 : S₂) ⊗ₜ[D[X]] eA (algebraMap D[X] A₁ Polynomial.X)
      have hu : IsUnit ((algebraMap D[X] S₂ Polynomial.X) ⊗ₜ[D[X]] (1 : A₂)) :=
        hX_S₂.map incL₂.toRingHom
      apply hu.mul_right_cancel
      rw [Algebra.TensorProduct.tmul_mul_tmul, hS_inv, one_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      have hbal : algebraMap D[X] S₂ Polynomial.X ⊗ₜ[D[X]] eA (algebraMap D[X] A₁ Polynomial.X) =
          (1 : S₂) ⊗ₜ[D[X]] (eA (algebraMap D[X] A₁ Polynomial.X) *
            algebraMap D[X] A₂ Polynomial.X) := by
        rw [Algebra.algebraMap_eq_smul_one (A := S₂), TensorProduct.smul_tmul,
          Algebra.smul_def, mul_comm]
      rw [hbal, hA_inv]
  let incL₁ : S₁ →ₐ[D[X]] (S₁ ⊗[D[X]] A₁) :=
    Algebra.TensorProduct.includeLeft (R := D[X]) (S := D[X]) (A := S₁) (B := A₁)
  let incR₁ : A₁ →ₐ[D[X]] (S₁ ⊗[D[X]] A₁) :=
    Algebra.TensorProduct.includeRight (R := D[X]) (A := S₁) (B := A₁)
  let bwd_S : S₂ →+* (S₁ ⊗[D[X]] A₁) := incL₁.toRingHom.comp eS.symm.toRingHom
  let bwd_A : A₂ →+* (S₁ ⊗[D[X]] A₁) := incR₁.toRingHom.comp eA.symm.toRingHom
  have hbwd_bal : bwd_S.comp (algebraMap D[X] S₂) = bwd_A.comp (algebraMap D[X] A₂) := by
    refine Polynomial.ringHom_ext (fun d ↦ ?_) ?_
    · change eS.symm (algebraMap D[X] S₂ (Polynomial.C d)) ⊗ₜ[D[X]] (1 : A₁) =
        (1 : S₁) ⊗ₜ[D[X]] eA.symm (algebraMap D[X] A₂ (Polynomial.C d))
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply D D[X] S₂,
        ← IsScalarTower.algebraMap_apply D D[X] A₂, eS.symm.commutes, eA.symm.commutes,
        IsScalarTower.algebraMap_apply D D[X] S₁, IsScalarTower.algebraMap_apply D D[X] A₁,
        Algebra.algebraMap_eq_smul_one (A := S₁), Algebra.algebraMap_eq_smul_one (A := A₁),
        TensorProduct.smul_tmul]
    · change eS.symm (algebraMap D[X] S₂ Polynomial.X) ⊗ₜ[D[X]] (1 : A₁) =
        (1 : S₁) ⊗ₜ[D[X]] eA.symm (algebraMap D[X] A₂ Polynomial.X)
      have hu : IsUnit ((algebraMap D[X] S₁ Polynomial.X) ⊗ₜ[D[X]] (1 : A₁)) :=
        hX_S₁.map incL₁.toRingHom
      apply hu.mul_right_cancel
      rw [Algebra.TensorProduct.tmul_mul_tmul, hS_inv', one_mul,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      have hbal : algebraMap D[X] S₁ Polynomial.X ⊗ₜ[D[X]]
            eA.symm (algebraMap D[X] A₂ Polynomial.X) =
          (1 : S₁) ⊗ₜ[D[X]] (eA.symm (algebraMap D[X] A₂ Polynomial.X) *
            algebraMap D[X] A₁ Polynomial.X) := by
        rw [Algebra.algebraMap_eq_smul_one (A := S₁), TensorProduct.smul_tmul,
          Algebra.smul_def, mul_comm]
      rw [hbal, hA_inv']
  let fwd : (S₁ ⊗[D[X]] A₁) →+* (S₂ ⊗[D[X]] A₂) := ringHomTensorLift fwd_S fwd_A hfwd_bal
  let bwd : (S₂ ⊗[D[X]] A₂) →+* (S₁ ⊗[D[X]] A₁) := ringHomTensorLift bwd_S bwd_A hbwd_bal
  have hfwd_tmul : ∀ (s : S₁) (a : A₁), fwd (s ⊗ₜ[D[X]] a) = eS s ⊗ₜ[D[X]] eA a := fun s a ↦ by
    rw [ringHomTensorLift_tmul]
    change (eS s ⊗ₜ[D[X]] (1 : A₂)) * ((1 : S₂) ⊗ₜ[D[X]] eA a) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hbwd_tmul : ∀ (s : S₂) (a : A₂), bwd (s ⊗ₜ[D[X]] a) = eS.symm s ⊗ₜ[D[X]] eA.symm a :=
    fun s a ↦ by
      rw [ringHomTensorLift_tmul]
      change (eS.symm s ⊗ₜ[D[X]] (1 : A₁)) * ((1 : S₁) ⊗ₜ[D[X]] eA.symm a) = _
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  refine RingEquiv.ofRingHom fwd bwd ?_ ?_
  · apply Algebra.TensorProduct.ringHom_ext
    · ext s
      change fwd (bwd (s ⊗ₜ[D[X]] (1 : A₂))) = s ⊗ₜ[D[X]] (1 : A₂)
      rw [hbwd_tmul, hfwd_tmul, map_one, map_one, AlgEquiv.apply_symm_apply]
    · ext a
      change fwd (bwd ((1 : S₂) ⊗ₜ[D[X]] a)) = (1 : S₂) ⊗ₜ[D[X]] a
      rw [hbwd_tmul, hfwd_tmul, map_one, map_one, AlgEquiv.apply_symm_apply]
  · apply Algebra.TensorProduct.ringHom_ext
    · ext s
      change bwd (fwd (s ⊗ₜ[D[X]] (1 : A₁))) = s ⊗ₜ[D[X]] (1 : A₁)
      rw [hfwd_tmul, hbwd_tmul, map_one, map_one, AlgEquiv.symm_apply_apply]
    · ext a
      change bwd (fwd ((1 : S₁) ⊗ₜ[D[X]] a)) = (1 : S₁) ⊗ₜ[D[X]] a
      rw [hfwd_tmul, hbwd_tmul, map_one, map_one, AlgEquiv.symm_apply_apply]

theorem tensorPolyInvEquivOfEquiv_tmul {D S₁ S₂ A₁ A₂ : Type*} [CommRing D] [CommRing S₁]
    [CommRing S₂] [CommRing A₁] [CommRing A₂] [Algebra D S₁] [Algebra D S₂] [Algebra D A₁]
    [Algebra D A₂] [Algebra D[X] S₁] [Algebra D[X] S₂] [Algebra D[X] A₁] [Algebra D[X] A₂]
    [IsScalarTower D D[X] S₁] [IsScalarTower D D[X] S₂]
    [IsScalarTower D D[X] A₁] [IsScalarTower D D[X] A₂]
    (eS : S₁ ≃ₐ[D] S₂) (eA : A₁ ≃ₐ[D] A₂)
    (hS_inv : eS (algebraMap D[X] S₁ Polynomial.X) * algebraMap D[X] S₂ Polynomial.X = 1)
    (hA_inv : eA (algebraMap D[X] A₁ Polynomial.X) * algebraMap D[X] A₂ Polynomial.X = 1)
    (s : S₁) (a : A₁) :
    tensorPolyInvEquivOfEquiv eS eA hS_inv hA_inv (s ⊗ₜ[D[X]] a) = eS s ⊗ₜ[D[X]] eA a := by
  unfold tensorPolyInvEquivOfEquiv
  dsimp only [RingEquiv.ofRingHom, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [ringHomTensorLift_tmul]
  change (eS s ⊗ₜ[D[X]] (1 : A₂)) * ((1 : S₂) ⊗ₜ[D[X]] eA a) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

/-- Kernel characterization of
`TateBranchSeries A L ⊗[A⟦X⟧] P → TatePuncturedDisc A L ⊗[A⟦X⟧] P`. -/
theorem rTensor_tatePuncturedDisc_eq_zero_iff {A P : Type*} [CommRing A] [AddCommGroup P]
    [Module A⟦X⟧ P] (L : ℕ) [NeZero L] (z : TateBranchSeries A L ⊗[A⟦X⟧] P) :
    LinearMap.rTensor P
        (IsScalarTower.toAlgHom A⟦X⟧ (TateBranchSeries A L) (TatePuncturedDisc A L)).toLinearMap
        z = 0 ↔
      ∃ k : ℕ, (PowerSeries.X : A⟦X⟧) ^ k • z = 0 := by
  let T := TateBranchSeries A L
  let S := TatePuncturedDisc A L
  let tB : T := algebraMap A⟦X⟧ T PowerSeries.X
  have _ : IsLocalization.Away tB S := TatePuncturedDisc.isLocalization_away_t A L
  let e : S ⊗[T] (T ⊗[A⟦X⟧] P) ≃ₗ[S] S ⊗[A⟦X⟧] P :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A⟦X⟧ T S S P
  have he_eq : e ((1 : S) ⊗ₜ[T] z) =
      LinearMap.rTensor P (IsScalarTower.toAlgHom A⟦X⟧ T S).toLinearMap z := by
    induction z using TensorProduct.inductionOn with
    | tmul a p =>
      change (a • (1 : S)) ⊗ₜ[A⟦X⟧] p = algebraMap T S a ⊗ₜ[A⟦X⟧] p
      rw [Algebra.smul_def, mul_one]
    | add z₁ z₂ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
  have _ : IsLocalizedModule (Submonoid.powers tB) (TensorProduct.mk T S (T ⊗[A⟦X⟧] P) 1) :=
    inferInstance
  rw [← he_eq, map_eq_zero_iff e e.injective]
  have h0 : ((1 : S) ⊗ₜ[T] z = 0) ↔
      TensorProduct.mk T S (T ⊗[A⟦X⟧] P) 1 z = TensorProduct.mk T S (T ⊗[A⟦X⟧] P) 1 0 := by
    simp
  rw [h0, IsLocalizedModule.eq_iff_exists (Submonoid.powers tB)
    (TensorProduct.mk T S (T ⊗[A⟦X⟧] P) 1)]
  constructor
  · rintro ⟨⟨_, k, rfl⟩, hk⟩
    refine ⟨k, ?_⟩
    rw [smul_zero] at hk
    have hsm : (PowerSeries.X : A⟦X⟧) ^ k • z = tB ^ k • z := by
      rw [← map_pow, algebraMap_smul]
    exact hsm.trans hk
  · rintro ⟨k, hk⟩
    refine ⟨⟨tB ^ k, k, rfl⟩, ?_⟩
    rw [smul_zero]
    have hsm : tB ^ k • z = (PowerSeries.X : A⟦X⟧) ^ k • z := by
      rw [← map_pow, algebraMap_smul]
    exact hsm.trans hk

/-- Every element of `TatePuncturedDisc A L ⊗[A⟦X⟧] P` clears denominators by `X ^ k` into
`TateBranchSeries A L ⊗[A⟦X⟧] P`. -/
theorem exists_pow_smul_eq_rTensor_tatePuncturedDisc {A P : Type*} [CommRing A] [AddCommGroup P]
    [Module A⟦X⟧ P] (L : ℕ) [NeZero L] (w : TatePuncturedDisc A L ⊗[A⟦X⟧] P) :
    ∃ (k : ℕ) (z : TateBranchSeries A L ⊗[A⟦X⟧] P),
      (PowerSeries.X : A⟦X⟧) ^ k • w =
        LinearMap.rTensor P
          (IsScalarTower.toAlgHom A⟦X⟧ (TateBranchSeries A L) (TatePuncturedDisc A L)).toLinearMap
          z := by
  let T := TateBranchSeries A L
  let S := TatePuncturedDisc A L
  let tB : T := algebraMap A⟦X⟧ T PowerSeries.X
  have _ : IsLocalization.Away tB S := TatePuncturedDisc.isLocalization_away_t A L
  let e : S ⊗[T] (T ⊗[A⟦X⟧] P) ≃ₗ[S] S ⊗[A⟦X⟧] P :=
    TensorProduct.AlgebraTensorModule.cancelBaseChange A⟦X⟧ T S S P
  have he_eq : ∀ z : T ⊗[A⟦X⟧] P, e ((1 : S) ⊗ₜ[T] z) =
      LinearMap.rTensor P (IsScalarTower.toAlgHom A⟦X⟧ T S).toLinearMap z := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a p =>
      change (a • (1 : S)) ⊗ₜ[A⟦X⟧] p = algebraMap T S a ⊗ₜ[A⟦X⟧] p
      rw [Algebra.smul_def, mul_one]
    | add z₁ z₂ h₁ h₂ => simp [TensorProduct.tmul_add, map_add, h₁, h₂]
  have _ : IsLocalizedModule (Submonoid.powers tB) (TensorProduct.mk T S (T ⊗[A⟦X⟧] P) 1) :=
    inferInstance
  obtain ⟨⟨z, ⟨_, k, rfl⟩⟩, hz⟩ :=
    IsLocalizedModule.surj (Submonoid.powers tB) (TensorProduct.mk T S (T ⊗[A⟦X⟧] P) 1) (e.symm w)
  have hz' : (tB ^ k : T) • e.symm w = (1 : S) ⊗ₜ[T] z := hz
  refine ⟨k, z, ?_⟩
  have h1 := congrArg e hz'
  rw [he_eq z] at h1
  have hsm : e ((tB ^ k : T) • e.symm w) = (PowerSeries.X : A⟦X⟧) ^ k • w := by
    have h2 : (tB ^ k : T) • e.symm w = (algebraMap T S (tB ^ k)) • e.symm w :=
      (algebraMap_smul S (tB ^ k) (e.symm w)).symm
    rw [h2, map_smul, e.apply_symm_apply]
    change algebraMap T S (algebraMap A⟦X⟧ T PowerSeries.X ^ k) • w = _
    rw [← map_pow, ← IsScalarTower.algebraMap_apply A⟦X⟧ T S, algebraMap_smul]
  exact hsm.symm.trans h1

/-- Descent of injectivity from `TatePuncturedDisc A L ⊗[A⟦X⟧] -` to `A⟦X⟧`-modules when
`PowerSeries.X` is regular on the domain. -/
theorem injective_of_lTensor_tatePuncturedDisc_injective {A M N : Type*} [CommRing A]
    [AddCommGroup M] [AddCommGroup N] [Module A⟦X⟧ M] [Module A⟦X⟧ N] (L : ℕ) [NeZero L]
    (f : M →ₗ[A⟦X⟧] N) (hreg : IsSMulRegular M (PowerSeries.X : A⟦X⟧))
    (hinj : Function.Injective (f.lTensor (TatePuncturedDisc A L))) :
    Function.Injective f := by
  let T := TateBranchSeries A L
  let S := TatePuncturedDisc A L
  refine (injective_iff_map_eq_zero f).mpr fun x hx ↦ ?_
  have hSx : (1 : S) ⊗ₜ[A⟦X⟧] x = 0 := by
    apply hinj
    rw [map_zero, LinearMap.lTensor_tmul, hx, TensorProduct.tmul_zero]
  have hz : LinearMap.rTensor M (IsScalarTower.toAlgHom A⟦X⟧ T S).toLinearMap
      ((1 : T) ⊗ₜ[A⟦X⟧] x) = 0 := by
    change algebraMap T S 1 ⊗ₜ[A⟦X⟧] x = 0
    rwa [map_one]
  obtain ⟨k, hk⟩ := (rTensor_tatePuncturedDisc_eq_zero_iff L ((1 : T) ⊗ₜ[A⟦X⟧] x)).mp hz
  let πM : T ⊗[A⟦X⟧] M →ₗ[A⟦X⟧] M :=
    (TensorProduct.lid A⟦X⟧ M).toLinearMap.comp (LinearMap.rTensor M (tateBranchProj0 A L))
  have hπ1 : πM ((1 : T) ⊗ₜ[A⟦X⟧] x) = x := by
    change tateBranchProj0 A L 1 • x = x
    rw [tateBranchProj0_one, one_smul]
  have hkx : (PowerSeries.X : A⟦X⟧) ^ k • x = 0 := by
    have h1 := congrArg πM hk
    rw [map_zero, map_smul, hπ1] at h1
    exact h1
  exact (hreg.pow k) (hkx.trans (smul_zero _).symm)

/-- Descent of bounded `X`-power cokernel annihilation from `TatePuncturedDisc A L ⊗[A⟦X⟧] -`
for finitely generated `A⟦X⟧`-modules. -/
theorem exists_pow_smul_mem_range_of_lTensor_tatePuncturedDisc_surjective {A M N : Type*}
    [CommRing A] [AddCommGroup M] [AddCommGroup N] [Module A⟦X⟧ M] [Module A⟦X⟧ N]
    (L : ℕ) [NeZero L] [Module.Finite A⟦X⟧ N] (f : M →ₗ[A⟦X⟧] N)
    (hsurj : Function.Surjective (f.lTensor (TatePuncturedDisc A L))) :
    ∃ N₀ : ℕ, ∀ y : N, (PowerSeries.X : A⟦X⟧) ^ N₀ • y ∈ Set.range f := by
  classical
  let T := TateBranchSeries A L
  let S := TatePuncturedDisc A L
  let ιM : T ⊗[A⟦X⟧] M →ₗ[A⟦X⟧] S ⊗[A⟦X⟧] M :=
    LinearMap.rTensor M (IsScalarTower.toAlgHom A⟦X⟧ T S).toLinearMap
  let ιN : T ⊗[A⟦X⟧] N →ₗ[A⟦X⟧] S ⊗[A⟦X⟧] N :=
    LinearMap.rTensor N (IsScalarTower.toAlgHom A⟦X⟧ T S).toLinearMap
  let πM : T ⊗[A⟦X⟧] M →ₗ[A⟦X⟧] M :=
    (TensorProduct.lid A⟦X⟧ M).toLinearMap.comp (LinearMap.rTensor M (tateBranchProj0 A L))
  let πN : T ⊗[A⟦X⟧] N →ₗ[A⟦X⟧] N :=
    (TensorProduct.lid A⟦X⟧ N).toLinearMap.comp (LinearMap.rTensor N (tateBranchProj0 A L))
  have hcomm_ι : ∀ z : T ⊗[A⟦X⟧] M, (f.lTensor S) (ιM z) = ιN ((f.lTensor T) z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a m => simp [ιM, ιN]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hcomm_π : ∀ z : T ⊗[A⟦X⟧] M, πN ((f.lTensor T) z) = f (πM z) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul a m => simp [πM, πN, map_smul]
    | add z₁ z₂ h₁ h₂ => simp [map_add, h₁, h₂]
  have hpt : ∀ y : N, ∃ n : ℕ, (PowerSeries.X : A⟦X⟧) ^ n • y ∈ LinearMap.range f := fun y ↦ by
    obtain ⟨w, hw⟩ := hsurj ((1 : S) ⊗ₜ[A⟦X⟧] y)
    obtain ⟨k, z, hz⟩ := exists_pow_smul_eq_rTensor_tatePuncturedDisc L w
    have hι1 : ιN ((1 : T) ⊗ₜ[A⟦X⟧] ((PowerSeries.X : A⟦X⟧) ^ k • y)) =
        (PowerSeries.X : A⟦X⟧) ^ k • ((1 : S) ⊗ₜ[A⟦X⟧] y) := by
      change algebraMap T S 1 ⊗ₜ[A⟦X⟧] ((PowerSeries.X : A⟦X⟧) ^ k • y) = _
      rw [map_one, TensorProduct.tmul_smul]
    have hdiff : ιN ((f.lTensor T) z - (1 : T) ⊗ₜ[A⟦X⟧] ((PowerSeries.X : A⟦X⟧) ^ k • y)) = 0 := by
      rw [map_sub, ← hcomm_ι, ← hz, map_smul, hw, hι1, sub_self]
    obtain ⟨m, hm⟩ := (rTensor_tatePuncturedDisc_eq_zero_iff L _).mp hdiff
    refine ⟨m + k, πM ((PowerSeries.X : A⟦X⟧) ^ m • z), ?_⟩
    have h1 := congrArg πN hm
    rw [map_zero, map_smul, map_sub, hcomm_π] at h1
    have h2 : πN ((1 : T) ⊗ₜ[A⟦X⟧] ((PowerSeries.X : A⟦X⟧) ^ k • y)) =
        (PowerSeries.X : A⟦X⟧) ^ k • y := by
      change tateBranchProj0 A L 1 • ((PowerSeries.X : A⟦X⟧) ^ k • y) = _
      rw [tateBranchProj0_one, one_smul]
    rw [h2, smul_sub, ← map_smul f, ← map_smul πM, ← mul_smul, ← pow_add, sub_eq_zero] at h1
    exact h1
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := A⟦X⟧) (M := N)
  choose deg hdeg using hpt
  let N₀ : ℕ := s.sup deg
  refine ⟨N₀, fun y ↦ ?_⟩
  have hy_mem : y ∈ Submodule.span A⟦X⟧ (s : Set N) := hs.symm ▸ Submodule.mem_top
  change (PowerSeries.X : A⟦X⟧) ^ N₀ • y ∈ LinearMap.range f
  refine Submodule.span_induction (p := fun y _ ↦ (PowerSeries.X : A⟦X⟧) ^ N₀ • y ∈
    LinearMap.range f) ?_ ?_ ?_ ?_ hy_mem
  · intro g hg
    have hle : deg g ≤ N₀ := Finset.le_sup (f := deg) hg
    have hpow : (PowerSeries.X : A⟦X⟧) ^ N₀ =
        (PowerSeries.X : A⟦X⟧) ^ (N₀ - deg g) * (PowerSeries.X : A⟦X⟧) ^ deg g := by
      rw [← pow_add, Nat.sub_add_cancel hle]
    rw [hpow, mul_smul]
    exact (LinearMap.range f).smul_mem _ (hdeg g)
  · rw [smul_zero]; exact (LinearMap.range f).zero_mem
  · intro u v _ _ hu hv; rw [smul_add]; exact (LinearMap.range f).add_mem hu hv
  · intro a u _ hu
    rw [smul_comm]
    exact (LinearMap.range f).smul_mem a hu


/-- Diamond-free ring equivalence `A₁ ⊗[R₁] B₁ ≃+* A₂ ⊗[R₂] B₂` induced by compatible ring
equivalences `eR : R₁ ≃+* R₂`, `eA : A₁ ≃+* A₂`, and `eB : B₁ ≃+* B₂`. -/
def tensorBaseRingEquiv {R₁ R₂ A₁ A₂ B₁ B₂ : Type*} [CommRing R₁] [CommRing R₂]
    [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra R₁ A₁] [Algebra R₁ B₁] [Algebra R₂ A₂] [Algebra R₂ B₂]
    (eR : R₁ ≃+* R₂) (eA : A₁ ≃+* A₂) (eB : B₁ ≃+* B₂)
    (hA : ∀ r : R₁, eA (algebraMap R₁ A₁ r) = algebraMap R₂ A₂ (eR r))
    (hB : ∀ r : R₁, eB (algebraMap R₁ B₁ r) = algebraMap R₂ B₂ (eR r)) :
    (A₁ ⊗[R₁] B₁) ≃+* (A₂ ⊗[R₂] B₂) := by
  let f₁ : A₁ →+* A₂ ⊗[R₂] B₂ :=
    (Algebra.TensorProduct.includeLeft (R := R₂) (S := R₂) (A := A₂) (B := B₂)).toRingHom.comp
      eA.toRingHom
  let f₂ : B₁ →+* A₂ ⊗[R₂] B₂ :=
    (Algebra.TensorProduct.includeRight (R := R₂) (A := A₂) (B := B₂)).toRingHom.comp eB.toRingHom
  have hf : f₁.comp (algebraMap R₁ A₁) = f₂.comp (algebraMap R₁ B₁) := by
    refine RingHom.ext fun r ↦ ?_
    change eA (algebraMap R₁ A₁ r) ⊗ₜ[R₂] (1 : B₂) = (1 : A₂) ⊗ₜ[R₂] eB (algebraMap R₁ B₁ r)
    rw [hA r, hB r, ← mul_one (algebraMap R₂ A₂ (eR r)), ← Algebra.smul_def,
      TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  let fwd := ringHomTensorLift f₁ f₂ hf
  let g₁ : A₂ →+* A₁ ⊗[R₁] B₁ :=
    (Algebra.TensorProduct.includeLeft (R := R₁) (S := R₁) (A := A₁) (B := B₁)).toRingHom.comp
      eA.symm.toRingHom
  let g₂ : B₂ →+* A₁ ⊗[R₁] B₁ :=
    (Algebra.TensorProduct.includeRight (R := R₁) (A := A₁) (B := B₁)).toRingHom.comp
      eB.symm.toRingHom
  have hg : g₁.comp (algebraMap R₂ A₂) = g₂.comp (algebraMap R₂ B₂) := by
    refine RingHom.ext fun r ↦ ?_
    have hA_inv : eA.symm (algebraMap R₂ A₂ r) = algebraMap R₁ A₁ (eR.symm r) :=
      eA.injective (by rw [eA.apply_symm_apply, hA, eR.apply_symm_apply])
    have hB_inv : eB.symm (algebraMap R₂ B₂ r) = algebraMap R₁ B₁ (eR.symm r) :=
      eB.injective (by rw [eB.apply_symm_apply, hB, eR.apply_symm_apply])
    change eA.symm (algebraMap R₂ A₂ r) ⊗ₜ[R₁] (1 : B₁) =
      (1 : A₁) ⊗ₜ[R₁] eB.symm (algebraMap R₂ B₂ r)
    rw [hA_inv, hB_inv, ← mul_one (algebraMap R₁ A₁ (eR.symm r)), ← Algebra.smul_def,
      TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
  let inv := ringHomTensorLift g₁ g₂ hg
  have h1 : inv.comp fwd = RingHom.id _ := by
    apply Algebra.TensorProduct.ringHom_ext
    · exact RingHom.ext fun a ↦ by
        change inv (fwd (a ⊗ₜ[R₁] 1)) = a ⊗ₜ[R₁] 1
        rw [ringHomTensorLift_tmul, map_one, mul_one]
        change inv (eA a ⊗ₜ[R₂] 1) = a ⊗ₜ[R₁] 1
        rw [ringHomTensorLift_tmul, map_one, mul_one]
        change eA.symm (eA a) ⊗ₜ[R₁] (1 : B₁) = a ⊗ₜ[R₁] 1
        rw [eA.symm_apply_apply]
    · exact RingHom.ext fun b ↦ by
        change inv (fwd (1 ⊗ₜ[R₁] b)) = 1 ⊗ₜ[R₁] b
        rw [ringHomTensorLift_tmul, map_one, one_mul]
        change inv (1 ⊗ₜ[R₂] eB b) = 1 ⊗ₜ[R₁] b
        rw [ringHomTensorLift_tmul, map_one, one_mul]
        change (1 : A₁) ⊗ₜ[R₁] eB.symm (eB b) = 1 ⊗ₜ[R₁] b
        rw [eB.symm_apply_apply]
  have h2 : fwd.comp inv = RingHom.id _ := by
    apply Algebra.TensorProduct.ringHom_ext
    · exact RingHom.ext fun a ↦ by
        change fwd (inv (a ⊗ₜ[R₂] 1)) = a ⊗ₜ[R₂] 1
        rw [ringHomTensorLift_tmul, map_one, mul_one]
        change fwd (eA.symm a ⊗ₜ[R₁] 1) = a ⊗ₜ[R₂] 1
        rw [ringHomTensorLift_tmul, map_one, mul_one]
        change eA (eA.symm a) ⊗ₜ[R₂] (1 : B₂) = a ⊗ₜ[R₂] 1
        rw [eA.apply_symm_apply]
    · exact RingHom.ext fun b ↦ by
        change fwd (inv (1 ⊗ₜ[R₂] b)) = 1 ⊗ₜ[R₂] b
        rw [ringHomTensorLift_tmul, map_one, one_mul]
        change fwd (1 ⊗ₜ[R₁] eB.symm b) = 1 ⊗ₜ[R₂] b
        rw [ringHomTensorLift_tmul, map_one, one_mul]
        change (1 : A₂) ⊗ₜ[R₂] eB (eB.symm b) = 1 ⊗ₜ[R₂] b
        rw [eB.apply_symm_apply]
  exact RingEquiv.ofRingHom fwd inv h2 h1

/-- Evaluation of `tensorBaseRingEquiv` on a pure tensor `a ⊗ₜ b`. -/
theorem tensorBaseRingEquiv_tmul {R₁ R₂ A₁ A₂ B₁ B₂ : Type*} [CommRing R₁] [CommRing R₂]
    [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra R₁ A₁] [Algebra R₁ B₁] [Algebra R₂ A₂] [Algebra R₂ B₂]
    (eR : R₁ ≃+* R₂) (eA : A₁ ≃+* A₂) (eB : B₁ ≃+* B₂)
    (hA : ∀ r : R₁, eA (algebraMap R₁ A₁ r) = algebraMap R₂ A₂ (eR r))
    (hB : ∀ r : R₁, eB (algebraMap R₁ B₁ r) = algebraMap R₂ B₂ (eR r)) (a : A₁) (b : B₁) :
    tensorBaseRingEquiv eR eA eB hA hB (a ⊗ₜ[R₁] b) = eA a ⊗ₜ[R₂] eB b := by
  dsimp only [tensorBaseRingEquiv, RingEquiv.ofRingHom, RingEquiv.coe_mk, Equiv.coe_fn_mk]
  rw [ringHomTensorLift_tmul]
  change (eA a ⊗ₜ[R₂] (1 : B₂)) * ((1 : A₂) ⊗ₜ[R₂] eB b) = eA a ⊗ₜ[R₂] eB b
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

end AbstractHelpers


end PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
