/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Star.Rat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Logic.Equiv.Bool
public import Mathlib.RingTheory.Ideal.Operations

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# PEL Hodge Tangent Spaces and Dual-Number Isotropic Flag Lift Carriers

Under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), this pure-Mathlib
carrier module packages Grothendieck–Messing conjugate-paired PEL tangent spaces
(`SimplePelTangent`, `PelPairTangent`, `finrank_simplePelTangent`) and dual-number isotropic
flag lifts (`IsotropicFlagLift`, `dualNumberLiftEquivPelPairTangent`, `picardDualNumberLift`).
-/

public noncomputable section

open Matrix Module Polynomial
open scoped Matrix QuadraticAlgebra

namespace PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic

namespace PelTangent

/-! ### 4. Grothendieck–Messing Conjugate-Paired PEL Hodge Tangent Spaces -/

section GrothendieckMessingSection

/-- Standard `R`-bilinear dot pairing `⟨v, w⟩ = ∑ a, v a * w a` on `Fin n → R`. -/
@[expose] def stdDotPairing (n : ℕ) (R : Type*) [CommRing R] :
    (Fin n → R) →ₗ[R] (Fin n → R) →ₗ[R] R :=
  LinearMap.mk₂ R (fun v w ↦ ∑ a : Fin n, v a * w a)
    (fun _ _ _ ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun r v w ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ mul_assoc r (v a) (w a))
    (fun _ _ _ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun _ _ _ ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Evaluation formula for `stdDotPairing`. -/
@[simp] theorem stdDotPairing_apply (n : ℕ) (R : Type*) [CommRing R] (v w : Fin n → R) :
    stdDotPairing n R v w = ∑ a : Fin n, v a * w a := rfl

/-- Left `M`-valued coordinate pairing `∑ a, w a • m a` between `Fin n → M` and `Fin n → R`. -/
@[expose] def stdDotPairingModLeft (n : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : (Fin n → M) →ₗ[R] (Fin n → R) →ₗ[R] M :=
  LinearMap.mk₂ R (fun m w ↦ ∑ a : Fin n, w a • m a)
    (fun _ _ _ ↦ by simp [smul_add, Finset.sum_add_distrib])
    (fun r m w ↦ by
      simp only [Pi.smul_apply, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ smul_comm (w a) r (m a))
    (fun _ _ _ ↦ by simp [add_smul, Finset.sum_add_distrib])
    (fun r m w ↦ by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum]
      exact Finset.sum_congr rfl fun a _ ↦ mul_smul r (w a) (m a))

/-- Right `M`-valued coordinate pairing `∑ a, v a • m a` between `Fin n → R` and `Fin n → M`. -/
@[expose] def stdDotPairingModRight (n : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : (Fin n → R) →ₗ[R] (Fin n → M) →ₗ[R] M :=
  (stdDotPairingModLeft n R M).flip

/-- Evaluation formula for `stdDotPairingModLeft`. -/
@[simp] theorem stdDotPairingModLeft_apply (n : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (m : Fin n → M) (w : Fin n → R) :
    stdDotPairingModLeft n R M m w = ∑ a : Fin n, w a • m a := rfl

/-- Evaluation formula for `stdDotPairingModRight`. -/
@[simp] theorem stdDotPairingModRight_apply (n : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (v : Fin n → R) (m : Fin n → M) :
    stdDotPairingModRight n R M v m = ∑ a : Fin n, v a • m a := rfl

/-- Positive Hodge submodule `Fil_+(p, q; M) ⊆ M^(p + q)` supported on the first `p` coordinates. -/
@[expose] def filPosSubmodule (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : Submodule R (Fin (p + q) → M) where
  carrier := {m | ∀ j : Fin q, m (Fin.natAdd p j) = 0}
  add_mem' hm₁ hm₂ j := by simp [hm₁ j, hm₂ j]
  zero_mem' _ := rfl
  smul_mem' _ {_} hm j := by simp [hm j]

/-- Positive Hodge submodule `Fil_+ ⊆ R^(p + q)` of signature `(p, q)`. -/
abbrev filPos (p q : ℕ) (R : Type*) [CommRing R] : Submodule R (Fin (p + q) → R) :=
  filPosSubmodule p q R R

/-- Negative Hodge submodule `Fil_-(p, q; M) ⊆ M^(p + q)` supported on the last `q` coordinates. -/
@[expose] def filNegSubmodule (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : Submodule R (Fin (p + q) → M) where
  carrier := {m | ∀ i : Fin p, m (Fin.castAdd q i) = 0}
  add_mem' hm₁ hm₂ i := by simp [hm₁ i, hm₂ i]
  zero_mem' _ := rfl
  smul_mem' _ {_} hm i := by simp [hm i]

/-- Negative Hodge submodule `Fil_- ⊆ R^(p + q)` of signature `(p, q)`. -/
abbrev filNeg (p q : ℕ) (R : Type*) [CommRing R] : Submodule R (Fin (p + q) → R) :=
  filNegSubmodule p q R R

/-- Zero-extension embedding `M^p →ₗ[R] M^(p + q)` onto the first `p` coordinates. -/
@[expose] def inclPosMod (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : (Fin p → M) →ₗ[R] (Fin (p + q) → M) where
  toFun u a := Sum.elim u (fun _ ↦ (0 : M)) (finSumFinEquiv.symm a)
  map_add' _ _ := funext fun a ↦ by
    simp only [Pi.add_apply]
    cases finSumFinEquiv.symm a with
    | inl _ => rfl
    | inr _ => exact (add_zero 0).symm
  map_smul' r _ := funext fun a ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply]
    cases finSumFinEquiv.symm a with
    | inl _ => rfl
    | inr _ => exact (smul_zero r).symm

/-- Zero-extension embedding `M^q →ₗ[R] M^(p + q)` onto the last `q` coordinates. -/
@[expose] def inclNegMod (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : (Fin q → M) →ₗ[R] (Fin (p + q) → M) where
  toFun v a := Sum.elim (fun _ ↦ (0 : M)) v (finSumFinEquiv.symm a)
  map_add' _ _ := funext fun a ↦ by
    simp only [Pi.add_apply]
    cases finSumFinEquiv.symm a with
    | inl _ => exact (add_zero 0).symm
    | inr _ => rfl
  map_smul' r _ := funext fun a ↦ by
    simp only [Pi.smul_apply, RingHom.id_apply]
    cases finSumFinEquiv.symm a with
    | inl _ => exact (smul_zero r).symm
    | inr _ => rfl

/-- Evaluation of `inclPosMod` on the first `p` coordinates. -/
@[simp] theorem inclPosMod_castAdd (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (u : Fin p → M) (i : Fin p) :
    inclPosMod p q R M u (Fin.castAdd q i) = u i := by
  change Sum.elim u (fun _ ↦ (0 : M)) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = u i
  rw [Equiv.symm_apply_apply, Sum.elim_inl]

/-- Vanishing of `inclPosMod` on the last `q` coordinates. -/
@[simp] theorem inclPosMod_natAdd (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (u : Fin p → M) (j : Fin q) :
    inclPosMod p q R M u (Fin.natAdd p j) = 0 := by
  change Sum.elim u (fun _ ↦ (0 : M)) (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = 0
  rw [Equiv.symm_apply_apply, Sum.elim_inr]

/-- Vanishing of `inclNegMod` on the first `p` coordinates. -/
@[simp] theorem inclNegMod_castAdd (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (v : Fin q → M) (i : Fin p) :
    inclNegMod p q R M v (Fin.castAdd q i) = 0 := by
  change Sum.elim (fun _ ↦ (0 : M)) v (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))) = 0
  rw [Equiv.symm_apply_apply, Sum.elim_inl]

/-- Evaluation of `inclNegMod` on the last `q` coordinates. -/
@[simp] theorem inclNegMod_natAdd (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (v : Fin q → M) (j : Fin q) :
    inclNegMod p q R M v (Fin.natAdd p j) = v j := by
  change Sum.elim (fun _ ↦ (0 : M)) v (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = v j
  rw [Equiv.symm_apply_apply, Sum.elim_inr]

/-- Direct-sum decomposition of `Fin (p + q) → M` into first `p` and last `q` coordinates. -/
theorem eq_inclPosMod_add_inclNegMod {p q : ℕ} (R : Type*) [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] (m : Fin (p + q) → M) :
    m = inclPosMod p q R M (fun i ↦ m (Fin.castAdd q i)) +
      inclNegMod p q R M (fun j ↦ m (Fin.natAdd p j)) := funext fun a ↦ by
  obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective a
  cases s with
  | inl _ => simp [finSumFinEquiv_apply_left]
  | inr _ => simp [finSumFinEquiv_apply_right]

/-- Vanishing of `stdDotPairingModLeft` between `filPosSubmodule` and `filNeg`. -/
theorem stdDotPairingModLeft_filPos_filNeg_eq_zero {p q : ℕ} {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {m : Fin (p + q) → M}
    (hm : m ∈ filPosSubmodule p q R M) {y : Fin (p + q) → R} (hy : y ∈ filNeg p q R) :
    stdDotPairingModLeft (p + q) R M m y = 0 := by
  rw [stdDotPairingModLeft_apply, ← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have h1 : ∑ i : Fin p, y (Fin.castAdd q i) • m (Fin.castAdd q i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hy i, zero_smul]
  have h2 : ∑ j : Fin q, y (Fin.natAdd p j) • m (Fin.natAdd p j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hm j, smul_zero]
  rw [h1, h2, add_zero]

/-- Vanishing of `stdDotPairingModRight` between `filPos` and `filNegSubmodule`. -/
theorem stdDotPairingModRight_filPos_filNeg_eq_zero {p q : ℕ} {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {x : Fin (p + q) → R} (hx : x ∈ filPos p q R)
    {m : Fin (p + q) → M} (hm : m ∈ filNegSubmodule p q R M) :
    stdDotPairingModRight (p + q) R M x m = 0 := by
  rw [stdDotPairingModRight_apply, ← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have h1 : ∑ i : Fin p, x (Fin.castAdd q i) • m (Fin.castAdd q i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [hm i, smul_zero]
  have h2 : ∑ j : Fin q, x (Fin.natAdd p j) • m (Fin.natAdd p j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [hx j, zero_smul]
  rw [h1, h2, add_zero]

/-- Isotropy of `filPos` and `filNeg` under `stdDotPairing`. -/
theorem stdDotPairing_eq_zero_of_mem_filPos_filNeg {p q : ℕ} {R : Type*} [CommRing R]
    {v w : Fin (p + q) → R} (hv : v ∈ filPos p q R) (hw : w ∈ filNeg p q R) :
    stdDotPairing (p + q) R v w = 0 :=
  stdDotPairingModRight_filPos_filNeg_eq_zero hv hw

/-- Coordinate isomorphism `filPosSubmodule p q R M ≃ₗ[R] (Fin p → M)`. -/
@[expose] def filPosEquivPi (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : filPosSubmodule p q R M ≃ₗ[R] (Fin p → M) where
  toFun x i := x.1 (Fin.castAdd q i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨inclPosMod p q R M u, fun j ↦ inclPosMod_natAdd p q R M u j⟩
  left_inv x := Subtype.ext <| by
    have hzero : (fun j ↦ x.1 (Fin.natAdd p j)) = 0 := funext x.2
    conv_rhs => rw [eq_inclPosMod_add_inclNegMod R x.1, hzero, map_zero, add_zero]
  right_inv u := funext fun i ↦ inclPosMod_castAdd p q R M u i

/-- Evaluation formula for `filPosEquivPi`. -/
@[simp] theorem filPosEquivPi_apply (p q : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (x : filPosSubmodule p q R M) (i : Fin p) :
    filPosEquivPi p q R M x i = x.1 (Fin.castAdd q i) := rfl

/-- Underlying vector of `(filPosEquivPi p q R M).symm u`. -/
@[simp] theorem filPosEquivPi_symm_coe (p q : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (u : Fin p → M) :
    ((filPosEquivPi p q R M).symm u : Fin (p + q) → M) = inclPosMod p q R M u := rfl

/-- Coordinate isomorphism `(M^(p + q) ⧸ filPosSubmodule p q R M) ≃ₗ[R] (Fin q → M)`. -/
@[expose] def quotFilPosEquivPi (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : ((Fin (p + q) → M) ⧸ filPosSubmodule p q R M) ≃ₗ[R] (Fin q → M) where
  toLinearMap := Submodule.liftQ (filPosSubmodule p q R M)
    { toFun := fun m j ↦ m (Fin.natAdd p j)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun _ hm ↦ funext hm)
  invFun v := Submodule.Quotient.mk (inclNegMod p q R M v)
  left_inv qm := Submodule.Quotient.induction_on _ qm fun m ↦ by
    change Submodule.Quotient.mk (inclNegMod p q R M fun j ↦ m (Fin.natAdd p j)) =
      Submodule.Quotient.mk m
    apply (Submodule.Quotient.eq (filPosSubmodule p q R M)).mpr
    intro j
    simp
  right_inv v := funext fun j ↦ inclNegMod_natAdd p q R M v j

/-- Evaluation of `quotFilPosEquivPi` on a quotient class. -/
@[simp] theorem quotFilPosEquivPi_mk (p q : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (m : Fin (p + q) → M) (j : Fin q) :
    quotFilPosEquivPi p q R M (Submodule.Quotient.mk m) j = m (Fin.natAdd p j) := rfl

/-- Inverse formula for `quotFilPosEquivPi`. -/
@[simp] theorem quotFilPosEquivPi_symm (p q : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (v : Fin q → M) :
    (quotFilPosEquivPi p q R M).symm v = Submodule.Quotient.mk (inclNegMod p q R M v) := rfl

/-- Coordinate isomorphism `(M^(p + q) ⧸ filNegSubmodule p q R M) ≃ₗ[R] (Fin p → M)`. -/
@[expose] def quotFilNegEquivPi (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : ((Fin (p + q) → M) ⧸ filNegSubmodule p q R M) ≃ₗ[R] (Fin p → M) where
  toLinearMap := Submodule.liftQ (filNegSubmodule p q R M)
    { toFun := fun m i ↦ m (Fin.castAdd q i)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (fun _ hm ↦ funext hm)
  invFun u := Submodule.Quotient.mk (inclPosMod p q R M u)
  left_inv qm := Submodule.Quotient.induction_on _ qm fun m ↦ by
    change Submodule.Quotient.mk (inclPosMod p q R M fun i ↦ m (Fin.castAdd q i)) =
      Submodule.Quotient.mk m
    apply (Submodule.Quotient.eq (filNegSubmodule p q R M)).mpr
    intro i
    simp
  right_inv u := funext fun i ↦ inclPosMod_castAdd p q R M u i

/-- Evaluation of `quotFilNegEquivPi` on a quotient class. -/
@[simp] theorem quotFilNegEquivPi_mk (p q : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (m : Fin (p + q) → M) (i : Fin p) :
    quotFilNegEquivPi p q R M (Submodule.Quotient.mk m) i = m (Fin.castAdd q i) := rfl

/-- Inverse formula for `quotFilNegEquivPi`. -/
@[simp] theorem quotFilNegEquivPi_symm (p q : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (u : Fin p → M) :
    (quotFilNegEquivPi p q R M).symm u = Submodule.Quotient.mk (inclPosMod p q R M u) := rfl

/-- Descended `M`-valued quotient pairing `(M^(p + q) ⧸ Fil_+(M)) × Fil_- → M`. -/
@[expose] def quotPairingPosMod (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : ((Fin (p + q) → M) ⧸ filPosSubmodule p q R M) →ₗ[R] filNeg p q R →ₗ[R] M :=
  Submodule.liftQ (filPosSubmodule p q R M)
    { toFun := fun m ↦ (stdDotPairingModLeft (p + q) R M m).comp (filNeg p q R).subtype
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun r m ↦ LinearMap.ext fun y ↦ by
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, stdDotPairingModLeft_apply,
          LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ smul_comm (y.1 a) r (m a) }
    (fun m hm ↦ LinearMap.ext fun y ↦ stdDotPairingModLeft_filPos_filNeg_eq_zero hm y.2)

/-- Descended `M`-valued quotient pairing `Fil_+ × (M^(p + q) ⧸ Fil_-(M)) → M`. -/
@[expose] def quotPairingNegMod (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : filPos p q R →ₗ[R] ((Fin (p + q) → M) ⧸ filNegSubmodule p q R M) →ₗ[R] M :=
  (Submodule.liftQ (filNegSubmodule p q R M)
    { toFun := fun m ↦ ((stdDotPairingModRight (p + q) R M).flip m).comp (filPos p q R).subtype
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp
      map_smul' := fun r m ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.flip_apply,
          stdDotPairingModRight_apply, LinearMap.smul_apply, Pi.smul_apply, RingHom.id_apply,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun a _ ↦ smul_comm (x.1 a) r (m a) }
    (fun m hm ↦ LinearMap.ext fun x ↦ stdDotPairingModRight_filPos_filNeg_eq_zero x.2 hm)).flip

/-- Evaluation of `quotPairingNegMod` on a quotient class. -/
@[simp] theorem quotPairingNegMod_mk (p q : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (x : filPos p q R) (m : Fin (p + q) → M) :
    quotPairingNegMod p q R M x (Submodule.Quotient.mk m) =
      ∑ i : Fin p, x.1 (Fin.castAdd q i) • m (Fin.castAdd q i) := by
  change stdDotPairingModRight (p + q) R M x.1 m = _
  rw [stdDotPairingModRight_apply, ← finSumFinEquiv.sum_comp]
  simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have h2 : ∑ j : Fin q, x.1 (Fin.natAdd p j) • m (Fin.natAdd p j) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [x.2 j, zero_smul]
  rw [h2, add_zero]

/-- Coordinate sum formula for `quotPairingNegMod`. -/
theorem quotPairingNegMod_eq_sum_coords (p q : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] (x : filPos p q R)
    (qm : (Fin (p + q) → M) ⧸ filNegSubmodule p q R M) :
    quotPairingNegMod p q R M x qm =
      ∑ i : Fin p, x.1 (Fin.castAdd q i) • quotFilNegEquivPi p q R M qm i :=
  Submodule.Quotient.induction_on _ qm fun _ ↦ quotPairingNegMod_mk p q R M x _

/-- Submodule of `M`-valued Hodge deformation map pairs `(uPos, uNeg)` satisfying polarization
isotropy `⟨uPos x, y⟩_+ + ⟨x, uNeg y⟩_- = 0`. -/
@[expose] def pelModuleTangentSubmodule (p q : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] : Submodule R
      ((filPos p q R →ₗ[R] ((Fin (p + q) → M) ⧸ filPosSubmodule p q R M)) ×
        (filNeg p q R →ₗ[R] ((Fin (p + q) → M) ⧸ filNegSubmodule p q R M))) where
  carrier := {u | ∀ (x : filPos p q R) (y : filNeg p q R),
    quotPairingPosMod p q R M (u.1 x) y + quotPairingNegMod p q R M x (u.2 y) = 0}
  add_mem' {u₁ u₂} hu₁ hu₂ x y := by
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply, map_add]
    calc
      (quotPairingPosMod p q R M (u₁.1 x) y + quotPairingPosMod p q R M (u₂.1 x) y) +
        (quotPairingNegMod p q R M x (u₁.2 y) + quotPairingNegMod p q R M x (u₂.2 y)) =
        (quotPairingPosMod p q R M (u₁.1 x) y + quotPairingNegMod p q R M x (u₁.2 y)) +
        (quotPairingPosMod p q R M (u₂.1 x) y + quotPairingNegMod p q R M x (u₂.2 y)) := by abel
      _ = 0 := by rw [hu₁ x y, hu₂ x y, add_zero]
  zero_mem' _ _ := by simp
  smul_mem' _ {u} hu x y := by
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, map_smul]
    rw [← smul_add, hu x y, smul_zero]

/-- `M`-valued Grothendieck–Messing PEL tangent module at signature `(p, q)`. -/
abbrev PelModuleTangent (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : Type _ :=
  pelModuleTangentSubmodule p q R M

/-- Grothendieck–Messing PEL tangent `R`-module of a single conjugate pair of signature `(p, q)`. -/
abbrev PelPairTangent (p q : ℕ) (R : Type*) [CommRing R] : Type _ :=
  PelModuleTangent p q R R

/-- Polarization transpose reconstructing `uNeg` uniquely from `uPos`. -/
@[expose] def dualNegOfPosMod (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] (uPos : filPos p q R →ₗ[R] ((Fin (p + q) → M) ⧸ filPosSubmodule p q R M)) :
    filNeg p q R →ₗ[R] ((Fin (p + q) → M) ⧸ filNegSubmodule p q R M) :=
  (quotFilNegEquivPi p q R M).symm.toLinearMap ∘ₗ
    { toFun := fun y i ↦ -quotPairingPosMod p q R M
        (uPos ((filPosEquivPi p q R R).symm (Pi.single i 1))) y
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.add_apply, map_add]
        abel
      map_smul' := fun _ _ ↦ funext fun _ ↦ by simp }

/-- Basis expansion in `filPos p q R`. -/
theorem filPos_eq_sum_basis {p q : ℕ} {R : Type*} [CommRing R] (x : filPos p q R) :
    x = ∑ i : Fin p, x.1 (Fin.castAdd q i) • (filPosEquivPi p q R R).symm (Pi.single i 1) := by
  apply (filPosEquivPi p q R R).injective
  ext i'
  simp [Pi.single_apply]

/-- `dualNegOfPosMod uPos` satisfies polarization isotropy with `uPos`. -/
theorem isotropy_dualNegOfPosMod {p q : ℕ} {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M]
    [Module R M] (uPos : filPos p q R →ₗ[R] ((Fin (p + q) → M) ⧸ filPosSubmodule p q R M))
    (x : filPos p q R) (y : filNeg p q R) :
    quotPairingPosMod p q R M (uPos x) y +
      quotPairingNegMod p q R M x (dualNegOfPosMod p q R M uPos y) = 0 := by
  rw [quotPairingNegMod_eq_sum_coords]
  simp only [dualNegOfPosMod, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk, smul_neg,
    Finset.sum_neg_distrib]
  have hux : quotPairingPosMod p q R M (uPos x) y =
      ∑ i : Fin p, x.1 (Fin.castAdd q i) •
        quotPairingPosMod p q R M (uPos ((filPosEquivPi p q R R).symm (Pi.single i 1))) y := by
    conv_lhs => rw [filPos_eq_sum_basis x]
    rw [map_sum, map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  rw [hux, add_neg_cancel]

/-- Uniqueness of `uNeg` from polarization isotropy. -/
theorem eq_dualNegOfPosMod_of_isotropy {p q : ℕ} {R : Type*} [CommRing R] {M : Type*}
    [AddCommGroup M] [Module R M] (t : PelModuleTangent p q R M) :
    t.1.2 = dualNegOfPosMod p q R M t.1.1 := by
  ext y
  apply (quotFilNegEquivPi p q R M).injective
  ext i
  simp only [dualNegOfPosMod, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk]
  let ePos : filPos p q R := (filPosEquivPi p q R R).symm (Pi.single i 1)
  have hiso := t.2 ePos y
  rw [quotPairingNegMod_eq_sum_coords] at hiso
  have hsum : (∑ i' : Fin p, ePos.1 (Fin.castAdd q i') •
      quotFilNegEquivPi p q R M (t.1.2 y) i') = quotFilNegEquivPi p q R M (t.1.2 y) i := by
    simp [ePos, Pi.single_apply]
  rw [hsum] at hiso
  exact eq_neg_of_add_eq_zero_right hiso

/-- Fundamental conjugate-duality isomorphism projecting `PelModuleTangent p q R M` onto `uPos`. -/
@[expose] def pelModuleTangentEquivHom (p q : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] : PelModuleTangent p q R M ≃ₗ[R]
      (filPos p q R →ₗ[R] ((Fin (p + q) → M) ⧸ filPosSubmodule p q R M)) where
  toFun t := t.1.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun u := ⟨(u, dualNegOfPosMod p q R M u), isotropy_dualNegOfPosMod u⟩
  left_inv t := Subtype.ext (Prod.ext rfl (eq_dualNegOfPosMod_of_isotropy t).symm)
  right_inv _ := rfl

/-- Coordinate isomorphism between `Hom_R(Fil_+, M^(p + q) ⧸ Fil_+(M))` and `M_{p×q}(M)`. -/
@[expose] def homFilPosEquivMatrix (p q : ℕ) (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : (filPos p q R →ₗ[R] ((Fin (p + q) → M) ⧸ filPosSubmodule p q R M)) ≃ₗ[R]
      Matrix (Fin p) (Fin q) M where
  toFun u := Matrix.of fun i j ↦ quotFilPosEquivPi p q R M
    (u ((filPosEquivPi p q R R).symm (Pi.single i 1))) j
  map_add' _ _ := Matrix.ext fun _ _ ↦ by simp
  map_smul' _ _ := Matrix.ext fun _ _ ↦ by simp
  invFun A := (quotFilPosEquivPi p q R M).symm.toLinearMap ∘ₗ
    { toFun := fun x j ↦ ∑ i : Fin p, x.1 (Fin.castAdd q i) • A i j
      map_add' := fun _ _ ↦ funext fun _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r _ ↦ funext fun _ ↦ by
        simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ mul_smul r _ _ }
  left_inv u := by
    ext x
    apply (quotFilPosEquivPi p q R M).injective
    ext j
    conv_rhs => rw [filPos_eq_sum_basis x]
    simp [map_sum, map_smul]
  right_inv _ := Matrix.ext fun _ _ ↦ by simp [Pi.single_apply]

/-- Canonical linear isomorphism `PelModuleTangent p q R M ≃ₗ[R] Matrix (Fin p) (Fin q) M`. -/
@[expose] def pelModuleTangentEquivMatrix (p q : ℕ) (R : Type*) [CommRing R] (M : Type*)
    [AddCommGroup M] [Module R M] : PelModuleTangent p q R M ≃ₗ[R] Matrix (Fin p) (Fin q) M :=
  pelModuleTangentEquivHom p q R M ≪≫ₗ homFilPosEquivMatrix p q R M

/-- Canonical `R`-linear isomorphism `PelPairTangent p q R ≃ₗ[R] Matrix (Fin p) (Fin q) R`. -/
@[expose] def pelPairTangentEquivMatrix (p q : ℕ) (R : Type*) [CommRing R] :
    PelPairTangent p q R ≃ₗ[R] Matrix (Fin p) (Fin q) R :=
  pelModuleTangentEquivMatrix p q R R

/-- Vanishing (`Subsingleton`) of `PelPairTangent 0 n R` at definite signature `(0, n)`. -/
instance instSubsingletonPelPairTangentZeroLeft (n : ℕ) (R : Type*) [CommRing R] :
    Subsingleton (PelPairTangent 0 n R) :=
  (pelPairTangentEquivMatrix 0 n R).toEquiv.subsingleton

/-- Total Grothendieck–Messing PEL tangent module for Kottwitz–Harris–Taylor simple unitary
signature: one `(1, n - 1)` conjugate pair and `numDefinitePairs` definite `(0, n)` pairs. -/
@[expose] def SimplePelTangent (n numDefinitePairs : ℕ) (R : Type*) [CommRing R] : Type _ :=
  PelPairTangent 1 (n - 1) R × (Fin numDefinitePairs → PelPairTangent 0 n R)

/-- `AddCommGroup` structure on `SimplePelTangent`. -/
instance instAddCommGroupSimplePelTangent (n numDefinitePairs : ℕ) (R : Type*) [CommRing R] :
    AddCommGroup (SimplePelTangent n numDefinitePairs R) := Prod.instAddCommGroup

/-- `Module` structure on `SimplePelTangent`. -/
instance instModuleSimplePelTangent (n numDefinitePairs : ℕ) (R : Type*) [CommRing R] :
    Module R (SimplePelTangent n numDefinitePairs R) := Prod.instModule

/-- Canonical `R`-linear isomorphism `SimplePelTangent n numDefinitePairs R ≃ₗ[R] (Fin (n - 1) → R)`
cancelling all definite `(0, n)` conjugate pairs. -/
@[expose] def simplePelTangentEquivPi (n numDefinitePairs : ℕ) (R : Type*) [CommRing R] :
    SimplePelTangent n numDefinitePairs R ≃ₗ[R] (Fin (n - 1) → R) where
  toFun z j := pelPairTangentEquivMatrix 1 (n - 1) R z.1 0 j
  map_add' z₁ z₂ := funext fun j ↦ by
    change pelPairTangentEquivMatrix 1 (n - 1) R (z₁.1 + z₂.1) 0 j = _
    simp
  map_smul' r z := funext fun j ↦ by
    change pelPairTangentEquivMatrix 1 (n - 1) R (r • z.1) 0 j = _
    simp
  invFun w := ((pelPairTangentEquivMatrix 1 (n - 1) R).symm (Matrix.of fun _ j ↦ w j), 0)
  left_inv z := Prod.ext
    ((pelPairTangentEquivMatrix 1 (n - 1) R).injective <| by
      rw [LinearEquiv.apply_symm_apply]
      ext i j
      fin_cases i
      rfl)
    (funext fun _ ↦ Subsingleton.elim _ _)
  right_inv w := funext fun j ↦ by simp

/-- Exact dimension `n - 1` of `SimplePelTangent n numDefinitePairs K` over any field `K`. -/
theorem finrank_simplePelTangent (n numDefinitePairs : ℕ) (K : Type*) [Field K] :
    Module.finrank K (SimplePelTangent n numDefinitePairs K) = n - 1 := by
  rw [(simplePelTangentEquivPi n numDefinitePairs K).finrank_eq, Module.finrank_fin_fun]

end GrothendieckMessingSection

/-! ### 5. Dual-Number Isotropic Flag Lifts and Picard Deformation Witness -/

section DeformationSmoothnessSection

/-- Standard positive basis vector `e_i` (`i : Fin p`) in `R^(p + q)`. -/
@[expose] def stdBasisPos (p q : ℕ) (R : Type*) [CommRing R] (i : Fin p) : Fin (p + q) → R :=
  inclPosMod p q R R (Pi.single i 1)

/-- Standard negative basis vector `e_{p+j}` (`j : Fin q`) in `R^(p + q)`. -/
@[expose] def stdBasisNeg (p q : ℕ) (R : Type*) [CommRing R] (j : Fin q) : Fin (p + q) → R :=
  inclNegMod p q R R (Pi.single j 1)

/-- Evaluation of `stdBasisPos` on the first `p` coordinates. -/
@[simp] theorem stdBasisPos_castAdd (p q : ℕ) (R : Type*) [CommRing R] (i i' : Fin p) :
    stdBasisPos p q R i (Fin.castAdd q i') = if i = i' then 1 else 0 := by
  simp [stdBasisPos, Pi.single_apply, eq_comm]

/-- Vanishing of `stdBasisPos` on the last `q` coordinates. -/
@[simp] theorem stdBasisPos_natAdd (p q : ℕ) (R : Type*) [CommRing R] (i : Fin p) (j : Fin q) :
    stdBasisPos p q R i (Fin.natAdd p j) = 0 :=
  inclPosMod_natAdd p q R R (Pi.single i 1) j

/-- Vanishing of `stdBasisNeg` on the first `p` coordinates. -/
@[simp] theorem stdBasisNeg_castAdd (p q : ℕ) (R : Type*) [CommRing R] (j : Fin q) (i : Fin p) :
    stdBasisNeg p q R j (Fin.castAdd q i) = 0 :=
  inclNegMod_castAdd p q R R (Pi.single j 1) i

/-- Evaluation of `stdBasisNeg` on the last `q` coordinates. -/
@[simp] theorem stdBasisNeg_natAdd (p q : ℕ) (R : Type*) [CommRing R] (j j' : Fin q) :
    stdBasisNeg p q R j (Fin.natAdd p j') = if j = j' then 1 else 0 := by
  simp [stdBasisNeg, Pi.single_apply, eq_comm]

/-- Normalized isotropic Grassmannian lift of the standard signature-`(p, q)` Hodge flag in
`R'^(p + q) × R'^(p + q)` along `π : R' →+* R`. -/
@[ext]
structure IsotropicFlagLift (p q : ℕ) {R' R : Type*} [CommRing R'] [CommRing R]
    (π : R' →+* R) where
  /-- Deformed positive basis vectors in `R'^(p + q)`. -/
  liftPos : Fin p → Fin (p + q) → R'
  /-- Deformed negative basis vectors in `R'^(p + q)`. -/
  liftNeg : Fin q → Fin (p + q) → R'
  /-- Grassmannian gauge normalization on the first `p` coordinates of `liftPos`. -/
  norm_pos : ∀ i i' : Fin p, liftPos i (Fin.castAdd q i') = if i = i' then 1 else 0
  /-- Grassmannian gauge normalization on the last `q` coordinates of `liftNeg`. -/
  norm_neg : ∀ j j' : Fin q, liftNeg j (Fin.natAdd p j') = if j = j' then 1 else 0
  /-- Reduction of `liftPos` modulo `ker π` to `stdBasisPos`. -/
  red_pos : ∀ (i : Fin p) (a : Fin (p + q)), π (liftPos i a) = stdBasisPos p q R i a
  /-- Reduction of `liftNeg` modulo `ker π` to `stdBasisNeg`. -/
  red_neg : ∀ (j : Fin q) (a : Fin (p + q)), π (liftNeg j a) = stdBasisNeg p q R j a
  /-- Exact polarization isotropy in `R'^(p + q) × R'^(p + q)`. -/
  isotropic : ∀ (i : Fin p) (j : Fin q), stdDotPairing (p + q) R' (liftPos i) (liftNeg j) = 0

/-- Canonical trivial isotropic Grassmannian lift over any ring homomorphism `π : R' →+* R`. -/
@[expose] def trivialIsotropicFlagLift (p q : ℕ) {R' R : Type*} [CommRing R'] [CommRing R]
    (π : R' →+* R) : IsotropicFlagLift p q π where
  liftPos := stdBasisPos p q R'
  liftNeg := stdBasisNeg p q R'
  norm_pos := stdBasisPos_castAdd p q R'
  norm_neg := stdBasisNeg_natAdd p q R'
  red_pos i a := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective a
    cases s with
    | inl _ => simp [finSumFinEquiv_apply_left, apply_ite π]
    | inr _ => simp [finSumFinEquiv_apply_right]
  red_neg j a := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective a
    cases s with
    | inl _ => simp [finSumFinEquiv_apply_left]
    | inr _ => simp [finSumFinEquiv_apply_right, apply_ite π]
  isotropic i j :=
    stdDotPairing_eq_zero_of_mem_filPos_filNeg (stdBasisPos_natAdd p q R' i)
      (stdBasisNeg_castAdd p q R' j)

/-- Skew-symmetry of off-diagonal entries of `IsotropicFlagLift`. -/
theorem lift_entry_add_eq_zero {p q : ℕ} {R' R : Type*} [CommRing R'] [CommRing R]
    {π : R' →+* R} (L : IsotropicFlagLift p q π) (i : Fin p) (j : Fin q) :
    L.liftNeg j (Fin.castAdd q i) + L.liftPos i (Fin.natAdd p j) = 0 := by
  have hiso := L.isotropic i j
  rw [stdDotPairing_apply, ← finSumFinEquiv.sum_comp] at hiso
  simpa [Fintype.sum_sum_type, L.norm_pos, L.norm_neg] using hiso

/-- Canonical bijection between `IsotropicFlagLift p q π` and `Matrix (Fin p) (Fin q) (ker π)`. -/
@[expose] def isotropicFlagLiftEquivMatrix (p q : ℕ) {R' R : Type*} [CommRing R'] [CommRing R]
    (π : R' →+* R) : IsotropicFlagLift p q π ≃ Matrix (Fin p) (Fin q) (RingHom.ker π) where
  toFun L := Matrix.of fun i j ↦
    ⟨L.liftPos i (Fin.natAdd p j), by rw [RingHom.mem_ker, L.red_pos, stdBasisPos_natAdd]⟩
  invFun A :=
    { liftPos := fun i a ↦
        Sum.elim (fun i' ↦ if i = i' then 1 else 0) (fun j' ↦ (A i j').1) (finSumFinEquiv.symm a)
      liftNeg := fun j a ↦
        Sum.elim (fun i' ↦ -(A i' j).1) (fun j' ↦ if j = j' then 1 else 0) (finSumFinEquiv.symm a)
      norm_pos := fun i i' ↦ by
        change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i'))) = _
        rw [Equiv.symm_apply_apply, Sum.elim_inl]
      norm_neg := fun j j' ↦ by
        change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j'))) = _
        rw [Equiv.symm_apply_apply, Sum.elim_inr]
      red_pos := fun i a ↦ by
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective a
        cases s with
        | inl _ => simp [finSumFinEquiv_apply_left, apply_ite π]
        | inr j' => simp [finSumFinEquiv_apply_right, RingHom.mem_ker.mp (A i j').2]
      red_neg := fun j a ↦ by
        obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective a
        cases s with
        | inl i' => simp [finSumFinEquiv_apply_left, RingHom.mem_ker.mp (A i' j).2]
        | inr _ => simp [finSumFinEquiv_apply_right, apply_ite π]
      isotropic := fun _ _ ↦ by
        rw [stdDotPairing_apply, ← finSumFinEquiv.sum_comp]
        simp [Fintype.sum_sum_type, Equiv.symm_apply_apply] }
  left_inv L := by
    ext k a
    · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective a
      cases s with
      | inl i' => simpa [finSumFinEquiv_apply_left] using (L.norm_pos k i').symm
      | inr _ => simp [finSumFinEquiv_apply_right]
    · obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective a
      cases s with
      | inl i' =>
        simpa [finSumFinEquiv_apply_left] using
          (eq_neg_of_add_eq_zero_left (lift_entry_add_eq_zero L i' k)).symm
      | inr j' => simpa [finSumFinEquiv_apply_right] using (L.norm_neg k j').symm
  right_inv A := Matrix.ext fun i j ↦ Subtype.ext <| by
    change Sum.elim _ _ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = (A i j).1
    rw [Equiv.symm_apply_apply, Sum.elim_inr]

/-- Canonical ring projection `DualNumber R →+* R` extracting the scalar part `fst`. -/
@[expose] def dualNumberProj (R : Type*) [CommRing R] : DualNumber R →+* R :=
  (TrivSqZeroExt.fstHom R R R).toRingHom

/-- Evaluation formula for `dualNumberProj`. -/
@[simp] theorem dualNumberProj_apply (R : Type*) [CommRing R] (z : DualNumber R) :
    dualNumberProj R z = TrivSqZeroExt.fst z := rfl

/-- Canonical bijection between isotropic Grassmannian lifts over `DualNumber R` and
`PelPairTangent p q R`. -/
@[expose] def dualNumberLiftEquivPelPairTangent (p q : ℕ) (R : Type*) [CommRing R] :
    IsotropicFlagLift p q (dualNumberProj R) ≃ PelPairTangent p q R :=
  ((isotropicFlagLiftEquivMatrix p q (dualNumberProj R)).trans
    ({ toFun := fun A ↦ Matrix.of fun i j ↦ TrivSqZeroExt.snd (A i j).1
       invFun := fun B ↦ Matrix.of fun i j ↦ ⟨TrivSqZeroExt.inr (B i j), rfl⟩
       left_inv := fun A ↦ Matrix.ext fun i j ↦ Subtype.ext <| TrivSqZeroExt.ext
         (RingHom.mem_ker.mp (A i j).2).symm rfl
       right_inv := fun _ ↦ Matrix.ext fun _ _ ↦ rfl } :
      Matrix (Fin p) (Fin q) (RingHom.ker (dualNumberProj R)) ≃
        Matrix (Fin p) (Fin q) R)).trans
    (pelPairTangentEquivMatrix p q R).symm.toEquiv

/-- Explicit nontrivial isotropic Grassmannian Hodge flag lift over `DualNumber ℚ` in signature
`(1, 2)` with deformation vector `(ε, 2ε)`. -/
@[expose] def picardDualNumberLift : IsotropicFlagLift 1 2 (dualNumberProj ℚ) :=
  (dualNumberLiftEquivPelPairTangent 1 2 ℚ).symm
    ((pelPairTangentEquivMatrix 1 2 ℚ).symm
      (Matrix.of fun _ j ↦ if j = 0 then (1 : ℚ) else 2))

/-- `picardDualNumberLift` is strictly nontrivial (`≠ trivialIsotropicFlagLift`). -/
theorem picardDualNumberLift_ne_trivial :
    picardDualNumberLift ≠ trivialIsotropicFlagLift 1 2 (dualNumberProj ℚ) := by
  intro h
  have h1 := congr_fun (congr_fun
    (congrArg (fun L ↦ pelPairTangentEquivMatrix 1 2 ℚ
      (dualNumberLiftEquivPelPairTangent 1 2 ℚ L)) h) 0) 0
  have hlhs : pelPairTangentEquivMatrix 1 2 ℚ
      (dualNumberLiftEquivPelPairTangent 1 2 ℚ picardDualNumberLift) 0 0 = 1 := by
    simp [picardDualNumberLift]
  have hrhs : pelPairTangentEquivMatrix 1 2 ℚ
      (dualNumberLiftEquivPelPairTangent 1 2 ℚ
        (trivialIsotropicFlagLift 1 2 (dualNumberProj ℚ))) 0 0 = 0 := by
    simp [dualNumberLiftEquivPelPairTangent, isotropicFlagLiftEquivMatrix,
      trivialIsotropicFlagLift]
  rw [h1, hrhs] at hlhs
  exact zero_ne_one hlhs

end DeformationSmoothnessSection

end PelTangent

namespace GrothendieckMessing
export PelTangent (stdDotPairing stdDotPairing_apply stdDotPairingModLeft stdDotPairingModRight
  stdDotPairingModLeft_apply stdDotPairingModRight_apply filPosSubmodule filPos filNegSubmodule
  filNeg inclPosMod inclNegMod inclPosMod_castAdd inclPosMod_natAdd inclNegMod_castAdd
  inclNegMod_natAdd eq_inclPosMod_add_inclNegMod stdDotPairingModLeft_filPos_filNeg_eq_zero
  stdDotPairingModRight_filPos_filNeg_eq_zero stdDotPairing_eq_zero_of_mem_filPos_filNeg
  filPosEquivPi filPosEquivPi_apply filPosEquivPi_symm_coe quotFilPosEquivPi quotFilPosEquivPi_mk
  quotFilPosEquivPi_symm quotFilNegEquivPi quotFilNegEquivPi_mk quotFilNegEquivPi_symm
  quotPairingPosMod quotPairingNegMod quotPairingNegMod_mk quotPairingNegMod_eq_sum_coords
  pelModuleTangentSubmodule PelModuleTangent PelPairTangent dualNegOfPosMod filPos_eq_sum_basis
  isotropy_dualNegOfPosMod eq_dualNegOfPosMod_of_isotropy pelModuleTangentEquivHom
  homFilPosEquivMatrix pelModuleTangentEquivMatrix pelPairTangentEquivMatrix SimplePelTangent
  simplePelTangentEquivPi finrank_simplePelTangent)
end GrothendieckMessing

namespace DeformationSmoothness
export PelTangent (stdBasisPos stdBasisNeg stdBasisPos_castAdd stdBasisPos_natAdd
  stdBasisNeg_castAdd stdBasisNeg_natAdd IsotropicFlagLift trivialIsotropicFlagLift
  lift_entry_add_eq_zero isotropicFlagLiftEquivMatrix dualNumberProj dualNumberProj_apply
  dualNumberLiftEquivPelPairTangent picardDualNumberLift picardDualNumberLift_ne_trivial)
end DeformationSmoothness

end PaperLib.NumberTheory.GaloisRepresentation.PolarizedRegularAlgebraic
