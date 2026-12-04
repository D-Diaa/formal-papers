module

public import PaperLib.Algebra.AntiDendriform.Representation
public import PaperLib.Algebra.AntiDendriform.YangBaxter
public import Mathlib.LinearAlgebra.Contraction

import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.TensorProduct.Finite
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Skew-Symmetric AD-YBE Solutions and Anti-Dendriform O-Operators

This module develops the correspondence between skew-symmetric solutions of the anti-dendriform
Yang-Baxter equation (`AntiDendriform.IsADYBESolution`) and O-operators over an arbitrary
commutative ring `R` (assuming `[Module.Free R _] [Module.Finite R _]` where dual-basis or
`dualTensorHomEquiv` identifications are mathematically required).

## Main declarations

- `AntiDendriform.tensorToDualMap`: canonical `R`-linear map `T_r : Module.Dual R A →ₗ[R] A`
  sending `ξ` to `(TensorProduct.lid R A) ((LinearMap.rTensor A ξ) r)`.
- `AntiDendriform.tripleDualPairing`: triple pairing `ζ ⊗ ξ ⊗ η` on `A ⊗[R] (A ⊗[R] A)`.
- `AntiDendriform.dual_dot_tensorToDualMap_eq`,
  `AntiDendriform.dual_tensorToDualMap_dualAction_rPrec_eq`,
  `AntiDendriform.dual_tensorToDualMap_dualAction_lSucc_eq`,
  `AntiDendriform.dual_oOperatorCoadjoint_eq_tripleDualPairing_adYBETensor`:
  triple-pairing identities relating `tensorToDualMap r` and `adYBETensor r`.
- `AntiDendriform.isAssocOOperator_coadjoint_iff`,
  `AntiDendriform.isADYBESolution_iff_assocOOperator_coadjoint`,
  `AntiDendriform.isADYBESolution_iff_isAssocOOperator`: equivalence between skew-symmetric
  AD-YBE solutions `r : A ⊗[R] A` and associative O-operators `T_r : Module.Dual R A →ₗ[R] A` of
  `AntiDendriformTotal A` for the coadjoint bimodule `(-rPrec*, -lSucc*)`.
- `AntiDendriform.instFactDualIsRepresentation`, `AntiDendriform.semidirectOOpTensor`,
  `AntiDendriform.semidirectOOpTensor_sub_comm_skewSymm`,
  `AntiDendriform.adYBETensor_semidirectOOpTensor_sub_comm_eq`,
  `AntiDendriform.isADYBESolution_semidirectOOpTensor_sub_comm_iff`: semi-direct product
  equivalence sending `T : V →ₗ[R] A` to `r_T = T - τ(T)` in `(A ⋉ V*) ⊗[R] (A ⋉ V*)`.
- `AntiDendriform.exists_nonzero_tensorToDualMap_isAssocOOperator`,
  `AntiDendriform.exists_skewSymm_tensorToDualMap_not_isAssocOOperator`,
  `AntiDendriform.exists_nonzero_semidirect_isADYBESolution_of_isOOperator`,
  `AntiDendriform.exists_semidirect_not_isADYBESolution_of_not_isOOperator`:
  positive and negative examples over `ℚ` on nontrivial anti-dendriform algebras.
-/

public section

open scoped TensorProduct

namespace AntiDendriform

open AntiDendriformModule

/-! ### 1. Linear map `T_r : A* → A` and triple dual pairing -/

section DualMap
variable {R A : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]

/-- Canonical `R`-linear map `T_r : Module.Dual R A →ₗ[R] A` associated to `r : A ⊗[R] A`,
sending `ξ` to `(TensorProduct.lid R A) ((LinearMap.rTensor A ξ) r)`. -/
@[expose] def tensorToDualMap (r : A ⊗[R] A) : Module.Dual R A →ₗ[R] A where
  toFun ξ := TensorProduct.lid R A (ξ.rTensor A r)
  map_add' ξ₁ ξ₂ := by simp [LinearMap.rTensor_add]
  map_smul' c ξ := by simp [LinearMap.rTensor_smul]

/-- Definitional formula for `AntiDendriform.tensorToDualMap`. -/
theorem tensorToDualMap_def (r : A ⊗[R] A) (ξ : Module.Dual R A) :
    tensorToDualMap r ξ = TensorProduct.lid R A (ξ.rTensor A r) := rfl

@[simp, grind =] theorem tensorToDualMap_tmul (a b : A) (ξ : Module.Dual R A) :
    tensorToDualMap (a ⊗ₜ[R] b) ξ = ξ a • b := rfl

@[simp, grind =] theorem tensorToDualMap_zero :
    tensorToDualMap (0 : A ⊗[R] A) = 0 := by ext ξ; simp [tensorToDualMap_def]

@[simp, grind =] theorem tensorToDualMap_add (r s : A ⊗[R] A) :
    tensorToDualMap (r + s) = tensorToDualMap r + tensorToDualMap s := by
  ext ξ; simp [tensorToDualMap_def]

@[simp, grind =] theorem tensorToDualMap_smul (c : R) (r : A ⊗[R] A) :
    tensorToDualMap (c • r) = c • tensorToDualMap r := by
  ext ξ; simp [tensorToDualMap_def]

/-- Triple dual pairing `ζ ⊗ ξ ⊗ η` on `A ⊗[R] (A ⊗[R] A)` sending `x ⊗ₜ (y ⊗ₜ z)` to
`ζ x * (ξ y * η z)`. -/
@[expose] def tripleDualPairing (ζ ξ η : Module.Dual R A) : A ⊗[R] (A ⊗[R] A) →ₗ[R] R :=
  TensorProduct.dualDistrib R A (A ⊗[R] A)
    (ζ ⊗ₜ[R] TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] η))

/-- Definitional formula for `AntiDendriform.tripleDualPairing`. -/
theorem tripleDualPairing_def (ζ ξ η : Module.Dual R A) :
    tripleDualPairing ζ ξ η =
      TensorProduct.dualDistrib R A (A ⊗[R] A)
        (ζ ⊗ₜ[R] TensorProduct.dualDistrib R A A (ξ ⊗ₜ[R] η)) := rfl

@[simp, grind =] theorem tripleDualPairing_tmul (ζ ξ η : Module.Dual R A) (x y z : A) :
    tripleDualPairing ζ ξ η (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = ζ x * (ξ y * η z) := rfl

end DualMap

section DualMapRing
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

@[simp, grind =] theorem tensorToDualMap_neg (r : A ⊗[R] A) :
    tensorToDualMap (-r) = -tensorToDualMap r := by ext ξ; simp [tensorToDualMap_def]

@[simp, grind =] theorem tensorToDualMap_sub (r s : A ⊗[R] A) :
    tensorToDualMap (r - s) = tensorToDualMap r - tensorToDualMap s := by
  ext ξ; simp [tensorToDualMap_def]

end DualMapRing

/-! ### 2. Skew-symmetric AD-YBE solutions as associative O-operators of `(A, ·)` -/

section ADYBEToOOperator
variable {R A : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]

/-- Triple-pairing identity for `T_r(ξ) · T_s(η)`. -/
theorem dual_dot_tensorToDualMap_eq (r s : A ⊗[R] A) (ζ ξ η : Module.Dual R A) :
    ζ (AntiDendriformRing.dot (tensorToDualMap r ξ) (tensorToDualMap s η)) =
      tripleDualPairing ζ ξ η
        (leg12Dot13 (TensorProduct.comm R A A r) (TensorProduct.comm R A A s)) := by
  induction r with
  | tmul _ _ =>
    induction s with
    | tmul _ _ =>
      simp only [tensorToDualMap_tmul, smul_dot, dot_smul, map_smul, smul_eq_mul,
        TensorProduct.comm_tmul, leg12Dot13_tmul, tripleDualPairing_tmul]
      ring
    | add _ _ hs₁ hs₂ =>
      simp only [tensorToDualMap_add, LinearMap.add_apply, AntiDendriformRing.dot_add, map_add,
        hs₁, hs₂]
  | add _ _ hr₁ hr₂ =>
    simp only [tensorToDualMap_add, LinearMap.add_apply, AntiDendriformRing.add_dot, map_add,
      hr₁, hr₂]

/-- Triple-pairing identity for `T_r(R_≺^*(T_s(ξ)) η)`. -/
theorem dual_tensorToDualMap_dualAction_rPrec_eq (r s : A ⊗[R] A) (ζ ξ η : Module.Dual R A) :
    ζ (tensorToDualMap r (dualAction (rPrec R) (tensorToDualMap s ξ) η)) =
      tripleDualPairing ζ ξ η (leg13Prec23 (TensorProduct.comm R A A r) s) := by
  induction r with
  | tmul _ _ =>
    induction s with
    | tmul _ _ =>
      simp only [tensorToDualMap_tmul, map_smul, LinearMap.smul_apply, dualAction_apply,
        rPrec_apply, smul_eq_mul, TensorProduct.comm_tmul, leg13Prec23_tmul,
        tripleDualPairing_tmul]
      ring
    | add _ _ hs₁ hs₂ => simp only [tensorToDualMap_add, LinearMap.add_apply, map_add, hs₁, hs₂]
  | add _ _ hr₁ hr₂ => simp only [tensorToDualMap_add, LinearMap.add_apply, map_add, hr₁, hr₂]

/-- Triple-pairing identity for `T_r(L_≻^*(T_s(η)) ξ)`. -/
theorem dual_tensorToDualMap_dualAction_lSucc_eq (r s : A ⊗[R] A) (ζ ξ η : Module.Dual R A) :
    ζ (tensorToDualMap r (dualAction (lSucc R) (tensorToDualMap s η) ξ)) =
      tripleDualPairing ζ ξ η
        (leg23Succ12 (TensorProduct.comm R A A s) (TensorProduct.comm R A A r)) := by
  induction r with
  | tmul _ _ =>
    induction s with
    | tmul _ _ =>
      simp only [tensorToDualMap_tmul, map_smul, LinearMap.smul_apply, dualAction_apply,
        lSucc_apply, smul_eq_mul, TensorProduct.comm_tmul, leg23Succ12_tmul,
        tripleDualPairing_tmul]
      ring
    | add _ _ hs₁ hs₂ => simp only [tensorToDualMap_add, LinearMap.add_apply, map_add, hs₁, hs₂]
  | add _ _ hr₁ hr₂ => simp only [tensorToDualMap_add, LinearMap.add_apply, map_add, hr₁, hr₂]

/-- Skew-symmetric specialization of `dual_dot_tensorToDualMap_eq`. -/
theorem dual_dot_tensorToDualMap_of_skewSymm {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) (ζ ξ η : Module.Dual R A) :
    ζ (AntiDendriformRing.dot (tensorToDualMap r ξ) (tensorToDualMap r η)) =
      tripleDualPairing ζ ξ η (leg12Dot13 r r) := by
  have hcomm : TensorProduct.comm R A A r = -r := eq_neg_of_add_eq_zero_right hr
  rw [dual_dot_tensorToDualMap_eq, hcomm, map_neg (leg12Dot13 (-r)), map_neg leg12Dot13,
    LinearMap.neg_apply, neg_neg]

/-- Skew-symmetric specialization of `dual_tensorToDualMap_dualAction_rPrec_eq`. -/
theorem dual_tensorToDualMap_dualAction_rPrec_of_skewSymm {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) (ζ ξ η : Module.Dual R A) :
    ζ (tensorToDualMap r (dualAction (rPrec R) (tensorToDualMap r ξ) η)) =
      -tripleDualPairing ζ ξ η (leg13Prec23 r r) := by
  have hcomm : TensorProduct.comm R A A r = -r := eq_neg_of_add_eq_zero_right hr
  rw [dual_tensorToDualMap_dualAction_rPrec_eq, hcomm, map_neg leg13Prec23, LinearMap.neg_apply,
    map_neg]

/-- Skew-symmetric specialization of `dual_tensorToDualMap_dualAction_lSucc_eq`. -/
theorem dual_tensorToDualMap_dualAction_lSucc_of_skewSymm {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) (ζ ξ η : Module.Dual R A) :
    ζ (tensorToDualMap r (dualAction (lSucc R) (tensorToDualMap r η) ξ)) =
      tripleDualPairing ζ ξ η (leg23Succ12 r r) := by
  have hcomm : TensorProduct.comm R A A r = -r := eq_neg_of_add_eq_zero_right hr
  rw [dual_tensorToDualMap_dualAction_lSucc_eq, hcomm, map_neg (leg23Succ12 (-r)),
    map_neg leg23Succ12, LinearMap.neg_apply, neg_neg]

/-- For skew-symmetric `r : A ⊗[R] A`, pairing the coadjoint O-operator expression against
`ζ : Module.Dual R A` equals pairing `adYBETensor r` against `tripleDualPairing ζ ξ η`. -/
theorem dual_oOperatorCoadjoint_eq_tripleDualPairing_adYBETensor {r : A ⊗[R] A}
    (hr : r + TensorProduct.comm R A A r = 0) (ζ ξ η : Module.Dual R A) :
    ζ (AntiDendriformRing.dot (tensorToDualMap r ξ) (tensorToDualMap r η) +
        tensorToDualMap r
          (dualAction (rPrec R) (tensorToDualMap r ξ) η +
            dualAction (lSucc R) (tensorToDualMap r η) ξ)) =
      tripleDualPairing ζ ξ η (adYBETensor r) := by
  simp only [map_add, map_sub, dual_dot_tensorToDualMap_of_skewSymm hr,
    dual_tensorToDualMap_dualAction_rPrec_of_skewSymm hr,
    dual_tensorToDualMap_dualAction_lSucc_of_skewSymm hr, adYBETensor_def]
  abel

/-- Equivalence between `NonUnitalAlgebra.IsAssocOOperator` on `AntiDendriformTotal A` for the
coadjoint bimodule `(-dualAction (rPrec R), -dualAction (lSucc R))` and the equational O-operator
identity for `tensorToDualMap r`. -/
theorem isAssocOOperator_coadjoint_iff (r : A ⊗[R] A) :
    NonUnitalAlgebra.IsAssocOOperator
        (AntiDendriformTotal.liftAction (-dualAction (rPrec R (A := A))))
        (AntiDendriformTotal.liftAction (-dualAction (lSucc R (A := A))))
        ((AntiDendriformTotal.ofTotalLinearEquiv R A).toLinearMap ∘ₗ tensorToDualMap r) ↔
      ∀ ξ η : Module.Dual R A,
        AntiDendriformRing.dot (tensorToDualMap r ξ) (tensorToDualMap r η) +
          tensorToDualMap r
            (dualAction (rPrec R) (tensorToDualMap r ξ) η +
              dualAction (lSucc R) (tensorToDualMap r η) ξ) = 0 := by
  rw [NonUnitalAlgebra.isAssocOOperator_iff]
  refine forall₂_congr fun ξ η ↦ ?_
  constructor
  · intro h
    have h' := congrArg (AntiDendriformTotal.ofTotal (A := A)).symm h
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      AntiDendriformTotal.ofTotalLinearEquiv_apply, AntiDendriformTotal.symm_mul,
      AntiDendriformTotal.ofTotal_symm_ofTotal, AntiDendriformTotal.liftAction_ofTotal,
      LinearMap.neg_apply, ← neg_add, map_neg] at h'
    exact add_eq_zero_iff_eq_neg.mpr h'
  · intro h
    apply (AntiDendriformTotal.ofTotal (A := A)).symm.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
      AntiDendriformTotal.ofTotalLinearEquiv_apply, AntiDendriformTotal.symm_mul,
      AntiDendriformTotal.ofTotal_symm_ofTotal, AntiDendriformTotal.liftAction_ofTotal,
      LinearMap.neg_apply, ← neg_add, map_neg]
    exact add_eq_zero_iff_eq_neg.mp h

private lemma tripleDualPairing_eq_zero_imp_eq_zero [Module.Free R A] [Module.Finite R A]
    {t : A ⊗[R] (A ⊗[R] A)}
    (h : ∀ ζ ξ η : Module.Dual R A, tripleDualPairing ζ ξ η t = 0) : t = 0 := by
  rw [← Module.forall_dual_apply_eq_zero_iff R t]
  intro Φ
  obtain ⟨u, rfl⟩ := (TensorProduct.dualDistribEquiv R A (A ⊗[R] A)).surjective Φ
  rw [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_dualDistribEquiv]
  induction u with
  | add _ _ hu₁ hu₂ => simp only [map_add, LinearMap.add_apply, hu₁, hu₂, add_zero]
  | tmul ζ ψ =>
    obtain ⟨w, rfl⟩ := (TensorProduct.dualDistribEquiv R A A).surjective ψ
    rw [← LinearEquiv.coe_toLinearMap, TensorProduct.toLinearMap_dualDistribEquiv]
    induction w with
    | add _ _ hw₁ hw₂ =>
      simp only [map_add, TensorProduct.tmul_add, LinearMap.add_apply, hw₁, hw₂, add_zero]
    | tmul ξ η => exact h ζ ξ η

/-- For a skew-symmetric tensor `r : A ⊗[R] A` over a finite free `R`-module `A`, `r` solves the
AD-YBE if and only if `tensorToDualMap r` satisfies the coadjoint associative O-operator equation
`T_r(ξ) · T_r(η) + T_r(R_≺^*(T_r(ξ)) η + L_≻^*(T_r(η)) ξ) = 0`. -/
theorem isADYBESolution_iff_assocOOperator_coadjoint [Module.Free R A] [Module.Finite R A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    IsADYBESolution r ↔
      ∀ ξ η : Module.Dual R A,
        AntiDendriformRing.dot (tensorToDualMap r ξ) (tensorToDualMap r η) +
          tensorToDualMap r
            (dualAction (rPrec R) (tensorToDualMap r ξ) η +
              dualAction (lSucc R) (tensorToDualMap r η) ξ) = 0 := by
  constructor
  · intro had ξ η
    rw [isADYBESolution_iff] at had
    rw [← Module.forall_dual_apply_eq_zero_iff R]
    intro ζ
    rw [dual_oOperatorCoadjoint_eq_tripleDualPairing_adYBETensor hr, had, map_zero]
  · intro hoop
    rw [isADYBESolution_iff]
    refine tripleDualPairing_eq_zero_imp_eq_zero fun ζ ξ η ↦ ?_
    rw [← dual_oOperatorCoadjoint_eq_tripleDualPairing_adYBETensor hr, hoop ξ η, map_zero]

/-- For a skew-symmetric tensor `r : A ⊗[R] A` over a finite free `R`-module `A`, `r` solves the
AD-YBE if and only if `tensorToDualMap r` is an associative O-operator
(`NonUnitalAlgebra.IsAssocOOperator`) of `AntiDendriformTotal A` associated to the coadjoint
bimodule `(-rPrec*, -lSucc*)`. -/
theorem isADYBESolution_iff_isAssocOOperator [Module.Free R A] [Module.Finite R A]
    {r : A ⊗[R] A} (hr : r + TensorProduct.comm R A A r = 0) :
    IsADYBESolution r ↔
      NonUnitalAlgebra.IsAssocOOperator
        (AntiDendriformTotal.liftAction (-dualAction (rPrec R (A := A))))
        (AntiDendriformTotal.liftAction (-dualAction (lSucc R (A := A))))
        ((AntiDendriformTotal.ofTotalLinearEquiv R A).toLinearMap ∘ₗ tensorToDualMap r) :=
  (isADYBESolution_iff_assocOOperator_coadjoint hr).trans
    (isAssocOOperator_coadjoint_iff r).symm

end ADYBEToOOperator

/-! ### 3. Semi-direct product construction of skew-symmetric AD-YBE solutions from O-operators -/

section OOperatorToADYBE
variable {R A V : Type*} [CommRing R] [AntiDendriformRing A] [AntiDendriformModule R A]
  [AddCommGroup V] [Module R V]

/-- Transport `[Fact (IsRepresentation lSucc rSucc lPrec rPrec)]` to the dual representation on
`Module.Dual R V`. -/
instance instFactDualIsRepresentation {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V}
    [hRep : Fact (IsRepresentation lSucc rSucc lPrec rPrec)] :
    Fact (IsRepresentation
      (-(dualAction rPrec + dualAction rSucc)) (dualAction lPrec)
      (dualAction rSucc) (-(dualAction lPrec + dualAction lSucc))) :=
  ⟨hRep.out.dual⟩

/-- Canonical tensor in `(A ⋉ Module.Dual R V) ⊗[R] (A ⋉ Module.Dual R V)` representing
`T : V →ₗ[R] A` under `Module.Dual R V ⊗[R] A ≃ₗ[R] (V →ₗ[R] A)`. -/
@[expose] noncomputable def semidirectOOpTensor [Module.Free R V] [Module.Finite R V]
    (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) :
    (V →ₗ[R] A) →ₗ[R]
      Semidirect (-(dualAction rPrec + dualAction rSucc)) (dualAction lPrec)
          (dualAction rSucc) (-(dualAction lPrec + dualAction lSucc)) ⊗[R]
        Semidirect (-(dualAction rPrec + dualAction rSucc)) (dualAction lPrec)
          (dualAction rSucc) (-(dualAction lPrec + dualAction lSucc)) :=
  TensorProduct.map (Semidirect.inl _ _ _ _) (Semidirect.inr _ _ _ _) ∘ₗ
    (TensorProduct.comm R (Module.Dual R V) A).toLinearMap ∘ₗ
    (dualTensorHomEquiv R V A).symm.toLinearMap

/-- Definitional formula for `AntiDendriform.semidirectOOpTensor`. -/
theorem semidirectOOpTensor_def [Module.Free R V] [Module.Finite R V]
    (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) :
    semidirectOOpTensor lSucc rSucc lPrec rPrec =
      TensorProduct.map (Semidirect.inl _ _ _ _) (Semidirect.inr _ _ _ _) ∘ₗ
        (TensorProduct.comm R (Module.Dual R V) A).toLinearMap ∘ₗ
        (dualTensorHomEquiv R V A).symm.toLinearMap := rfl

@[simp, grind =] theorem semidirectOOpTensor_dualTensorHom [Module.Free R V] [Module.Finite R V]
    (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) (ξ : Module.Dual R V) (a : A) :
    semidirectOOpTensor lSucc rSucc lPrec rPrec (dualTensorHom R V A (ξ ⊗ₜ[R] a)) =
      Semidirect.inl _ _ _ _ a ⊗ₜ[R] Semidirect.inr _ _ _ _ ξ := by
  simp [semidirectOOpTensor_def]

private lemma sum_dualBasis_smul_basis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R V) (u : V) :
    ∑ i : ι, b.dualBasis i u • b i = u := by
  simp only [Module.Basis.coe_dualBasis, Module.Basis.coord_apply, b.sum_repr]

/-- Basis expansion of `semidirectOOpTensor lSucc rSucc lPrec rPrec T` for a finite basis `b`
of `V`. -/
theorem semidirectOOpTensor_eq_sum_basis [Module.Free R V] [Module.Finite R V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R V)
    (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    semidirectOOpTensor lSucc rSucc lPrec rPrec T =
      ∑ i : ι, Semidirect.inl _ _ _ _ (T (b i)) ⊗ₜ[R] Semidirect.inr _ _ _ _ (b.dualBasis i) := by
  have hT : T = dualTensorHom R V A (∑ i : ι, b.dualBasis i ⊗ₜ[R] T (b i)) := by
    ext m
    simp only [map_sum, LinearMap.sum_apply, dualTensorHom_apply]
    conv_lhs => rw [← sum_dualBasis_smul_basis b m]
    simp only [map_sum, map_smul]
  conv_lhs => rw [hT]
  rw [map_sum, map_sum]
  simp only [semidirectOOpTensor_dualTensorHom]

/-- The antisymmetrized tensor `semidirectOOpTensor ... T - τ (semidirectOOpTensor ... T)` is
skew-symmetric (`r + τ r = 0`). -/
theorem semidirectOOpTensor_sub_comm_skewSymm [Module.Free R V] [Module.Finite R V]
    (lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    (semidirectOOpTensor lSucc rSucc lPrec rPrec T -
        TensorProduct.comm R _ _ (semidirectOOpTensor lSucc rSucc lPrec rPrec T)) +
      TensorProduct.comm R _ _
        (semidirectOOpTensor lSucc rSucc lPrec rPrec T -
          TensorProduct.comm R _ _ (semidirectOOpTensor lSucc rSucc lPrec rPrec T)) = 0 := by
  simp only [map_sub, TensorProduct.comm_comm]; abel

private lemma sum_dualMap_dualBasis_tmul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R V) {W : Type*} [AddCommGroup W] [Module R W]
    (f : Module.End R V) (B : Module.Dual R V →ₗ[R] V →ₗ[R] W) :
    ∑ i : ι, B (f.dualMap (b.dualBasis i)) (b i) = ∑ k : ι, B (b.dualBasis k) (f (b k)) := by
  have hdual : ∀ i : ι,
      f.dualMap (b.dualBasis i) = ∑ k : ι, b.dualBasis i (f (b k)) • b.dualBasis k := by
    intro i; ext m
    simp only [LinearMap.dualMap_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
    conv_lhs => rw [← sum_dualBasis_smul_basis b m]
    simp only [map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  calc
    ∑ i : ι, B (f.dualMap (b.dualBasis i)) (b i)
      = ∑ i : ι, ∑ k : ι, b.dualBasis i (f (b k)) • B (b.dualBasis k) (b i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hdual i, map_sum, LinearMap.sum_apply]
          exact Finset.sum_congr rfl fun k _ ↦ by simp
    _ = ∑ k : ι, ∑ i : ι, B (b.dualBasis k) (b.dualBasis i (f (b k)) • b i) := by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by simp
    _ = ∑ k : ι, B (b.dualBasis k) (∑ i : ι, b.dualBasis i (f (b k)) • b i) :=
          Finset.sum_congr rfl fun k _ ↦ (map_sum (B (b.dualBasis k)) _ _).symm
    _ = ∑ k : ι, B (b.dualBasis k) (f (b k)) :=
          Finset.sum_congr rfl fun k _ ↦ by rw [sum_dualBasis_smul_basis]

private lemma bilin_sum_sum {α β γ : Type*} [AddCommMonoid α] [AddCommMonoid β]
    [AddCommMonoid γ] [Module R α] [Module R β] [Module R γ] (B : α →ₗ[R] β →ₗ[R] γ)
    {κ : Type*} [Fintype κ] (u : κ → α) (v : κ → β) :
    B (∑ i : κ, u i) (∑ j : κ, v j) = ∑ i : κ, ∑ j : κ, B (u i) (v j) := by
  rw [map_sum (B (∑ i, u i))]; simp_rw [map_sum, LinearMap.sum_apply]; exact Finset.sum_comm

private lemma semidirect_leg12Dot13_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R V) {lSucc rPrec : A →ₗ[R] Module.End R V}
    {dlSucc drSucc dlPrec drPrec : A →ₗ[R] Module.End R (Module.Dual R V)}
    [Fact (IsRepresentation dlSucc drSucc dlPrec drPrec)]
    (hdot1 : dlSucc + dlPrec = -dualAction rPrec) (hdot2 : drSucc + drPrec = -dualAction lSucc)
    (T : V →ₗ[R] A) :
    let inlA := Semidirect.inl dlSucc drSucc dlPrec drPrec
    let inrV := Semidirect.inr dlSucc drSucc dlPrec drPrec
    let p := ∑ i : ι, inlA (T (b i)) ⊗ₜ[R] inrV (b.dualBasis i)
    let q := ∑ i : ι, inrV (b.dualBasis i) ⊗ₜ[R] inlA (T (b i))
    leg12Dot13 (p - q) (p - q) =
      (∑ i : ι, ∑ j : ι, inlA (AntiDendriformRing.dot (T (b i)) (T (b j))) ⊗ₜ[R]
        (inrV (b.dualBasis i) ⊗ₜ[R] inrV (b.dualBasis j))) +
      (∑ i : ι, ∑ j : ι, inrV (b.dualBasis i) ⊗ₜ[R]
        (inrV (b.dualBasis j) ⊗ₜ[R] inlA (T (rPrec (T (b j)) (b i))))) +
      (∑ i : ι, ∑ j : ι, inrV (b.dualBasis i) ⊗ₜ[R]
        (inlA (T (lSucc (T (b j)) (b i))) ⊗ₜ[R] inrV (b.dualBasis j))) := by
  intro inlA inrV p q
  have h1 : ∀ x ξ, AntiDendriformRing.dot (inlA x) (inrV ξ) = -inrV ((rPrec x).dualMap ξ) := by
    intro x ξ; rw [AntiDendriformRing.dot_def, Semidirect.inl_succ_inr, Semidirect.inl_prec_inr,
      ← map_add, show dlSucc x ξ + dlPrec x ξ = -((rPrec x).dualMap ξ) by
        have := congrArg (fun f ↦ f x ξ) hdot1; simpa [dualAction_eq_dualMap] using this, map_neg]
  have h2 : ∀ x ξ, AntiDendriformRing.dot (inrV ξ) (inlA x) = -inrV ((lSucc x).dualMap ξ) := by
    intro x ξ; rw [AntiDendriformRing.dot_def, Semidirect.inr_succ_inl, Semidirect.inr_prec_inl,
      ← map_add, show drSucc x ξ + drPrec x ξ = -((lSucc x).dualMap ξ) by
        have := congrArg (fun f ↦ f x ξ) hdot2; simpa [dualAction_eq_dualMap] using this, map_neg]
  simp only [map_sub, LinearMap.sub_apply]
  have hpp : leg12Dot13 p p = ∑ i : ι, ∑ j : ι,
      inlA (AntiDendriformRing.dot (T (b i)) (T (b j))) ⊗ₜ[R]
        (inrV (b.dualBasis i) ⊗ₜ[R] inrV (b.dualBasis j)) := by
    dsimp only [p]; rw [bilin_sum_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [leg12Dot13_tmul, Semidirect.inl_isAntiDendriformHom.map_dot]
  have hpq : -leg12Dot13 p q = ∑ i : ι, ∑ j : ι,
      inrV (b.dualBasis i) ⊗ₜ[R]
        (inrV (b.dualBasis j) ⊗ₜ[R] inlA (T (rPrec (T (b j)) (b i)))) := by
    have hsub : -leg12Dot13 p q = ∑ i : ι, ∑ j : ι,
        inrV ((rPrec (T (b i))).dualMap (b.dualBasis j)) ⊗ₜ[R]
          (inrV (b.dualBasis i) ⊗ₜ[R] inlA (T (b j))) := by
      dsimp only [p, q]; rw [bilin_sum_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [leg12Dot13_tmul, h1, TensorProduct.neg_tmul, neg_neg]
    rw [hsub]
    have hinner : ∀ i : ι, (∑ j : ι, inrV ((rPrec (T (b i))).dualMap (b.dualBasis j)) ⊗ₜ[R]
          (inrV (b.dualBasis i) ⊗ₜ[R] inlA (T (b j)))) = ∑ j : ι, inrV (b.dualBasis j) ⊗ₜ[R]
          (inrV (b.dualBasis i) ⊗ₜ[R] inlA (T (rPrec (T (b i)) (b j)))) := fun i ↦
      sum_dualMap_dualBasis_tmul b (rPrec (T (b i)))
        (LinearMap.mk₂ R (fun ξ v ↦ inrV ξ ⊗ₜ[R] (inrV (b.dualBasis i) ⊗ₜ[R] inlA (T v)))
          (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
          (fun _ _ _ ↦ by rw [map_smul, ← TensorProduct.smul_tmul'])
          (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
          (fun _ _ _ ↦ by rw [map_smul, map_smul, TensorProduct.tmul_smul,
            TensorProduct.tmul_smul]))
    simp_rw [hinner]; exact Finset.sum_comm
  have hqp : -leg12Dot13 q p = ∑ i : ι, ∑ j : ι,
      inrV (b.dualBasis i) ⊗ₜ[R]
        (inlA (T (lSucc (T (b j)) (b i))) ⊗ₜ[R] inrV (b.dualBasis j)) := by
    have hsub : -leg12Dot13 q p = ∑ j : ι, ∑ i : ι,
        inrV ((lSucc (T (b j))).dualMap (b.dualBasis i)) ⊗ₜ[R]
          (inlA (T (b i)) ⊗ₜ[R] inrV (b.dualBasis j)) := by
      dsimp only [p, q]; rw [bilin_sum_sum, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [leg12Dot13_tmul, h2, TensorProduct.neg_tmul, neg_neg]
    rw [hsub]
    have hinner : ∀ j : ι, (∑ i : ι, inrV ((lSucc (T (b j))).dualMap (b.dualBasis i)) ⊗ₜ[R]
          (inlA (T (b i)) ⊗ₜ[R] inrV (b.dualBasis j))) = ∑ i : ι, inrV (b.dualBasis i) ⊗ₜ[R]
          (inlA (T (lSucc (T (b j)) (b i))) ⊗ₜ[R] inrV (b.dualBasis j)) := fun j ↦
      sum_dualMap_dualBasis_tmul b (lSucc (T (b j)))
        (LinearMap.mk₂ R (fun ξ v ↦ inrV ξ ⊗ₜ[R] (inlA (T v) ⊗ₜ[R] inrV (b.dualBasis j)))
          (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
          (fun _ _ _ ↦ by rw [map_smul, ← TensorProduct.smul_tmul'])
          (fun _ _ _ ↦ by simp [TensorProduct.tmul_add, TensorProduct.add_tmul])
          (fun _ _ _ ↦ by rw [map_smul, map_smul, ← TensorProduct.smul_tmul',
            TensorProduct.tmul_smul]))
    simp_rw [hinner]; exact Finset.sum_comm
  have hqq : leg12Dot13 q q = 0 := by
    dsimp only [q]; rw [bilin_sum_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [inlA, inrV]; simp [leg12Dot13_tmul, AntiDendriformRing.dot_def]
  rw [hqq, sub_zero, show leg12Dot13 p p - leg12Dot13 q p - leg12Dot13 p q =
    leg12Dot13 p p + -leg12Dot13 p q + -leg12Dot13 q p from by abel, hpp, hpq, hqp]

private lemma semidirect_leg23Succ12_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R V) {rSucc lPrec rPrec : A →ₗ[R] Module.End R V}
    {dlSucc drSucc dlPrec drPrec : A →ₗ[R] Module.End R (Module.Dual R V)}
    [Fact (IsRepresentation dlSucc drSucc dlPrec drPrec)]
    (h1 : dlSucc = -(dualAction rPrec + dualAction rSucc)) (h2 : drSucc = dualAction lPrec)
    (T : V →ₗ[R] A) :
    let inlA := Semidirect.inl dlSucc drSucc dlPrec drPrec
    let inrV := Semidirect.inr dlSucc drSucc dlPrec drPrec
    let p := ∑ i : ι, inlA (T (b i)) ⊗ₜ[R] inrV (b.dualBasis i)
    let q := ∑ i : ι, inrV (b.dualBasis i) ⊗ₜ[R] inlA (T (b i))
    leg23Succ12 (p - q) (p - q) =
      (-∑ i : ι, ∑ j : ι, inlA (T ((rPrec + rSucc) (T (b j)) (b i))) ⊗ₜ[R]
        (inrV (b.dualBasis i) ⊗ₜ[R] inrV (b.dualBasis j))) -
      (∑ i : ι, ∑ j : ι, inrV (b.dualBasis i) ⊗ₜ[R]
        (inlA (AntiDendriformRing.succ (T (b j)) (T (b i))) ⊗ₜ[R] inrV (b.dualBasis j))) +
      (∑ i : ι, ∑ j : ι, inrV (b.dualBasis i) ⊗ₜ[R]
        (inrV (b.dualBasis j) ⊗ₜ[R] inlA (T (lPrec (T (b i)) (b j))))) := by
  intro inlA inrV p q
  have hs1 : ∀ x ξ, AntiDendriformRing.succ (inlA x) (inrV ξ) =
      -inrV ((rPrec x + rSucc x).dualMap ξ) := fun x ξ ↦ by
    rw [Semidirect.inl_succ_inr, ← map_neg]
    exact congrArg (Semidirect.inr dlSucc drSucc dlPrec drPrec)
      (by rw [h1]; ext v; simp [dualAction_apply])
  have hs2 : ∀ x ξ, AntiDendriformRing.succ (inrV ξ) (inlA x) = inrV ((lPrec x).dualMap ξ) :=
    fun x ξ ↦ by rw [Semidirect.inr_succ_inl]; exact congrArg _ (by rw [h2]; rfl)
  simp only [map_sub, LinearMap.sub_apply]
  have hpp : leg23Succ12 p p =
      -∑ i : ι, ∑ j : ι, inlA (T ((rPrec + rSucc) (T (b j)) (b i))) ⊗ₜ[R]
        (inrV (b.dualBasis i) ⊗ₜ[R] inrV (b.dualBasis j)) := by
    have hsub : leg23Succ12 p p = -∑ i : ι, ∑ j : ι, inlA (T (b j)) ⊗ₜ[R]
          (inrV ((rPrec (T (b i)) + rSucc (T (b i))).dualMap (b.dualBasis j)) ⊗ₜ[R]
            inrV (b.dualBasis i)) := by
      dsimp only [p]; rw [bilin_sum_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [leg23Succ12_tmul, hs1, TensorProduct.neg_tmul, TensorProduct.tmul_neg]
    rw [hsub]; congr 1
    have hinner : ∀ i : ι, (∑ j : ι, inlA (T (b j)) ⊗ₜ[R]
          (inrV ((rPrec (T (b i)) + rSucc (T (b i))).dualMap (b.dualBasis j)) ⊗ₜ[R]
            inrV (b.dualBasis i))) =
        ∑ j : ι, inlA (T ((rPrec + rSucc) (T (b i)) (b j))) ⊗ₜ[R]
          (inrV (b.dualBasis j) ⊗ₜ[R] inrV (b.dualBasis i)) := fun i ↦
      (sum_dualMap_dualBasis_tmul b (rPrec (T (b i)) + rSucc (T (b i)))
        (LinearMap.mk₂ R (fun ξ v ↦ inlA (T v) ⊗ₜ[R] (inrV ξ ⊗ₜ[R] inrV (b.dualBasis i)))
          (fun _ _ _ ↦ by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
          (fun _ _ _ ↦ by rw [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul])
          (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
          (fun _ _ _ ↦ by rw [map_smul, map_smul, ← TensorProduct.smul_tmul']))).trans rfl
    simp_rw [hinner]; exact Finset.sum_comm
  have hpq : leg23Succ12 p q =
      ∑ i : ι, ∑ j : ι, inrV (b.dualBasis i) ⊗ₜ[R]
        (inlA (AntiDendriformRing.succ (T (b j)) (T (b i))) ⊗ₜ[R] inrV (b.dualBasis j)) := by
    dsimp only [p, q]; rw [bilin_sum_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [leg23Succ12_tmul, Semidirect.inl_isAntiDendriformHom.map_succ]
  have hqp : leg23Succ12 q p = 0 := by
    dsimp only [p, q]; rw [bilin_sum_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [inlA, inrV]; simp [leg23Succ12_tmul]
  have hqq : leg23Succ12 q q =
      ∑ i : ι, ∑ j : ι, inrV (b.dualBasis i) ⊗ₜ[R]
        (inrV (b.dualBasis j) ⊗ₜ[R] inlA (T (lPrec (T (b i)) (b j)))) := by
    have hsub : leg23Succ12 q q = ∑ j : ι, ∑ i : ι, inrV (b.dualBasis j) ⊗ₜ[R]
          (inrV ((lPrec (T (b j))).dualMap (b.dualBasis i)) ⊗ₜ[R] inlA (T (b i))) := by
      dsimp only [q]; rw [bilin_sum_sum, Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      rw [leg23Succ12_tmul, hs2]
    rw [hsub]
    refine Finset.sum_congr rfl fun i _ ↦ sum_dualMap_dualBasis_tmul b (lPrec (T (b i)))
      (LinearMap.mk₂ R (fun ξ v ↦ inrV (b.dualBasis i) ⊗ₜ[R] (inrV ξ ⊗ₜ[R] inlA (T v)))
        (fun _ _ _ ↦ by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
        (fun _ _ _ ↦ by rw [map_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul])
        (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
        (fun _ _ _ ↦ by rw [map_smul, map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul]))
  rw [hpp, hpq, hqp, hqq]; abel

private lemma semidirect_neg_leg13Prec23_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R V) {lSucc rSucc lPrec : A →ₗ[R] Module.End R V}
    {dlSucc drSucc dlPrec drPrec : A →ₗ[R] Module.End R (Module.Dual R V)}
    [Fact (IsRepresentation dlSucc drSucc dlPrec drPrec)]
    (h1 : dlPrec = dualAction rSucc) (h2 : drPrec = -(dualAction lPrec + dualAction lSucc))
    (T : V →ₗ[R] A) :
    let inlA := Semidirect.inl dlSucc drSucc dlPrec drPrec
    let inrV := Semidirect.inr dlSucc drSucc dlPrec drPrec
    let p := ∑ i : ι, inlA (T (b i)) ⊗ₜ[R] inrV (b.dualBasis i)
    let q := ∑ i : ι, inrV (b.dualBasis i) ⊗ₜ[R] inlA (T (b i));
    -(leg13Prec23 (p - q) (p - q)) =
      (-∑ i : ι, ∑ j : ι, inlA (T ((lPrec + lSucc) (T (b i)) (b j))) ⊗ₜ[R]
        (inrV (b.dualBasis i) ⊗ₜ[R] inrV (b.dualBasis j))) +
      (∑ i : ι, ∑ j : ι, inrV (b.dualBasis i) ⊗ₜ[R]
        (inlA (T (rSucc (T (b i)) (b j))) ⊗ₜ[R] inrV (b.dualBasis j))) -
      (∑ i : ι, ∑ j : ι, inrV (b.dualBasis i) ⊗ₜ[R]
        (inrV (b.dualBasis j) ⊗ₜ[R] inlA (AntiDendriformRing.prec (T (b i)) (T (b j))))) := by
  intro inlA inrV p q
  have hp1 : ∀ x ξ, AntiDendriformRing.prec (inlA x) (inrV ξ) = inrV ((rSucc x).dualMap ξ) :=
    fun x ξ ↦ by rw [Semidirect.inl_prec_inr]; exact congrArg _ (by rw [h1]; rfl)
  have hp2 : ∀ x ξ, AntiDendriformRing.prec (inrV ξ) (inlA x) =
      -inrV ((lPrec x + lSucc x).dualMap ξ) := fun x ξ ↦ by
    rw [Semidirect.inr_prec_inl, ← map_neg]
    exact congrArg (Semidirect.inr dlSucc drSucc dlPrec drPrec)
      (by rw [h2]; ext v; simp [dualAction_apply])
  simp only [map_sub, LinearMap.sub_apply]
  have hpp : leg13Prec23 p p = 0 := by
    dsimp only [p]; rw [bilin_sum_sum]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
    dsimp only [inlA, inrV]; simp [leg13Prec23_tmul]
  have hpq : leg13Prec23 p q =
      -∑ i : ι, ∑ j : ι, inlA (T ((lPrec + lSucc) (T (b i)) (b j))) ⊗ₜ[R]
        (inrV (b.dualBasis i) ⊗ₜ[R] inrV (b.dualBasis j)) := by
    have hsub : leg13Prec23 p q = -∑ i : ι, ∑ j : ι, inlA (T (b j)) ⊗ₜ[R]
          (inrV (b.dualBasis i) ⊗ₜ[R]
            inrV ((lPrec (T (b i)) + lSucc (T (b i))).dualMap (b.dualBasis j))) := by
      dsimp only [p, q]; rw [bilin_sum_sum, Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [leg13Prec23_tmul, hp2, TensorProduct.tmul_neg, TensorProduct.tmul_neg]
    rw [hsub]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (sum_dualMap_dualBasis_tmul b (lPrec (T (b i)) + lSucc (T (b i)))
      (LinearMap.mk₂ R (fun ξ v ↦ inlA (T v) ⊗ₜ[R] (inrV (b.dualBasis i) ⊗ₜ[R] inrV ξ))
        (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
        (fun _ _ _ ↦ by rw [map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul])
        (fun _ _ _ ↦ by simp [TensorProduct.add_tmul])
        (fun _ _ _ ↦ by rw [map_smul, map_smul, ← TensorProduct.smul_tmul']))).trans rfl
  have hqp : leg13Prec23 q p =
      ∑ i : ι, ∑ j : ι, inrV (b.dualBasis i) ⊗ₜ[R]
        (inlA (T (rSucc (T (b i)) (b j))) ⊗ₜ[R] inrV (b.dualBasis j)) := by
    have hsub : leg13Prec23 q p = ∑ i : ι, ∑ j : ι, inrV (b.dualBasis i) ⊗ₜ[R]
          (inlA (T (b j)) ⊗ₜ[R] inrV ((rSucc (T (b i))).dualMap (b.dualBasis j))) := by
      dsimp only [p, q]; rw [bilin_sum_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [leg13Prec23_tmul, hp1]
    rw [hsub]
    refine Finset.sum_congr rfl fun i _ ↦ sum_dualMap_dualBasis_tmul b (rSucc (T (b i)))
      (LinearMap.mk₂ R (fun ξ v ↦ inrV (b.dualBasis i) ⊗ₜ[R] (inlA (T v) ⊗ₜ[R] inrV ξ))
        (fun _ _ _ ↦ by simp [TensorProduct.tmul_add])
        (fun _ _ _ ↦ by rw [map_smul, TensorProduct.tmul_smul, TensorProduct.tmul_smul])
        (fun _ _ _ ↦ by simp [TensorProduct.add_tmul, TensorProduct.tmul_add])
        (fun _ _ _ ↦ by rw [map_smul, map_smul, ← TensorProduct.smul_tmul',
          TensorProduct.tmul_smul]))
  have hqq : leg13Prec23 q q =
      ∑ i : ι, ∑ j : ι, inrV (b.dualBasis i) ⊗ₜ[R]
        (inrV (b.dualBasis j) ⊗ₜ[R] inlA (AntiDendriformRing.prec (T (b i)) (T (b j)))) := by
    dsimp only [q]; rw [bilin_sum_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [leg13Prec23_tmul, Semidirect.inl_isAntiDendriformHom.map_prec]
  rw [hpp, hpq, hqp, hqq]; abel

private lemma adYBETensor_semidirect_gen {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R V) {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V}
    {dlSucc drSucc dlPrec drPrec : A →ₗ[R] Module.End R (Module.Dual R V)}
    [Fact (IsRepresentation dlSucc drSucc dlPrec drPrec)]
    (h1 : dlSucc = -(dualAction rPrec + dualAction rSucc)) (h2 : drSucc = dualAction lPrec)
    (h3 : dlPrec = dualAction rSucc) (h4 : drPrec = -(dualAction lPrec + dualAction lSucc))
    (T : V →ₗ[R] A) :
    let inlA := Semidirect.inl dlSucc drSucc dlPrec drPrec
    let inrV := Semidirect.inr dlSucc drSucc dlPrec drPrec
    let p := ∑ i : ι, inlA (T (b i)) ⊗ₜ[R] inrV (b.dualBasis i)
    let q := ∑ i : ι, inrV (b.dualBasis i) ⊗ₜ[R] inlA (T (b i))
    adYBETensor (p - q) =
      (∑ i : ι, ∑ j : ι,
        inlA (AntiDendriformRing.dot (T (b i)) (T (b j)) -
            T ((lPrec + lSucc) (T (b i)) (b j) + (rPrec + rSucc) (T (b j)) (b i))) ⊗ₜ[R]
          (inrV (b.dualBasis i) ⊗ₜ[R] inrV (b.dualBasis j))) +
      (∑ i : ι, ∑ j : ι,
        inrV (b.dualBasis i) ⊗ₜ[R]
          (inlA (T (lSucc (T (b j)) (b i) + rSucc (T (b i)) (b j)) -
              AntiDendriformRing.succ (T (b j)) (T (b i))) ⊗ₜ[R]
            inrV (b.dualBasis j))) +
      (∑ i : ι, ∑ j : ι,
        inrV (b.dualBasis i) ⊗ₜ[R]
          (inrV (b.dualBasis j) ⊗ₜ[R]
            inlA (T (lPrec (T (b i)) (b j) + rPrec (T (b j)) (b i)) -
              AntiDendriformRing.prec (T (b i)) (T (b j))))) := by
  intro inlA inrV p q
  have hdot1 : dlSucc + dlPrec = -dualAction rPrec := by rw [h1, h3]; abel
  have hdot2 : drSucc + drPrec = -dualAction lSucc := by rw [h2, h4]; abel
  rw [adYBETensor_def, show leg12Dot13 (p - q) (p - q) + leg23Succ12 (p - q) (p - q) -
      leg13Prec23 (p - q) (p - q) = leg12Dot13 (p - q) (p - q) + leg23Succ12 (p - q) (p - q) +
      (-(leg13Prec23 (p - q) (p - q))) from sub_eq_add_neg _ _,
    semidirect_leg12Dot13_gen b hdot1 hdot2 T,
    semidirect_leg23Succ12_gen b h1 h2 T,
    semidirect_neg_leg13Prec23_gen b h3 h4 T]
  have hb1 : ∀ i j : ι,
      inlA (AntiDendriformRing.dot (T (b i)) (T (b j))) ⊗ₜ[R]
          (inrV (b.dualBasis i) ⊗ₜ[R] inrV (b.dualBasis j)) +
        -(inlA (T ((rPrec + rSucc) (T (b j)) (b i))) ⊗ₜ[R]
          (inrV (b.dualBasis i) ⊗ₜ[R] inrV (b.dualBasis j))) +
        -(inlA (T ((lPrec + lSucc) (T (b i)) (b j))) ⊗ₜ[R]
          (inrV (b.dualBasis i) ⊗ₜ[R] inrV (b.dualBasis j))) =
      inlA (AntiDendriformRing.dot (T (b i)) (T (b j)) -
          T ((lPrec + lSucc) (T (b i)) (b j) + (rPrec + rSucc) (T (b j)) (b i))) ⊗ₜ[R]
        (inrV (b.dualBasis i) ⊗ₜ[R] inrV (b.dualBasis j)) := fun i j ↦ by
    simp only [map_sub, map_add, TensorProduct.sub_tmul, TensorProduct.add_tmul]; abel
  have hb2 : ∀ i j : ι,
      inrV (b.dualBasis i) ⊗ₜ[R] (inlA (T (lSucc (T (b j)) (b i))) ⊗ₜ[R] inrV (b.dualBasis j)) +
        -(inrV (b.dualBasis i) ⊗ₜ[R]
          (inlA (AntiDendriformRing.succ (T (b j)) (T (b i))) ⊗ₜ[R] inrV (b.dualBasis j))) +
        inrV (b.dualBasis i) ⊗ₜ[R] (inlA (T (rSucc (T (b i)) (b j))) ⊗ₜ[R] inrV (b.dualBasis j)) =
      inrV (b.dualBasis i) ⊗ₜ[R]
        (inlA (T (lSucc (T (b j)) (b i) + rSucc (T (b i)) (b j)) -
            AntiDendriformRing.succ (T (b j)) (T (b i))) ⊗ₜ[R]
          inrV (b.dualBasis j)) := fun i j ↦ by
    simp only [map_sub, map_add, TensorProduct.sub_tmul, TensorProduct.add_tmul,
      TensorProduct.tmul_sub, TensorProduct.tmul_add]; abel
  have hb3 : ∀ i j : ι,
      inrV (b.dualBasis i) ⊗ₜ[R] (inrV (b.dualBasis j) ⊗ₜ[R] inlA (T (rPrec (T (b j)) (b i)))) +
        inrV (b.dualBasis i) ⊗ₜ[R] (inrV (b.dualBasis j) ⊗ₜ[R] inlA (T (lPrec (T (b i)) (b j)))) +
        -(inrV (b.dualBasis i) ⊗ₜ[R]
          (inrV (b.dualBasis j) ⊗ₜ[R] inlA (AntiDendriformRing.prec (T (b i)) (T (b j))))) =
      inrV (b.dualBasis i) ⊗ₜ[R]
        (inrV (b.dualBasis j) ⊗ₜ[R]
          inlA (T (lPrec (T (b i)) (b j) + rPrec (T (b j)) (b i)) -
            AntiDendriformRing.prec (T (b i)) (T (b j)))) := fun i j ↦ by
    simp only [map_sub, map_add, TensorProduct.tmul_sub, TensorProduct.tmul_add]; abel
  simp_rw [← hb1, ← hb2, ← hb3, Finset.sum_add_distrib, Finset.sum_neg_distrib]; abel

/-- Explicit basis expansion of `adYBETensor (r_T)` in `(A ⋉ V*) ⊗[R] ((A ⋉ V*) ⊗[R] (A ⋉ V*))`
into the three direct-sum blocks `A ⊗ V* ⊗ V*`, `V* ⊗ A ⊗ V*`, and `V* ⊗ V* ⊗ A`. -/
theorem adYBETensor_semidirectOOpTensor_sub_comm_eq [Module.Free R V] [Module.Finite R V]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι R V)
    {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V}
    [Fact (IsRepresentation lSucc rSucc lPrec rPrec)] (T : V →ₗ[R] A) :
    let inlA := Semidirect.inl (-(dualAction rPrec + dualAction rSucc)) (dualAction lPrec)
      (dualAction rSucc) (-(dualAction lPrec + dualAction lSucc))
    let inrV := Semidirect.inr (-(dualAction rPrec + dualAction rSucc)) (dualAction lPrec)
      (dualAction rSucc) (-(dualAction lPrec + dualAction lSucc))
    adYBETensor
        (semidirectOOpTensor lSucc rSucc lPrec rPrec T -
          TensorProduct.comm R _ _ (semidirectOOpTensor lSucc rSucc lPrec rPrec T)) =
      (∑ i : ι, ∑ j : ι,
        inlA (AntiDendriformRing.dot (T (b i)) (T (b j)) -
            T ((lPrec + lSucc) (T (b i)) (b j) + (rPrec + rSucc) (T (b j)) (b i))) ⊗ₜ[R]
          (inrV (b.dualBasis i) ⊗ₜ[R] inrV (b.dualBasis j))) +
      (∑ i : ι, ∑ j : ι,
        inrV (b.dualBasis i) ⊗ₜ[R]
          (inlA (T (lSucc (T (b j)) (b i) + rSucc (T (b i)) (b j)) -
              AntiDendriformRing.succ (T (b j)) (T (b i))) ⊗ₜ[R]
            inrV (b.dualBasis j))) +
      (∑ i : ι, ∑ j : ι,
        inrV (b.dualBasis i) ⊗ₜ[R]
          (inrV (b.dualBasis j) ⊗ₜ[R]
            inlA (T (lPrec (T (b i)) (b j) + rPrec (T (b j)) (b i)) -
              AntiDendriformRing.prec (T (b i)) (T (b j))))) := by
  intro inlA inrV
  have hp := semidirectOOpTensor_eq_sum_basis b lSucc rSucc lPrec rPrec T
  have hq : TensorProduct.comm R _ _ (semidirectOOpTensor lSucc rSucc lPrec rPrec T) =
      ∑ i : ι, inrV (b.dualBasis i) ⊗ₜ[R] inlA (T (b i)) := by
    rw [hp, map_sum]; simp only [TensorProduct.comm_tmul]; rfl
  rw [hq, hp]
  exact adYBETensor_semidirect_gen b rfl rfl rfl rfl T

private def semidirectTripleProjSlot2
    (dlSucc drSucc dlPrec drPrec : A →ₗ[R] Module.End R (Module.Dual R V)) (u v : V) :
    Semidirect dlSucc drSucc dlPrec drPrec ⊗[R]
      (Semidirect dlSucc drSucc dlPrec drPrec ⊗[R]
        Semidirect dlSucc drSucc dlPrec drPrec) →ₗ[R] A :=
  TensorProduct.lift
    { toFun := fun x ↦ TensorProduct.lift <|
        LinearMap.mk₂ R (fun y z ↦ (x.snd u * z.snd v) • y.fst)
          (fun _ _ _ ↦ by simp [smul_add]) (fun _ _ _ ↦ by simp; module)
          (fun _ _ _ ↦ by simp [mul_add, add_smul]) (fun _ _ _ ↦ by simp; module)
      map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [add_mul, add_smul]
      map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp; module }

private lemma semidirectTripleProjSlot2_tmul
    (dlSucc drSucc dlPrec drPrec : A →ₗ[R] Module.End R (Module.Dual R V)) (u v : V)
    (x y z : Semidirect dlSucc drSucc dlPrec drPrec) :
    semidirectTripleProjSlot2 dlSucc drSucc dlPrec drPrec u v (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
      (x.snd u * z.snd v) • y.fst := rfl

private def semidirectTripleProjSlot3
    (dlSucc drSucc dlPrec drPrec : A →ₗ[R] Module.End R (Module.Dual R V)) (u v : V) :
    Semidirect dlSucc drSucc dlPrec drPrec ⊗[R]
      (Semidirect dlSucc drSucc dlPrec drPrec ⊗[R]
        Semidirect dlSucc drSucc dlPrec drPrec) →ₗ[R] A :=
  TensorProduct.lift
    { toFun := fun x ↦ TensorProduct.lift <|
        LinearMap.mk₂ R (fun y z ↦ (x.snd u * y.snd v) • z.fst)
          (fun _ _ _ ↦ by simp [mul_add, add_smul]) (fun _ _ _ ↦ by simp; module)
          (fun _ _ _ ↦ by simp [smul_add]) (fun _ _ _ ↦ by simp; module)
      map_add' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp [add_mul, add_smul]
      map_smul' := fun _ _ ↦ TensorProduct.ext' fun _ _ ↦ by simp; module }

private lemma semidirectTripleProjSlot3_tmul
    (dlSucc drSucc dlPrec drPrec : A →ₗ[R] Module.End R (Module.Dual R V)) (u v : V)
    (x y z : Semidirect dlSucc drSucc dlPrec drPrec) :
    semidirectTripleProjSlot3 dlSucc drSucc dlPrec drPrec u v (x ⊗ₜ[R] (y ⊗ₜ[R] z)) =
      (x.snd u * y.snd v) • z.fst := rfl

private lemma sum_dualBasis_smul_bilin {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Module.Basis ι R V) (F : V →ₗ[R] V →ₗ[R] A) (u v : V) :
    ∑ i : ι, ∑ j : ι, (b.dualBasis i u * b.dualBasis j v) • F (b i) (b j) = F u v := by
  calc
    ∑ i : ι, ∑ j : ι, (b.dualBasis i u * b.dualBasis j v) • F (b i) (b j)
      = ∑ i : ι, ∑ j : ι, F (b.dualBasis i u • b i) (b.dualBasis j v • b j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [map_smul, LinearMap.smul_apply, smul_smul, mul_comm]
    _ = ∑ i : ι, F (b.dualBasis i u • b i) (∑ j : ι, b.dualBasis j v • b j) :=
          Finset.sum_congr rfl fun i _ ↦ (map_sum (F (b.dualBasis i u • b i)) _ _).symm
    _ = F (∑ i : ι, b.dualBasis i u • b i) (∑ j : ι, b.dualBasis j v • b j) := by
          rw [← LinearMap.sum_apply, ← map_sum]
    _ = F u v := by rw [sum_dualBasis_smul_basis, sum_dualBasis_smul_basis]

/-- **Semi-direct product AD-YBE / O-operator equivalence**: for a representation
`(lSucc, rSucc, lPrec, rPrec)` of `A` on a finite free `R`-module `V` and any `T : V →ₗ[R] A`,
the skew-symmetric tensor `r_T = T - τ(T)` in `(A ⋉ V*) ⊗[R] (A ⋉ V*)` solves the AD-YBE if and
only if `T` is an anti-dendriform O-operator associated to `(lSucc, rSucc, lPrec, rPrec)`. -/
theorem isADYBESolution_semidirectOOpTensor_sub_comm_iff [Module.Free R V] [Module.Finite R V]
    {lSucc rSucc lPrec rPrec : A →ₗ[R] Module.End R V}
    [Fact (IsRepresentation lSucc rSucc lPrec rPrec)] (T : V →ₗ[R] A) :
    IsADYBESolution
        (semidirectOOpTensor lSucc rSucc lPrec rPrec T -
          TensorProduct.comm R _ _ (semidirectOOpTensor lSucc rSucc lPrec rPrec T)) ↔
      IsOOperator lSucc rSucc lPrec rPrec T := by
  classical
  let b := Module.Free.chooseBasis R V
  rw [isADYBESolution_iff, adYBETensor_semidirectOOpTensor_sub_comm_eq b]
  constructor
  · intro h0
    rw [isOOperator_iff]
    refine ⟨fun v u ↦ ?_, fun u v ↦ ?_⟩
    · have hp := congrArg (semidirectTripleProjSlot2 _ _ _ _ u v) h0
      rw [map_add, map_add] at hp
      simp only [map_sum, map_zero, semidirectTripleProjSlot2_tmul, Semidirect.inl_fst,
        Semidirect.inl_snd, Semidirect.inr_fst, Semidirect.inr_snd, smul_zero,
        Finset.sum_const_zero, add_zero, zero_add] at hp
      let F : V →ₗ[R] V →ₗ[R] A :=
        LinearMap.mk₂ R
          (fun x y ↦ T (lSucc (T x) y + rSucc (T y) x) - AntiDendriformRing.succ (T x) (T y))
          (fun _ _ _ ↦ by simp [map_add, AntiDendriformRing.add_succ]; abel)
          (fun _ _ _ ↦ by simp [map_smul, smul_succ]; module)
          (fun _ _ _ ↦ by simp [map_add, AntiDendriformRing.succ_add]; abel)
          (fun _ _ _ ↦ by simp [map_smul, succ_smul]; module)
      have hsum : F v u = 0 := by
        rw [← sum_dualBasis_smul_bilin b F v u, Finset.sum_comm]
        simpa only [mul_comm (b.dualBasis _ v), F, LinearMap.mk₂_apply] using hp
      exact (sub_eq_zero.mp hsum).symm
    · have hp := congrArg (semidirectTripleProjSlot3 _ _ _ _ u v) h0
      rw [map_add, map_add] at hp
      simp only [map_sum, map_zero, semidirectTripleProjSlot3_tmul, Semidirect.inl_fst,
        Semidirect.inl_snd, Semidirect.inr_fst, Semidirect.inr_snd, smul_zero,
        Finset.sum_const_zero, add_zero, zero_add] at hp
      let G : V →ₗ[R] V →ₗ[R] A :=
        LinearMap.mk₂ R
          (fun x y ↦ T (lPrec (T x) y + rPrec (T y) x) - AntiDendriformRing.prec (T x) (T y))
          (fun _ _ _ ↦ by simp [map_add, AntiDendriformRing.add_prec]; abel)
          (fun _ _ _ ↦ by simp [map_smul, smul_prec]; module)
          (fun _ _ _ ↦ by simp [map_add, AntiDendriformRing.prec_add]; abel)
          (fun _ _ _ ↦ by simp [map_smul, prec_smul]; module)
      have hsum : G u v = 0 := by rw [← sum_dualBasis_smul_bilin b G u v]; exact hp
      exact (sub_eq_zero.mp hsum).symm
  · intro hT
    have hdot : ∀ i j, AntiDendriformRing.dot (T (b i)) (T (b j)) -
        T ((lPrec + lSucc) (T (b i)) (b j) + (rPrec + rSucc) (T (b j)) (b i)) = 0 := fun i j ↦ by
      rw [hT.dot_apply (b i) (b j), add_comm lPrec lSucc, add_comm rPrec rSucc, sub_self]
    have hsucc : ∀ i j, T (lSucc (T (b j)) (b i) + rSucc (T (b i)) (b j)) -
        AntiDendriformRing.succ (T (b j)) (T (b i)) = 0 := fun i j ↦ by
      rw [← hT.succ_apply (b j) (b i), sub_self]
    have hprec : ∀ i j, T (lPrec (T (b i)) (b j) + rPrec (T (b j)) (b i)) -
        AntiDendriformRing.prec (T (b i)) (T (b j)) = 0 := fun i j ↦ by
      rw [← hT.prec_apply (b i) (b j), sub_self]
    simp_rw [hdot, hsucc, hprec, map_zero, TensorProduct.zero_tmul, TensorProduct.tmul_zero,
      Finset.sum_const_zero, add_zero]

end OOperatorToADYBE

/-! ### 4. Positive and negative examples over `ℚ` -/

section Witnesses

private noncomputable def quadraticNilpotentBasis :
    Module.Basis (Fin 2) ℚ QuadraticNilpotent :=
  (Pi.basisFun ℚ (Fin 2)).map
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def truncatedCubicBasis :
    Module.Basis (Fin 3) ℚ TruncatedCubic :=
  (Pi.basisFun ℚ (Fin 3)).map
    { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private lemma quadraticNilpotent_lAction_isRepresentation :
    IsRepresentation (lSucc ℚ (A := QuadraticNilpotent)) 0
      (lPrec ℚ (A := QuadraticNilpotent)) 0 := by
  have hp : lPrec ℚ (A := QuadraticNilpotent) = 0 := by ext x y i; rfl
  have hll : ∀ x y : QuadraticNilpotent, lSucc ℚ x ∘ₗ lSucc ℚ y = 0 := fun x y ↦ by
    ext z ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => change x 0 * (0 : ℚ) = 0; ring
  have hld : ∀ x y : QuadraticNilpotent, lSucc ℚ (AntiDendriformRing.dot x y) = 0 := fun x y ↦ by
    ext z ⟨i, hi⟩; match i, hi with | 0, _ => rfl | 1, _ => change (0 + 0 : ℚ) * z 0 = 0; ring
  refine ⟨fun x y ↦ ?_, fun _ _ ↦ by simp, fun x y ↦ ?_, fun _ _ ↦ by simp [hp],
    fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
  · simp [hp, hll x y, hld x y]
  · simp [hp]

/-- Positive example for `isADYBESolution_iff_isAssocOOperator`: on `QuadraticNilpotent`,
`r = e₀ ⊗ e₁ - e₁ ⊗ e₀` induces a nonzero associative O-operator `tensorToDualMap r` of
`AntiDendriformTotal QuadraticNilpotent` for the coadjoint bimodule `(-rPrec*, -lSucc*)`. -/
theorem exists_nonzero_tensorToDualMap_isAssocOOperator :
    ∃ (A : Type) (_ : AntiDendriformRing A) (_ : AntiDendriformModule ℚ A) (_ : Nontrivial A)
      (_ : Module.Free ℚ A) (_ : Module.Finite ℚ A) (r : A ⊗[ℚ] A),
      r + TensorProduct.comm ℚ A A r = 0 ∧
      tensorToDualMap r ≠ 0 ∧
      NonUnitalAlgebra.IsAssocOOperator
        (AntiDendriformTotal.liftAction (-dualAction (rPrec ℚ (A := A))))
        (AntiDendriformTotal.liftAction (-dualAction (lSucc ℚ (A := A))))
        ((AntiDendriformTotal.ofTotalLinearEquiv ℚ A).toLinearMap ∘ₗ tensorToDualMap r) := by
  have hf : Module.Free ℚ QuadraticNilpotent := Module.Free.of_basis quadraticNilpotentBasis
  have hfin : Module.Finite ℚ QuadraticNilpotent := Module.Finite.of_basis quadraticNilpotentBasis
  rcases QuadraticNilpotent.isADYBESolution_skew with ⟨-, hskew, had⟩
  refine ⟨QuadraticNilpotent, inferInstance, inferInstance, inferInstance, hf, hfin,
    QuadraticNilpotent.e₀ ⊗ₜ[ℚ] QuadraticNilpotent.e₁ -
      QuadraticNilpotent.e₁ ⊗ₜ[ℚ] QuadraticNilpotent.e₀,
    hskew, fun h0 ↦ ?_, (isADYBESolution_iff_isAssocOOperator hskew).mp had⟩
  have heval := congrArg (fun f : Module.Dual ℚ QuadraticNilpotent →ₗ[ℚ] QuadraticNilpotent ↦
      f QuadraticNilpotent.coord₀ 1) h0
  simp only [tensorToDualMap_sub, LinearMap.sub_apply, tensorToDualMap_tmul,
    QuadraticNilpotent.coord₀_apply, QuadraticNilpotent.e₀_apply, QuadraticNilpotent.e₁_apply,
    Fin.isValue, ↓reduceIte, one_smul, Fin.reduceEq, zero_smul, sub_zero, LinearMap.zero_apply,
    QuadraticNilpotent.zero_apply] at heval
  norm_num at heval

/-- Negative example for `isADYBESolution_iff_isAssocOOperator`: on `TruncatedCubic`, the
skew-symmetric tensor `r = e₀ ⊗ e₂ - e₂ ⊗ e₀` fails to induce a coadjoint associative O-operator
on `AntiDendriformTotal TruncatedCubic`. -/
theorem exists_skewSymm_tensorToDualMap_not_isAssocOOperator :
    ∃ (A : Type) (_ : AntiDendriformRing A) (_ : AntiDendriformModule ℚ A) (_ : Nontrivial A)
      (_ : Module.Free ℚ A) (_ : Module.Finite ℚ A) (r : A ⊗[ℚ] A),
      r + TensorProduct.comm ℚ A A r = 0 ∧
      ¬ NonUnitalAlgebra.IsAssocOOperator
        (AntiDendriformTotal.liftAction (-dualAction (rPrec ℚ (A := A))))
        (AntiDendriformTotal.liftAction (-dualAction (lSucc ℚ (A := A))))
        ((AntiDendriformTotal.ofTotalLinearEquiv ℚ A).toLinearMap ∘ₗ tensorToDualMap r) := by
  have hf : Module.Free ℚ TruncatedCubic := Module.Free.of_basis truncatedCubicBasis
  have hfin : Module.Finite ℚ TruncatedCubic := Module.Finite.of_basis truncatedCubicBasis
  rcases TruncatedCubic.isDBialgebra_and_not_isADYBESolution with ⟨hr, -, -, hnot⟩
  refine ⟨TruncatedCubic, inferInstance, inferInstance, inferInstance, hf, hfin,
    TruncatedCubic.e₀ ⊗ₜ[ℚ] TruncatedCubic.e₂ - TruncatedCubic.e₂ ⊗ₜ[ℚ] TruncatedCubic.e₀,
    hr, fun hoop ↦ hnot ((isADYBESolution_iff_isAssocOOperator hr).mpr hoop)⟩

/-- Positive example for `isADYBESolution_semidirectOOpTensor_sub_comm_iff`: on
`QuadraticNilpotent` with the representation `(lSucc ℚ, 0, lPrec ℚ, 0)`, `LinearMap.id` produces a
nonzero skew-symmetric AD-YBE solution in
`QuadraticNilpotent ⋉ Module.Dual ℚ QuadraticNilpotent`. -/
theorem exists_nonzero_semidirect_isADYBESolution_of_isOOperator :
    ∃ (A : Type) (_ : AntiDendriformRing A) (_ : AntiDendriformModule ℚ A) (_ : Nontrivial A)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V)
      (_ : Module.Free ℚ V) (_ : Module.Finite ℚ V)
      (lSucc rSucc lPrec rPrec : A →ₗ[ℚ] Module.End ℚ V)
      (_ : Fact (IsRepresentation lSucc rSucc lPrec rPrec))
      (T : V →ₗ[ℚ] A),
      IsOOperator lSucc rSucc lPrec rPrec T ∧
        let r := semidirectOOpTensor lSucc rSucc lPrec rPrec T -
          TensorProduct.comm ℚ _ _ (semidirectOOpTensor lSucc rSucc lPrec rPrec T)
        r ≠ 0 ∧ r + TensorProduct.comm ℚ _ _ r = 0 ∧ IsADYBESolution r := by
  have hf : Module.Free ℚ QuadraticNilpotent := Module.Free.of_basis quadraticNilpotentBasis
  have hfin : Module.Finite ℚ QuadraticNilpotent := Module.Finite.of_basis quadraticNilpotentBasis
  have hfact : Fact (IsRepresentation (lSucc ℚ (A := QuadraticNilpotent)) 0
      (lPrec ℚ (A := QuadraticNilpotent)) 0) := ⟨quadraticNilpotent_lAction_isRepresentation⟩
  refine ⟨QuadraticNilpotent, inferInstance, inferInstance, inferInstance,
    QuadraticNilpotent, inferInstance, inferInstance, hf, hfin,
    lSucc ℚ (A := QuadraticNilpotent), 0, lPrec ℚ (A := QuadraticNilpotent), 0,
    hfact, LinearMap.id,
    ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩, fun h0 ↦ ?_,
    semidirectOOpTensor_sub_comm_skewSymm _ _ _ _ LinearMap.id,
    (isADYBESolution_semidirectOOpTensor_sub_comm_iff LinearMap.id).mpr
      ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩⟩
  have hsum := semidirectOOpTensor_eq_sum_basis quadraticNilpotentBasis
    (lSucc ℚ (A := QuadraticNilpotent)) 0 (lPrec ℚ (A := QuadraticNilpotent)) 0 LinearMap.id
  have hp := congrArg ((TensorProduct.lid ℚ ℚ).toLinearMap ∘ₗ
    TensorProduct.map (QuadraticNilpotent.coord₀ ∘ₗ Semidirect.fstLinearMap _ _ _ _)
      ((LinearMap.applyₗ (R := ℚ) QuadraticNilpotent.e₀) ∘ₗ Semidirect.sndLinearMap _ _ _ _)) h0
  rw [hsum] at hp
  simp only [map_sub, map_sum, LinearMap.comp_apply, TensorProduct.map_tmul,
    Semidirect.fstLinearMap_apply, Semidirect.sndLinearMap_apply, Semidirect.inl_fst,
    Semidirect.inl_snd, Semidirect.inr_fst, Semidirect.inr_snd, LinearMap.applyₗ_apply_apply,
    map_zero, TensorProduct.tmul_zero, Finset.sum_const_zero, sub_zero,
    TensorProduct.comm_tmul, LinearMap.id_apply, LinearEquiv.coe_coe, TensorProduct.lid_tmul,
    smul_eq_mul] at hp
  have hlin : (∑ i : Fin 2, QuadraticNilpotent.coord₀ (quadraticNilpotentBasis i) *
        quadraticNilpotentBasis.dualBasis i QuadraticNilpotent.e₀) = 1 := by
    have heq : (∑ i : Fin 2, QuadraticNilpotent.coord₀ (quadraticNilpotentBasis i) *
          quadraticNilpotentBasis.dualBasis i QuadraticNilpotent.e₀) =
        QuadraticNilpotent.coord₀ (∑ i : Fin 2,
          quadraticNilpotentBasis.dualBasis i QuadraticNilpotent.e₀ •
            quadraticNilpotentBasis i) := by
      simp only [map_sum, map_smul, smul_eq_mul]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [heq, sum_dualBasis_smul_basis]; rfl
  rw [hlin] at hp; norm_num at hp

/-- Negative `[Nontrivial]` witness for `\label{thm:anti-dendriform-o-operator}`: for the
regular representation `(lSucc ℚ, rSucc ℚ, lPrec ℚ, rPrec ℚ)` on `QuadraticNilpotent`, the
skew-symmetric tensor associated to `LinearMap.id` fails to solve the AD-YBE. -/
theorem exists_semidirect_not_isADYBESolution_of_not_isOOperator :
    ∃ (A : Type) (_ : AntiDendriformRing A) (_ : AntiDendriformModule ℚ A) (_ : Nontrivial A)
      (V : Type) (_ : AddCommGroup V) (_ : Module ℚ V)
      (_ : Module.Free ℚ V) (_ : Module.Finite ℚ V)
      (lSucc rSucc lPrec rPrec : A →ₗ[ℚ] Module.End ℚ V)
      (_ : Fact (IsRepresentation lSucc rSucc lPrec rPrec))
      (T : V →ₗ[ℚ] A),
      ¬ IsOOperator lSucc rSucc lPrec rPrec T ∧
        let r := semidirectOOpTensor lSucc rSucc lPrec rPrec T -
          TensorProduct.comm ℚ _ _ (semidirectOOpTensor lSucc rSucc lPrec rPrec T)
        r + TensorProduct.comm ℚ _ _ r = 0 ∧ ¬ IsADYBESolution r := by
  have hf : Module.Free ℚ QuadraticNilpotent := Module.Free.of_basis quadraticNilpotentBasis
  have hfin : Module.Finite ℚ QuadraticNilpotent := Module.Finite.of_basis quadraticNilpotentBasis
  have hfact : Fact (IsRepresentation (lSucc ℚ (A := QuadraticNilpotent)) (rSucc ℚ) (lPrec ℚ)
      (rPrec ℚ)) := ⟨isRepresentation_regular ℚ QuadraticNilpotent⟩
  refine ⟨QuadraticNilpotent, inferInstance, inferInstance, inferInstance,
    QuadraticNilpotent, inferInstance, inferInstance, hf, hfin,
    lSucc ℚ (A := QuadraticNilpotent), rSucc ℚ, lPrec ℚ, rPrec ℚ,
    hfact, LinearMap.id,
    exists_not_isOOperator, semidirectOOpTensor_sub_comm_skewSymm _ _ _ _ LinearMap.id,
    fun had ↦ exists_not_isOOperator
      ((isADYBESolution_semidirectOOpTensor_sub_comm_iff LinearMap.id).mp had)⟩

end Witnesses

end AntiDendriform
