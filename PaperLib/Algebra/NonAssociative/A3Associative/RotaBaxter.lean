module

public import PaperLib.Algebra.NonAssociative.A3Associative.ManinTriple
public import PaperLib.Algebra.NonAssociative.A3Associative.YangBaxter

import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Relative Rota-Baxter Operators and the $A_3$-Associative Yang-Baxter Equation

This module formalizes relative Rota-Baxter operators of $A_3$-associative algebras
(`IsRelRotaBaxter`), the contraction operator
`tensorSharp : V ⊗[R] A →ₗ[R] (Module.Dual R V →ₗ[R] A)` associated to a 2-tensor, the
coadjoint characterization of skew-symmetric solutions of the $A_3$-associative Yang-Baxter
equation (`dualMul_coboundaryComul_eq`, `pair_tensorSharp_aybeOp`,
`IsA3YangBaxterSolution.tensorSharp_dualMul_eq`, `isA3YangBaxterSolution_iff_isRelRotaBaxter`), the
equivalence with Connes cocycles when `r♯` is invertible (`IsConnesCocycle`,
`isA3YangBaxterSolution_iff_isConnesCocycle`), the lifting equivalence between relative Rota-Baxter
operators on `A` and skew-symmetric solutions of the $A_3$-associative Yang-Baxter equation on the
coadjoint semi-direct product `Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A))`
(`semidirectDualEquiv`, `doubleRelRotaBaxterMap`, `isRelRotaBaxter_iff_doubleRelRotaBaxter`,
`doubleSkewTensor`, `isRelRotaBaxter_iff_isA3YangBaxterSolution_double`), and concrete positive and
negative witnesses on `NonAbelianLie2D ℚ` and `AdmissibleEx213 ℚ`.

## Main declarations

- Relative Rota-Baxter operators: `PaperLib.A3Associative.IsRelRotaBaxter`,
  `PaperLib.A3Associative.isRelRotaBaxter_def`, `PaperLib.A3Associative.isRelRotaBaxter_iff`,
  `PaperLib.A3Associative.IsRelRotaBaxter.apply`, `PaperLib.A3Associative.isRelRotaBaxter_zero`,
  `PaperLib.A3Associative.IsRelRotaBaxter.smul`.
- Contraction operator $r^\sharp : V^* \to A$: `PaperLib.A3Associative.tensorSharp`,
  `PaperLib.A3Associative.tensorSharp_def`, `PaperLib.A3Associative.tensorSharp_apply_tmul`,
  `PaperLib.A3Associative.tensorSharp_zero`, `PaperLib.A3Associative.tensorSharp_add`,
  `PaperLib.A3Associative.tensorSharp_smul`, `PaperLib.A3Associative.pair_tensorSharp`,
  `PaperLib.A3Associative.pair_tensorSharp_skew`.
- Coadjoint characterization of skew-symmetric $A_3$-AYBE solutions:
  `PaperLib.A3Associative.dualMul_coboundaryComul_eq`,
  `PaperLib.A3Associative.pair_tensorSharp_aybeOp`,
  `PaperLib.A3Associative.IsA3YangBaxterSolution.tensorSharp_dualMul_eq`,
  `PaperLib.A3Associative.isA3YangBaxterSolution_iff_isRelRotaBaxter`,
  `PaperLib.A3Associative.isTriangularBialgebra_iff_isRelRotaBaxter`.
- Connes cocycles and invertible $r^\sharp$: `PaperLib.A3Associative.IsConnesCocycle`,
  `PaperLib.A3Associative.isConnesCocycle_def`, `PaperLib.A3Associative.isConnesCocycle_iff`,
  `PaperLib.A3Associative.isConnesCocycle_zero`, `PaperLib.A3Associative.connesBilinOfEquiv`,
  `PaperLib.A3Associative.connesBilinOfEquiv_def`,
  `PaperLib.A3Associative.connesBilinOfEquiv_apply`,
  `PaperLib.A3Associative.isA3YangBaxterSolution_iff_isConnesCocycle`,
  `PaperLib.A3Associative.IsA3YangBaxterSolution.dualEquiv_symm_mul_eq`.
- Lifting relative Rota-Baxter operators to $A_3$-AYBE solutions on the coadjoint double:
  `PaperLib.A3Associative.semidirectDualEquiv`, `PaperLib.A3Associative.semidirectDualEquiv_def`,
  `PaperLib.A3Associative.semidirectDualEquiv_apply`,
  `PaperLib.A3Associative.semidirectDualEquiv_symm_apply`,
  `PaperLib.A3Associative.doubleRelRotaBaxterMap`,
  `PaperLib.A3Associative.doubleRelRotaBaxterMap_def`,
  `PaperLib.A3Associative.doubleRelRotaBaxterMap_apply`,
  `PaperLib.A3Associative.isRelRotaBaxter_iff_doubleRelRotaBaxter`,
  `PaperLib.A3Associative.doubleSkewTensor`, `PaperLib.A3Associative.doubleSkewTensor_def`,
  `PaperLib.A3Associative.isSkewSymmetricTensor_doubleSkewTensor`,
  `PaperLib.A3Associative.tensorSharp_doubleSkewTensor`,
  `PaperLib.A3Associative.isRelRotaBaxter_iff_isA3YangBaxterSolution_double`.
- Concrete witnesses: `PaperLib.A3Associative.nonAbelianLie2D_rMatrix_isRelRotaBaxter`,
  `PaperLib.A3Associative.nonAbelianLie2DRotaBaxter`,
  `PaperLib.A3Associative.nonAbelianLie2DRotaBaxter_def`,
  `PaperLib.A3Associative.nonAbelianLie2DRotaBaxter_apply`,
  `PaperLib.A3Associative.admissibleEx213_rMatrix_not_isRelRotaBaxter`,
  `PaperLib.A3Associative.admissibleEx213_id_not_isRelRotaBaxter`.
-/

open scoped TensorProduct

public section

namespace PaperLib.A3Associative

/-! ### 1. Relative Rota-Baxter Operators of $A_3$-Associative Algebras -/

section RelRotaBaxter
variable {R A V : Type*} [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A]
  [AddCommMonoid V] [Module R V]

/-- An `R`-linear map `T : V →ₗ[R] A` is a *relative Rota-Baxter operator* of `(A, *)` associated
to `(l, r, V)` if `T u * T v = T (l (T u) v + r (T v) u)` for all `u, v : V`. -/
@[expose] def IsRelRotaBaxter (l r : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) : Prop :=
  ∀ u v : V, T u * T v = T (l (T u) v + r (T v) u)

/-- Definitional formula for `A3Associative.IsRelRotaBaxter`. -/
theorem isRelRotaBaxter_def (l r : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    IsRelRotaBaxter l r T = (∀ u v : V, T u * T v = T (l (T u) v + r (T v) u)) := rfl

@[grind =] theorem isRelRotaBaxter_iff {l r : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A} :
    IsRelRotaBaxter l r T ↔ ∀ u v : V, T u * T v = T (l (T u) v + r (T v) u) := Iff.rfl

/-- Pointwise evaluation of `IsRelRotaBaxter`. -/
theorem IsRelRotaBaxter.apply {l r : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A}
    (h : IsRelRotaBaxter l r T) (u v : V) : T u * T v = T (l (T u) v + r (T v) u) := h u v

/-- The zero linear map is a relative Rota-Baxter operator. -/
theorem isRelRotaBaxter_zero (l r : A →ₗ[R] Module.End R V) :
    IsRelRotaBaxter l r (0 : V →ₗ[R] A) := fun _ _ ↦ by simp

/-- Scalar multiples of a relative Rota-Baxter operator are relative Rota-Baxter operators. -/
theorem IsRelRotaBaxter.smul [IsScalarTower R A A] [SMulCommClass R A A] (c : R)
    {l r : A →ₗ[R] Module.End R V} {T : V →ₗ[R] A} (h : IsRelRotaBaxter l r T) :
    IsRelRotaBaxter l r (c • T) := fun u v ↦ by
  simp only [LinearMap.smul_apply, smul_mul_assoc, mul_smul_comm, smul_smul, map_smul,
    map_add, smul_add, h u v]

end RelRotaBaxter

/-! ### 2. Contraction Operator $r^\sharp : V^* \to A$ -/

section TensorSharp
variable {R V A : Type*} [CommSemiring R] [AddCommMonoid V] [Module R V]
  [AddCommMonoid A] [Module R A]

private def tensorSharpBilin : V →ₗ[R] A →ₗ[R] Module.Dual R V →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun (v : V) (a : A) ↦ (Module.Dual.eval R V v).smulRight a)
    (fun v₁ v₂ a ↦ by ext u'; simp [add_smul])
    (fun c v a ↦ by ext u'; simp [mul_smul])
    (fun v a₁ a₂ ↦ by ext u'; simp [smul_add])
    (fun c v a ↦ by ext u'; simp [smul_comm c])

/-- Contraction linear map `r♯ : Module.Dual R V →ₗ[R] A` associated to `r : V ⊗[R] A`, sending
`v ⊗ₜ a` to `u' ↦ u' v • a`. -/
def tensorSharp : (V ⊗[R] A) →ₗ[R] Module.Dual R V →ₗ[R] A :=
  TensorProduct.lift tensorSharpBilin

/-- Definitional formula for `A3Associative.tensorSharp` on pure tensors. -/
theorem tensorSharp_def (v : V) (a : A) (u' : Module.Dual R V) :
    tensorSharp (v ⊗ₜ[R] a) u' = u' v • a := by
  simp [tensorSharp, tensorSharpBilin]

@[simp, grind =] theorem tensorSharp_apply_tmul (u' : Module.Dual R V) (v : V) (a : A) :
    tensorSharp (v ⊗ₜ[R] a) u' = u' v • a := by
  simp [tensorSharp, tensorSharpBilin]

@[grind =] theorem tensorSharp_zero :
    tensorSharp (0 : V ⊗[R] A) = 0 := map_zero _

@[grind =] theorem tensorSharp_add (r s : V ⊗[R] A) :
    tensorSharp (r + s) = tensorSharp r + tensorSharp s := map_add _ _ _

@[grind =] theorem tensorSharp_smul (c : R) (r : V ⊗[R] A) :
    tensorSharp (c • r) = c • tensorSharp r := map_smul _ _ _

/-- Canonical pairing characterization `a' (r♯(u')) = ⟨r, u' ⊗ a'⟩` of `tensorSharp`. -/
theorem pair_tensorSharp (r : V ⊗[R] A) (u' : Module.Dual R V) (a' : Module.Dual R A) :
    a' (tensorSharp r u') = TensorProduct.dualDistrib R V A (u' ⊗ₜ[R] a') r :=
  r.inductionOn
    (fun v a ↦ by
      simp only [tensorSharp_apply_tmul, TensorProduct.dualDistrib_apply, map_smul,
        smul_eq_mul])
    (fun r₁ r₂ h₁ h₂ ↦ by simp only [LinearMap.add_apply, map_add, h₁, h₂])

end TensorSharp

section TensorSharpSkew
variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

private lemma dualDistrib_comm_self (a b : Module.Dual R A) (t : A ⊗[R] A) :
    TensorProduct.dualDistrib R A A (a ⊗ₜ[R] b) (TensorProduct.comm R A A t) =
      TensorProduct.dualDistrib R A A (b ⊗ₜ[R] a) t :=
  t.inductionOn (fun _ _ ↦ by simp [mul_comm]) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

/-- For a skew-symmetric 2-tensor `r : A ⊗[R] A`, the contraction `tensorSharp r` is
skew-adjoint: `a' (tensorSharp r b') = - b' (tensorSharp r a')`. -/
theorem pair_tensorSharp_skew {r : A ⊗[R] A} (hr : IsSkewSymmetricTensor r)
    (a' b' : Module.Dual R A) :
    a' (tensorSharp r b') = - b' (tensorSharp r a') := by
  rw [pair_tensorSharp, pair_tensorSharp]
  rw [isSkewSymmetricTensor_iff] at hr
  have h0 := congrArg (TensorProduct.dualDistrib R A A (b' ⊗ₜ[R] a')) hr
  rw [map_add, map_zero, dualDistrib_comm_self] at h0
  exact eq_neg_of_add_eq_zero_left h0

end TensorSharpSkew

/-! ### 3. Dual Multiplication and Yang-Baxter Defect for Skew-Symmetric Tensors -/

section CoadjointYangBaxter
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

/-- For a skew-symmetric 2-tensor `r : A ⊗[R] A`, the dual multiplication induced by
`coboundaryComul r` satisfies `a' ∘ b' = R*(r♯(a'))(b') + L*(r♯(b'))(a')`. -/
theorem dualMul_coboundaryComul_eq {r : A ⊗[R] A} (hr : IsSkewSymmetricTensor r)
    (a' b' : Module.Dual R A) :
    dualMul (coboundaryComul r) a' b' =
      dualAction (rightMul R A) (tensorSharp r a') b' +
        dualAction (leftMul R A) (tensorSharp r b') a' := by
  ext x
  let D : A ⊗[R] A →ₗ[R] R :=
    { toFun := fun s ↦
        dualMul (coboundaryComul s) a' b' x -
          (dualAction (rightMul R A) (tensorSharp s a') b' x +
            dualAction (leftMul R A) (tensorSharp s b') a' x)
      map_add' := fun s₁ s₂ ↦ by
        simp only [coboundaryComul_add, dualMul_apply, map_add, LinearMap.add_apply,
          dualAction_apply, rightMul_apply, leftMul_apply]
        abel
      map_smul' := fun c s ↦ by
        simp only [coboundaryComul_smul, dualMul_apply, map_smul, LinearMap.smul_apply,
          dualAction_apply, rightMul_apply, leftMul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  let E : A ⊗[R] A →ₗ[R] R :=
    -(TensorProduct.dualDistrib R A A (((rightMul R A x).dualMap a') ⊗ₜ[R] b')) ∘ₗ
      (LinearMap.id + (TensorProduct.comm R A A).toLinearMap)
  have hDE : D = E := by
    refine TensorProduct.ext' fun u v ↦ ?_
    simp only [D, E, LinearMap.coe_mk, AddHom.coe_mk, dualMul_apply, coboundaryComul_apply_tmul,
      map_sub, TensorProduct.dualDistrib_apply, tensorSharp_apply_tmul, dualAction_apply,
      rightMul_apply, leftMul_apply, mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul,
      LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply, LinearMap.id_apply,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, map_add, LinearMap.dualMap_apply]
    ring
  have h0 : E r = 0 := by
    rw [isSkewSymmetricTensor_iff] at hr
    simp only [E, LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.add_apply,
      LinearMap.id_apply, LinearEquiv.coe_coe, hr, map_zero, neg_zero]
  have hDr : D r = 0 := by rw [hDE, h0]
  exact sub_eq_zero.mp hDr

private def triplePairHelper {M : Type*} [AddCommGroup M] [Module R M]
    (a b c : Module.Dual R M) (t : M ⊗[R] (M ⊗[R] M)) : R :=
  TensorProduct.dualDistrib R M (M ⊗[R] M)
    (a ⊗ₜ[R] TensorProduct.dualDistrib R M M (b ⊗ₜ[R] c)) t

@[simp] private lemma triplePairHelper_add {M : Type*} [AddCommGroup M] [Module R M]
    (a b c : Module.Dual R M) (t₁ t₂ : M ⊗[R] (M ⊗[R] M)) :
    triplePairHelper a b c (t₁ + t₂) = triplePairHelper a b c t₁ + triplePairHelper a b c t₂ :=
  map_add _ _ _

@[simp] private lemma triplePairHelper_sub {M : Type*} [AddCommGroup M] [Module R M]
    (a b c : Module.Dual R M) (t₁ t₂ : M ⊗[R] (M ⊗[R] M)) :
    triplePairHelper a b c (t₁ - t₂) = triplePairHelper a b c t₁ - triplePairHelper a b c t₂ :=
  map_sub _ _ _

@[simp] private lemma triplePairHelper_tmul {M : Type*} [AddCommGroup M] [Module R M]
    (a b c : Module.Dual R M) (x y z : M) :
    triplePairHelper a b c (x ⊗ₜ[R] (y ⊗ₜ[R] z)) = a x * (b y * c z) := rfl

private lemma eq_of_triplePairHelper_eq {M : Type*} [AddCommGroup M] [Module R M]
    [Module.Free R M] [Module.Finite R M] {t₁ t₂ : M ⊗[R] (M ⊗[R] M)}
    (h : ∀ a b c : Module.Dual R M, triplePairHelper a b c t₁ = triplePairHelper a b c t₂) :
    t₁ = t₂ := by
  let e₃ : M ⊗[R] (M ⊗[R] M) ≃ₗ[R]
      Module.Dual R (Module.Dual R M ⊗[R] Module.Dual R (M ⊗[R] M)) :=
    (TensorProduct.congr (Module.evalEquiv R M) (Module.evalEquiv R (M ⊗[R] M))).trans
      (TensorProduct.dualDistribEquiv R (Module.Dual R M) (Module.Dual R (M ⊗[R] M)))
  apply e₃.injective
  apply LinearMap.ext
  intro w
  refine w.inductionOn (fun a ψ ↦ ?_) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
  have hψ :
      TensorProduct.dualDistrib R M M ((TensorProduct.dualDistribEquiv R M M).symm ψ) = ψ := by
    rw [← TensorProduct.toLinearMap_dualDistribEquiv]
    exact LinearEquiv.apply_symm_apply _ ψ
  rw [← hψ]
  refine ((TensorProduct.dualDistribEquiv R M M).symm ψ).inductionOn (fun b c ↦ ?_)
    (fun _ _ h₁ h₂ ↦ by simp only [map_add, TensorProduct.tmul_add] at h₁ h₂ ⊢; rw [h₁, h₂])
  have hev (t : M ⊗[R] (M ⊗[R] M)) :
      e₃ t (a ⊗ₜ[R] TensorProduct.dualDistrib R M M (b ⊗ₜ[R] c)) = triplePairHelper a b c t :=
    t.inductionOn (fun x yz ↦ yz.inductionOn (fun _ _ ↦ by simp [e₃]; ring)
      (fun _ _ hu hv ↦ by
        simp only [TensorProduct.tmul_add, map_add, LinearMap.add_apply,
          triplePairHelper_add] at hu hv ⊢
        rw [hu, hv])) (fun _ _ hu hv ↦ by simp [map_add, hu, hv])
  rw [hev, hev, h a b c]

/-- Pairing identity relating the defect `r♯(a') * r♯(b') - r♯(a' ∘ b')` to `AY(r)` for any
2-tensor `r : A ⊗[R] A`. -/
theorem pair_tensorSharp_aybeOp (r : A ⊗[R] A) (a' b' c' : Module.Dual R A) :
    c' (tensorSharp r a' * tensorSharp r b' -
        tensorSharp r (dualMul (coboundaryComul r) a' b')) =
      TensorProduct.dualDistrib R A (A ⊗[R] A)
        (a' ⊗ₜ[R] TensorProduct.dualDistrib R A A (b' ⊗ₜ[R] c')) (aybeOp r) := by
  change c' (tensorSharp r a' * tensorSharp r b' -
      tensorSharp r (dualMul (coboundaryComul r) a' b')) =
    triplePairHelper a' b' c' (aybeOp r)
  let F : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] R :=
    LinearMap.mk₂ R
      (fun r₁ r₂ ↦
        c' (tensorSharp r₁ a' * tensorSharp r₂ b' -
          tensorSharp r₁ (dualMul (coboundaryComul r₂) a' b')))
      (fun r₁ r₁' r₂ ↦ by
        simp only [LinearMap.add_apply, add_mul, map_add, map_sub]
        abel)
      (fun k r₁ r₂ ↦ by
        simp only [LinearMap.smul_apply, smul_mul_assoc, map_smul, map_sub, smul_eq_mul]
        ring)
      (fun r₁ r₂ r₂' ↦ by
        have hdm : dualMul (coboundaryComul (r₂ + r₂')) a' b' =
            dualMul (coboundaryComul r₂) a' b' + dualMul (coboundaryComul r₂') a' b' := by
          ext w
          simp only [coboundaryComul_add, dualMul_apply, LinearMap.add_apply, map_add]
        rw [hdm]
        simp only [map_add, LinearMap.add_apply, mul_add, map_sub]
        abel)
      (fun k r₁ r₂ ↦ by
        have hdm : dualMul (coboundaryComul (k • r₂)) a' b' =
            k • dualMul (coboundaryComul r₂) a' b' := by
          ext w
          simp only [coboundaryComul_smul, dualMul_apply, LinearMap.smul_apply, map_smul]
        rw [hdm]
        simp only [map_smul, LinearMap.smul_apply, mul_smul_comm, map_sub, smul_eq_mul]
        ring)
  let G : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] R :=
    LinearMap.mk₂ R
      (fun r₁ r₂ ↦ triplePairHelper a' b' c' (aybeBilin R A r₁ r₂))
      (fun r₁ r₁' r₂ ↦ by simp only [map_add, LinearMap.add_apply, triplePairHelper_add])
      (fun k r₁ r₂ ↦ by
        simp only [map_smul, LinearMap.smul_apply, triplePairHelper, smul_eq_mul])
      (fun r₁ r₂ r₂' ↦ by simp only [map_add, triplePairHelper_add])
      (fun k r₁ r₂ ↦ by simp only [map_smul, triplePairHelper, smul_eq_mul])
  let K : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] R :=
    TensorProduct.lift
      (LinearMap.mk₂ R
        (fun u₁ v₁ : A ↦
          TensorProduct.lift
            (LinearMap.mk₂ R
              (fun u₂ v₂ : A ↦ a' u₁ * (b' (u₂ * v₁) * c' v₂))
              (fun u₂ u₂' v₂ ↦ by simp only [add_mul, map_add]; ring)
              (fun k u₂ v₂ ↦ by simp only [smul_mul_assoc, map_smul, smul_eq_mul]; ring)
              (fun u₂ v₂ v₂' ↦ by simp only [map_add]; ring)
              (fun k u₂ v₂ ↦ by simp only [map_smul, smul_eq_mul]; ring)))
        (fun u₁ u₁' v₁ ↦ TensorProduct.ext' (fun u₂ v₂ ↦ by
          simp only [map_add, LinearMap.add_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply]
          ring))
        (fun k u₁ v₁ ↦ TensorProduct.ext' (fun u₂ v₂ ↦ by
          simp only [map_smul, LinearMap.smul_apply, TensorProduct.lift.tmul, LinearMap.mk₂_apply,
            smul_eq_mul]
          ring))
        (fun u₁ v₁ v₁' ↦ TensorProduct.ext' (fun u₂ v₂ ↦ by
          simp only [mul_add, map_add, LinearMap.add_apply, TensorProduct.lift.tmul,
            LinearMap.mk₂_apply]
          ring))
        (fun k u₁ v₁ ↦ TensorProduct.ext' (fun u₂ v₂ ↦ by
          simp only [mul_smul_comm, map_smul, LinearMap.smul_apply, TensorProduct.lift.tmul,
            LinearMap.mk₂_apply, smul_eq_mul]
          ring)))
  have hFGK : ∀ r₁ r₂ : A ⊗[R] A, F r₁ r₂ - G r₁ r₂ = K r₁ r₂ - K r₂ r₁ := by
    intro r₁ r₂
    refine r₁.inductionOn (fun u₁ v₁ ↦ ?_) (fun s₁ s₂ hs₁ hs₂ ↦ by
      simp only [map_add, LinearMap.add_apply] at hs₁ hs₂ ⊢
      rw [← sub_add_sub_comm, hs₁, hs₂]
      abel)
    refine r₂.inductionOn (fun u₂ v₂ ↦ ?_) (fun t₁ t₂ ht₁ ht₂ ↦ by
      simp only [map_add, LinearMap.add_apply] at ht₁ ht₂ ⊢
      rw [← sub_add_sub_comm, ht₁, ht₂]
      abel)
    have hG : G (u₁ ⊗ₜ[R] v₁) (u₂ ⊗ₜ[R] v₂) =
        triplePairHelper a' b' c' (aybeBilin R A (u₁ ⊗ₜ[R] v₁) (u₂ ⊗ₜ[R] v₂)) := rfl
    rw [hG]
    simp only [F, K, LinearMap.mk₂_apply, tensorSharp_apply_tmul, smul_mul_assoc, mul_smul_comm,
      map_smul, map_sub, smul_eq_mul, dualMul_apply, coboundaryComul_apply_tmul,
      TensorProduct.dualDistrib_apply, aybeBilin_tmul_tmul, triplePairHelper_sub,
      triplePairHelper_add, triplePairHelper_tmul, TensorProduct.lift.tmul]
    ring
  have hdiag := hFGK r r
  rw [sub_self, sub_eq_zero] at hdiag
  exact hdiag

/-- If `r : A ⊗[R] A` solves the $A_3$-associative Yang-Baxter equation and `Module.Dual R A`
separates points of `A`, then `r♯ : Module.Dual R A →ₗ[R] A` is an algebra homomorphism from the
dual algebra `(A*, ∘)` to `(A, *)`. -/
theorem IsA3YangBaxterSolution.tensorSharp_dualMul_eq {r : A ⊗[R] A}
    (hyb : IsA3YangBaxterSolution r) (hEval : Function.Injective (Module.Dual.eval R A))
    (a' b' : Module.Dual R A) :
    tensorSharp r (dualMul (coboundaryComul r) a' b') =
      tensorSharp r a' * tensorSharp r b' := by
  apply hEval
  ext c'
  have hp := pair_tensorSharp_aybeOp r a' b' c'
  rw [isA3YangBaxterSolution_iff] at hyb
  rw [hyb, map_zero, map_sub] at hp
  simp only [Module.Dual.eval_apply]
  exact (sub_eq_zero.mp hp).symm

/-- **Coadjoint relative Rota-Baxter characterization**: on a finitely generated free `R`-algebra
`A`, a skew-symmetric 2-tensor `r : A ⊗[R] A` solves the $A_3$-associative Yang-Baxter equation
if and only if `r♯ : Module.Dual R A →ₗ[R] A` is a relative Rota-Baxter operator associated to
`(R*, L*, A*)`. -/
theorem isA3YangBaxterSolution_iff_isRelRotaBaxter [Module.Free R A] [Module.Finite R A]
    {r : A ⊗[R] A} (hr : IsSkewSymmetricTensor r) :
    IsA3YangBaxterSolution r ↔
      IsRelRotaBaxter (dualAction (rightMul R A)) (dualAction (leftMul R A)) (tensorSharp r) := by
  rw [isA3YangBaxterSolution_iff, isRelRotaBaxter_iff]
  refine ⟨fun hyb a' b' ↦ ?_, fun hrb ↦ ?_⟩
  · rw [← dualMul_coboundaryComul_eq hr a' b']
    exact (IsA3YangBaxterSolution.tensorSharp_dualMul_eq hyb
      (Module.evalEquiv R A).injective a' b').symm
  · apply eq_of_triplePairHelper_eq
    intro a' b' c'
    rw [triplePairHelper, ← pair_tensorSharp_aybeOp r a' b' c',
      dualMul_coboundaryComul_eq hr a' b', ← hrb a' b', sub_self, map_zero,
      triplePairHelper, map_zero]

/-- On a finitely generated free admissible $A_3$-associative `R`-algebra `A`, a skew-symmetric
2-tensor `r : A ⊗[R] A` defines a triangular $A_3$-associative bialgebra if and only if
`tensorSharp r` is a relative Rota-Baxter operator associated to `(R*, L*, A*)`. -/
theorem isTriangularBialgebra_iff_isRelRotaBaxter [IsA3Associative A] [IsAntiFlexible A]
    [Module.Free R A] [Module.Finite R A] {r : A ⊗[R] A} (hr : IsSkewSymmetricTensor r) :
    IsTriangularBialgebra r ↔
      IsRelRotaBaxter (dualAction (rightMul R A)) (dualAction (leftMul R A)) (tensorSharp r) := by
  rw [isTriangularBialgebra_iff, isA3YangBaxterSolution_iff_isRelRotaBaxter hr]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨inferInstance, inferInstance, hr, h⟩⟩

end CoadjointYangBaxter

/-! ### 4. Connes Cocycles and Invertible $r^\sharp$ Correspondence -/

section ConnesCocycle
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]

/-- A bilinear form `ω : A →ₗ[R] A →ₗ[R] R` on `A` is a *Connes cocycle* if it is skew-symmetric
and satisfies `ω (x * y) z + ω (y * z) x + ω (z * x) y = 0` for all `x, y, z : A`. -/
@[expose] def IsConnesCocycle (ω : A →ₗ[R] A →ₗ[R] R) : Prop :=
  (∀ x y : A, ω x y = -ω y x) ∧
    (∀ x y z : A, ω (x * y) z + ω (y * z) x + ω (z * x) y = 0)

/-- Definitional formula for `A3Associative.IsConnesCocycle`. -/
theorem isConnesCocycle_def (ω : A →ₗ[R] A →ₗ[R] R) :
    IsConnesCocycle ω =
      ((∀ x y : A, ω x y = -ω y x) ∧
        (∀ x y z : A, ω (x * y) z + ω (y * z) x + ω (z * x) y = 0)) := rfl

@[grind =] theorem isConnesCocycle_iff {ω : A →ₗ[R] A →ₗ[R] R} :
    IsConnesCocycle ω ↔
      (∀ x y : A, ω x y = -ω y x) ∧
        (∀ x y z : A, ω (x * y) z + ω (y * z) x + ω (z * x) y = 0) := Iff.rfl

/-- The zero bilinear form is a Connes cocycle. -/
theorem isConnesCocycle_zero : IsConnesCocycle (0 : A →ₗ[R] A →ₗ[R] R) :=
  ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Bilinear form `ω(x, y) = ⟨e⁻¹(x), y⟩` induced by an `R`-linear isomorphism
`e : Module.Dual R A ≃ₗ[R] A`. -/
@[expose] def connesBilinOfEquiv (e : Module.Dual R A ≃ₗ[R] A) : A →ₗ[R] A →ₗ[R] R :=
  LinearMap.mk₂ R
    (fun x y ↦ e.symm x y)
    (fun x₁ x₂ y ↦ by simp)
    (fun c x y ↦ by simp)
    (fun x y₁ y₂ ↦ by simp)
    (fun c x y ↦ by simp)

/-- Definitional formula for `A3Associative.connesBilinOfEquiv`. -/
theorem connesBilinOfEquiv_def (e : Module.Dual R A ≃ₗ[R] A) :
    connesBilinOfEquiv e =
      LinearMap.mk₂ R
        (fun x y ↦ e.symm x y)
        (fun x₁ x₂ y ↦ by simp)
        (fun c x y ↦ by simp)
        (fun x y₁ y₂ ↦ by simp)
        (fun c x y ↦ by simp) := rfl

@[simp, grind =] theorem connesBilinOfEquiv_apply (e : Module.Dual R A ≃ₗ[R] A) (x y : A) :
    connesBilinOfEquiv e x y = e.symm x y := rfl

/-- **Invertible $r^\sharp$ Connes cocycle correspondence**: on a finitely generated free
`R`-algebra `A`, if `r : A ⊗[R] A` is skew-symmetric and `e : Module.Dual R A ≃ₗ[R] A` realizes
`r♯` (`e a' = tensorSharp r a'`), then `r` solves the $A_3$-associative Yang-Baxter equation iff
`ω(x, y) = ⟨(r♯)⁻¹(x), y⟩` is a Connes cocycle. -/
theorem isA3YangBaxterSolution_iff_isConnesCocycle [IsScalarTower R A A] [SMulCommClass R A A]
    [Module.Free R A] [Module.Finite R A]
    {r : A ⊗[R] A} (hr : IsSkewSymmetricTensor r) (e : Module.Dual R A ≃ₗ[R] A)
    (he : ∀ a' : Module.Dual R A, e a' = tensorSharp r a')
    {ω : A →ₗ[R] A →ₗ[R] R} (hω : ∀ x y : A, ω x y = e.symm x y) :
    IsA3YangBaxterSolution r ↔ IsConnesCocycle ω := by
  have hSkewω : ∀ x y : A, ω x y = -ω y x := by
    intro x y
    rw [hω, hω]
    have hx : x = tensorSharp r (e.symm x) := by rw [← he, e.apply_symm_apply]
    have hy : y = tensorSharp r (e.symm y) := by rw [← he, e.apply_symm_apply]
    conv_lhs => rw [hy]
    conv_rhs => rw [hx]
    exact pair_tensorSharp_skew hr (e.symm x) (e.symm y)
  have hCycle (a' b' c' : Module.Dual R A) :
      ω (tensorSharp r a' * tensorSharp r b') (tensorSharp r c') +
        ω (tensorSharp r b' * tensorSharp r c') (tensorSharp r a') +
        ω (tensorSharp r c' * tensorSharp r a') (tensorSharp r b') =
      - c' (tensorSharp r a' * tensorSharp r b' -
        tensorSharp r (dualAction (rightMul R A) (tensorSharp r a') b' +
          dualAction (leftMul R A) (tensorSharp r b') a')) := by
    set x := tensorSharp r a'
    set y := tensorSharp r b'
    set z := tensorSharp r c'
    have hz : e.symm z = c' := by
      have hz' : z = e c' := (he c').symm
      rw [hz', e.symm_apply_apply]
    have hx : e.symm x = a' := by
      have hx' : x = e a' := (he a').symm
      rw [hx', e.symm_apply_apply]
    have hy : e.symm y = b' := by
      have hy' : y = e b' := (he b').symm
      rw [hy', e.symm_apply_apply]
    have h1 : ω (x * y) z = - c' (x * y) := by
      rw [hSkewω, hω, hz]
    have h2 : ω (y * z) x = - dualAction (leftMul R A) y a' z := by
      rw [hSkewω, hω, hx, dualAction_apply, leftMul_apply]
    have h3 : ω (z * x) y = - dualAction (rightMul R A) x b' z := by
      rw [hSkewω, hω, hy, dualAction_apply, rightMul_apply]
    have h4 :
        (dualAction (rightMul R A) x b' + dualAction (leftMul R A) y a') (tensorSharp r c') =
          - c' (tensorSharp r (dualAction (rightMul R A) x b' +
            dualAction (leftMul R A) y a')) :=
      pair_tensorSharp_skew hr _ c'
    rw [h1, h2, h3]
    have h4' :
        dualAction (rightMul R A) x b' z + dualAction (leftMul R A) y a' z =
          - c' (tensorSharp r (dualAction (rightMul R A) x b' +
            dualAction (leftMul R A) y a')) := by
      simpa only [LinearMap.add_apply] using h4
    calc
      - c' (x * y) + - dualAction (leftMul R A) y a' z + - dualAction (rightMul R A) x b' z
        = - c' (x * y) - (dualAction (rightMul R A) x b' z + dualAction (leftMul R A) y a' z) := by
          abel
      _ = - c' (x * y - tensorSharp r (dualAction (rightMul R A) x b' +
            dualAction (leftMul R A) y a')) := by
          rw [h4', map_sub]
          abel
  rw [isA3YangBaxterSolution_iff_isRelRotaBaxter hr, isRelRotaBaxter_iff, isConnesCocycle_iff]
  refine ⟨fun hrb ↦ ⟨hSkewω, fun x y z ↦ ?_⟩, fun ⟨_, hCoc⟩ a' b' ↦ ?_⟩
  · have hx : x = tensorSharp r (e.symm x) := by rw [← he, e.apply_symm_apply]
    have hy : y = tensorSharp r (e.symm y) := by rw [← he, e.apply_symm_apply]
    have hz : z = tensorSharp r (e.symm z) := by rw [← he, e.apply_symm_apply]
    rw [hx, hy, hz, hCycle, hrb, sub_self, map_zero, neg_zero]
  · apply (Module.evalEquiv R A).injective
    ext c'
    have hc0 := hCoc (tensorSharp r a') (tensorSharp r b') (tensorSharp r c')
    rw [hCycle, neg_eq_zero, map_sub] at hc0
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply]
    exact sub_eq_zero.mp hc0

/-- When `r : A ⊗[R] A` is a skew-symmetric solution of the $A_3$-associative Yang-Baxter
equation and `e : Module.Dual R A ≃ₗ[R] A` realizes `r♯`, `e.symm : A ≃ₗ[R] Module.Dual R A` is
an algebra isomorphism from `(A, *)` to the dual algebra `(A*, ∘)`. -/
theorem IsA3YangBaxterSolution.dualEquiv_symm_mul_eq [IsScalarTower R A A] [SMulCommClass R A A]
    {r : A ⊗[R] A} (hyb : IsA3YangBaxterSolution r)
    (hEval : Function.Injective (Module.Dual.eval R A))
    (e : Module.Dual R A ≃ₗ[R] A) (he : ∀ a' : Module.Dual R A, e a' = tensorSharp r a')
    (x y : A) :
    e.symm (x * y) = dualMul (coboundaryComul r) (e.symm x) (e.symm y) := by
  apply e.injective
  rw [e.apply_symm_apply, he, hyb.tensorSharp_dualMul_eq hEval, ← he, ← he,
    e.apply_symm_apply, e.apply_symm_apply]

end ConnesCocycle

/-! ### 5. Lifting Relative Rota-Baxter Operators to $A_3$-AYBE Solutions on the Double -/

section DoubleRotaBaxter
variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

local notation "CoadjointDouble" =>
  Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A))

/-- Canonical `R`-linear equivalence `Module.Dual R (A ⋉ A*) ≃ₗ[R] Module.Dual R A × A` on a
reflexive `R`-module `A`, identifying `φ : Module.Dual R (A ⋉ A*)` with `(a', x)` via
`φ (y, b') = a' y + b' x`. -/
@[expose] noncomputable def semidirectDualEquiv [Module.IsReflexive R A] :
    Module.Dual R CoadjointDouble ≃ₗ[R] Module.Dual R A × A where
  toFun φ :=
    (φ.comp (Semidirect.inl (dualAction (rightMul R A)) (dualAction (leftMul R A))),
      (Module.evalEquiv R A).symm
        (φ.comp (Semidirect.inr (dualAction (rightMul R A)) (dualAction (leftMul R A)))))
  invFun p :=
    p.1.comp (Semidirect.fstLinear (dualAction (rightMul R A)) (dualAction (leftMul R A))) +
      (Module.Dual.eval R A p.2).comp
        (Semidirect.sndLinear (dualAction (rightMul R A)) (dualAction (leftMul R A)))
  left_inv φ := LinearMap.ext fun u ↦ by
    conv_lhs => rw [← Semidirect.inl_fst_add_inr_snd u]
    simp only [map_add, map_zero, LinearMap.add_apply, LinearMap.comp_apply,
      Semidirect.fstLinear_apply, Semidirect.sndLinear_apply, Semidirect.inl_fst,
      Semidirect.inl_snd, Semidirect.inr_fst, Semidirect.inr_snd, add_zero, zero_add,
      Module.Dual.eval_apply]
    have h := LinearMap.congr_fun
      ((Module.evalEquiv R A).apply_symm_apply
        (φ.comp (Semidirect.inr (dualAction (rightMul R A)) (dualAction (leftMul R A))))) u.snd
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, LinearMap.comp_apply] at h
    rw [h, ← map_add, Semidirect.inl_fst_add_inr_snd]
  right_inv p := Prod.ext
    (LinearMap.ext fun y ↦ by simp)
    ((Module.evalEquiv R A).injective (LinearMap.ext fun b' ↦ by
      simp [Module.evalEquiv_apply]))
  map_add' φ₁ φ₂ := by
    ext x <;> simp [LinearMap.add_comp]
  map_smul' c φ := by
    ext x <;> simp [LinearMap.smul_comp]

/-- Definitional formula for `A3Associative.semidirectDualEquiv`. -/
theorem semidirectDualEquiv_def [Module.IsReflexive R A] (φ : Module.Dual R CoadjointDouble) :
    semidirectDualEquiv φ =
      (φ.comp (Semidirect.inl (dualAction (rightMul R A)) (dualAction (leftMul R A))),
        (Module.evalEquiv R A).symm
          (φ.comp (Semidirect.inr (dualAction (rightMul R A)) (dualAction (leftMul R A))))) := rfl

@[simp, grind =] theorem semidirectDualEquiv_apply [Module.IsReflexive R A]
    (φ : Module.Dual R CoadjointDouble) (u : CoadjointDouble) :
    φ u = (semidirectDualEquiv φ).1 u.fst + u.snd (semidirectDualEquiv φ).2 := by
  have h := LinearMap.congr_fun (semidirectDualEquiv.symm_apply_apply φ) u
  simpa only [semidirectDualEquiv, LinearEquiv.coe_symm_mk, LinearMap.add_apply,
    LinearMap.comp_apply, Semidirect.fstLinear_apply, Semidirect.sndLinear_apply,
    Module.Dual.eval_apply] using h.symm

@[simp, grind =] theorem semidirectDualEquiv_symm_apply [Module.IsReflexive R A]
    (p : Module.Dual R A × A) (u : CoadjointDouble) :
    semidirectDualEquiv.symm p u = p.1 u.fst + u.snd p.2 := rfl

/-- Lifted operator `T̃ : Module.Dual R (A ⋉ A*) →ₗ[R] A ⋉ A*` sending `(a', x)` to
`(-T x, T*(a'))`. -/
@[expose] noncomputable def doubleRelRotaBaxterMap [Module.IsReflexive R A] (T : A →ₗ[R] A) :
    Module.Dual R CoadjointDouble →ₗ[R] CoadjointDouble where
  toFun φ :=
    let p := semidirectDualEquiv φ
    Semidirect.inl (dualAction (rightMul R A)) (dualAction (leftMul R A)) (-T p.2) +
      Semidirect.inr (dualAction (rightMul R A)) (dualAction (leftMul R A)) (T.dualMap p.1)
  map_add' φ₁ φ₂ := by
    ext
    · simp only [map_add, Prod.fst_add, Prod.snd_add, Semidirect.add_fst, Semidirect.inl_fst,
        Semidirect.inr_fst, add_zero, neg_add]
    · simp only [map_add, Prod.fst_add, Prod.snd_add, Semidirect.add_snd, Semidirect.inl_snd,
        Semidirect.inr_snd, zero_add]
  map_smul' c φ := by
    ext
    · simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Semidirect.smul_fst, Semidirect.add_fst,
        Semidirect.inl_fst, Semidirect.inr_fst, smul_zero, add_zero, smul_neg, RingHom.id_apply]
    · simp only [map_smul, Prod.smul_fst, Prod.smul_snd, Semidirect.smul_snd, Semidirect.add_snd,
        Semidirect.inl_snd, Semidirect.inr_snd, zero_add, RingHom.id_apply]

/-- Definitional formula for `A3Associative.doubleRelRotaBaxterMap`. -/
theorem doubleRelRotaBaxterMap_def [Module.IsReflexive R A] (T : A →ₗ[R] A)
    (φ : Module.Dual R CoadjointDouble) :
    doubleRelRotaBaxterMap T φ =
      let p := semidirectDualEquiv φ
      Semidirect.inl (dualAction (rightMul R A)) (dualAction (leftMul R A)) (-T p.2) +
        Semidirect.inr (dualAction (rightMul R A)) (dualAction (leftMul R A)) (T.dualMap p.1) := rfl

@[simp, grind =] theorem doubleRelRotaBaxterMap_apply [Module.IsReflexive R A] (T : A →ₗ[R] A)
    (φ : Module.Dual R CoadjointDouble) :
    doubleRelRotaBaxterMap T φ =
      Semidirect.inl (dualAction (rightMul R A)) (dualAction (leftMul R A))
          (-T (semidirectDualEquiv φ).2) +
        Semidirect.inr (dualAction (rightMul R A)) (dualAction (leftMul R A))
          (T.dualMap (semidirectDualEquiv φ).1) := rfl

private lemma double_coadjoint_pair_eq [Module.IsReflexive R A] (T : A →ₗ[R] A)
    (a' b' : Module.Dual R A) (x y : A) :
    semidirectDualEquiv
      (dualAction (rightMul R CoadjointDouble)
          (doubleRelRotaBaxterMap T (semidirectDualEquiv.symm (a', x)))
          (semidirectDualEquiv.symm (b', y)) +
        dualAction (leftMul R CoadjointDouble)
          (doubleRelRotaBaxterMap T (semidirectDualEquiv.symm (b', y)))
          (semidirectDualEquiv.symm (a', x))) =
      (- dualAction (rightMul R A) (T x) b' +
          (T ∘ₗ leftMul R A y).dualMap a' -
          dualAction (leftMul R A) (T y) a' +
          (T ∘ₗ rightMul R A x).dualMap b',
        -(T x * y + x * T y)) := by
  rw [← LinearEquiv.eq_symm_apply]
  ext w
  simp only [LinearMap.add_apply, LinearMap.zero_apply, dualAction_apply, rightMul_apply,
    leftMul_apply, semidirectDualEquiv_symm_apply, doubleRelRotaBaxterMap_apply,
    LinearEquiv.apply_symm_apply, Semidirect.mul_fst, Semidirect.mul_snd,
    Semidirect.inl_fst, Semidirect.inl_snd, Semidirect.inr_fst, Semidirect.inr_snd,
    mul_zero, zero_mul, map_zero, add_zero, zero_add,
    LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.dualMap_apply,
    LinearMap.comp_apply, map_neg, map_add]
  abel

/-- **Double relative Rota-Baxter lifting**: on a reflexive `R`-algebra `A`, `T : A →ₗ[R] A` is a
relative Rota-Baxter operator associated to `(L, R, A)` if and only if
`doubleRelRotaBaxterMap T : Module.Dual R (A ⋉ A*) →ₗ[R] A ⋉ A*` is a relative Rota-Baxter
operator associated to `(R_D*, L_D*, D*)`. -/
theorem isRelRotaBaxter_iff_doubleRelRotaBaxter [Module.IsReflexive R A] (T : A →ₗ[R] A) :
    IsRelRotaBaxter (leftMul R A) (rightMul R A) T ↔
      IsRelRotaBaxter
        (dualAction (rightMul R CoadjointDouble))
        (dualAction (leftMul R CoadjointDouble))
        (doubleRelRotaBaxterMap T) := by
  rw [isRelRotaBaxter_iff, isRelRotaBaxter_iff]
  refine ⟨fun hT φ₁ φ₂ ↦ ?_, fun hD x y ↦ ?_⟩
  · have hφ₁ : φ₁ = semidirectDualEquiv.symm (semidirectDualEquiv φ₁) :=
      (semidirectDualEquiv.symm_apply_apply φ₁).symm
    have hφ₂ : φ₂ = semidirectDualEquiv.symm (semidirectDualEquiv φ₂) :=
      (semidirectDualEquiv.symm_apply_apply φ₂).symm
    rcases hp1 : semidirectDualEquiv φ₁ with ⟨a', x⟩
    rcases hp2 : semidirectDualEquiv φ₂ with ⟨b', y⟩
    rw [hφ₁, hφ₂, hp1, hp2]
    ext z
    · conv_rhs => rw [doubleRelRotaBaxterMap_apply]
      rw [double_coadjoint_pair_eq]
      simp only [doubleRelRotaBaxterMap_apply, LinearEquiv.apply_symm_apply, Semidirect.mul_fst,
        Semidirect.add_fst, Semidirect.neg_fst, Semidirect.inl_fst, Semidirect.inr_fst,
        add_zero, neg_mul_neg, map_neg, neg_neg, hT x y, leftMul_apply, rightMul_apply]
    · conv_rhs => rw [doubleRelRotaBaxterMap_apply]
      rw [double_coadjoint_pair_eq]
      have hzx : T (T z * x + z * T x) = T z * T x := by
        simpa only [leftMul_apply, rightMul_apply] using (hT z x).symm
      have hyz : T (T y * z + y * T z) = T y * T z := by
        simpa only [leftMul_apply, rightMul_apply] using (hT y z).symm
      have h1 := congrArg b' hzx
      have h2 := congrArg a' hyz
      simp only [map_add] at h1 h2
      simp only [doubleRelRotaBaxterMap_apply, LinearEquiv.apply_symm_apply, Semidirect.mul_snd,
        Semidirect.add_fst, Semidirect.add_snd, Semidirect.neg_fst,
        Semidirect.neg_snd, Semidirect.inl_fst, Semidirect.inl_snd, Semidirect.inr_fst,
        Semidirect.inr_snd, add_zero, LinearMap.add_apply, LinearMap.sub_apply,
        dualAction_apply, rightMul_apply, leftMul_apply, map_neg, LinearMap.dualMap_apply,
        LinearMap.comp_apply, LinearMap.neg_apply, LinearMap.zero_apply, neg_neg, neg_zero]
      rw [← h1, ← h2]
      ring
  · have hd0 := congrArg Semidirect.fst
      (hD (semidirectDualEquiv.symm (0, x)) (semidirectDualEquiv.symm (0, y)))
    conv_rhs at hd0 => rw [doubleRelRotaBaxterMap_apply]
    rw [double_coadjoint_pair_eq] at hd0
    simp only [doubleRelRotaBaxterMap_apply, LinearEquiv.apply_symm_apply, Semidirect.mul_fst,
      Semidirect.add_fst, Semidirect.neg_fst, Semidirect.inl_fst, Semidirect.inr_fst,
      add_zero, neg_mul_neg, map_neg, neg_neg] at hd0
    exact hd0

/-- Skew-symmetric 2-tensor `r_T = T - τ(T)` in `(A ⋉ A*) ⊗[R] (A ⋉ A*)` associated to an
`R`-linear endomorphism `T : A →ₗ[R] A` over a finitely generated free `R`-module `A`. -/
@[expose] noncomputable def doubleSkewTensor [Module.Free R A] [Module.Finite R A]
    (T : A →ₗ[R] A) : CoadjointDouble ⊗[R] CoadjointDouble :=
  let b := Module.Free.chooseBasis R A
  ∑ i, (Semidirect.inl (dualAction (rightMul R A)) (dualAction (leftMul R A)) (T (b i)) ⊗ₜ[R]
      Semidirect.inr (dualAction (rightMul R A)) (dualAction (leftMul R A)) (b.coord i) -
    Semidirect.inr (dualAction (rightMul R A)) (dualAction (leftMul R A)) (b.coord i) ⊗ₜ[R]
      Semidirect.inl (dualAction (rightMul R A)) (dualAction (leftMul R A)) (T (b i)))

/-- Definitional formula for `A3Associative.doubleSkewTensor`. -/
theorem doubleSkewTensor_def [Module.Free R A] [Module.Finite R A] (T : A →ₗ[R] A) :
    doubleSkewTensor T =
      let b := Module.Free.chooseBasis R A
      ∑ i, (Semidirect.inl (dualAction (rightMul R A)) (dualAction (leftMul R A)) (T (b i)) ⊗ₜ[R]
          Semidirect.inr (dualAction (rightMul R A)) (dualAction (leftMul R A)) (b.coord i) -
        Semidirect.inr (dualAction (rightMul R A)) (dualAction (leftMul R A)) (b.coord i) ⊗ₜ[R]
          Semidirect.inl (dualAction (rightMul R A)) (dualAction (leftMul R A)) (T (b i))) := rfl

/-- `doubleSkewTensor T` is always skew-symmetric in `(A ⋉ A*) ⊗[R] (A ⋉ A*)`. -/
theorem isSkewSymmetricTensor_doubleSkewTensor [Module.Free R A] [Module.Finite R A]
    (T : A →ₗ[R] A) : IsSkewSymmetricTensor (doubleSkewTensor T) := by
  rw [doubleSkewTensor_def]
  refine Finset.sum_induction _ (fun t ↦ IsSkewSymmetricTensor t)
    (fun _ _ h₁ h₂ ↦ h₁.add h₂) isSkewSymmetricTensor_zero fun i _ ↦ ?_
  exact isSkewSymmetricTensor_tmul_sub _ _

/-- The contraction `(doubleSkewTensor T)♯ : Module.Dual R (A ⋉ A*) →ₗ[R] A ⋉ A*` coincides with
`doubleRelRotaBaxterMap T`. -/
@[simp, grind =] theorem tensorSharp_doubleSkewTensor [Module.Free R A] [Module.Finite R A]
    (T : A →ₗ[R] A) :
    tensorSharp (doubleSkewTensor T) = doubleRelRotaBaxterMap T := by
  refine LinearMap.ext fun φ ↦ ?_
  let b := Module.Free.chooseBasis R A
  have hDual :
      (∑ i, (semidirectDualEquiv φ).1 (T (b i)) • b.coord i) =
        T.dualMap (semidirectDualEquiv φ).1 := by
    ext y
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
      smul_eq_mul, LinearMap.dualMap_apply]
    have hy := b.sum_repr y
    calc
      (∑ i, (semidirectDualEquiv φ).1 (T (b i)) * b.repr y i)
        = (semidirectDualEquiv φ).1 (T (∑ i, b.repr y i • b i)) := by
            simp only [map_sum, map_smul, smul_eq_mul, mul_comm]
      _ = (semidirectDualEquiv φ).1 (T y) := by rw [hy]
  simp only [doubleSkewTensor_def, map_sum, map_sub, LinearMap.sum_apply, LinearMap.sub_apply,
    tensorSharp_apply_tmul, semidirectDualEquiv_apply, Semidirect.inl_fst, Semidirect.inl_snd,
    Semidirect.inr_fst, Semidirect.inr_snd, map_zero, LinearMap.zero_apply, add_zero, zero_add,
    ← map_smul]
  rw [Finset.sum_sub_distrib,
    ← map_sum (Semidirect.inr (dualAction (rightMul R A)) (dualAction (leftMul R A))),
    ← map_sum (Semidirect.inl (dualAction (rightMul R A)) (dualAction (leftMul R A))),
    ← map_sum T]
  simp only [Module.Basis.coord_apply]
  rw [b.sum_repr, hDual, doubleRelRotaBaxterMap_apply, map_neg, sub_eq_neg_add]

/-- **Double Yang-Baxter equivalence**: on a finitely generated free admissible $A_3$-associative
`R`-algebra `A`, `T : A →ₗ[R] A` is a relative Rota-Baxter operator associated to `(L, R, A)` if
and only if `doubleSkewTensor T = T - τ(T)` is a skew-symmetric solution of the $A_3$-associative
Yang-Baxter equation in `Semidirect (dualAction (rightMul R A)) (dualAction (leftMul R A))`. -/
theorem isRelRotaBaxter_iff_isA3YangBaxterSolution_double [IsA3Associative A] [IsAntiFlexible A]
    [Module.Free R A] [Module.Finite R A] (T : A →ₗ[R] A) :
    IsRelRotaBaxter (leftMul R A) (rightMul R A) T ↔
      IsA3YangBaxterSolution (doubleSkewTensor T) := by
  have _ : IsA3Associative CoadjointDouble := IsA3Associative.semidirect_coadjoint R A
  rw [isRelRotaBaxter_iff_doubleRelRotaBaxter,
    isA3YangBaxterSolution_iff_isRelRotaBaxter (isSkewSymmetricTensor_doubleSkewTensor T),
    tensorSharp_doubleSkewTensor]

end DoubleRotaBaxter

/-! ### 6. Concrete Positive and Negative Witnesses -/

section Witnesses

private lemma lie2d_expand_rb (x : NonAbelianLie2D ℚ) :
    x = x.val 0 • NonAbelianLie2D.e₀ + x.val 1 • NonAbelianLie2D.e₁ := by
  ext i; fin_cases i <;> simp

/-- Positive witness: `tensorSharp nonAbelianLie2DRMatrix` on `NonAbelianLie2D ℚ` is a relative
Rota-Baxter operator associated to `(R*, L*, A*)`. -/
theorem nonAbelianLie2D_rMatrix_isRelRotaBaxter :
    IsRelRotaBaxter
      (dualAction (rightMul ℚ (NonAbelianLie2D ℚ)))
      (dualAction (leftMul ℚ (NonAbelianLie2D ℚ)))
      (tensorSharp nonAbelianLie2DRMatrix) := by
  obtain ⟨hskew, hyb, _, _⟩ := nonAbelianLie2D_rMatrix_isTriangular
  exact (isA3YangBaxterSolution_iff_isRelRotaBaxter hskew).mp hyb

/-- Explicit non-zero Rota-Baxter operator `T(e₀) = e₁`, `T(e₁) = 0` on `NonAbelianLie2D ℚ`. -/
@[expose] def nonAbelianLie2DRotaBaxter : NonAbelianLie2D ℚ →ₗ[ℚ] NonAbelianLie2D ℚ where
  toFun x := x.val 0 • NonAbelianLie2D.e₁
  map_add' x y := by simp [add_smul]
  map_smul' c x := by simp [mul_smul]

/-- Definitional formula for `A3Associative.nonAbelianLie2DRotaBaxter`. -/
theorem nonAbelianLie2DRotaBaxter_def :
    nonAbelianLie2DRotaBaxter =
      { toFun := fun x : NonAbelianLie2D ℚ ↦ x.val 0 • NonAbelianLie2D.e₁
        map_add' := fun x y ↦ by simp [add_smul]
        map_smul' := fun c x ↦ by simp [mul_smul] } := rfl

@[simp, grind =] theorem nonAbelianLie2DRotaBaxter_apply (x : NonAbelianLie2D ℚ) :
    nonAbelianLie2DRotaBaxter x = x.val 0 • NonAbelianLie2D.e₁ := rfl

/-- Positive lifting witness on `NonAbelianLie2D ℚ`: `nonAbelianLie2DRotaBaxter` is a non-zero
Rota-Baxter operator on `NonAbelianLie2D ℚ`, and its double lift
`doubleSkewTensor nonAbelianLie2DRotaBaxter` is a non-zero skew-symmetric solution of the
$A_3$-associative Yang-Baxter equation on the coadjoint semi-direct product. -/
private theorem nonAbelianLie2D_doubleSkewTensor_witness :
    nonAbelianLie2DRotaBaxter ≠ 0 ∧
      IsRelRotaBaxter (leftMul ℚ (NonAbelianLie2D ℚ)) (rightMul ℚ (NonAbelianLie2D ℚ))
        nonAbelianLie2DRotaBaxter ∧
      doubleSkewTensor nonAbelianLie2DRotaBaxter ≠ 0 ∧
      IsSkewSymmetricTensor (doubleSkewTensor nonAbelianLie2DRotaBaxter) ∧
      IsA3YangBaxterSolution (doubleSkewTensor nonAbelianLie2DRotaBaxter) := by
  have hneT : nonAbelianLie2DRotaBaxter ≠ 0 := by
    intro h0
    have h1 := congrArg (fun f ↦ (f NonAbelianLie2D.e₀).val 1) h0
    simp at h1
  have hrb :
      IsRelRotaBaxter (leftMul ℚ (NonAbelianLie2D ℚ)) (rightMul ℚ (NonAbelianLie2D ℚ))
        nonAbelianLie2DRotaBaxter := by
    intro u v
    have hmul :
        nonAbelianLie2DRotaBaxter u * nonAbelianLie2DRotaBaxter v = 0 := by
      simp only [nonAbelianLie2DRotaBaxter_apply, smul_mul_assoc, mul_smul_comm,
        NonAbelianLie2D.e₁_mul_e₁, smul_zero]
    have harg :
        leftMul ℚ (NonAbelianLie2D ℚ) (nonAbelianLie2DRotaBaxter u) v +
          rightMul ℚ (NonAbelianLie2D ℚ) (nonAbelianLie2DRotaBaxter v) u = 0 := by
      conv_lhs => rw [lie2d_expand_rb u, lie2d_expand_rb v]
      simp only [leftMul_apply, rightMul_apply, nonAbelianLie2DRotaBaxter_apply,
        NonAbelianLie2D.add_val, NonAbelianLie2D.smul_val, NonAbelianLie2D.e₀_val_zero,
        NonAbelianLie2D.e₁_val_zero, smul_eq_mul, mul_one, mul_zero, add_zero,
        mul_add, add_mul, smul_mul_assoc, mul_smul_comm,
        NonAbelianLie2D.e₁_mul_e₀, NonAbelianLie2D.e₁_mul_e₁, NonAbelianLie2D.e₀_mul_e₁,
        smul_zero, smul_neg]
      abel
    rw [hmul, harg, map_zero]
  have hner : doubleSkewTensor nonAbelianLie2DRotaBaxter ≠ 0 := by
    intro h0
    have hsharp := congrArg tensorSharp h0
    rw [tensorSharp_doubleSkewTensor, tensorSharp_zero] at hsharp
    have hval := congrArg
      (fun f ↦ (f (semidirectDualEquiv.symm (0, NonAbelianLie2D.e₀))).fst.val 1) hsharp
    simp at hval
  exact ⟨hneT, hrb, hner,
    isSkewSymmetricTensor_doubleSkewTensor nonAbelianLie2DRotaBaxter,
    (isRelRotaBaxter_iff_isA3YangBaxterSolution_double nonAbelianLie2DRotaBaxter).mp hrb⟩

/-- Negative witness on `AdmissibleEx213 ℚ`: `tensorSharp admissibleEx213RMatrix` is not a
relative Rota-Baxter operator associated to `(R*, L*, A*)`. -/
theorem admissibleEx213_rMatrix_not_isRelRotaBaxter :
    ¬ IsRelRotaBaxter
        (dualAction (rightMul ℚ (AdmissibleEx213 ℚ)))
        (dualAction (leftMul ℚ (AdmissibleEx213 ℚ)))
        (tensorSharp admissibleEx213RMatrix) := by
  obtain ⟨hskew, hnyb, _⟩ := admissibleEx213_rMatrix_not_yangBaxter
  rw [← isA3YangBaxterSolution_iff_isRelRotaBaxter hskew]
  exact hnyb

/-- Negative witness on `AdmissibleEx213 ℚ`: the identity map is not a Rota-Baxter operator on
`AdmissibleEx213 ℚ`, and its double lift `doubleSkewTensor LinearMap.id` fails the
$A_3$-associative Yang-Baxter equation. -/
theorem admissibleEx213_id_not_isRelRotaBaxter :
    ¬ IsRelRotaBaxter (leftMul ℚ (AdmissibleEx213 ℚ)) (rightMul ℚ (AdmissibleEx213 ℚ))
        (LinearMap.id : AdmissibleEx213 ℚ →ₗ[ℚ] AdmissibleEx213 ℚ) ∧
      ¬ IsA3YangBaxterSolution
        (doubleSkewTensor (LinearMap.id : AdmissibleEx213 ℚ →ₗ[ℚ] AdmissibleEx213 ℚ)) := by
  have hnid :
      ¬ IsRelRotaBaxter (leftMul ℚ (AdmissibleEx213 ℚ)) (rightMul ℚ (AdmissibleEx213 ℚ))
          (LinearMap.id : AdmissibleEx213 ℚ →ₗ[ℚ] AdmissibleEx213 ℚ) := by
    intro hid
    have h1 := congrArg (fun x : AdmissibleEx213 ℚ ↦ x.val 1)
      (hid AdmissibleEx213.e₁ AdmissibleEx213.e₁)
    simp only [LinearMap.id_apply, AdmissibleEx213.e₁_mul_e₁, leftMul_apply, rightMul_apply,
      AdmissibleEx213.add_val, AdmissibleEx213.e₁_val_one] at h1
    norm_num at h1
  refine ⟨hnid, fun hyb ↦ hnid ?_⟩
  exact (isRelRotaBaxter_iff_isA3YangBaxterSolution_double
    (LinearMap.id : AdmissibleEx213 ℚ →ₗ[ℚ] AdmissibleEx213 ℚ)).mpr hyb

end Witnesses

end PaperLib.A3Associative
