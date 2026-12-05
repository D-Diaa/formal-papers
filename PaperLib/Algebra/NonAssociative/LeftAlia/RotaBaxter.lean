module

public import PaperLib.Algebra.NonAssociative.LeftAlia.YangBaxter
public import Mathlib.LinearAlgebra.Dimension.Free

import Mathlib.RingTheory.Finiteness.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Relative Rota-Baxter Operators, Sharp Contractions, and Symplectic Left-Alia Algebras

This module develops relative Rota-Baxter operators on left-Alia (left anti-Lie-admissible) algebras
over an arbitrary commutative ring `R`, building on the unbundled bilinear bracket `μ : A →ₗ[R] A
→ₗ[R] A` and representation theory of `PaperLib.Algebra.NonAssociative.LeftAlia`:

1. **Relative Rota-Baxter operators**: defines `PaperLib.LeftAlia.IsRelRotaBaxterOp μ l r T` (`μ (T
   u) (T v) = T (l (T u) v + r (T v) u)`) and establishes its basic closure properties.
2. **Sharp contraction `tensorSharp` and coadjoint ALYBE**: defines `PaperLib.LeftAlia.tensorSharp`,
   proves the pairing identities `pair_tensorSharp`, `pairTensor2_eq_pair_tensorSharp`,
   `pair_tensorSharp_skew`, and `pair_tensorSharp_alybeTensor`, characterizes solutions of the
   left-Alia Yang--Baxter equation via `IsSkewSymmTensor.satisfiesALYBE_iff_isRelRotaBaxterOp`, and
   proves functoriality, injectivity on free modules, and dual-map intertwining.
3. **Linear-map lift `skewDualTensor` and double ALYBE**: defines
   `PaperLib.LeftAlia.dualTensorOfLinearMap`, `PaperLib.LeftAlia.sharpDualTensor`,
   `PaperLib.LeftAlia.skewDualTensor`, and `PaperLib.LeftAlia.prodDualEquiv` on the canonical
   product `A × Module.Dual R V`, proving that `T` is a relative Rota-Baxter operator if and only if
   `skewDualTensor T` solves the ALYBE on the coadjoint semi-direct product, together with the
   tensor intertwining characterization `lTensor_skewDualTensor_eq_rTensor_iff`.
4. **Symplectic left-Alia algebras**: defines `PaperLib.LeftAlia.IsSymplectic` and
   `PaperLib.LeftAlia.symplecticFormOfEquiv`, and characterizes invertible skew-symmetric ALYBE
   solutions via nondegenerate symplectic forms
   (`IsSkewSymmTensor.satisfiesALYBE_iff_isSymplectic`).
5. **Nontrivial witnesses over `ℚ`**: supplies 3-dimensional positive and negative witnesses on `Fin
   3 → ℚ` (using `triangularBracketRat`, `triangularRMatrixRat`, `witnessBracketRat`, and
   `nonALYBERMatrixRat`) as well as a 2-dimensional nondegenerate symplectic witness on `Fin 2 → ℚ`.

## Main declarations

- `PaperLib.LeftAlia.IsRelRotaBaxterOp`, `PaperLib.LeftAlia.isRelRotaBaxterOp_def`,
  `PaperLib.LeftAlia.isRelRotaBaxterOp_iff`, `PaperLib.LeftAlia.IsRelRotaBaxterOp.apply`,
  `PaperLib.LeftAlia.isRelRotaBaxterOp_zero`, `PaperLib.LeftAlia.IsRelRotaBaxterOp.smul`.
- `PaperLib.LeftAlia.tensorSharp`, `PaperLib.LeftAlia.pair_tensorSharp`,
  `PaperLib.LeftAlia.pairTensor2_eq_pair_tensorSharp`, `PaperLib.LeftAlia.pair_tensorSharp_skew`,
  `PaperLib.LeftAlia.pair_tensorSharp_alybeTensor`,
  `PaperLib.LeftAlia.IsSkewSymmTensor.satisfiesALYBE_iff_isRelRotaBaxterOp`,
  `PaperLib.LeftAlia.tensorSharp_lTensor`, `PaperLib.LeftAlia.tensorSharp_rTensor`,
  `PaperLib.LeftAlia.pair_tensorSharp_dualMap`, `PaperLib.LeftAlia.tensorSharp_injective`,
  `PaperLib.LeftAlia.comp_tensorSharp_eq_iff_of_injective`,
  `PaperLib.LeftAlia.comp_tensorSharp_eq_iff`.
- `PaperLib.LeftAlia.dualTensorOfLinearMap`, `PaperLib.LeftAlia.sharpDualTensor`,
  `PaperLib.LeftAlia.skewDualTensor`, `PaperLib.LeftAlia.isSkewSymmTensor_skewDualTensor`,
  `PaperLib.LeftAlia.prodDualEquiv`, `PaperLib.LeftAlia.tensorSharp_skewDualTensor`,
  `PaperLib.LeftAlia.isRelRotaBaxterOp_iff_satisfiesALYBE_skewDualTensor`,
  `PaperLib.LeftAlia.lTensor_skewDualTensor_eq_rTensor_iff`.
- `PaperLib.LeftAlia.IsSymplectic`, `PaperLib.LeftAlia.symplecticFormOfEquiv`,
  `PaperLib.LeftAlia.symplecticFormOfEquiv_nondegenerate`,
  `PaperLib.LeftAlia.IsSkewSymmTensor.satisfiesALYBE_iff_isSymplectic`.
- `PaperLib.LeftAlia.tensorSharp_triangularRMatrixRat_ne_zero`,
  `PaperLib.LeftAlia.isRelRotaBaxterOp_tensorSharp_triangularRMatrixRat`,
  `PaperLib.LeftAlia.triangularRotaBaxterRat`,
  `PaperLib.LeftAlia.isRelRotaBaxterOp_triangularRotaBaxterRat`,
  `PaperLib.LeftAlia.satisfiesALYBE_skewDualTensor_triangularRotaBaxterRat`,
  `PaperLib.LeftAlia.not_isRelRotaBaxterOp_id_triangularBracketRat`,
  `PaperLib.LeftAlia.not_satisfiesALYBE_skewDualTensor_id_triangularBracketRat`,
  `PaperLib.LeftAlia.not_isRelRotaBaxterOp_tensorSharp_nonALYBERMatrixRat`,
  `PaperLib.LeftAlia.symplecticBracket2Rat`,
  `PaperLib.LeftAlia.isSymplectic_symplecticBracket2Rat`.
-/

public section

open scoped TensorProduct

namespace PaperLib.LeftAlia

/-! ### 1. Relative Rota-Baxter operators -/

section RelRotaBaxterOp

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- An `R`-linear map `T : V →ₗ[R] A` is a *relative Rota-Baxter operator* on `(A, μ)` associated
to `l, r : A →ₗ[R] Module.End R V` if `μ (T u) (T v) = T (l (T u) v + r (T v) u)` for all
`u, v : V`. -/
@[expose] def IsRelRotaBaxterOp (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V)
    (T : V →ₗ[R] A) : Prop :=
  ∀ u v : V, μ (T u) (T v) = T (l (T u) v + r (T v) u)

/-- Definitional unfolding of `PaperLib.LeftAlia.IsRelRotaBaxterOp`. -/
theorem isRelRotaBaxterOp_def (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V)
    (T : V →ₗ[R] A) :
    IsRelRotaBaxterOp μ l r T ↔ ∀ u v : V, μ (T u) (T v) = T (l (T u) v + r (T v) u) :=
  Iff.rfl

/-- Pointwise characterization of `PaperLib.LeftAlia.IsRelRotaBaxterOp`. -/
theorem isRelRotaBaxterOp_iff (μ : A →ₗ[R] A →ₗ[R] A)
    (l r : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    IsRelRotaBaxterOp μ l r T ↔ ∀ u v : V, μ (T u) (T v) = T (l (T u) v + r (T v) u) :=
  Iff.rfl

/-- Pointwise evaluation of a relative Rota-Baxter operator `h : IsRelRotaBaxterOp μ l r T`. -/
theorem IsRelRotaBaxterOp.apply {μ : A →ₗ[R] A →ₗ[R] A} {l r : A →ₗ[R] Module.End R V}
    {T : V →ₗ[R] A} (h : IsRelRotaBaxterOp μ l r T) (u v : V) :
    μ (T u) (T v) = T (l (T u) v + r (T v) u) :=
  h u v

/-- The zero `R`-linear map is a relative Rota-Baxter operator for any `(μ, l, r)`. -/
theorem isRelRotaBaxterOp_zero (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) :
    IsRelRotaBaxterOp μ l r (0 : V →ₗ[R] A) := fun _ _ ↦ by simp

/-- Relative Rota-Baxter operators are closed under `R`-scalar multiplication. -/
theorem IsRelRotaBaxterOp.smul (c : R) {μ : A →ₗ[R] A →ₗ[R] A} {l r : A →ₗ[R] Module.End R V}
    {T : V →ₗ[R] A} (h : IsRelRotaBaxterOp μ l r T) :
    IsRelRotaBaxterOp μ l r (c • T) := fun u v ↦ by
  simp only [LinearMap.smul_apply, map_smul, map_add, smul_add, smul_smul, h.apply u v]

end RelRotaBaxterOp

/-! ### 2. Sharp contraction `tensorSharp`, coadjoint ALYBE, and intertwining -/

section TensorSharp

variable {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B]

/-- Sharp contraction map `tensorSharp r : Module.Dual R A →ₗ[R] B` associated to `r : A ⊗[R] B`,
sending `a ⊗ₜ b` to `fun a' ↦ a' a • b`. -/
@[expose] def tensorSharp : (A ⊗[R] B) →ₗ[R] Module.Dual R A →ₗ[R] B :=
  dualTensorHom R (Module.Dual R A) B ∘ₗ (Module.Dual.eval R A).rTensor B

/-- Definitional unfolding of `PaperLib.LeftAlia.tensorSharp`. -/
theorem tensorSharp_def :
    (tensorSharp (R := R) (A := A) (B := B)) =
      dualTensorHom R (Module.Dual R A) B ∘ₗ (Module.Dual.eval R A).rTensor B := rfl

@[simp, grind =] theorem tensorSharp_tmul (a : A) (b : B) (a' : Module.Dual R A) :
    tensorSharp (a ⊗ₜ[R] b) a' = a' a • b := rfl

/-- `tensorSharp 0 = 0`. -/
@[grind =] theorem tensorSharp_zero : tensorSharp (0 : A ⊗[R] B) = 0 := map_zero _

/-- Additivity of `PaperLib.LeftAlia.tensorSharp`. -/
@[grind =] theorem tensorSharp_add (r s : A ⊗[R] B) :
    tensorSharp (r + s) = tensorSharp r + tensorSharp s := map_add _ _ _

/-- Scalar-linearity of `PaperLib.LeftAlia.tensorSharp`. -/
@[grind =] theorem tensorSharp_smul (c : R) (r : A ⊗[R] B) :
    tensorSharp (c • r) = c • tensorSharp r := map_smul _ _ _

/-- Negation under `PaperLib.LeftAlia.tensorSharp`. -/
theorem tensorSharp_neg (r : A ⊗[R] B) :
    tensorSharp (-r) = -tensorSharp r := map_neg _ _

/-- Subtraction under `PaperLib.LeftAlia.tensorSharp`. -/
theorem tensorSharp_sub (r s : A ⊗[R] B) :
    tensorSharp (r - s) = tensorSharp r - tensorSharp s := map_sub _ _ _

/-- Canonical pairing characterization `c' (tensorSharp r u') = dualDistrib (u' ⊗ₜ c') r`. -/
theorem pair_tensorSharp (r : A ⊗[R] B) (u' : Module.Dual R A) (c' : Module.Dual R B) :
    c' (tensorSharp r u') = TensorProduct.dualDistrib R A B (u' ⊗ₜ[R] c') r :=
  r.inductionOn
    (fun a b ↦ by
      simp only [tensorSharp_tmul, TensorProduct.dualDistrib_apply, map_smul, smul_eq_mul])
    (fun r₁ r₂ h₁ h₂ ↦ by simp only [LinearMap.add_apply, map_add, h₁, h₂])

end TensorSharp

section TensorSharpSkewAndALYBE

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- On `A ⊗[R] A`, `pairTensor2 u' c' r` agrees with `c' (tensorSharp r u')`. -/
theorem pairTensor2_eq_pair_tensorSharp (r : A ⊗[R] A) (u' c' : Module.Dual R A) :
    pairTensor2 u' c' r = c' (tensorSharp r u') := by
  rw [pairTensor2_def, pair_tensorSharp]

/-- For a skew-symmetric 2-tensor `r : A ⊗[R] A`, `tensorSharp r` is skew-adjoint:
`b' (tensorSharp r a') = -a' (tensorSharp r b')`. -/
theorem pair_tensorSharp_skew {r : A ⊗[R] A} (hr : IsSkewSymmTensor r)
    (a' b' : Module.Dual R A) :
    b' (tensorSharp r a') = -a' (tensorSharp r b') := by
  rw [← pairTensor2_eq_pair_tensorSharp, ← pairTensor2_eq_pair_tensorSharp, hr.pairTensor2_swap]

private lemma pairTensor3_alybeBilin_tensorSharp (μ : A →ₗ[R] A →ₗ[R] A)
    (a' b' c' : Module.Dual R A) (r₁ r₂ : A ⊗[R] A) :
    pairTensor3 c' a' b' (alybeBilin μ r₁ r₂) =
      c' (μ (tensorSharp (tensorSwap R A r₁) a') (tensorSharp (tensorSwap R A r₂) b')) -
        (negDualMap (leftMul μ) - negDualMap (rightMul μ))
          (tensorSharp (tensorSwap R A r₂) b') a' (tensorSharp r₁ c') +
        negDualMap (leftMul μ) (tensorSharp r₂ a') b' (tensorSharp r₁ c') := by
  let L : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] R :=
    LinearMap.mk₂ R
      (fun s₁ s₂ ↦ pairTensor3 c' a' b' (alybeBilin μ s₁ s₂))
      (fun s₁ s₁' s₂ ↦ by simp only [map_add, LinearMap.add_apply])
      (fun k s₁ s₂ ↦ by simp only [map_smul, LinearMap.smul_apply, smul_eq_mul])
      (fun s₁ s₂ s₂' ↦ by simp only [map_add])
      (fun k s₁ s₂ ↦ by simp only [map_smul, smul_eq_mul])
  let Rhs : (A ⊗[R] A) →ₗ[R] (A ⊗[R] A) →ₗ[R] R :=
    LinearMap.mk₂ R
      (fun s₁ s₂ ↦
        c' (μ (tensorSharp (tensorSwap R A s₁) a') (tensorSharp (tensorSwap R A s₂) b')) -
          (negDualMap (leftMul μ) - negDualMap (rightMul μ))
            (tensorSharp (tensorSwap R A s₂) b') a' (tensorSharp s₁ c') +
          negDualMap (leftMul μ) (tensorSharp s₂ a') b' (tensorSharp s₁ c'))
      (fun s₁ s₁' s₂ ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply]
        abel)
      (fun k s₁ s₂ ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
        ring)
      (fun s₁ s₂ s₂' ↦ by
        simp only [map_add, LinearMap.add_apply, LinearMap.sub_apply]
        abel)
      (fun k s₁ s₂ ↦ by
        simp only [map_smul, LinearMap.smul_apply, LinearMap.sub_apply, smul_eq_mul]
        ring)
  have hLR : L = Rhs := by
    refine TensorProduct.ext' fun u₁ v₁ ↦ TensorProduct.ext' fun u₂ v₂ ↦ ?_
    simp only [L, Rhs, LinearMap.mk₂_apply, pairTensor3_alybeBilin, tensorSwap_tmul,
      tensorSharp_tmul, map_sub, map_smul, LinearMap.smul_apply, LinearMap.sub_apply,
      negDualMap_apply, leftMul_apply, rightMul_apply, smul_eq_mul]
    ring
  exact DFunLike.congr_fun (DFunLike.congr_fun hLR r₁) r₂

/-- Exact pairing identity relating the coadjoint relative Rota-Baxter defect of `tensorSharp r`
to `pairTensor3 c' a' b' (alybeTensor μ r)` for any skew-symmetric 2-tensor `r : A ⊗[R] A`. -/
theorem pair_tensorSharp_alybeTensor {r : A ⊗[R] A} (hr : IsSkewSymmTensor r)
    (μ : A →ₗ[R] A →ₗ[R] A) (a' b' c' : Module.Dual R A) :
    c' (μ (tensorSharp r a') (tensorSharp r b') -
        tensorSharp r (negDualMap (leftMul μ) (tensorSharp r a') b' +
          (negDualMap (leftMul μ) - negDualMap (rightMul μ)) (tensorSharp r b') a')) =
      pairTensor3 c' a' b' (alybeTensor μ r) := by
  rw [alybeTensor_def, pairTensor3_alybeBilin_tensorSharp, hr.tensorSwap_eq_neg]
  simp only [LinearMap.neg_apply, map_neg, neg_neg, LinearMap.sub_apply,
    sub_neg_eq_add, map_sub]
  rw [pair_tensorSharp_skew hr _ c']
  simp only [LinearMap.add_apply, LinearMap.sub_apply]
  abel

/-- Coadjoint relative Rota-Baxter characterization: on a finitely generated free `R`-module `A`,
a skew-symmetric 2-tensor `r : A ⊗[R] A` solves the left-Alia Yang--Baxter equation on `(A, μ)`
if and only if `tensorSharp r` is a relative Rota-Baxter operator associated to the coadjoint
representation `(negDualMap (leftMul μ), negDualMap (leftMul μ) - negDualMap (rightMul μ))`. -/
theorem IsSkewSymmTensor.satisfiesALYBE_iff_isRelRotaBaxterOp [Module.Free R A] [Module.Finite R A]
    {r : A ⊗[R] A} (hr : IsSkewSymmTensor r) (μ : A →ₗ[R] A →ₗ[R] A) :
    SatisfiesALYBE μ r ↔
      IsRelRotaBaxterOp μ (negDualMap (leftMul μ))
        (negDualMap (leftMul μ) - negDualMap (rightMul μ)) (tensorSharp r) := by
  rw [satisfiesALYBE_iff, isRelRotaBaxterOp_iff]
  refine ⟨fun hyb a' b' ↦ ?_, fun hrb ↦ ?_⟩
  · apply (Module.evalEquiv R A).injective
    ext c'
    have hp := pair_tensorSharp_alybeTensor hr μ a' b' c'
    rw [hyb, map_zero, map_sub] at hp
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply]
    exact eq_of_sub_eq_zero hp
  · apply eq_zero_of_forall_pairTensor3_eq_zero
    intro c' a' b'
    rw [← pair_tensorSharp_alybeTensor hr μ a' b' c', hrb a' b', sub_self, map_zero]

end TensorSharpSkewAndALYBE

section TensorSharpIntertwining

variable {R A B C : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

/-- Left functoriality of `tensorSharp`: `tensorSharp (N.lTensor C r) = N ∘ₗ tensorSharp r`. -/
theorem tensorSharp_lTensor (N : A →ₗ[R] B) (r : C ⊗[R] A) :
    tensorSharp (N.lTensor C r) = N ∘ₗ tensorSharp r := by
  refine r.inductionOn (fun c a ↦ ?_) (fun r₁ r₂ h₁ h₂ ↦ by
    simp only [map_add, LinearMap.comp_add, h₁, h₂])
  ext c'
  simp only [LinearMap.lTensor_tmul, tensorSharp_tmul, LinearMap.comp_apply, map_smul]

/-- Right functoriality of `tensorSharp`:
`tensorSharp (S.rTensor B r) = tensorSharp r ∘ₗ S.dualMap`. -/
theorem tensorSharp_rTensor (S : C →ₗ[R] A) (r : C ⊗[R] B) :
    tensorSharp (S.rTensor B r) = tensorSharp r ∘ₗ S.dualMap := by
  refine r.inductionOn (fun c b ↦ ?_) (fun r₁ r₂ h₁ h₂ ↦ by
    simp only [map_add, LinearMap.add_comp, h₁, h₂])
  ext a'
  simp only [LinearMap.rTensor_tmul, tensorSharp_tmul, LinearMap.comp_apply,
    LinearMap.dualMap_apply]

/-- Pairing identity relating the dual-map intertwining defect of `tensorSharp r` with
`pairTensor2 a' b' (N.lTensor A r - S.rTensor A r)`. -/
theorem pair_tensorSharp_dualMap (N S : A →ₗ[R] A) (r : A ⊗[R] A)
    (a' b' : Module.Dual R A) :
    b' (N (tensorSharp r a') - tensorSharp r (S.dualMap a')) =
      pairTensor2 a' b' (N.lTensor A r - S.rTensor A r) := by
  rw [← LinearMap.comp_apply (f := N), ← tensorSharp_lTensor,
    ← LinearMap.comp_apply (f := tensorSharp r), ← tensorSharp_rTensor,
    ← LinearMap.sub_apply, ← map_sub, pairTensor2_eq_pair_tensorSharp]

/-- Injectivity of `tensorSharp : (A ⊗[R] B) →ₗ[R] Module.Dual R A →ₗ[R] B` over free
`R`-modules `A` and `B`. -/
theorem tensorSharp_injective [Module.Free R A] [Module.Free R B] :
    Function.Injective (tensorSharp (R := R) (A := A) (B := B)) := by
  rw [injective_iff_map_eq_zero]
  intro t ht
  let bA := Module.Free.chooseBasis R A
  let bB := Module.Free.chooseBasis R B
  let bb := bA.tensorProduct bB
  apply bb.repr.injective
  ext ⟨i, j⟩
  simp only [LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply]
  have hpair :
      TensorProduct.dualDistrib R A B (bA.coord i ⊗ₜ[R] bB.coord j) t = 0 := by
    rw [← pair_tensorSharp, ht, LinearMap.zero_apply, map_zero]
  have hlin (f : (Module.Free.ChooseBasisIndex R A × Module.Free.ChooseBasisIndex R B) →₀ R) :
      TensorProduct.dualDistrib R A B (bA.coord i ⊗ₜ[R] bB.coord j) (bb.repr.symm f) =
        f (i, j) := by
    refine Finsupp.induction f (by simp) fun p c g _ _ hg ↦ ?_
    have hsingle : bb.repr.symm (Finsupp.single p c) = c • (bA p.1 ⊗ₜ[R] bB p.2) := by
      have h1 : Finsupp.single p c = c • bb.repr (bA p.1 ⊗ₜ[R] bB p.2) := by
        have hs := bb.repr_self p
        rw [Module.Basis.tensorProduct_apply] at hs
        rw [hs, Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [h1, map_smul, LinearEquiv.symm_apply_apply]
    simp only [map_add, hsingle, map_smul, TensorProduct.dualDistrib_apply,
      Module.Basis.coord_apply, smul_eq_mul, hg, Finsupp.coe_add, Pi.add_apply]
    by_cases hij : p = (i, j)
    · subst hij
      simp only [Module.Basis.repr_self, Finsupp.single_eq_same, mul_one]
    · have hne : p.1 ≠ i ∨ p.2 ≠ j := by
        by_contra! h
        exact hij (Prod.ext h.1 h.2)
      rcases hne with h1 | h2
      · simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm h1),
          Finsupp.single_eq_of_ne (Ne.symm hij)]
      · simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne (Ne.symm h2),
          Finsupp.single_eq_of_ne (Ne.symm hij)]
  have hsum := hlin (bb.repr t)
  rw [bb.repr.symm_apply_apply] at hsum
  exact hsum.symm.trans hpair

/-- Equivalence between `N ∘ₗ tensorSharp r = tensorSharp r ∘ₗ S.dualMap` and
`S.rTensor A r = N.lTensor A r` whenever `tensorSharp` is injective. -/
theorem comp_tensorSharp_eq_iff_of_injective
    (hInj : Function.Injective (tensorSharp (R := R) (A := A) (B := A)))
    (N S : A →ₗ[R] A) (r : A ⊗[R] A) :
    N ∘ₗ tensorSharp r = tensorSharp r ∘ₗ S.dualMap ↔ S.rTensor A r = N.lTensor A r := by
  rw [← tensorSharp_lTensor, ← tensorSharp_rTensor]
  exact ⟨fun h ↦ (hInj h).symm, fun h ↦ congrArg tensorSharp h.symm⟩

/-- On any free `R`-module `A`, `N ∘ₗ tensorSharp r = tensorSharp r ∘ₗ S.dualMap` if and only
if `S.rTensor A r = N.lTensor A r`. -/
theorem comp_tensorSharp_eq_iff [Module.Free R A] (N S : A →ₗ[R] A) (r : A ⊗[R] A) :
    N ∘ₗ tensorSharp r = tensorSharp r ∘ₗ S.dualMap ↔ S.rTensor A r = N.lTensor A r :=
  comp_tensorSharp_eq_iff_of_injective tensorSharp_injective N S r

end TensorSharpIntertwining

/-! ### 3. Linear-map lift `skewDualTensor`, double ALYBE, and intertwining -/

section DualTensorOfLinearMap

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V] [Module.Free R V] [Module.Finite R V]

/-- Canonical 2-tensor `dualTensorOfLinearMap T : Module.Dual R V ⊗[R] A` corresponding to a
linear map `T : V →ₗ[R] A` over a finitely generated free `R`-module `V`. -/
@[expose] noncomputable def dualTensorOfLinearMap (T : V →ₗ[R] A) : Module.Dual R V ⊗[R] A :=
  (dualTensorHomEquiv R V A).symm T

/-- Definitional unfolding of `PaperLib.LeftAlia.dualTensorOfLinearMap`. -/
theorem dualTensorOfLinearMap_def (T : V →ₗ[R] A) :
    dualTensorOfLinearMap T = (dualTensorHomEquiv R V A).symm T := rfl

/-- Applying `dualTensorHom R V A` to `dualTensorOfLinearMap T` recovers `T`. -/
@[simp, grind =] theorem dualTensorHom_dualTensorOfLinearMap (T : V →ₗ[R] A) :
    dualTensorHom R V A (dualTensorOfLinearMap T) = T := by
  rw [dualTensorOfLinearMap_def, dualTensorHom_dualTensorHomEquiv_symm]

/-- Additivity of `PaperLib.LeftAlia.dualTensorOfLinearMap`. -/
theorem dualTensorOfLinearMap_add (T₁ T₂ : V →ₗ[R] A) :
    dualTensorOfLinearMap (T₁ + T₂) = dualTensorOfLinearMap T₁ + dualTensorOfLinearMap T₂ :=
  map_add _ _ _

/-- Scalar-linearity of `PaperLib.LeftAlia.dualTensorOfLinearMap`. -/
theorem dualTensorOfLinearMap_smul (c : R) (T : V →ₗ[R] A) :
    dualTensorOfLinearMap (c • T) = c • dualTensorOfLinearMap T :=
  map_smul _ _ _

/-- Injectivity of `PaperLib.LeftAlia.dualTensorOfLinearMap`. -/
theorem dualTensorOfLinearMap_injective :
    Function.Injective (dualTensorOfLinearMap (R := R) (A := A) (V := V)) :=
  (dualTensorHomEquiv R V A).symm.injective

/-- Pairing characterization of `dualTensorOfLinearMap T` against `eval R V u ⊗ₜ a'`. -/
@[simp, grind =] theorem dualDistrib_dualTensorOfLinearMap (T : V →ₗ[R] A) (u : V)
    (a' : Module.Dual R A) :
    TensorProduct.dualDistrib R (Module.Dual R V) A (Module.Dual.eval R V u ⊗ₜ[R] a')
        (dualTensorOfLinearMap T) =
      a' (T u) := by
  have hpair (t : Module.Dual R V ⊗[R] A) :
      TensorProduct.dualDistrib R (Module.Dual R V) A (Module.Dual.eval R V u ⊗ₜ[R] a') t =
        a' (dualTensorHom R V A t u) :=
    t.inductionOn
      (fun ξ a ↦ by
        simp only [TensorProduct.dualDistrib_apply, Module.Dual.eval_apply,
          dualTensorHom_apply, map_smul, smul_eq_mul, mul_comm])
      (fun t₁ t₂ h₁ h₂ ↦ by simp only [map_add, LinearMap.add_apply, h₁, h₂])
  rw [hpair, dualTensorHom_dualTensorOfLinearMap]

/-- Sharp evaluation of `dualTensorOfLinearMap T` at `Module.Dual.eval R V u` equals `T u`. -/
@[simp, grind =] theorem tensorSharp_dualTensorOfLinearMap (T : V →ₗ[R] A) (u : V) :
    tensorSharp (dualTensorOfLinearMap T) (Module.Dual.eval R V u) = T u := by
  have hsharp (t : Module.Dual R V ⊗[R] A) :
      tensorSharp t (Module.Dual.eval R V u) = dualTensorHom R V A t u :=
    t.inductionOn
      (fun ξ a ↦ by simp only [tensorSharp_tmul, Module.Dual.eval_apply, dualTensorHom_apply])
      (fun t₁ t₂ h₁ h₂ ↦ by simp only [LinearMap.add_apply, map_add, h₁, h₂])
  rw [hsharp, dualTensorHom_dualTensorOfLinearMap]

/-- Post-composition corresponds to `N.lTensor` on `dualTensorOfLinearMap`. -/
theorem dualTensorOfLinearMap_comp_left {B : Type*} [AddCommGroup B] [Module R B]
    (N : A →ₗ[R] B) (T : V →ₗ[R] A) :
    dualTensorOfLinearMap (N ∘ₗ T) = N.lTensor (Module.Dual R V) (dualTensorOfLinearMap T) := by
  apply (dualTensorHomEquiv R V B).injective
  change dualTensorHom R V B (dualTensorOfLinearMap (N ∘ₗ T)) =
    dualTensorHom R V B (N.lTensor (Module.Dual R V) (dualTensorOfLinearMap T))
  rw [dualTensorHom_dualTensorOfLinearMap, ← LinearMap.comp_apply (f := dualTensorHom R V B),
    dualTensorHom_comp_lTensor, LinearMap.comp_apply, dualTensorHom_dualTensorOfLinearMap]
  rfl

/-- Pre-composition in `V` corresponds to `α.dualMap.rTensor` on `dualTensorOfLinearMap`. -/
theorem dualTensorOfLinearMap_comp_right (T : V →ₗ[R] A) (α : V →ₗ[R] V) :
    dualTensorOfLinearMap (T ∘ₗ α) = α.dualMap.rTensor A (dualTensorOfLinearMap T) := by
  apply (dualTensorHomEquiv R V A).injective
  change dualTensorHom R V A (dualTensorOfLinearMap (T ∘ₗ α)) =
    dualTensorHom R V A (α.dualMap.rTensor A (dualTensorOfLinearMap T))
  rw [dualTensorHom_dualTensorOfLinearMap, ← LinearMap.comp_apply (f := dualTensorHom R V A),
    dualTensorHom_comp_rTensor_dualMap, LinearMap.comp_apply,
    dualTensorHom_dualTensorOfLinearMap]
  rfl

end DualTensorOfLinearMap

section SkewDualTensor

/-- Canonical `R`-linear isomorphism `Module.Dual R (A × Module.Dual R V) ≃ₗ[R] Module.Dual R A × V`
when `V` is reflexive over `R`. -/
@[expose] noncomputable def prodDualEquiv (R A V : Type*) [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup V] [Module R V] [Module.IsReflexive R V] :
    Module.Dual R (A × Module.Dual R V) ≃ₗ[R] Module.Dual R A × V :=
  (Module.dualProdDualEquivDual R A (Module.Dual R V)).symm.trans
    ((LinearEquiv.refl R (Module.Dual R A)).prodCongr (Module.evalEquiv R V).symm)

variable {R A V : Type*} [CommRing R] [AddCommGroup A] [Module R A]
  [AddCommGroup V] [Module R V]

/-- Definitional unfolding of `PaperLib.LeftAlia.prodDualEquiv`. -/
theorem prodDualEquiv_def [Module.IsReflexive R V]
    (φ : Module.Dual R (A × Module.Dual R V)) :
    prodDualEquiv R A V φ =
      (φ ∘ₗ LinearMap.inl R A (Module.Dual R V),
        (Module.evalEquiv R V).symm (φ ∘ₗ LinearMap.inr R A (Module.Dual R V))) := rfl

/-- Coordinate decomposition of `prodDualEquiv R A V φ`. -/
@[simp, grind =] theorem prodDualEquiv_apply [Module.IsReflexive R V]
    (φ : Module.Dual R (A × Module.Dual R V)) :
    prodDualEquiv R A V φ =
      (φ ∘ₗ LinearMap.inl R A (Module.Dual R V),
        (Module.evalEquiv R V).symm (φ ∘ₗ LinearMap.inr R A (Module.Dual R V))) := rfl

/-- Inverse evaluation of `prodDualEquiv R A V` on `(a', u)` and `w : A × Module.Dual R V`. -/
@[grind =] theorem prodDualEquiv_symm_apply [Module.IsReflexive R V]
    (p : Module.Dual R A × V) (w : A × Module.Dual R V) :
    (prodDualEquiv R A V).symm p w = p.1 w.1 + w.2 p.2 := by
  simp [prodDualEquiv]

/-- Canonical embedding `sharpDualTensor T` of `dualTensorOfLinearMap T` inside
`(A × Module.Dual R V) ⊗[R] (A × Module.Dual R V)`. -/
@[expose] noncomputable def sharpDualTensor [Module.Free R V] [Module.Finite R V] (T : V →ₗ[R] A) :
    (A × Module.Dual R V) ⊗[R] (A × Module.Dual R V) :=
  TensorProduct.map (LinearMap.inr R A (Module.Dual R V)) (LinearMap.inl R A (Module.Dual R V))
    (dualTensorOfLinearMap T)

/-- Definitional unfolding of `PaperLib.LeftAlia.sharpDualTensor`. -/
theorem sharpDualTensor_def [Module.Free R V] [Module.Finite R V] (T : V →ₗ[R] A) :
    sharpDualTensor T =
      TensorProduct.map (LinearMap.inr R A (Module.Dual R V)) (LinearMap.inl R A (Module.Dual R V))
        (dualTensorOfLinearMap T) := rfl

/-- Skew-symmetrized 2-tensor `sharpDualTensor T - tensorSwap R _ (sharpDualTensor T)` on
`A × Module.Dual R V`. -/
@[expose] noncomputable def skewDualTensor [Module.Free R V] [Module.Finite R V] (T : V →ₗ[R] A) :
    (A × Module.Dual R V) ⊗[R] (A × Module.Dual R V) :=
  sharpDualTensor T - tensorSwap R _ (sharpDualTensor T)

/-- Definitional unfolding of `PaperLib.LeftAlia.skewDualTensor`. -/
theorem skewDualTensor_def [Module.Free R V] [Module.Finite R V] (T : V →ₗ[R] A) :
    skewDualTensor T = sharpDualTensor T - tensorSwap R _ (sharpDualTensor T) := rfl

/-- `skewDualTensor T` is always skew-symmetric. -/
theorem isSkewSymmTensor_skewDualTensor [Module.Free R V] [Module.Finite R V] (T : V →ₗ[R] A) :
    IsSkewSymmTensor (skewDualTensor T) := by
  rw [isSkewSymmTensor_iff, skewDualTensor_def, map_sub]
  have hinv := LinearMap.congr_fun
    (tensorSwap_comp_tensorSwap R (A × Module.Dual R V)) (sharpDualTensor T)
  rw [LinearMap.comp_apply, LinearMap.id_apply] at hinv
  rw [hinv]
  abel

private lemma tensorSharp_tensorSwap_map_inr_inl
    (t : Module.Dual R V ⊗[R] A) (φ : Module.Dual R (A × Module.Dual R V)) :
    tensorSharp (tensorSwap R (A × Module.Dual R V)
      (TensorProduct.map (LinearMap.inr R A (Module.Dual R V))
        (LinearMap.inl R A (Module.Dual R V)) t)) φ =
      LinearMap.inr R A (Module.Dual R V)
        ((dualTensorHom R V A t).dualMap (φ ∘ₗ LinearMap.inl R A (Module.Dual R V))) := by
  refine t.inductionOn (fun ξ a ↦ ?_) (fun t₁ t₂ h₁ h₂ ↦ ?_)
  · apply Prod.ext
    · simp only [TensorProduct.map_tmul, tensorSwap_tmul, tensorSharp_tmul,
        Prod.smul_fst, LinearMap.inl_apply, smul_zero, LinearMap.inr_apply]
    · ext v
      simp only [TensorProduct.map_tmul, tensorSwap_tmul, tensorSharp_tmul, Prod.smul_snd,
        LinearMap.inl_apply, LinearMap.inr_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.dualMap_apply, LinearMap.comp_apply, dualTensorHom_apply, map_smul, mul_comm]
  · simp only [map_add, LinearMap.add_apply, h₁, h₂]
    apply Prod.ext
    · simp only [Prod.fst_add, LinearMap.inr_apply, add_zero]
    · ext v
      simp only [Prod.snd_add, LinearMap.inr_apply, LinearMap.add_apply,
        LinearMap.dualMap_apply, map_add]

/-- Explicit coordinate formula for `tensorSharp (skewDualTensor T)`. -/
@[simp, grind =] theorem tensorSharp_skewDualTensor [Module.Free R V] [Module.Finite R V]
    (T : V →ₗ[R] A) (φ : Module.Dual R (A × Module.Dual R V)) :
    tensorSharp (skewDualTensor T) φ =
      (T ((Module.evalEquiv R V).symm (φ ∘ₗ LinearMap.inr R A (Module.Dual R V))),
        -T.dualMap (φ ∘ₗ LinearMap.inl R A (Module.Dual R V))) := by
  have hsharp :
      tensorSharp (sharpDualTensor T) φ =
        LinearMap.inl R A (Module.Dual R V)
          (T ((Module.evalEquiv R V).symm (φ ∘ₗ LinearMap.inr R A (Module.Dual R V)))) := by
    have hcomp :
        sharpDualTensor T =
          (LinearMap.inl R A (Module.Dual R V)).lTensor _
            ((LinearMap.inr R A (Module.Dual R V)).rTensor A (dualTensorOfLinearMap T)) := by
      rw [sharpDualTensor_def]
      refine (dualTensorOfLinearMap T).inductionOn (fun _ _ ↦ rfl)
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
    rw [hcomp, tensorSharp_lTensor, LinearMap.comp_apply, tensorSharp_rTensor,
      LinearMap.comp_apply]
    have hinr :
        (LinearMap.inr R A (Module.Dual R V)).dualMap φ =
          Module.Dual.eval R V
            ((Module.evalEquiv R V).symm (φ ∘ₗ LinearMap.inr R A (Module.Dual R V))) := by
      ext ξ
      simp only [LinearMap.dualMap_apply, Module.Dual.eval_apply,
        Module.apply_evalEquiv_symm_apply, LinearMap.comp_apply]
    rw [hinr, tensorSharp_dualTensorOfLinearMap]
  rw [skewDualTensor_def, map_sub, LinearMap.sub_apply, hsharp, sharpDualTensor_def,
    tensorSharp_tensorSwap_map_inr_inl, dualTensorHom_dualTensorOfLinearMap]
  ext <;> simp

private lemma prodDualEquiv_symm_comp_inl [Module.IsReflexive R V]
    (a' : Module.Dual R A) (u : V) :
    (prodDualEquiv R A V).symm (a', u) ∘ₗ LinearMap.inl R A (Module.Dual R V) = a' := by
  have he := prodDualEquiv_apply ((prodDualEquiv R A V).symm (a', u))
  rw [LinearEquiv.apply_symm_apply] at he
  exact (Prod.mk.inj he).1.symm

private lemma evalEquiv_symm_prodDualEquiv_symm_comp_inr [Module.IsReflexive R V]
    (a' : Module.Dual R A) (u : V) :
    (Module.evalEquiv R V).symm
      ((prodDualEquiv R A V).symm (a', u) ∘ₗ LinearMap.inr R A (Module.Dual R V)) = u := by
  have he := prodDualEquiv_apply ((prodDualEquiv R A V).symm (a', u))
  rw [LinearEquiv.apply_symm_apply] at he
  exact (Prod.mk.inj he).2.symm

private lemma coadjoint_double_pair_eval_inl [Module.Free R V] [Module.Finite R V]
    (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A)
    (a' b' : Module.Dual R A) (u v : V) (z : A) :
    (prodDualEquiv R A V
      (negDualMap (leftMul (semidirectBracket μ (negDualMap l) (negDualMap l - negDualMap r)))
          (tensorSharp (skewDualTensor T) ((prodDualEquiv R A V).symm (a', u)))
          ((prodDualEquiv R A V).symm (b', v)) +
        (negDualMap (leftMul (semidirectBracket μ (negDualMap l) (negDualMap l - negDualMap r))) -
          negDualMap (rightMul (semidirectBracket μ (negDualMap l)
            (negDualMap l - negDualMap r))))
          (tensorSharp (skewDualTensor T) ((prodDualEquiv R A V).symm (b', v)))
          ((prodDualEquiv R A V).symm (a', u)))).1 z =
      -b' (μ (T u) z) - a' (μ (T v) z - μ z (T v)) -
        a' (T (l z v - r z v)) + b' (T (r z u)) := by
  rw [prodDualEquiv_def]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.sub_apply, negDualMap_apply,
    leftMul_apply, rightMul_apply, tensorSharp_skewDualTensor, prodDualEquiv_symm_comp_inl,
    evalEquiv_symm_prodDualEquiv_symm_comp_inr, prodDualEquiv_symm_apply, LinearMap.inl_apply,
    semidirectBracket_apply, map_zero, LinearMap.zero_apply, add_zero, map_sub,
    LinearMap.dualMap_apply, LinearMap.neg_apply, map_neg, neg_neg]
  abel

private lemma coadjoint_double_pair_snd [Module.Free R V] [Module.Finite R V]
    (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A)
    (a' b' : Module.Dual R A) (u v : V) :
    (prodDualEquiv R A V
      (negDualMap (leftMul (semidirectBracket μ (negDualMap l) (negDualMap l - negDualMap r)))
          (tensorSharp (skewDualTensor T) ((prodDualEquiv R A V).symm (a', u)))
          ((prodDualEquiv R A V).symm (b', v)) +
        (negDualMap (leftMul (semidirectBracket μ (negDualMap l) (negDualMap l - negDualMap r))) -
          negDualMap (rightMul (semidirectBracket μ (negDualMap l)
            (negDualMap l - negDualMap r))))
          (tensorSharp (skewDualTensor T) ((prodDualEquiv R A V).symm (b', v)))
          ((prodDualEquiv R A V).symm (a', u)))).2 =
      l (T u) v + r (T v) u := by
  apply (Module.evalEquiv R V).injective
  rw [prodDualEquiv_def]
  dsimp only
  rw [LinearEquiv.apply_symm_apply]
  ext ξ
  simp only [LinearMap.comp_apply, LinearMap.inr_apply, Module.evalEquiv_apply,
    Module.Dual.eval_apply]
  simp only [LinearMap.add_apply, LinearMap.sub_apply, negDualMap_apply, leftMul_apply,
    rightMul_apply, tensorSharp_skewDualTensor, prodDualEquiv_symm_comp_inl,
    evalEquiv_symm_prodDualEquiv_symm_comp_inr, prodDualEquiv_symm_apply, semidirectBracket_apply,
    map_zero, LinearMap.zero_apply, zero_add, LinearMap.neg_apply, map_neg, map_add]
  abel

private lemma coadjoint_skewDualTensor_mul_snd [Module.Free R V] [Module.Finite R V]
    (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A)
    (a' b' : Module.Dual R A) (u v w : V) :
    (semidirectBracket μ (negDualMap l) (negDualMap l - negDualMap r)
      (tensorSharp (skewDualTensor T) ((prodDualEquiv R A V).symm (a', u)))
      (tensorSharp (skewDualTensor T) ((prodDualEquiv R A V).symm (b', v)))).2 w =
      b' (T (l (T u) w)) + (a' (T (l (T v) w)) - a' (T (r (T v) w))) := by
  simp only [tensorSharp_skewDualTensor, prodDualEquiv_symm_comp_inl,
    evalEquiv_symm_prodDualEquiv_symm_comp_inr, semidirectBracket_apply,
    LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.dualMap_apply,
    negDualMap_apply, map_neg, neg_neg]
  abel

private lemma coadjoint_double_pair_forward [Module.Free R V] [Module.Finite R V]
    (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A)
    (hT : ∀ u v : V, μ (T u) (T v) = T (l (T u) v + r (T v) u))
    (φ₁ φ₂ : Module.Dual R (A × Module.Dual R V)) :
    semidirectBracket μ (negDualMap l) (negDualMap l - negDualMap r)
        (tensorSharp (skewDualTensor T) φ₁) (tensorSharp (skewDualTensor T) φ₂) =
      tensorSharp (skewDualTensor T)
        (negDualMap (leftMul (semidirectBracket μ (negDualMap l) (negDualMap l - negDualMap r)))
            (tensorSharp (skewDualTensor T) φ₁) φ₂ +
          (negDualMap (leftMul (semidirectBracket μ (negDualMap l)
            (negDualMap l - negDualMap r))) -
            negDualMap (rightMul (semidirectBracket μ (negDualMap l)
              (negDualMap l - negDualMap r))))
            (tensorSharp (skewDualTensor T) φ₂) φ₁) := by
  obtain ⟨⟨a', u⟩, rfl⟩ := (prodDualEquiv R A V).symm.surjective φ₁
  obtain ⟨⟨b', v⟩, rfl⟩ := (prodDualEquiv R A V).symm.surjective φ₂
  let e := prodDualEquiv R A V
  let μD := semidirectBracket μ (negDualMap l) (negDualMap l - negDualMap r)
  let L := negDualMap (leftMul μD)
  let D := L - negDualMap (rightMul μD)
  let x₁ := tensorSharp (skewDualTensor T) (e.symm (a', u))
  let x₂ := tensorSharp (skewDualTensor T) (e.symm (b', v))
  change μD x₁ x₂ = tensorSharp (skewDualTensor T) (L x₁ (e.symm (b', v)) + D x₂ (e.symm (a', u)))
  have hsnd := coadjoint_double_pair_snd μ l r T a' b' u v
  rw [prodDualEquiv_def] at hsnd
  have hsnd' :
      (Module.evalEquiv R V).symm
        ((L x₁ (e.symm (b', v)) + D x₂ (e.symm (a', u))) ∘ₗ
          LinearMap.inr R A (Module.Dual R V)) =
      l (T u) v + r (T v) u := hsnd
  rw [tensorSharp_skewDualTensor T (L x₁ (e.symm (b', v)) + D x₂ (e.symm (a', u))), hsnd']
  apply Prod.ext
  · simp only [x₁, x₂, μD, e, tensorSharp_skewDualTensor, prodDualEquiv_symm_comp_inl,
      evalEquiv_symm_prodDualEquiv_symm_comp_inr, semidirectBracket_apply, hT u v]
  · ext w
    have hfst := coadjoint_double_pair_eval_inl μ l r T a' b' u v (T w)
    rw [prodDualEquiv_def] at hfst
    have hfst' :
        (L x₁ (e.symm (b', v)) + D x₂ (e.symm (a', u)))
          (LinearMap.inl R A (Module.Dual R V) (T w)) =
        -b' (μ (T u) (T w)) - a' (μ (T v) (T w) - μ (T w) (T v)) -
          a' (T (l (T w) v - r (T w) v)) + b' (T (r (T w) u)) := hfst
    have hb' : b' (T (l (T u) w)) + b' (T (r (T w) u)) = b' (μ (T u) (T w)) := by
      simpa only [map_add] using congrArg b' (hT u w).symm
    have ha'1 : a' (T (l (T v) w)) + a' (T (r (T w) v)) = a' (μ (T v) (T w)) := by
      simpa only [map_add] using congrArg a' (hT v w).symm
    have ha'2 : a' (T (l (T w) v)) + a' (T (r (T v) w)) = a' (μ (T w) (T v)) := by
      simpa only [map_add] using congrArg a' (hT w v).symm
    change (μD x₁ x₂).2 w = (-T.dualMap ((L x₁ (e.symm (b', v)) + D x₂ (e.symm (a', u))) ∘ₗ
      LinearMap.inl R A (Module.Dual R V))) w
    rw [coadjoint_skewDualTensor_mul_snd μ l r T a' b' u v w]
    simp only [LinearMap.neg_apply, LinearMap.dualMap_apply, LinearMap.comp_apply, hfst', map_sub]
    simp only [← hb', ← ha'1, ← ha'2]
    abel

/-- Double Yang--Baxter characterization: on finitely generated free `R`-modules `A` and `V`,
`T : V →ₗ[R] A` is a relative Rota-Baxter operator on `(A, μ)` associated to `(l, r)` if and only
if `skewDualTensor T` satisfies the left-Alia Yang--Baxter equation for the coadjoint semi-direct
product bracket `semidirectBracket μ (negDualMap l) (negDualMap l - negDualMap r)`. -/
theorem isRelRotaBaxterOp_iff_satisfiesALYBE_skewDualTensor
    [Module.Free R A] [Module.Finite R A] [Module.Free R V] [Module.Finite R V]
    (μ : A →ₗ[R] A →ₗ[R] A) (l r : A →ₗ[R] Module.End R V) (T : V →ₗ[R] A) :
    IsRelRotaBaxterOp μ l r T ↔
      SatisfiesALYBE (semidirectBracket μ (negDualMap l) (negDualMap l - negDualMap r))
        (skewDualTensor T) := by
  rw [(isSkewSymmTensor_skewDualTensor T).satisfiesALYBE_iff_isRelRotaBaxterOp,
    isRelRotaBaxterOp_iff, isRelRotaBaxterOp_iff]
  refine ⟨fun hT φ₁ φ₂ ↦ coadjoint_double_pair_forward μ l r T hT φ₁ φ₂, fun hD u v ↦ ?_⟩
  have h0 := congrArg Prod.fst
    (hD ((prodDualEquiv R A V).symm (0, u)) ((prodDualEquiv R A V).symm (0, v)))
  have hsnd := coadjoint_double_pair_snd μ l r T 0 0 u v
  rw [prodDualEquiv_def] at hsnd
  dsimp only at hsnd
  conv at h0 =>
    rhs
    rw [tensorSharp_skewDualTensor]
  change (semidirectBracket μ (negDualMap l) (negDualMap l - negDualMap r)
      (tensorSharp (skewDualTensor T) ((prodDualEquiv R A V).symm (0, u)))
      (tensorSharp (skewDualTensor T) ((prodDualEquiv R A V).symm (0, v)))).1 =
    T ((Module.evalEquiv R V).symm _) at h0
  rw [hsnd, tensorSharp_skewDualTensor, tensorSharp_skewDualTensor] at h0
  simp only [prodDualEquiv_symm_comp_inl, evalEquiv_symm_prodDualEquiv_symm_comp_inr,
    semidirectBracket_apply] at h0
  exact h0

private lemma rTensor_sharpDualTensor [Module.Free R V] [Module.Finite R V]
    (T : V →ₗ[R] A) (S : A →ₗ[R] A) (α : V →ₗ[R] V) :
    (LinearMap.prodMap S α.dualMap).rTensor (A × Module.Dual R V) (sharpDualTensor T) =
      TensorProduct.map (LinearMap.inr R A (Module.Dual R V)) (LinearMap.inl R A (Module.Dual R V))
        (dualTensorOfLinearMap (T ∘ₗ α)) := by
  rw [sharpDualTensor_def, dualTensorOfLinearMap_comp_right]
  have hmap :
      (LinearMap.prodMap S α.dualMap).rTensor (A × Module.Dual R V) ∘ₗ
        TensorProduct.map (LinearMap.inr R A (Module.Dual R V))
          (LinearMap.inl R A (Module.Dual R V)) =
        TensorProduct.map (LinearMap.inr R A (Module.Dual R V))
          (LinearMap.inl R A (Module.Dual R V)) ∘ₗ α.dualMap.rTensor A := by
    refine TensorProduct.ext' fun ξ a ↦ ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.rTensor_tmul,
      LinearMap.prodMap_apply, LinearMap.inr_apply, map_zero]
  exact LinearMap.congr_fun hmap (dualTensorOfLinearMap T)

private lemma lTensor_sharpDualTensor [Module.Free R V] [Module.Finite R V]
    (T : V →ₗ[R] A) (N : A →ₗ[R] A) (β : V →ₗ[R] V) :
    (LinearMap.prodMap N β.dualMap).lTensor (A × Module.Dual R V) (sharpDualTensor T) =
      TensorProduct.map (LinearMap.inr R A (Module.Dual R V)) (LinearMap.inl R A (Module.Dual R V))
        (dualTensorOfLinearMap (N ∘ₗ T)) := by
  rw [sharpDualTensor_def, dualTensorOfLinearMap_comp_left]
  have hmap :
      (LinearMap.prodMap N β.dualMap).lTensor (A × Module.Dual R V) ∘ₗ
        TensorProduct.map (LinearMap.inr R A (Module.Dual R V))
          (LinearMap.inl R A (Module.Dual R V)) =
        TensorProduct.map (LinearMap.inr R A (Module.Dual R V))
          (LinearMap.inl R A (Module.Dual R V)) ∘ₗ N.lTensor (Module.Dual R V) := by
    refine TensorProduct.ext' fun ξ a ↦ ?_
    simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.lTensor_tmul,
      LinearMap.prodMap_apply, LinearMap.inl_apply, map_zero]
  exact LinearMap.congr_fun hmap (dualTensorOfLinearMap T)

private lemma rTensor_tensorSwap_eq_tensorSwap_lTensor {M : Type*} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (t : M ⊗[R] M) :
    f.rTensor M (tensorSwap R M t) = tensorSwap R M (f.lTensor M t) :=
  t.inductionOn (fun _ _ ↦ rfl) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

private lemma lTensor_tensorSwap_eq_tensorSwap_rTensor {M : Type*} [AddCommGroup M] [Module R M]
    (f : M →ₗ[R] M) (t : M ⊗[R] M) :
    f.lTensor M (tensorSwap R M t) = tensorSwap R M (f.rTensor M t) :=
  t.inductionOn (fun _ _ ↦ rfl) (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])

/-- Tensor intertwining characterization on `A × Module.Dual R V`:
`(LinearMap.prodMap S α.dualMap).rTensor _ (skewDualTensor T) =`
`(LinearMap.prodMap N β.dualMap).lTensor _ (skewDualTensor T)` if and only if
`T ∘ₗ β = S ∘ₗ T ∧ N ∘ₗ T = T ∘ₗ α`. -/
theorem lTensor_skewDualTensor_eq_rTensor_iff [Module.Free R V] [Module.Finite R V]
    (T : V →ₗ[R] A) (S N : A →ₗ[R] A) (α β : V →ₗ[R] V) :
    (LinearMap.prodMap S α.dualMap).rTensor (A × Module.Dual R V) (skewDualTensor T) =
      (LinearMap.prodMap N β.dualMap).lTensor (A × Module.Dual R V) (skewDualTensor T) ↔
      T ∘ₗ β = S ∘ₗ T ∧ N ∘ₗ T = T ∘ₗ α := by
  let sd := A × Module.Dual R V
  let emb := TensorProduct.map (LinearMap.inr R A (Module.Dual R V))
    (LinearMap.inl R A (Module.Dual R V))
  have hS :
      (LinearMap.prodMap S α.dualMap).rTensor sd (skewDualTensor T) =
        emb (dualTensorOfLinearMap (T ∘ₗ α)) -
          tensorSwap R sd (emb (dualTensorOfLinearMap (S ∘ₗ T))) := by
    rw [skewDualTensor_def, map_sub, rTensor_sharpDualTensor T S α,
      rTensor_tensorSwap_eq_tensorSwap_lTensor, lTensor_sharpDualTensor T S α]
  have hN :
      (LinearMap.prodMap N β.dualMap).lTensor sd (skewDualTensor T) =
        emb (dualTensorOfLinearMap (N ∘ₗ T)) -
          tensorSwap R sd (emb (dualTensorOfLinearMap (T ∘ₗ β))) := by
    rw [skewDualTensor_def, map_sub, lTensor_sharpDualTensor T N β,
      lTensor_tensorSwap_eq_tensorSwap_rTensor, rTensor_sharpDualTensor T N β]
  rw [hS, hN]
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · let p21 := TensorProduct.map (LinearMap.snd R A (Module.Dual R V))
      (LinearMap.fst R A (Module.Dual R V))
    let p12 := TensorProduct.map (LinearMap.fst R A (Module.Dual R V))
      (LinearMap.snd R A (Module.Dual R V))
    have hp21_main (t : Module.Dual R V ⊗[R] A) : p21 (emb t) = t :=
      t.inductionOn (fun _ _ ↦ by simp [p21, emb])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
    have hp21_swap (t : Module.Dual R V ⊗[R] A) :
        p21 (tensorSwap R sd (emb t)) = 0 :=
      t.inductionOn (fun _ _ ↦ by simp [p21, emb])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂, add_zero])
    have hp12_main (t : Module.Dual R V ⊗[R] A) : p12 (emb t) = 0 :=
      t.inductionOn (fun _ _ ↦ by simp [p12, emb])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂, add_zero])
    have hp12_swap (t : Module.Dual R V ⊗[R] A) :
        p12 (tensorSwap R sd (emb t)) =
          (TensorProduct.comm R (Module.Dual R V) A) t :=
      t.inductionOn (fun _ _ ↦ by simp [p12, emb])
        (fun _ _ h₁ h₂ ↦ by simp only [map_add, h₁, h₂])
    have h21 := congrArg p21 h
    simp only [map_sub, hp21_main, hp21_swap, sub_zero] at h21
    have h12 := congrArg p12 h
    simp only [map_sub, hp12_main, hp12_swap, zero_sub, neg_inj] at h12
    exact ⟨dualTensorOfLinearMap_injective ((TensorProduct.comm R (Module.Dual R V) A).injective
      h12.symm), dualTensorOfLinearMap_injective h21.symm⟩
  · rw [h1, h2]

end SkewDualTensor

/-! ### 4. Symplectic left-Alia algebras -/

section Symplectic

variable {R A : Type*} [CommRing R] [AddCommGroup A] [Module R A]

/-- A bilinear form `ω : LinearMap.BilinForm R A` makes `(A, μ)` a *symplectic left-Alia algebra*
if `ω` is skew-symmetric and satisfies `ω (μ y z - μ z y) x = ω (μ x y) z - ω (μ x z) y` for all
`x, y, z : A`. -/
@[expose] def IsSymplectic (μ : A →ₗ[R] A →ₗ[R] A) (ω : LinearMap.BilinForm R A) : Prop :=
  (∀ x y : A, ω x y + ω y x = 0) ∧
    (∀ x y z : A, ω (μ y z - μ z y) x = ω (μ x y) z - ω (μ x z) y)

/-- Definitional unfolding of `PaperLib.LeftAlia.IsSymplectic`. -/
theorem isSymplectic_def (μ : A →ₗ[R] A →ₗ[R] A) (ω : LinearMap.BilinForm R A) :
    IsSymplectic μ ω ↔
      (∀ x y : A, ω x y + ω y x = 0) ∧
        (∀ x y z : A, ω (μ y z - μ z y) x = ω (μ x y) z - ω (μ x z) y) :=
  Iff.rfl

/-- Pointwise characterization of `PaperLib.LeftAlia.IsSymplectic`. -/
theorem isSymplectic_iff (μ : A →ₗ[R] A →ₗ[R] A)
    (ω : LinearMap.BilinForm R A) :
    IsSymplectic μ ω ↔
      (∀ x y : A, ω x y + ω y x = 0) ∧
        (∀ x y z : A, ω (μ y z - μ z y) x = ω (μ x y) z - ω (μ x z) y) :=
  Iff.rfl

/-- Skew-symmetry `ω x y + ω y x = 0` of a symplectic form. -/
theorem IsSymplectic.skew {μ : A →ₗ[R] A →ₗ[R] A} {ω : LinearMap.BilinForm R A}
    (h : IsSymplectic μ ω) (x y : A) : ω x y + ω y x = 0 :=
  h.1 x y

/-- Skew-symmetry `ω x y = -ω y x` of a symplectic form. -/
theorem IsSymplectic.skew_eq {μ : A →ₗ[R] A →ₗ[R] A} {ω : LinearMap.BilinForm R A}
    (h : IsSymplectic μ ω) (x y : A) : ω x y = -ω y x :=
  eq_neg_of_add_eq_zero_left (h.1 x y)

/-- Symplectic cocycle identity `ω (μ y z - μ z y) x = ω (μ x y) z - ω (μ x z) y`. -/
theorem IsSymplectic.cocycle {μ : A →ₗ[R] A →ₗ[R] A} {ω : LinearMap.BilinForm R A}
    (h : IsSymplectic μ ω) (x y z : A) :
    ω (μ y z - μ z y) x = ω (μ x y) z - ω (μ x z) y :=
  h.2 x y z

/-- The zero bilinear form satisfies `IsSymplectic μ 0` for any `μ`. -/
theorem isSymplectic_zero (μ : A →ₗ[R] A →ₗ[R] A) :
    IsSymplectic μ (0 : LinearMap.BilinForm R A) :=
  ⟨fun _ _ ↦ by simp, fun _ _ _ ↦ by simp⟩

/-- Any skew-symmetric bilinear form satisfies `IsSymplectic 0 ω` for the zero bracket. -/
theorem isSymplectic_zero_bracket (ω : LinearMap.BilinForm R A)
    (hω : ∀ x y : A, ω x y + ω y x = 0) :
    IsSymplectic (0 : A →ₗ[R] A →ₗ[R] A) ω :=
  ⟨hω, fun _ _ _ ↦ by simp⟩

/-- Bilinear form `ω x y = e.symm x y` induced by an `R`-linear isomorphism
`e : Module.Dual R A ≃ₗ[R] A`. -/
@[expose] def symplecticFormOfEquiv (e : Module.Dual R A ≃ₗ[R] A) : LinearMap.BilinForm R A :=
  e.symm.toLinearMap

/-- Definitional unfolding of `PaperLib.LeftAlia.symplecticFormOfEquiv`. -/
theorem symplecticFormOfEquiv_def (e : Module.Dual R A ≃ₗ[R] A) :
    symplecticFormOfEquiv e = e.symm.toLinearMap := rfl

@[simp, grind =] theorem symplecticFormOfEquiv_apply (e : Module.Dual R A ≃ₗ[R] A)
    (x y : A) : symplecticFormOfEquiv e x y = e.symm x y := rfl

/-- `symplecticFormOfEquiv e` is nondegenerate whenever `Module.Dual.eval R A` is injective. -/
theorem symplecticFormOfEquiv_nondegenerate (e : Module.Dual R A ≃ₗ[R] A)
    (hEval : Function.Injective (Module.Dual.eval R A)) :
    (symplecticFormOfEquiv e).Nondegenerate := by
  refine ⟨fun x hx ↦ e.symm.injective ?_, fun y hy ↦ hEval ?_⟩
  · rw [map_zero]
    ext z
    simpa only [symplecticFormOfEquiv_apply, LinearMap.zero_apply] using hx z
  · rw [map_zero]
    ext a'
    simpa only [Module.Dual.eval_apply, symplecticFormOfEquiv_apply, e.symm_apply_apply,
      LinearMap.zero_apply] using hy (e a')

/-- Symplectic left-Alia characterization for an invertible `tensorSharp r`: on a finitely
generated free `R`-module `A`, if `r : A ⊗[R] A` is skew-symmetric and
`e : Module.Dual R A ≃ₗ[R] A` realizes `tensorSharp r`, then `SatisfiesALYBE μ r` if and only if
`symplecticFormOfEquiv e` is a nondegenerate symplectic form on `(A, μ)`. -/
theorem IsSkewSymmTensor.satisfiesALYBE_iff_isSymplectic [Module.Free R A] [Module.Finite R A]
    {r : A ⊗[R] A} (hr : IsSkewSymmTensor r) (μ : A →ₗ[R] A →ₗ[R] A)
    (e : Module.Dual R A ≃ₗ[R] A) (he : ∀ a' : Module.Dual R A, e a' = tensorSharp r a') :
    SatisfiesALYBE μ r ↔
      IsSymplectic μ (symplecticFormOfEquiv e) ∧ (symplecticFormOfEquiv e).Nondegenerate := by
  have hnd : (symplecticFormOfEquiv e).Nondegenerate :=
    symplecticFormOfEquiv_nondegenerate e (Module.evalEquiv R A).injective
  have hSkewω : ∀ x y : A, symplecticFormOfEquiv e x y + symplecticFormOfEquiv e y x = 0 := by
    intro x y
    rw [symplecticFormOfEquiv_apply, symplecticFormOfEquiv_apply]
    have hx : x = tensorSharp r (e.symm x) := by rw [← he, e.apply_symm_apply]
    have hy : y = tensorSharp r (e.symm y) := by rw [← he, e.apply_symm_apply]
    conv_lhs => arg 1; arg 2; rw [hy]
    conv_lhs => arg 2; arg 2; rw [hx]
    rw [pair_tensorSharp_skew hr (e.symm x) (e.symm y)]
    abel
  have hCycle (a' b' c' : Module.Dual R A) :
      c' (μ (tensorSharp r a') (tensorSharp r b') -
          tensorSharp r (negDualMap (leftMul μ) (tensorSharp r a') b' +
            (negDualMap (leftMul μ) - negDualMap (rightMul μ)) (tensorSharp r b') a')) =
        symplecticFormOfEquiv e (μ (tensorSharp r b') (tensorSharp r c') -
            μ (tensorSharp r c') (tensorSharp r b')) (tensorSharp r a') -
          (symplecticFormOfEquiv e (μ (tensorSharp r a') (tensorSharp r b')) (tensorSharp r c') -
            symplecticFormOfEquiv e (μ (tensorSharp r a') (tensorSharp r c')) (tensorSharp r b')) :=
    by
    set x := tensorSharp r a'
    set y := tensorSharp r b'
    set z := tensorSharp r c'
    have hx : e.symm x = a' := by rw [show x = e a' from (he a').symm, e.symm_apply_apply]
    have hy : e.symm y = b' := by rw [show y = e b' from (he b').symm, e.symm_apply_apply]
    have hz : e.symm z = c' := by rw [show z = e c' from (he c').symm, e.symm_apply_apply]
    have h1 : c' (μ x y) = -symplecticFormOfEquiv e (μ x y) z := by
      have hs := eq_neg_of_add_eq_zero_right (hSkewω (μ x y) z)
      simpa only [symplecticFormOfEquiv_apply, hz] using hs
    have h2 : c' (tensorSharp r (negDualMap (leftMul μ) x b' +
        (negDualMap (leftMul μ) - negDualMap (rightMul μ)) y a')) =
        -symplecticFormOfEquiv e (μ x z) y -
          symplecticFormOfEquiv e (μ y z - μ z y) x := by
      rw [pair_tensorSharp_skew hr _ c']
      simp only [LinearMap.add_apply, LinearMap.sub_apply, negDualMap_apply, leftMul_apply,
        rightMul_apply]
      have hb : b' (μ x z) = -symplecticFormOfEquiv e (μ x z) y := by
        have hs := eq_neg_of_add_eq_zero_right (hSkewω (μ x z) y)
        simpa only [symplecticFormOfEquiv_apply, hy] using hs
      have ha : a' (μ y z) - a' (μ z y) = -symplecticFormOfEquiv e (μ y z - μ z y) x := by
        have hs := eq_neg_of_add_eq_zero_right (hSkewω (μ y z - μ z y) x)
        rw [symplecticFormOfEquiv_apply, hx, map_sub] at hs
        exact hs
      rw [show -(-b' (μ x z) + (-a' (μ y z) - -a' (μ z y))) =
          b' (μ x z) + (a' (μ y z) - a' (μ z y)) by abel, hb, ha]
      abel
    rw [map_sub, h1, h2]
    abel
  rw [hr.satisfiesALYBE_iff_isRelRotaBaxterOp, isRelRotaBaxterOp_iff, isSymplectic_iff]
  refine ⟨fun hrb ↦ ⟨⟨hSkewω, fun x y z ↦ ?_⟩, hnd⟩, fun ⟨hSymp, _⟩ a' b' ↦ ?_⟩
  · have hx : x = tensorSharp r (e.symm x) := by rw [← he, e.apply_symm_apply]
    have hy : y = tensorSharp r (e.symm y) := by rw [← he, e.apply_symm_apply]
    have hz : z = tensorSharp r (e.symm z) := by rw [← he, e.apply_symm_apply]
    rw [hx, hy, hz]
    have hc := hCycle (e.symm x) (e.symm y) (e.symm z)
    conv at hc => lhs; rw [hrb (e.symm x) (e.symm y), sub_self, map_zero]
    exact eq_of_sub_eq_zero hc.symm
  · apply (Module.evalEquiv R A).injective
    ext c'
    have hc := hCycle a' b' c'
    rw [hSymp.2 (tensorSharp r a') (tensorSharp r b') (tensorSharp r c'), sub_self, map_sub] at hc
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply]
    exact eq_of_sub_eq_zero hc

end Symplectic

/-! ### 5. Positive and negative witnesses over `ℚ` -/

section Witnesses

private def e₀Rat : Fin 3 → ℚ := Pi.single (0 : Fin 3) (1 : ℚ)

private def e₁Rat : Fin 3 → ℚ := Pi.single (1 : Fin 3) (1 : ℚ)

private def e₂Rat : Fin 3 → ℚ := Pi.single (2 : Fin 3) (1 : ℚ)

/-- Positive 3D coadjoint witness: `tensorSharp triangularRMatrixRat` is nonzero. -/
theorem tensorSharp_triangularRMatrixRat_ne_zero :
    tensorSharp triangularRMatrixRat ≠ 0 := by
  intro h
  have hp := congrArg
    (fun f : Module.Dual ℚ (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) ↦
      f (LinearMap.proj (0 : Fin 3)) 1) h
  rw [triangularRMatrixRat_def, tensorSharp_sub] at hp
  simp at hp

/-- Positive 3D coadjoint witness: `tensorSharp triangularRMatrixRat` is a relative Rota-Baxter
operator on `(Fin 3 → ℚ, triangularBracketRat)` associated to the coadjoint representation. -/
theorem isRelRotaBaxterOp_tensorSharp_triangularRMatrixRat :
    IsRelRotaBaxterOp triangularBracketRat (negDualMap (leftMul triangularBracketRat))
      (negDualMap (leftMul triangularBracketRat) - negDualMap (rightMul triangularBracketRat))
      (tensorSharp triangularRMatrixRat) :=
  (isSkewSymmTensor_triangularRMatrixRat.satisfiesALYBE_iff_isRelRotaBaxterOp
    triangularBracketRat).mp satisfiesALYBE_triangularRMatrixRat

/-- Explicit nonzero `ℚ`-linear operator `x ↦ x 0 • e₂` on `Fin 3 → ℚ`. -/
@[expose] def triangularRotaBaxterRat : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
  (LinearMap.proj (0 : Fin 3)).smulRight (Pi.single (2 : Fin 3) (1 : ℚ))

/-- Definitional unfolding of `PaperLib.LeftAlia.triangularRotaBaxterRat`. -/
theorem triangularRotaBaxterRat_def :
    triangularRotaBaxterRat =
      (LinearMap.proj (0 : Fin 3)).smulRight (Pi.single (2 : Fin 3) (1 : ℚ)) := rfl

@[simp, grind =] theorem triangularRotaBaxterRat_apply (x : Fin 3 → ℚ) :
    triangularRotaBaxterRat x = x 0 • Pi.single (2 : Fin 3) (1 : ℚ) := rfl

/-- `triangularRotaBaxterRat` is nonzero. -/
theorem triangularRotaBaxterRat_ne_zero : triangularRotaBaxterRat ≠ 0 := by
  intro h
  have h1 := congrFun (LinearMap.congr_fun h e₀Rat) 2
  simp [e₀Rat] at h1

/-- `triangularRotaBaxterRat` is a relative Rota-Baxter operator on
`(Fin 3 → ℚ, triangularBracketRat)` associated to the adjoint representation. -/
theorem isRelRotaBaxterOp_triangularRotaBaxterRat :
    IsRelRotaBaxterOp triangularBracketRat (leftMul triangularBracketRat)
      (rightMul triangularBracketRat) triangularRotaBaxterRat := by
  intro u v
  ext k
  fin_cases k <;> simp [triangularRotaBaxterRat_apply]

/-- The lifted 2-tensor `skewDualTensor triangularRotaBaxterRat` is nonzero. -/
theorem skewDualTensor_triangularRotaBaxterRat_ne_zero :
    skewDualTensor triangularRotaBaxterRat ≠ 0 := by
  intro h
  have hsharp := congrArg tensorSharp h
  rw [tensorSharp_zero] at hsharp
  have h1 := congrArg (fun x : (Fin 3 → ℚ) × Module.Dual ℚ (Fin 3 → ℚ) ↦ x.1 2)
    (LinearMap.congr_fun hsharp
      ((prodDualEquiv ℚ (Fin 3 → ℚ) (Fin 3 → ℚ)).symm (0, e₀Rat)))
  simp only [tensorSharp_skewDualTensor, evalEquiv_symm_prodDualEquiv_symm_comp_inr,
    triangularRotaBaxterRat_apply, e₀Rat, LinearMap.zero_apply, Prod.fst_zero, Pi.zero_apply,
    Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h1
  norm_num at h1

/-- `skewDualTensor triangularRotaBaxterRat` is skew-symmetric. -/
theorem isSkewSymmTensor_skewDualTensor_triangularRotaBaxterRat :
    IsSkewSymmTensor (skewDualTensor triangularRotaBaxterRat) :=
  isSkewSymmTensor_skewDualTensor triangularRotaBaxterRat

/-- Positive 3D lifting witness: `skewDualTensor triangularRotaBaxterRat` solves the ALYBE on the
coadjoint semi-direct product of `triangularBracketRat`. -/
theorem satisfiesALYBE_skewDualTensor_triangularRotaBaxterRat :
    SatisfiesALYBE
      (semidirectBracket triangularBracketRat (negDualMap (leftMul triangularBracketRat))
        (negDualMap (leftMul triangularBracketRat) - negDualMap (rightMul triangularBracketRat)))
      (skewDualTensor triangularRotaBaxterRat) :=
  (isRelRotaBaxterOp_iff_satisfiesALYBE_skewDualTensor _ _ _ _).mp
    isRelRotaBaxterOp_triangularRotaBaxterRat

/-- Negative 3D witness: `LinearMap.id` fails to be a relative Rota-Baxter operator for the adjoint
representation of `triangularBracketRat`. -/
theorem not_isRelRotaBaxterOp_id_triangularBracketRat :
    ¬ IsRelRotaBaxterOp triangularBracketRat (leftMul triangularBracketRat)
        (rightMul triangularBracketRat) (LinearMap.id : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ)) := by
  intro h
  have h1 := congrFun (h e₀Rat e₁Rat) 1
  simp [e₀Rat, e₁Rat] at h1

/-- Negative 3D lifting witness: `skewDualTensor LinearMap.id` fails the ALYBE on the coadjoint
semi-direct product of `triangularBracketRat`. -/
theorem not_satisfiesALYBE_skewDualTensor_id_triangularBracketRat :
    ¬ SatisfiesALYBE
      (semidirectBracket triangularBracketRat (negDualMap (leftMul triangularBracketRat))
        (negDualMap (leftMul triangularBracketRat) - negDualMap (rightMul triangularBracketRat)))
      (skewDualTensor (LinearMap.id : (Fin 3 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ))) := by
  intro hyb
  exact not_isRelRotaBaxterOp_id_triangularBracketRat
    ((isRelRotaBaxterOp_iff_satisfiesALYBE_skewDualTensor _ _ _ _).mpr hyb)

/-- Negative 3D coadjoint witness: `tensorSharp nonALYBERMatrixRat` fails to be a relative
Rota-Baxter operator on `(Fin 3 → ℚ, witnessBracketRat)`. -/
theorem not_isRelRotaBaxterOp_tensorSharp_nonALYBERMatrixRat :
    ¬ IsRelRotaBaxterOp witnessBracketRat (negDualMap (leftMul witnessBracketRat))
        (negDualMap (leftMul witnessBracketRat) - negDualMap (rightMul witnessBracketRat))
        (tensorSharp nonALYBERMatrixRat) := by
  intro hrb
  exact not_satisfiesALYBE_nonALYBERMatrixRat
    ((isSkewSymmTensor_nonALYBERMatrixRat.satisfiesALYBE_iff_isRelRotaBaxterOp
      witnessBracketRat).mpr hrb)

/-- Concrete 2-dimensional non-commutative, non-alternating left-Alia bracket on `Fin 2 → ℚ`
given by `[x, y] = (0, x 0 * y 1 + 2 * x 1 * y 0)`. -/
@[expose] def symplecticBracket2Rat : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearMap.mk₂ ℚ
    (fun x y k ↦ if k = 0 then 0 else x 0 * y 1 + 2 * (x 1 * y 0))
    (fun _ _ _ ↦ by ext k; simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.add_apply]; split_ifs <;> ring)
    (fun _ _ _ ↦ by ext k; simp only [Pi.smul_apply, smul_eq_mul]; split_ifs <;> ring)

/-- Definitional unfolding of `PaperLib.LeftAlia.symplecticBracket2Rat`. -/
theorem symplecticBracket2Rat_def (x y : Fin 2 → ℚ) (k : Fin 2) :
    symplecticBracket2Rat x y k = if k = 0 then 0 else x 0 * y 1 + 2 * (x 1 * y 0) := rfl

@[simp, grind =] theorem symplecticBracket2Rat_apply_zero (x y : Fin 2 → ℚ) :
    symplecticBracket2Rat x y 0 = 0 := rfl

@[simp, grind =] theorem symplecticBracket2Rat_apply_one (x y : Fin 2 → ℚ) :
    symplecticBracket2Rat x y 1 = x 0 * y 1 + 2 * (x 1 * y 0) := rfl

/-- `symplecticBracket2Rat` defines a left-Alia algebra on `Fin 2 → ℚ`. -/
theorem isLeftAlia_symplecticBracket2Rat : IsLeftAlia symplecticBracket2Rat :=
  isLeftAlia_of_basis_fin_two (Pi.basisFun ℚ (Fin 2)) symplecticBracket2Rat

/-- Skew-symmetric 2-tensor `e₀ ⊗ₜ e₁ - e₁ ⊗ₜ e₀` on `Fin 2 → ℚ`. -/
@[expose] def symplecticRMatrix2Rat : (Fin 2 → ℚ) ⊗[ℚ] (Fin 2 → ℚ) :=
  Pi.single (0 : Fin 2) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (1 : Fin 2) (1 : ℚ) -
    Pi.single (1 : Fin 2) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (0 : Fin 2) (1 : ℚ)

/-- Definitional unfolding of `PaperLib.LeftAlia.symplecticRMatrix2Rat`. -/
theorem symplecticRMatrix2Rat_def :
    symplecticRMatrix2Rat =
      Pi.single (0 : Fin 2) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (1 : Fin 2) (1 : ℚ) -
        Pi.single (1 : Fin 2) (1 : ℚ) ⊗ₜ[ℚ] Pi.single (0 : Fin 2) (1 : ℚ) := rfl

/-- `symplecticRMatrix2Rat` is skew-symmetric. -/
theorem isSkewSymmTensor_symplecticRMatrix2Rat : IsSkewSymmTensor symplecticRMatrix2Rat :=
  isSkewSymmTensor_tmul_sub _ _

/-- `symplecticRMatrix2Rat` solves the ALYBE on `(Fin 2 → ℚ, symplecticBracket2Rat)`. -/
theorem satisfiesALYBE_symplecticRMatrix2Rat :
    SatisfiesALYBE symplecticBracket2Rat symplecticRMatrix2Rat := by
  rw [satisfiesALYBE_iff, symplecticRMatrix2Rat_def, alybeTensor_def]
  let e₀ : Fin 2 → ℚ := Pi.single (0 : Fin 2) (1 : ℚ)
  let e₁ : Fin 2 → ℚ := Pi.single (1 : Fin 2) (1 : ℚ)
  have h00 : symplecticBracket2Rat e₀ e₀ = 0 := by ext k; fin_cases k <;> simp [e₀]
  have h11 : symplecticBracket2Rat e₁ e₁ = 0 := by ext k; fin_cases k <;> simp [e₁]
  have h01 : symplecticBracket2Rat e₀ e₁ = e₁ := by ext k; fin_cases k <;> simp [e₀, e₁]
  have h10 : symplecticBracket2Rat e₁ e₀ = (2 : ℚ) • e₁ := by ext k; fin_cases k <;> simp [e₀, e₁]
  change alybeBilin symplecticBracket2Rat (e₀ ⊗ₜ[ℚ] e₁ - e₁ ⊗ₜ[ℚ] e₀)
      (e₀ ⊗ₜ[ℚ] e₁ - e₁ ⊗ₜ[ℚ] e₀) = 0
  simp only [map_sub, LinearMap.sub_apply, alybeBilin_tmul_tmul, h00, h11, h01, h10,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, sub_self, zero_add, sub_zero]
  simp only [two_smul, TensorProduct.add_tmul, TensorProduct.tmul_add]
  have h1 : e₁ - (e₁ + e₁) = -e₁ := by abel
  have h2 : e₁ + e₁ - e₁ = e₁ := by abel
  rw [h1, h2, TensorProduct.tmul_neg, TensorProduct.neg_tmul]
  abel

/-- Explicit `ℚ`-linear isomorphism `Module.Dual ℚ (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)` realizing
`tensorSharp symplecticRMatrix2Rat`. -/
@[expose] def symplecticEquiv2Rat : Module.Dual ℚ (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) where
  toFun a' k := if k = 0 then -a' (Pi.single 1 1) else a' (Pi.single 0 1)
  invFun x :=
    { toFun := fun y ↦ x 1 * y 0 - x 0 * y 1
      map_add' := fun _ _ ↦ by simp; ring
      map_smul' := fun _ _ ↦ by simp; ring }
  left_inv a' := by ext y; fin_cases y <;> simp
  right_inv x := by ext k; fin_cases k <;> simp
  map_add' _ _ := by
    ext k
    fin_cases k
    · simp; abel
    · simp
  map_smul' _ _ := by ext k; fin_cases k <;> simp

@[simp, grind =] theorem symplecticEquiv2Rat_apply (a' : Module.Dual ℚ (Fin 2 → ℚ))
    (k : Fin 2) :
    symplecticEquiv2Rat a' k = if k = 0 then -a' (Pi.single 1 1) else a' (Pi.single 0 1) := rfl

@[simp, grind =] theorem symplecticEquiv2Rat_symm_apply (x y : Fin 2 → ℚ) :
    symplecticEquiv2Rat.symm x y = x 1 * y 0 - x 0 * y 1 := rfl

/-- `symplecticEquiv2Rat` agrees pointwise with `tensorSharp symplecticRMatrix2Rat`. -/
theorem symplecticEquiv2Rat_eq_tensorSharp (a' : Module.Dual ℚ (Fin 2 → ℚ)) :
    symplecticEquiv2Rat a' = tensorSharp symplecticRMatrix2Rat a' := by
  ext k
  fin_cases k <;> simp [symplecticRMatrix2Rat_def]

/-- Positive 2D symplectic witness: `symplecticFormOfEquiv symplecticEquiv2Rat` is a nondegenerate
symplectic form on the non-commutative, non-alternating left-Alia algebra
`(Fin 2 → ℚ, symplecticBracket2Rat)`. -/
theorem isSymplectic_symplecticBracket2Rat :
    IsSymplectic symplecticBracket2Rat (symplecticFormOfEquiv symplecticEquiv2Rat) ∧
      (symplecticFormOfEquiv symplecticEquiv2Rat).Nondegenerate :=
  isSkewSymmTensor_symplecticRMatrix2Rat.satisfiesALYBE_iff_isSymplectic
    symplecticBracket2Rat symplecticEquiv2Rat symplecticEquiv2Rat_eq_tensorSharp |>.mp
      satisfiesALYBE_symplecticRMatrix2Rat

end Witnesses

end PaperLib.LeftAlia
