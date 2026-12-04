module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Coalgebra.Convolution
public import Mathlib.RingTheory.Coalgebra.Equiv
public import Mathlib.RingTheory.Coalgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Comodule.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Corestrict
public import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Transport
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

import Mathlib.LinearAlgebra.Coevaluation
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Comul
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Trace

/-!
# Comatrix Coalgebras on Finite-Dimensional Endomorphism Spaces

For a finite-dimensional vector space $V$ over a field $K$, the endomorphism space
`Module.End K V` carries a canonical basis-free $K$-coalgebra structure dual to composition
multiplication, via the contraction equivalence $V^* \otimes_K V \simeq \mathrm{End}_K(V)$:
its counit is `LinearMap.trace K V` and its comultiplication is built from `coevaluation K V`
so that on rank-one operators $e_{\beta, v}(x) = \beta(x) v$ it satisfies
$\Delta(e_{\beta, v}) = \sum_i e_{\beta, b_i} \otimes e_{b_i^*, v}$ and
$\varepsilon(e_{\beta, v}) = \beta(v)$ for every finite basis $(b_i)$ of $V$.

To avoid orphan global instances on Mathlib's `Module.End`, the coalgebra structure is exposed
as a scoped instance in scope `Coalgebra.Comatrix`.

## Main declarations

- `Coalgebra.Comatrix.comatrixComul`, `Coalgebra.Comatrix.comatrixCoalgebraStruct`,
  `Coalgebra.Comatrix.comatrixCoalgebra`, `Coalgebra.Comatrix.instComatrixCoalgebraStruct`,
  `Coalgebra.Comatrix.instComatrixCoalgebra`: basis-free comatrix coalgebra on `Module.End K V`.
- `Coalgebra.Comatrix.linearMap_ext`, `Coalgebra.Comatrix.comul_eq_comatrixComul`,
  `Coalgebra.Comatrix.counit_eq_trace`, `Coalgebra.Comatrix.counit_apply`,
  `Coalgebra.Comatrix.counit_dualTensorHom`, `Coalgebra.Comatrix.comul_dualTensorHom_eq_sum`,
  `Coalgebra.Comatrix.counit_one`, `Coalgebra.Comatrix.comul_one`,
  `Coalgebra.Comatrix.isCocomm_iff`: rank-one extensionality, counit/comultiplication basis
  formulas, identity formulas, and cocommutativity criterion.
- `Coalgebra.Comatrix.convDualAlgEquiv`: $K$-algebra isomorphism
  `TauCeti.ConvolutionDual K (Module.End K V) ≃ₐ[K] Module.End K V` under the trace pairing.
- `Coalgebra.Comatrix.conjCoalgEquiv`, `Coalgebra.Comatrix.conjCoalgAut`: conjugation
  coalgebra isomorphisms induced by linear equivalences and invertible endomorphisms.
- `Coalgebra.Comatrix.tensorCoalgEquiv`: tensor-product coalgebra isomorphism
  `Module.End K V ⊗[K] Module.End K W ≃ₗc[K] Module.End K (V ⊗[K] W)`.
- `Coalgebra.Comatrix.matrixCoefficientCoalgHom`, `Coalgebra.Comatrix.dualTensorComodule`,
  `Coalgebra.Comatrix.comatrixComodule`, `Coalgebra.Comatrix.matrixCoefficientComoduleHom`:
  canonical coalgebra and comodule morphism from `Module.End K V` into any coalgebra `C`
  carrying a right `C`-comodule structure on `V`.
-/

public section

open Module
open _root_.TensorProduct (dualDistrib)
open scoped TensorProduct

universe u v w

namespace Coalgebra.Comatrix

/-! ### 1. Basis-Free Comatrix Coalgebra Structure -/

section Defs

variable (K : Type u) [Field K]
variable (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private theorem coevaluation_apply_one_eq_sum {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K V) :
    coevaluation K V (1 : K) = ∑ i : ι, b i ⊗ₜ[K] b.coord i := by
  classical
  let e : V ⊗[K] Dual K V ≃ₗ[K] Module.End K V :=
    (_root_.TensorProduct.comm K V (Dual K V)).trans (dualTensorHomEquiv K V V)
  apply e.injective
  rw [map_sum]
  ext x
  have h1 : coevaluation K V (1 : K) =
      let bV := Basis.ofVectorSpace K V
      ∑ i : Basis.ofVectorSpaceIndex K V, bV i ⊗ₜ[K] bV.coord i := coevaluation_apply_one K V
  rw [h1, map_sum]
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearEquiv.trans_apply,
    _root_.TensorProduct.comm_tmul, dualTensorHomEquiv_tmul, Basis.coord_apply, e]
  rw [Basis.sum_repr (Basis.ofVectorSpace K V) x, Basis.sum_repr b x]

private noncomputable def tensorComul :
    Dual K V ⊗[K] V →ₗ[K] (Dual K V ⊗[K] V) ⊗[K] (Dual K V ⊗[K] V) :=
  (_root_.TensorProduct.assoc K (Dual K V ⊗[K] V) (Dual K V) V).toLinearMap ∘ₗ
    ((_root_.TensorProduct.assoc K (Dual K V) V (Dual K V)).symm.toLinearMap.rTensor V) ∘ₗ
    (((coevaluation K V).lTensor (Dual K V)).rTensor V) ∘ₗ
    ((_root_.TensorProduct.rid K (Dual K V)).symm.toLinearMap.rTensor V)

private theorem tensorComul_tmul_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι K V)
    (β : Dual K V) (v : V) :
    tensorComul K V (β ⊗ₜ[K] v) =
      ∑ i : ι, (β ⊗ₜ[K] b i) ⊗ₜ[K] (b.coord i ⊗ₜ[K] v) := by
  simp only [tensorComul, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    LinearEquiv.coe_toLinearMap, _root_.TensorProduct.rid_symm_apply, LinearMap.lTensor_tmul,
    coevaluation_apply_one_eq_sum K V b, _root_.TensorProduct.tmul_sum,
    _root_.TensorProduct.sum_tmul, map_sum, _root_.TensorProduct.assoc_symm_tmul,
    _root_.TensorProduct.assoc_tmul]

/-- Basis-free comatrix comultiplication on `Module.End K V`, transported from `Dual K V ⊗[K] V`
along `dualTensorHomEquiv K V V` using `coevaluation K V`. -/
noncomputable def comatrixComul :
    Module.End K V →ₗ[K] Module.End K V ⊗[K] Module.End K V :=
  _root_.TensorProduct.map (dualTensorHom K V V) (dualTensorHom K V V) ∘ₗ
    tensorComul K V ∘ₗ
    (dualTensorHomEquiv K V V).symm.toLinearMap

private theorem comatrixComul_dualTensorHom_eq_sum {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K V) (β : Dual K V) (v : V) :
    comatrixComul K V (dualTensorHom K V V (β ⊗ₜ[K] v)) =
      ∑ i : ι, dualTensorHom K V V (β ⊗ₜ[K] b i) ⊗ₜ[K]
        dualTensorHom K V V (b.coord i ⊗ₜ[K] v) := by
  simp only [comatrixComul, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    dualTensorHomEquiv_symm_dualTensorHom, tensorComul_tmul_eq_sum K V b,
    map_sum, _root_.TensorProduct.map_tmul]

/-- Two `K`-linear maps out of `Module.End K V` coincide if they agree on every rank-one operator
`dualTensorHom K V V (β ⊗ₜ[K] v)`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module K M]
    {f g : Module.End K V →ₗ[K] M}
    (h : ∀ (β : Dual K V) (v : V),
      f (dualTensorHom K V V (β ⊗ₜ[K] v)) = g (dualTensorHom K V V (β ⊗ₜ[K] v))) :
    f = g := by
  have hcomp :
      f ∘ₗ dualTensorHom K V V = g ∘ₗ dualTensorHom K V V := by
    ext β v
    exact h β v
  calc
    f = f ∘ₗ dualTensorHom K V V ∘ₗ (dualTensorHomEquiv K V V).symm.toLinearMap := by
        ext T
        simp [dualTensorHom_dualTensorHomEquiv_symm]
    _ = g ∘ₗ dualTensorHom K V V ∘ₗ (dualTensorHomEquiv K V V).symm.toLinearMap := by
        rw [← LinearMap.comp_assoc, hcomp, LinearMap.comp_assoc]
    _ = g := by
        ext T
        simp [dualTensorHom_dualTensorHomEquiv_symm]

omit [FiniteDimensional K V] in
private theorem sum_coord_apply_smul_dual {ι : Type*} [Fintype ι] (b : Module.Basis ι K V)
    (β : Dual K V) : (∑ i : ι, β (b i) • b.coord i) = β := by
  ext v
  simp only [LinearMap.coe_sum, LinearMap.smul_apply, Finset.sum_apply, smul_eq_mul,
    Basis.coord_apply]
  calc
    (∑ i : ι, β (b i) * (b.repr v) i) = ∑ i : ι, β ((b.repr v) i • b i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
    _ = β (∑ i : ι, (b.repr v) i • b i) := (map_sum β _ _).symm
    _ = β v := by rw [Basis.sum_repr b v]

/-- The comatrix `CoalgebraStruct K (Module.End K V)` with `comul := comatrixComul K V` and
`counit := LinearMap.trace K V`. -/
@[expose, instance_reducible]
noncomputable def comatrixCoalgebraStruct : CoalgebraStruct K (Module.End K V) where
  comul := comatrixComul K V
  counit := LinearMap.trace K V

/-- The canonical coassociative, counital `K`-coalgebra structure on `Module.End K V`. -/
@[expose, instance_reducible]
noncomputable def comatrixCoalgebra : Coalgebra K (Module.End K V) where
  toCoalgebraStruct := comatrixCoalgebraStruct K V
  coassoc := by
    refine linearMap_ext K V fun β v ↦ ?_
    let b := Basis.ofVectorSpace K V
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    change _root_.TensorProduct.assoc K _ _ _
        ((comatrixComul K V).rTensor _ (comatrixComul K V (dualTensorHom K V V (β ⊗ₜ[K] v)))) =
      (comatrixComul K V).lTensor _ (comatrixComul K V (dualTensorHom K V V (β ⊗ₜ[K] v)))
    rw [comatrixComul_dualTensorHom_eq_sum K V b, map_sum]
    simp only [LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      comatrixComul_dualTensorHom_eq_sum K V b, _root_.TensorProduct.sum_tmul,
      _root_.TensorProduct.tmul_sum, map_sum, _root_.TensorProduct.assoc_tmul]
    exact Finset.sum_comm
  rTensor_counit_comp_comul := by
    refine linearMap_ext K V fun β v ↦ ?_
    let b := Basis.ofVectorSpace K V
    simp only [LinearMap.comp_apply, _root_.TensorProduct.mk_apply]
    change (LinearMap.trace K V).rTensor _
        (comatrixComul K V (dualTensorHom K V V (β ⊗ₜ[K] v))) =
      (1 : K) ⊗ₜ[K] dualTensorHom K V V (β ⊗ₜ[K] v)
    rw [comatrixComul_dualTensorHom_eq_sum K V b, map_sum]
    simp only [LinearMap.rTensor_tmul, LinearMap.trace_eq_contract_apply, contractLeft_apply]
    calc
      (∑ i, β (b i) ⊗ₜ[K] dualTensorHom K V V (b.coord i ⊗ₜ[K] v)) =
          ∑ i, (1 : K) ⊗ₜ[K] dualTensorHom K V V ((β (b i) • b.coord i) ⊗ₜ[K] v) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← _root_.TensorProduct.smul_tmul', map_smul, _root_.TensorProduct.tmul_smul,
              _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      _ = (1 : K) ⊗ₜ[K] dualTensorHom K V V ((∑ i, β (b i) • b.coord i) ⊗ₜ[K] v) := by
            rw [_root_.TensorProduct.sum_tmul, map_sum, _root_.TensorProduct.tmul_sum]
      _ = (1 : K) ⊗ₜ[K] dualTensorHom K V V (β ⊗ₜ[K] v) := by
            rw [sum_coord_apply_smul_dual K V b β]
  lTensor_counit_comp_comul := by
    refine linearMap_ext K V fun β v ↦ ?_
    let b := Basis.ofVectorSpace K V
    simp only [LinearMap.comp_apply, LinearMap.flip_apply, _root_.TensorProduct.mk_apply]
    change (LinearMap.trace K V).lTensor _
        (comatrixComul K V (dualTensorHom K V V (β ⊗ₜ[K] v))) =
      dualTensorHom K V V (β ⊗ₜ[K] v) ⊗ₜ[K] (1 : K)
    rw [comatrixComul_dualTensorHom_eq_sum K V b, map_sum]
    simp only [LinearMap.lTensor_tmul, LinearMap.trace_eq_contract_apply, contractLeft_apply]
    calc
      (∑ i, dualTensorHom K V V (β ⊗ₜ[K] b i) ⊗ₜ[K] (b.coord i) v) =
          ∑ i, dualTensorHom K V V (β ⊗ₜ[K] ((b.coord i) v • b i)) ⊗ₜ[K] (1 : K) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [_root_.TensorProduct.tmul_smul, map_smul, _root_.TensorProduct.smul_tmul,
              smul_eq_mul, mul_one]
      _ = dualTensorHom K V V (β ⊗ₜ[K] ∑ i, (b.coord i) v • b i) ⊗ₜ[K] (1 : K) := by
            rw [_root_.TensorProduct.tmul_sum, map_sum, _root_.TensorProduct.sum_tmul]
      _ = dualTensorHom K V V (β ⊗ₜ[K] v) ⊗ₜ[K] (1 : K) := by
            simp only [Basis.coord_apply]
            rw [Basis.sum_repr b v]

/-- Scoped `CoalgebraStruct` instance for the comatrix coalgebra on `Module.End K V`. -/
@[expose, instance_reducible]
noncomputable def instComatrixCoalgebraStruct : CoalgebraStruct K (Module.End K V) :=
  comatrixCoalgebraStruct K V

/-- Scoped `Coalgebra` instance for the comatrix coalgebra on `Module.End K V`. -/
@[expose, instance_reducible]
noncomputable def instComatrixCoalgebra : Coalgebra K (Module.End K V) :=
  comatrixCoalgebra K V

end Defs

end Coalgebra.Comatrix

scoped[Coalgebra.Comatrix] attribute [instance]
  Coalgebra.Comatrix.instComatrixCoalgebraStruct
  Coalgebra.Comatrix.instComatrixCoalgebra

namespace Coalgebra.Comatrix

/-! ### 2. API and Basis Formulas -/

section API

open scoped Coalgebra.Comatrix

variable (K : Type u) [Field K]
variable (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Under `Coalgebra.Comatrix`, `Coalgebra.comul` on `Module.End K V` is `comatrixComul K V`. -/
theorem comul_eq_comatrixComul :
    Coalgebra.comul (R := K) (A := Module.End K V) = comatrixComul K V :=
  rfl

/-- Under `Coalgebra.Comatrix`, `Coalgebra.counit` on `Module.End K V` is `LinearMap.trace K V`. -/
theorem counit_eq_trace :
    Coalgebra.counit (R := K) (A := Module.End K V) = LinearMap.trace K V :=
  rfl

/-- Evaluating the comatrix counit on an endomorphism returns its trace. -/
theorem counit_apply (T : Module.End K V) :
    Coalgebra.counit (R := K) T = LinearMap.trace K V T :=
  rfl

variable {K V}

/-- On a rank-one endomorphism `dualTensorHom K V V (β ⊗ₜ[K] v)`, the comatrix counit evaluates
to `β v`. -/
@[simp]
theorem counit_dualTensorHom (β : Dual K V) (v : V) :
    Coalgebra.counit (R := K) (dualTensorHom K V V (β ⊗ₜ[K] v)) = β v := by
  rw [counit_apply, LinearMap.trace_eq_contract_apply, contractLeft_apply]

/-- For any finite basis `b` of `V`, the comatrix comultiplication expands a rank-one
endomorphism as `∑ i, dualTensorHom (β ⊗ₜ b i) ⊗ₜ dualTensorHom (b.coord i ⊗ₜ v)`. -/
theorem comul_dualTensorHom_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι K V)
    (β : Dual K V) (v : V) :
    Coalgebra.comul (R := K) (dualTensorHom K V V (β ⊗ₜ[K] v)) =
      ∑ i : ι, dualTensorHom K V V (β ⊗ₜ[K] b i) ⊗ₜ[K]
        dualTensorHom K V V (b.coord i ⊗ₜ[K] v) :=
  comatrixComul_dualTensorHom_eq_sum K V b β v

/-- The comatrix counit evaluates on the identity endomorphism to `Module.finrank K V`. -/
@[simp]
theorem counit_one :
    Coalgebra.counit (R := K) (1 : Module.End K V) = (Module.finrank K V : K) := by
  rw [counit_apply, LinearMap.trace_one]

omit [FiniteDimensional K V] in
private theorem sum_dualTensorHom_coord_self {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K V) :
    (∑ j : ι, dualTensorHom K V V (b.coord j ⊗ₜ[K] b j)) = (1 : Module.End K V) := by
  ext v
  simp only [LinearMap.coe_sum, Finset.sum_apply, dualTensorHom_apply,
    one_apply_eq_self, Basis.coord_apply]
  exact Basis.sum_repr b v

/-- For any finite basis `b` of `V`, the comultiplication of the identity endomorphism is
`∑ i, ∑ j, dualTensorHom (b.coord j ⊗ₜ b i) ⊗ₜ dualTensorHom (b.coord i ⊗ₜ b j)`. -/
theorem comul_one {ι : Type*} [Fintype ι] (b : Module.Basis ι K V) :
    Coalgebra.comul (R := K) (1 : Module.End K V) =
      ∑ i : ι, ∑ j : ι, dualTensorHom K V V (b.coord j ⊗ₜ[K] b i) ⊗ₜ[K]
        dualTensorHom K V V (b.coord i ⊗ₜ[K] b j) := by
  calc
    Coalgebra.comul (R := K) (1 : Module.End K V) =
        Coalgebra.comul (R := K) (∑ j : ι, dualTensorHom K V V (b.coord j ⊗ₜ[K] b j)) := by
          rw [sum_dualTensorHom_coord_self]
    _ = ∑ j : ι, ∑ i : ι, dualTensorHom K V V (b.coord j ⊗ₜ[K] b i) ⊗ₜ[K]
          dualTensorHom K V V (b.coord i ⊗ₜ[K] b j) := by
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ ↦ comul_dualTensorHom_eq_sum b (b.coord j) (b j)
    _ = _ := Finset.sum_comm

end API

/-! ### 3. Convolution Dual Algebra Isomorphism -/

section ConvDual

open scoped Coalgebra.Comatrix

variable (K : Type u) [Field K]
variable (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private noncomputable def toConvDualAlgHom :
    Module.End K V →ₐ[K] TauCeti.ConvolutionDual K (Module.End K V) where
  toFun f := WithConv.toConv (LinearMap.trace K V ∘ₗ LinearMap.mul K (Module.End K V) f)
  map_one' := WithConv.ofConv_injective <| by
    ext T
    simp [counit_apply]
  map_mul' f g := WithConv.ofConv_injective <| linearMap_ext K V fun β v ↦ by
    let b := Basis.ofVectorSpace K V
    simp only [LinearMap.comp_apply, LinearMap.mul_apply',
      LinearMap.convMul_apply, comul_dualTensorHom_eq_sum b, map_sum,
      _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
    have hval (h : Module.End K V) (γ : Dual K V) (w : V) :
        LinearMap.trace K V (h * dualTensorHom K V V (γ ⊗ₜ[K] w)) = γ (h w) := by
      rw [Module.End.mul_eq_comp]
      have hcomp := LinearMap.congr_fun (dualTensorHom_comp_lTensor h) (γ ⊗ₜ[K] w)
      simp only [LinearMap.comp_apply, LinearMap.compRight_apply,
        LinearMap.lTensor_tmul] at hcomp
      rw [← hcomp, LinearMap.trace_eq_contract_apply, contractLeft_apply]
    rw [hval (f * g) β v]
    simp_rw [hval f β _, hval g _ v]
    calc
      β ((f * g) v) = β (f (g v)) := rfl
      _ = β (f (∑ i, (b.coord i) (g v) • b i)) := by
          simp only [Basis.coord_apply]; rw [Basis.sum_repr b (g v)]
      _ = ∑ i, β (f (b i)) * b.coord i (g v) := by
          simp only [map_sum, map_smul, smul_eq_mul]
          refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  map_zero' := WithConv.ofConv_injective <| by ext T; simp
  map_add' f g := WithConv.ofConv_injective <| by ext T; simp
  commutes' c := WithConv.ofConv_injective <| by
    ext T
    simp [Algebra.algebraMap_eq_smul_one, counit_apply]

private noncomputable def ofConvDualLinear :
    TauCeti.ConvolutionDual K (Module.End K V) →ₗ[K] Module.End K V where
  toFun φ := (Module.evalEquiv K V).symm.toLinearMap ∘ₗ
    { toFun := fun v ↦
        { toFun := fun β ↦ φ.ofConv (dualTensorHom K V V (β ⊗ₜ[K] v))
          map_add' := fun β₁ β₂ ↦ by simp [_root_.TensorProduct.add_tmul]
          map_smul' := fun c β ↦ by
            rw [← _root_.TensorProduct.smul_tmul', map_smul, map_smul, RingHom.id_apply,
              smul_eq_mul] }
      map_add' := fun v₁ v₂ ↦ by ext β; simp [_root_.TensorProduct.tmul_add]
      map_smul' := fun c v ↦ by ext β; simp [_root_.TensorProduct.tmul_smul] }
  map_add' φ₁ φ₂ := by ext v; apply (Module.evalEquiv K V).injective; ext β; simp
  map_smul' c φ := by ext v; apply (Module.evalEquiv K V).injective; ext β; simp

private theorem dual_ofConvDualLinear_apply
    (φ : TauCeti.ConvolutionDual K (Module.End K V)) (β : Dual K V) (v : V) :
    β (ofConvDualLinear K V φ v) = φ.ofConv (dualTensorHom K V V (β ⊗ₜ[K] v)) := by
  let ψ : Dual K (Dual K V) :=
    { toFun := fun γ ↦ φ.ofConv (dualTensorHom K V V (γ ⊗ₜ[K] v))
      map_add' := fun β₁ β₂ ↦ by simp [_root_.TensorProduct.add_tmul]
      map_smul' := fun c γ ↦ by
        rw [← _root_.TensorProduct.smul_tmul', map_smul, map_smul, RingHom.id_apply,
          smul_eq_mul] }
  exact DFunLike.congr_fun ((Module.evalEquiv K V).apply_symm_apply ψ) β

/-- Canonical `K`-algebra isomorphism between `TauCeti.ConvolutionDual K (Module.End K V)` and
`Module.End K V`, determined by the duality pairing `⟨φ, dualTensorHom (β ⊗ₜ v)⟩ = β (Φ(φ) v)`
and inverse `f ↦ (T ↦ trace (f * T))`. -/
noncomputable def convDualAlgEquiv :
    TauCeti.ConvolutionDual K (Module.End K V) ≃ₐ[K] Module.End K V :=
  (AlgEquiv.ofBijective (toConvDualAlgHom K V)
    ⟨fun f g h ↦ by
      have hleft (h₀ : Module.End K V) :
          ofConvDualLinear K V (toConvDualAlgHom K V h₀) = h₀ := by
        ext v
        apply (Module.evalEquiv K V).injective
        ext β
        change β (ofConvDualLinear K V (toConvDualAlgHom K V h₀) v) = β (h₀ v)
        rw [dual_ofConvDualLinear_apply]
        simp only [toConvDualAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, WithConv.ofConv_toConv, LinearMap.comp_apply, LinearMap.mul_apply',
          Module.End.mul_eq_comp]
        have hcomp := LinearMap.congr_fun (dualTensorHom_comp_lTensor h₀) (β ⊗ₜ[K] v)
        simp only [LinearMap.comp_apply, LinearMap.compRight_apply,
          LinearMap.lTensor_tmul] at hcomp
        rw [← hcomp, LinearMap.trace_eq_contract_apply, contractLeft_apply]
      rw [← hleft f, ← hleft g, h],
    fun φ ↦ ⟨ofConvDualLinear K V φ, WithConv.ofConv_injective <|
      linearMap_ext K V fun β v ↦ by
        simp only [toConvDualAlgHom, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk,
          OneHom.coe_mk, WithConv.ofConv_toConv, LinearMap.comp_apply, LinearMap.mul_apply',
          Module.End.mul_eq_comp]
        have hcomp := LinearMap.congr_fun
          (dualTensorHom_comp_lTensor (ofConvDualLinear K V φ)) (β ⊗ₜ[K] v)
        simp only [LinearMap.comp_apply, LinearMap.compRight_apply,
          LinearMap.lTensor_tmul] at hcomp
        rw [← hcomp, LinearMap.trace_eq_contract_apply, contractLeft_apply,
          dual_ofConvDualLinear_apply]⟩⟩).symm

/-- Applying `(convDualAlgEquiv K V).symm f` to `T` evaluates `LinearMap.trace K V (f * T)`. -/
theorem convDualAlgEquiv_symm_apply_ofConv (f T : Module.End K V) :
    ((convDualAlgEquiv K V).symm f).ofConv T = LinearMap.trace K V (f * T) :=
  (rfl)

/-- Applying `(convDualAlgEquiv K V).symm f` to a rank-one endomorphism
`dualTensorHom K V V (β ⊗ₜ[K] v)` evaluates to `β (f v)`. -/
@[simp]
theorem convDualAlgEquiv_symm_apply_dualTensorHom (f : Module.End K V) (β : Dual K V) (v : V) :
    ((convDualAlgEquiv K V).symm f).ofConv (dualTensorHom K V V (β ⊗ₜ[K] v)) = β (f v) := by
  rw [convDualAlgEquiv_symm_apply_ofConv, Module.End.mul_eq_comp]
  have hcomp := LinearMap.congr_fun (dualTensorHom_comp_lTensor f) (β ⊗ₜ[K] v)
  simp only [LinearMap.comp_apply, LinearMap.compRight_apply, LinearMap.lTensor_tmul] at hcomp
  rw [← hcomp, LinearMap.trace_eq_contract_apply, contractLeft_apply]

/-- Pairing a convolution functional `φ` with `dualTensorHom K V V (β ⊗ₜ[K] v)` equals
evaluating `β` at `convDualAlgEquiv K V φ v`. -/
theorem dual_convDualAlgEquiv_apply (φ : TauCeti.ConvolutionDual K (Module.End K V))
    (β : Dual K V) (v : V) :
    β (convDualAlgEquiv K V φ v) = φ.ofConv (dualTensorHom K V V (β ⊗ₜ[K] v)) := by
  have h := congrArg (fun ψ : TauCeti.ConvolutionDual K (Module.End K V) ↦
      ψ.ofConv (dualTensorHom K V V (β ⊗ₜ[K] v)))
    ((convDualAlgEquiv K V).symm_apply_apply φ)
  simpa only [convDualAlgEquiv_symm_apply_dualTensorHom] using h

/-- Trace pairing formula for `convDualAlgEquiv K V`: `trace (convDualAlgEquiv K V φ * T) = φ T`. -/
theorem trace_mul_convDualAlgEquiv (φ : TauCeti.ConvolutionDual K (Module.End K V))
    (T : Module.End K V) :
    LinearMap.trace K V (convDualAlgEquiv K V φ * T) = φ.ofConv T := by
  rw [← convDualAlgEquiv_symm_apply_ofConv, AlgEquiv.symm_apply_apply]

/-- The comatrix coalgebra `Module.End K V` is cocommutative if and only if
`Module.finrank K V ≤ 1`. -/
theorem isCocomm_iff :
    Coalgebra.IsCocomm K (Module.End K V) ↔ Module.finrank K V ≤ 1 := by
  constructor
  · intro hc
    by_contra! hgt
    let b := Basis.ofVectorSpace K V
    have hcard : 1 < Fintype.card (Basis.ofVectorSpaceIndex K V) := by
      rwa [Module.finrank_eq_card_basis b] at hgt
    have hnt : Nontrivial (Basis.ofVectorSpaceIndex K V) :=
      Fintype.one_lt_card_iff_nontrivial.mp hcard
    obtain ⟨i, j, hij⟩ := exists_pair_ne (Basis.ofVectorSpaceIndex K V)
    let S : Module.End K V := dualTensorHom K V V (b.coord i ⊗ₜ[K] b i)
    let T : Module.End K V := dualTensorHom K V V (b.coord j ⊗ₜ[K] b i)
    have hcomm := Coalgebra.comm_comul K (dualTensorHom K V V (b.coord i ⊗ₜ[K] b j))
    have hpair := congrArg (LinearMap.mul' K K ∘ₗ
        _root_.TensorProduct.map ((convDualAlgEquiv K V).symm S).ofConv
          ((convDualAlgEquiv K V).symm T).ofConv) hcomm
    have hL :
        (LinearMap.mul' K K ∘ₗ _root_.TensorProduct.map ((convDualAlgEquiv K V).symm S).ofConv
          ((convDualAlgEquiv K V).symm T).ofConv)
          (_root_.TensorProduct.comm K _ _ (Coalgebra.comul (R := K)
            (dualTensorHom K V V (b.coord i ⊗ₜ[K] b j)))) =
        0 := by
      rw [comul_dualTensorHom_eq_sum b, map_sum]
      simp only [LinearMap.comp_apply, map_sum, _root_.TensorProduct.comm_tmul,
        _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
        convDualAlgEquiv_symm_apply_dualTensorHom, S, T]
      simp only [dualTensorHom_apply, map_smul, smul_eq_mul,
        Basis.coord_apply, Basis.repr_self]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      by_cases hkj : k = j
      · subst hkj; simp [hij]
      · simp [hkj]
    have hR :
        (LinearMap.mul' K K ∘ₗ _root_.TensorProduct.map ((convDualAlgEquiv K V).symm S).ofConv
          ((convDualAlgEquiv K V).symm T).ofConv)
          (Coalgebra.comul (R := K) (dualTensorHom K V V (b.coord i ⊗ₜ[K] b j))) =
        1 := by
      rw [comul_dualTensorHom_eq_sum b, map_sum]
      simp only [LinearMap.comp_apply, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
        convDualAlgEquiv_symm_apply_dualTensorHom, S, T, dualTensorHom_apply,
        Basis.coord_apply, Basis.repr_self]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        simp [hki.symm]
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [hL, hR] at hpair
    exact zero_ne_one hpair
  · intro hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · have : Subsingleton V := Module.finrank_zero_iff.mp h0
      have : Subsingleton (Module.End K V) := inferInstance
      exact ⟨LinearMap.ext fun _ ↦ Subsingleton.elim _ _⟩
    · refine ⟨linearMap_ext K V fun β v ↦ ?_⟩
      let b := Basis.ofVectorSpace K V
      have hcard : Fintype.card (Basis.ofVectorSpaceIndex K V) = 1 := by
        rw [← Module.finrank_eq_card_basis b, h1]
      obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hcard
      have huniv : (Finset.univ : Finset (Basis.ofVectorSpaceIndex K V)) = {i₀} :=
        Finset.eq_singleton_iff_unique_mem.mpr ⟨Finset.mem_univ i₀, fun i _ ↦ hi₀ i⟩
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, comul_dualTensorHom_eq_sum b,
        _root_.TensorProduct.comm_tmul, huniv, Finset.sum_singleton]
      have hv : v = b.coord i₀ v • b i₀ := by
        simpa [Basis.coord_apply, huniv] using (Basis.sum_repr b v).symm
      have hβ : β = β (b i₀) • b.coord i₀ := by
        ext x
        conv_lhs => rw [← Basis.sum_repr b x]
        simp [huniv, Basis.coord_apply, mul_comm]
      conv_lhs => rw [hβ, hv]
      conv_rhs => rw [hβ, hv]
      simp only [← _root_.TensorProduct.smul_tmul', _root_.TensorProduct.tmul_smul, map_smul]
      rw [smul_comm]

end ConvDual

/-! ### 4. Conjugation Coalgebra Isomorphisms -/

section Conjugation

open scoped Coalgebra.Comatrix

variable (K : Type u) [Field K]
variable (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (W : Type w) [AddCommGroup W] [Module K W] [FiniteDimensional K W]

omit [FiniteDimensional K V] [FiniteDimensional K W] in
private theorem conj_dualTensorHom (e : V ≃ₗ[K] W) (β : Dual K V) (v : V) :
    e.conj (dualTensorHom K V V (β ⊗ₜ[K] v)) =
      dualTensorHom K W W ((β ∘ₗ e.symm.toLinearMap) ⊗ₜ[K] e v) := by
  ext w
  simp [LinearEquiv.conj_apply, dualTensorHom_apply]

/-- Conjugation by a linear equivalence `e : V ≃ₗ[K] W` induces a `K`-coalgebra isomorphism
`Module.End K V ≃ₗc[K] Module.End K W` sending `T ↦ e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap`. -/
noncomputable def conjCoalgEquiv (e : V ≃ₗ[K] W) :
    Module.End K V ≃ₗc[K] Module.End K W where
  toLinearEquiv := e.conj
  counit_comp := by
    ext T
    exact LinearMap.trace_conj' T e
  map_comp_comul := by
    refine linearMap_ext K V fun β v ↦ ?_
    let b := Basis.ofVectorSpace K V
    let b' := b.map e
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change _root_.TensorProduct.map e.conj.toLinearMap e.conj.toLinearMap
        (Coalgebra.comul (R := K) (dualTensorHom K V V (β ⊗ₜ[K] v))) =
      Coalgebra.comul (R := K) (e.conj (dualTensorHom K V V (β ⊗ₜ[K] v)))
    rw [conj_dualTensorHom, comul_dualTensorHom_eq_sum b', comul_dualTensorHom_eq_sum b, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [_root_.TensorProduct.map_tmul]
    simp only [LinearEquiv.coe_toLinearMap, conj_dualTensorHom]
    have hcoord : b'.coord i = b.coord i ∘ₗ e.symm.toLinearMap := by
      ext w
      simp [b', Basis.coord_apply, Basis.map_repr]
    simp only [b', Basis.map_apply, hcoord]

@[simp]
theorem conjCoalgEquiv_apply (e : V ≃ₗ[K] W) (T : Module.End K V) :
    conjCoalgEquiv K V W e T = e.toLinearMap ∘ₗ T ∘ₗ e.symm.toLinearMap :=
  (rfl)

@[simp]
theorem conjCoalgEquiv_symm_apply (e : V ≃ₗ[K] W) (T : Module.End K W) :
    (conjCoalgEquiv K V W e).symm T = e.symm.toLinearMap ∘ₗ T ∘ₗ e.toLinearMap :=
  (rfl)

@[simp]
theorem conjCoalgEquiv_refl :
    conjCoalgEquiv K V V (LinearEquiv.refl K V) = CoalgEquiv.refl K (Module.End K V) := by
  ext T x
  simp

theorem conjCoalgEquiv_symm (e : V ≃ₗ[K] W) :
    (conjCoalgEquiv K V W e).symm = conjCoalgEquiv K W V e.symm := by
  ext T x
  simp

theorem conjCoalgEquiv_trans {U : Type*} [AddCommGroup U] [Module K U] [FiniteDimensional K U]
    (e₁ : V ≃ₗ[K] W) (e₂ : W ≃ₗ[K] U) :
    conjCoalgEquiv K V U (e₁.trans e₂) =
      (conjCoalgEquiv K V W e₁).trans (conjCoalgEquiv K W U e₂) := by
  ext T x
  simp

/-- Conjugation by an invertible endomorphism `P : (Module.End K V)ˣ` is a `K`-coalgebra
automorphism `T ↦ ↑P * T * ↑P⁻¹` of `Module.End K V`. -/
noncomputable def conjCoalgAut (P : (Module.End K V)ˣ) :
    Module.End K V ≃ₗc[K] Module.End K V :=
  conjCoalgEquiv K V V
    (LinearEquiv.ofLinearMap (↑P : Module.End K V) (↑P⁻¹ : Module.End K V)
      (by ext x; exact congrArg (fun f : Module.End K V ↦ f x) P.mul_inv)
      (by ext x; exact congrArg (fun f : Module.End K V ↦ f x) P.inv_mul))

@[simp]
theorem conjCoalgAut_apply (P : (Module.End K V)ˣ) (T : Module.End K V) :
    conjCoalgAut K V P T = ↑P * T * ↑P⁻¹ :=
  (rfl)

@[simp]
theorem conjCoalgAut_symm_apply (P : (Module.End K V)ˣ) (T : Module.End K V) :
    (conjCoalgAut K V P).symm T = ↑P⁻¹ * T * ↑P :=
  (rfl)

@[simp]
theorem conjCoalgAut_one :
    conjCoalgAut K V 1 = CoalgEquiv.refl K (Module.End K V) := by
  ext T x
  simp

theorem conjCoalgAut_mul (P Q : (Module.End K V)ˣ) :
    conjCoalgAut K V (P * Q) = (conjCoalgAut K V Q).trans (conjCoalgAut K V P) := by
  ext T x
  simp [mul_assoc]

end Conjugation

/-! ### 5. Tensor Product Coalgebra Isomorphism -/

section TensorProductEquiv

open scoped Coalgebra.Comatrix

variable (K : Type u) [Field K]
variable (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (W : Type w) [AddCommGroup W] [Module K W] [FiniteDimensional K W]

private theorem homTensorHomEquiv_tmul (S : Module.End K V) (T : Module.End K W) :
    homTensorHomEquiv K V W V W (S ⊗ₜ[K] T) = _root_.TensorProduct.map S T := by
  rw [homTensorHomEquiv_apply, _root_.TensorProduct.homTensorHomMap_apply]

/-- Canonical `K`-coalgebra isomorphism
`Module.End K V ⊗[K] Module.End K W ≃ₗc[K] Module.End K (V ⊗[K] W)` matching
`homTensorHomEquiv K V W V W` (`S ⊗ₜ T ↦ TensorProduct.map S T`). -/
noncomputable def tensorCoalgEquiv :
    Module.End K V ⊗[K] Module.End K W ≃ₗc[K] Module.End K (V ⊗[K] W) where
  toLinearEquiv := homTensorHomEquiv K V W V W
  counit_comp := by
    apply _root_.TensorProduct.ext'
    intro S T
    change Coalgebra.counit (R := K) (homTensorHomEquiv K V W V W (S ⊗ₜ[K] T)) =
      Coalgebra.counit (R := K) (S ⊗ₜ[K] T)
    rw [homTensorHomEquiv_tmul, counit_apply, LinearMap.trace_tensorProduct',
      _root_.TensorProduct.counit_tmul, counit_apply, counit_apply, smul_eq_mul, mul_comm]
  map_comp_comul := by
    apply _root_.TensorProduct.ext
    refine linearMap_ext K V fun β v ↦ ?_
    refine linearMap_ext K W fun γ w ↦ ?_
    let bV := Basis.ofVectorSpace K V
    let bW := Basis.ofVectorSpace K W
    let bVW := bV.tensorProduct bW
    simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, _root_.TensorProduct.mk_apply,
      LinearEquiv.coe_toLinearMap, homTensorHomEquiv_tmul]
    rw [map_dualTensorHom, comul_dualTensorHom_eq_sum bVW,
      _root_.TensorProduct.comul_tmul, comul_dualTensorHom_eq_sum bV,
      comul_dualTensorHom_eq_sum bW, _root_.TensorProduct.sum_tmul, map_sum]
    simp only [_root_.TensorProduct.tmul_sum, map_sum,
      _root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      _root_.TensorProduct.map_tmul, LinearEquiv.coe_toLinearMap, homTensorHomEquiv_tmul]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hcoord :
        bVW.coord (i, j) = dualDistrib K V W (bV.coord i ⊗ₜ[K] bW.coord j) := by
      apply _root_.TensorProduct.ext'
      intro x y
      simp [bVW, Basis.coord_apply, Basis.tensorProduct_repr_tmul_apply, mul_comm]
    simp only [bVW, Basis.tensorProduct_apply, hcoord, map_dualTensorHom]

theorem tensorCoalgEquiv_toLinearEquiv :
    (tensorCoalgEquiv K V W :
      Module.End K V ⊗[K] Module.End K W ≃ₗ[K] Module.End K (V ⊗[K] W)) =
      homTensorHomEquiv K V W V W :=
  (rfl)

@[simp]
theorem tensorCoalgEquiv_tmul (S : Module.End K V) (T : Module.End K W) :
    tensorCoalgEquiv K V W (S ⊗ₜ[K] T) = _root_.TensorProduct.map S T :=
  homTensorHomEquiv_tmul K V W S T

@[simp]
theorem tensorCoalgEquiv_symm_map (S : Module.End K V) (T : Module.End K W) :
    (tensorCoalgEquiv K V W).symm (_root_.TensorProduct.map S T) = S ⊗ₜ[K] T := by
  rw [← tensorCoalgEquiv_tmul, CoalgEquiv.symm_apply_apply]

end TensorProductEquiv

/-! ### 6. Matrix Coefficients as Coalgebra and Comodule Morphisms -/

section MatrixCoefficient

open scoped Coalgebra.Comatrix

variable (K : Type u) [Field K]
variable (V : Type v) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable (C : Type w) [AddCommGroup C] [Module K C] [Coalgebra K C] [TauCeti.Comodule K C V]

/-- The canonical `K`-coalgebra morphism `Module.End K V →ₗc[K] C` attached to a right
`C`-comodule `V`, sending `dualTensorHom K V V (β ⊗ₜ[K] v)` to `matrixCoefficient β v`. -/
noncomputable def matrixCoefficientCoalgHom : Module.End K V →ₗc[K] C where
  toLinearMap :=
    TauCeti.Comodule.matrixCoefficientTensor (R := K) (C := C) (M := V) ∘ₗ
      (dualTensorHomEquiv K V V).symm.toLinearMap
  counit_comp := linearMap_ext K V fun β v ↦ by
    simp [TauCeti.Comodule.counit_matrixCoefficient]
  map_comp_comul := linearMap_ext K V fun β v ↦ by
    let b := Basis.ofVectorSpace K V
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      dualTensorHomEquiv_symm_dualTensorHom,
      TauCeti.Comodule.matrixCoefficientTensor_tmul]
    rw [TauCeti.Comodule.comul_matrixCoefficient_eq_sum (R := K) (C := C) b,
      comul_dualTensorHom_eq_sum b, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [_root_.TensorProduct.map_tmul]

theorem matrixCoefficientCoalgHom_toLinearMap :
    (matrixCoefficientCoalgHom K V C).toLinearMap =
      TauCeti.Comodule.matrixCoefficientTensor (R := K) (C := C) (M := V) ∘ₗ
        (dualTensorHomEquiv K V V).symm.toLinearMap :=
  (rfl)

@[simp]
theorem matrixCoefficientCoalgHom_dualTensorHom (β : Dual K V) (v : V) :
    matrixCoefficientCoalgHom K V C (dualTensorHom K V V (β ⊗ₜ[K] v)) =
      TauCeti.Comodule.matrixCoefficient (R := K) (C := C) β v := by
  rw [← CoalgHom.coe_linearMapOfClass, ← CoalgHom.toLinearMap_eq_ofClass,
    matrixCoefficientCoalgHom_toLinearMap]
  simp

/-- Dualizing `matrixCoefficientCoalgHom` via `convDualAlgEquiv` recovers the convolution action
of `WithConv (Module.Dual K C)` on `V`. -/
theorem convDualAlgEquiv_convPrecomp_matrixCoefficientCoalgHom
    (f : TauCeti.ConvolutionDual K C) :
    convDualAlgEquiv K V ((matrixCoefficientCoalgHom K V C).convPrecomp f) =
      TauCeti.Comodule.convolutionAction (R := K) (C := C) (M := V) f := by
  apply (convDualAlgEquiv K V).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  refine WithConv.ofConv_injective <| linearMap_ext K V fun β v ↦ ?_
  change (WithConv.toConv (f.ofConv ∘ₗ
      (matrixCoefficientCoalgHom K V C : Module.End K V →ₗ[K] C))).ofConv
      (dualTensorHom K V V (β ⊗ₜ[K] v)) = _
  rw [WithConv.ofConv_toConv, LinearMap.comp_apply, CoalgHom.coe_linearMapOfClass,
    matrixCoefficientCoalgHom_dualTensorHom, convDualAlgEquiv_symm_apply_ofConv]
  have h := WithConv.apply_matrixCoefficientTensor_eq_trace (R := K) (C := C) (M := V)
    f (β ⊗ₜ[K] v)
  simpa using h

/-- Right `C`-comodule structure on `Dual K V ⊗[K] V` acting trivially on `Dual K V` and via
`TauCeti.Comodule.coact` on `V`. -/
@[instance_reducible]
noncomputable def dualTensorComodule : TauCeti.Comodule K C (Dual K V ⊗[K] V) where
  coact := (_root_.TensorProduct.assoc K (Dual K V) V C).symm.toLinearMap ∘ₗ
    (TauCeti.Comodule.coact (R := K) (C := C) (M := V)).lTensor (Dual K V)
  coassoc := by
    apply _root_.TensorProduct.ext
    ext β v
    simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, _root_.TensorProduct.mk_apply,
      LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap]
    let b := Basis.ofVectorSpace K V
    rw [TauCeti.Comodule.coact_eq_sum_basis_matrixCoefficient (R := K) (C := C) b v,
      _root_.TensorProduct.tmul_sum, map_sum]
    simp only [_root_.TensorProduct.assoc_symm_tmul, LinearMap.rTensor_tmul,
      _root_.TensorProduct.tmul_sum, map_sum, LinearMap.lTensor_tmul,
      TauCeti.Comodule.comul_matrixCoefficient_eq_sum (R := K) (C := C) b]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [TauCeti.Comodule.coact_eq_sum_basis_matrixCoefficient (R := K) (C := C) b,
      _root_.TensorProduct.tmul_sum, _root_.TensorProduct.sum_tmul, map_sum]
  lTensor_counit_comp_coact := by
    apply _root_.TensorProduct.ext
    ext β v
    simp only [LinearMap.compr₂ₛₗ_apply, LinearMap.comp_apply, _root_.TensorProduct.mk_apply,
      LinearMap.lTensor_tmul, LinearEquiv.coe_toLinearMap, LinearMap.flip_apply]
    let b := Basis.ofVectorSpace K V
    rw [TauCeti.Comodule.coact_eq_sum_basis_matrixCoefficient (R := K) (C := C) b v,
      _root_.TensorProduct.tmul_sum, map_sum, map_sum]
    simp only [_root_.TensorProduct.assoc_symm_tmul, LinearMap.lTensor_tmul,
      TauCeti.Comodule.counit_matrixCoefficient]
    calc
      (∑ i, (β ⊗ₜ[K] b i) ⊗ₜ[K] (b.coord i) v) =
          ∑ i, (β ⊗ₜ[K] ((b.coord i) v • b i)) ⊗ₜ[K] (1 : K) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [_root_.TensorProduct.tmul_smul, _root_.TensorProduct.smul_tmul,
              smul_eq_mul, mul_one]
      _ = (β ⊗ₜ[K] ∑ i, (b.coord i) v • b i) ⊗ₜ[K] (1 : K) := by
            rw [_root_.TensorProduct.tmul_sum, _root_.TensorProduct.sum_tmul]
      _ = (β ⊗ₜ[K] v) ⊗ₜ[K] (1 : K) := by
            simp only [Basis.coord_apply]
            rw [Basis.sum_repr b v]

/-- Right `C`-comodule structure on `Module.End K V` transported from `Dual K V ⊗[K] V` along
`dualTensorHomEquiv K V V`. -/
@[instance_reducible]
noncomputable def comatrixComodule : TauCeti.Comodule K C (Module.End K V) :=
  let _ : TauCeti.Comodule K C (Dual K V ⊗[K] V) := dualTensorComodule K V C
  TauCeti.Comodule.Transport (R := K) (C := C) (dualTensorHomEquiv K V V)

/-- Basis-free formula for the transported `C`-coaction on a rank-one endomorphism. -/
theorem comatrixComodule_coact_dualTensorHom (β : Dual K V) (v : V) :
    let _ : TauCeti.Comodule K C (Module.End K V) := comatrixComodule K V C
    TauCeti.Comodule.coact (R := K) (C := C) (dualTensorHom K V V (β ⊗ₜ[K] v)) =
      _root_.TensorProduct.map (dualTensorHom K V V) LinearMap.id
        ((_root_.TensorProduct.assoc K (Dual K V) V C).symm
          (β ⊗ₜ[K] TauCeti.Comodule.coact (R := K) (C := C) v)) := by
  let _ : TauCeti.Comodule K C (Dual K V ⊗[K] V) := dualTensorComodule K V C
  change (TauCeti.Comodule.Transport (R := K) (C := C) (dualTensorHomEquiv K V V)).coact
      (dualTensorHom K V V (β ⊗ₜ[K] v)) = _
  rw [TauCeti.Comodule.transport_coact_apply, toLinearMap_dualTensorHomEquiv,
    dualTensorHomEquiv_symm_dualTensorHom]
  have hcoact :
      TauCeti.Comodule.coact (R := K) (C := C) (β ⊗ₜ[K] v) =
        (_root_.TensorProduct.assoc K (Dual K V) V C).symm
          (β ⊗ₜ[K] TauCeti.Comodule.coact (R := K) (C := C) v) :=
    rfl
  rw [hcoact]

/-- Expansion of the transported `C`-coaction on a rank-one endomorphism in a finite basis. -/
theorem comatrixComodule_coact_dualTensorHom_eq_sum {ι : Type*} [Fintype ι]
    (b : Module.Basis ι K V) (β : Dual K V) (v : V) :
    let _ : TauCeti.Comodule K C (Module.End K V) := comatrixComodule K V C
    TauCeti.Comodule.coact (R := K) (C := C) (dualTensorHom K V V (β ⊗ₜ[K] v)) =
      ∑ i : ι, dualTensorHom K V V (β ⊗ₜ[K] b i) ⊗ₜ[K]
        TauCeti.Comodule.matrixCoefficient (R := K) (C := C) (b.coord i) v := by
  have h0 := comatrixComodule_coact_dualTensorHom K V C β v
  rw [TauCeti.Comodule.coact_eq_sum_basis_matrixCoefficient (R := K) (C := C) b v,
    _root_.TensorProduct.tmul_sum, map_sum, map_sum] at h0
  simpa only [_root_.TensorProduct.assoc_symm_tmul, _root_.TensorProduct.map_tmul,
    LinearMap.id_apply] using h0

/-- The transported `C`-comodule structure `comatrixComodule K V C` coincides with corestricting
the regular `Module.End K V`-comodule along `matrixCoefficientCoalgHom K V C`. -/
theorem comatrixComodule_eq_corestrict :
    comatrixComodule K V C =
      TauCeti.Comodule.Corestrict (matrixCoefficientCoalgHom K V C) := by
  refine TauCeti.Comodule.ext (linearMap_ext K V fun β v ↦ ?_)
  let b := Basis.ofVectorSpace K V
  change (comatrixComodule K V C).coact (dualTensorHom K V V (β ⊗ₜ[K] v)) =
    (TauCeti.Comodule.Corestrict (matrixCoefficientCoalgHom K V C)).coact
      (dualTensorHom K V V (β ⊗ₜ[K] v))
  have h1 := comatrixComodule_coact_dualTensorHom_eq_sum K V C b β v
  rw [TauCeti.Comodule.corestrict_coact_apply, TauCeti.Comodule.instSelf_coact,
    comul_dualTensorHom_eq_sum b, map_sum]
  simpa only [_root_.TensorProduct.map_tmul, LinearMap.id_apply, CoalgHom.toLinearMap_eq_ofClass,
    CoalgHom.coe_linearMapOfClass, matrixCoefficientCoalgHom_dualTensorHom] using h1

/-- `matrixCoefficientCoalgHom K V C` as a morphism of right `C`-comodules from
`comatrixComodule K V C` to the regular right `C`-comodule. -/
noncomputable def matrixCoefficientComoduleHom :
    let _ : TauCeti.Comodule K C (Module.End K V) := comatrixComodule K V C
    TauCeti.Comodule.Hom K C (Module.End K V) C :=
  let _ : TauCeti.Comodule K C (Module.End K V) := comatrixComodule K V C
  { toLinearMap := (matrixCoefficientCoalgHom K V C).toLinearMap
    map_coact := linearMap_ext K V fun β v ↦ by
      let b := Basis.ofVectorSpace K V
      change _root_.TensorProduct.map (matrixCoefficientCoalgHom K V C).toLinearMap LinearMap.id
          ((comatrixComodule K V C).coact (dualTensorHom K V V (β ⊗ₜ[K] v))) =
        Coalgebra.comul (R := K)
          (matrixCoefficientCoalgHom K V C (dualTensorHom K V V (β ⊗ₜ[K] v)))
      rw [matrixCoefficientCoalgHom_dualTensorHom,
        TauCeti.Comodule.comul_matrixCoefficient_eq_sum (R := K) (C := C) b,
        comatrixComodule_coact_dualTensorHom_eq_sum K V C b β v, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [_root_.TensorProduct.map_tmul, CoalgHom.toLinearMap_eq_ofClass,
        CoalgHom.coe_linearMapOfClass, matrixCoefficientCoalgHom_dualTensorHom,
        LinearMap.id_apply] }

@[simp]
theorem matrixCoefficientComoduleHom_toLinearMap :
    let _ : TauCeti.Comodule K C (Module.End K V) := comatrixComodule K V C
    (matrixCoefficientComoduleHom K V C).toLinearMap =
      (matrixCoefficientCoalgHom K V C).toLinearMap :=
  (rfl)

@[simp]
theorem matrixCoefficientComoduleHom_apply (T : Module.End K V) :
    let _ : TauCeti.Comodule K C (Module.End K V) := comatrixComodule K V C
    matrixCoefficientComoduleHom K V C T = matrixCoefficientCoalgHom K V C T :=
  (rfl)

end MatrixCoefficient

end Coalgebra.Comatrix
