/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Grassmannian.TotallyRealConjugation
public import PaperLib.LinearAlgebra.Grassmannian.TotallyRealChart
public import TauCeti.LinearAlgebra.TotallyReal.CompatibleForm
public import TauCeti.LinearAlgebra.TotallyReal.Maslov.Index

import PaperLib.LinearAlgebra.Grassmannian.TotallyRealExtension
import TauCeti.LinearAlgebra.TotallyReal.Maslov.Map

/-!
# Totally Real Grassmannians, Operator Cayley--Souriau Formulas, Symplectic Forms, and Loop Parity

This module organizes maximal totally real submodules into
`PaperLib.TotallyRealGrassmannian J`, proves the conjugation-commutation stabilizer criteria,
constructs the stabilizer isomorphism and coset equivalence, develops the complexified slope and
operator Cayley--Souriau calculus on graphical submodules
`PaperLib.Submodule.graphSubmodule J L₀ T` (from
`PaperLib.LinearAlgebra.Grassmannian.TotallyRealChart`), constructs the compatible alternating
2-form cutting out isotropic graphs by operator symmetry, and proves McDuff--Salamon's loop
orientability parity law. All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.IsMaximalTotallyReal.complexExtend`,
  `PaperLib.IsMaximalTotallyReal.complexExtendAlgHom`,
  `PaperLib.IsMaximalTotallyReal.complexExtendEquiv`: canonical complexification of real
  endomorphisms (as an injective unital `ℝ`-algebra homomorphism) and automorphisms along `L₀`.
- `PaperLib.TotallyRealGrassmannian`, `PaperLib.TotallyRealGrassmannian.congrEquiv`,
  `PaperLib.TotallyRealGrassmannian.stabilizerMulEquiv`,
  `PaperLib.TotallyRealGrassmannian.quotientStabilizerEquiv`: the totally real Grassmannian,
  functoriality over semirings, stabilizer isomorphism, and homogeneous coset bijection.
- `PaperLib.IsMaximalTotallyReal.graphMaximalEquiv`,
  `PaperLib.IsMaximalTotallyReal.cayleyEquiv`,
  `PaperLib.IsMaximalTotallyReal.cayleySubEquiv`: graphical Cayley chart and complexified
  Cayley automorphisms `id ± i • T_ℂ`.
- `PaperLib.IsMaximalTotallyReal.compatibleSymplecticForm`: the compatible alternating
  `J`-invariant 2-form `ω_g(v, w) = g'(J v, w)`.
- `PaperLib.TotallyRealLoop.frameMonodromy`, `PaperLib.TotallyRealLoop.IsOrientable`: endpoint
  real frame monodromy and real orientability of closed loops of maximal totally real subspaces.

## Main results

- `PaperLib.IsMaximalTotallyReal.complexExtend_injective`,
  `PaperLib.IsMaximalTotallyReal.complexExtend_comp_conjugation`,
  `PaperLib.IsMaximalTotallyReal.conjEnd_complexExtend`: injectivity of `complexExtend` and
  commutation with intrinsic conjugation.
- `PaperLib.TotallyRealGrassmannian.mem_stabilizer_iff_commute_conjugation`,
  `PaperLib.TotallyRealGrassmannian.mem_stabilizer_iff_conjEnd_eq_self`,
  `PaperLib.TotallyRealGrassmannian.instNontrivialComplex`: conjugation-commutation stabilizer
  criteria and nontriviality of the complex totally real Grassmannian.
- `PaperLib.IsMaximalTotallyReal.bijective_id_add_I_smul_and_sub_iff`,
  `PaperLib.IsMaximalTotallyReal.tfae_isMaximalTotallyReal_graphSubmodule`,
  `PaperLib.IsMaximalTotallyReal.mutualReflection_graphSubmodule`,
  `PaperLib.IsMaximalTotallyReal.conjugation_graphSubmodule`,
  `PaperLib.IsMaximalTotallyReal.maslovPhase_graphSubmodule`,
  `PaperLib.IsMaximalTotallyReal.maslovPhase_graphSubmodule_eq_det_div_det`: four-way
  automorphism equivalence, operator Cayley--Souriau formulas, and Cayley Maslov phase.
- `PaperLib.IsMaximalTotallyReal.compatibleSymplecticForm_eq_sub`,
  `PaperLib.IsMaximalTotallyReal.isAlt_compatibleSymplecticForm`,
  `PaperLib.IsMaximalTotallyReal.orthogonal_compatibleSymplecticForm`,
  `PaperLib.IsMaximalTotallyReal.compatibleSymplecticForm_graphSubmodule_eq_zero_iff`:
  projection-difference formula, alternating property in every characteristic, Lagrangian
  basepoints, and symmetric-operator graphs.
- `PaperLib.TotallyRealLoop.det_frameMonodromy`,
  `PaperLib.TotallyRealLoop.isOrientable_iff_even_maslovIndex`,
  `PaperLib.TotallyRealLoop.not_isOrientable_rotation_span_one`,
  `PaperLib.TotallyRealLoop.isOrientable_rotationZPow_two_span_one`: loop monodromy determinant
  sign identity, McDuff--Salamon parity law, and circle-loop witnesses.

## References

* D. McDuff and D. Salamon, *Introduction to Symplectic Topology*, 3rd ed., Oxford University
  Press, 2017, doi:10.1093/oso/9780198794899.001.0001.
* M. de Gosson, *Symplectic Geometry and Quantum Mechanics*, Birkhäuser, 2006,
  doi:10.1007/3-7643-7575-2.

## Tags

totally real Grassmannian, Cayley--Souriau transform, Maslov index, loop orientability
-/

public section

namespace PaperLib

/-! ### 1. Complexification of Real Endomorphisms Along a Maximal Totally Real Subspace -/

namespace IsMaximalTotallyReal

section ComplexExtend
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  {L₀ : Submodule ℝ E}
  (hL₀ : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
include hL₀

private lemma complexExtend_map_I (T : L₀ →ₗ[ℝ] L₀) (v : E) :
    let P₀ := L₀.projectionOnto (L₀.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ))
      hL₀.isCompl
    let J_I := (LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ
    (L₀.subtype ∘ₗ T ∘ₗ P₀ - J_I ∘ₗ L₀.subtype ∘ₗ T ∘ₗ P₀ ∘ₗ J_I) (Complex.I • v) =
      Complex.I • (L₀.subtype ∘ₗ T ∘ₗ P₀ - J_I ∘ₗ L₀.subtype ∘ₗ T ∘ₗ P₀ ∘ₗ J_I) v := by
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    LinearMap.lsmul_apply, Submodule.subtype_apply, smul_smul, Complex.I_mul_I, neg_one_smul,
    map_neg, sub_neg_eq_add, smul_sub]
  exact add_comm _ _

/-- The unique `ℂ`-linear extension `T_ℂ : E →ₗ[ℂ] E` of `T : L₀ →ₗ[ℝ] L₀` along `E = L₀ ⊕ i L₀`,
given by `v ↦ T (P₀ v) - i • T (P₀ (i • v))`. -/
noncomputable def complexExtend (T : L₀ →ₗ[ℝ] L₀) : E →ₗ[ℂ] E :=
  let P₀ := L₀.projectionOnto (L₀.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ))
    hL₀.isCompl
  let J_I := (LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ
  (L₀.subtype ∘ₗ T ∘ₗ P₀ - J_I ∘ₗ L₀.subtype ∘ₗ T ∘ₗ P₀ ∘ₗ J_I).complexOfMapISmul
    (complexExtend_map_I hL₀ T)

/-- Evaluation formula for `PaperLib.IsMaximalTotallyReal.complexExtend`. -/
theorem complexExtend_apply (T : L₀ →ₗ[ℝ] L₀) (v : E) :
    complexExtend hL₀ T v =
      (T (L₀.projectionOnto (L₀.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ))
          hL₀.isCompl v) : E) -
        Complex.I • (T (L₀.projectionOnto
          (L₀.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ))
          hL₀.isCompl (Complex.I • v)) : E) :=
  congrFun (LinearMap.coe_complexOfMapISmul _ (complexExtend_map_I hL₀ T)) v

/-- `complexExtend hL₀ T` restricts to `T` on vectors of `L₀`. -/
theorem complexExtend_apply_mem (T : L₀ →ₗ[ℝ] L₀) {x : E} (hx : x ∈ L₀) :
    complexExtend hL₀ T x = (T ⟨x, hx⟩ : E) := by
  have hxI : Complex.I • x ∈ L₀.map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) :=
    ⟨x, hx, rfl⟩
  rw [complexExtend_apply hL₀ T x, Submodule.projectionOnto_apply_of_mem_left hL₀.isCompl hx,
    Submodule.projectionOnto_apply_of_mem_right hL₀.isCompl hxI,
    map_zero, Submodule.coe_zero, smul_zero, sub_zero]

/-- `complexExtend hL₀ T` agrees with `T` on coerced elements `x : L₀`. -/
@[simp] theorem complexExtend_apply_coe (T : L₀ →ₗ[ℝ] L₀) (x : L₀) :
    complexExtend hL₀ T (x : E) = (T x : E) :=
  complexExtend_apply_mem hL₀ T x.2

/-- Any `ℂ`-linear endomorphism agreeing with `T` on `L₀` equals `complexExtend hL₀ T`. -/
theorem eq_complexExtend_of_apply_coe {T : L₀ →ₗ[ℝ] L₀} {f : E →ₗ[ℂ] E}
    (hf : ∀ x : L₀, f (x : E) = (T x : E)) : f = complexExtend hL₀ T := by
  have hspan : Submodule.span ℝ (Set.range (L₀.subtype : L₀ → E)) = L₀ := by
    rw [Submodule.coe_subtype, Subtype.range_coe_subtype, SetLike.setOfPred_mem_eq,
      Submodule.span_eq]
  apply LinearMap.ext_on (hL₀.span_complex_eq_top hspan)
  rintro v ⟨x, rfl⟩
  exact (hf x).trans (complexExtend_apply_coe hL₀ T x).symm

/-- Complexifying the zero endomorphism on `L₀` yields `0` on `E`. -/
@[simp] theorem complexExtend_zero : complexExtend hL₀ 0 = 0 :=
  (eq_complexExtend_of_apply_coe hL₀ fun _ ↦ rfl).symm

/-- Complexifying the identity endomorphism on `L₀` yields `LinearMap.id` on `E`. -/
@[simp] theorem complexExtend_id : complexExtend hL₀ LinearMap.id = LinearMap.id :=
  (eq_complexExtend_of_apply_coe hL₀ fun _ ↦ rfl).symm

/-- Complexification `complexExtend hL₀` is additive on real endomorphisms of `L₀`. -/
@[simp] theorem complexExtend_add (S T : L₀ →ₗ[ℝ] L₀) :
    complexExtend hL₀ (S + T) = complexExtend hL₀ S + complexExtend hL₀ T :=
  (eq_complexExtend_of_apply_coe hL₀ fun x ↦ by
    simp only [LinearMap.add_apply, Submodule.coe_add, complexExtend_apply_coe]).symm

/-- Complexification `complexExtend hL₀` is `ℝ`-linear with respect to scalar multiplication. -/
@[simp] theorem complexExtend_smul (r : ℝ) (T : L₀ →ₗ[ℝ] L₀) :
    complexExtend hL₀ (r • T) = r • complexExtend hL₀ T :=
  (eq_complexExtend_of_apply_coe hL₀ fun x ↦ by
    simp only [LinearMap.smul_apply, Submodule.coe_smul, complexExtend_apply_coe]).symm

/-- Complexification `complexExtend hL₀` preserves composition of real endomorphisms of `L₀`. -/
@[simp] theorem complexExtend_comp (S T : L₀ →ₗ[ℝ] L₀) :
    complexExtend hL₀ (S ∘ₗ T) = complexExtend hL₀ S ∘ₗ complexExtend hL₀ T :=
  (eq_complexExtend_of_apply_coe hL₀ fun x ↦ by
    simp only [LinearMap.comp_apply, complexExtend_apply_coe]).symm

/-- Complexification `complexExtend hL₀` is injective on `L₀ →ₗ[ℝ] L₀`. -/
theorem complexExtend_injective : Function.Injective (complexExtend hL₀) := by
  intro S T hST
  ext x
  have hx := LinearMap.congr_fun hST (x : E)
  rw [complexExtend_apply_coe, complexExtend_apply_coe] at hx
  exact hx

/-- Canonical unital `ℝ`-algebra homomorphism `Module.End ℝ L₀ →ₐ[ℝ] Module.End ℂ E` given by
complexification along `L₀`. -/
noncomputable def complexExtendAlgHom : Module.End ℝ L₀ →ₐ[ℝ] Module.End ℂ E where
  toFun := complexExtend hL₀
  map_one' := complexExtend_id hL₀
  map_mul' := complexExtend_comp hL₀
  map_zero' := complexExtend_zero hL₀
  map_add' := complexExtend_add hL₀
  commutes' r := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, complexExtend_smul,
      Module.End.one_eq_id, complexExtend_id, Module.End.one_eq_id]

/-- Pointwise evaluation of `complexExtendAlgHom hL₀ T` agrees with `complexExtend hL₀ T`. -/
@[simp] theorem complexExtendAlgHom_apply (T : Module.End ℝ L₀) :
    complexExtendAlgHom hL₀ T = complexExtend hL₀ T := by
  rfl

/-- Pointwise commutation of `complexExtend hL₀ T` with `conjugation hL₀`. -/
theorem complexExtend_conjugation_apply (T : L₀ →ₗ[ℝ] L₀) (v : E) :
    complexExtend hL₀ T (conjugation hL₀ v) = conjugation hL₀ (complexExtend hL₀ T v) :=
  (mapsTo_iff_commute_conjugation hL₀).mp
    (fun x hx ↦ (complexExtend_apply_mem hL₀ T hx).symm ▸ (T ⟨x, hx⟩).2) v

/-- Operator commutation `T_ℂ ∘ σ_{L₀} = σ_{L₀} ∘ T_ℂ`. -/
theorem complexExtend_comp_conjugation (T : L₀ →ₗ[ℝ] L₀) :
    (complexExtend hL₀ T).comp (conjugation hL₀) = (conjugation hL₀).comp (complexExtend hL₀ T) :=
  LinearMap.ext (complexExtend_conjugation_apply hL₀ T)

/-- `complexExtend hL₀ T` is fixed by operator conjugation `conjEnd hL₀`. -/
@[simp] theorem conjEnd_complexExtend (T : L₀ →ₗ[ℝ] L₀) :
    conjEnd hL₀ (complexExtend hL₀ T) = complexExtend hL₀ T :=
  (mapsTo_iff_conjEnd_eq_self hL₀).mp fun x hx ↦
    (complexExtend_apply_mem hL₀ T hx).symm ▸ (T ⟨x, hx⟩).2

/-- Factorization `(id - i • T_ℂ) ∘ (id + i • T_ℂ) = (id + T²)_ℂ`. -/
theorem id_sub_I_smul_comp_id_add_I_smul_complexExtend (T : L₀ →ₗ[ℝ] L₀) :
    (LinearMap.id - Complex.I • complexExtend hL₀ T) ∘ₗ
        (LinearMap.id + Complex.I • complexExtend hL₀ T) =
      complexExtend hL₀ (LinearMap.id + T ∘ₗ T) := by
  rw [complexExtend_add, complexExtend_id, complexExtend_comp]
  ext v
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, map_add, map_smul, smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

/-- Commuting factorization `(id + i • T_ℂ) ∘ (id - i • T_ℂ) = (id + T²)_ℂ`. -/
theorem id_add_I_smul_comp_id_sub_I_smul_complexExtend (T : L₀ →ₗ[ℝ] L₀) :
    (LinearMap.id + Complex.I • complexExtend hL₀ T) ∘ₗ
        (LinearMap.id - Complex.I • complexExtend hL₀ T) =
      complexExtend hL₀ (LinearMap.id + T ∘ₗ T) := by
  rw [complexExtend_add, complexExtend_id, complexExtend_comp]
  ext v
  simp only [LinearMap.add_apply, LinearMap.id_apply, LinearMap.comp_apply, LinearMap.sub_apply,
    LinearMap.smul_apply, map_sub, map_smul, smul_add, smul_smul, Complex.I_mul_I, neg_one_smul]
  abel

/-- Canonical `ℂ`-linear automorphism `E ≃ₗ[ℂ] E` extending `g : L₀ ≃ₗ[ℝ] L₀`. -/
noncomputable def complexExtendEquiv (g : L₀ ≃ₗ[ℝ] L₀) : E ≃ₗ[ℂ] E :=
  LinearEquiv.ofLinearMap (complexExtend hL₀ g.toLinearMap) (complexExtend hL₀ g.symm.toLinearMap)
    (by rw [← complexExtend_comp, LinearEquiv.comp_symm, complexExtend_id])
    (by rw [← complexExtend_comp, LinearEquiv.symm_comp, complexExtend_id])

/-- Pointwise evaluation of `complexExtendEquiv hL₀ g` agrees with
`complexExtend hL₀ g.toLinearMap`. -/
@[simp, grind =] theorem complexExtendEquiv_apply (g : L₀ ≃ₗ[ℝ] L₀) (v : E) :
    complexExtendEquiv hL₀ g v = complexExtend hL₀ g.toLinearMap v := by
  rfl

/-- Pointwise evaluation of `(complexExtendEquiv hL₀ g).symm` agrees with
`complexExtend hL₀ g.symm.toLinearMap`. -/
@[simp, grind =] theorem complexExtendEquiv_symm_apply (g : L₀ ≃ₗ[ℝ] L₀) (v : E) :
    (complexExtendEquiv hL₀ g).symm v = complexExtend hL₀ g.symm.toLinearMap v := by
  rfl

end ComplexExtend
end IsMaximalTotallyReal

/-! ### 2. Bundled `TotallyRealGrassmannian` and Homogeneous Stabilizer Presentation -/

/-- The *totally real Grassmannian* of a module `E` equipped with an `R`-linear endomorphism `J`,
defined as the subtype of `J`-maximal totally real `R`-submodules `L ≤ E`. -/
@[expose] def TotallyRealGrassmannian {R E : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
    (J : E →ₗ[R] E) : Type _ := {L : Submodule R E // TauCeti.IsMaximalTotallyReal J L}

namespace TotallyRealGrassmannian

section Semiring
variable {R E F G : Type*} [Semiring R] [AddCommMonoid E] [Module R E]
  [AddCommMonoid F] [Module R F] [AddCommMonoid G] [Module R G]
  {J : E →ₗ[R] E} {K : F →ₗ[R] F} {M : G →ₗ[R] G}

/-- Canonical coercion from `TotallyRealGrassmannian J` to `Submodule R E`. -/
instance instCoeOutSubmodule (J : E →ₗ[R] E) :
    CoeOut (TotallyRealGrassmannian J) (Submodule R E) where coe L := L.1

/-- `SetLike` structure on `TotallyRealGrassmannian J` identifying points with subsets of `E`. -/
instance instSetLike (J : E →ₗ[R] E) : SetLike (TotallyRealGrassmannian J) E where
  coe L := (L.1 : Set E)
  coe_injective _ _ h := Subtype.ext (SetLike.coe_injective h)

/-- Coercing a bundled point `⟨L, hL⟩ : TotallyRealGrassmannian J` to `Submodule R E` returns
`L`. -/
@[simp] lemma coe_mk (L : Submodule R E) (hL : TauCeti.IsMaximalTotallyReal J L) :
    ((⟨L, hL⟩ : TotallyRealGrassmannian J) : Submodule R E) = L :=
  rfl

/-- Membership in the coerced submodule `(L : Submodule R E)` coincides with `SetLike` membership
in `L`. -/
@[simp, grind =] lemma mem_coe {L : TotallyRealGrassmannian J} {x : E} :
    x ∈ (L : Submodule R E) ↔ x ∈ L :=
  Iff.rfl

/-- Two points of `TotallyRealGrassmannian J` are equal if their underlying submodules coincide. -/
@[ext] theorem ext {L₁ L₂ : TotallyRealGrassmannian J}
    (h : (L₁ : Submodule R E) = (L₂ : Submodule R E)) : L₁ = L₂ :=
  Subtype.ext h

/-- Every point of `TotallyRealGrassmannian J` is `J`-maximal totally real. -/
theorem isMaximalTotallyReal (L : TotallyRealGrassmannian J) :
    TauCeti.IsMaximalTotallyReal J (L : Submodule R E) :=
  L.2

/-- Every point of `TotallyRealGrassmannian J` is `J`-totally real. -/
theorem isTotallyReal (L : TotallyRealGrassmannian J) :
    TauCeti.IsTotallyReal J (L : Submodule R E) :=
  L.2.isTotallyReal

private lemma symm_intertwine (e : E ≃ₗ[R] F) (he : K ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ J) :
    J ∘ₗ e.symm.toLinearMap = e.symm.toLinearMap ∘ₗ K := by
  ext y
  apply e.injective
  simpa using (LinearMap.congr_fun he (e.symm y)).symm

/-- Functorial equivalence `TotallyRealGrassmannian J ≃ TotallyRealGrassmannian K` induced by an
`R`-linear equivalence `e : E ≃ₗ[R] F` intertwining `J` and `K` (`K ∘ e = e ∘ J`). -/
def congrEquiv (e : E ≃ₗ[R] F) (he : K ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ J) :
    TotallyRealGrassmannian J ≃ TotallyRealGrassmannian K where
  toFun L := ⟨(L : Submodule R E).map e.toLinearMap, (e.isMaximalTotallyReal_map_iff he).mpr L.2⟩
  invFun L := ⟨(L : Submodule R F).map e.symm.toLinearMap,
    (e.symm.isMaximalTotallyReal_map_iff (symm_intertwine e he)).mpr L.2⟩
  left_inv L := ext <| by
    rw [coe_mk, coe_mk, ← Submodule.map_comp, LinearEquiv.symm_comp, Submodule.map_id]
  right_inv L := ext <| by
    rw [coe_mk, coe_mk, ← Submodule.map_comp, LinearEquiv.comp_symm, Submodule.map_id]

/-- Underlying submodule of `congrEquiv e he L` is `(L : Submodule R E).map e.toLinearMap`. -/
@[simp, grind =] lemma coe_congrEquiv (e : E ≃ₗ[R] F)
    (he : K ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ J) (L : TotallyRealGrassmannian J) :
    (congrEquiv e he L : Submodule R F) = (L : Submodule R E).map e.toLinearMap := by
  rfl

/-- Underlying submodule of `(congrEquiv e he).symm L` is
`(L : Submodule R F).map e.symm.toLinearMap`. -/
@[simp, grind =] lemma coe_congrEquiv_symm (e : E ≃ₗ[R] F)
    (he : K ∘ₗ e.toLinearMap = e.toLinearMap ∘ₗ J) (L : TotallyRealGrassmannian K) :
    ((congrEquiv e he).symm L : Submodule R E) = (L : Submodule R F).map e.symm.toLinearMap := by
  rfl

/-- `congrEquiv` on `LinearEquiv.refl R E` is `Equiv.refl`. -/
@[simp] theorem congrEquiv_refl
    (he : J ∘ₗ (LinearEquiv.refl R E).toLinearMap = (LinearEquiv.refl R E).toLinearMap ∘ₗ J) :
    congrEquiv (LinearEquiv.refl R E) he = Equiv.refl (TotallyRealGrassmannian J) :=
  Equiv.ext fun L ↦ ext <| by rw [coe_congrEquiv]; exact Submodule.map_id (L : Submodule R E)

/-- Functoriality of `congrEquiv` under composition `LinearEquiv.trans`. -/
theorem congrEquiv_trans (e₁ : E ≃ₗ[R] F) (e₂ : F ≃ₗ[R] G)
    (he₁ : K ∘ₗ e₁.toLinearMap = e₁.toLinearMap ∘ₗ J)
    (he₂ : M ∘ₗ e₂.toLinearMap = e₂.toLinearMap ∘ₗ K) :
    (congrEquiv e₁ he₁).trans (congrEquiv e₂ he₂) =
      congrEquiv (e₁.trans e₂) (by
        rw [LinearEquiv.coe_trans, ← LinearMap.comp_assoc, he₂, LinearMap.comp_assoc, he₁,
          ← LinearMap.comp_assoc]) :=
  Equiv.ext fun L ↦ ext <| by
    simp only [Equiv.trans_apply, coe_congrEquiv]
    exact (Submodule.map_comp e₁.toLinearMap e₂.toLinearMap (L : Submodule R E)).symm

end Semiring

section Complex
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]

/-- Left action of `E ≃ₗ[ℂ] E` on the complex totally real Grassmannian by `A • L = A(L)`. -/
instance instSMulComplexLinearEquiv : SMul (E ≃ₗ[ℂ] E)
    (TotallyRealGrassmannian ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)) where
  smul A L := ⟨(L : Submodule ℝ E).map ((A : E →ₗ[ℂ] E).restrictScalars ℝ),
    L.isMaximalTotallyReal.map_linearEquiv A⟩

/-- Underlying real submodule of `A • L` is the image of `(L : Submodule ℝ E)` under `A`. -/
@[simp, grind =] lemma coe_smul (A : E ≃ₗ[ℂ] E)
    (L : TotallyRealGrassmannian ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)) :
    ((A • L : TotallyRealGrassmannian ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)) :
      Submodule ℝ E) = (L : Submodule ℝ E).map ((A : E →ₗ[ℂ] E).restrictScalars ℝ) :=
  rfl

/-- Left `MulAction` of `E ≃ₗ[ℂ] E` on the complex totally real Grassmannian. -/
instance instMulActionComplexLinearEquiv : MulAction (E ≃ₗ[ℂ] E)
    (TotallyRealGrassmannian ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)) where
  one_smul _ := ext (Submodule.map_id _)
  mul_smul _ _ _ := ext <| by simp only [coe_smul, ← Submodule.map_comp]; rfl

section Stabilizer
variable (L₀ : TotallyRealGrassmannian ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ))

private lemma mem_of_stabilizer {A : E ≃ₗ[ℂ] E} (hA : A ∈ MulAction.stabilizer (E ≃ₗ[ℂ] E) L₀) :
    ∀ x ∈ (L₀ : Submodule ℝ E), ((A : E →ₗ[ℂ] E).restrictScalars ℝ) x ∈ (L₀ : Submodule ℝ E) :=
  fun _ hx ↦ congrArg (fun M : TotallyRealGrassmannian _ ↦ (M : Submodule ℝ E)) hA ▸
    Submodule.mem_map_of_mem hx

/-- Pointwise conjugation-commutation characterization of the stabilizer: in arbitrary dimension,
`A ∈ Stab(L₀)` iff `A` commutes with `σ_{L₀}`. -/
theorem mem_stabilizer_iff_commute_conjugation_apply (A : E ≃ₗ[ℂ] E) :
    A ∈ MulAction.stabilizer (E ≃ₗ[ℂ] E) L₀ ↔
      ∀ v : E, A (IsMaximalTotallyReal.conjugation L₀.isMaximalTotallyReal v) =
        IsMaximalTotallyReal.conjugation L₀.isMaximalTotallyReal (A v) := by
  refine ⟨fun hA ↦ (IsMaximalTotallyReal.mapsTo_iff_commute_conjugation
    L₀.isMaximalTotallyReal).mp (mem_of_stabilizer L₀ hA), fun hcomm ↦ ?_⟩
  have hA := (IsMaximalTotallyReal.mapsTo_iff_commute_conjugation
    L₀.isMaximalTotallyReal).mpr hcomm
  have hAsymm : ∀ y ∈ (L₀ : Submodule ℝ E), A.symm y ∈ (L₀ : Submodule ℝ E) :=
    (IsMaximalTotallyReal.mapsTo_iff_commute_conjugation
      L₀.isMaximalTotallyReal).mpr fun v ↦ A.injective <| by
        simpa only [LinearEquiv.coe_toLinearMap, A.apply_symm_apply] using (hcomm (A.symm v)).symm
  rw [MulAction.mem_stabilizer_iff]
  refine ext (le_antisymm (by rintro _ ⟨x, hx, rfl⟩; exact hA x hx)
    fun y hy ↦ ⟨A.symm y, hAsymm y hy, A.apply_symm_apply y⟩)

/-- Operator conjugation-commutation characterization of the stabilizer: `A ∈ Stab(L₀)` iff
`A ∘ σ_{L₀} = σ_{L₀} ∘ A`. -/
theorem mem_stabilizer_iff_commute_conjugation (A : E ≃ₗ[ℂ] E) :
    A ∈ MulAction.stabilizer (E ≃ₗ[ℂ] E) L₀ ↔
      A.toLinearMap.comp (IsMaximalTotallyReal.conjugation L₀.isMaximalTotallyReal) =
        (IsMaximalTotallyReal.conjugation L₀.isMaximalTotallyReal).comp A.toLinearMap := by
  rw [mem_stabilizer_iff_commute_conjugation_apply, LinearMap.ext_iff]
  rfl

/-- `conjEnd` fixed-point characterization of the stabilizer: `A ∈ Stab(L₀)` iff
`IsMaximalTotallyReal.conjEnd L₀.isMaximalTotallyReal A.toLinearMap = A.toLinearMap`. -/
theorem mem_stabilizer_iff_conjEnd_eq_self (A : E ≃ₗ[ℂ] E) :
    A ∈ MulAction.stabilizer (E ≃ₗ[ℂ] E) L₀ ↔
      IsMaximalTotallyReal.conjEnd L₀.isMaximalTotallyReal A.toLinearMap = A.toLinearMap :=
  (mem_stabilizer_iff_commute_conjugation_apply L₀ A).trans
    (((IsMaximalTotallyReal.mapsTo_iff_commute_conjugation L₀.isMaximalTotallyReal
      (f := A.toLinearMap)).symm).trans
      (IsMaximalTotallyReal.mapsTo_iff_conjEnd_eq_self L₀.isMaximalTotallyReal))

/-- `conjAut` fixed-point characterization of the stabilizer: `A ∈ Stab(L₀)` iff
`IsMaximalTotallyReal.conjAut L₀.isMaximalTotallyReal A = A`. -/
theorem mem_stabilizer_iff_conjAut_eq_self (A : E ≃ₗ[ℂ] E) :
    A ∈ MulAction.stabilizer (E ≃ₗ[ℂ] E) L₀ ↔
      IsMaximalTotallyReal.conjAut L₀.isMaximalTotallyReal A = A := by
  rw [mem_stabilizer_iff_conjEnd_eq_self]
  refine ⟨fun h ↦ LinearEquiv.ext fun v ↦ ?_,
    fun h ↦ by rw [← IsMaximalTotallyReal.toLinearMap_conjAut L₀.isMaximalTotallyReal, h]⟩
  rw [← LinearEquiv.coe_toLinearMap,
    IsMaximalTotallyReal.toLinearMap_conjAut L₀.isMaximalTotallyReal, h]
  rfl

/-- Canonical group isomorphism between the stabilizer of `L₀` in `E ≃ₗ[ℂ] E` and the real general
linear group `(L₀ : Submodule ℝ E) ≃ₗ[ℝ] (L₀ : Submodule ℝ E)` in arbitrary dimension. -/
noncomputable def stabilizerMulEquiv :
    MulAction.stabilizer (E ≃ₗ[ℂ] E) L₀ ≃* ((L₀ : Submodule ℝ E) ≃ₗ[ℝ] (L₀ : Submodule ℝ E)) where
  toFun A := LinearEquiv.ofLinearMap
    (((A.1 : E →ₗ[ℂ] E).restrictScalars ℝ).restrict (mem_of_stabilizer L₀ A.2))
    (((A.1.symm : E →ₗ[ℂ] E).restrictScalars ℝ).restrict
      (mem_of_stabilizer L₀ (Subgroup.inv_mem _ A.2)))
    (LinearMap.ext fun x ↦ Subtype.ext (A.1.apply_symm_apply x))
    (LinearMap.ext fun x ↦ Subtype.ext (A.1.symm_apply_apply x))
  invFun g := ⟨IsMaximalTotallyReal.complexExtendEquiv L₀.isMaximalTotallyReal g, by
    rw [MulAction.mem_stabilizer_iff]
    refine ext (le_antisymm ?_ fun y hy ↦ ⟨g.symm ⟨y, hy⟩, (g.symm ⟨y, hy⟩).2, ?_⟩)
    · rintro _ ⟨x, hx, rfl⟩
      exact (IsMaximalTotallyReal.complexExtend_apply_mem
        L₀.isMaximalTotallyReal g.toLinearMap hx).symm ▸ (g ⟨x, hx⟩).2
    · exact (IsMaximalTotallyReal.complexExtend_apply_coe
        L₀.isMaximalTotallyReal g.toLinearMap (g.symm ⟨y, hy⟩)).trans
        (congrArg Subtype.val (g.apply_symm_apply ⟨y, hy⟩))⟩
  left_inv _ := by
    ext v
    exact DFunLike.congr_fun
      (IsMaximalTotallyReal.eq_complexExtend_of_apply_coe
        L₀.isMaximalTotallyReal fun _ ↦ rfl).symm v
  right_inv g := by
    ext x
    exact IsMaximalTotallyReal.complexExtend_apply_coe L₀.isMaximalTotallyReal g.toLinearMap x
  map_mul' _ _ := by ext x; rfl

/-- Coerced evaluation of `stabilizerMulEquiv L₀ A` on `x : L₀` agrees with `A x`. -/
@[simp, grind =] theorem stabilizerMulEquiv_apply (A : MulAction.stabilizer (E ≃ₗ[ℂ] E) L₀)
    (x : (L₀ : Submodule ℝ E)) :
    (stabilizerMulEquiv L₀ A x : E) = (A : E ≃ₗ[ℂ] E) x := by
  rfl

/-- Applying `(stabilizerMulEquiv L₀).symm g` to `v : E` agrees with
`PaperLib.IsMaximalTotallyReal.complexExtend L₀.isMaximalTotallyReal g.toLinearMap v`. -/
@[simp, grind =] theorem stabilizerMulEquiv_symm_apply
    (g : (L₀ : Submodule ℝ E) ≃ₗ[ℝ] (L₀ : Submodule ℝ E)) (v : E) :
    (((stabilizerMulEquiv L₀).symm g : MulAction.stabilizer (E ≃ₗ[ℂ] E) L₀) : E ≃ₗ[ℂ] E) v =
      IsMaximalTotallyReal.complexExtend L₀.isMaximalTotallyReal g.toLinearMap v :=
  IsMaximalTotallyReal.complexExtendEquiv_apply L₀.isMaximalTotallyReal g v

end Stabilizer

/-- The complex totally real Grassmannian is always nonempty. -/
instance instNonemptyComplex :
    Nonempty (TotallyRealGrassmannian ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)) :=
  ⟨⟨_, PaperLib.Module.Basis.isMaximalTotallyReal_span_real
    (_root_.Module.Basis.ofVectorSpace ℂ E)⟩⟩

/-- For any nontrivial complex module `E`, the totally real Grassmannian is nontrivial, witnessed
by any `L₀` and its `i`-translate `i • L₀`. -/
instance instNontrivialComplex [Nontrivial E] :
    Nontrivial (TotallyRealGrassmannian ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)) := by
  obtain ⟨L₀⟩ := instNonemptyComplex (E := E)
  refine ⟨⟨L₀, LinearEquiv.smulOfNeZero ℂ E Complex.I Complex.I_ne_zero • L₀, fun h ↦ ?_⟩⟩
  have hmap : (L₀ : Submodule ℝ E).map ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) =
      (L₀ : Submodule ℝ E) := by
    have hval := congrArg (fun M : TotallyRealGrassmannian _ ↦ (M : Submodule ℝ E)) h.symm
    rwa [coe_smul, show
      ((LinearEquiv.smulOfNeZero ℂ E Complex.I Complex.I_ne_zero : E →ₗ[ℂ] E).restrictScalars ℝ) =
        (LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ by ext x; simp] at hval
  have hbot : (L₀ : Submodule ℝ E) = ⊥ := by simpa [hmap] using L₀.isMaximalTotallyReal.inf_eq_bot
  exact (bot_ne_top : (⊥ : Submodule ℝ E) ≠ ⊤)
    (by simpa [hbot, hmap] using L₀.isMaximalTotallyReal.sup_eq_top)

/-- In arbitrary dimension over `ℂ`, `E ≃ₗ[ℂ] E` acts pretransitively on the totally real
Grassmannian. -/
instance instIsPretransitiveComplex : MulAction.IsPretransitive (E ≃ₗ[ℂ] E)
    (TotallyRealGrassmannian ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)) where
  exists_smul_eq L₀ L₁ :=
    let ⟨A, hA⟩ := L₀.isMaximalTotallyReal.exists_linearEquiv_map_eq L₁.isMaximalTotallyReal
    ⟨A, ext hA⟩

variable (L₀ : TotallyRealGrassmannian ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ))

/-- Canonical `(E ≃ₗ[ℂ] E)`-equivariant bijection identifying `(E ≃ₗ[ℂ] E) ⧸ Stab(L₀)` with the
totally real Grassmannian in arbitrary dimension via `A Stab(L₀) ↦ A • L₀`. -/
noncomputable def quotientStabilizerEquiv :
    (E ≃ₗ[ℂ] E) ⧸ MulAction.stabilizer (E ≃ₗ[ℂ] E) L₀ ≃
      TotallyRealGrassmannian ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) :=
  (MulAction.orbitEquivQuotientStabilizer (E ≃ₗ[ℂ] E) L₀).symm.trans
    ((Set.equivOfEq (MulAction.orbit_eq_univ (E ≃ₗ[ℂ] E) L₀)).trans (Equiv.Set.univ _))

/-- Evaluating `quotientStabilizerEquiv L₀` on a coset `QuotientGroup.mk A` returns `A • L₀`. -/
@[simp, grind =] theorem quotientStabilizerEquiv_mk (A : E ≃ₗ[ℂ] E) :
    quotientStabilizerEquiv L₀ (QuotientGroup.mk A) = A • L₀ := by
  rfl

/-- Left `(E ≃ₗ[ℂ] E)`-equivariance of `quotientStabilizerEquiv L₀`. -/
theorem quotientStabilizerEquiv_smul (A : E ≃ₗ[ℂ] E)
    (q : (E ≃ₗ[ℂ] E) ⧸ MulAction.stabilizer (E ≃ₗ[ℂ] E) L₀) :
    quotientStabilizerEquiv L₀ (A • q) = A • quotientStabilizerEquiv L₀ q :=
  Quotient.inductionOn' q fun B ↦ mul_smul A B L₀

end Complex
end TotallyRealGrassmannian

/-! ### 3. Graphical Cayley--Souriau Transform and Maslov Phase -/

namespace IsMaximalTotallyReal

section MaximalGraphChart
variable {R E : Type*} [Ring R] [AddCommGroup E] [Module R E] {J : E →ₗ[R] E} {L₀ : Submodule R E}
  (hL₀ : TauCeti.IsMaximalTotallyReal J L₀) (hJ : J ∘ₗ J = -LinearMap.id)
include hL₀ hJ

/-- Graphical Cayley chart bijection between endomorphisms `T : Module.End R L₀` with `id + T ∘ T`
bijective and `J`-maximal totally real submodules complementary to `L₀.map J`. -/
noncomputable def graphMaximalEquiv :
    {T : Module.End R L₀ // Function.Bijective (LinearMap.id + T ∘ₗ T : Module.End R L₀)} ≃
      {W : Submodule R E // TauCeti.IsMaximalTotallyReal J W ∧ IsCompl W (L₀.map J)} where
  toFun T := ⟨PaperLib.Submodule.graphSubmodule J L₀ T.1,
    (isMaximalTotallyReal_graphSubmodule_iff hL₀ hJ T.1).mpr T.2,
    isCompl_graphSubmodule_map hL₀ T.1⟩
  invFun W := ⟨graphSlope hL₀ W.2.2,
    (isMaximalTotallyReal_graphSubmodule_iff hL₀ hJ (graphSlope hL₀ W.2.2)).mp
      ((graphSubmodule_graphSlope hL₀ hJ W.2.2).symm ▸ W.2.1)⟩
  left_inv T := Subtype.ext (graphSlope_graphSubmodule hL₀ hJ T.1)
  right_inv W := Subtype.ext (graphSubmodule_graphSlope hL₀ hJ W.2.2)

/-- Coercing `graphMaximalEquiv hL₀ hJ T` to a submodule yields
`PaperLib.Submodule.graphSubmodule J L₀ T.1`. -/
@[simp, grind =] theorem coe_graphMaximalEquiv_apply
    (T : {T : Module.End R L₀ // Function.Bijective (LinearMap.id + T ∘ₗ T : Module.End R L₀)}) :
    (graphMaximalEquiv hL₀ hJ T : Submodule R E) = PaperLib.Submodule.graphSubmodule J L₀ T.1 := by
  rfl

/-- Coercing `(graphMaximalEquiv hL₀ hJ).symm W` to an endomorphism yields
`graphSlope hL₀ W.2.2`. -/
@[simp, grind =] theorem coe_graphMaximalEquiv_symm_apply
    (W : {W : Submodule R E // TauCeti.IsMaximalTotallyReal J W ∧ IsCompl W (L₀.map J)}) :
    ((graphMaximalEquiv hL₀ hJ).symm W : Module.End R L₀) = graphSlope hL₀ W.2.2 := by
  rfl

end MaximalGraphChart

section ComplexCayley
variable {E : Type*} [AddCommGroup E] [Module ℝ E] [Module ℂ E] [IsScalarTower ℝ ℂ E]
  {L₀ : Submodule ℝ E}
  (hL₀ : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
include hL₀

private noncomputable def linearEquivOfFactor {f g : E →ₗ[ℂ] E} {S : L₀ ≃ₗ[ℝ] L₀}
    (hfg : g ∘ₗ f = complexExtendEquiv hL₀ S) (hgf : f ∘ₗ g = complexExtendEquiv hL₀ S) :
    E ≃ₗ[ℂ] E :=
  let e := complexExtendEquiv hL₀ S
  have hL : (e.symm.toLinearMap ∘ₗ g) ∘ₗ f = LinearMap.id := by
    rw [LinearMap.comp_assoc, hfg, LinearEquiv.symm_comp]
  have hR : f ∘ₗ (g ∘ₗ e.symm.toLinearMap) = LinearMap.id := by
    rw [← LinearMap.comp_assoc, hgf, LinearEquiv.comp_symm]
  have hΦ : e.symm.toLinearMap ∘ₗ g = g ∘ₗ e.symm.toLinearMap := by
    rw [← LinearMap.comp_id (e.symm.toLinearMap ∘ₗ g), ← hR, ← LinearMap.comp_assoc, hL,
      LinearMap.id_comp]
  LinearEquiv.ofLinearMap f (e.symm.toLinearMap ∘ₗ g) (hΦ ▸ hR) hL

/-- On `x ∈ L₀`, `(id_E + i • T_ℂ)(x) = x + i • T(x)`. -/
theorem id_add_I_smul_complexExtend_apply_coe (T : Module.End ℝ L₀) (x : L₀) :
    (LinearMap.id + Complex.I • complexExtend hL₀ T : E →ₗ[ℂ] E) (x : E) =
      PaperLib.Submodule.graphIncl ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ T x := by
  simp [complexExtend_apply_coe hL₀ T x]

/-- `id_E + i • T_ℂ` maps `L₀` onto `PaperLib.Submodule.graphSubmodule _ L₀ T`. -/
theorem map_id_add_I_smul_complexExtend (T : Module.End ℝ L₀) :
    L₀.map ((LinearMap.id + Complex.I • complexExtend hL₀ T : E →ₗ[ℂ] E).restrictScalars ℝ) =
      PaperLib.Submodule.graphSubmodule
        ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ T := by
  ext v
  simp only [Submodule.mem_map, LinearMap.restrictScalars_apply, LinearMap.add_apply,
    LinearMap.id_apply, LinearMap.smul_apply, PaperLib.Submodule.mem_graphSubmodule,
    LinearMap.lsmul_apply]
  exact ⟨fun ⟨x, hx, hxv⟩ ↦ ⟨⟨x, hx⟩, by rw [← hxv, complexExtend_apply_mem hL₀ T hx]⟩,
    fun ⟨x, hxv⟩ ↦ ⟨x, x.2, by rw [← hxv, complexExtend_apply_coe hL₀ T x]⟩⟩

/-- When `id_{L₀} + T²` is bijective, `id_E + i • T_ℂ` is a `ℂ`-linear automorphism of `E`. -/
noncomputable def cayleyEquiv (T : Module.End ℝ L₀)
    (hT : Function.Bijective (LinearMap.id + T ∘ₗ T : Module.End ℝ L₀)) : E ≃ₗ[ℂ] E :=
  linearEquivOfFactor hL₀ (S := LinearEquiv.ofBijective (LinearMap.id + T ∘ₗ T) hT)
    (id_sub_I_smul_comp_id_add_I_smul_complexExtend hL₀ T)
    (id_add_I_smul_comp_id_sub_I_smul_complexExtend hL₀ T)

/-- When `id_{L₀} + T²` is bijective, `id_E - i • T_ℂ` is a `ℂ`-linear automorphism of `E`. -/
noncomputable def cayleySubEquiv (T : Module.End ℝ L₀)
    (hT : Function.Bijective (LinearMap.id + T ∘ₗ T : Module.End ℝ L₀)) : E ≃ₗ[ℂ] E :=
  linearEquivOfFactor hL₀ (S := LinearEquiv.ofBijective (LinearMap.id + T ∘ₗ T) hT)
    (id_add_I_smul_comp_id_sub_I_smul_complexExtend hL₀ T)
    (id_sub_I_smul_comp_id_add_I_smul_complexExtend hL₀ T)

section CayleyApply
variable (T : Module.End ℝ L₀) (hT : Function.Bijective (LinearMap.id + T ∘ₗ T : Module.End ℝ L₀))

/-- Underlying `ℂ`-linear endomorphism of `cayleyEquiv hL₀ T hT` is
`LinearMap.id + Complex.I • complexExtend hL₀ T`. -/
@[simp] theorem coe_cayleyEquiv :
    (cayleyEquiv hL₀ T hT : E →ₗ[ℂ] E) = LinearMap.id + Complex.I • complexExtend hL₀ T := by
  rfl

/-- Pointwise evaluation of `cayleyEquiv hL₀ T hT` is `v + Complex.I • complexExtend hL₀ T v`. -/
@[simp, grind =] theorem cayleyEquiv_apply (v : E) :
    cayleyEquiv hL₀ T hT v = v + Complex.I • complexExtend hL₀ T v := by
  rw [← LinearEquiv.coe_coe, coe_cayleyEquiv]; rfl

/-- Underlying `ℂ`-linear endomorphism of `cayleySubEquiv hL₀ T hT` is
`LinearMap.id - Complex.I • complexExtend hL₀ T`. -/
@[simp] theorem coe_cayleySubEquiv :
    (cayleySubEquiv hL₀ T hT : E →ₗ[ℂ] E) = LinearMap.id - Complex.I • complexExtend hL₀ T := by
  rfl

/-- Pointwise evaluation of `cayleySubEquiv hL₀ T hT` is
`v - Complex.I • complexExtend hL₀ T v`. -/
@[simp, grind =] theorem cayleySubEquiv_apply (v : E) :
    cayleySubEquiv hL₀ T hT v = v - Complex.I • complexExtend hL₀ T v := by
  rw [← LinearEquiv.coe_coe, coe_cayleySubEquiv]; rfl

end CayleyApply

/-- Bijectivity of `id_E + i • complexExtend hL₀ T` whenever `id_{L₀} + T ∘ T` is bijective. -/
theorem bijective_id_add_I_smul_complexExtend (T : Module.End ℝ L₀)
    (hT : Function.Bijective (LinearMap.id + T ∘ₗ T : Module.End ℝ L₀)) :
    Function.Bijective (LinearMap.id + Complex.I • complexExtend hL₀ T : E →ₗ[ℂ] E) :=
  coe_cayleyEquiv hL₀ T hT ▸ (cayleyEquiv hL₀ T hT).bijective

/-- Bijectivity of `id_E - i • complexExtend hL₀ T` whenever `id_{L₀} + T ∘ T` is bijective. -/
theorem bijective_id_sub_I_smul_complexExtend (T : Module.End ℝ L₀)
    (hT : Function.Bijective (LinearMap.id + T ∘ₗ T : Module.End ℝ L₀)) :
    Function.Bijective (LinearMap.id - Complex.I • complexExtend hL₀ T : E →ₗ[ℂ] E) :=
  coe_cayleySubEquiv hL₀ T hT ▸ (cayleySubEquiv hL₀ T hT).bijective

/-- Automorphism equivalence: `id_E ± i • T_ℂ` are both bijective if and only if
`id_{L₀} + T ∘ T` is bijective. -/
theorem bijective_id_add_I_smul_and_sub_iff (T : Module.End ℝ L₀) :
    (Function.Bijective (LinearMap.id + Complex.I • complexExtend hL₀ T : E →ₗ[ℂ] E) ∧
      Function.Bijective (LinearMap.id - Complex.I • complexExtend hL₀ T : E →ₗ[ℂ] E)) ↔
      Function.Bijective (LinearMap.id + T ∘ₗ T : Module.End ℝ L₀) := by
  refine ⟨fun ⟨hadd, hsub⟩ ↦ ?_, fun hT ↦
    ⟨bijective_id_add_I_smul_complexExtend hL₀ T hT,
      bijective_id_sub_I_smul_complexExtend hL₀ T hT⟩⟩
  have hcomp : Function.Bijective (complexExtend hL₀ (LinearMap.id + T ∘ₗ T)) := by
    rw [← id_sub_I_smul_comp_id_add_I_smul_complexExtend hL₀ T]; exact hsub.comp hadd
  let P₀ : TotallyRealGrassmannian ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) := ⟨L₀, hL₀⟩
  let A : E ≃ₗ[ℂ] E := LinearEquiv.ofBijective _ hcomp
  have hA_stab : A ∈ MulAction.stabilizer (E ≃ₗ[ℂ] E) P₀ :=
    (TotallyRealGrassmannian.mem_stabilizer_iff_commute_conjugation P₀ A).mpr
      (complexExtend_comp_conjugation hL₀ (LinearMap.id + T ∘ₗ T))
  let g : L₀ ≃ₗ[ℝ] L₀ := TotallyRealGrassmannian.stabilizerMulEquiv P₀ ⟨A, hA_stab⟩
  have hg : (g : L₀ → L₀) = (LinearMap.id + T ∘ₗ T : Module.End ℝ L₀) := funext fun x ↦
    Subtype.ext <| (TotallyRealGrassmannian.stabilizerMulEquiv_apply P₀ ⟨A, hA_stab⟩ x).trans
      (complexExtend_apply_coe hL₀ (LinearMap.id + T ∘ₗ T) x)
  exact hg ▸ g.bijective

/-- Four-way automorphism equivalence connecting maximal total reality of
`PaperLib.Submodule.graphSubmodule _ L₀ T`, bijectivity of `id + T ∘ T`, invertibility of
`1 + T ^ 2`, and simultaneous bijectivity of `id ± i • T_ℂ`. -/
theorem tfae_isMaximalTotallyReal_graphSubmodule (T : Module.End ℝ L₀) :
    List.TFAE [
      TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
        (PaperLib.Submodule.graphSubmodule
          ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ T),
      Function.Bijective (LinearMap.id + T ∘ₗ T : Module.End ℝ L₀),
      IsUnit (1 + T ^ 2),
      Function.Bijective (LinearMap.id + Complex.I • complexExtend hL₀ T : E →ₗ[ℂ] E) ∧
        Function.Bijective (LinearMap.id - Complex.I • complexExtend hL₀ T : E →ₗ[ℂ] E)] := by
  tfae_have 1 ↔ 2 :=
    isMaximalTotallyReal_graphSubmodule_iff hL₀ (TauCeti.lsmul_I_comp_lsmul_I E) T
  tfae_have 1 ↔ 3 :=
    isMaximalTotallyReal_graphSubmodule_iff_isUnit hL₀ (TauCeti.lsmul_I_comp_lsmul_I E) T
  tfae_have 4 ↔ 2 := bijective_id_add_I_smul_and_sub_iff hL₀ T
  tfae_finish

/-- Operator conjugation sends `id_E + i • T_ℂ` to `id_E - i • T_ℂ`. -/
theorem conjEnd_id_add_I_smul_complexExtend (T : Module.End ℝ L₀) :
    conjEnd hL₀ (LinearMap.id + Complex.I • complexExtend hL₀ T) =
      LinearMap.id - Complex.I • complexExtend hL₀ T := by
  rw [conjEnd_add hL₀, conjEnd_id hL₀, conjEnd_smul hL₀, Complex.conj_I,
    conjEnd_complexExtend, neg_smul, sub_eq_add_neg]

private lemma mutualReflection_congr_right {L₁ L₁' : Submodule ℝ E}
    (h₁ : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁)
    (h₁' : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₁')
    (heq : L₁ = L₁') : mutualReflection hL₀ h₁ = mutualReflection hL₀ h₁' := by
  subst heq; rfl

section CayleySouriau
variable (T : Module.End ℝ L₀) (hT : Function.Bijective (LinearMap.id + T ∘ₗ T : Module.End ℝ L₀))

/-- Automorphism conjugation sends `cayleyEquiv hL₀ T hT` to `cayleySubEquiv hL₀ T hT`. -/
@[simp] theorem conjAut_cayleyEquiv :
    conjAut hL₀ (cayleyEquiv hL₀ T hT) = cayleySubEquiv hL₀ T hT :=
  LinearEquiv.ext fun v ↦ by
    rw [← LinearEquiv.coe_toLinearMap, toLinearMap_conjAut hL₀, coe_cayleyEquiv,
      conjEnd_id_add_I_smul_complexExtend, ← coe_cayleySubEquiv hL₀ T hT]
    rfl

/-- Commutativity of the Cayley factors:
`(id + i • T_ℂ) ∘ (id - i • T_ℂ)⁻¹ = (id - i • T_ℂ)⁻¹ ∘ (id + i • T_ℂ)`. -/
theorem mutualReflection_graphSubmodule_eq_comm :
    (cayleyEquiv hL₀ T hT).toLinearMap ∘ₗ (cayleySubEquiv hL₀ T hT).symm.toLinearMap =
      (cayleySubEquiv hL₀ T hT).symm.toLinearMap ∘ₗ (cayleyEquiv hL₀ T hT).toLinearMap := by
  have hcomm : (cayleySubEquiv hL₀ T hT).toLinearMap ∘ₗ (cayleyEquiv hL₀ T hT).toLinearMap =
      (cayleyEquiv hL₀ T hT).toLinearMap ∘ₗ (cayleySubEquiv hL₀ T hT).toLinearMap := by
    rw [coe_cayleyEquiv, coe_cayleySubEquiv, id_sub_I_smul_comp_id_add_I_smul_complexExtend hL₀ T,
      id_add_I_smul_comp_id_sub_I_smul_complexExtend hL₀ T]
  ext v
  apply (cayleySubEquiv hL₀ T hT).injective
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] using
    LinearMap.congr_fun hcomm ((cayleySubEquiv hL₀ T hT).symm v)

variable (hΓ : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
  (PaperLib.Submodule.graphSubmodule ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ T))

/-- Operator Cayley--Souriau identity: `W(L₀, Γ_{i, L₀}(T)) = (id - i • T_ℂ)⁻¹` followed by
`(id + i • T_ℂ)`. -/
theorem mutualReflection_graphSubmodule :
    mutualReflection hL₀ hΓ = (cayleySubEquiv hL₀ T hT).symm.trans (cayleyEquiv hL₀ T hT) := by
  have hmap : L₀.map (((cayleyEquiv hL₀ T hT : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E).restrictScalars ℝ) =
      PaperLib.Submodule.graphSubmodule
        ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ T := by
    rw [coe_cayleyEquiv]; exact map_id_add_I_smul_complexExtend hL₀ T
  rw [mutualReflection_congr_right hL₀ hΓ (hL₀.map_linearEquiv (cayleyEquiv hL₀ T hT)) hmap.symm,
    mutualReflection_map_self hL₀ (cayleyEquiv hL₀ T hT), conjAut_cayleyEquiv hL₀ T hT]

/-- Linear-map Cayley--Souriau identity:
`W(L₀, Γ_{i, L₀}(T)) = (id + i • T_ℂ) ∘ (id - i • T_ℂ)⁻¹`. -/
theorem toLinearMap_mutualReflection_graphSubmodule :
    (mutualReflection hL₀ hΓ).toLinearMap =
      (cayleyEquiv hL₀ T hT).toLinearMap ∘ₗ (cayleySubEquiv hL₀ T hT).symm.toLinearMap := by
  rw [mutualReflection_graphSubmodule hL₀ T hT hΓ]
  rfl

/-- Commuted `LinearEquiv` Cayley--Souriau identity:
`W(L₀, Γ_{i, L₀}(T)) = (id + i • T_ℂ)` followed by `(id - i • T_ℂ)⁻¹`. -/
theorem mutualReflection_graphSubmodule_comm :
    mutualReflection hL₀ hΓ = (cayleyEquiv hL₀ T hT).trans (cayleySubEquiv hL₀ T hT).symm :=
  LinearEquiv.ext fun v ↦ by
    rw [mutualReflection_graphSubmodule hL₀ T hT hΓ]
    exact LinearMap.congr_fun (mutualReflection_graphSubmodule_eq_comm hL₀ T hT) v

/-- Intrinsic conjugation of a graph:
`σ_{Γ_{i, L₀}(T)} = (id + i • T_ℂ) ∘ (id - i • T_ℂ)⁻¹ ∘ σ_{L₀}`. -/
theorem conjugation_graphSubmodule :
    conjugation hΓ = ((cayleyEquiv hL₀ T hT).toLinearMap ∘ₗ
      (cayleySubEquiv hL₀ T hT).symm.toLinearMap).comp (conjugation hL₀) := by
  ext v
  rw [← toLinearMap_mutualReflection_graphSubmodule hL₀ T hT hΓ]
  simp

/-- Pointwise evaluation of `σ_{Γ_{i, L₀}(T)}` via the operator Cayley transform. -/
theorem conjugation_graphSubmodule_apply (v : E) :
    conjugation hΓ v =
      cayleyEquiv hL₀ T hT ((cayleySubEquiv hL₀ T hT).symm (conjugation hL₀ v)) :=
  LinearMap.congr_fun (conjugation_graphSubmodule hL₀ T hT hΓ) v

end CayleySouriau

section CayleyMaslov
variable (T : Module.End ℝ L₀)
  (hΓ : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ)
    (PaperLib.Submodule.graphSubmodule ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ T))

/-- Cayley Maslov phase formula:
`ρ(L₀, Γ_{i, L₀}(T)) = det_ℂ (id_E + i • T_ℂ) / conj (det_ℂ (id_E + i • T_ℂ))`.
(In infinite dimension, `LinearMap.det` and `maslovPhase` are both totalized to `1`.) -/
theorem maslovPhase_graphSubmodule :
    hL₀.maslovPhase hΓ =
      LinearMap.det (LinearMap.id + Complex.I • complexExtend hL₀ T) /
        (starRingEnd ℂ) (LinearMap.det (LinearMap.id + Complex.I • complexExtend hL₀ T)) := by
  have hT :=
    (isMaximalTotallyReal_graphSubmodule_iff hL₀ (TauCeti.lsmul_I_comp_lsmul_I E) T).mp hΓ
  have hmap : L₀.map (((cayleyEquiv hL₀ T hT : E ≃ₗ[ℂ] E) : E →ₗ[ℂ] E).restrictScalars ℝ) =
      PaperLib.Submodule.graphSubmodule
        ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ T := by
    rw [coe_cayleyEquiv]; exact map_id_add_I_smul_complexExtend hL₀ T
  rw [hL₀.maslovPhase_congr hΓ (hL₀.map_linearEquiv (cayleyEquiv hL₀ T hT)) hmap.symm,
    hL₀.maslovPhase_map, coe_cayleyEquiv]

/-- Determinant-ratio Cayley Maslov phase formula:
`ρ(L₀, Γ_{i, L₀}(T)) = det_ℂ (id_E + i • T_ℂ) / det_ℂ (id_E - i • T_ℂ)`.
(In infinite dimension, both `LinearMap.det` and `maslovPhase` totalize to `1`.) -/
theorem maslovPhase_graphSubmodule_eq_det_div_det :
    hL₀.maslovPhase hΓ =
      LinearMap.det (LinearMap.id + Complex.I • complexExtend hL₀ T) /
        LinearMap.det (LinearMap.id - Complex.I • complexExtend hL₀ T) := by
  rw [maslovPhase_graphSubmodule hL₀ T hΓ, ← conjEnd_id_add_I_smul_complexExtend hL₀ T,
    det_conjEnd hL₀]

end CayleyMaslov

end ComplexCayley

/-! ### 4. Compatible Alternating Forms and Symmetric-Operator Lagrangian Graphs -/

section Symplectic
variable {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
  {J : E →ₗ[R] E} {L₀ : Submodule R E} (hL₀ : TauCeti.IsMaximalTotallyReal J L₀)
include hL₀

/-- The `R`-bilinear form `ω_g(v, w) = g'(J v, w)` associated with `g` and `L₀ ⊆ E`. -/
noncomputable def compatibleSymplecticForm
    (g : LinearMap.BilinForm R E) : LinearMap.BilinForm R E :=
  (hL₀.compatibleForm g).compLeft J

/-- Pointwise evaluation of `compatibleSymplecticForm hL₀ g` is
`hL₀.compatibleForm g (J v) w`. -/
@[simp, grind =] theorem compatibleSymplecticForm_apply (g : LinearMap.BilinForm R E) (v w : E) :
    compatibleSymplecticForm hL₀ g v w = hL₀.compatibleForm g (J v) w := by
  rfl

section Involution
variable (hJ : J ∘ₗ J = -LinearMap.id)
include hJ

/-- Projection-difference expansion of `ω_g` when `J ∘ₗ J = -id`:
`ω_g(v, w) = g(P₀(J v), P₀(w)) - g(P₀(v), P₀(J w))`. -/
theorem compatibleSymplecticForm_eq_sub (g : LinearMap.BilinForm R E) (v w : E) :
    compatibleSymplecticForm hL₀ g v w =
      g (L₀.projection (L₀.map J) hL₀.isCompl (J v)) (L₀.projection (L₀.map J) hL₀.isCompl w) -
        g (L₀.projection (L₀.map J) hL₀.isCompl v)
          (L₀.projection (L₀.map J) hL₀.isCompl (J w)) := by
  rw [compatibleSymplecticForm_apply, hL₀.compatibleForm_apply, hL₀.projection_map_map hJ,
    map_neg, LinearMap.neg_apply, sub_eq_add_neg]

/-- Without any invertibility assumption on `2 ∈ R`, `ω_g(v, v) = 0` for symmetric `g` and
`J ∘ J = -id`. -/
theorem compatibleSymplecticForm_apply_self {g : LinearMap.BilinForm R E} (hg : g.IsSymm) (v : E) :
    compatibleSymplecticForm hL₀ g v v = 0 := by
  rw [compatibleSymplecticForm_eq_sub hL₀ hJ, LinearMap.BilinForm.isSymm_def.mp hg
    (L₀.projection (L₀.map J) hL₀.isCompl (J v)) (L₀.projection (L₀.map J) hL₀.isCompl v), sub_self]

/-- In every characteristic, `compatibleSymplecticForm hL₀ g` is alternating when `g` is symmetric
and `J ∘ J = -id`. -/
theorem isAlt_compatibleSymplecticForm {g : LinearMap.BilinForm R E} (hg : g.IsSymm) :
    (compatibleSymplecticForm hL₀ g).IsAlt :=
  compatibleSymplecticForm_apply_self hL₀ hJ hg

/-- Skew-symmetry `ω_g(w, v) = -ω_g(v, w)` for symmetric `g` and `J ∘ J = -id`. -/
theorem compatibleSymplecticForm_swap {g : LinearMap.BilinForm R E} (hg : g.IsSymm) (v w : E) :
    compatibleSymplecticForm hL₀ g w v = -compatibleSymplecticForm hL₀ g v w :=
  ((isAlt_compatibleSymplecticForm hL₀ hJ hg).neg_eq v w).symm

/-- `J`-invariance `ω_g(J v, J w) = ω_g(v, w)` under `J ∘ J = -id`. -/
theorem compatibleSymplecticForm_map_map (g : LinearMap.BilinForm R E) (v w : E) :
    compatibleSymplecticForm hL₀ g (J v) (J w) = compatibleSymplecticForm hL₀ g v w := by
  rw [compatibleSymplecticForm_apply, hL₀.compatibleForm_map_map hJ g (J v) w,
    ← compatibleSymplecticForm_apply]

/-- Isotropy of `L₀` with respect to `ω_g`: `ω_g(a, b) = 0` for all `a, b ∈ L₀`. -/
theorem compatibleSymplecticForm_apply_of_mem_of_mem (g : LinearMap.BilinForm R E) {a b : E}
    (ha : a ∈ L₀) (hb : b ∈ L₀) : compatibleSymplecticForm hL₀ g a b = 0 := by
  rw [compatibleSymplecticForm_eq_sub hL₀ hJ,
    Submodule.projection_apply_of_mem_right hL₀.isCompl ⟨a, ha, rfl⟩,
    Submodule.projection_apply_of_mem_right hL₀.isCompl ⟨b, hb, rfl⟩,
    map_zero, LinearMap.zero_apply, map_zero, sub_self]

/-- Isotropy of `J(L₀)` with respect to `ω_g`: `ω_g(J a, J b) = 0` for all `a, b ∈ L₀`. -/
theorem compatibleSymplecticForm_apply_map_of_mem_of_mem (g : LinearMap.BilinForm R E) {a b : E}
    (ha : a ∈ L₀) (hb : b ∈ L₀) : compatibleSymplecticForm hL₀ g (J a) (J b) = 0 := by
  rw [compatibleSymplecticForm_map_map hL₀ hJ g,
    compatibleSymplecticForm_apply_of_mem_of_mem hL₀ hJ g ha hb]

/-- When `R` is partially ordered and `g` is strictly positive on nonzero elements of `L₀`,
`L₀` equals its own `ω_g`-orthogonal complement (`L₀` is `ω_g`-Lagrangian). -/
theorem orthogonal_compatibleSymplecticForm [PartialOrder R]
    {g : LinearMap.BilinForm R E} (hg_pos : ∀ a ∈ L₀, a ≠ 0 → 0 < g a a) :
    (compatibleSymplecticForm hL₀ g).orthogonal L₀ = L₀ := by
  refine le_antisymm (fun w hw ↦ ?_)
    (fun _ ha _ hb ↦ compatibleSymplecticForm_apply_of_mem_of_mem hL₀ hJ g hb ha)
  have hPJ0 : L₀.projection (L₀.map J) hL₀.isCompl (J w) = 0 := by
    by_contra hne
    have hmem := L₀.projection_apply_mem hL₀.isCompl (J w)
    have h0 := LinearMap.BilinForm.mem_orthogonal_iff.mp hw _ hmem
    rw [compatibleSymplecticForm_eq_sub hL₀ hJ,
      Submodule.projection_apply_of_mem_right hL₀.isCompl ⟨_, hmem, rfl⟩, map_zero,
      LinearMap.zero_apply, zero_sub, Submodule.projection_apply_of_mem_left hL₀.isCompl hmem,
      neg_eq_zero] at h0
    exact (hg_pos _ hmem hne).ne' h0
  obtain ⟨b, hb, hbw⟩ := (Submodule.projection_apply_eq_zero_iff hL₀.isCompl).mp hPJ0
  exact (PaperLib.LinearMap.injective_of_comp_self_eq_neg_id hJ hbw).symm ▸ hb

/-- When `R` is partially ordered and `g` is strictly positive on nonzero elements of `L₀`,
`J(L₀)` equals its own `ω_g`-orthogonal complement (`J(L₀)` is `ω_g`-Lagrangian). -/
theorem orthogonal_compatibleSymplecticForm_map [PartialOrder R]
    {g : LinearMap.BilinForm R E} (hg_pos : ∀ a ∈ L₀, a ≠ 0 → 0 < g a a) :
    (compatibleSymplecticForm hL₀ g).orthogonal (L₀.map J) = L₀.map J := by
  have hJJ (v : E) : J (J v) = -v := LinearMap.congr_fun hJ v
  refine le_antisymm (fun w hw ↦ ?_) (by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    exact compatibleSymplecticForm_apply_map_of_mem_of_mem hL₀ hJ g hb ha)
  have hJw : J w ∈ (compatibleSymplecticForm hL₀ g).orthogonal L₀ :=
    LinearMap.BilinForm.mem_orthogonal_iff.mpr fun a ha ↦ by
      rw [← compatibleSymplecticForm_map_map hL₀ hJ g a (J w), hJJ, map_neg, neg_eq_zero]
      exact LinearMap.BilinForm.mem_orthogonal_iff.mp hw (J a) ⟨a, ha, rfl⟩
  rw [orthogonal_compatibleSymplecticForm hL₀ hJ hg_pos] at hJw
  exact ⟨-J w, L₀.neg_mem hJw, by rw [map_neg, hJJ, neg_neg]⟩

/-- Evaluation of `ω_g` on pairs of vectors in `PaperLib.Submodule.graphSubmodule J L₀ T`:
`ω_g(x + J(T x), y + J(T y)) = g(x, T y) - g(T x, y)`. -/
theorem compatibleSymplecticForm_graphSubmodule_apply (g : LinearMap.BilinForm R E)
    (T : Module.End R L₀) (x y : L₀) :
    compatibleSymplecticForm hL₀ g ((x : E) + J (T x)) ((y : E) + J (T y)) =
      g x (T y) - g (T x) y := by
  have hJJ (v : E) : J (J v) = -v := LinearMap.congr_fun hJ v
  have hPv (z : L₀) : L₀.projection (L₀.map J) hL₀.isCompl ((z : E) + J (T z)) = z := by
    simpa [PaperLib.Submodule.graphIncl_apply] using projection_graphIncl_apply hL₀ T z
  have hPJv (z : L₀) :
      L₀.projection (L₀.map J) hL₀.isCompl (J ((z : E) + J (T z))) = -(T z : E) := by
    rw [map_add, hJJ, map_add, map_neg,
      Submodule.projection_apply_of_mem_right hL₀.isCompl ⟨z, z.2, rfl⟩, zero_add,
      Submodule.projection_apply_left hL₀.isCompl (T z)]
  rw [compatibleSymplecticForm_eq_sub hL₀ hJ, hPv x, hPv y, hPJv x, hPJv y,
    map_neg, LinearMap.neg_apply, map_neg, sub_neg_eq_add, add_comm, ← sub_eq_add_neg]

/-- `PaperLib.Submodule.graphSubmodule J L₀ T` is `ω_g`-isotropic iff `T` is
`g|_{L₀}`-symmetric. -/
theorem compatibleSymplecticForm_graphSubmodule_eq_zero_iff (g : LinearMap.BilinForm R E)
    (T : Module.End R L₀) :
    (∀ v ∈ PaperLib.Submodule.graphSubmodule J L₀ T,
      ∀ w ∈ PaperLib.Submodule.graphSubmodule J L₀ T,
        compatibleSymplecticForm hL₀ g v w = 0) ↔ ∀ x y : L₀, g (T x) y = g x (T y) := by
  refine ⟨fun hiso x y ↦ ?_, fun hsymm v hv w hw ↦ ?_⟩
  · have h0 := hiso _ ((PaperLib.Submodule.mem_graphSubmodule J L₀ T).mpr ⟨x, rfl⟩)
      _ ((PaperLib.Submodule.mem_graphSubmodule J L₀ T).mpr ⟨y, rfl⟩)
    exact (sub_eq_zero.mp (compatibleSymplecticForm_graphSubmodule_apply hL₀ hJ g T x y ▸ h0)).symm
  · obtain ⟨x, rfl⟩ := (PaperLib.Submodule.mem_graphSubmodule J L₀ T).mp hv
    obtain ⟨y, rfl⟩ := (PaperLib.Submodule.mem_graphSubmodule J L₀ T).mp hw
    rw [compatibleSymplecticForm_graphSubmodule_apply hL₀ hJ g T x y, hsymm x y, sub_self]

end Involution
end Symplectic
end IsMaximalTotallyReal

/-! ### 5. Loop Monodromy Sign and McDuff--Salamon Orientability Parity -/

namespace TotallyRealLoop
open Real
open scoped unitInterval

section Monodromy
variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E] (Λ : TauCeti.TotallyRealLoop E)

private lemma mem_map_trans_symm {L₀ : Submodule ℝ E} {B C : E ≃L[ℂ] E}
    (hBC : L₀.map ((B.toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ) =
      L₀.map ((C.toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)) :
    ∀ x ∈ L₀, (((B.trans C.symm).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ) x ∈ L₀ := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ : B x ∈ L₀.map ((C.toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ) :=
    hBC ▸ Submodule.mem_map_of_mem hx
  exact (show C.symm (B x) = y by rw [← hyx]; exact C.symm_apply_apply y) ▸ hy

/-- The real endpoint monodromy `M_A = (A(0)⁻¹ ∘ A(1))|_{L₀} : L₀ ≃ₗ[ℝ] L₀` of a complex frame
`A : [0, 1] → E ≃L[ℂ] E` representing a closed loop `Λ(t) = A(t)(L₀)`. -/
noncomputable def frameMonodromy {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E)
    (hA : ∀ t, Λ t = L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)) :
    L₀ ≃ₗ[ℝ] L₀ :=
  LinearEquiv.ofLinearMap
    (((((A 1).trans (A 0).symm).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ).restrict
      (mem_map_trans_symm (by rw [← hA 1, ← hA 0, Λ.toFun_zero_eq_toFun_one])))
    (((((A 0).trans (A 1).symm).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ).restrict
      (mem_map_trans_symm (by rw [← hA 0, ← hA 1, Λ.toFun_zero_eq_toFun_one])))
    (LinearMap.ext fun x ↦ Subtype.ext <| by simp)
    (LinearMap.ext fun x ↦ Subtype.ext <| by simp)

/-- Coerced evaluation formula for `PaperLib.TotallyRealLoop.frameMonodromy`. -/
@[simp, grind =] theorem coe_frameMonodromy_apply {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E)
    (hA : ∀ t, Λ t = L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)) (x : L₀) :
    (frameMonodromy Λ A hA x : E) = (A 0).symm (A 1 x) := by
  rfl

/-- Coerced evaluation formula for `(PaperLib.TotallyRealLoop.frameMonodromy).symm`. -/
@[simp, grind =] theorem coe_frameMonodromy_symm_apply {L₀ : Submodule ℝ E} (A : I → E ≃L[ℂ] E)
    (hA : ∀ t, Λ t = L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)) (x : L₀) :
    ((frameMonodromy Λ A hA).symm x : E) = (A 1).symm (A 0 x) := by
  rfl

/-- A closed loop `Λ` of maximal totally real subspaces is *orientable* if it admits a
finite-dimensional reference `L₀` (`Module.Finite ℝ L₀`) and a continuous complex frame
`A : [0, 1] → E ≃L[ℂ] E` with `Λ(t) = A(t)(L₀)` whose endpoint monodromy has positive det. -/
def IsOrientable : Prop :=
  ∃ L₀ : Submodule ℝ E, Module.Finite ℝ L₀ ∧
    TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ ∧
    ∃ A : I → E ≃L[ℂ] E, Continuous (fun t ↦ (A t : E →L[ℂ] E)) ∧
      ∃ hA : ∀ t, Λ t = L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ),
        0 < LinearMap.det (frameMonodromy Λ A hA : L₀ →ₗ[ℝ] L₀)

/-- Characterization of `PaperLib.TotallyRealLoop.IsOrientable`. -/
theorem isOrientable_iff : IsOrientable Λ ↔
    ∃ L₀ : Submodule ℝ E, Module.Finite ℝ L₀ ∧
      TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀ ∧
      ∃ A : I → E ≃L[ℂ] E, Continuous (fun t ↦ (A t : E →L[ℂ] E)) ∧
        ∃ hA : ∀ t, Λ t = L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ),
          0 < LinearMap.det (frameMonodromy Λ A hA : L₀ →ₗ[ℝ] L₀) :=
  Iff.rfl

end Monodromy

section Orientability
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (Λ : TauCeti.TotallyRealLoop E)

/-- Exact monodromy determinant sign identity: for any reference maximal totally real subspace `L₀`
and any continuous complex frame `A : [0, 1] → E ≃L[ℂ] E` moving `L₀` along `Λ`, the real
determinant of the endpoint monodromy satisfies `det_ℝ(M_A) = |det_ℝ(M_A)| * (-1) ^ μ(Λ)`.
(In infinite dimension, `LinearMap.det` and `maslovIndex` totalize to `1 = |1| * (-1)^0`.) -/
theorem det_frameMonodromy {L₀ : Submodule ℝ E}
    (hL₀ : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    (A : I → E ≃L[ℂ] E) (hAc : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hA : ∀ t, Λ t = L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)) :
    LinearMap.det (frameMonodromy Λ A hA : L₀ →ₗ[ℝ] L₀) =
      |LinearMap.det (frameMonodromy Λ A hA : L₀ →ₗ[ℝ] L₀)| * (-1) ^ Λ.maslovIndex := by
  -- Step 1: Recenter the frame `B(t) = A(0)⁻¹ ∘ A(t)` so `B(0) = id` and `B(1)|_{L₀} = M_A`.
  let B : I → E ≃L[ℂ] E := fun t ↦ (A t).trans (A 0).symm
  have hBc : Continuous fun t ↦ (B t : E →L[ℂ] E) :=
    (show (fun t ↦ (B t : E →L[ℂ] E)) = fun t ↦ ((A 0).symm : E →L[ℂ] E) ∘L (A t : E →L[ℂ] E) by
      funext t; ext v; rfl) ▸ continuous_const.clm_comp hAc
  let Λ_B : TauCeti.TotallyRealLoop E :=
    { toFun := fun t ↦ L₀.map (((B t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)
      exists_frame := ⟨L₀, hL₀, B, hBc, fun _ ↦ rfl⟩
      toFun_zero_eq_toFun_one := by
        have h01 := congrArg
          (Submodule.map ((((A 0).symm).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ))
          Λ.toFun_zero_eq_toFun_one
        rwa [hA 0, hA 1, ← Submodule.map_comp, ← Submodule.map_comp] at h01 }
  have hΛ_eq : Λ_B.map (fun _ ↦ A 0) continuous_const rfl = Λ :=
    TauCeti.TotallyRealLoop.ext fun t ↦ by
    rw [Λ_B.map_apply, hA t]
    change (L₀.map (((B t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)).map
        (((A 0).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ) = _
    rw [← Submodule.map_comp]; congr 1; ext v; exact (A 0).apply_symm_apply (A t v)
  -- Step 2: Lift the normalized complex determinant path to `ℝ` and read off `exp (i φ(1))`.
  let γ : C(I, Circle) := ⟨fun t ↦ (B t).normalizedDet, hBc.normalizedDet⟩
  have hγ0 : γ 0 = Circle.exp 0 := Circle.ext <| by
    change ((B 0).normalizedDet : ℂ) = _
    have hB0 : ((B 0).toLinearEquiv : E →ₗ[ℂ] E) = LinearMap.id :=
      LinearMap.ext fun v ↦ (A 0).symm_apply_apply v
    simp [ContinuousLinearEquiv.coe_normalizedDet, hB0]
  obtain ⟨φ, hφ_lift, hφ0⟩ := Circle.isCoveringMap_exp.exists_path_lifts γ 0 hγ0
  have hdetB (t : I) : LinearMap.det ((B t).toLinearEquiv : E →ₗ[ℂ] E) =
      ‖LinearMap.det ((B t).toLinearEquiv : E →ₗ[ℂ] E)‖ * Complex.exp (φ t * Complex.I) := by
    have hφt : Circle.exp (φ t) = (B t).normalizedDet := congr_fun hφ_lift t
    exact (show ((B t).normalizedDet : ℂ) = Complex.exp (φ t * Complex.I) by
      rw [← hφt, Circle.coe_exp]) ▸ (B t).det_eq_norm_mul_normalizedDet
  have hangle := Λ_B.sub_eq_maslovIndex_mul_pi (fun t ↦ (B t).toLinearEquiv) (fun _ ↦ rfl)
    φ.continuous hdetB
  rw [hφ0, sub_zero, ← show Λ.maslovIndex = Λ_B.maslovIndex by
    rw [← hΛ_eq, Λ_B.maslovIndex_map_const]] at hangle
  have hexp1 : Complex.exp (φ 1 * Complex.I) = ((-1 : ℂ) ^ Λ.maslovIndex) := by
    rw [hangle, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc, Complex.exp_int_mul,
      Complex.exp_pi_mul_I]
  -- Step 3: Identify `det_ℂ B(1)` with `det_ℝ M_A` via restriction to `L₀`.
  have hmem1 := mem_map_trans_symm (B := A 1) (C := A 0)
    (by rw [← hA 1, ← hA 0, Λ.toFun_zero_eq_toFun_one])
  have hdet1_real : LinearMap.det ((B 1).toLinearEquiv : E →ₗ[ℂ] E) =
      ((LinearMap.det (frameMonodromy Λ A hA : L₀ →ₗ[ℝ] L₀) : ℝ) : ℂ) :=
    (show (frameMonodromy Λ A hA : L₀ →ₗ[ℝ] L₀) =
        ((((B 1).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ).restrict hmem1) from rfl) ▸
      hL₀.det_eq_det_restrict ((B 1).toLinearEquiv : E →ₗ[ℂ] E) hmem1
  have h1 := hdetB 1
  rw [hdet1_real, hexp1, Complex.norm_real, Real.norm_eq_abs] at h1
  exact Complex.ofReal_injective (by push_cast; exact h1)

/-- Frame-independence of monodromy orientation: for any reference `L₀` and continuous complex frame
`A` representing `Λ`, `det_ℝ(M_A) > 0` iff `Λ.maslovIndex` is even.
(In infinite dimension, `LinearMap.det` and `maslovIndex` totalize to `1 > 0 ↔ Even 0`.) -/
theorem det_frameMonodromy_pos_iff_even_maslovIndex {L₀ : Submodule ℝ E}
    (hL₀ : TauCeti.IsMaximalTotallyReal ((LinearMap.lsmul ℂ E Complex.I).restrictScalars ℝ) L₀)
    (A : I → E ≃L[ℂ] E) (hAc : Continuous fun t ↦ (A t : E →L[ℂ] E))
    (hA : ∀ t, Λ t = L₀.map (((A t).toLinearEquiv : E →ₗ[ℂ] E).restrictScalars ℝ)) :
    0 < LinearMap.det (frameMonodromy Λ A hA : L₀ →ₗ[ℝ] L₀) ↔ Even Λ.maslovIndex := by
  have habs : 0 < |LinearMap.det (frameMonodromy Λ A hA : L₀ →ₗ[ℝ] L₀)| := abs_pos.mpr <| by
    rw [← LinearEquiv.coe_det]; exact (LinearEquiv.det (frameMonodromy Λ A hA)).ne_zero
  rw [det_frameMonodromy Λ hL₀ A hAc hA]
  rcases Int.even_or_odd Λ.maslovIndex with he | ho
  · rw [he.neg_one_zpow, mul_one]; exact ⟨fun _ ↦ he, fun _ ↦ habs⟩
  · rw [ho.neg_one_zpow, mul_neg_one]
    exact ⟨fun h ↦ ((neg_lt_zero.mpr habs).not_gt h).elim,
      fun he ↦ ((Int.not_even_iff_odd.mpr ho) he).elim⟩

variable [FiniteDimensional ℂ E] in
/-- McDuff--Salamon orientability parity criterion: a closed loop `Λ` of maximal totally real
subspaces in a finite-dimensional complex normed space is orientable iff `Λ.maslovIndex` is even. -/
@[simp, grind =] theorem isOrientable_iff_even_maslovIndex :
    IsOrientable Λ ↔ Even Λ.maslovIndex := by
  have : FiniteDimensional ℝ E := Module.Finite.trans ℂ E
  refine ⟨fun ⟨L₀, _, hL₀, A, hAc, hA, hpos⟩ ↦
      (det_frameMonodromy_pos_iff_even_maslovIndex Λ hL₀ A hAc hA).mp hpos, fun he ↦ ?_⟩
  obtain ⟨L₀, hL₀, A, hAc, hA⟩ := Λ.exists_frame
  exact ⟨L₀, inferInstance, hL₀, A, hAc, hA,
    (det_frameMonodromy_pos_iff_even_maslovIndex Λ hL₀ A hAc hA).mpr he⟩

end Orientability

section LoopWitnesses
open TauCeti.TotallyRealLoop (rotation rotationZPow maslovIndex_rotation maslovIndex_rotationZPow)

/-- Non-orientability witness: on `E = ℂ` with `L₀ = ℝ · 1`, the single half-turn loop
`t ↦ e^{i π t} (ℝ · 1)` has Maslov index `1` and is not orientable. -/
theorem not_isOrientable_rotation_span_one :
    ¬ IsOrientable (rotation TauCeti.isMaximalTotallyReal_span_one) := by
  rw [isOrientable_iff_even_maslovIndex, maslovIndex_rotation, Module.finrank_self, Nat.cast_one]
  exact Int.not_even_one

/-- Orientability witness: on `E = ℂ` with `L₀ = ℝ · 1`, the double half-turn loop
`t ↦ e^{2 π i t} (ℝ · 1)` has Maslov index `2` and is orientable. -/
theorem isOrientable_rotationZPow_two_span_one :
    IsOrientable (rotationZPow TauCeti.isMaximalTotallyReal_span_one 2) := by
  rw [isOrientable_iff_even_maslovIndex, maslovIndex_rotationZPow, Module.finrank_self,
    Nat.cast_one, mul_one]
  exact even_two

end LoopWitnesses
end TotallyRealLoop

end PaperLib
