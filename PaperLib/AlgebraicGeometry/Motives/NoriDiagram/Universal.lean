module

public import PaperLib.AlgebraicGeometry.Motives.NoriDiagram.Coalgebra
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic

import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Basic
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.RepresentationTheory.Quiver.Kronecker.UpperTriangular
import TauCeti.RingTheory.Semisimple.NilpotentIdeal

/-!
# Nori's Universal Coalgebra Comparison Theorem and Pure vs Mixed Witnesses

For any field `k`, finite-vertex quiver `V`, arbitrary (not necessarily finite-dimensional)
`k`-coalgebra `H`, and diagram `F : Prefunctor V (FGComoduleCat k H)` of finite-dimensional right
`H`-comodules, this file proves Nori's universal coalgebra comparison theorem
(`PaperLib.CategoryTheory.existsUnique_noriUniversalCoalgHom`) and constructs concrete two-vertex
diagram witnesses separating semisimple disconnected pure diagrams (`k × k`) from non-semisimple
mixed extension diagrams (the 3-dimensional upper-triangular matrix algebra).

## Main declarations

* `PaperLib.CategoryTheory.fgComoduleUnderlyingDiagram`,
  `PaperLib.CategoryTheory.fgComoduleUnderlyingDiagram_def`,
  `PaperLib.CategoryTheory.instFiniteDimensionalFGComoduleUnderlyingDiagram`: the underlying
  `k`-vector space quiver representation `ω_H ∘ F` of a diagram of finite-dimensional right
  `H`-comodules.
* `PaperLib.CategoryTheory.comoduleConvDiagramAlgHom`,
  `PaperLib.CategoryTheory.comoduleConvDiagramAlgHom_apply`: canonical convolution-algebra action
  `WithConv (Module.Dual k H) →ₐ[k] diagramEndSubalgebra k (fgComoduleUnderlyingDiagram k H F)`.
* `PaperLib.CategoryTheory.noriUniversalCoalgHom`,
  `PaperLib.CategoryTheory.apply_noriUniversalCoalgHom`,
  `PaperLib.CategoryTheory.corestrict_noriVertexComodule_noriUniversalCoalgHom`,
  `PaperLib.CategoryTheory.corestrict_noriVertexObj_noriUniversalCoalgHom`,
  `PaperLib.CategoryTheory.corestrict_noriDiagramLift_obj_eq`,
  `PaperLib.CategoryTheory.corestrict_noriDiagramLift_map_hom_eq`,
  `PaperLib.CategoryTheory.noriUniversalCoalgHom_unique`,
  `PaperLib.CategoryTheory.existsUnique_noriUniversalCoalgHom`: Nori's universal coalgebra
  comparison homomorphism `noriCoalgebra k T →ₗc[k] H` and its existence and uniqueness theorem.
* `PaperLib.CategoryTheory.pureDisconnectedDiagram`,
  `PaperLib.CategoryTheory.instFiniteDimensionalPureDisconnectedDiagramObj`,
  `PaperLib.CategoryTheory.pureDiagramEndAlgEquiv`,
  `PaperLib.CategoryTheory.finrank_pureDiagramEnd`,
  `PaperLib.CategoryTheory.instIsSemisimpleRingPureDiagramEnd`,
  `PaperLib.CategoryTheory.mixedExtensionDiagram`,
  `PaperLib.CategoryTheory.instFiniteDimensionalMixedExtensionDiagramObj`,
  `PaperLib.CategoryTheory.mixedDiagramEndAlgEquiv`,
  `PaperLib.CategoryTheory.finrank_mixedDiagramEnd`,
  `PaperLib.CategoryTheory.not_isSemisimpleRing_mixedDiagramEnd`: concrete 2-vertex witnesses
  contrasting the 2-dimensional semisimple pure algebra `k × k` with the 3-dimensional
  non-semisimple upper-triangular algebra of a mixed extension diagram.
-/

public section

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits TauCeti WithConv TensorProduct

namespace PaperLib.CategoryTheory

universe u v v₁ v₂ v₃ w z

/-! ### Nori's Universal Coalgebra Comparison Theorem -/

section UnderlyingComoduleDiagram

variable (k : Type u) [Field k]
variable {V : Type v} [Quiver V]
variable (H : Type w) [AddCommGroup H] [Module k H] [Coalgebra k H]

/-- The underlying `k`-vector space quiver representation `ω_H ∘ F : Prefunctor V (ModuleCat k)` of
a diagram `F : Prefunctor V (FGComoduleCat k H)` of finite-dimensional right `H`-comodules. -/
abbrev fgComoduleUnderlyingDiagram
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H)) :
    Prefunctor V (ModuleCat.{z} k) where
  obj v := ModuleCat.of k (F.obj v)
  map e := ModuleCat.ofHom (F.map e).hom.toLinearMap

/-- Defining equality identifying `fgComoduleUnderlyingDiagram k H F` with postcomposition by the
forgetful fiber functor `forget₂ (FGComoduleCat k H) (ModuleCat k)`. -/
theorem fgComoduleUnderlyingDiagram_def
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H)) :
    fgComoduleUnderlyingDiagram k H F =
      F ⋙q (forget₂ (FGComoduleCat.{u, w, z} k H) (ModuleCat.{z} k)).toPrefunctor :=
  (rfl)

/-- Each vertex fiber of `fgComoduleUnderlyingDiagram k H F` is finite-dimensional over `k`. -/
scoped instance instFiniteDimensionalFGComoduleUnderlyingDiagram
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H)) (v : V) :
    FiniteDimensional k ((fgComoduleUnderlyingDiagram k H F).obj v) :=
  inferInstanceAs (Module.Finite k (F.obj v))

/-- The convolution `k`-algebra `H^∨` of any `k`-coalgebra `H` acts compatibly across every arrow
of `F : Prefunctor V (FGComoduleCat k H)`, inducing a canonical `k`-algebra homomorphism into
`diagramEndSubalgebra k (fgComoduleUnderlyingDiagram k H F)`. -/
noncomputable def comoduleConvDiagramAlgHom
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H)) :
    WithConv (Module.Dual k H) →ₐ[k]
      diagramEndSubalgebra k (fgComoduleUnderlyingDiagram k H F) where
  toFun ψ :=
    ⟨fun v ↦ Comodule.convolutionAction (R := k) (C := H) (M := F.obj v) ψ,
     mem_diagramEndSubalgebra_iff.mpr fun _ _ e ↦ by
       ext m
       exact Comodule.Hom.map_convolutionAction (F.map e).hom ψ m⟩
  map_one' := Subtype.ext <| funext fun v ↦
    (Comodule.convolutionAction (R := k) (C := H) (M := F.obj v)).map_one
  map_mul' ψ₁ ψ₂ := Subtype.ext <| funext fun v ↦
    (Comodule.convolutionAction (R := k) (C := H) (M := F.obj v)).map_mul ψ₁ ψ₂
  map_zero' := Subtype.ext <| funext fun v ↦
    (Comodule.convolutionAction (R := k) (C := H) (M := F.obj v)).map_zero
  map_add' ψ₁ ψ₂ := Subtype.ext <| funext fun v ↦
    (Comodule.convolutionAction (R := k) (C := H) (M := F.obj v)).map_add ψ₁ ψ₂
  commutes' r := Subtype.ext <| funext fun v ↦
    (Comodule.convolutionAction (R := k) (C := H) (M := F.obj v)).commutes r

/-- Explicit vertex evaluation of `comoduleConvDiagramAlgHom`. -/
@[simp, grind =]
theorem comoduleConvDiagramAlgHom_apply
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H))
    (ψ : WithConv (Module.Dual k H)) (v : V) :
    (comoduleConvDiagramAlgHom k H F ψ).1 v =
      Comodule.convolutionAction (R := k) (C := H) (M := F.obj v) ψ :=
  (rfl)

end UnderlyingComoduleDiagram

section UniversalCoalgebra

variable (k : Type u) [Field k]
variable {V : Type v} [Quiver V] [Finite V]
variable (H : Type w) [AddCommGroup H] [Module k H] [Coalgebra k H]

private theorem corestrict_noriVertexComodule_eq_iff
    {T : Prefunctor V (ModuleCat.{z} k)} [∀ v : V, FiniteDimensional k (T.obj v)]
    (v : V) [σ : Comodule k H (T.obj v)] (χ : noriCoalgebra k T →ₗc[k] H) :
    (let _ : Comodule k (noriCoalgebra k T) (T.obj v) := noriVertexComodule k T v
     Comodule.Corestrict (R := k) (C := noriCoalgebra k T) (D := H) (M := T.obj v) χ) = σ ↔
    ∀ ψ : Module.Dual k H,
      diagramEndEvalAlgHom k T v
          ((diagramEndConvDualAlgEquiv k T).symm (toConv (ψ.comp χ.toLinearMap))) =
        Comodule.convolutionAction (R := k) (C := H) (M := T.obj v) (toConv ψ) := by
  let _ : Comodule k (noriCoalgebra k T) (T.obj v) := noriVertexComodule k T v
  constructor
  · intro hχ ψ
    ext m
    have hcomp := congrArg
      (fun τ : Comodule k H (T.obj v) ↦ LinearMap.tensorComponent ψ (τ.coact m)) hχ
    change LinearMap.tensorComponent ψ
        (TensorProduct.map LinearMap.id χ.toLinearMap ((noriVertexComodule k T v).coact m)) =
      LinearMap.tensorComponent ψ (σ.coact m) at hcomp
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply,
      tensorComponent_noriVertexComodule] at hcomp
    simpa [Comodule.convolutionAction_apply] using hcomp
  · intro hpair
    apply Comodule.ext
    ext m
    refine TensorProduct.tensor_eq_of_forall_tensorComponent_eq fun ψ ↦ ?_
    change LinearMap.tensorComponent ψ
        (TensorProduct.map LinearMap.id χ.toLinearMap ((noriVertexComodule k T v).coact m)) =
      LinearMap.tensorComponent ψ (σ.coact m)
    rw [LinearMap.tensorComponent_map, LinearMap.id_apply,
      tensorComponent_noriVertexComodule, hpair ψ]
    simp [Comodule.convolutionAction_apply]

private noncomputable def coalgHomOfDualPairing {A : Type*}
    [Ring A] [Algebra k A] [FiniteDimensional k A]
    (lin : ConvolutionDual k A →ₗ[k] H) (ρ : WithConv (Module.Dual k H) →ₐ[k] A)
    (hlin : ∀ (φ : ConvolutionDual k A) (ψ : Module.Dual k H),
      ψ (lin φ) = φ.ofConv (ρ (toConv ψ))) :
    ConvolutionDual k A →ₗc[k] H where
  __ := lin
  counit_comp := by
    ext φ
    simp only [LinearMap.comp_apply]
    rw [hlin φ (Coalgebra.counit (R := k) (A := H)),
      ← LinearMap.ofConv_one_eq_counit, toConv_ofConv, map_one,
      ConvolutionDual.counit_apply]
  map_comp_comul := by
    ext φ
    apply sub_eq_zero.mp
    apply TauCeti.tensor_eq_zero_of_forall_lid_map_eq_zero
      (f := (id : Module.Dual k H → Module.Dual k H))
      (g := (id : Module.Dual k H → Module.Dual k H))
      (fun x hx ↦ (Module.forall_dual_apply_eq_zero_iff k x).mp hx)
      (fun x hx ↦ (Module.forall_dual_apply_eq_zero_iff k x).mp hx)
    intro ψ₁ ψ₂
    simp only [id_eq, map_sub, sub_eq_zero, LinearMap.comp_apply]
    have hLHS : TensorProduct.lid k k
        (TensorProduct.map ψ₁ ψ₂ (Coalgebra.comul (R := k) (A := H) (lin φ))) =
        (toConv ψ₁ * toConv ψ₂).ofConv (lin φ) := by
      rw [LinearMap.convMul_apply]
      generalize Coalgebra.comul (R := k) (A := H) (lin φ) = z
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ =>
          simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hz₁ hz₂
      | tmul a b => simp
    have hRHS : ∀ w : ConvolutionDual k A ⊗[k] ConvolutionDual k A,
        TensorProduct.lid k k
          (TensorProduct.map ψ₁ ψ₂ (TensorProduct.map lin lin w)) =
        (ConvolutionDual.dualDistribEquiv k A w)
          (ρ (toConv ψ₁) ⊗ₜ[k] ρ (toConv ψ₂)) := fun w ↦ by
      induction w using TensorProduct.inductionOn with
      | add w₁ w₂ hw₁ hw₂ =>
          simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂
      | tmul α β => simp [hlin]
    rw [hRHS, hLHS, hlin, ofConv_toConv, map_mul,
      ConvolutionDual.dualDistribEquiv_comul_apply]

private theorem fgComoduleCat_corestrict_of_moduleCat_of
    {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (X : FGComoduleCat.{u, w, z} k H) (χ : C →ₗc[k] H) (σ : Comodule k C (ModuleCat.of k X))
    (hσ : (let _ : Comodule k C X := σ
           Comodule.Corestrict (R := k) (C := C) (D := H) (M := X) χ) =
          inferInstanceAs (Comodule k H X)) :
    (let _ : Comodule k C (ModuleCat.of k X) := σ
     let _ : FiniteDimensional k (ModuleCat.of k X) := inferInstanceAs (Module.Finite k X)
     (FGComoduleCat.corestrict χ).obj (FGComoduleCat.of (ModuleCat.of k X))) = X := by
  ext : 1
  rcases X with ⟨⟨@⟨M₀, iA, iM⟩, τ⟩, hfin⟩
  have h1 : (let _ : Comodule k C M₀ := σ
             Comodule.Corestrict (R := k) (C := C) (D := H) (M := M₀) χ) = τ := hσ
  change @ComoduleCat.mk k _ H _ _ _
      (@SemimoduleCat.of k _ M₀
        (Module.addCommMonoidToAddCommGroup k (M := M₀)).toAddCommMonoid iM)
      (let _ : Comodule k C M₀ := σ
       Comodule.Corestrict (R := k) (C := C) (D := H) (M := M₀) χ) =
    @ComoduleCat.mk k _ H _ _ _ (@SemimoduleCat.of k _ M₀ iA iM) τ
  rw [h1]

private noncomputable def dualEndEquiv {M : Type z} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] :
    Module.Dual k M ⊗[k] M ≃ₗ[k] Module.Dual k (Module.End k M) :=
  (TensorProduct.congr (LinearEquiv.refl k (Module.Dual k M)) (Module.evalEquiv k M)) ≪≫ₗ
    TensorProduct.comm k (Module.Dual k M) (Module.Dual k (Module.Dual k M)) ≪≫ₗ
    TensorProduct.dualDistribEquiv k (Module.Dual k M) M ≪≫ₗ
    (dualTensorHomEquiv k M M).symm.dualMap

private theorem dualEndEquiv_tmul_apply {M : Type z} [AddCommGroup M] [Module k M]
    [FiniteDimensional k M] (φ : Module.Dual k M) (m : M) (g : Module.End k M) :
    dualEndEquiv k (φ ⊗ₜ[k] m) g = φ (g m) := by
  obtain ⟨w, rfl⟩ : ∃ w, dualTensorHomEquiv k M M w = g :=
    ⟨(dualTensorHomEquiv k M M).symm g, by simp⟩
  simp only [dualEndEquiv, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.comm_tmul, LinearEquiv.dualMap_apply,
    LinearEquiv.symm_apply_apply]
  induction w using TensorProduct.inductionOn with
  | add w₁ w₂ hw₁ hw₂ =>
      simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hw₁ hw₂
  | tmul α n => simp [mul_comm]

private noncomputable def endDualToCoalg {M : Type z} [AddCommGroup M] [Module k M]
    [Comodule k H M] [FiniteDimensional k M] :
    Module.Dual k (Module.End k M) →ₗ[k] H :=
  Comodule.matrixCoefficientTensor (R := k) (C := H) (M := M) ∘ₗ (dualEndEquiv k).symm.toLinearMap

private theorem apply_endDualToCoalg {M : Type z} [AddCommGroup M] [Module k M]
    [Comodule k H M] [FiniteDimensional k M]
    (Φ : Module.Dual k (Module.End k M)) (ψ : Module.Dual k H) :
    ψ (endDualToCoalg k H Φ) =
      Φ (Comodule.convolutionAction (R := k) (C := H) (M := M) (toConv ψ)) := by
  obtain ⟨t, rfl⟩ := (dualEndEquiv k).surjective Φ
  simp only [endDualToCoalg, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  induction t using TensorProduct.inductionOn with
  | add t₁ t₂ ih₁ ih₂ =>
      simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) ih₁ ih₂
  | tmul φ m =>
      simp [dualEndEquiv_tmul_apply, LinearMap.apply_matrixCoefficient,
        Comodule.convolutionAction_apply, Comodule.coactComponent_apply]

private noncomputable def piEndDualToCoalg
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H)) :
    Module.Dual k (∀ v : V, Module.End k (F.obj v)) →ₗ[k] H := by
  classical
  let _ := Fintype.ofFinite V
  exact ∑ u : V,
    (endDualToCoalg k H (M := F.obj u)).comp
      ((LinearMap.single k (fun v ↦ Module.End k (F.obj v)) u).dualMap)

private theorem apply_piEndDualToCoalg
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H))
    (Ψ : Module.Dual k (∀ v : V, Module.End k (F.obj v)))
    (ψ : Module.Dual k H) :
    ψ (piEndDualToCoalg k H F Ψ) =
      Ψ (comoduleConvDiagramAlgHom k H F (toConv ψ)).1 := by
  classical
  let _ := Fintype.ofFinite V
  let η : ∀ v : V, Module.End k (F.obj v) := (comoduleConvDiagramAlgHom k H F (toConv ψ)).1
  have hsum : (∑ u : V, LinearMap.single k (fun v ↦ Module.End k (F.obj v)) u (η u)) = η := by
    ext v m
    rw [Finset.sum_apply]
    simp
  calc
    ψ (piEndDualToCoalg k H F Ψ)
      = ∑ u : V, ψ (endDualToCoalg k H (M := F.obj u)
          ((LinearMap.single k (fun v ↦ Module.End k (F.obj v)) u).dualMap Ψ)) := by
        simp only [piEndDualToCoalg, LinearMap.sum_apply, LinearMap.comp_apply, map_sum]
    _ = ∑ u : V, Ψ (LinearMap.single k (fun v ↦ Module.End k (F.obj v)) u (η u)) := by
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        rw [apply_endDualToCoalg, LinearMap.dualMap_apply]
        rfl
    _ = Ψ (∑ u : V, LinearMap.single k (fun v ↦ Module.End k (F.obj v)) u (η u)) :=
        (map_sum Ψ _ _).symm
    _ = Ψ η := by rw [hsum]

private noncomputable def noriUniversalLinear
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H)) :
    noriCoalgebra k (fgComoduleUnderlyingDiagram k H F) →ₗ[k] H :=
  piEndDualToCoalg k H F ∘ₗ
    Subspace.dualLift (diagramEndSubalgebra k (fgComoduleUnderlyingDiagram k H F)).toSubmodule ∘ₗ
    (WithConv.linearEquiv k
      (Module.Dual k (diagramEndSubalgebra k (fgComoduleUnderlyingDiagram k H F)))).toLinearMap

private theorem apply_noriUniversalLinear
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H))
    (φ : noriCoalgebra k (fgComoduleUnderlyingDiagram k H F)) (ψ : Module.Dual k H) :
    ψ (noriUniversalLinear k H F φ) =
      φ.ofConv (comoduleConvDiagramAlgHom k H F (toConv ψ)) := by
  change ψ (piEndDualToCoalg k H F
    (Subspace.dualLift
      (diagramEndSubalgebra k (fgComoduleUnderlyingDiagram k H F)).toSubmodule φ.ofConv)) = _
  rw [apply_piEndDualToCoalg, Subspace.dualLift_of_subtype]

/-- Nori's universal `k`-coalgebra comparison homomorphism
`χ_F : noriCoalgebra k (fgComoduleUnderlyingDiagram k H F) →ₗc[k] H` attached to any diagram
`F : Prefunctor V (FGComoduleCat k H)` of finite-dimensional right `H`-comodules over an arbitrary
(not necessarily finite-dimensional) `k`-coalgebra `H`. -/
noncomputable def noriUniversalCoalgHom
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H)) :
    noriCoalgebra k (fgComoduleUnderlyingDiagram k H F) →ₗc[k] H :=
  coalgHomOfDualPairing k H (noriUniversalLinear k H F)
    (comoduleConvDiagramAlgHom k H F) (apply_noriUniversalLinear k H F)

/-- Pairing `noriUniversalCoalgHom k H F φ` with any linear functional `ψ ∈ H^∨` evaluates `φ` on
the induced diagram endomorphism `comoduleConvDiagramAlgHom k H F (toConv ψ)`. -/
@[simp, grind =]
theorem apply_noriUniversalCoalgHom
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H))
    (φ : noriCoalgebra k (fgComoduleUnderlyingDiagram k H F)) (ψ : Module.Dual k H) :
    ψ (noriUniversalCoalgHom k H F φ) =
      φ.ofConv (comoduleConvDiagramAlgHom k H F (toConv ψ)) :=
  apply_noriUniversalLinear k H F φ ψ

/-- Corestricting the canonical vertex comodule `noriVertexComodule` along
`noriUniversalCoalgHom k H F` recovers the original right `H`-comodule structure of `F.obj v` on
`T(v)` for every vertex `v : V`. -/
@[simp]
theorem corestrict_noriVertexComodule_noriUniversalCoalgHom
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H)) (v : V) :
    (let _ : Comodule k (noriCoalgebra k (fgComoduleUnderlyingDiagram k H F)) (F.obj v) :=
      noriVertexComodule k (fgComoduleUnderlyingDiagram k H F) v
     Comodule.Corestrict (R := k)
       (C := noriCoalgebra k (fgComoduleUnderlyingDiagram k H F))
       (D := H) (M := F.obj v) (noriUniversalCoalgHom k H F)) =
    inferInstanceAs (Comodule k H (F.obj v)) := by
  refine (corestrict_noriVertexComodule_eq_iff k H v (noriUniversalCoalgHom k H F)).mpr fun ψ ↦ ?_
  have hsymm :
      (diagramEndConvDualAlgEquiv k
        (fgComoduleUnderlyingDiagram k H F)).symm
        (toConv (ψ.comp (noriUniversalCoalgHom k H F).toLinearMap)) =
      comoduleConvDiagramAlgHom k H F (toConv ψ) := by
    apply (diagramEndConvDualAlgEquiv k (fgComoduleUnderlyingDiagram k H F)).injective
    rw [AlgEquiv.apply_symm_apply]
    apply WithConv.ofConv_injective
    ext φ
    rw [diagramEndConvDualAlgEquiv_apply]
    exact apply_noriUniversalCoalgHom k H F φ ψ
  rw [hsymm, diagramEndEvalAlgHom_apply, comoduleConvDiagramAlgHom_apply]

@[simp]
theorem corestrict_noriVertexObj_noriUniversalCoalgHom
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H)) (v : V) :
    (FGComoduleCat.corestrict (noriUniversalCoalgHom k H F)).obj
        (noriVertexObj k (fgComoduleUnderlyingDiagram k H F) v) = F.obj v :=
  fgComoduleCat_corestrict_of_moduleCat_of k H (F.obj v) (noriUniversalCoalgHom k H F)
    (noriVertexComodule k (fgComoduleUnderlyingDiagram k H F) v)
    (corestrict_noriVertexComodule_noriUniversalCoalgHom k H F v)

/-- Corestricting the bundled canonical lift `noriDiagramLift` along `noriUniversalCoalgHom k H F`
recovers `F.obj v` in `FGComoduleCat k H` for every vertex `v : V`. -/
theorem corestrict_noriDiagramLift_obj_eq
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H)) (v : V) :
    (FGComoduleCat.corestrict (noriUniversalCoalgHom k H F)).obj
        ((noriDiagramLift k (fgComoduleUnderlyingDiagram k H F)).obj v) = F.obj v :=
  corestrict_noriVertexObj_noriUniversalCoalgHom k H F v

/-- Corestricting the canonical arrow morphism `(noriDiagramLift k T).map e` along
`noriUniversalCoalgHom k H F` recovers `(F.map e).hom.toLinearMap` on underlying `k`-linear maps. -/
theorem corestrict_noriDiagramLift_map_hom_eq
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H)) {u v : V} (e : u ⟶ v) :
    ((FGComoduleCat.corestrict (noriUniversalCoalgHom k H F)).map
        ((noriDiagramLift k (fgComoduleUnderlyingDiagram k H F)).map e)).hom.toLinearMap =
      (F.map e).hom.toLinearMap := by
  ext m
  exact noriArrowHom_apply k (fgComoduleUnderlyingDiagram k H F) e m

/-- Uniqueness in Nori's universal coalgebra comparison theorem: any `k`-coalgebra homomorphism
`χ` whose corestriction on every vertex recovers the `H`-comodule structure of `F.obj v` equals
`noriUniversalCoalgHom k H F`. -/
theorem noriUniversalCoalgHom_unique
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H))
    (χ : noriCoalgebra k (fgComoduleUnderlyingDiagram k H F) →ₗc[k] H)
    (hχ : ∀ v : V,
      (let _ : Comodule k (noriCoalgebra k (fgComoduleUnderlyingDiagram k H F)) (F.obj v) :=
        noriVertexComodule k (fgComoduleUnderlyingDiagram k H F) v
       Comodule.Corestrict (R := k)
         (C := noriCoalgebra k (fgComoduleUnderlyingDiagram k H F))
         (D := H) (M := F.obj v) χ) =
      inferInstanceAs (Comodule k H (F.obj v))) :
    χ = noriUniversalCoalgHom k H F := by
  ext φ
  apply sub_eq_zero.mp
  refine (Module.forall_dual_apply_eq_zero_iff k _).mp fun ψ ↦ ?_
  rw [map_sub, sub_eq_zero]
  have hsymm :
      (diagramEndConvDualAlgEquiv k
        (fgComoduleUnderlyingDiagram k H F)).symm
        (toConv (ψ.comp χ.toLinearMap)) =
      comoduleConvDiagramAlgHom k H F (toConv ψ) := by
    apply Subtype.ext
    funext v
    have hv := (corestrict_noriVertexComodule_eq_iff k H v χ).mp (hχ v) ψ
    rw [diagramEndEvalAlgHom_apply] at hv
    exact hv.trans (comoduleConvDiagramAlgHom_apply k H F (toConv ψ) v).symm
  have heval := congrArg
    (fun η ↦ (diagramEndConvDualAlgEquiv k
      (fgComoduleUnderlyingDiagram k H F) η).ofConv φ) hsymm
  rw [AlgEquiv.apply_symm_apply, diagramEndConvDualAlgEquiv_apply] at heval
  exact heval.trans (apply_noriUniversalCoalgHom k H F φ ψ).symm

/-- **Nori's Universal Coalgebra Comparison Theorem**: for any field `k`, finite-vertex quiver `V`,
arbitrary `k`-coalgebra `H`, and diagram `F : Prefunctor V (FGComoduleCat k H)` with underlying
vector-space representation `T := fgComoduleUnderlyingDiagram k H F`, there exists a unique
`k`-coalgebra homomorphism `χ : noriCoalgebra k T →ₗc[k] H` whose corestriction on every vertex
recovers the `H`-comodule structure of `F.obj v` on `T(v)`. -/
theorem existsUnique_noriUniversalCoalgHom
    (F : Prefunctor V (FGComoduleCat.{u, w, z} k H)) :
    ∃! χ : noriCoalgebra k (fgComoduleUnderlyingDiagram k H F) →ₗc[k] H,
      ∀ v : V,
        (let _ : Comodule k (noriCoalgebra k (fgComoduleUnderlyingDiagram k H F)) (F.obj v) :=
          noriVertexComodule k (fgComoduleUnderlyingDiagram k H F) v
         Comodule.Corestrict (R := k)
           (C := noriCoalgebra k (fgComoduleUnderlyingDiagram k H F))
           (D := H) (M := F.obj v) χ) =
        inferInstanceAs (Comodule k H (F.obj v)) :=
  ⟨noriUniversalCoalgHom k H F,
   corestrict_noriVertexComodule_noriUniversalCoalgHom k H F,
   noriUniversalCoalgHom_unique k H F⟩

end UniversalCoalgebra

/-! ### Pure Disconnected Diagrams versus Non-Semisimple Mixed Extension Diagrams -/

section MixedExtensionWitness

variable (k : Type u) [Field k]

/-- Finite vertex-set instance on the arrowless two-vertex quiver `Quiver.Empty (Fin 2)`. -/
scoped instance instFintypeQuiverEmptyFinTwo : Fintype (Quiver.Empty (Fin 2)) :=
  inferInstanceAs (Fintype (Fin 2))

/-- The pure disconnected two-vertex quiver representation on `Quiver.Empty (Fin 2)` assigning the
1-dimensional `k`-vector space `k` to both vertices `0` and `1` and no arrows. -/
@[expose, reducible]
def pureDisconnectedDiagram : Prefunctor (Quiver.Empty (Fin 2)) (ModuleCat.{u} k) where
  obj _ := ModuleCat.of k k
  map e := PEmpty.elim e

/-- Every vertex fiber of `pureDisconnectedDiagram k` is finite-dimensional over `k`. -/
scoped instance instFiniteDimensionalPureDisconnectedDiagramObj (v : Quiver.Empty (Fin 2)) :
    FiniteDimensional k ((pureDisconnectedDiagram k).obj v) :=
  inferInstanceAs (FiniteDimensional k k)

private def endRingAlgEquiv : Module.End k k ≃ₐ[k] k :=
  AlgEquiv.ofLinearEquiv (LinearMap.ringLmapEquivSelf k k k) (by simp)
    (fun f g ↦ by change f (g 1) = f 1 * g 1; simp)

private def piEmptyFinTwoAlgEquiv : (Quiver.Empty (Fin 2) → k) ≃ₐ[k] k × k where
  toFun f := (f (0 : Fin 2), f (1 : Fin 2))
  invFun p := fun (i : Fin 2) ↦ if i = 0 then p.1 else p.2
  left_inv f := by funext (i : Fin 2); fin_cases i <;> rfl
  right_inv p := by ext <;> rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Explicit `k`-algebra isomorphism `E_k(D_pure, T_pure) ≃ₐ[k] k × k` for the disconnected
two-vertex diagram with 1-dimensional fibers. -/
noncomputable def pureDiagramEndAlgEquiv :
    diagramEndSubalgebra k (pureDisconnectedDiagram k) ≃ₐ[k] k × k :=
  ((Subalgebra.equivOfEq _ _
    (eq_top_iff.mpr fun _ _ ↦ mem_diagramEndSubalgebra_iff.mpr fun _ _ e ↦ PEmpty.elim e)).trans
      Subalgebra.topEquiv).trans
    ((AlgEquiv.piCongrRight fun _ : Quiver.Empty (Fin 2) ↦ endRingAlgEquiv k).trans
      (piEmptyFinTwoAlgEquiv k))

@[simp]
theorem pureDiagramEndAlgEquiv_apply
    (η : diagramEndSubalgebra k (pureDisconnectedDiagram k)) :
    pureDiagramEndAlgEquiv k η = (η.1 (0 : Fin 2) 1, η.1 (1 : Fin 2) 1) :=
  (rfl)

/-- The diagram endomorphism algebra of `pureDisconnectedDiagram k` has `k`-dimension `2`. -/
theorem finrank_pureDiagramEnd :
    Module.finrank k (diagramEndSubalgebra k (pureDisconnectedDiagram k)) = 2 := by
  rw [(pureDiagramEndAlgEquiv k).toLinearEquiv.finrank_eq, Module.finrank_prod,
    Module.finrank_self]

/-- The diagram endomorphism algebra of `pureDisconnectedDiagram k` is a semisimple ring. -/
instance instIsSemisimpleRingPureDiagramEnd :
    IsSemisimpleRing (diagramEndSubalgebra k (pureDisconnectedDiagram k)) :=
  (pureDiagramEndAlgEquiv k).symm.toRingEquiv.isSemisimpleRing

/-- The mixed extension representation on the two-vertex single-arrow quiver
`TauCeti.Quiver.Kronecker PUnit.{1}` (`src ⟶ tgt`), assigning `k` to `src`, `Fin 2 → k` to `tgt`,
and the first coordinate inclusion `x ↦ ![x, 0]` (`LinearMap.single k _ 0`) to the unique
arrow. -/
@[expose, reducible]
def mixedExtensionDiagram :
    Prefunctor (TauCeti.Quiver.Kronecker PUnit.{1}) (ModuleCat.{u} k) where
  obj
    | .src => ModuleCat.of k k
    | .tgt => ModuleCat.of k (Fin 2 → k)
  map {u v} e :=
    match u, v, e with
    | .src, .tgt, _ =>
        ModuleCat.ofHom (LinearMap.single k (fun _ : Fin 2 ↦ k) 0)

/-- Every vertex fiber of `mixedExtensionDiagram k` is finite-dimensional over `k`. -/
scoped instance instFiniteDimensionalMixedExtensionDiagramObj
    (v : TauCeti.Quiver.Kronecker PUnit.{1}) :
    FiniteDimensional k ((mixedExtensionDiagram k).obj v) := by
  cases v <;> dsimp [mixedExtensionDiagram] <;> infer_instance

/-- Explicit `k`-algebra isomorphism between `diagramEndSubalgebra k (mixedExtensionDiagram k)` and
the 3-dimensional upper-triangular matrix algebra
`Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)`. -/
noncomputable def mixedDiagramEndAlgEquiv :
    diagramEndSubalgebra k (mixedExtensionDiagram k) ≃ₐ[k]
      Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2) where
  toFun η :=
    ⟨LinearMap.toMatrixAlgEquiv' (η.1 .tgt), by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact False.elim (lt_irrefl _ hij)
      · exact False.elim (Nat.not_lt_zero _ hij)
      · have hcomm := LinearMap.congr_fun
          (mem_diagramEndSubalgebra_iff.mp η.2 (TauCeti.Quiver.Kronecker.arrow PUnit.unit)) (1 : k)
        simpa [LinearMap.toMatrixAlgEquiv'_apply, LinearMap.toMatrix'_apply,
          Pi.single_apply] using congrFun hcomm.symm 1
      · exact False.elim (lt_irrefl _ hij)⟩
  invFun M :=
    ⟨fun v ↦ match v with
      | .src => Algebra.lmul k k ((M : Matrix (Fin 2) (Fin 2) k) 0 0)
      | .tgt => Matrix.toLinAlgEquiv' (M : Matrix (Fin 2) (Fin 2) k),
     mem_diagramEndSubalgebra_iff.mpr fun u v e ↦ by
       cases u <;> cases v
       · exact PEmpty.elim e
       · apply LinearMap.ext
         intro (x : k)
         funext (i : Fin 2)
         have hm10 : (M : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := M.2 (by decide)
         fin_cases i <;>
           simp [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct,
             Pi.single_apply, hm10, mul_comm]
       · exact PEmpty.elim e
       · exact PEmpty.elim e⟩
  left_inv η := by
    apply Subtype.ext
    funext v
    cases v
    · apply LinearMap.ext
      intro (x : k)
      have hcomm := LinearMap.congr_fun
        (mem_diagramEndSubalgebra_iff.mp η.2 (TauCeti.Quiver.Kronecker.arrow PUnit.unit)) (1 : k)
      have happ : η.1 .src 1 = (η.1 .tgt (Pi.single 0 1)) 0 := by
        simpa [Pi.single_apply] using congrFun hcomm 0
      have hx : η.1 .src x = η.1 .src 1 * x := by
        simpa [mul_comm] using (η.1 .src).map_smul x 1
      simp [hx, happ, LinearMap.toMatrixAlgEquiv'_apply]
    · exact (LinearMap.toMatrixAlgEquiv' (R := k) (n := Fin 2)).symm_apply_apply (η.1 .tgt)
  right_inv M := Subtype.ext <|
    (LinearMap.toMatrixAlgEquiv' (R := k) (n := Fin 2)).apply_symm_apply
      (M : Matrix (Fin 2) (Fin 2) k)
  map_mul' η₁ η₂ := Subtype.ext <|
    (LinearMap.toMatrixAlgEquiv' (R := k) (n := Fin 2)).map_mul (η₁.1 .tgt) (η₂.1 .tgt)
  map_add' η₁ η₂ := Subtype.ext <|
    (LinearMap.toMatrixAlgEquiv' (R := k) (n := Fin 2)).map_add (η₁.1 .tgt) (η₂.1 .tgt)
  commutes' r := Subtype.ext <|
    (LinearMap.toMatrixAlgEquiv' (R := k) (n := Fin 2)).commutes r

@[simp]
theorem mixedDiagramEndAlgEquiv_apply_coe
    (η : diagramEndSubalgebra k (mixedExtensionDiagram k)) :
    (mixedDiagramEndAlgEquiv k η : Matrix (Fin 2) (Fin 2) k) =
      LinearMap.toMatrixAlgEquiv' (η.1 .tgt) :=
  (rfl)

/-- The diagram endomorphism algebra of `mixedExtensionDiagram k` has `k`-dimension `3`. -/
theorem finrank_mixedDiagramEnd :
    Module.finrank k (diagramEndSubalgebra k (mixedExtensionDiagram k)) = 3 := by
  rw [(mixedDiagramEndAlgEquiv k).toLinearEquiv.finrank_eq]
  exact TauCeti.Quiver.Kronecker.finrank_blockTriangularSubalgebra_eq_three k

/-- The 3-dimensional diagram endomorphism algebra of `mixedExtensionDiagram k` is **not** a
semisimple ring, because its upper-triangular off-diagonal ideal is nonzero and square-zero. -/
theorem not_isSemisimpleRing_mixedDiagramEnd :
    ¬ IsSemisimpleRing (diagramEndSubalgebra k (mixedExtensionDiagram k)) := by
  intro hss
  have htri : IsSemisimpleRing (Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)) :=
    (mixedDiagramEndAlgEquiv k).toRingEquiv.isSemisimpleRing
  let S := Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)
  let E01 : S := ⟨Matrix.single 0 1 (1 : k), Matrix.blockTriangular_single (by decide) 1⟩
  have hnil : ∀ x ∈ Submodule.span S ({E01} : Set S), IsNilpotent x := by
    intro x hx
    rw [Submodule.mem_span_singleton] at hx
    obtain ⟨m, rfl⟩ := hx
    refine ⟨2, Subtype.ext <| ?_⟩
    ext i j
    have hm10 : (m : Matrix (Fin 2) (Fin 2) k) 1 0 = 0 := m.2 (by decide)
    fin_cases i <;> fin_cases j <;>
      simp [E01, pow_two, Matrix.mul_apply, Fin.sum_univ_two, hm10]
  have hbot : Submodule.span S ({E01} : Set S) = ⊥ :=
    Submodule.eq_bot_of_forall_isNilpotent hnil
  have hmem : E01 ∈ Submodule.span S ({E01} : Set S) := Submodule.mem_span_singleton_self E01
  rw [hbot, Submodule.mem_bot] at hmem
  have hzero : (E01 : Matrix (Fin 2) (Fin 2) k) 0 1 = 0 := by rw [hmem]; rfl
  simp [E01] at hzero

end MixedExtensionWitness

end PaperLib.CategoryTheory
