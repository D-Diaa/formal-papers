module

public import PaperLib.AlgebraicGeometry.Motives.NoriDiagram.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Finite
public import TauCeti.Algebra.HopfAlgebra.FiniteDual.Basic

import TauCeti.Algebra.Coalgebra.Comodule.Convolution.Module

/-!
# Nori's Diagram Endomorphism Coalgebra, Functoriality, and Canonical Lift

For any quiver `V` with finite vertex set and representation `T : Prefunctor V (ModuleCat k)` with
finite-dimensional fibers over a field `k`, this file constructs Nori's dual diagram endomorphism
coalgebra `PaperLib.CategoryTheory.noriCoalgebra` and finite diagram category
`PaperLib.CategoryTheory.noriDiagramCat`, proves covariant functoriality along quiver morphisms
(`PaperLib.CategoryTheory.noriCoalgebraMap`, `PaperLib.CategoryTheory.noriDiagramMapFunctor`),
and constructs the canonical comodule diagram factorization
`PaperLib.CategoryTheory.noriDiagramLift` through `PaperLib.CategoryTheory.noriDiagramCat`.

## Main declarations

* `PaperLib.CategoryTheory.noriCoalgebra`, `PaperLib.CategoryTheory.noriDiagramCat`: Nori's diagram
  endomorphism coalgebra `TauCeti.ConvolutionDual k (diagramEndSubalgebra k T)` and its abelian
  category of finite-dimensional right comodules `TauCeti.FGComoduleCat k (noriCoalgebra k T)`.
* `PaperLib.CategoryTheory.noriCoalgebraMap`, `PaperLib.CategoryTheory.noriDiagramMapFunctor`,
  `PaperLib.CategoryTheory.instAdditiveNoriDiagramMapFunctor`,
  `PaperLib.CategoryTheory.instLinearNoriDiagramMapFunctor`,
  `PaperLib.CategoryTheory.instPreservesFiniteLimitsNoriDiagramMapFunctor`,
  `PaperLib.CategoryTheory.instPreservesFiniteColimitsNoriDiagramMapFunctor`,
  `PaperLib.CategoryTheory.noriDiagramMapFunctor_id`,
  `PaperLib.CategoryTheory.noriDiagramMapFunctor_forget₂`: covariant coalgebra functoriality
  `noriCoalgebra k (Φ ⋙q T) →ₗc[k] noriCoalgebra k T` and the induced exact `k`-linear functor on
  `TauCeti.FGComoduleCat` commuting strictly with `forget₂` to `ModuleCat k`.
* `PaperLib.CategoryTheory.diagramEndConvDualAlgEquiv`,
  `PaperLib.CategoryTheory.noriVertexComodule`,
  `PaperLib.CategoryTheory.tensorComponent_noriVertexComodule`,
  `PaperLib.CategoryTheory.noriVertexObj`, `PaperLib.CategoryTheory.noriArrowHom`,
  `PaperLib.CategoryTheory.noriDiagramLift`, `PaperLib.CategoryTheory.noriDiagramLift_forget₂`:
  double-dual identification
  `diagramEndSubalgebra k T ≃ₐ[k] WithConv (Module.Dual k (noriCoalgebra k T))` and canonical
  factorization of `T` through `noriDiagramCat k T`.
-/

public section

open scoped TensorProduct
open CategoryTheory CategoryTheory.Limits TauCeti WithConv TensorProduct

namespace PaperLib.CategoryTheory

universe u v v₁ v₂ v₃ w z

/-! ### Finite-Algebra Convolution Dual Helpers -/

section FiniteAlgebraConvDual

variable (k : Type u) [Field k]

private noncomputable def convDualPrecompLinear {A : Type v₁} {B : Type v₂}
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] (f : A →ₐ[k] B) :
    ConvolutionDual k B →ₗ[k] ConvolutionDual k A :=
  (WithConv.linearEquiv k (Module.Dual k A)).symm.toLinearMap ∘ₗ f.toLinearMap.dualMap ∘ₗ
    (WithConv.linearEquiv k (Module.Dual k B)).toLinearMap

@[simp]
private theorem convDualPrecompLinear_apply {A : Type v₁} {B : Type v₂} [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (f : A →ₐ[k] B) (φ : ConvolutionDual k B) (x : A) :
    (convDualPrecompLinear k f φ).ofConv x = φ.ofConv (f x) := rfl

private noncomputable def convDualCoalgHom {A : Type v₁} {B : Type v₂} [Ring A] [Algebra k A]
    [FiniteDimensional k A] [Ring B] [Algebra k B] [FiniteDimensional k B] (f : A →ₐ[k] B) :
    ConvolutionDual k B →ₗc[k] ConvolutionDual k A where
  __ := convDualPrecompLinear k f
  counit_comp := by ext φ; simp [ConvolutionDual.counit_apply]
  map_comp_comul := by
    ext φ
    refine (ConvolutionDual.dualDistribEquiv k A).injective (TensorProduct.ext' fun x y ↦ ?_)
    have htensor (z : ConvolutionDual k B ⊗[k] ConvolutionDual k B) :
        ConvolutionDual.dualDistribEquiv k A
          (TensorProduct.map (convDualPrecompLinear k f) (convDualPrecompLinear k f) z)
          (x ⊗ₜ[k] y) =
        ConvolutionDual.dualDistribEquiv k B z (f x ⊗ₜ[k] f y) := by
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ =>
          simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hz₁ hz₂
      | tmul α β => simp
    simp only [LinearMap.comp_apply]
    rw [htensor, ConvolutionDual.dualDistribEquiv_comul_apply,
      ConvolutionDual.dualDistribEquiv_comul_apply]
    simp

private noncomputable def convDoubleDualLinearEquiv (A : Type v)
    [Ring A] [Algebra k A] [FiniteDimensional k A] :
    A ≃ₗ[k] WithConv (Module.Dual k (ConvolutionDual k A)) :=
  (Module.evalEquiv k A).trans ((WithConv.linearEquiv k (Module.Dual k A)).dualMap.trans
    (WithConv.linearEquiv k (Module.Dual k (ConvolutionDual k A))).symm)

@[simp]
private theorem convDoubleDualLinearEquiv_apply {A : Type v} [Ring A] [Algebra k A]
    [FiniteDimensional k A] (x : A) (φ : ConvolutionDual k A) :
    (convDoubleDualLinearEquiv k A x).ofConv φ = φ.ofConv x := rfl

private noncomputable def convDoubleDualAlgEquiv (A : Type v)
    [Ring A] [Algebra k A] [FiniteDimensional k A] :
    A ≃ₐ[k] WithConv (Module.Dual k (ConvolutionDual k A)) :=
  AlgEquiv.ofLinearEquiv (convDoubleDualLinearEquiv k A)
    (WithConv.ofConv_injective <| by ext φ; simp [ConvolutionDual.counit_apply])
    (fun x y ↦ WithConv.ofConv_injective <| by
      ext φ
      rw [convDoubleDualLinearEquiv_apply, ← ConvolutionDual.dualDistribEquiv_comul_apply k A φ x y,
        LinearMap.convMul_apply]
      generalize Coalgebra.comul (R := k) φ = z
      induction z using TensorProduct.inductionOn with
      | add z₁ z₂ hz₁ hz₂ =>
          simpa only [map_add, LinearMap.add_apply] using congrArg₂ (· + ·) hz₁ hz₂
      | tmul α β => simp)

@[simp]
private theorem convDoubleDualAlgEquiv_apply {A : Type v} [Ring A] [Algebra k A]
    [FiniteDimensional k A] (x : A) (φ : ConvolutionDual k A) :
    (convDoubleDualAlgEquiv k A x).ofConv φ = φ.ofConv x := rfl

@[simp]
private theorem convDoubleDualAlgEquiv_symm_apply {A : Type v}
    [Ring A] [Algebra k A] [FiniteDimensional k A]
    (Φ : WithConv (Module.Dual k (ConvolutionDual k A))) (φ : ConvolutionDual k A) :
    φ.ofConv ((convDoubleDualAlgEquiv k A).symm Φ) = Φ.ofConv φ := by
  rw [← convDoubleDualAlgEquiv_apply]
  simp

@[implicit_reducible]
private noncomputable def comoduleOfAlgAction {A : Type v}
    [Ring A] [Algebra k A] [FiniteDimensional k A] {M : Type z} [AddCommGroup M] [Module k M]
    (α : A →ₐ[k] Module.End k M) : Comodule k (ConvolutionDual k A) M :=
  Comodule.ofConvolutionAction (α.comp (convDoubleDualAlgEquiv k A).symm.toAlgHom)

private theorem tensorComponent_comoduleOfAlgAction {A : Type v}
    [Ring A] [Algebra k A] [FiniteDimensional k A] {M : Type z} [AddCommGroup M] [Module k M]
    (α : A →ₐ[k] Module.End k M) (Φ : Module.Dual k (ConvolutionDual k A)) (m : M) :
    LinearMap.tensorComponent Φ ((comoduleOfAlgAction k α).coact m) =
      α ((convDoubleDualAlgEquiv k A).symm (toConv Φ)) m := by
  rw [comoduleOfAlgAction, Comodule.tensorComponent_ofConvolutionAction]
  rfl

private noncomputable def comoduleHomOfAlgIntertwine {A : Type v}
    [Ring A] [Algebra k A] [FiniteDimensional k A]
    {M N : Type z} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (α : A →ₐ[k] Module.End k M) (β : A →ₐ[k] Module.End k N)
    (f : M →ₗ[k] N) (hf : ∀ a : A, f.comp (α a) = (β a).comp f) :
    let _ : Comodule k (ConvolutionDual k A) M := comoduleOfAlgAction k α
    let _ : Comodule k (ConvolutionDual k A) N := comoduleOfAlgAction k β
    Comodule.Hom k (ConvolutionDual k A) M N :=
  let _ : Comodule k (ConvolutionDual k A) M := comoduleOfAlgAction k α
  let _ : Comodule k (ConvolutionDual k A) N := comoduleOfAlgAction k β
  let _ : Module (WithConv (Module.Dual k (ConvolutionDual k A))) M := Comodule.convolutionModule
  let _ : Module (WithConv (Module.Dual k (ConvolutionDual k A))) N := Comodule.convolutionModule
  LinearMap.toComoduleHom
    { toFun := f
      map_add' := f.map_add
      map_smul' := fun Φ m ↦ by
        rw [Comodule.convolutionModule_smul, Comodule.convolutionModule_smul]
        change f (LinearMap.tensorComponent Φ.ofConv ((comoduleOfAlgAction k α).coact m)) =
          LinearMap.tensorComponent Φ.ofConv ((comoduleOfAlgAction k β).coact (f m))
        rw [tensorComponent_comoduleOfAlgAction, tensorComponent_comoduleOfAlgAction]
        exact LinearMap.congr_fun (hf ((convDoubleDualAlgEquiv k A).symm (toConv Φ.ofConv))) m }

@[simp]
private theorem comoduleHomOfAlgIntertwine_toLinearMap {A : Type v}
    [Ring A] [Algebra k A] [FiniteDimensional k A]
    {M N : Type z} [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (α : A →ₐ[k] Module.End k M) (β : A →ₐ[k] Module.End k N)
    (f : M →ₗ[k] N) (hf : ∀ a : A, f.comp (α a) = (β a).comp f) :
    (let _ : Comodule k (ConvolutionDual k A) M := comoduleOfAlgAction k α
     let _ : Comodule k (ConvolutionDual k A) N := comoduleOfAlgAction k β
     (comoduleHomOfAlgIntertwine k α β f hf).toLinearMap) = f := by
  let _ : Comodule k (ConvolutionDual k A) M := comoduleOfAlgAction k α
  let _ : Comodule k (ConvolutionDual k A) N := comoduleOfAlgAction k β
  let _ : Module (WithConv (Module.Dual k (ConvolutionDual k A))) M := Comodule.convolutionModule
  let _ : Module (WithConv (Module.Dual k (ConvolutionDual k A))) N := Comodule.convolutionModule
  ext m
  exact LinearMap.toComoduleHom_apply _ m

private theorem forget₂_moduleCat_of_eq {C : Type w} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (M : ModuleCat.{z} k) [Comodule k C M] [FiniteDimensional k M] :
    (forget₂ (FGComoduleCat.{u, w, z} k C) (ModuleCat.{z} k)).obj (FGComoduleCat.of M) = M := by
  change (ModuleCat.equivalenceSemimoduleCat (R := k)).inverse.obj (SemimoduleCat.of k M) = M
  rcases M with ⟨carrier, iA, iM⟩
  dsimp [ModuleCat.equivalenceSemimoduleCat, ModuleCat.of]
  congr 1
  exact AddCommGroup.ext rfl

private theorem prefunctor_ext_of_forget₂ {V : Type v} [Quiver V]
    {C : Type*} [AddCommGroup C] [Module k C] [Coalgebra k C]
    (T : Prefunctor V (ModuleCat.{z} k))
    (L : Prefunctor V (FGComoduleCat.{u, _, z} k C))
    (hL_obj : ∀ v : V,
      (L ⋙q (forget₂ (FGComoduleCat k C) (ModuleCat.{z} k)).toPrefunctor).obj v = T.obj v)
    (hL_coe : ∀ v : V,
      ((L ⋙q (forget₂ (FGComoduleCat k C) (ModuleCat.{z} k)).toPrefunctor).obj v : Type z) =
        T.obj v)
    (hL_map : ∀ ⦃u v : V⦄ (e : u ⟶ v)
      (m : (L ⋙q (forget₂ (FGComoduleCat k C) (ModuleCat.{z} k)).toPrefunctor).obj u),
      Eq.mp (hL_coe v)
        (((L ⋙q (forget₂ (FGComoduleCat k C) (ModuleCat.{z} k)).toPrefunctor).map e).hom m) =
        (T.map e).hom (Eq.mp (hL_coe u) m)) :
    L ⋙q (forget₂ (FGComoduleCat k C) (ModuleCat.{z} k)).toPrefunctor = T := by
  refine Prefunctor.ext hL_obj fun u v e ↦ ?_
  apply ModuleCat.hom_ext
  ext m
  have hrec : ∀ {M₁ M₂ N₁ N₂ : ModuleCat.{z} k}
      (hM : M₁ = M₂) (hN : N₁ = N₂) (hM' : (M₁ : Type z) = M₂) (hN' : (N₁ : Type z) = N₂)
      (g : M₂ ⟶ N₂) (x : M₁),
      (Eq.recOn hN.symm (Eq.recOn hM.symm g) : M₁ ⟶ N₁).hom x =
        Eq.mp hN'.symm (g.hom (Eq.mp hM' x)) := by
    intro M₁ M₂ N₁ N₂ hM hN hM' hN' g x
    subst hM hN
    rfl
  rw [hrec (hL_obj u) (hL_obj v) (hL_coe u) (hL_coe v) (T.map e) m, ← hL_map e m]
  simp

end FiniteAlgebraConvDual

/-! ### Nori's Diagram Endomorphism Coalgebra, Functoriality, and Canonical Lift -/

section NoriCoalgebra

variable (k : Type u) [Field k]

/-- Over a field `k`, for any quiver `V` with finite vertex set and any representation
`T : Prefunctor V (ModuleCat k)` with finite-dimensional fibers, `diagramEndSubalgebra k T` is
finite-dimensional over `k`. -/
instance instFiniteDimensionalDiagramEndSubalgebra {V : Type v} [Quiver V] [Finite V]
    (T : Prefunctor V (ModuleCat.{z} k)) [∀ v : V, FiniteDimensional k (T.obj v)] :
    FiniteDimensional k (diagramEndSubalgebra k T) :=
  moduleFinite_diagramEndSubalgebra_of_projective k T

/-- Over a field `k`, `diagramEndSubalgebra k T` is projective as a `k`-vector space. -/
instance instProjectiveDiagramEndSubalgebra {V : Type v} [Quiver V]
    (T : Prefunctor V (ModuleCat.{z} k)) :
    Module.Projective k (diagramEndSubalgebra k T) :=
  Module.Projective.of_basis (Module.Basis.ofVectorSpace k (diagramEndSubalgebra k T))

/-- Nori's diagram endomorphism coalgebra `C_k(D, T) := Hom_k(E_k(D, T), k)` attached to a quiver
representation `T : Prefunctor V (ModuleCat k)` over a field `k`, realized via
`TauCeti.ConvolutionDual` so that whenever `V` is finite and each `T.obj v` is finite-dimensional
over `k`, it carries the transposed `k`-coalgebra structure automatically. -/
abbrev noriCoalgebra {V : Type v} [Quiver V] (T : Prefunctor V (ModuleCat.{z} k)) : Type _ :=
  TauCeti.ConvolutionDual k (diagramEndSubalgebra k T)

/-- Nori's finite diagram category `𝒞_k(D, T)` of finite-dimensional right comodules over
`noriCoalgebra k T` with carriers in universe `z`, inheriting its abelian structure and exact
forgetful functor `forget₂ _ (ModuleCat k)` from `TauCeti.FGComoduleCat`. -/
abbrev noriDiagramCat {V : Type v} [Quiver V] [Finite V]
    (T : Prefunctor V (ModuleCat.{z} k)) [∀ v : V, FiniteDimensional k (T.obj v)] : Type _ :=
  TauCeti.FGComoduleCat.{u, max u v z, z} k (noriCoalgebra k T)

/-- Precomposing a fiberwise finite-dimensional quiver representation `T` with a quiver morphism
`Φ` preserves finite-dimensionality at every vertex. -/
scoped instance instFiniteDimensionalPrefunctorCompObj {V₁ : Type v₁} [Quiver V₁]
    {V₂ : Type v₂} [Quiver V₂] (Φ : Prefunctor V₁ V₂)
    (T : Prefunctor V₂ (ModuleCat.{z} k)) [∀ v : V₂, FiniteDimensional k (T.obj v)]
    (v : V₁) : FiniteDimensional k ((Φ ⋙q T).obj v) :=
  inferInstanceAs (FiniteDimensional k (T.obj (Φ.obj v)))

section CoalgebraFunctoriality

variable {V₁ : Type v₁} [Quiver V₁] [Finite V₁]
variable {V₂ : Type v₂} [Quiver V₂] [Finite V₂]
variable {V₃ : Type v₃} [Quiver V₃] [Finite V₃]

/-- Covariant `k`-coalgebra homomorphism `noriCoalgebra k (Φ ⋙q T) →ₗc[k] noriCoalgebra k T`
obtained by transposing contravariant restriction `diagramEndRestrictAlgHom k T Φ`. -/
noncomputable def noriCoalgebraMap (T : Prefunctor V₂ (ModuleCat.{z} k))
    [∀ v : V₂, FiniteDimensional k (T.obj v)] (Φ : Prefunctor V₁ V₂) :
    noriCoalgebra k (Φ ⋙q T) →ₗc[k] noriCoalgebra k T :=
  convDualCoalgHom k (diagramEndRestrictAlgHom k T Φ)

/-- Explicit evaluation formula for `noriCoalgebraMap`. -/
@[simp, grind =]
theorem noriCoalgebraMap_apply (T : Prefunctor V₂ (ModuleCat.{z} k))
    [∀ v : V₂, FiniteDimensional k (T.obj v)] (Φ : Prefunctor V₁ V₂)
    (φ : noriCoalgebra k (Φ ⋙q T)) (η : diagramEndSubalgebra k T) :
    (noriCoalgebraMap k T Φ φ).ofConv η = φ.ofConv (diagramEndRestrictAlgHom k T Φ η) :=
  (rfl)

/-- Coalgebra functoriality sends the identity prefunctor to the identity coalgebra morphism. -/
@[simp]
theorem noriCoalgebraMap_id (T : Prefunctor V₁ (ModuleCat.{z} k))
    [∀ v : V₁, FiniteDimensional k (T.obj v)] :
    noriCoalgebraMap k T (Prefunctor.id V₁) = CoalgHom.id k (noriCoalgebra k T) := by
  apply CoalgHom.ext
  intro φ
  apply WithConv.ofConv_injective
  ext η
  rw [noriCoalgebraMap_apply, diagramEndRestrictAlgHom_id]
  rfl

/-- Coalgebra functoriality preserves composition of quiver prefunctors covariantly:
`C_k(Φ ⋙q Ψ) = C_k(Ψ) ∘ C_k(Φ)`. -/
theorem noriCoalgebraMap_comp (T : Prefunctor V₃ (ModuleCat.{z} k))
    [∀ v : V₃, FiniteDimensional k (T.obj v)]
    (Φ : Prefunctor V₁ V₂) (Ψ : Prefunctor V₂ V₃) :
    noriCoalgebraMap k T (Φ ⋙q Ψ) =
      (noriCoalgebraMap k T Ψ).comp (noriCoalgebraMap k (Ψ ⋙q T) Φ) := by
  apply CoalgHom.ext
  intro φ
  apply WithConv.ofConv_injective
  ext η
  exact congrArg φ.ofConv (DFunLike.congr_fun (diagramEndRestrictAlgHom_comp k T Φ Ψ) η)

section DiagramMapFunctor

variable (T : Prefunctor V₂ (ModuleCat.{z} k)) [∀ v : V₂, FiniteDimensional k (T.obj v)]
variable (Φ : Prefunctor V₁ V₂)

/-- Exact `k`-linear functor between Nori's finite diagram categories induced by corestriction along
`noriCoalgebraMap k T Φ`. -/
@[expose]
noncomputable def noriDiagramMapFunctor : noriDiagramCat k (Φ ⋙q T) ⥤ noriDiagramCat k T :=
  FGComoduleCat.corestrict (noriCoalgebraMap k T Φ)

/-- Explicit definition of `noriDiagramMapFunctor` as `FGComoduleCat.corestrict`. -/
theorem noriDiagramMapFunctor_def :
    noriDiagramMapFunctor k T Φ = FGComoduleCat.corestrict (noriCoalgebraMap k T Φ) := (rfl)

/-- The induced functor `noriDiagramMapFunctor k T Φ` is additive. -/
instance instAdditiveNoriDiagramMapFunctor : (noriDiagramMapFunctor k T Φ).Additive := by
  rw [noriDiagramMapFunctor_def]; infer_instance

/-- The induced functor `noriDiagramMapFunctor k T Φ` is `k`-linear. -/
instance instLinearNoriDiagramMapFunctor : (noriDiagramMapFunctor k T Φ).Linear k := by
  rw [noriDiagramMapFunctor_def]; infer_instance

/-- The induced functor `noriDiagramMapFunctor k T Φ` preserves all finite limits. -/
instance instPreservesFiniteLimitsNoriDiagramMapFunctor :
    PreservesFiniteLimits (noriDiagramMapFunctor k T Φ) := by
  rw [noriDiagramMapFunctor_def]; infer_instance

/-- The induced functor `noriDiagramMapFunctor k T Φ` preserves all finite colimits. -/
instance instPreservesFiniteColimitsNoriDiagramMapFunctor :
    PreservesFiniteColimits (noriDiagramMapFunctor k T Φ) := by
  rw [noriDiagramMapFunctor_def]; infer_instance

@[simp]
theorem noriDiagramMapFunctor_obj_coe (M : noriDiagramCat k (Φ ⋙q T)) :
    ((noriDiagramMapFunctor k T Φ).obj M : Type z) = M := (rfl)

@[simp]
theorem noriDiagramMapFunctor_obj_coact (M : noriDiagramCat k (Φ ⋙q T)) :
    Comodule.coact (R := k) (C := noriCoalgebra k T)
        (M := (noriDiagramMapFunctor k T Φ).obj M) =
      Comodule.corestrictCoact (R := k) (C := noriCoalgebra k (Φ ⋙q T))
        (D := noriCoalgebra k T) (M := M) (noriCoalgebraMap k T Φ) := (rfl)

@[simp]
theorem noriDiagramMapFunctor_map_toLinearMap {M N : noriDiagramCat k (Φ ⋙q T)} (g : M ⟶ N) :
    (((noriDiagramMapFunctor k T Φ).map g).hom).toLinearMap = g.hom.toLinearMap := (rfl)

@[simp]
theorem noriDiagramMapFunctor_map_apply {M N : noriDiagramCat k (Φ ⋙q T)} (g : M ⟶ N) (m : M) :
    (noriDiagramMapFunctor k T Φ).map g m = g m := (rfl)

/-- The induced functor `noriDiagramMapFunctor k T Φ` is `k`-linear, preserves finite limits and
colimits (`instLinearNoriDiagramMapFunctor`, `instPreservesFiniteLimitsNoriDiagramMapFunctor`,
`instPreservesFiniteColimitsNoriDiagramMapFunctor`), and commutes strictly with `forget₂` to
`ModuleCat k`. -/
theorem noriDiagramMapFunctor_forget₂ :
    noriDiagramMapFunctor k T Φ ⋙ forget₂ (noriDiagramCat k T) (ModuleCat.{z} k) =
      forget₂ (noriDiagramCat k (Φ ⋙q T)) (ModuleCat.{z} k) := (rfl)

end DiagramMapFunctor

private theorem fgComoduleCat_eqToHom_conj {C : Type*} [AddCommGroup C] [Module k C]
    [Coalgebra k C] {X₁ X₂ Y₁ Y₂ : FGComoduleCat.{u, _, z} k C}
    (hX : X₁ = X₂) (hY : Y₂ = Y₁) (hXc : (X₁ : Type z) = X₂) (hYc : (Y₁ : Type z) = Y₂)
    (g : X₂ ⟶ Y₂) (a : X₁) :
    (eqToHom hX ≫ g ≫ eqToHom hY).hom a = Eq.mp hYc.symm (g.hom (Eq.mp hXc a)) := by
  subst hX hY; rfl

/-- Along the identity quiver prefunctor, `noriDiagramMapFunctor` is the identity functor on
`noriDiagramCat k T`. -/
@[simp]
theorem noriDiagramMapFunctor_id (T : Prefunctor V₁ (ModuleCat.{z} k))
    [∀ v : V₁, FiniteDimensional k (T.obj v)] :
    noriDiagramMapFunctor k T (Prefunctor.id V₁) = 𝟭 (noriDiagramCat k T) := by
  rw [noriDiagramMapFunctor_def, noriCoalgebraMap_id]
  have hobj (X : noriDiagramCat k T) :
      (FGComoduleCat.corestrict (CoalgHom.id k (noriCoalgebra k T))).obj X = X := by
    ext : 1; rcases X with ⟨⟨M, σ⟩, _⟩
    change ComoduleCat.mk M (Comodule.Corestrict (CoalgHom.id k _) (M := M)) = ComoduleCat.mk M σ
    exact congrArg (ComoduleCat.mk M) (Comodule.ext (Comodule.corestrictCoact_id (R := k)))
  refine CategoryTheory.Functor.ext hobj fun X Y f ↦ InducedCategory.hom_ext <|
    Comodule.Hom.ext fun a ↦
      (fgComoduleCat_eqToHom_conj k (hobj X) (hobj Y).symm rfl rfl f a).symm

end CoalgebraFunctoriality

section CanonicalLift

variable {V : Type v} [Quiver V] [Finite V]
variable (T : Prefunctor V (ModuleCat.{z} k)) [∀ v : V, FiniteDimensional k (T.obj v)]

/-- Canonical `k`-algebra isomorphism `E_k(D, T) ≃ₐ[k] C_k(D, T)^∨` between the diagram
endomorphism algebra and the convolution dual algebra of Nori's coalgebra, given by double-dual
evaluation. -/
noncomputable def diagramEndConvDualAlgEquiv :
    diagramEndSubalgebra k T ≃ₐ[k] WithConv (Module.Dual k (noriCoalgebra k T)) :=
  convDoubleDualAlgEquiv k (diagramEndSubalgebra k T)

/-- Evaluation formula defining `diagramEndConvDualAlgEquiv`. -/
@[simp, grind =]
theorem diagramEndConvDualAlgEquiv_apply (η : diagramEndSubalgebra k T)
    (φ : noriCoalgebra k T) :
    (diagramEndConvDualAlgEquiv k T η).ofConv φ = φ.ofConv η :=
  (rfl)

@[simp, grind =]
theorem diagramEndConvDualAlgEquiv_symm_apply
    (Φ : WithConv (Module.Dual k (noriCoalgebra k T))) (φ : noriCoalgebra k T) :
    φ.ofConv ((diagramEndConvDualAlgEquiv k T).symm Φ) = Φ.ofConv φ :=
  convDoubleDualAlgEquiv_symm_apply k Φ φ

/-- The canonical right `noriCoalgebra k T`-comodule structure on the vertex space `T.obj v`,
transported from the vertex evaluation `diagramEndEvalAlgHom k T v` across
`diagramEndConvDualAlgEquiv k T`. -/
@[implicit_reducible]
noncomputable def noriVertexComodule (v : V) :
    Comodule k (noriCoalgebra k T) (T.obj v) :=
  comoduleOfAlgAction k (diagramEndEvalAlgHom k T v)

/-- Contracting the coaction of `noriVertexComodule k T v` against a functional `Φ` on
`noriCoalgebra k T` acts via `(diagramEndConvDualAlgEquiv k T).symm (toConv Φ)` at `v`. -/
theorem tensorComponent_noriVertexComodule (v : V)
    (Φ : Module.Dual k (noriCoalgebra k T)) (m : T.obj v) :
    LinearMap.tensorComponent Φ ((noriVertexComodule k T v).coact m) =
      diagramEndEvalAlgHom k T v ((diagramEndConvDualAlgEquiv k T).symm (toConv Φ)) m :=
  tensorComponent_comoduleOfAlgAction k (diagramEndEvalAlgHom k T v) Φ m

/-- The canonical finite-dimensional right `noriCoalgebra k T`-comodule object `T̃(v)` in
`noriDiagramCat k T` with underlying `k`-vector space `T.obj v`. -/
@[expose]
noncomputable def noriVertexObj (v : V) : noriDiagramCat k T :=
  let _ : Comodule k (noriCoalgebra k T) (T.obj v) := noriVertexComodule k T v
  FGComoduleCat.of (T.obj v)

@[simp]
theorem noriVertexObj_coe (v : V) :
    (noriVertexObj k T v : Type z) = T.obj v :=
  (rfl)

/-- For every arrow `e : u ⟶ v`, the underlying linear map `(T.map e).hom` is a morphism of right
`noriCoalgebra k T`-comodules `noriVertexObj k T u ⟶ noriVertexObj k T v`. -/
noncomputable def noriArrowHom {u v : V} (e : u ⟶ v) :
    noriVertexObj k T u ⟶ noriVertexObj k T v :=
  let _ : Comodule k (noriCoalgebra k T) (T.obj u) := noriVertexComodule k T u
  let _ : Comodule k (noriCoalgebra k T) (T.obj v) := noriVertexComodule k T v
  FGComoduleCat.ofHom
    (comoduleHomOfAlgIntertwine k
      (diagramEndEvalAlgHom k T u) (diagramEndEvalAlgHom k T v)
      (T.map e).hom (fun η ↦ diagramEndEvalAlgHom_commute η e))

@[simp]
theorem noriArrowHom_toLinearMap {u v : V} (e : u ⟶ v) :
    (noriArrowHom k T e).hom.toLinearMap = (T.map e).hom := by
  let _ : Comodule k (noriCoalgebra k T) (T.obj u) := noriVertexComodule k T u
  let _ : Comodule k (noriCoalgebra k T) (T.obj v) := noriVertexComodule k T v
  exact comoduleHomOfAlgIntertwine_toLinearMap k
    (diagramEndEvalAlgHom k T u) (diagramEndEvalAlgHom k T v)
    (T.map e).hom (fun η ↦ diagramEndEvalAlgHom_commute η e)

@[simp]
theorem noriArrowHom_apply {u v : V} (e : u ⟶ v) (m : T.obj u) :
    noriArrowHom k T e m = (T.map e).hom m := by
  change (noriArrowHom k T e).hom.toLinearMap m = (T.map e).hom m
  rw [noriArrowHom_toLinearMap]
  rfl

/-- Canonical comodule diagram lift `T̃ : Prefunctor V (noriDiagramCat k T)` of a finite quiver
representation `T : Prefunctor V (ModuleCat k)`. -/
@[expose]
noncomputable def noriDiagramLift : Prefunctor V (noriDiagramCat k T) where
  obj v := noriVertexObj k T v
  map e := noriArrowHom k T e

/-- Explicit object formula for `noriDiagramLift`. -/
@[simp]
theorem noriDiagramLift_obj (v : V) :
    (noriDiagramLift k T).obj v = noriVertexObj k T v :=
  (rfl)

/-- Explicit arrow formula for `noriDiagramLift`. -/
@[simp]
theorem noriDiagramLift_map {u v : V} (e : u ⟶ v) :
    (noriDiagramLift k T).map e = noriArrowHom k T e :=
  (rfl)

/-- Postcomposing `noriDiagramLift k T` with the forgetful fiber functor `forget₂ _ (ModuleCat k)`
recovers `T` on the nose. -/
@[simp]
theorem noriDiagramLift_forget₂ :
    noriDiagramLift k T ⋙q
        (forget₂ (noriDiagramCat k T) (ModuleCat.{z} k)).toPrefunctor = T :=
  prefunctor_ext_of_forget₂ k T (noriDiagramLift k T)
    (fun v ↦ by
      let _ : Comodule k (noriCoalgebra k T) (T.obj v) := noriVertexComodule k T v
      exact forget₂_moduleCat_of_eq k (T.obj v))
    (fun _ ↦ rfl)
    (fun _ _ e m ↦ by
      change (noriArrowHom k T e).hom.toLinearMap m = (T.map e).hom m
      rw [noriArrowHom_toLinearMap]
      rfl)

end CanonicalLift

end NoriCoalgebra

end PaperLib.CategoryTheory
