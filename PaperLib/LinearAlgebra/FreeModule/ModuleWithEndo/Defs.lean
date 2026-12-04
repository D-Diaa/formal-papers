module

public import Mathlib.CategoryTheory.Iso
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The Category of Modules with Endomorphism and Base Change

This module formalizes the category of modules equipped with a linear endomorphism over a
commutative ring and its scalar extension functor along commutative algebras:
1. The category `ModuleWithEndo R` of pairs $(M, f_M)$ consisting of an $R$-module $M$ and an
   $R$-linear endomorphism $f_M : M \to_R M$, with intertwining $R$-linear maps as morphisms,
   kernel submodules (`kerSubmodule`), and the rank-one objects `zeroEndo` and `idEndo`.
2. Categorical isomorphisms in `ModuleWithEndo R` induced by intertwining linear equivalences
   (`isoOfLinearEquiv`, `isoToLinearEquiv`).
3. The base-change functor `baseChange S` along a commutative $R$-algebra $S$, pure-tensor
   extensionality (`baseChangeObj_linearMap_ext_iff`, `baseChangeObj_hom_ext`), and canonical
   isomorphisms for identity base change (`baseChangeSelfIso`) and rank-one scalar and zero
   endomorphisms (`baseChangeScalarEndoIso`, `baseChangeZeroEndoIso`).

## Main declarations

- `ModuleWithEndo`, `ModuleWithEndo.Hom`, `ModuleWithEndo.instCategory`: category of $R$-modules
  equipped with an $R$-linear endomorphism.
- `ModuleWithEndo.zeroEndo`, `ModuleWithEndo.idEndo`, `ModuleWithEndo.kerSubmodule`: rank-one
  reference objects and kernel submodule.
- `ModuleWithEndo.isoOfLinearEquiv`, `ModuleWithEndo.isoToLinearEquiv`: correspondence between
  categorical isomorphisms and intertwining $R$-linear equivalences.
- `ModuleWithEndo.baseChangeObj`, `ModuleWithEndo.baseChangeMap`, `ModuleWithEndo.baseChange`,
  `ModuleWithEndo.baseChangeSelfIso`, `ModuleWithEndo.baseChangeScalarEndoIso`,
  `ModuleWithEndo.baseChangeZeroEndoIso`: base-change functor along a commutative $R$-algebra $S$
  and canonical base-change isomorphisms.
-/

public section

namespace PaperLib

section ModuleWithEndo

universe u

open TensorProduct CategoryTheory

/- An object of `ModuleWithEndo R` bundles a `Type u` module over `R : Type u`, so the structure
itself lives in `Type (u + 1)`. -/
/-- The category $\mathrm{Mod}_R^{\mathrm{end}}$ of $R$-modules equipped with a distinguished
$R$-linear endomorphism $f : M \to M$. -/
structure ModuleWithEndo (R : Type u) [CommRing R] : Type (u + 1) where
  /-- The underlying carrier type of the module. -/
  M : Type u
  /-- Additive commutative group structure on `M`. -/
  [addCommGroup : AddCommGroup M]
  /-- `R`-module structure on `M`. -/
  [module : Module R M]
  /-- The distinguished $R$-linear endomorphism of `M`. -/
  endo : M →ₗ[R] M

attribute [instance] ModuleWithEndo.addCommGroup ModuleWithEndo.module

namespace ModuleWithEndo

variable {R : Type u} [CommRing R]

/-- A morphism $(M_1, f_1) \to (M_2, f_2)$ in `ModuleWithEndo R` is an $R$-linear map
$g : M_1 \to M_2$ intertwining the endomorphisms: $g \circ f_1 = f_2 \circ g$. -/
@[ext]
structure Hom (X Y : ModuleWithEndo.{u} R) : Type u where
  /-- The underlying $R$-linear map. -/
  hom : X.M →ₗ[R] Y.M
  /-- Commutation with the distinguished endomorphisms: $g(f_X(x)) = f_Y(g(x))$. -/
  comm : hom.comp X.endo = Y.endo.comp hom := by aesop

namespace Hom

/-- The zero linear map defines a canonical default morphism between any two objects of
`ModuleWithEndo R`. -/
instance instInhabited (X Y : ModuleWithEndo.{u} R) : Inhabited (Hom X Y) :=
  ⟨{ hom := 0, comm := by simp }⟩

end Hom

/-- Category structure on `ModuleWithEndo R`. -/
instance instCategory : Category (ModuleWithEndo.{u} R) where
  Hom := Hom
  id _ := { hom := LinearMap.id, comm := rfl }
  comp f g :=
    { hom := g.hom.comp f.hom
      comm := by
        rw [LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm, LinearMap.comp_assoc] }

/-- The underlying linear map of the identity morphism in `ModuleWithEndo R` is `LinearMap.id`. -/
@[simp, grind =]
lemma id_hom (X : ModuleWithEndo.{u} R) : (𝟙 X : X ⟶ X).hom = LinearMap.id :=
  rfl

/-- The underlying linear map of a composition in `ModuleWithEndo R` is the composition of the
underlying linear maps. -/
@[simp, grind =]
lemma comp_hom {X Y Z : ModuleWithEndo.{u} R} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = g.hom.comp f.hom :=
  rfl

/-- Extensionality of morphisms in `ModuleWithEndo R` via their underlying linear maps. -/
@[ext]
lemma hom_ext {X Y : ModuleWithEndo.{u} R} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g :=
  Hom.ext h

/-- Pointwise intertwining identity for a morphism in `ModuleWithEndo R`. -/
lemma Hom.comm_apply {X Y : ModuleWithEndo.{u} R} (f : X ⟶ Y) (x : X.M) :
    f.hom (X.endo x) = Y.endo (f.hom x) :=
  LinearMap.congr_fun f.comm x

variable (R) in
/-- The rank-$1$ free $R$-module $R$ equipped with the zero endomorphism $0 : R \toₗ[R] R$. -/
abbrev zeroEndo : ModuleWithEndo.{u} R where
  M := R
  endo := 0

variable (R) in
/-- `ModuleWithEndo R` is inhabited by `zeroEndo R`. -/
instance instInhabited : Inhabited (ModuleWithEndo.{u} R) :=
  ⟨zeroEndo R⟩

variable (R) in
/-- Equational unfolding of `zeroEndo R`. -/
lemma zeroEndo_def : zeroEndo R = { M := R, endo := 0 } :=
  rfl

variable (R) in
/-- Underlying carrier of `zeroEndo R`. -/
lemma zeroEndo_M : (zeroEndo R).M = R :=
  rfl

variable (R) in
/-- Distinguished endomorphism of `zeroEndo R`. -/
@[simp, grind =]
lemma zeroEndo_endo : (zeroEndo R).endo = 0 :=
  rfl

variable (R) in
/-- The rank-$1$ free $R$-module $R$ equipped with the identity endomorphism
$\mathrm{id} : R \toₗ[R] R$. -/
abbrev idEndo : ModuleWithEndo.{u} R where
  M := R
  endo := LinearMap.id

variable (R) in
/-- Equational unfolding of `idEndo R`. -/
lemma idEndo_def : idEndo R = { M := R, endo := LinearMap.id } :=
  rfl

variable (R) in
/-- Underlying carrier of `idEndo R`. -/
lemma idEndo_M : (idEndo R).M = R :=
  rfl

variable (R) in
/-- Distinguished endomorphism of `idEndo R`. -/
@[simp, grind =]
lemma idEndo_endo : (idEndo R).endo = LinearMap.id :=
  rfl

/-- The kernel submodule $\ker(f_X) \subseteq X.M$ of the distinguished endomorphism of
$X \in \mathrm{Mod}_R^{\mathrm{end}}$. -/
@[expose]
def kerSubmodule (X : ModuleWithEndo.{u} R) : Submodule R X.M :=
  LinearMap.ker X.endo

/-- Equational unfolding of `kerSubmodule`. -/
lemma kerSubmodule_def (X : ModuleWithEndo.{u} R) :
    X.kerSubmodule = LinearMap.ker X.endo :=
  rfl

/-- Membership in `X.kerSubmodule` is equivalent to vanishing under `X.endo`. -/
@[simp, grind =]
lemma mem_kerSubmodule_iff (X : ModuleWithEndo.{u} R) (x : X.M) :
    x ∈ X.kerSubmodule ↔ X.endo x = 0 :=
  LinearMap.mem_ker

variable (R) in
/-- The kernel submodule of `zeroEndo R` is the whole module `⊤`. -/
@[simp, grind =]
lemma kerSubmodule_zeroEndo :
    (zeroEndo R).kerSubmodule = ⊤ :=
  LinearMap.ker_zero

variable (R) in
/-- The kernel submodule of `idEndo R` is the zero submodule `⊥`. -/
@[simp, grind =]
lemma kerSubmodule_idEndo :
    (idEndo R).kerSubmodule = ⊥ :=
  LinearMap.ker_id

/-- Construct an isomorphism in `ModuleWithEndo R` from an $R$-linear equivalence intertwining the
distinguished endomorphisms. -/
@[expose]
def isoOfLinearEquiv {X Y : ModuleWithEndo.{u} R} (e : X.M ≃ₗ[R] Y.M)
    (hcomm : e.toLinearMap.comp X.endo = Y.endo.comp e.toLinearMap) : X ≅ Y where
  hom :=
    { hom := e.toLinearMap
      comm := hcomm }
  inv :=
    { hom := e.symm.toLinearMap
      comm := LinearMap.ext fun y ↦
        e.injective (by simpa using (LinearMap.congr_fun hcomm (e.symm y)).symm) }
  hom_inv_id := Hom.ext (LinearMap.ext e.symm_apply_apply)
  inv_hom_id := Hom.ext (LinearMap.ext e.apply_symm_apply)

/-- Equational unfolding of `isoOfLinearEquiv`. -/
lemma isoOfLinearEquiv_def {X Y : ModuleWithEndo.{u} R} (e : X.M ≃ₗ[R] Y.M)
    (hcomm : e.toLinearMap.comp X.endo = Y.endo.comp e.toLinearMap) :
    isoOfLinearEquiv e hcomm =
      { hom := { hom := e.toLinearMap, comm := hcomm }
        inv :=
          { hom := e.symm.toLinearMap
            comm := LinearMap.ext fun y ↦
              e.injective (by simpa using (LinearMap.congr_fun hcomm (e.symm y)).symm) }
        hom_inv_id := Hom.ext (LinearMap.ext e.symm_apply_apply)
        inv_hom_id := Hom.ext (LinearMap.ext e.apply_symm_apply) } :=
  rfl

/-- Forward underlying linear map of `isoOfLinearEquiv`. -/
@[simp, grind =]
lemma isoOfLinearEquiv_hom_hom {X Y : ModuleWithEndo.{u} R} (e : X.M ≃ₗ[R] Y.M)
    (hcomm : e.toLinearMap.comp X.endo = Y.endo.comp e.toLinearMap) :
    (isoOfLinearEquiv e hcomm).hom.hom = e.toLinearMap :=
  rfl

/-- Inverse underlying linear map of `isoOfLinearEquiv`. -/
@[simp, grind =]
lemma isoOfLinearEquiv_inv_hom {X Y : ModuleWithEndo.{u} R} (e : X.M ≃ₗ[R] Y.M)
    (hcomm : e.toLinearMap.comp X.endo = Y.endo.comp e.toLinearMap) :
    (isoOfLinearEquiv e hcomm).inv.hom = e.symm.toLinearMap :=
  rfl

/-- Extract the underlying $R$-linear equivalence from an isomorphism in `ModuleWithEndo R`. -/
abbrev isoToLinearEquiv {X Y : ModuleWithEndo.{u} R} (e : X ≅ Y) : X.M ≃ₗ[R] Y.M :=
  LinearEquiv.ofLinearMap e.hom.hom e.inv.hom
    (congr_arg Hom.hom e.inv_hom_id) (congr_arg Hom.hom e.hom_inv_id)

/-- Equational unfolding of `isoToLinearEquiv`. -/
lemma isoToLinearEquiv_def {X Y : ModuleWithEndo.{u} R} (e : X ≅ Y) :
    isoToLinearEquiv e =
      LinearEquiv.ofLinearMap e.hom.hom e.inv.hom
        (congr_arg Hom.hom e.inv_hom_id) (congr_arg Hom.hom e.hom_inv_id) :=
  rfl

/-- Forward action of `isoToLinearEquiv e` on elements. -/
lemma isoToLinearEquiv_apply {X Y : ModuleWithEndo.{u} R} (e : X ≅ Y) (x : X.M) :
    isoToLinearEquiv e x = e.hom.hom x :=
  rfl

/-- Inverse action of `(isoToLinearEquiv e).symm` on elements. -/
lemma isoToLinearEquiv_symm_apply {X Y : ModuleWithEndo.{u} R} (e : X ≅ Y) (y : Y.M) :
    (isoToLinearEquiv e).symm y = e.inv.hom y :=
  rfl

/-- The linear equivalence underlying `e : X ≅ Y` intertwines `X.endo` and `Y.endo`. -/
lemma isoToLinearEquiv_endo {X Y : ModuleWithEndo.{u} R} (e : X ≅ Y) (x : X.M) :
    isoToLinearEquiv e (X.endo x) = Y.endo (isoToLinearEquiv e x) :=
  e.hom.comm_apply x

/-- Base change of an object $X \in \mathrm{Mod}_R^{\mathrm{end}}$ along a commutative $R$-algebra
$S$, yielding $(S \otimes_R X.M, \mathrm{id}_S \otimes f_X) \in \mathrm{Mod}_S^{\mathrm{end}}$. -/
noncomputable abbrev baseChangeObj (S : Type u) [CommRing S] [Algebra R S]
    (X : ModuleWithEndo.{u} R) : ModuleWithEndo.{u} S where
  M := S ⊗[R] X.M
  endo := AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) X.endo

/-- Equational unfolding of `baseChangeObj`. -/
lemma baseChangeObj_def (S : Type u) [CommRing S] [Algebra R S] (X : ModuleWithEndo.{u} R) :
    X.baseChangeObj S =
      { M := S ⊗[R] X.M
        endo := AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) X.endo } :=
  rfl

/-- Underlying carrier of `X.baseChangeObj S`. -/
lemma baseChangeObj_M (S : Type u) [CommRing S] [Algebra R S] (X : ModuleWithEndo.{u} R) :
    (X.baseChangeObj S).M = (S ⊗[R] X.M) :=
  rfl

/-- Distinguished endomorphism of `X.baseChangeObj S`. -/
lemma baseChangeObj_endo (S : Type u) [CommRing S] [Algebra R S] (X : ModuleWithEndo.{u} R) :
    (X.baseChangeObj S).endo = AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) X.endo :=
  rfl

/-- Evaluation of the base-changed endomorphism on a pure tensor $s \otimes x$. -/
lemma baseChangeObj_endo_tmul (S : Type u) [CommRing S] [Algebra R S]
    (X : ModuleWithEndo.{u} R) (s : S) (x : X.M) :
    (X.baseChangeObj S).endo (s ⊗ₜ[R] x) = s ⊗ₜ[R] X.endo x :=
  rfl

/-- Two $S$-linear maps out of the base-changed module $(S \otimes_R X).M$ are equal if and only if
they agree on all pure tensors $s \otimes x$. -/
lemma baseChangeObj_linearMap_ext_iff {S : Type u} [CommRing S] [Algebra R S]
    (X : ModuleWithEndo.{u} R) {N : Type*} [AddCommGroup N] [Module S N]
    {f g : (X.baseChangeObj S).M →ₗ[S] N} :
    f = g ↔ ∀ (s : S) (x : X.M), f (s ⊗ₜ[R] x) = g (s ⊗ₜ[R] x) := by
  let instMod : Module R N := Module.compHom N (algebraMap R S)
  have instTower : IsScalarTower R S N := IsScalarTower.of_compHom R S N
  exact ⟨fun h s x ↦ by rw [h], AlgebraTensorModule.ext⟩

/-- Two morphisms in `ModuleWithEndo S` out of `X.baseChangeObj S` are equal if their underlying
$S$-linear maps agree on all pure tensors $s \otimes x$. -/
lemma baseChangeObj_hom_ext {S : Type u} [CommRing S] [Algebra R S]
    {X : ModuleWithEndo.{u} R} {Y : ModuleWithEndo.{u} S}
    {f g : X.baseChangeObj S ⟶ Y}
    (h : ∀ (s : S) (x : X.M), f.hom (s ⊗ₜ[R] x) = g.hom (s ⊗ₜ[R] x)) : f = g :=
  Hom.ext ((baseChangeObj_linearMap_ext_iff X).mpr h)

/-- Base change of a morphism $f : X \to Y$ in `ModuleWithEndo R` along an $R$-algebra $S$. -/
@[expose]
noncomputable def baseChangeMap (S : Type u) [CommRing S] [Algebra R S]
    {X Y : ModuleWithEndo.{u} R} (f : X ⟶ Y) :
    X.baseChangeObj S ⟶ Y.baseChangeObj S where
  hom := AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) f.hom
  comm := AlgebraTensorModule.ext fun s x ↦ congr_arg (s ⊗ₜ[R] ·) (f.comm_apply x)

/-- Equational unfolding of `baseChangeMap`. -/
lemma baseChangeMap_def (S : Type u) [CommRing S] [Algebra R S]
    {X Y : ModuleWithEndo.{u} R} (f : X ⟶ Y) :
    baseChangeMap S f =
      { hom := AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) f.hom
        comm := AlgebraTensorModule.ext fun s x ↦ congr_arg (s ⊗ₜ[R] ·) (f.comm_apply x) } :=
  rfl

/-- Underlying $S$-linear map of `baseChangeMap S f`. -/
@[simp, grind =]
lemma baseChangeMap_hom (S : Type u) [CommRing S] [Algebra R S]
    {X Y : ModuleWithEndo.{u} R} (f : X ⟶ Y) :
    (baseChangeMap S f).hom = AlgebraTensorModule.map (LinearMap.id : S →ₗ[S] S) f.hom :=
  rfl

/-- Action of `baseChangeMap` on a pure tensor $s \otimes x$. -/
lemma baseChangeMap_hom_tmul (S : Type u) [CommRing S] [Algebra R S]
    {X Y : ModuleWithEndo.{u} R} (f : X ⟶ Y) (s : S) (x : X.M) :
    (baseChangeMap S f).hom (s ⊗ₜ[R] x) = s ⊗ₜ[R] f.hom x :=
  rfl

/-- The base-change functor $S \otimes_R - : \mathrm{Mod}_R^{\mathrm{end}} \to
\mathrm{Mod}_S^{\mathrm{end}}$. -/
@[expose]
noncomputable def baseChange (S : Type u) [CommRing S] [Algebra R S] :
    ModuleWithEndo.{u} R ⥤ ModuleWithEndo.{u} S where
  obj := baseChangeObj S
  map := baseChangeMap S
  map_id _ := Hom.ext <| AlgebraTensorModule.ext fun _ _ ↦ rfl
  map_comp _ _ := Hom.ext <| AlgebraTensorModule.ext fun _ _ ↦ rfl

/-- Equational unfolding of `baseChange`. -/
lemma baseChange_def (S : Type u) [CommRing S] [Algebra R S] :
    (baseChange S : ModuleWithEndo.{u} R ⥤ ModuleWithEndo.{u} S) =
      { obj := baseChangeObj S
        map := baseChangeMap S
        map_id := fun _ ↦ Hom.ext <| AlgebraTensorModule.ext fun _ _ ↦ rfl
        map_comp := fun _ _ ↦ Hom.ext <| AlgebraTensorModule.ext fun _ _ ↦ rfl } :=
  rfl

/-- Action of the `baseChange` functor on objects. -/
@[simp, grind =]
lemma baseChange_obj (S : Type u) [CommRing S] [Algebra R S] (X : ModuleWithEndo.{u} R) :
    (baseChange S).obj X = X.baseChangeObj S :=
  rfl

/-- Action of the `baseChange` functor on morphisms. -/
@[simp, grind =]
lemma baseChange_map (S : Type u) [CommRing S] [Algebra R S] {X Y : ModuleWithEndo.{u} R}
    (f : X ⟶ Y) : (baseChange S).map f = baseChangeMap S f :=
  rfl

/-- Base change of $X \in \mathrm{Mod}_R^{\mathrm{end}}$ along the identity algebra $R$ is
canonically isomorphic to $X$ via `TensorProduct.lid R X.M`. -/
@[expose]
noncomputable def baseChangeSelfIso (X : ModuleWithEndo.{u} R) :
    X.baseChangeObj R ≅ X :=
  isoOfLinearEquiv (TensorProduct.lid R X.M) (AlgebraTensorModule.ext fun _ _ ↦ by simp)

/-- Equational unfolding of `baseChangeSelfIso`. -/
lemma baseChangeSelfIso_def (X : ModuleWithEndo.{u} R) :
    baseChangeSelfIso X =
      isoOfLinearEquiv (TensorProduct.lid R X.M) (AlgebraTensorModule.ext fun _ _ ↦ by simp) :=
  rfl

/-- Underlying linear map of `(baseChangeSelfIso X).hom`. -/
@[simp, grind =]
lemma baseChangeSelfIso_hom_hom (X : ModuleWithEndo.{u} R) :
    (baseChangeSelfIso X).hom.hom = (TensorProduct.lid R X.M).toLinearMap :=
  rfl

/-- Underlying linear map of `(baseChangeSelfIso X).inv`. -/
@[simp, grind =]
lemma baseChangeSelfIso_inv_hom (X : ModuleWithEndo.{u} R) :
    (baseChangeSelfIso X).inv.hom = (TensorProduct.lid R X.M).symm.toLinearMap :=
  rfl

/-- Base change of an $R$-module with endomorphism along $R \to S$ commutes with rescaling the
endomorphism by an element $c \in R$ (acting on $S \otimes_R M$ via `algebraMap R S c`). -/
lemma baseChangeObj_smul_endo (S : Type u) [CommRing S] [Algebra R S]
    (X : ModuleWithEndo.{u} R) (c : R) :
    (({ M := X.M, endo := c • X.endo } : ModuleWithEndo.{u} R).baseChangeObj S).endo =
      (algebraMap R S c) • (X.baseChangeObj S).endo :=
  AlgebraTensorModule.ext fun _ _ ↦ by simp [Algebra.smul_def]

/-- Base change of `{ M := R, endo := c • LinearMap.id }` along a commutative $R$-algebra $S$ is
canonically isomorphic to `{ M := S, endo := (algebraMap R S c) • LinearMap.id }` via
`TensorProduct.AlgebraTensorModule.rid R S S`. -/
@[expose]
noncomputable def baseChangeScalarEndoIso (S : Type u) [CommRing S] [Algebra R S] (c : R) :
    ({ M := R, endo := c • LinearMap.id } : ModuleWithEndo.{u} R).baseChangeObj S ≅
      ({ M := S, endo := (algebraMap R S c) • LinearMap.id } : ModuleWithEndo.{u} S) :=
  isoOfLinearEquiv (TensorProduct.AlgebraTensorModule.rid R S S)
    (AlgebraTensorModule.ext fun _ _ ↦ by simp [Algebra.smul_def, mul_assoc])

/-- Equational unfolding of `baseChangeScalarEndoIso`. -/
lemma baseChangeScalarEndoIso_def (S : Type u) [CommRing S] [Algebra R S] (c : R) :
    baseChangeScalarEndoIso S c =
      isoOfLinearEquiv (TensorProduct.AlgebraTensorModule.rid R S S)
        (AlgebraTensorModule.ext fun _ _ ↦ by simp [Algebra.smul_def, mul_assoc]) :=
  rfl

/-- Forward action of `baseChangeScalarEndoIso` on pure tensors. -/
@[simp, grind =]
lemma baseChangeScalarEndoIso_hom_tmul (S : Type u) [CommRing S] [Algebra R S] (c : R)
    (s : S) (r : R) :
    (baseChangeScalarEndoIso S c).hom.hom (s ⊗ₜ[R] r) = r • s := by
  simp [baseChangeScalarEndoIso]

/-- Inverse action of `baseChangeScalarEndoIso`. -/
@[simp, grind =]
lemma baseChangeScalarEndoIso_inv_apply (S : Type u) [CommRing S] [Algebra R S] (c : R) (s : S) :
    (baseChangeScalarEndoIso S c).inv.hom s = s ⊗ₜ[R] 1 := by
  simp [baseChangeScalarEndoIso]

/-- Base change of `zeroEndo R` along a commutative $R$-algebra $S$ is canonically isomorphic to
`zeroEndo S` via `TensorProduct.AlgebraTensorModule.rid R S S`. -/
@[expose]
noncomputable def baseChangeZeroEndoIso (S : Type u) [CommRing S] [Algebra R S] :
    (zeroEndo R).baseChangeObj S ≅ zeroEndo S :=
  isoOfLinearEquiv (TensorProduct.AlgebraTensorModule.rid R S S)
    (AlgebraTensorModule.ext fun _ _ ↦ by simp)

/-- Equational unfolding of `baseChangeZeroEndoIso`. -/
lemma baseChangeZeroEndoIso_def (S : Type u) [CommRing S] [Algebra R S] :
    baseChangeZeroEndoIso (R := R) S =
      isoOfLinearEquiv (TensorProduct.AlgebraTensorModule.rid R S S)
        (AlgebraTensorModule.ext fun _ _ ↦ by simp) :=
  rfl

/-- Forward action of `baseChangeZeroEndoIso` on pure tensors. -/
@[simp, grind =]
lemma baseChangeZeroEndoIso_hom_tmul (S : Type u) [CommRing S] [Algebra R S] (s : S) (r : R) :
    (baseChangeZeroEndoIso S).hom.hom (s ⊗ₜ[R] r) = r • s := by
  simp [baseChangeZeroEndoIso]

/-- Inverse action of `baseChangeZeroEndoIso`. -/
@[simp, grind =]
lemma baseChangeZeroEndoIso_inv_apply (S : Type u) [CommRing S] [Algebra R S] (s : S) :
    (baseChangeZeroEndoIso S).inv.hom s = s ⊗ₜ[R] 1 := by
  simp [baseChangeZeroEndoIso]

end ModuleWithEndo

end ModuleWithEndo

end PaperLib
