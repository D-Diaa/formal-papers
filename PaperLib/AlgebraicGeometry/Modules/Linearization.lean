module

public import TauCeti.AlgebraicGeometry.GroupAction.InvariantOpen
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Quasicoherent
public import TauCeti.AlgebraicGeometry.Modules.Pullback.Sections

import TauCeti.AlgebraicGeometry.Modules.Pullback.Identity

/-!
# Group Linearizations on $\mathcal{O}_X$-Modules, Monoidal Structure, and Section Representations

Let $X$ be a scheme equipped with a left group action $\sigma \colon G \to \mathrm{Aut}(X)$
(satisfying $\sigma(g h) = \sigma(h) \gg \sigma(g)$ in `Scheme`). Extending Mumford's
$G$-linearizations from invertible sheaves to arbitrary objects of `X.Modules` defines the
preadditive category `AlgebraicGeometry.Scheme.Modules.EquivariantModule σ` of $G$-equivariant
$\mathcal{O}_X$-modules $(\mathcal{M}, \Phi)$, where
$\Phi_g \colon \sigma(g)^* \mathcal{M} \xrightarrow{\sim} \mathcal{M}$ ($g \in G$) satisfies
$\Phi_1 = \mathrm{can}_1$ and
$\Phi_{g h} = \Phi_h \circ \sigma(h)^*(\Phi_g) \circ \mathrm{can}_{h, g}$.

This foundational module constructs `Linearization σ M` and `EquivariantModule σ`, the preadditive
structure and faithful additive isomorphism-reflecting forgetful functor
`EquivariantModule.forget σ : EquivariantModule σ ⥤ X.Modules`, the monoidal unit and tensor
product operations with symmetry/associativity/unit isomorphisms, the additive equivariant pullback
functor along a $G$-equivariant scheme morphism, and the twisted
$\Gamma(U, \mathcal{O}_X)$-semilinear $G$-representations on $\Gamma(U, \mathcal{M})$ over
$G$-invariant opens $U \subseteq X$ together with functorial invariant section modules
$\Gamma(U, \mathcal{M})^G$. The abelian category structure, exactness of `forget`, line-bundle
embedding, and $\mathbb{A}^1_K$ translation witness build on this module in
`PaperLib.AlgebraicGeometry.Modules.Equivariant`.

## Main declarations

* `AlgebraicGeometry.Scheme.Modules.Linearization`, `Linearization.ofIso`, `Linearization.unit`,
  `Linearization.tensorProduct`, `Linearization.pullback`: $G$-linearizations on
  $\mathcal{O}_X$-modules and their transport, monoidal, and equivariant pullback operations.
* `AlgebraicGeometry.Scheme.Modules.EquivariantModule`, `EquivariantModule.Hom`,
  `EquivariantModule.instCategory`, `EquivariantModule.instPreadditive`,
  `EquivariantModule.forget`, `EquivariantModule.isIso_iff_isIso_hom`: the preadditive category of
  $G$-equivariant $\mathcal{O}_X$-modules and its faithful, additive, isomorphism-reflecting
  forgetful functor.
* `EquivariantModule.unit`, `EquivariantModule.tensorProduct`, `EquivariantModule.tensorHom`,
  `EquivariantModule.tensorProductBifunctor`, `EquivariantModule.tensorProductComm`,
  `EquivariantModule.tensorProductAssoc`, `EquivariantModule.tensorUnitLeftIso`,
  `EquivariantModule.tensorUnitRightIso`, `EquivariantModule.pullback`,
  `EquivariantModule.pullbackFunctor`, `EquivariantModule.pullbackFunctorCompForgetIso`: monoidal
  operations and additive equivariant pullback functor.
* `EquivariantModule.sectionsDistribMulAction`, `EquivariantModule.smul_section_smul`,
  `EquivariantModule.hom_app_smul_section`, `EquivariantModule.unitSectionsLinearEquiv`,
  `EquivariantModule.unit_sectionsDistribMulAction_smul`,
  `EquivariantModule.fixedSectionsAddSubgroup`, `EquivariantModule.fixedSectionsModule`,
  `EquivariantModule.fixedSectionsLinearMap`, `EquivariantModule.fixedSectionsFunctor`: semilinear
  section representations and invariant section modules over $G$-invariant opens.
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory Functor.OplaxMonoidal Opposite

namespace AlgebraicGeometry.Scheme.Modules

/-! ### $G$-Linearizations and the Category $\mathrm{Mod}^G(\mathcal{O}_X)$ -/
section BasicDefinitions
universe u v
variable {X : Scheme.{u}} {G : Type v} [Group G]

/-- A **$G$-linearization** on $M \in X.\mathrm{Modules}$ under $\sigma \colon G \to
\mathrm{Aut}(X)$ is a family of $\mathcal{O}_X$-module isomorphisms
$\Phi_g \colon \sigma(g)^* M \xrightarrow{\sim} M$ ($g \in G$) satisfying $\Phi_1 = \mathrm{can}_1$
and $\Phi_{g h} = \Phi_h \circ \sigma(h)^*(\Phi_g) \circ \mathrm{can}_{h, g}$. -/
@[ext] structure Linearization (σ : G →* Aut X) (M : X.Modules) where
  /-- Component $\mathcal{O}_X$-module isomorphism $\Phi_g \colon \sigma(g)^* M \cong M$. -/
  iso : ∀ g : G, (Scheme.Modules.pullback (σ g).asIso.hom).obj M ≅ M
  /-- Identity normalization $\Phi_1 = \mathrm{can}_1$. -/
  iso_one : (iso 1).hom =
    (Scheme.Modules.pullbackCongr (by rw [map_one, Aut.one_asIso]; rfl)).hom.app M ≫
      (Scheme.Modules.pullbackId X).hom.app M
  /-- Multiplicative $1$-cocycle law across $\sigma(g h) = \sigma(h) \gg \sigma(g)$. -/
  iso_mul : ∀ g h : G, (iso (g * h)).hom =
    (Scheme.Modules.pullbackCongr (by rw [map_mul, Aut.mul_asIso]; rfl)).hom.app M ≫
      (Scheme.Modules.pullbackComp (σ h).asIso.hom (σ g).asIso.hom).inv.app M ≫
      (Scheme.Modules.pullback (σ h).asIso.hom).map (iso g).hom ≫ (iso h).hom

namespace Linearization

variable {σ : G →* Aut X} {M N : X.Modules}

/-- Two $G$-linearizations on $M$ are equal iff their forward component morphisms agree. -/
theorem ext_hom {Φ Ψ : M.Linearization σ} (h : ∀ g : G, (Φ.iso g).hom = (Ψ.iso g).hom) :
    Φ = Ψ := by ext g : 2; exact Iso.ext (h g)

/-- Congruence of $\Phi_g$ along an equality $g_1 = g_2$ in $G$. -/
theorem iso_congr (Φ : M.Linearization σ) {g₁ g₂ : G} (hg : g₁ = g₂) :
    (Φ.iso g₁).hom =
      (Scheme.Modules.pullbackCongr (by rw [hg])).hom.app M ≫ (Φ.iso g₂).hom := by
  subst hg; simp [Scheme.Modules.pullbackCongr]

/-- Transport a $G$-linearization along an isomorphism $e \colon M \cong N$ in `X.Modules`. -/
noncomputable def ofIso (Φ : M.Linearization σ) (e : M ≅ N) : N.Linearization σ where
  iso g := (Scheme.Modules.pullback (σ g).asIso.hom).mapIso e.symm ≪≫ Φ.iso g ≪≫ e
  iso_one := by
    dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]; rw [Φ.iso_one]
    have h1 := (Scheme.Modules.pullbackCongr
      (by rw [map_one, Aut.one_asIso]; rfl : (σ 1).asIso.hom = 𝟙 X)).hom.naturality e.inv
    have h2 := (Scheme.Modules.pullbackId X).hom.naturality e.inv
    dsimp only [Functor.id_map] at h2; simp only [Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2, Iso.inv_hom_id, Category.comp_id]
  iso_mul g h := by
    dsimp only [Iso.trans_hom, Functor.mapIso_hom, Iso.symm_hom]; rw [Φ.iso_mul]
    have h1 := (Scheme.Modules.pullbackCongr
      (by rw [map_mul, Aut.mul_asIso]; rfl :
        (σ (g * h)).asIso.hom = (σ h).asIso.hom ≫ (σ g).asIso.hom)).hom.naturality e.inv
    have h2 := (Scheme.Modules.pullbackComp (σ h).asIso.hom (σ g).asIso.hom).inv.naturality e.inv
    dsimp only [Functor.comp_map] at h2; simp only [Functor.map_comp, Category.assoc]
    rw [reassoc_of% h1, reassoc_of% h2]
    simp only [← Functor.map_comp_assoc, Iso.hom_inv_id, Category.comp_id]

/-- Definitional component isomorphism of the transported linearization `Φ.ofIso e`. -/
theorem ofIso_iso_def (Φ : M.Linearization σ) (e : M ≅ N) (g : G) :
    (Φ.ofIso e).iso g =
      (Scheme.Modules.pullback (σ g).asIso.hom).mapIso e.symm ≪≫ Φ.iso g ≪≫ e := by rfl

/-- Forward component morphism of the transported linearization `Φ.ofIso e`. -/
@[simp, grind =] theorem ofIso_iso_hom (Φ : M.Linearization σ) (e : M ≅ N) (g : G) :
    ((Φ.ofIso e).iso g).hom =
      (Scheme.Modules.pullback (σ g).asIso.hom).map e.inv ≫ (Φ.iso g).hom ≫ e.hom := by rfl

/-- Inverse component morphism of the transported linearization `Φ.ofIso e`. -/
@[simp, grind =] theorem ofIso_iso_inv (Φ : M.Linearization σ) (e : M ≅ N) (g : G) :
    ((Φ.ofIso e).iso g).inv =
      e.inv ≫ (Φ.iso g).inv ≫ (Scheme.Modules.pullback (σ g).asIso.hom).map e.hom := by rfl

end Linearization

/-- A **$G$-equivariant $\mathcal{O}_X$-module** on $(X, \sigma)$ is a pair $(\mathcal{M}, \Phi)$
consisting of $\mathcal{M} \in X.\mathrm{Modules}$ and a $G$-linearization $\Phi$. -/
@[ext] structure EquivariantModule (σ : G →* Aut X) where
  /-- The underlying $\mathcal{O}_X$-module $\mathcal{M}$. -/
  M : X.Modules
  /-- The $G$-linearization $\Phi$ on $\mathcal{M}$. -/
  linearization : M.Linearization σ

namespace EquivariantModule

variable {σ : G →* Aut X}

/-- A **morphism** $(\mathcal{M}, \Phi) \to (\mathcal{N}, \Psi)$ of $G$-equivariant
$\mathcal{O}_X$-modules is $f \colon \mathcal{M} \to \mathcal{N}$ in `X.Modules` satisfying
$f \circ \Phi_g = \Psi_g \circ \sigma(g)^*(f)$ for every $g \in G$. -/
@[ext] structure Hom (E F : EquivariantModule σ) where
  /-- The underlying morphism of $\mathcal{O}_X$-modules. -/
  hom : E.M ⟶ F.M
  /-- Equivariance $f \circ \Phi_g = \Psi_g \circ \sigma(g)^*(f)$ for all $g \in G$. -/
  comm : ∀ g : G, (E.linearization.iso g).hom ≫ hom =
    (Scheme.Modules.pullback (σ g).asIso.hom).map hom ≫ (F.linearization.iso g).hom

/-- Category structure on $G$-equivariant $\mathcal{O}_X$-modules on $(X, \sigma)$. -/
instance instCategory : Category (EquivariantModule σ) where
  Hom := Hom
  id E := ⟨𝟙 E.M, fun _ ↦ by simp⟩
  comp α β := ⟨α.hom ≫ β.hom, fun g ↦ by
    rw [Functor.map_comp, Category.assoc, ← β.comm g, ← Category.assoc, α.comm g, Category.assoc]⟩

/-- Two morphisms in `EquivariantModule σ` are equal if their underlying morphisms agree. -/
@[ext] theorem hom_ext {E F : EquivariantModule σ} {α β : E ⟶ F} (h : α.hom = β.hom) : α = β :=
  Hom.ext h

/-- Underlying morphism of the identity morphism `𝟙 E` in `EquivariantModule σ`. -/
@[simp, grind =] theorem id_hom (E : EquivariantModule σ) : (𝟙 E : E ⟶ E).hom = 𝟙 E.M := by rfl

/-- Underlying morphism of a composition `α ≫ β` in `EquivariantModule σ`. -/
@[simp, grind =] theorem comp_hom {E F H : EquivariantModule σ} (α : E ⟶ F) (β : F ⟶ H) :
    (α ≫ β).hom = α.hom ≫ β.hom := by rfl

/-- Construct an isomorphism in `EquivariantModule σ` from an underlying isomorphism in `X.Modules`
intertwining the $G$-linearizations. -/
def isoMk {E F : EquivariantModule σ} (e : E.M ≅ F.M)
    (hcomm : ∀ g : G, (E.linearization.iso g).hom ≫ e.hom =
      (Scheme.Modules.pullback (σ g).asIso.hom).map e.hom ≫ (F.linearization.iso g).hom) :
    E ≅ F where
  hom := ⟨e.hom, hcomm⟩
  inv := ⟨e.inv, fun g ↦ by
    rw [← cancel_mono e.hom, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      hcomm g, ← Functor.map_comp_assoc, Iso.inv_hom_id, CategoryTheory.Functor.map_id,
      Category.id_comp]⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

/-- Definitional forward morphism of `isoMk e hcomm`. -/
theorem isoMk_def {E F : EquivariantModule σ} (e : E.M ≅ F.M)
    (hcomm : ∀ g : G, (E.linearization.iso g).hom ≫ e.hom =
      (Scheme.Modules.pullback (σ g).asIso.hom).map e.hom ≫ (F.linearization.iso g).hom) :
    (isoMk e hcomm).hom = ⟨e.hom, hcomm⟩ := by rfl

/-- Underlying forward morphism of `isoMk e hcomm`. -/
@[simp, grind =] theorem isoMk_hom_hom {E F : EquivariantModule σ} (e : E.M ≅ F.M)
    (hcomm : ∀ g : G, (E.linearization.iso g).hom ≫ e.hom =
      (Scheme.Modules.pullback (σ g).asIso.hom).map e.hom ≫ (F.linearization.iso g).hom) :
    (isoMk e hcomm).hom.hom = e.hom := by rfl

/-- Underlying inverse morphism of `isoMk e hcomm`. -/
@[simp, grind =] theorem isoMk_inv_hom {E F : EquivariantModule σ} (e : E.M ≅ F.M)
    (hcomm : ∀ g : G, (E.linearization.iso g).hom ≫ e.hom =
      (Scheme.Modules.pullback (σ g).asIso.hom).map e.hom ≫ (F.linearization.iso g).hom) :
    (isoMk e hcomm).inv.hom = e.inv := by rfl

/-- Preadditive structure on `EquivariantModule σ` induced by underlying addition in `X.Modules`. -/
noncomputable instance instPreadditive : Preadditive (EquivariantModule σ) where
  homGroup E F :=
    { add α β := ⟨α.hom + β.hom, fun g ↦ by
        simp [Preadditive.comp_add, Preadditive.add_comp, α.comm g, β.comm g]⟩
      zero := ⟨0, fun _ ↦ by simp⟩
      neg α := ⟨-α.hom, fun g ↦ by simp [α.comm g]⟩
      sub α β := ⟨α.hom - β.hom, fun g ↦ by
        simp [Preadditive.comp_sub, Preadditive.sub_comp, α.comm g, β.comm g]⟩
      nsmul n α := ⟨n • α.hom, fun g ↦ by simp [α.comm g]⟩
      zsmul n α := ⟨n • α.hom, fun g ↦ by simp [α.comm g]⟩
      add_assoc _ _ _ := hom_ext (add_assoc _ _ _)
      zero_add _ := hom_ext (zero_add _)
      add_zero _ := hom_ext (add_zero _)
      nsmul_zero _ := hom_ext (zero_nsmul _)
      nsmul_succ _ _ := hom_ext (succ_nsmul _ _)
      sub_eq_add_neg _ _ := hom_ext (sub_eq_add_neg _ _)
      zsmul_zero' _ := hom_ext (zero_zsmul _)
      zsmul_succ' _ _ := hom_ext (SubNegMonoid.zsmul_succ' _ _)
      zsmul_neg' _ _ := hom_ext (SubNegMonoid.zsmul_neg' _ _)
      neg_add_cancel _ := hom_ext (neg_add_cancel _)
      add_comm _ _ := hom_ext (add_comm _ _) }
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp _ _ _ _ _ _)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add _ _ _ _ _ _)

/-- Underlying morphism of the zero morphism in `EquivariantModule σ`. -/
@[simp, grind =] theorem zero_hom (E F : EquivariantModule σ) : (0 : E ⟶ F).hom = 0 := by rfl

/-- Underlying morphism of the sum of two morphisms in `EquivariantModule σ`. -/
@[simp, grind =] theorem add_hom {E F : EquivariantModule σ} (α β : E ⟶ F) :
    (α + β).hom = α.hom + β.hom := by rfl

/-- Underlying morphism of the negation of a morphism in `EquivariantModule σ`. -/
@[simp, grind =] theorem neg_hom {E F : EquivariantModule σ} (α : E ⟶ F) :
    (-α).hom = -α.hom := by rfl

/-- Underlying morphism of the difference of two morphisms in `EquivariantModule σ`. -/
@[simp, grind =] theorem sub_hom {E F : EquivariantModule σ} (α β : E ⟶ F) :
    (α - β).hom = α.hom - β.hom := by rfl

/-- Underlying morphism of a `ℕ`-scalar multiple of a morphism in `EquivariantModule σ`. -/
@[simp, grind =] theorem nsmul_hom {E F : EquivariantModule σ} (n : ℕ) (α : E ⟶ F) :
    (n • α).hom = n • α.hom := by rfl

/-- Underlying morphism of a `ℤ`-scalar multiple of a morphism in `EquivariantModule σ`. -/
@[simp, grind =] theorem zsmul_hom {E F : EquivariantModule σ} (n : ℤ) (α : E ⟶ F) :
    (n • α).hom = n • α.hom := by rfl

/-- The forgetful functor $\mathrm{Mod}^G(\mathcal{O}_X) \to \mathrm{Mod}(\mathcal{O}_X)$ sending
$(\mathcal{M}, \Phi) \mapsto \mathcal{M}$. -/
@[expose] def forget (σ : G →* Aut X) : EquivariantModule σ ⥤ X.Modules where
  obj E := E.M
  map α := α.hom

/-- Definitional characterization of the forgetful functor `forget σ`. -/
theorem forget_def (σ : G →* Aut X) :
    forget σ = { obj := fun E ↦ E.M, map := fun α ↦ α.hom } := by rfl

/-- Object action of the forgetful functor `forget σ`. -/
@[simp, grind =] theorem forget_obj (E : EquivariantModule σ) : (forget σ).obj E = E.M := by rfl

/-- Morphism action of the forgetful functor `forget σ`. -/
@[simp, grind =] theorem forget_map {E F : EquivariantModule σ} (α : E ⟶ F) :
    (forget σ).map α = α.hom := by rfl

/-- The forgetful functor `forget σ` is faithful. -/
instance instFaithfulForget : (forget σ).Faithful where map_injective h := hom_ext h

/-- The forgetful functor `forget σ` is additive. -/
instance instAdditiveForget : (forget σ).Additive where

/-- The forgetful functor `forget σ` reflects isomorphisms. -/
instance instReflectsIsomorphismsForget : (forget σ).ReflectsIsomorphisms where
  reflects {_ _} α hα := by have : IsIso α.hom := hα; exact (isoMk (asIso α.hom) α.comm).isIso_hom

/-- `α` is an isomorphism in `EquivariantModule σ` iff `α.hom` is an isomorphism in `X.Modules`. -/
theorem isIso_iff_isIso_hom {E F : EquivariantModule σ} (α : E ⟶ F) : IsIso α ↔ IsIso α.hom :=
  (isIso_iff_of_reflects_iso α (forget σ)).symm

end EquivariantModule
end BasicDefinitions

/-! ### Tensor Product and Monoidal Unit -/
section MonoidalStructure
universe u v
variable {X : Scheme.{u}} {G : Type v} [Group G]

namespace Linearization
variable {σ : G →* Aut X}

/-- Canonical trivial $G$-linearization on the monoidal unit structure sheaf `𝟙_ X.Modules`. -/
noncomputable def unit (σ : G →* Aut X) : Linearization σ (𝟙_ X.Modules) where
  iso g := Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom
  iso_one := by
    rw [← Scheme.Modules.pullbackObjUnitIso_congr
      (by rw [map_one, Aut.one_asIso]; rfl : (σ 1).asIso.hom = 𝟙 X),
      Scheme.Modules.pullbackObjUnitIso_id]
  iso_mul g h := by
    rw [← Scheme.Modules.pullbackObjUnitIso_congr
      (by rw [map_mul, Aut.mul_asIso]; rfl :
        (σ (g * h)).asIso.hom = (σ h).asIso.hom ≫ (σ g).asIso.hom),
      ← Scheme.Modules.pullbackObjUnitIso_comp]

/-- Definitional component isomorphism of the trivial unit linearization `unit σ`. -/
theorem unit_iso_def (σ : G →* Aut X) (g : G) :
    (unit σ).iso g = Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom := by rfl

/-- Forward component morphism of the trivial unit linearization `unit σ`. -/
@[simp, grind =] theorem unit_iso_hom (σ : G →* Aut X) (g : G) :
    ((unit σ).iso g).hom = (Scheme.Modules.pullbackObjUnitIso (σ g).asIso.hom).hom := by rfl

/-- Tensor product of $G$-linearizations on $M \otimes_{\mathcal{O}_X} N$ via $\sigma(g)^*$. -/
noncomputable def tensorProduct {M N : X.Modules}
    (Φ : M.Linearization σ) (Ψ : N.Linearization σ) : Linearization σ (M ⊗ N) where
  iso g := asIso (δ (Scheme.Modules.pullback (σ g).asIso.hom) M N) ≪≫ (Φ.iso g ⊗ᵢ Ψ.iso g)
  iso_one := by
    dsimp only [Iso.trans_hom, asIso_hom, tensorIso_hom]
    rw [Φ.iso_one, Ψ.iso_one, ← tensorHom_comp_tensorHom, ← Category.assoc,
      ← Scheme.Modules.pullbackCongr_hom_app_comp_δ _
        (by rw [map_one, Aut.one_asIso]; rfl : (σ 1).asIso.hom = 𝟙 X) M N,
      Category.assoc, Scheme.Modules.pullback_id_δ]
  iso_mul g h := by
    dsimp only [Iso.trans_hom, asIso_hom, tensorIso_hom]
    rw [Φ.iso_mul, Ψ.iso_mul, ← tensorHom_comp_tensorHom, ← Category.assoc,
      ← Scheme.Modules.pullbackCongr_hom_app_comp_δ _
        (by rw [map_mul, Aut.mul_asIso]; rfl :
          (σ (g * h)).asIso.hom = (σ h).asIso.hom ≫ (σ g).asIso.hom) M N,
      Category.assoc, Scheme.Modules.pullback_comp_δ]
    simp only [Category.assoc]; congr 2
    have hcancel :
        ((Scheme.Modules.pullbackComp (σ h).asIso.hom (σ g).asIso.hom).hom.app M ⊗ₘ
            (Scheme.Modules.pullbackComp (σ h).asIso.hom (σ g).asIso.hom).hom.app N) ≫
          (((Scheme.Modules.pullbackComp (σ h).asIso.hom (σ g).asIso.hom).inv.app M ≫
              (Scheme.Modules.pullback (σ h).asIso.hom).map (Φ.iso g).hom ≫ (Φ.iso h).hom) ⊗ₘ
            ((Scheme.Modules.pullbackComp (σ h).asIso.hom (σ g).asIso.hom).inv.app N ≫
              (Scheme.Modules.pullback (σ h).asIso.hom).map (Ψ.iso g).hom ≫ (Ψ.iso h).hom)) =
        ((Scheme.Modules.pullback (σ h).asIso.hom).map (Φ.iso g).hom ⊗ₘ
            (Scheme.Modules.pullback (σ h).asIso.hom).map (Ψ.iso g).hom) ≫
          ((Φ.iso h).hom ⊗ₘ (Ψ.iso h).hom) := by
      rw [tensorHom_comp_tensorHom, Iso.hom_inv_id_app_assoc, Iso.hom_inv_id_app_assoc,
        ← tensorHom_comp_tensorHom]
    rw [hcancel, Functor.map_comp, Category.assoc,
      reassoc_of% (δ_natural (Scheme.Modules.pullback (σ h).asIso.hom)
        (Φ.iso g).hom (Ψ.iso g).hom)]

/-- Definitional component isomorphism of the tensor product linearization `Φ.tensorProduct Ψ`. -/
theorem tensorProduct_iso_def {M N : X.Modules}
    (Φ : M.Linearization σ) (Ψ : N.Linearization σ) (g : G) :
    (Φ.tensorProduct Ψ).iso g =
      asIso (δ (Scheme.Modules.pullback (σ g).asIso.hom) M N) ≪≫ (Φ.iso g ⊗ᵢ Ψ.iso g) := by rfl

/-- Forward component morphism of the tensor product linearization `Φ.tensorProduct Ψ`. -/
@[simp, grind =] theorem tensorProduct_iso_hom {M N : X.Modules}
    (Φ : M.Linearization σ) (Ψ : N.Linearization σ) (g : G) :
    ((Φ.tensorProduct Ψ).iso g).hom =
      δ (Scheme.Modules.pullback (σ g).asIso.hom) M N ≫ ((Φ.iso g).hom ⊗ₘ (Ψ.iso g).hom) := by rfl

end Linearization

namespace EquivariantModule
variable {σ : G →* Aut X}

/-- The structure sheaf $\mathcal{O}_X$ equipped with its canonical trivial $G$-linearization. -/
@[expose] noncomputable def unit (σ : G →* Aut X) : EquivariantModule σ :=
  ⟨𝟙_ X.Modules, Linearization.unit σ⟩

/-- Definitional characterization of the equivariant unit module `unit σ`. -/
theorem unit_def (σ : G →* Aut X) : unit σ = ⟨𝟙_ X.Modules, Linearization.unit σ⟩ := by rfl

/-- Underlying `X.Modules` object of `unit σ`. -/
@[simp, grind =] theorem unit_M (σ : G →* Aut X) : (unit σ).M = 𝟙_ X.Modules := by rfl

/-- $G$-linearization of `unit σ`. -/
@[simp, grind =] theorem unit_linearization (σ : G →* Aut X) :
    (unit σ).linearization = Linearization.unit σ := by rfl

/-- Tensor product $E \otimes_{\mathcal{O}_X} F$ of two $G$-equivariant $\mathcal{O}_X$-modules. -/
@[expose] noncomputable def tensorProduct (E F : EquivariantModule σ) : EquivariantModule σ :=
  ⟨E.M ⊗ F.M, E.linearization.tensorProduct F.linearization⟩

/-- Definitional characterization of `E.tensorProduct F`. -/
theorem tensorProduct_def (E F : EquivariantModule σ) :
    E.tensorProduct F = ⟨E.M ⊗ F.M, E.linearization.tensorProduct F.linearization⟩ := by rfl

/-- Underlying `X.Modules` object of `E.tensorProduct F`. -/
@[simp, grind =] theorem tensorProduct_M (E F : EquivariantModule σ) :
    (E.tensorProduct F).M = E.M ⊗ F.M := by rfl

/-- $G$-linearization of `E.tensorProduct F`. -/
@[simp, grind =] theorem tensorProduct_linearization (E F : EquivariantModule σ) :
    (E.tensorProduct F).linearization = E.linearization.tensorProduct F.linearization := by rfl

/-- Functorial tensor product of equivariant morphisms in `EquivariantModule σ`. -/
noncomputable def tensorHom {E₁ E₂ F₁ F₂ : EquivariantModule σ}
    (α : E₁ ⟶ E₂) (β : F₁ ⟶ F₂) : E₁.tensorProduct F₁ ⟶ E₂.tensorProduct F₂ where
  hom := α.hom ⊗ₘ β.hom
  comm g := by
    dsimp only [tensorProduct]; simp only [Linearization.tensorProduct_iso_hom, Category.assoc]
    rw [MonoidalCategory.tensorHom_comp_tensorHom, α.comm g, β.comm g,
      ← MonoidalCategory.tensorHom_comp_tensorHom,
      ← reassoc_of% (δ_natural (Scheme.Modules.pullback (σ g).asIso.hom) α.hom β.hom)]

/-- Underlying morphism of `tensorHom α β`. -/
@[simp, grind =] theorem tensorHom_hom {E₁ E₂ F₁ F₂ : EquivariantModule σ}
    (α : E₁ ⟶ E₂) (β : F₁ ⟶ F₂) : (tensorHom α β).hom = α.hom ⊗ₘ β.hom := by rfl

/-- `tensorHom` preserves identity morphisms. -/
@[simp] theorem tensorHom_id (E F : EquivariantModule σ) :
    tensorHom (𝟙 E) (𝟙 F) = 𝟙 (E.tensorProduct F) :=
  hom_ext (MonoidalCategory.id_tensorHom_id E.M F.M)

/-- `tensorHom` preserves composition of equivariant morphisms. -/
@[simp] theorem tensorHom_comp {E₁ E₂ E₃ F₁ F₂ F₃ : EquivariantModule σ}
    (α₁ : E₁ ⟶ E₂) (α₂ : E₂ ⟶ E₃) (β₁ : F₁ ⟶ F₂) (β₂ : F₂ ⟶ F₃) :
    tensorHom (α₁ ≫ α₂) (β₁ ≫ β₂) = tensorHom α₁ β₁ ≫ tensorHom α₂ β₂ :=
  hom_ext (MonoidalCategory.tensorHom_comp_tensorHom α₁.hom β₁.hom α₂.hom β₂.hom).symm

/-- Bifunctor `(E, F) ↦ E ⊗ F` on `EquivariantModule σ`. -/
@[expose] noncomputable def tensorProductBifunctor (σ : G →* Aut X) :
    EquivariantModule σ ⥤ EquivariantModule σ ⥤ EquivariantModule σ where
  obj E :=
    { obj F := E.tensorProduct F
      map β := tensorHom (𝟙 E) β
      map_id F := tensorHom_id E F
      map_comp _ _ := by rw [← tensorHom_comp, Category.comp_id] }
  map α :=
    { app F := tensorHom α (𝟙 F)
      naturality _ _ _ := by
        dsimp only; simp only [← tensorHom_comp, Category.id_comp, Category.comp_id] }
  map_id E := by ext F : 2; exact tensorHom_id E F
  map_comp _ _ := by
    ext _ : 2; dsimp only [NatTrans.comp_app]; rw [← tensorHom_comp, Category.comp_id]

/-- Object action of `tensorProductBifunctor σ` on pairs `(E, F)`. -/
@[simp, grind =] theorem tensorProductBifunctor_obj_obj (E F : EquivariantModule σ) :
    ((tensorProductBifunctor σ).obj E).obj F = E.tensorProduct F := by rfl

/-- Right-factor morphism action of `tensorProductBifunctor σ`. -/
@[simp, grind =] theorem tensorProductBifunctor_obj_map (E : EquivariantModule σ)
    {F₁ F₂ : EquivariantModule σ} (β : F₁ ⟶ F₂) :
    ((tensorProductBifunctor σ).obj E).map β = tensorHom (𝟙 E) β := by rfl

/-- Left-factor morphism action of `tensorProductBifunctor σ`. -/
@[simp, grind =] theorem tensorProductBifunctor_map_app {E₁ E₂ : EquivariantModule σ}
    (α : E₁ ⟶ E₂) (F : EquivariantModule σ) :
    ((tensorProductBifunctor σ).map α).app F = tensorHom α (𝟙 F) := by rfl

/-- Equivariant symmetry isomorphism `E ⊗ F ≅ F ⊗ E` in `EquivariantModule σ`. -/
noncomputable def tensorProductComm (E F : EquivariantModule σ) :
    E.tensorProduct F ≅ F.tensorProduct E :=
  isoMk (β_ E.M F.M) fun g ↦ by
    dsimp only [tensorProduct]; simp only [Linearization.tensorProduct_iso_hom, Category.assoc]
    rw [BraidedCategory.braiding_naturality,
      ← reassoc_of% (Scheme.Modules.pullback_map_braiding_hom_comp_δ (σ g).asIso.hom E.M F.M)]

/-- Underlying forward morphism of `tensorProductComm E F`. -/
@[simp, grind =] theorem tensorProductComm_hom_hom (E F : EquivariantModule σ) :
    (tensorProductComm E F).hom.hom = (β_ E.M F.M).hom := by rfl

/-- Underlying inverse morphism of `tensorProductComm E F`. -/
@[simp, grind =] theorem tensorProductComm_inv_hom (E F : EquivariantModule σ) :
    (tensorProductComm E F).inv.hom = (β_ E.M F.M).inv := by rfl

/-- Equivariant associativity isomorphism `(E ⊗ F) ⊗ H ≅ E ⊗ (F ⊗ H)` in `EquivariantModule σ`. -/
noncomputable def tensorProductAssoc (E F H : EquivariantModule σ) :
    (E.tensorProduct F).tensorProduct H ≅ E.tensorProduct (F.tensorProduct H) :=
  isoMk (α_ E.M F.M H.M) fun g ↦ by
    let P := Scheme.Modules.pullback (σ g).asIso.hom
    dsimp only [tensorProduct]; simp only [Linearization.tensorProduct_iso_hom, Category.assoc]
    have hlhs : (δ P E.M F.M ≫ ((E.linearization.iso g).hom ⊗ₘ (F.linearization.iso g).hom)) ⊗ₘ
        (H.linearization.iso g).hom =
        (δ P E.M F.M ▷ P.obj H.M) ≫
          (((E.linearization.iso g).hom ⊗ₘ (F.linearization.iso g).hom) ⊗ₘ
            (H.linearization.iso g).hom) := by
      rw [← Category.id_comp (H.linearization.iso g).hom,
        ← MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.tensorHom_id,
        Category.id_comp]
    have hrhs : (E.linearization.iso g).hom ⊗ₘ
        (δ P F.M H.M ≫ ((F.linearization.iso g).hom ⊗ₘ (H.linearization.iso g).hom)) =
        (P.obj E.M ◁ δ P F.M H.M) ≫
          ((E.linearization.iso g).hom ⊗ₘ
            ((F.linearization.iso g).hom ⊗ₘ (H.linearization.iso g).hom)) := by
      rw [← Category.id_comp (E.linearization.iso g).hom,
        ← MonoidalCategory.tensorHom_comp_tensorHom, MonoidalCategory.id_tensorHom,
        Category.id_comp]
    rw [reassoc_of% hlhs, associator_naturality,
      Functor.OplaxMonoidal.associativity_assoc P E.M F.M H.M, hrhs]

/-- Underlying forward morphism of `tensorProductAssoc E F H`. -/
@[simp, grind =] theorem tensorProductAssoc_hom_hom (E F H : EquivariantModule σ) :
    (tensorProductAssoc E F H).hom.hom = (α_ E.M F.M H.M).hom := by rfl

/-- Underlying inverse morphism of `tensorProductAssoc E F H`. -/
@[simp, grind =] theorem tensorProductAssoc_inv_hom (E F H : EquivariantModule σ) :
    (tensorProductAssoc E F H).inv.hom = (α_ E.M F.M H.M).inv := by rfl

/-- Equivariant left unit isomorphism `unit σ ⊗ E ≅ E` in `EquivariantModule σ`. -/
noncomputable def tensorUnitLeftIso (E : EquivariantModule σ) : (unit σ).tensorProduct E ≅ E :=
  isoMk (λ_ E.M) fun g ↦ by
    dsimp only [tensorProduct, unit]
    simp only [Linearization.tensorProduct_iso_hom, Linearization.unit_iso_hom, Category.assoc]
    rw [MonoidalCategory.tensorHom_def_assoc, leftUnitor_naturality, ← Scheme.Modules.pullback_η,
      Functor.OplaxMonoidal.left_unitality_hom_assoc]

/-- Underlying forward morphism of `tensorUnitLeftIso E`. -/
@[simp, grind =] theorem tensorUnitLeftIso_hom_hom (E : EquivariantModule σ) :
    (tensorUnitLeftIso E).hom.hom = (λ_ E.M).hom := by rfl

/-- Underlying inverse morphism of `tensorUnitLeftIso E`. -/
@[simp, grind =] theorem tensorUnitLeftIso_inv_hom (E : EquivariantModule σ) :
    (tensorUnitLeftIso E).inv.hom = (λ_ E.M).inv := by rfl

/-- Equivariant right unit isomorphism `E ⊗ unit σ ≅ E` in `EquivariantModule σ`. -/
noncomputable def tensorUnitRightIso (E : EquivariantModule σ) : E.tensorProduct (unit σ) ≅ E :=
  isoMk (ρ_ E.M) fun g ↦ by
    dsimp only [tensorProduct, unit]
    simp only [Linearization.tensorProduct_iso_hom, Linearization.unit_iso_hom, Category.assoc]
    rw [MonoidalCategory.tensorHom_def'_assoc, rightUnitor_naturality, ← Scheme.Modules.pullback_η,
      Functor.OplaxMonoidal.right_unitality_hom_assoc]

/-- Underlying forward morphism of `tensorUnitRightIso E`. -/
@[simp, grind =] theorem tensorUnitRightIso_hom_hom (E : EquivariantModule σ) :
    (tensorUnitRightIso E).hom.hom = (ρ_ E.M).hom := by rfl

/-- Underlying inverse morphism of `tensorUnitRightIso E`. -/
@[simp, grind =] theorem tensorUnitRightIso_inv_hom (E : EquivariantModule σ) :
    (tensorUnitRightIso E).inv.hom = (ρ_ E.M).inv := by rfl

end EquivariantModule
end MonoidalStructure

/-! ### Equivariant Pullback Functor -/
section EquivariantPullback
universe u v
variable {X Y : Scheme.{u}} {G : Type v} [Group G]

namespace Linearization

/-- Pullback of a $G$-linearization on $M \in X.\mathrm{Modules}$ along a $G$-equivariant morphism
of schemes $f \colon Y \to X$ satisfying $\tau(g) \gg f = f \gg \sigma(g)$ for all $g \in G$. -/
noncomputable def pullback {σ : G →* Aut X} {τ : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    {M : X.Modules} (Φ : M.Linearization σ) :
    Linearization τ ((Scheme.Modules.pullback f).obj M) where
  iso g :=
    (Scheme.Modules.pullbackComp (τ g).asIso.hom f).app M ≪≫
      (Scheme.Modules.pullbackCongr (hf g)).app M ≪≫
      ((Scheme.Modules.pullbackComp f (σ g).asIso.hom).app M).symm ≪≫
      (Scheme.Modules.pullback f).mapIso (Φ.iso g)
  iso_one := by
    have h1 : (σ 1).asIso.hom = 𝟙 X := by rw [map_one, Aut.one_asIso]; rfl
    have h2 : (τ 1).asIso.hom = 𝟙 Y := by rw [map_one, Aut.one_asIso]; rfl
    have hinv : (Scheme.Modules.pullbackCongr h2).inv.app ((Scheme.Modules.pullback f).obj M) =
        (Scheme.Modules.pullbackCongr h2.symm).hom.app ((Scheme.Modules.pullback f).obj M) :=
      (fun {a b : Y ⟶ Y} (p : a = b) ↦ by subst p; simp [Scheme.Modules.pullbackCongr]) h2
    have hcongr : ∀ {Z W : Scheme.{u}} {a b : Z ⟶ W} (p : a = b) (N : W.Modules),
        (Scheme.Modules.pullbackCongr p).hom.app N = eqToHom (by rw [p]) :=
      fun p _ ↦ by subst p; simp [Scheme.Modules.pullbackCongr]
    dsimp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
    rw [Φ.iso_one, Functor.map_comp,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc f h1 _,
      Scheme.Modules.pseudofunctor_left_unitality_app,
      ← cancel_epi ((Scheme.Modules.pullbackCongr h2).inv.app _),
      Iso.inv_hom_id_app_assoc, hinv,
      Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc h2.symm f M,
      ← cancel_epi ((Scheme.Modules.pullbackComp (𝟙 Y) f).inv.app M),
      Iso.inv_hom_id_app_assoc, Scheme.Modules.pseudofunctor_right_unitality_app]
    simp [hcongr]
  iso_mul g h := by
    have hmX : (σ (g * h)).asIso.hom = (σ h).asIso.hom ≫ (σ g).asIso.hom := by
      rw [map_mul, Aut.mul_asIso]; rfl
    have hmY : (τ (g * h)).asIso.hom = (τ h).asIso.hom ≫ (τ g).asIso.hom := by
      rw [map_mul, Aut.mul_asIso]; rfl
    dsimp only [Iso.trans_hom, Iso.app_hom, Iso.symm_hom, Iso.app_inv, Functor.mapIso_hom]
    rw [Φ.iso_mul g h]; simp only [Functor.map_comp, Category.assoc]
    have hn1 := (Scheme.Modules.pullbackComp f (σ h).asIso.hom).inv.naturality (Φ.iso g).hom
    dsimp only [Functor.comp_map] at hn1
    have hn2 := (Scheme.Modules.pullbackCongr (hf h)).hom.naturality (Φ.iso g).hom
    have hn3 := (Scheme.Modules.pullbackComp (τ h).asIso.hom f).hom.naturality (Φ.iso g).hom
    dsimp only [Functor.comp_map] at hn3
    rw [reassoc_of% hn3, reassoc_of% hn2, reassoc_of% hn1]
    simp only [← Category.assoc]; congr 2; simp only [Category.assoc]
    rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_hom_app_assoc
          (τ h).asIso.hom (τ g).asIso.hom f M,
      Scheme.Modules.pullbackCongr_hom_app_comp_pullbackComp_hom_app_assoc hmY f M]
    congr 1
    rw [Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc
          (τ h).asIso.hom (hf g) M,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app_assoc
        (τ h).asIso.hom f (σ g).asIso.hom M,
      Iso.inv_hom_id_app_assoc,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackCongr_hom_app_assoc f hmX M,
      Scheme.Modules.pullbackComp_inv_app_comp_pullback_map_pullbackComp_inv_app
        f (σ h).asIso.hom (σ g).asIso.hom M]
    have hcongr : ∀ {Z W : Scheme.{u}} {a b : Z ⟶ W} (p : a = b) (N : W.Modules),
        (Scheme.Modules.pullbackCongr p).hom.app N = eqToHom (by rw [p]) :=
      fun p _ ↦ by subst p; simp [Scheme.Modules.pullbackCongr]
    simp only [hcongr, eqToHom_trans_assoc]
    have heq : ∀ {a b : Y ⟶ X} (p : a = b),
        eqToHom (by rw [p]) ≫ (Scheme.Modules.pullbackComp b (σ g).asIso.hom).inv.app M =
        (Scheme.Modules.pullbackComp a (σ g).asIso.hom).inv.app M ≫ eqToHom (by rw [p]) :=
      fun p ↦ by subst p; simp
    rw [← reassoc_of% (heq (hf h))]; simp

/-- Definitional component isomorphism of the pulled-back linearization `Φ.pullback f hf`. -/
theorem pullback_iso_def {σ : G →* Aut X} {τ : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    {M : X.Modules} (Φ : M.Linearization σ) (g : G) :
    (Φ.pullback f hf).iso g =
      (Scheme.Modules.pullbackComp (τ g).asIso.hom f).app M ≪≫
        (Scheme.Modules.pullbackCongr (hf g)).app M ≪≫
        ((Scheme.Modules.pullbackComp f (σ g).asIso.hom).app M).symm ≪≫
        (Scheme.Modules.pullback f).mapIso (Φ.iso g) := by rfl

/-- Forward component morphism of the pulled-back linearization `Φ.pullback f hf`. -/
@[simp, grind =] theorem pullback_iso_hom {σ : G →* Aut X} {τ : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    {M : X.Modules} (Φ : M.Linearization σ) (g : G) :
    ((Φ.pullback f hf).iso g).hom =
      (Scheme.Modules.pullbackComp (τ g).asIso.hom f).hom.app M ≫
        (Scheme.Modules.pullbackCongr (hf g)).hom.app M ≫
        (Scheme.Modules.pullbackComp f (σ g).asIso.hom).inv.app M ≫
        (Scheme.Modules.pullback f).map (Φ.iso g).hom := by rfl

end Linearization

namespace EquivariantModule

/-- Equivariant pullback of $(\mathcal{M}, \Phi) \in \mathrm{Mod}^G(\mathcal{O}_X)$ along a
$G$-equivariant scheme morphism $f \colon Y \to X$. -/
@[expose] noncomputable def pullback {σ : G →* Aut X} {τ : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    (E : EquivariantModule σ) : EquivariantModule τ :=
  ⟨(Scheme.Modules.pullback f).obj E.M, E.linearization.pullback f hf⟩

/-- Definitional characterization of the equivariant pullback `E.pullback f hf`. -/
theorem pullback_def {σ : G →* Aut X} {τ : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) (E : EquivariantModule σ) :
    E.pullback f hf = ⟨(Scheme.Modules.pullback f).obj E.M, E.linearization.pullback f hf⟩ := by rfl

/-- Underlying `Y.Modules` object of `E.pullback f hf`. -/
@[simp, grind =] theorem pullback_M {σ : G →* Aut X} {τ : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) (E : EquivariantModule σ) :
    (E.pullback f hf).M = (Scheme.Modules.pullback f).obj E.M := by rfl

/-- $G$-linearization of `E.pullback f hf`. -/
@[simp, grind =] theorem pullback_linearization {σ : G →* Aut X} {τ : G →* Aut Y} (f : Y ⟶ X)
    (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) (E : EquivariantModule σ) :
    (E.pullback f hf).linearization = E.linearization.pullback f hf := by rfl

/-- Additive equivariant pullback functor
$f^* \colon \mathrm{Mod}^G(\mathcal{O}_X) \to \mathrm{Mod}^G(\mathcal{O}_Y)$ along a
$G$-equivariant scheme morphism $f \colon Y \to X$. -/
@[expose] noncomputable def pullbackFunctor (σ : G →* Aut X) (τ : G →* Aut Y) (f : Y ⟶ X)
    (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) :
    EquivariantModule σ ⥤ EquivariantModule τ where
  obj := pullback f hf
  map {E F} α :=
    { hom := (Scheme.Modules.pullback f).map α.hom
      comm g := by
        dsimp only [pullback]; simp only [Linearization.pullback_iso_hom, Category.assoc]
        rw [← Functor.map_comp, α.comm g, Functor.map_comp]
        have hn1 := (Scheme.Modules.pullbackComp f (σ g).asIso.hom).inv.naturality α.hom
        dsimp only [Functor.comp_map] at hn1
        have hn2 := (Scheme.Modules.pullbackCongr (hf g)).hom.naturality α.hom
        have hn3 := (Scheme.Modules.pullbackComp (τ g).asIso.hom f).hom.naturality α.hom
        dsimp only [Functor.comp_map] at hn3
        rw [reassoc_of% hn3, reassoc_of% hn2, reassoc_of% hn1] }
  map_id E := hom_ext ((Scheme.Modules.pullback f).map_id E.M)
  map_comp α β := hom_ext ((Scheme.Modules.pullback f).map_comp α.hom β.hom)

/-- Object action of `pullbackFunctor σ τ f hf`. -/
@[simp, grind =] theorem pullbackFunctor_obj (σ : G →* Aut X) (τ : G →* Aut Y) (f : Y ⟶ X)
    (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) (E : EquivariantModule σ) :
    (pullbackFunctor σ τ f hf).obj E = E.pullback f hf := by rfl

/-- Underlying morphism of `(pullbackFunctor σ τ f hf).map α`. -/
@[simp, grind =] theorem pullbackFunctor_map_hom (σ : G →* Aut X) (τ : G →* Aut Y) (f : Y ⟶ X)
    (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    {E F : EquivariantModule σ} (α : E ⟶ F) :
    ((pullbackFunctor σ τ f hf).map α).hom = (Scheme.Modules.pullback f).map α.hom := by rfl

/-- Equivariant pullback `pullbackFunctor σ τ f hf` is an additive functor. -/
instance instAdditivePullbackFunctor (σ : G →* Aut X) (τ : G →* Aut Y) (f : Y ⟶ X)
    (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) :
    (pullbackFunctor σ τ f hf).Additive where
  map_add {_ _} α β := hom_ext ((Scheme.Modules.pullback f).map_add (f := α.hom) (g := β.hom))

/-- Strict commutation `pullbackFunctor σ τ f hf ⋙ forget τ = forget σ ⋙ Scheme.Modules.pullback f`
packaged as a definitional natural isomorphism. -/
@[expose] noncomputable def pullbackFunctorCompForgetIso (σ : G →* Aut X) (τ : G →* Aut Y)
    (f : Y ⟶ X) (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) :
    pullbackFunctor σ τ f hf ⋙ forget τ ≅ forget σ ⋙ Scheme.Modules.pullback f := Iso.refl _

/-- Definitional equality identifying `pullbackFunctorCompForgetIso` with `Iso.refl _`. -/
theorem pullbackFunctorCompForgetIso_def (σ : G →* Aut X) (τ : G →* Aut Y) (f : Y ⟶ X)
    (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom) :
    pullbackFunctorCompForgetIso σ τ f hf = Iso.refl _ := by rfl

/-- Forward component of `pullbackFunctorCompForgetIso` at `E`. -/
@[simp, grind =] theorem pullbackFunctorCompForgetIso_hom_app (σ : G →* Aut X) (τ : G →* Aut Y)
    (f : Y ⟶ X) (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    (E : EquivariantModule σ) :
    (pullbackFunctorCompForgetIso σ τ f hf).hom.app E = 𝟙 ((Scheme.Modules.pullback f).obj E.M) :=
  by rfl

/-- Inverse component of `pullbackFunctorCompForgetIso` at `E`. -/
@[simp, grind =] theorem pullbackFunctorCompForgetIso_inv_app (σ : G →* Aut X) (τ : G →* Aut Y)
    (f : Y ⟶ X) (hf : ∀ g : G, (τ g).asIso.hom ≫ f = f ≫ (σ g).asIso.hom)
    (E : EquivariantModule σ) :
    (pullbackFunctorCompForgetIso σ τ f hf).inv.app E = 𝟙 ((Scheme.Modules.pullback f).obj E.M) :=
  by rfl

end EquivariantModule
end EquivariantPullback

/-! ### Semilinear $G$-Representations on Invariant Open Sections -/
section SectionRepresentations
universe u v
variable {X : Scheme.{u}} {G : Type v} [Group G] {σ : G →* Aut X}

namespace EquivariantModule

/-- Induced left distributive $G$-action on $\Gamma(U, \mathcal{M})$ over a $G$-invariant open
subset $U \subseteq X$: $g \cdot s = \Phi_{g^{-1}, U}\bigl((\sigma(g^{-1})^* s)|_U\bigr)$. -/
@[instance_reducible]
noncomputable def sectionsDistribMulAction (E : EquivariantModule σ) {U : X.Opens}
    (hU : U.IsInvariant σ) : DistribMulAction G Γ(E.M, U) where
  smul g s := (E.linearization.iso g⁻¹).hom.app U
    ((σ g⁻¹).asIso.hom.pullbackSectionsLE E.M U U (hU.preimage_eq g⁻¹).ge s)
  one_smul s := by
    change (E.linearization.iso 1⁻¹).hom.app U
      ((σ 1⁻¹).asIso.hom.pullbackSectionsLE E.M U U (hU.preimage_eq 1⁻¹).ge s) = s
    have h1 : (1 : G)⁻¹ = 1 := inv_one
    rw [E.linearization.iso_congr h1, E.linearization.iso_one,
      Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    have h1X : (σ (1 : G)⁻¹).asIso.hom = 𝟙 X := by rw [h1, map_one, Aut.one_asIso]; rfl
    have hstep : (((Scheme.Modules.pullbackCongr h1X).hom.app E.M).app U)
        ((σ (1 : G)⁻¹).asIso.hom.pullbackSectionsLE E.M U U (hU.preimage_eq 1⁻¹).ge s) =
        Scheme.Hom.pullbackSections (𝟙 X) E.M U s :=
      ((σ (1 : G)⁻¹).asIso.hom.pullbackSectionsLE_congr E.M U U
        (hU.preimage_eq 1⁻¹).ge h1X s).trans
        (Scheme.Hom.pullbackSectionsLE_self (𝟙 X) E.M U s)
    have hcongr_eq : ((Scheme.Modules.pullbackCongr h1X).hom.app E.M) =
        (Scheme.Modules.pullbackCongr (by rw [h1])).hom.app E.M ≫
          (Scheme.Modules.pullbackCongr
            (by rw [map_one, Aut.one_asIso]; rfl)).hom.app E.M := by
      have hcongr : ∀ {a b : X ⟶ X} (p : a = b),
          (Scheme.Modules.pullbackCongr p).hom.app E.M = eqToHom (by rw [p]) :=
        fun p ↦ by subst p; simp [Scheme.Modules.pullbackCongr]
      simp [hcongr]
    rw [hcongr_eq, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hstep
    have hid : (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app E.M ≫
        (Scheme.Modules.pushforward (𝟙 X)).map ((Scheme.Modules.pullbackId X).hom.app E.M) =
        (Scheme.Modules.pushforwardId X).inv.app E.M := by
      have hu := CategoryTheory.unit_conjugateEquiv (Adjunction.id (C := X.Modules))
        (Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X))
        (Scheme.Modules.pullbackId X).hom E.M
      rw [Scheme.Modules.conjugateEquiv_pullbackId_hom X] at hu; exact hu.symm
    have hunit : (((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).unit.app E.M ≫
        (Scheme.Modules.pushforward (𝟙 X)).map ((Scheme.Modules.pullbackId X).hom.app E.M)).app U)
          s =
        ((Scheme.Modules.pullbackId X).hom.app E.M).app U
          (Scheme.Hom.pullbackSections (𝟙 X) E.M U s) := by
      rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply,
        Scheme.Modules.pushforward_map_app, ← Scheme.Hom.pullbackSections_apply]; rfl
    exact (congrArg (((Scheme.Modules.pullbackId X).hom.app E.M).app U) hstep).trans
      (hunit.symm.trans (congrArg (fun φ : E.M ⟶ (Scheme.Modules.pushforward (𝟙 X)).obj E.M ↦
        φ.app U s) hid))
  mul_smul g h s := by
    change (E.linearization.iso (g * h)⁻¹).hom.app U _ =
      (E.linearization.iso g⁻¹).hom.app U
        ((σ g⁻¹).asIso.hom.pullbackSectionsLE E.M U U (hU.preimage_eq g⁻¹).ge
          ((E.linearization.iso h⁻¹).hom.app U
            ((σ h⁻¹).asIso.hom.pullbackSectionsLE E.M U U (hU.preimage_eq h⁻¹).ge s)))
    have hm : (σ (g * h)⁻¹).asIso.hom = (σ g⁻¹).asIso.hom ≫ (σ h⁻¹).asIso.hom := by
      rw [mul_inv_rev, map_mul, Aut.mul_asIso]; rfl
    have hc := (σ (g * h)⁻¹).asIso.hom.pullbackSectionsLE_congr E.M U U
      (hU.preimage_eq (g * h)⁻¹).ge hm s
    have hcomp := Scheme.Hom.pullbackSectionsLE_comp (σ h⁻¹).asIso.hom E.M U
      (σ g⁻¹).asIso.hom U (hU.preimage_eq h⁻¹).ge (hU.preimage_eq g⁻¹).ge s
    have hnat := Scheme.Hom.pullbackSectionsLE_naturality (σ g⁻¹).asIso.hom _ U U
      (hU.preimage_eq g⁻¹).ge (E.linearization.iso h⁻¹).hom
      ((σ h⁻¹).asIso.hom.pullbackSectionsLE E.M U U (hU.preimage_eq h⁻¹).ge s)
    have hcongr2 : ((Scheme.Modules.pullbackCongr hm).hom.app E.M) =
        (Scheme.Modules.pullbackCongr (by rw [mul_inv_rev g h])).hom.app E.M ≫
          (Scheme.Modules.pullbackCongr
            (by rw [map_mul, Aut.mul_asIso]; rfl)).hom.app E.M := by
      have hcongr : ∀ {a b : X ⟶ X} (p : a = b),
          (Scheme.Modules.pullbackCongr p).hom.app E.M = eqToHom (by rw [p]) :=
        fun p ↦ by subst p; simp [Scheme.Modules.pullbackCongr]
      simp [hcongr]
    rw [hcongr2, Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hc
    rw [E.linearization.iso_congr (mul_inv_rev g h), E.linearization.iso_mul h⁻¹ g⁻¹,
      Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app,
      Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hc, hcomp, hnat]
  smul_zero g := by
    let φ := (σ g⁻¹).asIso.hom.pullbackSectionsLE E.M U U (hU.preimage_eq g⁻¹).ge
    change (E.linearization.iso g⁻¹).hom.app U (φ 0) = 0; rw [map_zero, map_zero]
  smul_add g s₁ s₂ := by
    let φ := (σ g⁻¹).asIso.hom.pullbackSectionsLE E.M U U (hU.preimage_eq g⁻¹).ge
    change (E.linearization.iso g⁻¹).hom.app U (φ (s₁ + s₂)) =
      (E.linearization.iso g⁻¹).hom.app U (φ s₁) + (E.linearization.iso g⁻¹).hom.app U (φ s₂)
    rw [map_add, map_add]

/-- Explicit action formula for `sectionsDistribMulAction`. -/
theorem sectionsDistribMulAction_smul_def (E : EquivariantModule σ) {U : X.Opens}
    (hU : U.IsInvariant σ) (g : G) (s : Γ(E.M, U)) :
    let _ := E.sectionsDistribMulAction hU
    g • s = (E.linearization.iso g⁻¹).hom.app U
      ((σ g⁻¹).asIso.hom.pullbackSectionsLE E.M U U (hU.preimage_eq g⁻¹).ge s) := by rfl

/-- Twisted $\Gamma(U, \mathcal{O}_X)$-semilinearity of `sectionsDistribMulAction` over
`Scheme.sectionsMulSemiringAction σ hU`: $g \cdot (a \cdot s) = (g \cdot a) \cdot (g \cdot s)$. -/
theorem smul_section_smul (E : EquivariantModule σ) {U : X.Opens}
    (hU : U.IsInvariant σ) (g : G) (a : Γ(X, U)) (s : Γ(E.M, U)) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    let _ := E.sectionsDistribMulAction hU
    g • (a • s) = (g • a) • (g • s) := by
  dsimp only; let _ := Scheme.sectionsMulSemiringAction σ hU; let _ := E.sectionsDistribMulAction hU
  rw [sectionsDistribMulAction_smul_def, sectionsDistribMulAction_smul_def,
    Scheme.sectionsMulSemiringAction_smul_def, map_smulₛₗ, Scheme.Modules.Hom.app_smul]

/-- Morphisms in `EquivariantModule σ` induce $G$-equivariant maps on sections over $U$. -/
theorem hom_app_smul_section {E F : EquivariantModule σ} (f : E ⟶ F) {U : X.Opens}
    (hU : U.IsInvariant σ) (g : G) (s : Γ(E.M, U)) :
    let _ := E.sectionsDistribMulAction hU
    let _ := F.sectionsDistribMulAction hU
    f.hom.app U (g • s) = g • (f.hom.app U s) := by
  dsimp only; let _ := E.sectionsDistribMulAction hU; let _ := F.sectionsDistribMulAction hU
  rw [sectionsDistribMulAction_smul_def, sectionsDistribMulAction_smul_def]
  have hcomm := congrArg
    (fun φ : (Scheme.Modules.pullback (σ g⁻¹).asIso.hom).obj E.M ⟶ F.M ↦
      φ.app U ((σ g⁻¹).asIso.hom.pullbackSectionsLE E.M U U (hU.preimage_eq g⁻¹).ge s))
    (f.comm g⁻¹)
  simp only [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply] at hcomm
  rw [hcomm, Scheme.Hom.pullbackSectionsLE_naturality]

/-- Canonical $\Gamma(U, \mathcal{O}_X)$-linear identification
$\Gamma(U, \mathcal{O}_X) \simeq_{\Gamma(U, \mathcal{O}_X)} \Gamma(U, \mathbf{1}_X)$. -/
noncomputable def unitSectionsLinearEquiv (σ : G →* Aut X) (U : X.Opens) :
    Γ(X, U) ≃ₗ[Γ(X, U)] Γ((unit σ).M, U) :=
  LinearEquiv.refl Γ(X, U) Γ((unit σ).M, U)

/-- Definitional equality identifying `unitSectionsLinearEquiv σ U` with `LinearEquiv.refl`. -/
theorem unitSectionsLinearEquiv_def (σ : G →* Aut X) (U : X.Opens) :
    unitSectionsLinearEquiv σ U = LinearEquiv.refl Γ(X, U) Γ((unit σ).M, U) := by rfl

private lemma unitSectionsLinearEquiv_eq_ε (σ : G →* Aut X) (U : X.Opens) (r : Γ(X, U)) :
    unitSectionsLinearEquiv σ U r =
      (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U)).hom r := by
  simp only [Scheme.Modules.sectionsFunctor_ε]; rfl

/-- On `unit σ`, the induced section representation intertwines `unitSectionsLinearEquiv` with
`Scheme.sectionsMulSemiringAction σ hU` on $\Gamma(U, \mathcal{O}_X)$. -/
theorem unit_sectionsDistribMulAction_smul {U : X.Opens} (hU : U.IsInvariant σ)
    (g : G) (r : Γ(X, U)) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    let _ := (unit σ).sectionsDistribMulAction hU
    g • unitSectionsLinearEquiv σ U r = unitSectionsLinearEquiv σ U (g • r) := by
  dsimp only
  let _ := Scheme.sectionsMulSemiringAction σ hU
  let _ := (unit σ).sectionsDistribMulAction hU
  rw [sectionsDistribMulAction_smul_def, Scheme.sectionsMulSemiringAction_smul_def,
    unitSectionsLinearEquiv_eq_ε σ U r, unitSectionsLinearEquiv_eq_ε σ U]
  let εr : Γ(𝟙_ X.Modules, U) := (Functor.LaxMonoidal.ε (Scheme.Modules.sectionsFunctor U)).hom r
  have h1 : (((unit σ).linearization.iso g⁻¹).hom.app U)
      ((σ g⁻¹).asIso.hom.pullbackSectionsLE (unit σ).M U U (hU.preimage_eq g⁻¹).ge εr) =
    ((Scheme.Modules.pullbackObjUnitIso (σ g⁻¹).asIso.hom).hom.app U)
      (((Scheme.Modules.pullback (σ g⁻¹).asIso.hom).obj (𝟙_ X.Modules)).presheaf.map
        (homOfLE (hU.preimage_eq g⁻¹).ge).op
        (Scheme.Hom.pullbackSections (σ g⁻¹).asIso.hom (𝟙_ X.Modules) U εr)) := by
    change ((Scheme.Modules.pullbackObjUnitIso (σ g⁻¹).asIso.hom).hom.app U)
      ((σ g⁻¹).asIso.hom.pullbackSectionsLE (𝟙_ X.Modules) U U (hU.preimage_eq g⁻¹).ge εr) = _
    rw [Scheme.Hom.pullbackSectionsLE_apply]
  have hnat := congrArg
    (fun φ ↦ φ.hom (Scheme.Hom.pullbackSections (σ g⁻¹).asIso.hom (𝟙_ X.Modules) U εr))
    ((Scheme.Modules.pullbackObjUnitIso (σ g⁻¹).asIso.hom).hom.mapPresheaf.naturality
      (homOfLE (hU.preimage_eq g⁻¹).ge).op)
  dsimp only [Scheme.Modules.toPresheaf_obj, Scheme.Modules.mapPresheaf_app,
    Quiver.Hom.unop_op] at hnat
  simp only [ConcreteCategory.comp_apply] at hnat
  have hε := congrArg ((𝟙_ X.Modules).presheaf.map (homOfLE (hU.preimage_eq g⁻¹).ge).op)
    (Scheme.Hom.pullbackObjUnitIso_hom_app_pullbackSections_ε (σ g⁻¹).asIso.hom U r)
  exact h1.trans (hnat.trans (hε.trans (by simp only [Scheme.Modules.sectionsFunctor_ε]; rfl)))

/-- Additive subgroup $\Gamma(U, \mathcal{M})^G$ of $G$-invariant sections of `E` over `U`. -/
noncomputable def fixedSectionsAddSubgroup (E : EquivariantModule σ) {U : X.Opens}
    (hU : U.IsInvariant σ) : AddSubgroup Γ(E.M, U) :=
  let _ := E.sectionsDistribMulAction hU
  { carrier := MulAction.fixedPoints G Γ(E.M, U)
    zero_mem' g := smul_zero g
    add_mem' ha hb g := by rw [smul_add, ha g, hb g]
    neg_mem' ha g := by rw [smul_neg, ha g] }

/-- Carrier set of `E.fixedSectionsAddSubgroup hU` as `MulAction.fixedPoints G Γ(E.M, U)`. -/
theorem fixedSectionsAddSubgroup_def (E : EquivariantModule σ) {U : X.Opens}
    (hU : U.IsInvariant σ) :
    let _ := E.sectionsDistribMulAction hU
    (E.fixedSectionsAddSubgroup hU : Set Γ(E.M, U)) = MulAction.fixedPoints G Γ(E.M, U) := by rfl

/-- A section lies in `E.fixedSectionsAddSubgroup hU` iff it is fixed by every `g : G`. -/
@[simp] theorem mem_fixedSectionsAddSubgroup_iff (E : EquivariantModule σ)
    {U : X.Opens} (hU : U.IsInvariant σ) {s : Γ(E.M, U)} :
    let _ := E.sectionsDistribMulAction hU
    s ∈ E.fixedSectionsAddSubgroup hU ↔ ∀ g : G, g • s = s := Iff.rfl

/-- Module structure on $\Gamma(U, \mathcal{M})^G$ over the invariant ring
$\Gamma(U, \mathcal{O}_X)^G = \mathrm{FixedPoints.subring}\,\Gamma(X, U)\,G$. -/
@[instance_reducible]
noncomputable def fixedSectionsModule (E : EquivariantModule σ) {U : X.Opens}
    (hU : U.IsInvariant σ) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    Module (FixedPoints.subring Γ(X, U) G) (E.fixedSectionsAddSubgroup hU) :=
  let _ := Scheme.sectionsMulSemiringAction σ hU
  let _ := E.sectionsDistribMulAction hU
  { smul r s := ⟨r.1 • s.1, fun g ↦ by
      change g • (r.1 • s.1) = r.1 • s.1
      rw [E.smul_section_smul hU g r.1 s.1, r.2 g, s.2 g]⟩
    one_smul s := Subtype.ext (one_smul Γ(X, U) s.1)
    mul_smul r₁ r₂ s := Subtype.ext (mul_smul r₁.1 r₂.1 s.1)
    smul_zero r := Subtype.ext (smul_zero r.1)
    smul_add r s₁ s₂ := Subtype.ext (smul_add r.1 s₁.1 s₂.1)
    add_smul r₁ r₂ s := Subtype.ext (add_smul r₁.1 r₂.1 s.1)
    zero_smul s := Subtype.ext (zero_smul Γ(X, U) s.1) }

/-- Scalar multiplication in `fixedSectionsModule` agrees with underlying section scaling. -/
theorem fixedSectionsModule_smul_val (E : EquivariantModule σ) {U : X.Opens}
    (hU : U.IsInvariant σ)
    (r : let _ := Scheme.sectionsMulSemiringAction σ hU; FixedPoints.subring Γ(X, U) G)
    (s : E.fixedSectionsAddSubgroup hU) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    let _ := E.fixedSectionsModule hU
    ((r • s : E.fixedSectionsAddSubgroup hU) : Γ(E.M, U)) = r.1 • s.1 := by dsimp only; rfl

/-- $\Gamma(U, \mathcal{O}_X)^G$-linear map $\Gamma(U, \mathcal{M})^G \to \Gamma(U, \mathcal{N})^G$
induced by an equivariant morphism `f : E ⟶ F`. -/
noncomputable def fixedSectionsLinearMap {E F : EquivariantModule σ} (f : E ⟶ F) {U : X.Opens}
    (hU : U.IsInvariant σ) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    let _ := E.fixedSectionsModule hU
    let _ := F.fixedSectionsModule hU
    E.fixedSectionsAddSubgroup hU →ₗ[FixedPoints.subring Γ(X, U) G]
      F.fixedSectionsAddSubgroup hU :=
  let _ := Scheme.sectionsMulSemiringAction σ hU
  let _ := E.sectionsDistribMulAction hU; let _ := F.sectionsDistribMulAction hU
  let _ := E.fixedSectionsModule hU; let _ := F.fixedSectionsModule hU
  { toFun s := ⟨f.hom.app U s.1, fun g ↦ by rw [← hom_app_smul_section f hU g s.1, s.2 g]⟩
    map_add' s₁ s₂ := Subtype.ext (map_add (f.hom.app U).hom s₁.1 s₂.1)
    map_smul' r s := Subtype.ext (f.hom.app_smul r.1 s.1) }

/-- Underlying section value of `fixedSectionsLinearMap f hU s`. -/
@[simp] theorem fixedSectionsLinearMap_apply_coe {E F : EquivariantModule σ} (f : E ⟶ F)
    {U : X.Opens} (hU : U.IsInvariant σ) (s : E.fixedSectionsAddSubgroup hU) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    let _ := E.fixedSectionsModule hU; let _ := F.fixedSectionsModule hU
    ((fixedSectionsLinearMap f hU s : F.fixedSectionsAddSubgroup hU) : Γ(F.M, U)) =
      f.hom.app U s.1 := by dsimp only; rfl

/-- Additive invariant-sections functor
$\Gamma(U, -)^G \colon \mathrm{Mod}^G(\mathcal{O}_X) \to \mathrm{Mod}(\Gamma(U, \mathcal{O}_X)^G)$
over a $G$-invariant open subset $U \subseteq X$. -/
@[expose] noncomputable def fixedSectionsFunctor (σ : G →* Aut X) {U : X.Opens}
    (hU : U.IsInvariant σ) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    EquivariantModule σ ⥤ ModuleCat.{u} (FixedPoints.subring Γ(X, U) G) :=
  let _ := Scheme.sectionsMulSemiringAction σ hU
  { obj E :=
      let _ := E.fixedSectionsModule hU
      ModuleCat.of (FixedPoints.subring Γ(X, U) G) (E.fixedSectionsAddSubgroup hU)
    map {E F} f :=
      let _ := E.fixedSectionsModule hU; let _ := F.fixedSectionsModule hU
      ModuleCat.ofHom (fixedSectionsLinearMap f hU)
    map_id E := by let _ := E.fixedSectionsModule hU; ext s : 2; exact Subtype.ext rfl
    map_comp {E F H} _ _ := by
      let _ := E.fixedSectionsModule hU; let _ := F.fixedSectionsModule hU
      let _ := H.fixedSectionsModule hU; ext s : 2; exact Subtype.ext rfl }

/-- Underlying section value of `(fixedSectionsFunctor σ hU).map f` applied to `s`. -/
theorem fixedSectionsFunctor_map_apply_coe {U : X.Opens} (hU : U.IsInvariant σ)
    {E F : EquivariantModule σ} (f : E ⟶ F) (s : E.fixedSectionsAddSubgroup hU) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    ((show F.fixedSectionsAddSubgroup hU from ((fixedSectionsFunctor σ hU).map f).hom s) :
      Γ(F.M, U)) = f.hom.app U s.1 := by dsimp only; rfl

/-- The invariant-sections functor `fixedSectionsFunctor σ hU` is additive. -/
instance instAdditiveFixedSectionsFunctor (σ : G →* Aut X) {U : X.Opens} (hU : U.IsInvariant σ) :
    let _ := Scheme.sectionsMulSemiringAction σ hU
    (fixedSectionsFunctor σ hU).Additive :=
  let _ := Scheme.sectionsMulSemiringAction σ hU
  { map_add := fun {E F} _ _ ↦ by
      let _ := E.fixedSectionsModule hU; let _ := F.fixedSectionsModule hU
      ext s : 2; exact Subtype.ext rfl }

end EquivariantModule
end SectionRepresentations

end AlgebraicGeometry.Scheme.Modules
