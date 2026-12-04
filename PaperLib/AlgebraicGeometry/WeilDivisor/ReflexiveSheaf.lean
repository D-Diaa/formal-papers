module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
public import TauCeti.CategoryTheory.Monoidal.Rigid.DoubleDual

import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Basic
import TauCeti.AlgebraicGeometry.Modules.Tilde.InternalHom

/-!
# Reflexive $\mathcal{O}_X$-Modules, Bidual Hulls, and Reflexive Tensor Products

For a scheme $X$ and an $\mathcal{O}_X$-module $\mathcal{M}$, write
$\mathcal{M}^\vee := \mathcal{H}\!\mathit{om}_{\mathcal{O}_X}(\mathcal{M}, \mathcal{O}_X)$ for
the internal dual and $\mathcal{M}^{\vee\vee} := (\mathcal{M}^\vee)^\vee$ for the bidual
(reflexive hull). This module develops the canonical categorical infrastructure for reflexive
$\mathcal{O}_X$-modules on an arbitrary scheme $X$, built directly on `TauCeti.doubleDualMap` and
bridged on affine Noetherian schemes to Mathlib's `Module.IsReflexive`:

1. **Reflexivity and functorial bidual hulls** (`IsReflexive`, `reflexiveHull`, `reflexiveHullMap`,
   `reflexiveHullIso`, `instIsReflexiveOfIsLocallyFree`, `IsReflexive.of_iso`, `isReflexive_congr`):
   an $\mathcal{O}_X$-module $\mathcal{M}$ is reflexive iff the canonical evaluation morphism
   `TauCeti.doubleDualMap M : M ⟶ reflexiveHull M` is an isomorphism; every finite locally free
   $\mathcal{O}_X$-module is reflexive, and reflexivity is invariant under isomorphism.
2. **Reflexive tensor products** (`reflexiveTensor`, `reflexiveTensorComm`,
   `reflexiveTensorAssocRaw`): the bidualized tensor product
   $(\mathcal{M} \otimes_{\mathcal{O}_X} \mathcal{N})^{\vee\vee}$ with canonical symmetry and
   triple-tensor associativity isomorphisms.
3. **Affine bridge to `Module.IsReflexive`** (`isReflexive_tilde_iff`): for a Noetherian
   commutative ring $R$ and a finite $R$-module $M$, the associated sheaf $\widetilde{M}$ on
   $\mathrm{Spec}\,R$ is reflexive in `(Spec R).Modules` if and only if $M$ is a reflexive
   $R$-module (`Module.IsReflexive R M`).
4. **Concrete `[Nontrivial]` witnesses on $\mathrm{Spec}\,\mathbb{Z}$** (`isReflexive_tilde_int`,
   `not_isReflexive_tilde_zmod_two`, `exists_nontrivial_isReflexive_and_not_isReflexive`):
   $\mathrm{Spec}\,\mathbb{Z}$ is a nontrivial scheme carrying both a reflexive coherent
   $\mathcal{O}_{\mathrm{Spec}\,\mathbb{Z}}$-module ($\widetilde{\mathbb{Z}}$) and a non-reflexive
   coherent $\mathcal{O}_{\mathrm{Spec}\,\mathbb{Z}}$-module ($\widetilde{\mathbb{Z}/2\mathbb{Z}}$).

## Main declarations

- `AlgebraicGeometry.Scheme.Modules.IsReflexive`,
  `AlgebraicGeometry.Scheme.Modules.isReflexive_iff`,
  `AlgebraicGeometry.Scheme.Modules.instIsReflexiveOfIsLocallyFree`,
  `AlgebraicGeometry.Scheme.Modules.IsReflexive.of_iso`,
  `AlgebraicGeometry.Scheme.Modules.isReflexive_congr`
- `AlgebraicGeometry.Scheme.Modules.reflexiveHull`,
  `AlgebraicGeometry.Scheme.Modules.reflexiveHullMap`,
  `AlgebraicGeometry.Scheme.Modules.reflexiveHullIso`
- `AlgebraicGeometry.Scheme.Modules.reflexiveTensor`,
  `AlgebraicGeometry.Scheme.Modules.reflexiveTensorComm`,
  `AlgebraicGeometry.Scheme.Modules.reflexiveTensorAssocRaw`
- `AlgebraicGeometry.Scheme.Modules.isReflexive_tilde_iff`
- `AlgebraicGeometry.Scheme.Modules.isReflexive_tilde_int`,
  `AlgebraicGeometry.Scheme.Modules.not_isReflexive_tilde_zmod_two`,
  `AlgebraicGeometry.Scheme.Modules.exists_nontrivial_isReflexive_and_not_isReflexive`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory MonoidalClosed BraidedCategory Opposite

namespace AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

/-- An $\mathcal{O}_X$-module $\mathcal{M}$ on a scheme $X$ is *reflexive* if the canonical bidual
evaluation morphism `TauCeti.doubleDualMap M` from `M` into
`((M ⟶[X.Modules] 𝟙_ X.Modules) ⟶[X.Modules] 𝟙_ X.Modules)` is an isomorphism. -/
class IsReflexive {X : Scheme.{u}} (M : X.Modules) : Prop where
  /-- Invertibility of the canonical evaluation morphism into the double dual. -/
  isIso_doubleDualMap : IsIso (TauCeti.doubleDualMap M)

attribute [instance] IsReflexive.isIso_doubleDualMap

/-- Characterization of `Scheme.Modules.IsReflexive` by invertibility of `TauCeti.doubleDualMap`. -/
@[simp, grind =]
theorem isReflexive_iff {X : Scheme.{u}} (M : X.Modules) :
    IsReflexive M ↔ IsIso (TauCeti.doubleDualMap M) :=
  ⟨fun h ↦ h.isIso_doubleDualMap, fun h ↦ ⟨h⟩⟩

/-- Every finite locally free $\mathcal{O}_X$-module is reflexive. -/
instance instIsReflexiveOfIsLocallyFree {X : Scheme.{u}} (M : X.Modules)
    [M.IsLocallyFree] [M.IsFiniteType] : IsReflexive M := by
  let _ : ExactPairing ((ihom M).obj (𝟙_ X.Modules)) M :=
    TauCeti.exactPairingOfIsIsoDualTensorIhom
  exact ⟨TauCeti.isIso_doubleDualMap_of_exactPairing ((ihom M).obj (𝟙_ X.Modules))⟩

/-- The reflexive hull (bidual) $\mathcal{M}^{\vee\vee} :=
\mathcal{H}\!\mathit{om}_{\mathcal{O}_X}(\mathcal{H}\!\mathit{om}_{\mathcal{O}_X}(\mathcal{M},
\mathcal{O}_X), \mathcal{O}_X)$ of an $\mathcal{O}_X$-module $\mathcal{M}$. -/
def reflexiveHull {X : Scheme.{u}} (M : X.Modules) : X.Modules :=
  (M ⟶[X.Modules] 𝟙_ X.Modules) ⟶[X.Modules] 𝟙_ X.Modules

/-- Definitional unfolding of `reflexiveHull`. -/
theorem reflexiveHull_def {X : Scheme.{u}} (M : X.Modules) :
    reflexiveHull M = ((M ⟶[X.Modules] 𝟙_ X.Modules) ⟶[X.Modules] 𝟙_ X.Modules) := rfl

/-- Functoriality of `reflexiveHull` on morphisms of $\mathcal{O}_X$-modules. -/
def reflexiveHullMap {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) :
    reflexiveHull M ⟶ reflexiveHull N :=
  (pre ((pre f).app (𝟙_ X.Modules))).app (𝟙_ X.Modules)

/-- Definitional unfolding of `reflexiveHullMap`. -/
theorem reflexiveHullMap_def {X : Scheme.{u}} {M N : X.Modules} (f : M ⟶ N) :
    reflexiveHullMap f = (pre ((pre f).app (𝟙_ X.Modules))).app (𝟙_ X.Modules) := rfl

/-- `reflexiveHullMap` preserves identity morphisms. -/
@[simp, grind =]
lemma reflexiveHullMap_id {X : Scheme.{u}} (M : X.Modules) :
    reflexiveHullMap (𝟙 M) = 𝟙 (reflexiveHull M) := by
  simp [reflexiveHullMap_def, reflexiveHull_def]

/-- `reflexiveHullMap` preserves composition of morphisms of $\mathcal{O}_X$-modules. -/
@[simp, reassoc, grind =]
lemma reflexiveHullMap_comp {X : Scheme.{u}} {M N P : X.Modules} (f : M ⟶ N) (g : N ⟶ P) :
    reflexiveHullMap (f ≫ g) = reflexiveHullMap f ≫ reflexiveHullMap g := by
  rw [reflexiveHullMap_def, reflexiveHullMap_def, reflexiveHullMap_def,
    pre_map, NatTrans.comp_app, pre_map]
  rfl

/-- Isomorphism on reflexive hulls induced by an isomorphism of $\mathcal{O}_X$-modules. -/
def reflexiveHullIso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    reflexiveHull M ≅ reflexiveHull N where
  hom := reflexiveHullMap e.hom
  inv := reflexiveHullMap e.inv
  hom_inv_id := by rw [← reflexiveHullMap_comp, e.hom_inv_id, reflexiveHullMap_id]
  inv_hom_id := by rw [← reflexiveHullMap_comp, e.inv_hom_id, reflexiveHullMap_id]

/-- Forward morphism of `reflexiveHullIso e`. -/
@[simp, grind =]
lemma reflexiveHullIso_hom {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    (reflexiveHullIso e).hom = reflexiveHullMap e.hom := rfl

/-- Inverse morphism of `reflexiveHullIso e`. -/
@[simp, grind =]
lemma reflexiveHullIso_inv {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    (reflexiveHullIso e).inv = reflexiveHullMap e.inv := rfl

/-- Reflexivity of $\mathcal{O}_X$-modules is invariant under module isomorphism. -/
theorem IsReflexive.of_iso {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) [IsReflexive M] :
    IsReflexive N := by
  rw [isReflexive_iff]
  have _ : IsIso ((pre ((pre e.inv).app (𝟙_ X.Modules))).app (𝟙_ X.Modules)) :=
    (reflexiveHullIso e.symm).isIso_hom
  have _ : IsIso (TauCeti.doubleDualMap N ≫
      (pre ((pre e.inv).app (𝟙_ X.Modules))).app (𝟙_ X.Modules)) := by
    rw [← TauCeti.doubleDualMap_naturality e.inv]
    infer_instance
  exact IsIso.of_isIso_comp_right (TauCeti.doubleDualMap N)
    ((pre ((pre e.inv).app (𝟙_ X.Modules))).app (𝟙_ X.Modules))

/-- Equivalence invariance of `Scheme.Modules.IsReflexive`. -/
theorem isReflexive_congr {X : Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    IsReflexive M ↔ IsReflexive N :=
  ⟨fun _ ↦ IsReflexive.of_iso e, fun _ ↦ IsReflexive.of_iso e.symm⟩

/-- The reflexive tensor product $(\mathcal{M} \otimes_{\mathcal{O}_X} \mathcal{N})^{\vee\vee}$ of
two $\mathcal{O}_X$-modules. -/
def reflexiveTensor {X : Scheme.{u}} (M N : X.Modules) : X.Modules :=
  reflexiveHull (M ⊗ N)

/-- Definitional unfolding of `reflexiveTensor`. -/
theorem reflexiveTensor_def {X : Scheme.{u}} (M N : X.Modules) :
    reflexiveTensor M N = reflexiveHull (M ⊗ N) := rfl

/-- Symmetry isomorphism $(\mathcal{M} \otimes \mathcal{N})^{\vee\vee} \cong
(\mathcal{N} \otimes \mathcal{M})^{\vee\vee}$ of the reflexive tensor product. -/
def reflexiveTensorComm {X : Scheme.{u}} (M N : X.Modules) :
    reflexiveTensor M N ≅ reflexiveTensor N M :=
  reflexiveHullIso (β_ M N)

/-- Forward morphism of `reflexiveTensorComm M N`. -/
@[simp, grind =]
lemma reflexiveTensorComm_hom {X : Scheme.{u}} (M N : X.Modules) :
    (reflexiveTensorComm M N).hom = reflexiveHullMap (β_ M N).hom := rfl

/-- Inverse morphism of `reflexiveTensorComm M N`. -/
@[simp, grind =]
lemma reflexiveTensorComm_inv {X : Scheme.{u}} (M N : X.Modules) :
    (reflexiveTensorComm M N).inv = reflexiveHullMap (β_ M N).inv := rfl

/-- Associativity isomorphism $((\mathcal{L} \otimes \mathcal{M}) \otimes \mathcal{N})^{\vee\vee}
\cong (\mathcal{L} \otimes (\mathcal{M} \otimes \mathcal{N}))^{\vee\vee}$ on biduals of triple
tensor products. -/
def reflexiveTensorAssocRaw {X : Scheme.{u}} (L M N : X.Modules) :
    reflexiveHull ((L ⊗ M) ⊗ N) ≅ reflexiveHull (L ⊗ (M ⊗ N)) :=
  reflexiveHullIso (α_ L M N)

/-- Forward morphism of `reflexiveTensorAssocRaw L M N`. -/
@[simp, grind =]
lemma reflexiveTensorAssocRaw_hom {X : Scheme.{u}} (L M N : X.Modules) :
    (reflexiveTensorAssocRaw L M N).hom = reflexiveHullMap (α_ L M N).hom := rfl

/-- Inverse morphism of `reflexiveTensorAssocRaw L M N`. -/
@[simp, grind =]
lemma reflexiveTensorAssocRaw_inv {X : Scheme.{u}} (L M N : X.Modules) :
    (reflexiveTensorAssocRaw L M N).inv = reflexiveHullMap (α_ L M N).inv := rfl

/-! ### Affine Bridge to `Module.IsReflexive` -/

section AffineBridge

private lemma isIso_doubleDualMap_moduleCat_iff {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    IsIso (TauCeti.doubleDualMap M) ↔ Module.IsReflexive R M := by
  let e₁ : (M ⟶[ModuleCat.{u} R] 𝟙_ (ModuleCat.{u} R)) ≃ₗ[R] Module.Dual R M :=
    ModuleCat.homLinearEquiv
  let e₂ : ((M ⟶[ModuleCat.{u} R] 𝟙_ (ModuleCat.{u} R)) ⟶[ModuleCat.{u} R]
      𝟙_ (ModuleCat.{u} R)) ≃ₗ[R] Module.Dual R (Module.Dual R M) :=
    ModuleCat.homLinearEquiv.trans e₁.symm.dualMap
  have hcomp : (fun m : M ↦ e₂ ((TauCeti.doubleDualMap M) m)) = Module.Dual.eval R M := by
    funext m
    ext f
    change ((TauCeti.doubleDualMap M) m).hom (e₁.symm f) = f m
    rw [← ModuleCat.monoidalClosed_uncurry (TauCeti.doubleDualMap M) (e₁.symm f) m,
      TauCeti.uncurry_doubleDualMap]
    change ((ihom.ev M).app (𝟙_ (ModuleCat.{u} R)))
      ((β_ (M ⟶[ModuleCat.{u} R] 𝟙_ (ModuleCat.{u} R)) M).hom (e₁.symm f ⊗ₜ[R] m)) = f m
    rw [ModuleCat.MonoidalCategory.braiding_hom_apply, ← MonoidalClosed.uncurry_id_eq_ev,
      ModuleCat.monoidalClosed_uncurry]
    rfl
  rw [ConcreteCategory.isIso_iff_bijective]
  constructor
  · intro h
    refine ⟨?_⟩
    rw [← hcomp]
    exact e₂.bijective.comp h
  · intro h
    have hbij : Function.Bijective (fun m : M ↦ e₂ ((TauCeti.doubleDualMap M) m)) := by
      rw [hcomp]
      exact Module.bijective_dual_eval R M
    exact (Function.Bijective.of_comp_iff' e₂.bijective _).mp hbij

@[reassoc]
private lemma tilde_braided {R : CommRingCat.{u}} (M N : ModuleCat.{u} R) :
    Functor.LaxMonoidal.μ (tilde.functor R) M N ≫ (tilde.functor R).map (β_ M N).hom =
      (β_ ((tilde.functor R).obj M) ((tilde.functor R).obj N)).hom ≫
        Functor.LaxMonoidal.μ (tilde.functor R) N M := by
  let F : (Spec R).Modules ⥤ PresheafOfModulesOfCommRing.{u} (Spec R).presheaf :=
    _root_.SheafOfModules.forget _
  let _ : F.LaxBraided := TauCeti.SheafOfModules.forgetLaxBraided (Spec R).sheaf
  rw [← cancel_epi (Functor.OplaxMonoidal.δ (tilde.functor R) M N),
    Functor.Monoidal.δ_μ_assoc]
  refine TauCeti.AlgebraicGeometry.tilde_hom_ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | add x y hx hy =>
    rw [map_add]
    have hl := (((tilde.functor R).map (β_ M N).hom).val.app (.op ⊤)).hom.map_add
      (tilde.toOpen (M ⊗ N) ⊤ x) (tilde.toOpen (M ⊗ N) ⊤ y)
    have hr := ((Functor.OplaxMonoidal.δ (tilde.functor R) M N ≫
        (β_ ((tilde.functor R).obj M) ((tilde.functor R).obj N)).hom ≫
        Functor.LaxMonoidal.μ (tilde.functor R) N M).val.app (.op ⊤)).hom.map_add
      (tilde.toOpen (M ⊗ N) ⊤ x) (tilde.toOpen (M ⊗ N) ⊤ y)
    exact hl.trans ((congrArg₂ (· + ·) hx hy).trans hr.symm)
  | tmul m n =>
    have hL : ((tilde.functor R).map (β_ M N).hom).val.app (.op ⊤)
        (tilde.toOpen (M ⊗ N) ⊤ (m ⊗ₜ[R] n)) = tilde.toOpen (N ⊗ M) ⊤ (n ⊗ₜ[R] m) :=
      (TauCeti.AlgebraicGeometry.tilde_map_val_app_toOpen
        (β_ M N).hom ⊤ (m ⊗ₜ[R] n)).trans rfl
    rw [hL]
    have hμMN := TauCeti.AlgebraicGeometry.tilde_μ_app_top_toOpen M N m n
    have hμNM := TauCeti.AlgebraicGeometry.tilde_μ_app_top_toOpen N M n m
    change tilde.toOpen (N ⊗ M) ⊤ (n ⊗ₜ[R] m) =
      (F.map (Functor.OplaxMonoidal.δ (tilde.functor R) M N ≫
        (β_ ((tilde.functor R).obj M) ((tilde.functor R).obj N)).hom ≫
        Functor.LaxMonoidal.μ (tilde.functor R) N M)).app' (.op ⊤)
          (tilde.toOpen (M ⊗ N) ⊤ (m ⊗ₜ[R] n))
    rw [← hμMN, ← hμNM]
    let tM : (Spec R).Modules := (tilde.functor R).obj M
    let tN : (Spec R).Modules := (tilde.functor R).obj N
    let p : ((F.obj tM) ⊗ (F.obj tN)).obj (.op ⊤) :=
      (tilde.toOpen M ⊤ m : (F.obj tM).obj (.op ⊤)) ⊗ₜ
        (tilde.toOpen N ⊤ n : (F.obj tN).obj (.op ⊤))
    let q : ((F.obj tN) ⊗ (F.obj tM)).obj (.op ⊤) :=
      (tilde.toOpen N ⊤ n : (F.obj tN).obj (.op ⊤)) ⊗ₜ
        (tilde.toOpen M ⊤ m : (F.obj tM).obj (.op ⊤))
    have h1 : (F.map (Functor.OplaxMonoidal.δ (tilde.functor R) M N ≫
        (β_ tM tN).hom ≫ Functor.LaxMonoidal.μ (tilde.functor R) N M)).app' (.op ⊤)
          ((F.map (Functor.LaxMonoidal.μ (tilde.functor R) M N)).app' (.op ⊤)
            ((Functor.LaxMonoidal.μ F tM tN).app' (.op ⊤) p)) =
        (F.map ((β_ tM tN).hom ≫
          Functor.LaxMonoidal.μ (tilde.functor R) N M)).app' (.op ⊤)
            ((Functor.LaxMonoidal.μ F tM tN).app' (.op ⊤) p) := by
      have hcancel : Functor.LaxMonoidal.μ (tilde.functor R) M N ≫
          Functor.OplaxMonoidal.δ (tilde.functor R) M N ≫
          (β_ tM tN).hom ≫ Functor.LaxMonoidal.μ (tilde.functor R) N M =
          (β_ tM tN).hom ≫ Functor.LaxMonoidal.μ (tilde.functor R) N M :=
        Functor.Monoidal.μ_δ_assoc _ _ _ _
      have hmap := congrArg (fun g ↦ (F.map g).app' (.op ⊤)
        ((Functor.LaxMonoidal.μ F tM tN).app' (.op ⊤) p)) hcancel
      exact hmap
    have h2 : (F.map ((β_ tM tN).hom ≫
        Functor.LaxMonoidal.μ (tilde.functor R) N M)).app' (.op ⊤)
          ((Functor.LaxMonoidal.μ F tM tN).app' (.op ⊤) p) =
        (F.map (Functor.LaxMonoidal.μ (tilde.functor R) N M)).app' (.op ⊤)
          ((Functor.LaxMonoidal.μ F tN tM).app' (.op ⊤)
            ((β_ (F.obj tM) (F.obj tN)).hom.app' (.op ⊤) p)) := by
      have hbraid : (Functor.LaxMonoidal.μ F tM tN ≫
          F.map ((β_ tM tN).hom ≫ Functor.LaxMonoidal.μ (tilde.functor R) N M)) =
          ((β_ (F.obj tM) (F.obj tN)).hom ≫ Functor.LaxMonoidal.μ F tN tM ≫
            F.map (Functor.LaxMonoidal.μ (tilde.functor R) N M)) := by
        rw [F.map_comp, ← Category.assoc, Functor.LaxBraided.braided (F := F) tM tN,
          Category.assoc]
      exact congrArg (fun g ↦ g.app' (.op ⊤) p) hbraid
    have h3 : (β_ (F.obj tM) (F.obj tN)).hom.app' (.op ⊤) p = q := rfl
    exact (h1.trans (h2.trans (congrArg _ (congrArg _ h3)))).symm

private lemma tilde_map_doubleDualMap_comp {R : CommRingCat.{u}} (M : ModuleCat.{u} R) :
    let F := tilde.functor R
    let dualComp (Y : ModuleCat.{u} R) :
        F.obj (Y ⟶[ModuleCat.{u} R] 𝟙_ (ModuleCat.{u} R)) ⟶
          (F.obj Y ⟶[(Spec R).Modules] 𝟙_ (Spec R).Modules) :=
      (F.ihomComparison Y).app (𝟙_ (ModuleCat.{u} R)) ≫
        (ihom (F.obj Y)).map (Functor.OplaxMonoidal.η F)
    F.map (TauCeti.doubleDualMap M) ≫ dualComp (M ⟶[ModuleCat.{u} R] 𝟙_ (ModuleCat.{u} R)) =
      TauCeti.doubleDualMap (F.obj M) ≫ (pre (dualComp M)).app (𝟙_ (Spec R).Modules) := by
  intro F dualComp
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_eq,
    Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← F.map_comp_assoc,
    TauCeti.whiskerLeft_doubleDualMap_comp_ev, F.map_comp_assoc,
    uncurry_pre_app, TauCeti.uncurry_doubleDualMap, braiding_naturality_left_assoc,
    Functor.whiskerLeft_ihomComparison_app_unit_comp_map_η_comp_ev,
    tilde_braided_assoc]

/-- **Affine reflexivity bridge:** for a Noetherian commutative ring $R$ and a finite $R$-module
$M$, the associated quasicoherent sheaf $\widetilde{M}$ on $\mathrm{Spec}\,R$ is reflexive in
`(Spec R).Modules` if and only if $M$ is a reflexive $R$-module (`Module.IsReflexive R M`). -/
theorem isReflexive_tilde_iff {R : CommRingCat.{u}} [IsNoetherianRing R]
    (M : ModuleCat.{u} R) [Module.Finite R M] :
    IsReflexive ((tilde.functor R).obj M) ↔ Module.IsReflexive R M := by
  rw [isReflexive_iff, ← isIso_doubleDualMap_moduleCat_iff M]
  let F := tilde.functor R
  let Mdual : ModuleCat.{u} R := M ⟶[ModuleCat.{u} R] 𝟙_ (ModuleCat.{u} R)
  have _ : Module.FinitePresentation R M := Module.finitePresentation_of_finite R M
  have hnoeth : IsNoetherian R (M →ₗ[R] R) := isNoetherian_linearMap R R M
  have _ : Module.Finite R (M →ₗ[R] R) := ⟨hnoeth.noetherian ⊤⟩
  have _ : Module.Finite R Mdual := Module.Finite.equiv (ModuleCat.homLinearEquiv (M := M)
    (N := 𝟙_ (ModuleCat.{u} R))).symm
  have _ : Module.FinitePresentation R Mdual := Module.finitePresentation_of_finite R Mdual
  let dualComp (Y : ModuleCat.{u} R) :
      F.obj (Y ⟶[ModuleCat.{u} R] 𝟙_ (ModuleCat.{u} R)) ⟶
        (F.obj Y ⟶[(Spec R).Modules] 𝟙_ (Spec R).Modules) :=
    (F.ihomComparison Y).app (𝟙_ (ModuleCat.{u} R)) ≫
      (ihom (F.obj Y)).map (Functor.OplaxMonoidal.η F)
  have _ : IsIso ((F.ihomComparison M).app (𝟙_ (ModuleCat.{u} R))) :=
    NatIso.isIso_app_of_isIso (F.ihomComparison M) _
  have _ : IsIso ((F.ihomComparison Mdual).app (𝟙_ (ModuleCat.{u} R))) :=
    NatIso.isIso_app_of_isIso (F.ihomComparison Mdual) _
  have _ : IsIso (dualComp M) := by
    dsimp [dualComp]
    infer_instance
  have _ : IsIso (dualComp Mdual) := by
    dsimp [dualComp]
    infer_instance
  have hpre : IsIso (pre (dualComp M)) := MonoidalClosed.pre_isIso (asIso (dualComp M))
  have _ : IsIso ((pre (dualComp M)).app (𝟙_ (Spec R).Modules)) :=
    (NatTrans.isIso_iff_isIso_app _).mp hpre _
  have hsq : F.map (TauCeti.doubleDualMap M) ≫ dualComp Mdual =
      TauCeti.doubleDualMap (F.obj M) ≫ (pre (dualComp M)).app (𝟙_ (Spec R).Modules) :=
    tilde_map_doubleDualMap_comp M
  constructor
  · intro h
    have _ : IsIso (F.map (TauCeti.doubleDualMap M) ≫ dualComp Mdual) := by
      rw [hsq]
      infer_instance
    have _ : IsIso (F.map (TauCeti.doubleDualMap M)) :=
      IsIso.of_isIso_comp_right (F.map (TauCeti.doubleDualMap M)) (dualComp Mdual)
    exact isIso_of_reflects_iso (TauCeti.doubleDualMap M) F
  · intro h
    have _ : IsIso (TauCeti.doubleDualMap (F.obj M) ≫
        (pre (dualComp M)).app (𝟙_ (Spec R).Modules)) := by
      rw [← hsq]
      infer_instance
    exact IsIso.of_isIso_comp_right (TauCeti.doubleDualMap (F.obj M))
      ((pre (dualComp M)).app (𝟙_ (Spec R).Modules))

end AffineBridge

/-! ### Concrete `[Nontrivial]` Witnesses on $\mathrm{Spec}\,\mathbb{Z}$ -/

section Witnesses

private lemma not_moduleIsReflexive_int_zmod_two : ¬ Module.IsReflexive ℤ (ZMod 2) := by
  intro h
  have hzero : Module.Dual.eval ℤ (ZMod 2) (1 : ZMod 2) = 0 := by
    ext f
    have h2 : (2 : ℤ) * f (1 : ZMod 2) = 0 := by
      calc
        (2 : ℤ) * f (1 : ZMod 2) = f ((2 : ℤ) • (1 : ZMod 2)) := by
          rw [f.map_smul]
          rfl
        _ = f 0 := congrArg f (by decide)
        _ = 0 := map_zero f
    exact (mul_eq_zero.mp h2).resolve_left (by decide)
  have h10 : (1 : ZMod 2) = 0 :=
    (Module.bijective_dual_eval ℤ (ZMod 2)).1 (hzero.trans (map_zero _).symm)
  exact one_ne_zero h10

private lemma nontrivial_spec_int : Nontrivial (Spec (.of ℤ)) := by
  have _ : NoZeroDivisors (ZMod 2) := ⟨by decide⟩
  refine ⟨⟨⊥, Ideal.isPrime_bot⟩,
    ⟨RingHom.ker (Int.castRingHom (ZMod 2)), RingHom.ker_isPrime _⟩, ?_⟩
  intro h
  have hmem : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := by
    have hid : (⊥ : Ideal ℤ) = RingHom.ker (Int.castRingHom (ZMod 2)) :=
      congrArg PrimeSpectrum.asIdeal h
    rw [hid, RingHom.mem_ker]
    decide
  exact (by decide : (2 : ℤ) ≠ 0) (Ideal.mem_bot.mp hmem)

/-- The structure sheaf $\widetilde{\mathbb{Z}}$ on $\mathrm{Spec}\,\mathbb{Z}$ is reflexive. -/
theorem isReflexive_tilde_int :
    IsReflexive ((tilde.functor (.of ℤ)).obj (ModuleCat.of ℤ ℤ)) :=
  (isReflexive_tilde_iff (R := .of ℤ) (ModuleCat.of ℤ ℤ)).mpr inferInstance

/-- The torsion skyscraper sheaf $\widetilde{\mathbb{Z}/2\mathbb{Z}}$ on
$\mathrm{Spec}\,\mathbb{Z}$ is not reflexive. -/
theorem not_isReflexive_tilde_zmod_two :
    ¬ IsReflexive ((tilde.functor (.of ℤ)).obj (ModuleCat.of ℤ (ZMod 2))) := by
  rw [isReflexive_tilde_iff (R := .of ℤ)]
  exact not_moduleIsReflexive_int_zmod_two

/-- Concrete `[Nontrivial]` non-vacuity and non-tautology witness on $\mathrm{Spec}\,\mathbb{Z}$:
$\mathrm{Spec}\,\mathbb{Z}$ is a nontrivial scheme admitting both a reflexive and a non-reflexive
coherent (finite-type quasicoherent) $\mathcal{O}_{\mathrm{Spec}\,\mathbb{Z}}$-module. -/
theorem exists_nontrivial_isReflexive_and_not_isReflexive :
    Nontrivial (Spec (.of ℤ)) ∧
      (∃ M : (Spec (.of ℤ)).Modules,
        M.IsQuasicoherent ∧ M.IsFiniteType ∧ IsReflexive M) ∧
      (∃ N : (Spec (.of ℤ)).Modules,
        N.IsQuasicoherent ∧ N.IsFiniteType ∧ ¬ IsReflexive N) :=
  ⟨nontrivial_spec_int,
    ⟨(tilde.functor (.of ℤ)).obj (ModuleCat.of ℤ ℤ),
      inferInstance,
      inferInstanceAs (tilde (R := .of ℤ) (ModuleCat.of ℤ ℤ)).IsFiniteType,
      isReflexive_tilde_int⟩,
    ⟨(tilde.functor (.of ℤ)).obj (ModuleCat.of ℤ (ZMod 2)),
      inferInstance,
      inferInstanceAs (tilde (R := .of ℤ) (ModuleCat.of ℤ (ZMod 2))).IsFiniteType,
      not_isReflexive_tilde_zmod_two⟩⟩

end Witnesses

end

end AlgebraicGeometry.Scheme.Modules
