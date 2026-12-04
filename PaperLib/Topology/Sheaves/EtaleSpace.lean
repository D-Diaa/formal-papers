module

public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.Topology.Instances.Int
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.Sheaves.Sheafify
public import TauCeti.Topology.Sheaves.EtaleSpace
public import TauCeti.Topology.Sheaves.LocallyConstant.Basic

import Mathlib.Topology.Instances.Real.Lemmas
import TauCeti.Topology.SeparatedMap
import TauCeti.Topology.Sheaves.LocallyConstant.Stalks

/-!
# Étalé Spaces, Continuous-Section Sheaves, Sheafification, and Separatedness

This module extends `Mathlib.Topology.Sheaves.EtaleSpace`, `Mathlib.Topology.Sheaves.Sheafify`,
`TauCeti.Topology.Sheaves.EtaleSpace`, `TauCeti.Topology.SeparatedMap`, and
`TauCeti.Topology.Sheaves.LocallyConstant.Stalks` with the continuous-section sheaf of a map into
a topological space, functoriality and local-homeomorphism regularity of induced étalé maps, the
canonical isomorphism between `TopCat.Presheaf.sheafify` and the sheaf of continuous sections of
the étalé projection, the three-way sheaf criterion, separatedness and Hausdorffness criteria via
germ-coincidence loci, unique continuation on preconnected open sets, and witnesses on `ℝ`.

## Main declarations

- `TopCat.continuousSectionLocal`, `TopCat.continuousSectionPresheaf`,
  `TopCat.continuousSectionSheaf`, `TopCat.Presheaf.toEtaleSectionPresheaf`,
  `TopCat.Presheaf.EtaleSpace.map`: continuous-section sheaf, étalé germ transformation, and
  induced étalé map.
- `TopCat.Presheaf.EtaleSpace.isLocalHomeomorph_map`,
  `TopCat.Presheaf.EtaleSpace.homeomorphOfBijective`,
  `TopCat.Presheaf.EtaleSpace.homeomorphOfIso`,
  `IsLocalHomeomorph.stalkContinuousSectionEquiv`: local-homeomorphism regularity, homeomorphism
  upgrades over `X`, and stalk-to-fiber bijection.
- `TopCat.Presheaf.continuous_etaleSection_iff_isLocallyGerm`,
  `TopCat.Presheaf.sheafifyIsoEtaleSectionSheaf`,
  `TopCat.Presheaf.toSheafify_comp_sheafifyIsoEtaleSectionSheaf_hom`,
  `TopCat.Presheaf.isSheaf_tfae_etaleSection`,
  `TopCat.Presheaf.isSheaf_iff_isIso_toEtaleSectionPresheaf`,
  `TopCat.Presheaf.isSheaf_iff_forall_bijective_toEtaleSectionPresheaf`: sheafification
  isomorphism and three-way sheaf criterion.
- `TopCat.Presheaf.germEqLocus`, `TopCat.Presheaf.isOpen_germEqLocus`,
  `TopCat.Presheaf.isSeparatedMap_base_iff_isClosed_germEqLocus`,
  `TopCat.Presheaf.isSeparatedMap_base_iff_isClopen_germEqLocus`,
  `TopCat.Presheaf.t2Space_etaleSpace_iff_isSeparatedMap_base`,
  `TopCat.Presheaf.eq_of_germ_eq_of_isPreconnected`: germ-coincidence locus, separatedness and
  Hausdorffness criteria, and unique continuation on preconnected open sets.
- `TopCat.reluSection`, `TopCat.zeroSection`,
  `TopCat.not_isSeparatedMap_base_presheafToTop_real`,
  `TopCat.not_t2Space_etaleSpace_presheafToTop_real`,
  `TopCat.isSeparatedMap_base_locallyConstantPresheaf_real_int`,
  `TopCat.t2Space_etaleSpace_locallyConstantPresheaf_real_int`,
  `TopCat.isSeparatedMap_base_presheafToTop_real_int`,
  `TopCat.t2Space_etaleSpace_presheafToTop_real_int`: sharpness and non-vacuity witnesses on `ℝ`.
-/

public section

open CategoryTheory Function Opposite Set TopologicalSpace Topology

namespace TopCat

universe v u w

/-! ### Continuous partial sections and the continuous-section sheaf -/

section ContinuousSection

variable {X : TopCat.{v}} {E : Type u} [TopologicalSpace E]

/-- Local predicate on partial maps `U → E` asserting continuity and `p (σ x) = x`. -/
@[expose] def continuousSectionLocal (p : E → X) : LocalPredicate (Function.const X E) :=
  (continuousLocal X E).and (isSection p)

/-- Definitional unfolding of `TopCat.continuousSectionLocal`. -/
lemma continuousSectionLocal_def (p : E → X) :
    continuousSectionLocal p = (continuousLocal X E).and (isSection p) := rfl

/-- Characterization of `(continuousSectionLocal p).pred σ` as continuity plus the section
condition `p (σ x) = x`. -/
@[grind =] lemma continuousSectionLocal_pred {p : E → X} {U : Opens X} (σ : U → E) :
    (continuousSectionLocal p).pred σ ↔ Continuous σ ∧ ∀ x : U, p (σ x) = x.1 := by
  simp [continuousSectionLocal, LocalPredicate.and, PrelocalPredicate.and, continuousLocal,
    isSection, funext_iff]

/-- The presheaf of continuous partial sections of `p : E → X` over open subsets of `X`. -/
@[expose] def continuousSectionPresheaf (p : E → X) : X.Presheaf (Type (max v u)) :=
  subpresheafToTypes (continuousSectionLocal p).toPrelocalPredicate

/-- Definitional unfolding of `TopCat.continuousSectionPresheaf`. -/
lemma continuousSectionPresheaf_def (p : E → X) :
    continuousSectionPresheaf p =
      subpresheafToTypes (continuousSectionLocal p).toPrelocalPredicate := rfl

/-- Sections of `TopCat.continuousSectionPresheaf p` over `U` are subtypes of maps `U → E`
satisfying `continuousSectionLocal p`. -/
@[simp, grind =] lemma continuousSectionPresheaf_obj (p : E → X) (U : (Opens X)ᵒᵖ) :
    (continuousSectionPresheaf p).obj U = {σ : U.unop → E // (continuousSectionLocal p).pred σ} :=
  rfl

/-- Restriction of a continuous partial section along an open inclusion `i` evaluates by
precomposition. -/
@[simp, grind =] lemma continuousSectionPresheaf_map_coe {p : E → X} {U V : (Opens X)ᵒᵖ} (i : U ⟶ V)
    (σ : (continuousSectionPresheaf p).obj U) (x : V.unop) :
    dsimp% (((continuousSectionPresheaf p).map i σ).1 x = σ.1 (i.unop x)) := rfl

/-- Continuous partial sections of `p : E → X` satisfy the sheaf condition on `X`. -/
theorem isSheaf_continuousSectionPresheaf (p : E → X) : (continuousSectionPresheaf p).IsSheaf :=
  subpresheafToTypes.isSheaf (continuousSectionLocal p)

/-- The sheaf of continuous partial sections of `p : E → X` over open subsets of `X`. -/
@[expose] def continuousSectionSheaf (p : E → X) : X.Sheaf (Type (max v u)) :=
  subsheafToTypes (continuousSectionLocal p)

/-- Definitional unfolding of `TopCat.continuousSectionSheaf`. -/
lemma continuousSectionSheaf_def (p : E → X) :
    continuousSectionSheaf p = subsheafToTypes (continuousSectionLocal p) := rfl

/-- The underlying presheaf of `TopCat.continuousSectionSheaf p` is
`TopCat.continuousSectionPresheaf p`. -/
@[simp, grind =] lemma continuousSectionSheaf_presheaf (p : E → X) :
    (continuousSectionSheaf p).presheaf = continuousSectionPresheaf p := rfl

/-- The underlying map `U → E` of a section of `TopCat.continuousSectionPresheaf p` is continuous.
-/
@[fun_prop] lemma continuous_coe_continuousSection {p : E → X} {U : Opens X}
    (σ : (continuousSectionPresheaf p).obj (op U)) : Continuous σ.1 :=
  ((continuousSectionLocal_pred σ.1).mp σ.2).1

/-- A continuous partial section `σ` of `p : E → X` over `U` satisfies `p (σ x) = x`. -/
lemma continuousSection_base_apply {p : E → X} {U : Opens X}
    (σ : (continuousSectionPresheaf p).obj (op U)) (x : U) : p (σ.1 x) = x.1 :=
  ((continuousSectionLocal_pred σ.1).mp σ.2).2 x

/-- Extensionality for continuous partial sections of `p : E → X` over `U`. -/
@[ext] lemma continuousSection_ext {p : E → X} {U : Opens X}
    {σ τ : (continuousSectionPresheaf p).obj (op U)} (h : ∀ x : U, σ.1 x = τ.1 x) : σ = τ :=
  Subtype.ext (funext h)

end ContinuousSection

/-! ### Stalk-to-fiber bijection for local homeomorphisms -/

section StalkContinuousSection

variable {X : TopCat.{v}} {E : Type v} [TopologicalSpace E]

/-- For a local homeomorphism `p : E → X`, evaluating germs of continuous partial sections at
`x : X` is injective. -/
theorem stalkToFiber_continuousSectionLocal_injective {p : E → X} (hp : IsLocalHomeomorph p)
    (x : X) : Function.Injective (stalkToFiber (continuousSectionLocal p) x) := by
  refine TopCat.stalkToFiber_injective (continuousSectionLocal p) x ?_
  intro U V fU hfU fV hfV hxy
  obtain ⟨hfUc, hfUp⟩ := (continuousSectionLocal_pred fU).mp hfU
  obtain ⟨hfVc, hfVp⟩ := (continuousSectionLocal_pred fV).mp hfV
  obtain ⟨W, hWopen, hxW, hinj⟩ := hp.isLocallyInjective (fU ⟨x, U.2⟩)
  let W₁ : Opens X := ⟨Subtype.val '' (fU ⁻¹' W),
    U.1.isOpen.isOpenMap_subtype_val _ (hWopen.preimage hfUc)⟩
  let W₂ : Opens X := ⟨Subtype.val '' (fV ⁻¹' W),
    V.1.isOpen.isOpenMap_subtype_val _ (hWopen.preimage hfVc)⟩
  have hW₁U : W₁ ≤ U.1 := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hW₂V : W₂ ≤ V.1 := by rintro _ ⟨y, -, rfl⟩; exact y.2
  refine ⟨⟨W₁ ⊓ W₂, ⟨⟨⟨x, U.2⟩, hxW, rfl⟩,
      ⟨⟨x, V.2⟩, by change fV ⟨x, V.2⟩ ∈ W; rwa [← hxy], rfl⟩⟩⟩,
    homOfLE (inf_le_left.trans hW₁U), homOfLE (inf_le_right.trans hW₂V), fun w ↦ ?_⟩
  obtain ⟨⟨⟨u, hu⟩, huW, hu_eq⟩, ⟨⟨v, hv⟩, hvW, hv_eq⟩⟩ := w.2
  have huv_U : (⟨w.1, (inf_le_left.trans hW₁U) w.2⟩ : U.1) = ⟨u, hu⟩ := Subtype.ext hu_eq.symm
  have huv_V : (⟨w.1, (inf_le_right.trans hW₂V) w.2⟩ : V.1) = ⟨v, hv⟩ := Subtype.ext hv_eq.symm
  exact hinj (by change fU ⟨w.1, _⟩ ∈ W; rwa [huv_U])
    (by change fV ⟨w.1, _⟩ ∈ W; rwa [huv_V]) (by rw [hfUp, hfVp]; rfl)

/-- Evaluating any germ in `(continuousSectionSheaf p).presheaf.stalk x` lands in the fiber
`{e : E // p e = x}`. -/
theorem stalkToFiber_continuousSectionLocal_mem_fiber {p : E → X} (x : X)
    (g : (continuousSectionSheaf p).presheaf.stalk x) :
    p (stalkToFiber (continuousSectionLocal p) x g) = x := by
  obtain ⟨U, hxU, σ, rfl⟩ := (subsheafToTypes (continuousSectionLocal p)).presheaf.exists_germ_eq g
  rw [stalkToFiber_germ]; exact ((continuousSectionLocal_pred σ.1).mp σ.2).2 ⟨x, hxU⟩

/-- Every point in the fiber `p ⁻¹' {x}` of a local homeomorphism `p : E → X` is the value at `x`
of a continuous local section of `p`. -/
theorem exists_stalkToFiber_continuousSectionLocal_eq {p : E → X} (hp : IsLocalHomeomorph p)
    (x : X) (e : {e : E // p e = x}) :
    ∃ g : (continuousSectionSheaf p).presheaf.stalk x,
      stalkToFiber (continuousSectionLocal p) x g = e.1 := by
  rcases e with ⟨e₀, he₀⟩
  obtain ⟨φ, he_src, rfl⟩ := hp e₀
  let U : Opens X := ⟨φ.target, φ.open_target⟩
  have hxU : x ∈ U := he₀ ▸ φ.map_source he_src
  let σ_sec : (subsheafToTypes (continuousSectionLocal φ)).presheaf.obj (op U) :=
    ⟨fun y ↦ φ.symm y.1, (continuousSectionLocal_pred _).mpr
      ⟨φ.continuousOn_invFun.comp_continuous continuous_subtype_val fun y ↦ y.2,
        fun y ↦ φ.right_inv y.2⟩⟩
  refine ⟨(subsheafToTypes (continuousSectionLocal φ)).presheaf.germ U x hxU σ_sec, ?_⟩
  rw [stalkToFiber_germ]; exact (congrArg φ.symm he₀.symm).trans (φ.left_inv he_src)

/-- For any local homeomorphism `p : E → X` and point `x : X`, evaluating germs at `x` gives a
canonical bijection between the stalk `(continuousSectionSheaf p).presheaf.stalk x` and the fiber
`{e : E // p e = x}`. -/
@[expose] noncomputable def _root_.IsLocalHomeomorph.stalkContinuousSectionEquiv {p : E → X}
    (hp : IsLocalHomeomorph p) (x : X) :
    (continuousSectionSheaf p).presheaf.stalk x ≃ {e : E // p e = x} :=
  Equiv.ofBijective
    (fun g ↦ ⟨stalkToFiber (continuousSectionLocal p) x g,
      stalkToFiber_continuousSectionLocal_mem_fiber x g⟩)
    ⟨fun _ _ h ↦ stalkToFiber_continuousSectionLocal_injective hp x (congrArg Subtype.val h),
      fun e ↦ let ⟨g, hg⟩ := exists_stalkToFiber_continuousSectionLocal_eq hp x e
        ⟨g, Subtype.ext hg⟩⟩

/-- The underlying value in `E` of `hp.stalkContinuousSectionEquiv x g` is `stalkToFiber`. -/
@[simp, grind =] lemma _root_.IsLocalHomeomorph.stalkContinuousSectionEquiv_apply_val {p : E → X}
    (hp : IsLocalHomeomorph p) (x : X) (g : (continuousSectionPresheaf p).stalk x) :
    dsimp% ((hp.stalkContinuousSectionEquiv x g).1 = stalkToFiber (continuousSectionLocal p) x g) :=
  rfl

/-- Evaluating `hp.stalkContinuousSectionEquiv x` on the germ of `σ` recovers `σ x` in `E`. -/
lemma _root_.IsLocalHomeomorph.stalkContinuousSectionEquiv_germ_val {p : E → X}
    (hp : IsLocalHomeomorph p) (U : Opens X) (x : X) (hx : x ∈ U)
    (σ : (continuousSectionPresheaf p).obj (op U)) :
    (hp.stalkContinuousSectionEquiv x ((continuousSectionPresheaf p).germ U x hx σ)).1 =
      σ.1 ⟨x, hx⟩ :=
  stalkToFiber_germ (continuousSectionLocal p) U x hx σ

/-- Evaluating `hp.stalkContinuousSectionEquiv x` on the germ of `σ` yields the fiber point
`⟨σ x, ...⟩`. -/
@[simp, grind =] lemma _root_.IsLocalHomeomorph.stalkContinuousSectionEquiv_germ {p : E → X}
    (hp : IsLocalHomeomorph p) (U : Opens X) (x : X) (hx : x ∈ U)
    (σ : (continuousSectionPresheaf p).obj (op U)) :
    dsimp% (hp.stalkContinuousSectionEquiv x ((continuousSectionPresheaf p).germ U x hx σ) =
      ⟨σ.1 ⟨x, hx⟩, continuousSection_base_apply σ ⟨x, hx⟩⟩) :=
  Subtype.ext (hp.stalkContinuousSectionEquiv_germ_val U x hx σ)

/-- Applying `stalkToFiber` to the inverse of `hp.stalkContinuousSectionEquiv x` recovers `e.1`. -/
@[simp, grind =]
lemma _root_.IsLocalHomeomorph.stalkToFiber_stalkContinuousSectionEquiv_symm {p : E → X}
    (hp : IsLocalHomeomorph p) (x : X) (e : {e : E // p e = x}) :
    dsimp% (stalkToFiber (continuousSectionLocal p) x ((hp.stalkContinuousSectionEquiv x).symm e) =
      e.1) :=
  congrArg Subtype.val ((hp.stalkContinuousSectionEquiv x).apply_symm_apply e)

end StalkContinuousSection

namespace Presheaf

/-! ### Étalé germ transformation and functoriality of étalé maps -/

section ToEtaleSection

variable {X : TopCat.{v}}

/-- The étalé germ transformation `η_F : F ⟶ S(π_F)` sending each section `s ∈ F(U)` to the
continuous partial section `x ↦ (x, [U, s]_x)` of `EtaleSpace.base`. -/
@[expose] noncomputable def toEtaleSectionPresheaf (F : X.Presheaf (Type v)) :
    F ⟶ (continuousSectionSheaf (EtaleSpace.base (F := F))).1 where
  app U := TypeCat.ofHom fun s ↦ ⟨EtaleSpace.germSection F U.unop s,
    (continuousSectionLocal_pred _).mpr
      ⟨EtaleSpace.continuous_germSection (F := F) U.unop s,
        fun x ↦ EtaleSpace.base_germSection (F := F) U.unop s x⟩⟩
  naturality {_ V} i := by
    ext s; refine Subtype.ext (funext fun x ↦ ?_)
    change EtaleSpace.germSection F V.unop (F.map i s) x = EtaleSpace.germSection F _ s (i.unop x)
    simp only [EtaleSpace.germSection_apply]; congr 1
    exact F.germ_res_apply i.unop x.1 x.2 s

/-- Definitional unfolding of `TopCat.Presheaf.toEtaleSectionPresheaf` on a section `s ∈ F(U)`. -/
lemma toEtaleSectionPresheaf_def (F : X.Presheaf (Type v)) (U : Opens X) (s : F.obj (op U)) :
    F.toEtaleSectionPresheaf.app (op U) s =
      ⟨EtaleSpace.germSection F U s, (continuousSectionLocal_pred _).mpr
        ⟨EtaleSpace.continuous_germSection (F := F) U s,
          fun x ↦ EtaleSpace.base_germSection (F := F) U s x⟩⟩ := rfl

/-- Evaluating the étalé germ transformation on `s ∈ F(U)` at `x : U` yields `germSection F U s x`.
-/
@[simp, grind =] lemma toEtaleSectionPresheaf_app_apply (F : X.Presheaf (Type v)) (U : Opens X)
    (s : F.obj (op U)) (x : U) :
    dsimp% ((F.toEtaleSectionPresheaf.app (op U) s).1 x = EtaleSpace.germSection F U s x) := rfl

/-- The base point of `F.toEtaleSectionPresheaf.app (op U) s` at `x : U` is `x.1`. -/
lemma base_toEtaleSectionPresheaf_app_apply (F : X.Presheaf (Type v)) (U : Opens X)
    (s : F.obj (op U)) (x : U) : ((F.toEtaleSectionPresheaf.app (op U) s).1 x).base = x.1 :=
  (congrArg EtaleSpace.base (F.toEtaleSectionPresheaf_app_apply U s x)).trans
    (EtaleSpace.base_germSection (F := F) U s x)

end ToEtaleSection

namespace EtaleSpace

section Map

variable {X : TopCat.{v}} {C : Type u} [Category.{v} C] {CC : C → Type v}
  {FC : C → C → Type w} [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory C FC] [Limits.HasColimits.{v} C]

/-- Two points in `F.EtaleSpace` coincide when their base points are equal and their germs are
heterogeneously equal. -/
@[ext] lemma ext {F : X.Presheaf C} {e₁ e₂ : F.EtaleSpace} (hbase : e₁.base = e₂.base)
    (hgerm : HEq e₁.germ e₂.germ) : e₁ = e₂ := by
  cases e₁; cases e₂; cases hbase; cases eq_of_heq hgerm; rfl

/-- Fiberwise induced map `Et(α) : F.EtaleSpace → G.EtaleSpace` associated to a morphism
`α : F ⟶ G` of presheaves, sending `(x, g)` to `(x, α_x(g))`. -/
@[expose] noncomputable def map {F G : X.Presheaf C} (α : F ⟶ G) : F.EtaleSpace → G.EtaleSpace :=
  fun e ↦ ⟨e.base, (stalkFunctor C e.base).map α e.germ⟩

/-- Definitional unfolding of `TopCat.Presheaf.EtaleSpace.map`. -/
lemma map_def {F G : X.Presheaf C} (α : F ⟶ G) (e : F.EtaleSpace) :
    map α e = ⟨e.base, (stalkFunctor C e.base).map α e.germ⟩ := rfl

/-- `Et(α)` preserves base points: `(map α e).base = e.base`. -/
@[simp, grind =] lemma base_map {F G : X.Presheaf C} (α : F ⟶ G) (e : F.EtaleSpace) :
    (map α e).base = e.base := rfl

/-- The germ of `map α e` is the image of `e.germ` under `(stalkFunctor C e.base).map α`. -/
@[simp, grind =] lemma germ_map {F G : X.Presheaf C} (α : F ⟶ G) (e : F.EtaleSpace) :
    (map α e).germ = (stalkFunctor C e.base).map α e.germ := rfl

/-- The induced étalé map commutes with base projections: `π_G ∘ Et(α) = π_F`. -/
@[simp, grind =] lemma base_comp_map {F G : X.Presheaf C} (α : F ⟶ G) :
    base (F := G) ∘ map α = base (F := F) := rfl

/-- Functoriality on identities: `Et(𝟙 F) = id`. -/
@[simp, grind =] lemma map_id (F : X.Presheaf C) : map (𝟙 F) = id := by
  funext ⟨x, g⟩
  simp only [map, CategoryTheory.Functor.map_id, id_eq]
  exact congrArg (EtaleSpace.mk x) (ConcreteCategory.id_apply (X := (stalkFunctor C x).obj F) g)

/-- Functoriality on compositions: `Et(α ≫ β) = Et(β) ∘ Et(α)`. -/
@[simp, grind =] lemma map_comp {F G H : X.Presheaf C} (α : F ⟶ G) (β : G ⟶ H) :
    map (α ≫ β) = map β ∘ map α := by
  funext ⟨x, g⟩
  simp only [map, CategoryTheory.Functor.map_comp, Function.comp_apply]
  exact congrArg (EtaleSpace.mk x)
    (ConcreteCategory.comp_apply ((stalkFunctor C x).map α) ((stalkFunctor C x).map β) g)

/-- Pointwise functoriality on compositions: `Et(α ≫ β) e = Et(β) (Et(α) e)`. -/
@[simp, grind =]
lemma map_comp_apply {F G H : X.Presheaf C} (α : F ⟶ G) (β : G ⟶ H) (e : F.EtaleSpace) :
    map (α ≫ β) e = map β (map α e) :=
  congrFun (map_comp α β) e

/-- Naturality of germ sections under induced étalé maps:
`Et(α) (germSection F U s x) = germSection G U (α_U(s)) x`. -/
theorem map_germSection {F G : X.Presheaf C} (α : F ⟶ G) (U : Opens X)
    (s : ToType (F.obj (op U))) (x : U) :
    map α (germSection F U s x) = germSection G U (α.app (op U) s) x := by
  rw [germSection_apply (F := F), germSection_apply (F := G)]
  exact congrArg (EtaleSpace.mk x.1) (stalkFunctor_map_germ_apply U x.1 x.2 α s)

/-- Composition form of `map_germSection`: `Et(α) ∘ germSection F U s = germSection G U (α_U s)`.
-/
theorem map_comp_germSection {F G : X.Presheaf C} (α : F ⟶ G) (U : Opens X)
    (s : ToType (F.obj (op U))) :
    map α ∘ germSection F U s = germSection G U (α.app (op U) s) :=
  funext (map_germSection α U s)

private lemma range_germSection_eq_sectionRange (F : X.Presheaf C) (U : Opens X)
    (s : ToType (F.obj (op U))) : Set.range (germSection F U s) = sectionRange F U s := by
  ext g; rw [Set.mem_range, mem_sectionRange_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨x, rfl⟩; rw [germSection_apply (F := F)]; exact ⟨x.2, rfl⟩
  · rintro ⟨hx, hgm⟩; rcases g with ⟨b, gm⟩
    exact ⟨⟨b, hx⟩, (germSection_apply (F := F) U s ⟨b, hx⟩).trans (congrArg (mk b) hgm.symm)⟩

/-- Injectivity of `Et(α)` is equivalent to injectivity of all stalk maps `α_x`. -/
theorem map_injective_iff {F G : X.Presheaf C} (α : F ⟶ G) :
    Function.Injective (map α) ↔ ∀ x : X, Function.Injective ((stalkFunctor C x).map α) := by
  refine ⟨fun hinj x g₁ g₂ hg ↦ eq_of_heq (mk.inj (hinj (congrArg (mk x) hg))).2, ?_⟩
  intro hinj ⟨x₁, g₁⟩ ⟨x₂, g₂⟩ heq
  cases (congrArg base heq : x₁ = x₂)
  exact congrArg (mk x₁) (hinj x₁ (eq_of_heq (mk.inj heq).2))

/-- Surjectivity of `Et(α)` is equivalent to surjectivity of all stalk maps `α_x`. -/
theorem map_surjective_iff {F G : X.Presheaf C} (α : F ⟶ G) :
    Function.Surjective (map α) ↔ ∀ x : X, Function.Surjective ((stalkFunctor C x).map α) := by
  refine ⟨fun hsurj x g ↦ ?_, fun hsurj ⟨x, g⟩ ↦
    let ⟨g', hg'⟩ := hsurj x g; ⟨⟨x, g'⟩, congrArg (mk x) hg'⟩⟩
  obtain ⟨⟨y, g'⟩, hy⟩ := hsurj ⟨x, g⟩
  cases (congrArg base hy : y = x)
  exact ⟨g', eq_of_heq (mk.inj hy).2⟩

/-- Bijectivity of `Et(α)` is equivalent to bijectivity of all stalk maps `α_x`. -/
theorem map_bijective_iff {F G : X.Presheaf C} (α : F ⟶ G) :
    Function.Bijective (map α) ↔ ∀ x : X, Function.Bijective ((stalkFunctor C x).map α) := by
  rw [Function.Bijective, map_injective_iff, map_surjective_iff, ← forall_and]; rfl

section Regularity

variable [Limits.PreservesFilteredColimits (forget C)]

/-- Every presheaf morphism `α : F ⟶ G` induces a local homeomorphism
`Et(α) : F.EtaleSpace → G.EtaleSpace`. -/
theorem isLocalHomeomorph_map {F G : X.Presheaf C} (α : F ⟶ G) :
    IsLocalHomeomorph (map α) := by
  rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]
  intro e
  obtain ⟨U, hxU, s, hs⟩ := F.exists_germ_eq e.germ
  have hrange := range_germSection_eq_sectionRange F U s
  have he_mem : e ∈ Set.range (germSection F U s) :=
    hrange.symm ▸ mem_sectionRange_iff.mpr ⟨hxU, hs.symm⟩
  refine ⟨Set.range (germSection F U s),
    (hrange.symm ▸ isOpen_sectionRange (F := F) U s).mem_nhds he_mem, ?_⟩
  let hhomeo : Set.range (germSection F U s) ≃ₜ U :=
    ((isOpenEmbedding_germSection (F := F) U s).toHomeomorph).symm
  have hcomp : (Set.range (germSection F U s)).domRestrict (map α) =
      germSection G U (α.app (op U) s) ∘ hhomeo := by
    funext ⟨g, hg⟩
    obtain ⟨x, rfl⟩ := Set.mem_range.mp hg
    have hx : hhomeo ⟨germSection F U s x, ⟨x, rfl⟩⟩ = x :=
      (isOpenEmbedding_germSection (F := F) U s).toHomeomorph.symm_apply_apply x
    change map α (germSection F U s x) =
      germSection G U (α.app (op U) s) (hhomeo ⟨germSection F U s x, ⟨x, rfl⟩⟩)
    rw [hx, map_germSection]
  rw [hcomp]
  exact (isOpenEmbedding_germSection (F := G) U (α.app (op U) s)).comp hhomeo.isOpenEmbedding

/-- The induced étalé map `Et(α) : F.EtaleSpace → G.EtaleSpace` is continuous. -/
@[fun_prop] theorem continuous_map {F G : X.Presheaf C} (α : F ⟶ G) : Continuous (map α) :=
  (isLocalHomeomorph_map α).continuous

/-- The induced étalé map `Et(α) : F.EtaleSpace → G.EtaleSpace` is an open map. -/
theorem isOpenMap_map {F G : X.Presheaf C} (α : F ⟶ G) : IsOpenMap (map α) :=
  (isLocalHomeomorph_map α).isOpenMap

/-- A presheaf morphism `α : F ⟶ G` whose induced étalé map `Et(α)` is bijective upgrades to a
homeomorphism `F.EtaleSpace ≃ₜ G.EtaleSpace` over `X`. -/
@[expose] noncomputable def homeomorphOfBijective {F G : X.Presheaf C} (α : F ⟶ G)
    (hbij : Function.Bijective (map α)) : F.EtaleSpace ≃ₜ G.EtaleSpace :=
  (isLocalHomeomorph_map α).toHomeomorphOfBijective hbij

/-- Definitional unfolding of `TopCat.Presheaf.EtaleSpace.homeomorphOfBijective`. -/
lemma homeomorphOfBijective_def {F G : X.Presheaf C} (α : F ⟶ G)
    (hbij : Function.Bijective (map α)) :
    homeomorphOfBijective α hbij = (isLocalHomeomorph_map α).toHomeomorphOfBijective hbij := rfl

/-- Applying `homeomorphOfBijective α hbij` evaluates `map α`. -/
@[simp, grind =] lemma homeomorphOfBijective_apply {F G : X.Presheaf C} (α : F ⟶ G)
    (hbij : Function.Bijective (map α)) (e : F.EtaleSpace) :
    homeomorphOfBijective α hbij e = map α e := rfl

/-- `homeomorphOfBijective α hbij` preserves base points. -/
@[simp, grind =] lemma base_homeomorphOfBijective {F G : X.Presheaf C} (α : F ⟶ G)
    (hbij : Function.Bijective (map α)) (e : F.EtaleSpace) :
    (homeomorphOfBijective α hbij e).base = e.base := rfl

/-- The inverse of `homeomorphOfBijective α hbij` preserves base points. -/
@[simp, grind =] lemma base_homeomorphOfBijective_symm {F G : X.Presheaf C} (α : F ⟶ G)
    (hbij : Function.Bijective (map α)) (e : G.EtaleSpace) :
    ((homeomorphOfBijective α hbij).symm e).base = e.base := by
  simpa using (base_homeomorphOfBijective α hbij ((homeomorphOfBijective α hbij).symm e)).symm

/-- An isomorphism of presheaves `α : F ≅ G` induces a canonical homeomorphism
`F.EtaleSpace ≃ₜ G.EtaleSpace` over `X`. -/
@[expose] noncomputable def homeomorphOfIso {F G : X.Presheaf C} (α : F ≅ G) :
    F.EtaleSpace ≃ₜ G.EtaleSpace where
  toFun := map α.hom
  invFun := map α.inv
  left_inv e := by rw [← map_comp_apply, α.hom_inv_id, map_id, id_eq]
  right_inv e := by rw [← map_comp_apply, α.inv_hom_id, map_id, id_eq]
  continuous_toFun := continuous_map α.hom
  continuous_invFun := continuous_map α.inv

/-- Applying `homeomorphOfIso α` evaluates `map α.hom`. -/
@[simp, grind =] lemma homeomorphOfIso_apply {F G : X.Presheaf C} (α : F ≅ G) (e : F.EtaleSpace) :
    homeomorphOfIso α e = map α.hom e := rfl

/-- The inverse of `homeomorphOfIso α` is `homeomorphOfIso α.symm`. -/
@[simp, grind =] lemma homeomorphOfIso_symm {F G : X.Presheaf C} (α : F ≅ G) :
    (homeomorphOfIso α).symm = homeomorphOfIso α.symm := rfl

/-- `homeomorphOfIso` sends `Iso.refl F` to `Homeomorph.refl F.EtaleSpace`. -/
@[simp, grind =] lemma homeomorphOfIso_refl (F : X.Presheaf C) :
    homeomorphOfIso (Iso.refl F) = Homeomorph.refl F.EtaleSpace :=
  Homeomorph.ext fun e ↦ by change map (𝟙 F) e = e; rw [map_id, id_eq]

/-- `homeomorphOfIso` preserves composition of presheaf isomorphisms. -/
@[simp, grind =] lemma homeomorphOfIso_trans {F G H : X.Presheaf C} (α : F ≅ G) (β : G ≅ H) :
    homeomorphOfIso (α ≪≫ β) = (homeomorphOfIso α).trans (homeomorphOfIso β) :=
  Homeomorph.ext fun e ↦ map_comp_apply α.hom β.hom e

/-- `homeomorphOfIso α` preserves base points. -/
@[simp, grind =] lemma base_homeomorphOfIso {F G : X.Presheaf C} (α : F ≅ G) (e : F.EtaleSpace) :
    (homeomorphOfIso α e).base = e.base := rfl

end Regularity

end Map

end EtaleSpace

/-! ### Étalé-space identification of sheafification and the sheaf criterion -/

section SheafifyEtale

variable {X : TopCat.{v}}

private lemma etaleSpace_mk_cast_germ {F : X.Presheaf (Type v)} {e : F.EtaleSpace} {x : X}
    (h : e.base = x) : (⟨x, cast (congrArg F.stalk h) e.germ⟩ : F.EtaleSpace) = e := by
  cases e; cases h; rfl

/-- For a type-valued presheaf `F` on `X`, an open set `U : Opens X`, and a dependent family of
germs `f : ∀ x : U, F.stalk x`, the partial section `x ↦ (x, f x)` into `F.EtaleSpace` is
continuous if and only if `f` is locally a germ of `F` (`(Sheafify.isLocallyGerm F).pred f`). -/
theorem continuous_etaleSection_iff_isLocallyGerm (F : X.Presheaf (Type v)) (U : Opens X)
    (f : ∀ x : U, F.stalk x) :
    Continuous (fun x : U ↦ (⟨x.1, f x⟩ : F.EtaleSpace)) ↔
      (Sheafify.isLocallyGerm F).pred f := by
  constructor
  · intro hf x
    obtain ⟨W, hxW, t, ht⟩ := F.exists_germ_eq (f x)
    let S : Set U := (fun y : U ↦ (⟨y.1, f y⟩ : F.EtaleSpace)) ⁻¹' EtaleSpace.sectionRange F W t
    let V : Opens X := ⟨Subtype.val '' S, U.isOpen.isOpenMap_subtype_val _
      ((EtaleSpace.isOpen_sectionRange (F := F) W t).preimage hf)⟩
    have hVU : V ≤ U := by rintro _ ⟨y, -, rfl⟩; exact y.2
    have hVW : V ≤ W := by rintro _ ⟨y, hy, rfl⟩; exact (EtaleSpace.mem_sectionRange_iff.mp hy).1
    refine ⟨V, ⟨x, EtaleSpace.mem_sectionRange_iff.mpr ⟨hxW, ht.symm⟩, rfl⟩,
      homOfLE hVU, F.map (homOfLE hVW).op t, fun y ↦ ?_⟩
    obtain ⟨u, hu, hu_eq⟩ := y.2
    cases (Subtype.ext hu_eq : u = ⟨y.1, hVU y.2⟩)
    exact (EtaleSpace.mem_sectionRange_iff.mp hu).2.trans
      (F.germ_res_apply (homOfLE hVW) y.1 y.2 t).symm
  · intro hf
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    obtain ⟨V, hxV, iVU, s, hs⟩ := hf x
    have hj : Topology.IsOpenEmbedding (fun z : V ↦ iVU z) := Opens.isOpenEmbedding_of_le iVU.le
    have hcomp : (fun y : U ↦ (⟨y.1, f y⟩ : F.EtaleSpace)) ∘ (fun z : V ↦ iVU z) =
        EtaleSpace.germSection F V s :=
      funext fun z ↦ (congrArg (EtaleSpace.mk z.1) (hs z)).trans
        (EtaleSpace.germSection_apply (F := F) V s z).symm
    have hca : ContinuousAt ((fun y : U ↦ (⟨y.1, f y⟩ : F.EtaleSpace)) ∘ fun z : V ↦ iVU z)
        ⟨x.1, hxV⟩ := by
      rw [hcomp]; exact (EtaleSpace.continuous_germSection (F := F) V s).continuousAt
    simpa [show iVU ⟨x.1, hxV⟩ = x from Subtype.ext rfl] using hj.continuousAt_iff.mp hca

/-- Equivalence over an open set `U` between sections of `F.sheafify` and continuous partial
sections of `EtaleSpace.base : F.EtaleSpace → X`. -/
noncomputable def sheafifyToEtaleSectionEquiv (F : X.Presheaf (Type v)) (U : Opens X) :
    F.sheafify.presheaf.obj (op U) ≃
      (continuousSectionSheaf (EtaleSpace.base (F := F))).presheaf.obj (op U) where
  toFun f := ⟨fun x ↦ ⟨x.1, f.1 x⟩,
    (continuousSectionLocal_pred _).mpr
      ⟨(continuous_etaleSection_iff_isLocallyGerm F U f.1).mpr f.2, fun _ ↦ rfl⟩⟩
  invFun σ :=
    let f : ∀ x : U, F.stalk x := fun x ↦
      cast (congrArg F.stalk (((continuousSectionLocal_pred σ.1).mp σ.2).2 x)) (σ.1 x).germ
    have hσ_eq : (fun x : U ↦ (⟨x.1, f x⟩ : F.EtaleSpace)) = σ.1 :=
      funext fun x ↦ etaleSpace_mk_cast_germ (((continuousSectionLocal_pred σ.1).mp σ.2).2 x)
    ⟨f, (continuous_etaleSection_iff_isLocallyGerm F U f).mp
      (hσ_eq.symm ▸ ((continuousSectionLocal_pred σ.1).mp σ.2).1)⟩
  left_inv _ := Subtype.ext (funext fun _ ↦ rfl)
  right_inv σ :=
    Subtype.ext (funext fun x ↦
      etaleSpace_mk_cast_germ (((continuousSectionLocal_pred σ.1).mp σ.2).2 x))

/-- Pointwise evaluation of `sheafifyToEtaleSectionEquiv F U` sends `f` at `x : U` to
`⟨x.1, f.1 x⟩`. -/
@[simp, grind =] lemma sheafifyToEtaleSectionEquiv_apply_coe (F : X.Presheaf (Type v)) (U : Opens X)
    (f : F.sheafify.presheaf.obj (op U)) (x : U) :
    dsimp% ((sheafifyToEtaleSectionEquiv F U f).1 x = ⟨x.1, f.1 x⟩) := by rfl

/-- Pointwise evaluation of the inverse of `sheafifyToEtaleSectionEquiv F U` extracts the cast germ
of `σ` at `x : U`. -/
@[simp, grind =]
lemma sheafifyToEtaleSectionEquiv_symm_apply_coe (F : X.Presheaf (Type v)) (U : Opens X)
    (σ : (continuousSectionSheaf (EtaleSpace.base (F := F))).presheaf.obj (op U)) (x : U) :
    dsimp% (((sheafifyToEtaleSectionEquiv F U).symm σ).1 x =
      cast (congrArg F.stalk (continuousSection_base_apply σ x)) (σ.1 x).germ) := by rfl

/-- Canonical isomorphism of sheaves `F^\sharp ≅ S(π_F)` identifying `TopCat.Presheaf.sheafify F`
with the sheaf of continuous partial sections of `EtaleSpace.base`. -/
noncomputable def sheafifyIsoEtaleSectionSheaf (F : X.Presheaf (Type v)) :
    F.sheafify ≅ continuousSectionSheaf (EtaleSpace.base (F := F)) :=
  ObjectProperty.isoMk _ <| NatIso.ofComponents
    (fun U ↦ (sheafifyToEtaleSectionEquiv F U.unop).toIso)
    fun {_ _} _ ↦ by ext f; exact Subtype.ext (funext fun _ ↦ rfl)

/-- On sections over `U`, the forward map of `sheafifyIsoEtaleSectionSheaf` is
`sheafifyToEtaleSectionEquiv F U`. -/
@[simp, grind =]
lemma sheafifyIsoEtaleSectionSheaf_hom_app_apply (F : X.Presheaf (Type v)) (U : Opens X)
    (f : F.sheafify.presheaf.obj (op U)) :
    dsimp% (F.sheafifyIsoEtaleSectionSheaf.hom.1.app (op U) f =
      sheafifyToEtaleSectionEquiv F U f) := by rfl

/-- On sections over `U`, the inverse map of `sheafifyIsoEtaleSectionSheaf` is
`(sheafifyToEtaleSectionEquiv F U).symm`. -/
@[simp, grind =]
lemma sheafifyIsoEtaleSectionSheaf_inv_app_apply (F : X.Presheaf (Type v)) (U : Opens X)
    (σ : (continuousSectionSheaf (EtaleSpace.base (F := F))).presheaf.obj (op U)) :
    dsimp% (F.sheafifyIsoEtaleSectionSheaf.inv.1.app (op U) σ =
      (sheafifyToEtaleSectionEquiv F U).symm σ) := by rfl

/-- Compatibility of `sheafifyIsoEtaleSectionSheaf` with the sheafification unit `F.toSheafify`
and the étalé germ transformation `F.toEtaleSectionPresheaf`. -/
@[simp, reassoc]
theorem toSheafify_comp_sheafifyIsoEtaleSectionSheaf_hom (F : X.Presheaf (Type v)) :
    F.toSheafify ≫ F.sheafifyIsoEtaleSectionSheaf.hom.1 = F.toEtaleSectionPresheaf := by
  ext U s; refine Subtype.ext (funext fun x ↦ ?_)
  exact (EtaleSpace.germSection_apply (F := F) U s x).symm

/-- Three-way equivalence characterizing sheaves of types via their étalé spaces:
(1) `F` is a sheaf on `X`;
(2) the étalé germ transformation `F.toEtaleSectionPresheaf` is an isomorphism of presheaves;
(3) for every open set `U`, `F.toEtaleSectionPresheaf.app (op U)` is bijective. -/
theorem isSheaf_tfae_etaleSection (F : X.Presheaf (Type v)) :
    List.TFAE
      [F.IsSheaf,
       IsIso F.toEtaleSectionPresheaf,
       ∀ U : Opens X, Function.Bijective (F.toEtaleSectionPresheaf.app (op U))] := by
  tfae_have 2 ↔ 3 := by
    rw [NatTrans.isIso_iff_isIso_app]
    refine ⟨fun h U ↦ (isIso_iff_bijective (F.toEtaleSectionPresheaf.app (op U))).mp (h (op U)),
      fun h U ↦ (isIso_iff_bijective (F.toEtaleSectionPresheaf.app U)).mpr (h U.unop)⟩
  tfae_have 2 → 1 := fun h ↦
    Presheaf.isSheaf_of_iso (asIso F.toEtaleSectionPresheaf).symm
      (continuousSectionSheaf (EtaleSpace.base (F := F))).2
  tfae_have 1 → 3 := by
    intro hF U
    let Fsh : X.Sheaf (Type v) := ⟨F, hF⟩
    constructor
    · intro s₁ s₂ hs
      refine Presheaf.section_ext Fsh U s₁ s₂ fun x hx ↦ ?_
      have hx_eq : EtaleSpace.germSection F U s₁ ⟨x, hx⟩ = EtaleSpace.germSection F U s₂ ⟨x, hx⟩ :=
        congrFun (congrArg Subtype.val hs) ⟨x, hx⟩
      rw [EtaleSpace.germSection_apply (F := F), EtaleSpace.germSection_apply (F := F)] at hx_eq
      exact eq_of_heq (EtaleSpace.mk.inj hx_eq).2
    · intro σ
      obtain ⟨f, rfl⟩ := (sheafifyToEtaleSectionEquiv F U).surjective σ
      choose V hxV iVU sf hsf using f.2
      have hcover : U ≤ iSup V := fun x hxU ↦
        Opens.mem_iSup.mpr ⟨⟨x, hxU⟩, hxV ⟨x, hxU⟩⟩
      have hcompat : Presheaf.IsCompatible F V sf := by
        intro x₁ x₂
        refine Presheaf.section_ext Fsh (V x₁ ⊓ V x₂) _ _ fun y hy ↦ ?_
        change F.germ (V x₁ ⊓ V x₂) y hy (F.map (Opens.infLELeft _ _).op (sf x₁)) =
          F.germ (V x₁ ⊓ V x₂) y hy (F.map (Opens.infLERight _ _).op (sf x₂))
        rw [F.germ_res_apply, F.germ_res_apply]
        have hy₁ : y ∈ V x₁ := hy.1
        have hy₂ : y ∈ V x₂ := hy.2
        have h₁ : f.1 (iVU x₁ ⟨y, hy₁⟩) = F.germ (V x₁) y hy₁ (sf x₁) := hsf x₁ ⟨y, hy₁⟩
        have h₂ : f.1 (iVU x₂ ⟨y, hy₂⟩) = F.germ (V x₂) y hy₂ (sf x₂) := hsf x₂ ⟨y, hy₂⟩
        have hfeq : f.1 (iVU x₁ ⟨y, hy₁⟩) = f.1 (iVU x₂ ⟨y, hy₂⟩) := by
          cases (Subtype.ext rfl : iVU x₁ ⟨y, hy₁⟩ = iVU x₂ ⟨y, hy₂⟩); rfl
        exact h₁.symm.trans (hfeq.trans h₂)
      obtain ⟨s, hs_spec, -⟩ := Fsh.existsUnique_gluing' V U iVU hcover sf hcompat
      refine ⟨s, Subtype.ext (funext fun x ↦ ?_)⟩
      change EtaleSpace.germSection F U s x = ⟨x.1, f.1 x⟩
      rw [EtaleSpace.germSection_apply (F := F)]
      congr 1
      have hres := F.germ_res_apply (iVU x) x.1 (hxV x) s
      rw [hs_spec x] at hres
      have hfx : f.1 (iVU x ⟨x.1, hxV x⟩) = F.germ (V x) x.1 (hxV x) (sf x) :=
        hsf x ⟨x.1, hxV x⟩
      have hfeq : f.1 (iVU x ⟨x.1, hxV x⟩) = f.1 x := by
        cases (Subtype.ext rfl : iVU x ⟨x.1, hxV x⟩ = x); rfl
      exact hres.symm.trans (hfx.symm.trans hfeq)
  tfae_finish

/-- A type-valued presheaf `F` is a sheaf if and only if its étalé germ transformation
`F.toEtaleSectionPresheaf` is an isomorphism. -/
theorem isSheaf_iff_isIso_toEtaleSectionPresheaf (F : X.Presheaf (Type v)) :
    F.IsSheaf ↔ IsIso F.toEtaleSectionPresheaf :=
  (F.isSheaf_tfae_etaleSection).out 1 2

/-- A type-valued presheaf `F` is a sheaf if and only if `F.toEtaleSectionPresheaf.app (op U)` is
bijective for every open subset `U` of `X`. -/
theorem isSheaf_iff_forall_bijective_toEtaleSectionPresheaf (F : X.Presheaf (Type v)) :
    F.IsSheaf ↔ ∀ U : Opens X, Function.Bijective (F.toEtaleSectionPresheaf.app (op U)) :=
  (F.isSheaf_tfae_etaleSection).out 1 3

end SheafifyEtale

/-! ### Germ-coincidence loci, separatedness, Hausdorffness, and unique continuation -/

section Separatedness

variable {X : TopCat.{v}} {C : Type u} [Category.{v} C] {CC : C → Type v}
  {FC : C → C → Type w} [∀ A B, FunLike (FC A B) (CC A) (CC B)]
  [ConcreteCategory C FC] [Limits.HasColimits.{v} C]

/-- The germ-coincidence locus `E_U(s, t) = {x ∈ U | [U, s]_x = [U, t]_x}` of two sections
`s, t` of `F` over `U : Opens X`, viewed as a subset of the subspace `U`. -/
@[expose] def germEqLocus (F : X.Presheaf C) (U : Opens X) (s t : ToType (F.obj (op U))) : Set U :=
  {x : U | F.germ U x.1 x.2 s = F.germ U x.1 x.2 t}

/-- Definitional unfolding of `TopCat.Presheaf.germEqLocus`. -/
lemma germEqLocus_def (F : X.Presheaf C) (U : Opens X) (s t : ToType (F.obj (op U))) :
    germEqLocus F U s t = {x : U | F.germ U x.1 x.2 s = F.germ U x.1 x.2 t} := rfl

/-- Membership in `germEqLocus F U s t` holds iff the germs of `s` and `t` agree at `x`. -/
@[simp, grind =]
lemma mem_germEqLocus_iff {F : X.Presheaf C} {U : Opens X} {s t : ToType (F.obj (op U))}
    {x : U} :
    x ∈ germEqLocus F U s t ↔ F.germ U x.1 x.2 s = F.germ U x.1 x.2 t := Iff.rfl

/-- The germ-coincidence locus of a section with itself is `Set.univ`. -/
@[simp, grind =]
lemma germEqLocus_self (F : X.Presheaf C) (U : Opens X) (s : ToType (F.obj (op U))) :
    germEqLocus F U s s = Set.univ :=
  Set.eq_univ_of_forall fun _ ↦ rfl

/-- The germ-coincidence locus `germEqLocus F U s t` is symmetric in `s` and `t`. -/
lemma germEqLocus_comm (F : X.Presheaf C) (U : Opens X) (s t : ToType (F.obj (op U))) :
    germEqLocus F U s t = germEqLocus F U t s :=
  Set.ext fun _ ↦ eq_comm

private lemma germEqLocus_eq_germSection_eqLocus (F : X.Presheaf C) (U : Opens X)
    (s t : ToType (F.obj (op U))) :
    germEqLocus F U s t =
      {x : U | EtaleSpace.germSection F U s x = EtaleSpace.germSection F U t x} := by
  ext x; simp [mem_germEqLocus_iff, EtaleSpace.germSection_apply]

section FilteredColimits

variable [Limits.PreservesFilteredColimits (forget C)]

/-- For any presheaf `F` whose coefficient forgetful functor preserves filtered colimits, the
germ-coincidence locus `germEqLocus F U s t` is unconditionally open in `U`. -/
theorem isOpen_germEqLocus (F : X.Presheaf C) (U : Opens X) (s t : ToType (F.obj (op U))) :
    IsOpen (germEqLocus F U s t) := by
  rw [germEqLocus_eq_germSection_eqLocus]
  exact (EtaleSpace.isLocalHomeomorph_base F).isLocallyInjective.isOpen_eqLocus
    (EtaleSpace.continuous_germSection (F := F) U s)
    (EtaleSpace.continuous_germSection (F := F) U t)
    (funext fun x ↦ (EtaleSpace.base_germSection (F := F) U s x).trans
      (EtaleSpace.base_germSection (F := F) U t x).symm)

/-- The étalé projection `EtaleSpace.base : F.EtaleSpace → X` is a separated map if and only if
for every open subset `U : Opens X` and all sections `s, t` over `U`, the germ-coincidence locus
`germEqLocus F U s t` is closed in `U`. -/
theorem isSeparatedMap_base_iff_isClosed_germEqLocus (F : X.Presheaf C) :
    IsSeparatedMap (EtaleSpace.base (F := F)) ↔
      ∀ (U : Opens X) (s t : ToType (F.obj (op U))), IsClosed (germEqLocus F U s t) := by
  constructor
  · intro hsep U s t
    rw [germEqLocus_eq_germSection_eqLocus]
    exact hsep.isClosed_eqLocus
      (EtaleSpace.continuous_germSection (F := F) U s)
      (EtaleSpace.continuous_germSection (F := F) U t)
      (funext fun x ↦ (EtaleSpace.base_germSection (F := F) U s x).trans
        (EtaleSpace.base_germSection (F := F) U t x).symm)
  · rintro hclosed ⟨x, g₁⟩ ⟨y, g₂⟩ (rfl : x = y) hne
    obtain ⟨U₁, hxU₁, s₁, rfl⟩ := F.exists_germ_eq g₁
    obtain ⟨U₂, hxU₂, s₂, rfl⟩ := F.exists_germ_eq g₂
    let U : Opens X := U₁ ⊓ U₂
    have hxU : x ∈ U := ⟨hxU₁, hxU₂⟩
    let s : ToType (F.obj (op U)) := F.map (Opens.infLELeft U₁ U₂).op s₁
    let t : ToType (F.obj (op U)) := F.map (Opens.infLERight U₁ U₂).op s₂
    have hs : F.germ U x hxU s = F.germ U₁ x hxU₁ s₁ := F.germ_res_apply _ x hxU s₁
    have ht : F.germ U x hxU t = F.germ U₂ x hxU₂ s₂ := F.germ_res_apply _ x hxU s₂
    have hx_not_mem : (⟨x, hxU⟩ : U) ∉ germEqLocus F U s t := by
      rw [mem_germEqLocus_iff, hs, ht]; exact fun h ↦ hne (congrArg (EtaleSpace.mk x) h)
    have hopen_compl : IsOpen (germEqLocus F U s t)ᶜ := (hclosed U s t).isOpen_compl
    let V : Opens X := ⟨Subtype.val '' (germEqLocus F U s t)ᶜ,
      U.isOpen.isOpenMap_subtype_val _ hopen_compl⟩
    have hxV : x ∈ V := ⟨⟨x, hxU⟩, hx_not_mem, rfl⟩
    have hVU : V ≤ U := by rintro _ ⟨z, -, rfl⟩; exact z.2
    let sV : ToType (F.obj (op V)) := F.map (homOfLE hVU).op s
    let tV : ToType (F.obj (op V)) := F.map (homOfLE hVU).op t
    refine ⟨EtaleSpace.sectionRange F V sV, EtaleSpace.sectionRange F V tV,
      EtaleSpace.isOpen_sectionRange (F := F) V sV,
      EtaleSpace.isOpen_sectionRange (F := F) V tV, ?_, ?_, ?_⟩
    · exact EtaleSpace.mem_sectionRange_iff.mpr
        ⟨hxV, ((F.germ_res_apply (homOfLE hVU) x hxV s).trans hs).symm⟩
    · exact EtaleSpace.mem_sectionRange_iff.mpr
        ⟨hxV, ((F.germ_res_apply (homOfLE hVU) x hxV t).trans ht).symm⟩
    · refine Set.disjoint_left.mpr fun e he₁ he₂ ↦ ?_
      obtain ⟨heV₁, hge₁⟩ := EtaleSpace.mem_sectionRange_iff.mp he₁
      obtain ⟨heV₂, hge₂⟩ := EtaleSpace.mem_sectionRange_iff.mp he₂
      have heU : e.base ∈ U := hVU heV₁
      obtain ⟨⟨z, hzU⟩, hz_not_mem, hz_eq⟩ := heV₁
      have he_not_mem : (⟨e.base, heU⟩ : U) ∉ germEqLocus F U s t :=
        (Subtype.ext hz_eq : (⟨z, hzU⟩ : U) = ⟨e.base, heU⟩) ▸ hz_not_mem
      exact he_not_mem <| (F.germ_res_apply (homOfLE hVU) e.base heV₂ s).symm.trans
        (hge₁.symm.trans (hge₂.trans (F.germ_res_apply (homOfLE hVU) e.base heV₂ t)))

/-- The étalé projection `EtaleSpace.base : F.EtaleSpace → X` is a separated map if and only if
every germ-coincidence locus `germEqLocus F U s t` is clopen in `U`. -/
theorem isSeparatedMap_base_iff_isClopen_germEqLocus (F : X.Presheaf C) :
    IsSeparatedMap (EtaleSpace.base (F := F)) ↔
      ∀ (U : Opens X) (s t : ToType (F.obj (op U))), IsClopen (germEqLocus F U s t) := by
  rw [isSeparatedMap_base_iff_isClosed_germEqLocus]
  exact forall_congr' fun U ↦ forall_congr' fun s ↦ forall_congr' fun t ↦
    ⟨fun hc ↦ ⟨hc, isOpen_germEqLocus F U s t⟩, fun hcl ↦ hcl.1⟩

/-- Over a Hausdorff base `X`, the étalé space `F.EtaleSpace` is Hausdorff if and only if the
étalé projection `EtaleSpace.base` is a separated map. -/
theorem t2Space_etaleSpace_iff_isSeparatedMap_base [T2Space X] (F : X.Presheaf C) :
    T2Space F.EtaleSpace ↔ IsSeparatedMap (EtaleSpace.base (F := F)) :=
  ⟨fun _ ↦ T2Space.isSeparatedMap _, fun hsep ↦ hsep.t2Space (EtaleSpace.continuous_base F)⟩

/-- Identity principle / unique continuation for sheaves with separated étalé projection: if `F`
is a sheaf, `EtaleSpace.base` is separated, and `U : Opens X` is preconnected, then any two
sections `s, t` over `U` whose germs agree at a single point `x₀ ∈ U` are equal. -/
theorem eq_of_germ_eq_of_isPreconnected [Limits.HasLimits C] [Limits.PreservesLimits (forget C)]
    [(forget C).ReflectsIsomorphisms] {F : X.Presheaf C} (hF : F.IsSheaf)
    (hsep : IsSeparatedMap (EtaleSpace.base (F := F))) {U : Opens X}
    (hU : IsPreconnected (U : Set X)) {s t : ToType (F.obj (op U))} {x₀ : X} (hx₀ : x₀ ∈ U)
    (hgerm : F.germ U x₀ hx₀ s = F.germ U x₀ hx₀ t) : s = t := by
  have : PreconnectedSpace U := isPreconnected_iff_preconnectedSpace.mp hU
  have hclopen : IsClopen (germEqLocus F U s t) :=
    (isSeparatedMap_base_iff_isClopen_germEqLocus F).mp hsep U s t
  have huniv : germEqLocus F U s t = Set.univ :=
    hclopen.eq_univ ⟨⟨x₀, hx₀⟩, hgerm⟩
  exact Presheaf.section_ext ⟨F, hF⟩ U s t fun x hx ↦
    show (⟨x, hx⟩ : U) ∈ germEqLocus F U s t from huniv ▸ Set.mem_univ _

end FilteredColimits

end Separatedness

end Presheaf

/-! ### Sharpness and non-vacuity witnesses on `ℝ` -/

section Witnesses

private lemma isClosed_eq_locallyConstant {α β : Type*} [TopologicalSpace α]
    (s t : LocallyConstant α β) : IsClosed {x : α | s x = t x} := by
  refine isOpen_compl_iff.mp (isOpen_iff_forall_mem_open.mpr fun x hx ↦ ?_)
  obtain ⟨V₁, hV₁, hx₁, hs₁⟩ := s.isLocallyConstant.exists_open x
  obtain ⟨V₂, hV₂, hx₂, ht₂⟩ := t.isLocallyConstant.exists_open x
  exact ⟨V₁ ∩ V₂, fun y ⟨hy₁, hy₂⟩ hy_eq ↦ hx ((hs₁ y hy₁).symm.trans (hy_eq.trans (ht₂ y hy₂))),
    hV₁.inter hV₂, ⟨hx₁, hx₂⟩⟩

/-- For any topological space `X` and ring `R`, the étalé projection of
`TopCat.locallyConstantRingCatPresheaf X R` is a separated map. -/
theorem isSeparatedMap_base_locallyConstantRingCatPresheaf (X : TopCat.{v}) (R : Type v)
    [Ring R] :
    IsSeparatedMap (Presheaf.EtaleSpace.base (F := locallyConstantRingCatPresheaf X R)) := by
  rw [Presheaf.isSeparatedMap_base_iff_isClosed_germEqLocus]
  intro U s t
  let s' : LocallyConstant U R := s
  let t' : LocallyConstant U R := t
  suffices IsClosed {x : U | s' x = t' x} by
    convert this using 1; ext x; exact germ_locallyConstant_eq_iff x.1 x.2 x.2 s' t'
  exact isClosed_eq_locallyConstant s' t'

/-- For any topological space `X` and commutative ring `R`, the étalé projection of
`TopCat.locallyConstantPresheaf X R` is a separated map. -/
theorem isSeparatedMap_base_locallyConstantPresheaf (X : TopCat.{v}) (R : Type v) [CommRing R] :
    IsSeparatedMap (Presheaf.EtaleSpace.base (F := locallyConstantPresheaf X R)) := by
  rw [Presheaf.isSeparatedMap_base_iff_isClosed_germEqLocus]
  intro U s t
  let s' : LocallyConstant U R := s
  let t' : LocallyConstant U R := t
  suffices Presheaf.germEqLocus (locallyConstantPresheaf X R) U s t = {x : U | s' x = t' x} by
    rw [this]; exact isClosed_eq_locallyConstant s' t'
  ext x; rw [Presheaf.mem_germEqLocus_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨W, hxW, i₁, i₂, hmap⟩ := (locallyConstantPresheaf X R).germ_eq x.1 x.2 x.2 s' t' h
    cases Subsingleton.elim i₁ i₂
    simpa using DFunLike.congr_fun (F := LocallyConstant W R) hmap ⟨x.1, hxW⟩
  · obtain ⟨V, hVo, hxV, hsV⟩ := s'.isLocallyConstant.exists_open x
    obtain ⟨V', hV'o, hxV', htV'⟩ := t'.isLocallyConstant.exists_open x
    let W : Opens X := ⟨Subtype.val '' (V ∩ V'),
      U.isOpen.isOpenMap_subtype_val _ (hVo.inter hV'o)⟩
    have hWU : W ≤ U := by rintro _ ⟨y, -, rfl⟩; exact y.2
    refine (locallyConstantPresheaf X R).germ_ext W ⟨x, ⟨hxV, hxV'⟩, rfl⟩
      (homOfLE hWU) (homOfLE hWU) (LocallyConstant.ext fun z ↦ ?_)
    obtain ⟨y, ⟨hyV, hyV'⟩, hyz⟩ := z.2
    have hyz' : y = ⟨z.1, hWU z.2⟩ := Subtype.ext hyz
    change s'.toFun ⟨z.1, hWU z.2⟩ = t'.toFun ⟨z.1, hWU z.2⟩
    rwa [← hyz', hsV y hyV, htV' y hyV']

/-- For any topological space `X` and discrete target space `T`, the étalé projection of
`TopCat.presheafToTop X T` is a separated map. -/
theorem isSeparatedMap_base_presheafToTop_discrete (X T : TopCat.{v}) [DiscreteTopology T] :
    IsSeparatedMap (Presheaf.EtaleSpace.base (F := presheafToTop X T)) := by
  rw [Presheaf.isSeparatedMap_base_iff_isClosed_germEqLocus]
  intro U s t
  suffices Presheaf.germEqLocus (presheafToTop X T) U s t = {x : U | s.hom x = t.hom x} by
    rw [this]; exact isClosed_eq s.hom.continuous t.hom.continuous
  ext x; rw [Presheaf.mem_germEqLocus_iff]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨W, hxW, i₁, i₂, hmap⟩ := (presheafToTop X T).germ_eq x.1 x.2 x.2 s t h
    cases Subsingleton.elim i₁ i₂
    exact ConcreteCategory.congr_hom hmap ⟨x.1, hxW⟩
  · have hopen : IsOpen {y : U | s.hom y = t.hom y} :=
      (isOpen_discrete (Set.diagonal T)).preimage (s.hom.continuous.prodMk t.hom.continuous)
    let W : Opens X := ⟨Subtype.val '' {y : U | s.hom y = t.hom y},
      U.isOpen.isOpenMap_subtype_val _ hopen⟩
    have hWU : W ≤ U := by rintro _ ⟨y, -, rfl⟩; exact y.2
    refine (presheafToTop X T).germ_ext W ⟨x, h, rfl⟩ (homOfLE hWU) (homOfLE hWU)
      (TopCat.ext fun z ↦ ?_)
    obtain ⟨y, hy, hyz⟩ := z.2
    have hyz' : y = ⟨z.1, hWU z.2⟩ := Subtype.ext hyz
    change s.hom ⟨z.1, hWU z.2⟩ = t.hom ⟨z.1, hWU z.2⟩; rwa [← hyz']

/-- Positive witness: on `TopCat.of ℝ`, the étalé projection of
`locallyConstantPresheaf (TopCat.of ℝ) ℤ` is separated. -/
theorem isSeparatedMap_base_locallyConstantPresheaf_real_int :
    IsSeparatedMap (Presheaf.EtaleSpace.base (F := locallyConstantPresheaf (TopCat.of ℝ) ℤ)) :=
  isSeparatedMap_base_locallyConstantPresheaf (TopCat.of ℝ) ℤ

/-- Positive witness: `(locallyConstantPresheaf (TopCat.of ℝ) ℤ).EtaleSpace` is Hausdorff. -/
theorem t2Space_etaleSpace_locallyConstantPresheaf_real_int :
    T2Space (locallyConstantPresheaf (TopCat.of ℝ) ℤ).EtaleSpace :=
  (Presheaf.t2Space_etaleSpace_iff_isSeparatedMap_base _).mpr
    isSeparatedMap_base_locallyConstantPresheaf_real_int

/-- Positive set-valued witness: on `TopCat.of ℝ`, the étalé projection of
`presheafToTop (TopCat.of ℝ) (TopCat.of ℤ)` is separated. -/
theorem isSeparatedMap_base_presheafToTop_real_int :
    IsSeparatedMap (Presheaf.EtaleSpace.base (F := presheafToTop (TopCat.of ℝ) (TopCat.of ℤ))) :=
  isSeparatedMap_base_presheafToTop_discrete (TopCat.of ℝ) (TopCat.of ℤ)

/-- Positive set-valued witness: `(presheafToTop (TopCat.of ℝ) (TopCat.of ℤ)).EtaleSpace` is
Hausdorff. -/
theorem t2Space_etaleSpace_presheafToTop_real_int :
    T2Space (presheafToTop (TopCat.of ℝ) (TopCat.of ℤ)).EtaleSpace :=
  (Presheaf.t2Space_etaleSpace_iff_isSeparatedMap_base _).mpr
    isSeparatedMap_base_presheafToTop_real_int

/-- Global continuous section `x ↦ max 0 x` of `presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)`. -/
@[expose] def reluSection : (presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)).obj (op ⊤) :=
  TopCat.ofHom ⟨fun x : (⊤ : Opens (TopCat.of ℝ)) ↦ max (0 : ℝ) x.1,
    continuous_const.max continuous_subtype_val⟩

/-- Definitional unfolding of `TopCat.reluSection`. -/
lemma reluSection_def :
    reluSection = TopCat.ofHom ⟨fun x : (⊤ : Opens (TopCat.of ℝ)) ↦ max (0 : ℝ) x.1,
      continuous_const.max continuous_subtype_val⟩ := rfl

/-- Evaluating `TopCat.reluSection` at `x` returns `max 0 x`. -/
@[simp, grind =] lemma reluSection_hom_apply (x : (⊤ : Opens (TopCat.of ℝ))) :
    dsimp% (reluSection.hom x = max (0 : ℝ) x.1) := rfl

/-- Global identically zero continuous section `x ↦ 0` of
`presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)`. -/
@[expose] def zeroSection : (presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)).obj (op ⊤) :=
  TopCat.ofHom ⟨fun _ : (⊤ : Opens (TopCat.of ℝ)) ↦ (0 : ℝ), continuous_const⟩

/-- Definitional unfolding of `TopCat.zeroSection`. -/
lemma zeroSection_def :
    zeroSection = TopCat.ofHom ⟨fun _ : (⊤ : Opens (TopCat.of ℝ)) ↦ (0 : ℝ),
      continuous_const⟩ := rfl

/-- Evaluating `TopCat.zeroSection` at `x` returns `0`. -/
@[simp, grind =] lemma zeroSection_hom_apply (x : (⊤ : Opens (TopCat.of ℝ))) :
    dsimp% (zeroSection.hom x = 0) := rfl

/-- The global sections `reluSection` (`x ↦ max 0 x`) and `zeroSection` (`x ↦ 0`) of `C^0_ℝ`
have identical germs at `-1 ∈ ℝ` because both vanish on `(-∞, 0)`. -/
theorem germ_reluSection_eq_zeroSection_at_neg_one :
    (presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)).germ ⊤ (-1 : ℝ) True.intro reluSection =
      (presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)).germ ⊤ (-1 : ℝ) True.intro zeroSection :=
  (presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)).germ_ext ⟨Set.Iio (0 : ℝ), isOpen_Iio⟩
    (by norm_num) (homOfLE le_top) (homOfLE le_top)
    (TopCat.ext fun x ↦ show max (0 : ℝ) x.1 = 0 from max_eq_left (le_of_lt x.2))

/-- The global sections `reluSection` (`x ↦ max 0 x`) and `zeroSection` (`x ↦ 0`) of `C^0_ℝ`
have distinct germs at `0 ∈ ℝ`. -/
theorem germ_reluSection_ne_zeroSection_at_zero :
    (presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)).germ ⊤ (0 : ℝ) True.intro reluSection ≠
      (presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)).germ ⊤ (0 : ℝ) True.intro zeroSection := by
  intro h
  obtain ⟨W, h0W, _, _, heq⟩ :=
    (presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)).germ_eq (0 : ℝ) True.intro True.intro
      reluSection zeroSection h
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp W.isOpen (0 : ℝ) h0W
  have hmem : ε / 2 ∈ W := hball <| by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
  have heval : max (0 : ℝ) (ε / 2) = 0 := ConcreteCategory.congr_hom heq ⟨ε / 2, hmem⟩
  rw [max_eq_right (le_of_lt (half_pos hε))] at heval; linarith

/-- Negative witness: for the sheaf `presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)` of continuous
real-valued functions on `ℝ`, the étalé projection is not a separated map. -/
theorem not_isSeparatedMap_base_presheafToTop_real :
    ¬ IsSeparatedMap (Presheaf.EtaleSpace.base (F := presheafToTop (TopCat.of ℝ) (TopCat.of ℝ))) :=
  fun hsep ↦ germ_reluSection_ne_zeroSection_at_zero <| congrArg _ <|
    Presheaf.eq_of_germ_eq_of_isPreconnected (sheafToTop (X := TopCat.of ℝ) (TopCat.of ℝ)).2 hsep
      (U := ⊤) isPreconnected_univ (x₀ := (-1 : ℝ)) True.intro
      germ_reluSection_eq_zeroSection_at_neg_one

/-- Negative witness: the étalé space of `presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)` is not
Hausdorff. -/
theorem not_t2Space_etaleSpace_presheafToTop_real :
    ¬ T2Space (presheafToTop (TopCat.of ℝ) (TopCat.of ℝ)).EtaleSpace :=
  mt (Presheaf.t2Space_etaleSpace_iff_isSeparatedMap_base _).mp
    not_isSeparatedMap_base_presheafToTop_real

end Witnesses

end TopCat
