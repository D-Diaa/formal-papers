module

public import PaperLib.Order.Lattice.ModularIntervalLength
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Submodule Functors and Finite-Length Module-Valued Functors

This module develops the complete modular lattice of submodule functors
(`CategoryTheory.SubmoduleFunctor`) of a functor `F : C ⥤ ModuleCat R` valued in modules over a
ring `R`, constructs underlying functors, canonical monomorphic inclusions, direct-image/preimage
Galois connections, cyclic spans, quotient functors, and the canonical order isomorphism with the
categorical subobject lattice `Subobject F`, and establishes the Jordan–Hölder and Serre-class
closure theory of finite-length functors (`CategoryTheory.IsFiniteLengthFunctor`).

## Main declarations

- `CategoryTheory.SubmoduleFunctor`: objectwise $R$-submodules $S(U) \le F(U)$ stable under $F(f)$
  along all morphisms $f : U \to V$ in $C$, forming a complete modular lattice under objectwise
  joins and meets.
- `CategoryTheory.SubmoduleFunctor.toFunctor`, `CategoryTheory.SubmoduleFunctor.ι`,
  `CategoryTheory.SubmoduleFunctor.homOfLE`, `CategoryTheory.SubmoduleFunctor.quotientFunctor`,
  `CategoryTheory.SubmoduleFunctor.mkQ`: underlying module-valued functor, monomorphic inclusions,
  and objectwise quotient functor of a submodule functor.
- `CategoryTheory.SubmoduleFunctor.image`, `CategoryTheory.SubmoduleFunctor.comap`,
  `CategoryTheory.SubmoduleFunctor.gc_image_comap`, `CategoryTheory.SubmoduleFunctor.range`,
  `CategoryTheory.SubmoduleFunctor.ker`, `CategoryTheory.SubmoduleFunctor.span`,
  `CategoryTheory.SubmoduleFunctor.orderIsoSubobject`: direct-image and preimage Galois connection,
  range, kernel, cyclic submodule functor $\langle x \rangle_F$, and order isomorphism with
  `Subobject F`.
- `CategoryTheory.IsFiniteLengthFunctor`,
  `CategoryTheory.isFiniteLengthFunctor_iff_exists_compositionSeries`: finite-length functors
  characterized by ascending and descending chain conditions (equivalently, finite composition
  series) on `SubmoduleFunctor F`, together with closure under subobjects, quotients, short exact
  extensions, binary biproducts, and finite joins of submodule functors.
-/

@[expose] public section

section SubmoduleFunctorLattice

open CategoryTheory Limits

/- Universe variables `w`, `u`, `v₁`, `u₁` decouple the module carrier universe `w`, coefficient
ring universe `u`, and index category universes `v₁`, `u₁`. -/
universe w u v₁ u₁

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {R : Type u} [Ring R]

/-- A submodule functor (subfunctor) of $F : \mathcal{C} \to \mathrm{Mod}\text{-}R$ assigns an
$R$-submodule $S(U) \le F(U)$ to each object $U \in \mathcal{C}$ compatibly with $F(f)$ along all
morphisms $f : U \to V$. -/
def SubmoduleFunctor (F : C ⥤ ModuleCat.{w} R) : Type (max u₁ w) :=
  { obj : ∀ U : C, Submodule R (F.obj U) //
    ∀ ⦃U V : C⦄ (f : U ⟶ V), obj U ≤ (obj V).comap (F.map f).hom }

/-- Definitional presentation of `CategoryTheory.SubmoduleFunctor` as a subtype of objectwise
submodule families. -/
lemma submoduleFunctor_def (F : C ⥤ ModuleCat.{w} R) :
    SubmoduleFunctor F =
      { obj : ∀ U : C, Submodule R (F.obj U) //
        ∀ ⦃U V : C⦄ (f : U ⟶ V), obj U ≤ (obj V).comap (F.map f).hom } := rfl

namespace SubmoduleFunctor

variable {F : C ⥤ ModuleCat.{w} R}

/-- The $R$-submodule $S(U) \le F(U)$ assigned by a `SubmoduleFunctor` $S$ at
$U \in \mathcal{C}$. -/
def obj (S : SubmoduleFunctor F) (U : C) : Submodule R (F.obj U) := S.1 U

/-- Definitional unfolding of `SubmoduleFunctor.obj`. -/
lemma obj_def (S : SubmoduleFunctor F) (U : C) : S.obj U = S.1 U := rfl

/-- For a morphism $f : U \to V$ in $C$, $S(U)$ is contained in the preimage of $S(V)$ under
$F(f)$. -/
lemma map_le (S : SubmoduleFunctor F) {U V : C} (f : U ⟶ V) :
    S.obj U ≤ (S.obj V).comap (F.map f).hom := S.2 f

/-- Direct-image stability $F(f)(S(U)) \le S(V)$ of a `SubmoduleFunctor` along $f : U \to V$. -/
lemma image_map_le (S : SubmoduleFunctor F) {U V : C} (f : U ⟶ V) :
    (S.obj U).map (F.map f).hom ≤ S.obj V :=
  Submodule.map_le_iff_le_comap.mpr (S.map_le f)

/-- Elementwise functorial stability: if $x \in S(U)$, then $F(f)(x) \in S(V)$. -/
lemma map_mem (S : SubmoduleFunctor F) {U V : C} (f : U ⟶ V) {x : F.obj U} (hx : x ∈ S.obj U) :
    F.map f x ∈ S.obj V := S.2 f hx

/-- Construct a `SubmoduleFunctor` from an objectwise family of submodules stable under functorial
action. -/
def mk (obj : ∀ U : C, Submodule R (F.obj U))
    (hmap : ∀ ⦃U V : C⦄ (f : U ⟶ V), obj U ≤ (obj V).comap (F.map f).hom) :
    SubmoduleFunctor F := ⟨obj, hmap⟩

/-- Definitional unfolding of `SubmoduleFunctor.mk`. -/
lemma mk_def (obj : ∀ U : C, Submodule R (F.obj U))
    (hmap : ∀ ⦃U V : C⦄ (f : U ⟶ V), obj U ≤ (obj V).comap (F.map f).hom) :
    mk obj hmap = ⟨obj, hmap⟩ := rfl

/-- Evaluating a `SubmoduleFunctor.mk` at an object recovers the defining submodule. -/
@[simp, grind =]
lemma mk_obj (obj : ∀ U : C, Submodule R (F.obj U))
    (hmap : ∀ ⦃U V : C⦄ (f : U ⟶ V), obj U ≤ (obj V).comap (F.map f).hom) (U : C) :
    (mk obj hmap).obj U = obj U := rfl

/-- Two submodule functors are equal if and only if they assign the same submodule at every
object. -/
@[ext]
lemma ext {S T : SubmoduleFunctor F} (h : ∀ U : C, S.obj U = T.obj U) : S = T :=
  Subtype.ext (funext h)

/-- Objectwise partial order on `SubmoduleFunctor F`. -/
instance instPartialOrder : PartialOrder (SubmoduleFunctor F) :=
  PartialOrder.lift obj fun _ _ h ↦ ext (congrFun h)

/-- Order comparison on `SubmoduleFunctor F` is objectwise inclusion of submodules. -/
lemma le_iff {S T : SubmoduleFunctor F} : S ≤ T ↔ ∀ U : C, S.obj U ≤ T.obj U := Iff.rfl

/-- Objectwise complete lattice structure on `SubmoduleFunctor F`. -/
instance instCompleteLattice : CompleteLattice (SubmoduleFunctor F) where
  sup S T := mk (fun U ↦ S.obj U ⊔ T.obj U) fun _ _ f ↦
    sup_le ((S.map_le f).trans (Submodule.comap_mono le_sup_left))
      ((T.map_le f).trans (Submodule.comap_mono le_sup_right))
  le_sup_left _ _ _ := le_sup_left
  le_sup_right _ _ _ := le_sup_right
  sup_le _ _ _ h₁ h₂ U := sup_le (h₁ U) (h₂ U)
  inf S T := mk (fun U ↦ S.obj U ⊓ T.obj U) fun _ _ f ↦
    le_inf (inf_le_left.trans (S.map_le f)) (inf_le_right.trans (T.map_le f))
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ U := le_inf (h₁ U) (h₂ U)
  sSup M := mk (fun U ↦ sSup ((fun S : SubmoduleFunctor F ↦ S.obj U) '' M)) fun _ _ f ↦
    sSup_le fun _ ⟨S, hS, hSU⟩ ↦ hSU ▸
      (S.map_le f).trans (Submodule.comap_mono (le_sSup ⟨S, hS, rfl⟩))
  isLUB_sSup _ :=
    ⟨fun S hS _ ↦ le_sSup ⟨S, hS, rfl⟩,
      fun _ hT U ↦ sSup_le <| by rintro _ ⟨_, hS, rfl⟩; exact hT hS U⟩
  sInf M := mk (fun U ↦ sInf ((fun S : SubmoduleFunctor F ↦ S.obj U) '' M)) fun _ _ f _ hx ↦
    Submodule.mem_sInf.mpr <| by
      rintro _ ⟨S, hS, rfl⟩
      exact S.map_mem f (Submodule.mem_sInf.mp hx _ ⟨S, hS, rfl⟩)
  isGLB_sInf _ :=
    ⟨fun S hS _ ↦ sInf_le ⟨S, hS, rfl⟩,
      fun _ hT U ↦ le_sInf <| by rintro _ ⟨_, hS, rfl⟩; exact hT hS U⟩
  top := mk (fun _ ↦ ⊤) fun _ _ _ ↦ le_top
  le_top _ _ := le_top
  bot := mk (fun _ ↦ ⊥) fun _ _ _ ↦ bot_le
  bot_le _ _ := bot_le

/-- The bottom submodule functor evaluates to $\bot$ at every object. -/
@[simp, grind =]
lemma bot_obj (U : C) : (⊥ : SubmoduleFunctor F).obj U = ⊥ := rfl

/-- The top submodule functor evaluates to $\top$ at every object. -/
@[simp, grind =]
lemma top_obj (U : C) : (⊤ : SubmoduleFunctor F).obj U = ⊤ := rfl

/-- Binary joins of submodule functors are computed objectwise. -/
@[simp, grind =]
lemma sup_obj (S T : SubmoduleFunctor F) (U : C) : (S ⊔ T).obj U = S.obj U ⊔ T.obj U := rfl

/-- Binary meets of submodule functors are computed objectwise. -/
@[simp, grind =]
lemma inf_obj (S T : SubmoduleFunctor F) (U : C) : (S ⊓ T).obj U = S.obj U ⊓ T.obj U := rfl

/-- Set suprema of submodule functors are computed objectwise. -/
@[simp, grind =]
lemma sSup_obj (M : Set (SubmoduleFunctor F)) (U : C) :
    (sSup M).obj U = ⨆ S ∈ M, S.obj U := by
  change sSup ((fun S : SubmoduleFunctor F ↦ S.obj U) '' M) = _
  rw [sSup_image]

/-- Set infima of submodule functors are computed objectwise. -/
@[simp, grind =]
lemma sInf_obj (M : Set (SubmoduleFunctor F)) (U : C) :
    (sInf M).obj U = ⨅ S ∈ M, S.obj U := by
  change sInf ((fun S : SubmoduleFunctor F ↦ S.obj U) '' M) = _
  rw [sInf_image]

/-- Indexed suprema of submodule functors are computed objectwise. -/
@[simp, grind =]
lemma iSup_obj {ι : Sort*} (s : ι → SubmoduleFunctor F) (U : C) :
    (⨆ i, s i).obj U = ⨆ i, (s i).obj U := by
  rw [iSup, sSup_obj, iSup_range]

/-- Indexed infima of submodule functors are computed objectwise. -/
@[simp, grind =]
lemma iInf_obj {ι : Sort*} (s : ι → SubmoduleFunctor F) (U : C) :
    (⨅ i, s i).obj U = ⨅ i, (s i).obj U := by
  rw [iInf, sInf_obj, iInf_range]

/-- `SubmoduleFunctor F` is a modular lattice, inheriting Dedekind modularity objectwise from
`Submodule`. -/
instance instIsModularLattice : IsModularLattice (SubmoduleFunctor F) where
  sup_inf_le_assoc_of_le {_} B {_} hAD U :=
    sup_inf_le_assoc_of_le (B.obj U) (le_iff.mp hAD U)

end SubmoduleFunctor

end CategoryTheory

end SubmoduleFunctorLattice

section SubmoduleFunctorOperations

open CategoryTheory Limits

universe w u v₁ u₁

namespace CategoryTheory

namespace SubmoduleFunctor

variable {C : Type u₁} [Category.{v₁} C] {R : Type u} [Ring R]
  {F F₁ F₂ : C ⥤ ModuleCat.{w} R}

/-- The underlying functor `C ⥤ ModuleCat R` associated to a submodule functor $S \le F$. -/
def toFunctor (S : SubmoduleFunctor F) : C ⥤ ModuleCat.{w} R where
  obj U := ModuleCat.of R (S.obj U)
  map {U V} f := ModuleCat.ofHom <|
    ((F.map f).hom.domRestrict (S.obj U)).codRestrict (S.obj V) fun x ↦ S.map_mem f x.2
  map_id U := by
    ext x
    exact ConcreteCategory.congr_hom (F.map_id U) x.1
  map_comp f g := by
    ext x
    exact ConcreteCategory.congr_hom (F.map_comp f g) x.1

/-- Definitional unfolding of `SubmoduleFunctor.toFunctor`. -/
lemma toFunctor_def (S : SubmoduleFunctor F) :
    S.toFunctor =
      { obj := fun U ↦ ModuleCat.of R (S.obj U)
        map := fun {U V} f ↦ ModuleCat.ofHom <|
          ((F.map f).hom.domRestrict (S.obj U)).codRestrict (S.obj V) fun x ↦ S.map_mem f x.2
        map_id := fun U ↦ by
          ext x; exact ConcreteCategory.congr_hom (F.map_id U) x.1
        map_comp := fun f g ↦ by
          ext x; exact ConcreteCategory.congr_hom (F.map_comp f g) x.1 } :=
  rfl

/-- Evaluating `S.toFunctor` at an object `U` yields the `R`-module `S.obj U`. -/
@[simp, grind =]
lemma toFunctor_obj (S : SubmoduleFunctor F) (U : C) :
    S.toFunctor.obj U = ModuleCat.of R (S.obj U) := rfl

/-- Evaluating `S.toFunctor` on a morphism `f : U ⟶ V` restricts `F.map f` to `S`. -/
@[simp, grind =]
lemma toFunctor_map (S : SubmoduleFunctor F) {U V : C} (f : U ⟶ V) :
    S.toFunctor.map f = ModuleCat.ofHom
      (((F.map f).hom.domRestrict (S.obj U)).codRestrict (S.obj V) fun x ↦ S.map_mem f x.2) :=
  rfl

/-- Inclusion morphism `S.toFunctor ⟶ T.toFunctor` induced by `S ≤ T`. -/
def homOfLE {S T : SubmoduleFunctor F} (h : S ≤ T) : S.toFunctor ⟶ T.toFunctor where
  app U := ModuleCat.ofHom (Submodule.inclusion (le_iff.mp h U))
  naturality _ _ _ := by ext x; rfl

/-- Definitional unfolding of `SubmoduleFunctor.homOfLE`. -/
lemma homOfLE_def {S T : SubmoduleFunctor F} (h : S ≤ T) :
    homOfLE h =
      { app := fun U ↦ ModuleCat.ofHom (Submodule.inclusion (le_iff.mp h U))
        naturality := fun _ _ _ ↦ by ext x; rfl } := rfl

/-- The component of `homOfLE h` at `U` is the submodule inclusion `S.obj U →ₗ[R] T.obj U`. -/
@[simp, grind =]
lemma homOfLE_app {S T : SubmoduleFunctor F} (h : S ≤ T) (U : C) :
    (homOfLE h).app U = ModuleCat.ofHom (Submodule.inclusion (le_iff.mp h U)) := rfl

/-- `homOfLE h` is a monomorphism in `C ⥤ ModuleCat R`. -/
instance instMonoHomOfLE {S T : SubmoduleFunctor F} (h : S ≤ T) : Mono (homOfLE h) :=
  (NatTrans.mono_iff_mono_app _).mpr fun U ↦
    (ModuleCat.mono_iff_injective _).mpr (Submodule.inclusion_injective (le_iff.mp h U))

/-- Canonical monomorphic inclusion `S.toFunctor ⟶ F` of a submodule functor. -/
def ι (S : SubmoduleFunctor F) : S.toFunctor ⟶ F where
  app U := ModuleCat.ofHom (S.obj U).subtype
  naturality _ _ _ := by ext x; rfl

/-- Definitional unfolding of `SubmoduleFunctor.ι`. -/
lemma ι_def (S : SubmoduleFunctor F) :
    S.ι =
      { app := fun U ↦ ModuleCat.ofHom (S.obj U).subtype
        naturality := fun _ _ _ ↦ by ext x; rfl } := rfl

/-- The component of `S.ι` at `U` is the submodule subtype inclusion `(S.obj U).subtype`. -/
@[simp, grind =]
lemma ι_app (S : SubmoduleFunctor F) (U : C) :
    S.ι.app U = ModuleCat.ofHom (S.obj U).subtype := rfl

/-- Composing `homOfLE h : S.toFunctor ⟶ T.toFunctor` with `T.ι` recovers `S.ι`. -/
@[reassoc (attr := simp)]
lemma homOfLE_comp_ι {S T : SubmoduleFunctor F} (h : S ≤ T) :
    homOfLE h ≫ T.ι = S.ι := by
  ext U x; rfl

/-- `S.ι` is a monomorphism in `C ⥤ ModuleCat R`. -/
instance instMonoIota (S : SubmoduleFunctor F) : Mono S.ι :=
  (NatTrans.mono_iff_mono_app _).mpr fun _ ↦
    (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective

/-- `(⊤ : SubmoduleFunctor F).ι` is an isomorphism in `C ⥤ ModuleCat R`. -/
instance instIsIsoTopIota : IsIso (⊤ : SubmoduleFunctor F).ι := by
  have : ∀ U : C, IsIso ((⊤ : SubmoduleFunctor F).ι.app U) := fun U ↦
    (ConcreteCategory.isIso_iff_bijective _).mpr
      ⟨Subtype.val_injective, fun x ↦ ⟨⟨x, Submodule.mem_top⟩, rfl⟩⟩
  exact NatIso.isIso_of_isIso_app _

/-- Direct image of a submodule functor along a natural transformation $\eta : F_1 \to F_2$. -/
def image (η : F₁ ⟶ F₂) (S : SubmoduleFunctor F₁) : SubmoduleFunctor F₂ :=
  mk (fun U ↦ (S.obj U).map (η.app U).hom) fun U V f ↦ by
    rintro _ ⟨x, hx, rfl⟩
    have hnat := ConcreteCategory.congr_hom (η.naturality f) x
    simp only [ModuleCat.comp_apply] at hnat
    change F₂.map f (η.app U x) ∈ (S.obj V).map (η.app V).hom
    rw [← hnat]
    exact ⟨F₁.map f x, S.map_mem f hx, rfl⟩

/-- Definitional unfolding of `SubmoduleFunctor.image`. -/
lemma image_def (η : F₁ ⟶ F₂) (S : SubmoduleFunctor F₁) :
    image η S = mk (fun U ↦ (S.obj U).map (η.app U).hom) (image η S).2 := rfl

/-- Evaluating `image η S` at `U` yields the direct image of `S.obj U` under `η.app U`. -/
@[simp, grind =]
lemma image_obj (η : F₁ ⟶ F₂) (S : SubmoduleFunctor F₁) (U : C) :
    (image η S).obj U = (S.obj U).map (η.app U).hom := rfl

/-- Preimage of a submodule functor along a natural transformation $\eta : F_1 \to F_2$. -/
def comap (η : F₁ ⟶ F₂) (T : SubmoduleFunctor F₂) : SubmoduleFunctor F₁ :=
  mk (fun U ↦ (T.obj U).comap (η.app U).hom) fun U V f x hx ↦ by
    have hnat := ConcreteCategory.congr_hom (η.naturality f) x
    simp only [ModuleCat.comp_apply] at hnat
    change η.app V (F₁.map f x) ∈ T.obj V
    rw [hnat]
    exact T.map_mem f hx

/-- Definitional unfolding of `SubmoduleFunctor.comap`. -/
lemma comap_def (η : F₁ ⟶ F₂) (T : SubmoduleFunctor F₂) :
    comap η T = mk (fun U ↦ (T.obj U).comap (η.app U).hom) (comap η T).2 := rfl

/-- Evaluating `comap η T` at `U` yields the preimage of `T.obj U` under `η.app U`. -/
@[simp, grind =]
lemma comap_obj (η : F₁ ⟶ F₂) (T : SubmoduleFunctor F₂) (U : C) :
    (comap η T).obj U = (T.obj U).comap (η.app U).hom := rfl

/-- Direct image and preimage of submodule functors along $\eta : F_1 \to F_2$ form a Galois
connection. -/
theorem gc_image_comap (η : F₁ ⟶ F₂) : GaloisConnection (image η) (comap η) :=
  fun _ _ ↦ ⟨fun h U ↦ Submodule.map_le_iff_le_comap.mp (le_iff.mp h U),
    fun h U ↦ Submodule.map_le_iff_le_comap.mpr (le_iff.mp h U)⟩

/-- Range submodule functor of a natural transformation $\eta : F_1 \to F_2$. -/
def range (η : F₁ ⟶ F₂) : SubmoduleFunctor F₂ := image η ⊤

/-- Definitional unfolding of `SubmoduleFunctor.range`. -/
lemma range_def (η : F₁ ⟶ F₂) : range η = image η ⊤ := rfl

/-- Evaluating `range η` at `U` yields the linear range of `η.app U`. -/
@[simp, grind =]
lemma range_obj (η : F₁ ⟶ F₂) (U : C) :
    (range η).obj U = LinearMap.range (η.app U).hom := by
  simp [range_def]

/-- Kernel submodule functor of a natural transformation $\eta : F_1 \to F_2$. -/
def ker (η : F₁ ⟶ F₂) : SubmoduleFunctor F₁ := comap η ⊥

/-- Definitional unfolding of `SubmoduleFunctor.ker`. -/
lemma ker_def (η : F₁ ⟶ F₂) : ker η = comap η ⊥ := rfl

/-- Evaluating `ker η` at `U` yields the linear kernel of `η.app U`. -/
@[simp, grind =]
lemma ker_obj (η : F₁ ⟶ F₂) (U : C) :
    (ker η).obj U = LinearMap.ker (η.app U).hom := by
  simp [ker_def]

/-- Cyclic submodule functor $\langle x \rangle_F$ generated by an element $x \in F(V)$. -/
def span (V : C) (x : F.obj V) : SubmoduleFunctor F :=
  mk (fun U ↦ Submodule.span R (Set.range fun f : V ⟶ U ↦ F.map f x)) fun U W g ↦ by
    rw [Submodule.span_le]
    rintro _ ⟨f, rfl⟩
    exact Submodule.subset_span ⟨f ≫ g, by simp⟩

/-- Definitional unfolding of `SubmoduleFunctor.span`. -/
lemma span_def (V : C) (x : F.obj V) :
    span V x =
      mk (fun U ↦ Submodule.span R (Set.range fun f : V ⟶ U ↦ F.map f x)) (span V x).2 := rfl

/-- Evaluating `span V x` at `U` yields the `R`-span of all images `F.map f x` for `f : V ⟶ U`. -/
@[simp, grind =]
lemma span_obj (V : C) (x : F.obj V) (U : C) :
    (span V x).obj U = Submodule.span R (Set.range fun f : V ⟶ U ↦ F.map f x) := rfl

/-- Every element $x \in F(V)$ belongs to the $V$-component of the cyclic submodule functor
`span V x`. -/
lemma mem_span_self (V : C) (x : F.obj V) : x ∈ (span V x).obj V :=
  Submodule.subset_span (Set.mem_range.mpr ⟨𝟙 V, by simp⟩)

/-- A cyclic submodule functor `span V x` is contained in `S` if and only if `x ∈ S.obj V`. -/
@[simp, grind =]
lemma span_le_iff (V : C) (x : F.obj V) (S : SubmoduleFunctor F) :
    span V x ≤ S ↔ x ∈ S.obj V := by
  refine ⟨fun h ↦ le_iff.mp h V (mem_span_self V x), fun hx U ↦ ?_⟩
  rw [span_obj, Submodule.span_le]
  rintro _ ⟨f, rfl⟩
  exact S.map_mem f hx

end SubmoduleFunctor

end CategoryTheory

end SubmoduleFunctorOperations

section SubmoduleFunctorSubobjects

open CategoryTheory Limits

universe w u v₁ u₁

namespace CategoryTheory

namespace SubmoduleFunctor

variable {C : Type u₁} [Category.{v₁} C] {R : Type u} [Ring R]
  {F F₁ F₂ : C ⥤ ModuleCat.{w} R}

/-- Induced morphism `(comap η T).toFunctor ⟶ T.toFunctor` along $\eta : F_1 \to F_2$. -/
def comapHom (η : F₁ ⟶ F₂) (T : SubmoduleFunctor F₂) :
    (comap η T).toFunctor ⟶ T.toFunctor where
  app U := ModuleCat.ofHom <|
    ((η.app U).hom.domRestrict ((comap η T).obj U)).codRestrict (T.obj U) fun x ↦ x.2
  naturality {U V} f :=
    (cancel_mono (T.ι.app V)).mp <| by
      ext x
      exact ConcreteCategory.congr_hom (η.naturality f) x.1

/-- Definitional unfolding of `SubmoduleFunctor.comapHom`. -/
lemma comapHom_def (η : F₁ ⟶ F₂) (T : SubmoduleFunctor F₂) :
    comapHom η T =
      { app := fun U ↦ ModuleCat.ofHom <|
          ((η.app U).hom.domRestrict ((comap η T).obj U)).codRestrict (T.obj U) fun x ↦ x.2
        naturality := (comapHom η T).naturality } := rfl

/-- The component of `comapHom η T` at `U` restricts `η.app U` from `(comap η T).obj U` to
`T.obj U`. -/
@[simp, grind =]
lemma comapHom_app (η : F₁ ⟶ F₂) (T : SubmoduleFunctor F₂) (U : C) :
    (comapHom η T).app U = ModuleCat.ofHom
      (((η.app U).hom.domRestrict ((comap η T).obj U)).codRestrict (T.obj U) fun x ↦ x.2) := rfl

/-- When $\eta : F_1 \hookrightarrow F_2$ is a monomorphism, `comapHom η T` is a monomorphism. -/
instance instMonoComapHom (η : F₁ ⟶ F₂) [Mono η] (T : SubmoduleFunctor F₂) :
    Mono (comapHom η T) :=
  (NatTrans.mono_iff_mono_app _).mpr fun U ↦
    (ModuleCat.mono_iff_injective _).mpr fun _ _ hxy ↦
      Subtype.ext <| ((ModuleCat.mono_iff_injective (η.app U)).mp inferInstance)
        (congrArg Subtype.val hxy)

/-- Induced epimorphism `S.toFunctor ⟶ (image η S).toFunctor` along $\eta : F_1 \to F_2$. -/
def imageHom (η : F₁ ⟶ F₂) (S : SubmoduleFunctor F₁) :
    S.toFunctor ⟶ (image η S).toFunctor where
  app U := ModuleCat.ofHom <|
    ((η.app U).hom.domRestrict (S.obj U)).codRestrict ((image η S).obj U) fun x ↦ by
      rw [image_obj]
      exact Submodule.mem_map_of_mem x.2
  naturality {U V} f :=
    (cancel_mono ((image η S).ι.app V)).mp <| by
      ext x
      exact ConcreteCategory.congr_hom (η.naturality f) x.1

/-- Definitional unfolding of `SubmoduleFunctor.imageHom`. -/
lemma imageHom_def (η : F₁ ⟶ F₂) (S : SubmoduleFunctor F₁) :
    imageHom η S =
      { app := fun U ↦ ModuleCat.ofHom <|
          ((η.app U).hom.domRestrict (S.obj U)).codRestrict ((image η S).obj U) fun x ↦ by
            rw [image_obj]
            exact Submodule.mem_map_of_mem x.2
        naturality := (imageHom η S).naturality } := rfl

/-- The component of `imageHom η S` at `U` restricts `η.app U` from `S.obj U` onto
`(image η S).obj U`. -/
@[simp, grind =]
lemma imageHom_app (η : F₁ ⟶ F₂) (S : SubmoduleFunctor F₁) (U : C) :
    (imageHom η S).app U = ModuleCat.ofHom
      (((η.app U).hom.domRestrict (S.obj U)).codRestrict ((image η S).obj U) fun x ↦ by
        rw [image_obj]
        exact Submodule.mem_map_of_mem x.2) := rfl

/-- `imageHom η S` is objectwise surjective and hence an epimorphism in `C ⥤ ModuleCat R`. -/
instance instEpiImageHom (η : F₁ ⟶ F₂) (S : SubmoduleFunctor F₁) : Epi (imageHom η S) :=
  (NatTrans.epi_iff_epi_app _).mpr fun U ↦
    (ModuleCat.epi_iff_surjective _).mpr fun y ↦ by
      let y0 : (image η S).obj U := y
      have hy : (y0 : F₂.obj U) ∈ (S.obj U).map (η.app U).hom := by
        rw [← image_obj]; exact y0.2
      obtain ⟨x, hx, hxy⟩ := hy
      let x' : S.toFunctor.obj U := ⟨x, hx⟩
      exact ⟨x', Subtype.ext hxy⟩

/-- Canonical order isomorphism identifying `SubmoduleFunctor F` with the categorical subobject
lattice `Subobject F`. -/
noncomputable def orderIsoSubobject (F : C ⥤ ModuleCat.{w} R) :
    SubmoduleFunctor F ≃o Subobject F where
  toFun S := Subobject.mk S.ι
  invFun X := range X.arrow
  left_inv S := by
    ext U x
    rw [range_obj, LinearMap.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      have ha : (Subobject.mk S.ι).arrow = (Subobject.underlyingIso S.ι).hom ≫ S.ι :=
        (Subobject.underlyingIso_hom_comp_eq_mk S.ι).symm
      rw [ha]
      let w : S.obj U := ((Subobject.underlyingIso S.ι).hom.app U) z
      exact w.2
    · intro hx
      let u0 : S.toFunctor.obj U := ⟨x, hx⟩
      refine ⟨(Subobject.underlyingIso S.ι).inv.app U u0, ?_⟩
      exact ConcreteCategory.congr_hom
        (NatTrans.congr_app (Subobject.underlyingIso_arrow S.ι) U) u0
  right_inv X := by
    let e : (X : C ⥤ ModuleCat.{w} R) ≅ (range X.arrow).toFunctor :=
      NatIso.ofComponents
        (fun U ↦ LinearEquiv.toModuleIso <| LinearEquiv.ofBijective
          ((X.arrow.app U).hom.codRestrict ((range X.arrow).obj U) fun x ↦ by
            rw [range_obj]; exact ⟨x, rfl⟩)
          ⟨fun _ _ hxy ↦ (ModuleCat.mono_iff_injective (X.arrow.app U)).mp inferInstance
            (congrArg Subtype.val hxy),
            fun y ↦ by
              have hy : (y : F.obj U) ∈ LinearMap.range (X.arrow.app U).hom := by
                rw [← range_obj]; exact y.2
              obtain ⟨x, hxy⟩ := hy
              exact ⟨x, Subtype.ext hxy⟩⟩)
        fun {U V} f ↦
          (cancel_mono ((range X.arrow).ι.app V)).mp <| by
            ext x
            exact ConcreteCategory.congr_hom (X.arrow.naturality f) x
    refine (Subobject.mk_eq_mk_of_comm X.arrow (range X.arrow).ι e ?_).symm.trans
      (Subobject.mk_arrow X)
    ext U z
    rfl
  map_rel_iff' {S T} := by
    refine ⟨fun h ↦ le_iff.mpr fun U x hx ↦ ?_,
      fun h ↦ Subobject.mk_le_mk_of_comm (homOfLE h) (homOfLE_comp_ι h)⟩
    let k := Subobject.ofMkLEMk S.ι T.ι h
    let u0 : S.toFunctor.obj U := ⟨x, hx⟩
    have hcomm := ConcreteCategory.congr_hom
      (NatTrans.congr_app (Subobject.ofMkLEMk_comp h) U) u0
    let v0 : T.obj U := k.app U u0
    have hv : (v0 : F.obj U) = x := hcomm
    exact hv ▸ v0.2

/-- Definitional unfolding of the forward function of `orderIsoSubobject`. -/
lemma orderIsoSubobject_def (F : C ⥤ ModuleCat.{w} R) :
    (orderIsoSubobject F : SubmoduleFunctor F → Subobject F) = fun S ↦ Subobject.mk S.ι := rfl

/-- `orderIsoSubobject F` sends a submodule functor `S` to `Subobject.mk S.ι`. -/
@[simp, grind =]
lemma orderIsoSubobject_apply (F : C ⥤ ModuleCat.{w} R) (S : SubmoduleFunctor F) :
    orderIsoSubobject F S = Subobject.mk S.ι := rfl

/-- The inverse of `orderIsoSubobject F` sends a subobject `X` to `range X.arrow`. -/
@[simp, grind =]
lemma orderIsoSubobject_symm_apply (F : C ⥤ ModuleCat.{w} R) (X : Subobject F) :
    (orderIsoSubobject F).symm X = range X.arrow := rfl

/-- Quotient functor $U \mapsto F(U) / S(U)$ associated to a submodule functor $S \le F$. -/
def quotientFunctor (S : SubmoduleFunctor F) : C ⥤ ModuleCat.{w} R where
  obj U := ModuleCat.of R (F.obj U ⧸ S.obj U)
  map {U V} f := ModuleCat.ofHom (Submodule.mapQ (S.obj U) (S.obj V) (F.map f).hom (S.map_le f))
  map_id U := by
    ext x
    exact congrArg (Submodule.Quotient.mk (p := S.obj U))
      (ConcreteCategory.congr_hom (F.map_id U) x)
  map_comp {U V W} f g := by
    ext x
    exact congrArg (Submodule.Quotient.mk (p := S.obj W))
      (ConcreteCategory.congr_hom (F.map_comp f g) x)

/-- Definitional unfolding of `SubmoduleFunctor.quotientFunctor`. -/
lemma quotientFunctor_def (S : SubmoduleFunctor F) :
    S.quotientFunctor =
      { obj := fun U ↦ ModuleCat.of R (F.obj U ⧸ S.obj U)
        map := fun {U V} f ↦
          ModuleCat.ofHom (Submodule.mapQ (S.obj U) (S.obj V) (F.map f).hom (S.map_le f))
        map_id := S.quotientFunctor.map_id
        map_comp := S.quotientFunctor.map_comp } := rfl

/-- Evaluating `S.quotientFunctor` at `U` yields the quotient module `F.obj U ⧸ S.obj U`. -/
@[simp, grind =]
lemma quotientFunctor_obj (S : SubmoduleFunctor F) (U : C) :
    S.quotientFunctor.obj U = ModuleCat.of R (F.obj U ⧸ S.obj U) := rfl

/-- Evaluating `S.quotientFunctor` on `f : U ⟶ V` yields the induced quotient linear map. -/
@[simp, grind =]
lemma quotientFunctor_map (S : SubmoduleFunctor F) {U V : C} (f : U ⟶ V) :
    S.quotientFunctor.map f =
      ModuleCat.ofHom (Submodule.mapQ (S.obj U) (S.obj V) (F.map f).hom (S.map_le f)) := rfl

/-- Canonical quotient natural transformation $F \twoheadrightarrow F / S$. -/
def mkQ (S : SubmoduleFunctor F) : F ⟶ S.quotientFunctor where
  app U := ModuleCat.ofHom (S.obj U).mkQ
  naturality _ _ _ := by ext x; rfl

/-- Definitional unfolding of `SubmoduleFunctor.mkQ`. -/
lemma mkQ_def (S : SubmoduleFunctor F) :
    S.mkQ = { app := fun U ↦ ModuleCat.ofHom (S.obj U).mkQ, naturality := S.mkQ.naturality } := rfl

/-- The component of `S.mkQ` at `U` is the submodule quotient map `(S.obj U).mkQ`. -/
@[simp, grind =]
lemma mkQ_app (S : SubmoduleFunctor F) (U : C) :
    S.mkQ.app U = ModuleCat.ofHom (S.obj U).mkQ := rfl

/-- Composing the inclusion `S.ι` with the quotient projection `S.mkQ` gives zero. -/
@[reassoc (attr := simp)]
lemma ι_comp_mkQ (S : SubmoduleFunctor F) : S.ι ≫ S.mkQ = 0 := by
  ext U x
  exact (Submodule.Quotient.mk_eq_zero (S.obj U)).mpr x.2

/-- If the canonical quotient projection `S.mkQ` vanishes, then $S = \top$. -/
lemma eq_top_of_mkQ_eq_zero {S : SubmoduleFunctor F} (h : S.mkQ = 0) : S = ⊤ := by
  ext U x
  simp only [top_obj, Submodule.mem_top, iff_true]
  have hx := ConcreteCategory.congr_hom (NatTrans.congr_app h U) x
  simp only [mkQ_app, NatTrans.app_zero, ModuleCat.hom_zero, LinearMap.zero_apply] at hx
  exact (Submodule.Quotient.mk_eq_zero (S.obj U)).mp hx

end SubmoduleFunctor

end CategoryTheory

end SubmoduleFunctorSubobjects

section FiniteLengthFunctors

open CategoryTheory Limits

universe w u v₁ u₁

namespace CategoryTheory

variable {C : Type u₁} [Category.{v₁} C] {R : Type u} [Ring R]

/-- A functor $F : \mathcal{C} \to \mathrm{Mod}\text{-}R$ has finite length if its submodule
functor lattice satisfies both the descending (`WellFoundedLT`) and ascending (`WellFoundedGT`)
chain conditions. -/
def IsFiniteLengthFunctor (F : C ⥤ ModuleCat.{w} R) : Prop :=
  WellFoundedLT (SubmoduleFunctor F) ∧ WellFoundedGT (SubmoduleFunctor F)

/-- Definitional unfolding of `IsFiniteLengthFunctor`. -/
lemma isFiniteLengthFunctor_def (F : C ⥤ ModuleCat.{w} R) :
    IsFiniteLengthFunctor F =
      (WellFoundedLT (SubmoduleFunctor F) ∧ WellFoundedGT (SubmoduleFunctor F)) := rfl

/-- Equivalence unfolding `IsFiniteLengthFunctor F` into the descending and ascending chain
conditions on `SubmoduleFunctor F`. -/
@[grind =]
lemma isFiniteLengthFunctor_iff (F : C ⥤ ModuleCat.{w} R) :
    IsFiniteLengthFunctor F ↔
      WellFoundedLT (SubmoduleFunctor F) ∧ WellFoundedGT (SubmoduleFunctor F) := Iff.rfl

/-- Transfer `IsFiniteLengthFunctor` along any order embedding of `SubmoduleFunctor F` into a
partial order satisfying both descending and ascending chain conditions. -/
lemma IsFiniteLengthFunctor.of_orderEmbedding {F : C ⥤ ModuleCat.{w} R} {α : Type*}
    [PartialOrder α] [WellFoundedLT α] [WellFoundedGT α] (emb : SubmoduleFunctor F ↪o α) :
    IsFiniteLengthFunctor F :=
  ⟨emb.wellFoundedLT, emb.wellFoundedGT⟩

/-- `IsFiniteLengthFunctor F` holds if and only if `SubmoduleFunctor F` admits a finite
composition series from $\bot$ to $\top$. -/
theorem isFiniteLengthFunctor_iff_exists_compositionSeries (F : C ⥤ ModuleCat.{w} R) :
    IsFiniteLengthFunctor F ↔
      ∃ s : CompositionSeries (SubmoduleFunctor F), s.head = ⊥ ∧ s.last = ⊤ := by
  rw [isFiniteLengthFunctor_iff]
  refine ⟨fun ⟨_, _⟩ ↦ ?_, fun ⟨s, hs₁, hs₂⟩ ↦
    ⟨ModularLattice.wellFoundedLT_of_compositionSeries s hs₁ hs₂,
      ModularLattice.wellFoundedGT_of_compositionSeries s hs₁ hs₂⟩⟩
  obtain ⟨f, f0, n, hn⟩ :=
    exists_covBy_seq_of_wellFoundedLT_wellFoundedGT (SubmoduleFunctor F)
  exact ⟨⟨n, fun i ↦ f i, fun i ↦ hn.2 i i.2⟩, f0.eq_bot, hn.1.eq_top⟩

/-- Any subobject of a finite-length functor has finite length. -/
theorem IsFiniteLengthFunctor.of_mono {F₁ F₂ : C ⥤ ModuleCat.{w} R} (i : F₁ ⟶ F₂) [Mono i]
    (hF₂ : IsFiniteLengthFunctor F₂) : IsFiniteLengthFunctor F₁ := by
  have hleft : ∀ S : SubmoduleFunctor F₁,
      SubmoduleFunctor.comap i (SubmoduleFunctor.image i S) = S := by
    intro S; ext U x
    simp only [SubmoduleFunctor.comap_obj, SubmoduleFunctor.image_obj, Submodule.mem_comap,
      Submodule.mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ ((ModuleCat.mono_iff_injective (i.app U)).mp inferInstance hyx) ▸ hy,
      fun hx ↦ ⟨x, hx, rfl⟩⟩
  let emb : SubmoduleFunctor F₁ ↪o SubmoduleFunctor F₂ :=
    OrderEmbedding.ofMapLEIff (SubmoduleFunctor.image i) fun S T ↦
      ⟨fun h ↦ by
          rw [← hleft S, ← hleft T]
          exact SubmoduleFunctor.le_iff.mpr fun U ↦
            Submodule.comap_mono (SubmoduleFunctor.le_iff.mp h U),
        fun h ↦ SubmoduleFunctor.le_iff.mpr fun U ↦
          Submodule.map_mono (SubmoduleFunctor.le_iff.mp h U)⟩
  have := hF₂.1; have := hF₂.2
  exact ⟨emb.wellFoundedLT, emb.wellFoundedGT⟩

/-- Any quotient of a finite-length functor has finite length. -/
theorem IsFiniteLengthFunctor.of_epi {F₁ F₂ : C ⥤ ModuleCat.{w} R} (q : F₁ ⟶ F₂) [Epi q]
    (hF₁ : IsFiniteLengthFunctor F₁) : IsFiniteLengthFunctor F₂ := by
  have hright : ∀ T : SubmoduleFunctor F₂,
      SubmoduleFunctor.image q (SubmoduleFunctor.comap q T) = T := by
    intro T; ext U y
    simp only [SubmoduleFunctor.image_obj, SubmoduleFunctor.comap_obj, Submodule.mem_map,
      Submodule.mem_comap]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx, fun hy ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (ModuleCat.epi_iff_surjective (q.app U)).mp inferInstance y
    exact ⟨x, hy, rfl⟩
  let emb : SubmoduleFunctor F₂ ↪o SubmoduleFunctor F₁ :=
    OrderEmbedding.ofMapLEIff (SubmoduleFunctor.comap q) fun S T ↦
      ⟨fun h ↦ by
          rw [← hright S, ← hright T]
          exact SubmoduleFunctor.le_iff.mpr fun U ↦
            Submodule.map_mono (SubmoduleFunctor.le_iff.mp h U),
        fun h ↦ SubmoduleFunctor.le_iff.mpr fun U ↦
          Submodule.comap_mono (SubmoduleFunctor.le_iff.mp h U)⟩
  have := hF₁.1; have := hF₁.2
  exact ⟨emb.wellFoundedLT, emb.wellFoundedGT⟩

/-- Finite-length functors are closed under natural isomorphisms. -/
lemma IsFiniteLengthFunctor.of_iso {F₁ F₂ : C ⥤ ModuleCat.{w} R} (e : F₁ ≅ F₂)
    (hF₁ : IsFiniteLengthFunctor F₁) : IsFiniteLengthFunctor F₂ :=
  hF₁.of_mono e.inv

/-- `IsFiniteLengthFunctor` is invariant under natural isomorphism. -/
lemma isFiniteLengthFunctor_iff_of_iso {F₁ F₂ : C ⥤ ModuleCat.{w} R} (e : F₁ ≅ F₂) :
    IsFiniteLengthFunctor F₁ ↔ IsFiniteLengthFunctor F₂ :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- If $F_1 \xrightarrow{i} F_2 \xrightarrow{q} F_3$ satisfies `range i = ker q` and $F_1, F_3$
have finite length, then $F_2$ has finite length. -/
theorem IsFiniteLengthFunctor.of_exact {F₁ F₂ F₃ : C ⥤ ModuleCat.{w} R} (i : F₁ ⟶ F₂)
    (q : F₂ ⟶ F₃) (hex : SubmoduleFunctor.range i = SubmoduleFunctor.ker q)
    (h₁ : IsFiniteLengthFunctor F₁) (h₃ : IsFiniteLengthFunctor F₃) :
    IsFiniteLengthFunctor F₂ := by
  let Φ : SubmoduleFunctor F₂ → SubmoduleFunctor F₁ × SubmoduleFunctor F₃ :=
    fun A ↦ (SubmoduleFunctor.comap i A, SubmoduleFunctor.image q A)
  have hstrict : StrictMono Φ := by
    intro A B hAB
    refine lt_of_le_of_ne
      ⟨SubmoduleFunctor.le_iff.mpr fun U ↦
          Submodule.comap_mono (SubmoduleFunctor.le_iff.mp hAB.le U),
        SubmoduleFunctor.le_iff.mpr fun U ↦
          Submodule.map_mono (SubmoduleFunctor.le_iff.mp hAB.le U)⟩ ?_
    intro heq
    apply hAB.ne
    have hcomap : SubmoduleFunctor.comap i A = SubmoduleFunctor.comap i B :=
      congrArg (_root_.Prod.fst :
        SubmoduleFunctor F₁ × SubmoduleFunctor F₃ → SubmoduleFunctor F₁) heq
    have himg : SubmoduleFunctor.image q A = SubmoduleFunctor.image q B :=
      congrArg (_root_.Prod.snd :
        SubmoduleFunctor F₁ × SubmoduleFunctor F₃ → SubmoduleFunctor F₃) heq
    refine le_antisymm hAB.le (SubmoduleFunctor.le_iff.mpr fun U b hb ↦ ?_)
    have hgb : q.app U b ∈ (SubmoduleFunctor.image q A).obj U := by
      rw [himg, SubmoduleFunctor.image_obj]
      exact Submodule.mem_map_of_mem hb
    rw [SubmoduleFunctor.image_obj] at hgb
    obtain ⟨a, ha, hga⟩ := hgb
    have hker : b - a ∈ (SubmoduleFunctor.ker q).obj U := by
      rw [SubmoduleFunctor.ker_obj, LinearMap.mem_ker, map_sub]
      exact sub_eq_zero.mpr hga.symm
    rw [← hex, SubmoduleFunctor.range_obj] at hker
    obtain ⟨x, hx⟩ := hker
    have hxB : x ∈ (SubmoduleFunctor.comap i B).obj U := by
      rw [SubmoduleFunctor.comap_obj, Submodule.mem_comap]
      change i.app U x ∈ B.obj U
      rw [hx]
      exact (B.obj U).sub_mem hb (SubmoduleFunctor.le_iff.mp hAB.le U ha)
    rw [← hcomap, SubmoduleFunctor.comap_obj, Submodule.mem_comap] at hxB
    have hba : b - a ∈ A.obj U := by
      rw [← hx]; exact hxB
    simpa using (A.obj U).add_mem hba ha
  have := h₁.1; have := h₁.2; have := h₃.1; have := h₃.2
  exact ⟨hstrict.wellFoundedLT, hstrict.wellFoundedGT⟩

/-- Finite-length functors are closed under categorical short exact sequences. -/
theorem IsFiniteLengthFunctor.of_shortExact {S : ShortComplex (C ⥤ ModuleCat.{w} R)}
    (hS : S.ShortExact) (h₁ : IsFiniteLengthFunctor S.X₁) (h₃ : IsFiniteLengthFunctor S.X₃) :
    IsFiniteLengthFunctor S.X₂ := by
  refine IsFiniteLengthFunctor.of_exact S.f S.g ?_ h₁ h₃
  ext U x
  rw [SubmoduleFunctor.range_obj, SubmoduleFunctor.ker_obj]
  have hexU := (hS.exact.map ((evaluation C (ModuleCat.{w} R)).obj U)).moduleCat_range_eq_ker
  exact SetLike.ext_iff.mp hexU x

/-- Any zero functor has finite length. -/
theorem isFiniteLengthFunctor_of_isZero {F : C ⥤ ModuleCat.{w} R} (hF : IsZero F) :
    IsFiniteLengthFunctor F := by
  have : Subsingleton (SubmoduleFunctor F) :=
    ⟨fun S T ↦ SubmoduleFunctor.ext fun U ↦ by
      have : Subsingleton (F.obj U) :=
        ModuleCat.subsingleton_of_isZero (hF.obj U)
      exact Subsingleton.elim _ _⟩
  exact ⟨inferInstance, inferInstance⟩

/-- The underlying functor of the bottom submodule functor $\bot \le F$ has finite length. -/
lemma SubmoduleFunctor.isFiniteLengthFunctor_bot (F : C ⥤ ModuleCat.{w} R) :
    IsFiniteLengthFunctor (⊥ : SubmoduleFunctor F).toFunctor := by
  refine isFiniteLengthFunctor_of_isZero ?_
  rw [Functor.isZero_iff]
  intro U
  rw [IsZero.iff_id_eq_zero]
  ext ⟨x, hx⟩
  rw [SubmoduleFunctor.bot_obj, Submodule.mem_bot] at hx
  subst hx
  rfl

/-- Finite-length functors are closed under binary biproducts. -/
theorem IsFiniteLengthFunctor.biprod {F₁ F₂ : C ⥤ ModuleCat.{w} R}
    (h₁ : IsFiniteLengthFunctor F₁) (h₂ : IsFiniteLengthFunctor F₂) :
    IsFiniteLengthFunctor (F₁ ⊞ F₂) := by
  refine IsFiniteLengthFunctor.of_exact (biprod.inl : F₁ ⟶ F₁ ⊞ F₂)
    (biprod.snd : F₁ ⊞ F₂ ⟶ F₂) ?_ h₁ h₂
  ext U z
  rw [SubmoduleFunctor.range_obj, SubmoduleFunctor.ker_obj, LinearMap.mem_range, LinearMap.mem_ker]
  refine ⟨?_, fun hz ↦ ⟨(biprod.fst : F₁ ⊞ F₂ ⟶ F₁).app U z, ?_⟩⟩
  · rintro ⟨x, rfl⟩
    have h0 := ConcreteCategory.congr_hom
      (NatTrans.congr_app (biprod.inl_snd (X := F₁) (Y := F₂)) U) x
    simpa only [NatTrans.comp_app, ModuleCat.comp_apply, NatTrans.app_zero,
      ModuleCat.hom_zero, LinearMap.zero_apply] using h0
  · have htot := ConcreteCategory.congr_hom
      (NatTrans.congr_app (biprod.total (X := F₁) (Y := F₂)) U) z
    simp only [NatTrans.app_add, NatTrans.comp_app, ModuleCat.hom_add, LinearMap.add_apply,
      ModuleCat.comp_apply, NatTrans.id_app, ModuleCat.id_apply] at htot
    have hz' : (biprod.snd : F₁ ⊞ F₂ ⟶ F₂).app U z = 0 := hz
    rw [hz', map_zero, add_zero] at htot
    exact htot

/-- Binary join of finite-length submodule functors has finite length. -/
theorem SubmoduleFunctor.isFiniteLengthFunctor_sup {F : C ⥤ ModuleCat.{w} R}
    {S₁ S₂ : SubmoduleFunctor F} (h₁ : IsFiniteLengthFunctor S₁.toFunctor)
    (h₂ : IsFiniteLengthFunctor S₂.toFunctor) :
    IsFiniteLengthFunctor (S₁ ⊔ S₂).toFunctor := by
  let ι₁ : S₁.toFunctor ⟶ (S₁ ⊔ S₂).toFunctor :=
    SubmoduleFunctor.homOfLE (le_sup_left : S₁ ≤ S₁ ⊔ S₂)
  let ι₂ : S₂.toFunctor ⟶ (S₁ ⊔ S₂).toFunctor :=
    SubmoduleFunctor.homOfLE (le_sup_right : S₂ ≤ S₁ ⊔ S₂)
  let σ : S₁.toFunctor ⊞ S₂.toFunctor ⟶ (S₁ ⊔ S₂).toFunctor := biprod.desc ι₁ ι₂
  have : Epi σ := (NatTrans.epi_iff_epi_app _).mpr fun U ↦ by
    rw [ModuleCat.epi_iff_surjective]
    rintro ⟨_, hz⟩
    rw [SubmoduleFunctor.sup_obj, Submodule.mem_sup] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    let x' : S₁.toFunctor.obj U := ⟨x, hx⟩
    let y' : S₂.toFunctor.obj U := ⟨y, hy⟩
    refine ⟨(biprod.inl : S₁.toFunctor ⟶ S₁.toFunctor ⊞ S₂.toFunctor).app U x' +
      (biprod.inr : S₂.toFunctor ⟶ S₁.toFunctor ⊞ S₂.toFunctor).app U y', ?_⟩
    have h₁U := ConcreteCategory.congr_hom (NatTrans.congr_app (biprod.inl_desc ι₁ ι₂) U) x'
    have h₂U := ConcreteCategory.congr_hom (NatTrans.congr_app (biprod.inr_desc ι₁ ι₂) U) y'
    simp only [NatTrans.comp_app, ModuleCat.comp_apply] at h₁U h₂U
    rw [map_add]
    change σ.app U _ + σ.app U _ = _
    rw [h₁U, h₂U]
    rfl
  exact (h₁.biprod h₂).of_epi σ

/-- Finite `Finset.sup` of finite-length submodule functors has finite length. -/
theorem SubmoduleFunctor.isFiniteLengthFunctor_finset_sup {F : C ⥤ ModuleCat.{w} R}
    {ι : Type*} (s : Finset ι) (S : ι → SubmoduleFunctor F)
    (hS : ∀ i ∈ s, IsFiniteLengthFunctor (S i).toFunctor) :
    IsFiniteLengthFunctor (s.sup S).toFunctor := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using SubmoduleFunctor.isFiniteLengthFunctor_bot F
  | insert a s ha ih =>
    rw [Finset.sup_insert]
    exact SubmoduleFunctor.isFiniteLengthFunctor_sup
      (hS a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hS i (Finset.mem_insert_of_mem hi))

end CategoryTheory

end FiniteLengthFunctors
