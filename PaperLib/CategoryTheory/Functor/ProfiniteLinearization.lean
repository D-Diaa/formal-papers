module

public import PaperLib.CategoryTheory.Functor.AnalyticWitness
public import PaperLib.CategoryTheory.Functor.DiscreteProfinite
public import PaperLib.CategoryTheory.Functor.SubcategoryProfiniteQuotient
public import Mathlib.Topology.LocallyConstant.Algebra

/-!
# Continuous Profinite Linearization and Analytic Profinite Presheaves

This module constructs the continuous $R$-linearization functors from profinite spaces, covariant
profinite copresheaves, and contravariant profinite presheaves into module categories via locally
constant functions (`LocallyConstant`), characterizes monomorphisms of linearized morphisms in terms
of surjectivity and epimorphicity in `Profinite`, defines analytic profinite presheaves and
copresheaves over fields together with their closure under subcategory-detected profinite quotients,
and establishes `[Nontrivial]` positive and negative witnesses via constant finite profinite
presheaves and the contravariant Boolean power profinite presheaf.

## Main declarations

- `CategoryTheory.profiniteMapcModule`, `CategoryTheory.mono_profiniteMapcModule_map_iff_epi`:
  continuous $R$-linearization $\mathrm{Map}_c(-, R) : \mathbf{Profinite}^{\mathrm{op}} \to
  \mathrm{Mod}\text{-}R$ and its surjection-to-monomorphism criterion.
- `CategoryTheory.profiniteCoPresheafLinearization`,
  `CategoryTheory.profinitePresheafLinearization`,
  `CategoryTheory.profinitePresheafLinearizationIso`,
  `CategoryTheory.mono_profinitePresheafLinearization_map_iff_epi`:
  covariant and contravariant profinite diagram linearizations, compatibility across
  `Functor.leftOpRightOpEquiv`, and epimorphism-to-monomorphism characterization.
- `CategoryTheory.IsAnalyticProfinitePresheaf`, `CategoryTheory.analyticProfinitePresheafProp`,
  `CategoryTheory.IsAnalyticProfiniteCoPresheaf`, `CategoryTheory.analyticProfiniteCoPresheafProp`:
  analytic profinite presheaves $\mathcal{G}_\omega^{\mathrm{op}}(\mathbb{F})$ and copresheaves
  $\mathcal{G}_\omega(\mathbb{F})$ on `FGModuleCat 𝔽`.
- `CategoryTheory.IsAnalyticProfinitePresheaf.subcategoryQuotient`,
  `CategoryTheory.analyticSubcategoryProfinitePresheafQuotient`:
  preservation of analyticity under `CategoryTheory.subcategoryProfinitePresheafQuotient` and the
  restricted quotient endofunctor on `(analyticProfinitePresheafProp 𝔽).FullSubcategory`.
- `CategoryTheory.constFiniteProfinitePresheaf`, `CategoryTheory.constBoolProfinitePresheaf`,
  `CategoryTheory.isAnalyticProfinitePresheaf_constFiniteProfinitePresheaf`,
  `CategoryTheory.isAnalyticProfinitePresheaf_constBoolProfinitePresheaf`,
  `CategoryTheory.booleanPowerProfinitePresheaf`,
  `CategoryTheory.projectiveGeneratorToBooleanPower`,
  `CategoryTheory.not_isAnalyticProfinitePresheaf_booleanPowerProfinitePresheaf`:
  `[Nontrivial]` positive and negative witnesses for analytic profinite presheaves and copresheaves.
-/

@[expose] public section

section ProfiniteSpaceLinearization

open CategoryTheory CompHausLike Limits Opposite

/- Universe variables `w` and `u` decouple the profinite space universe `w` from the coefficient
ring universe `u`. -/
universe w u

namespace CategoryTheory

variable (R : Type u) [Ring R]

/-- Continuous $R$-linearization $\mathrm{Map}_c(-, R) : \mathbf{Profinite}^{\mathrm{op}} \to
\mathrm{Mod}\text{-}R$ sending each profinite space $X$ to `LocallyConstant X R` and each
continuous map to precomposition. -/
def profiniteMapcModule : Profinite.{w}ᵒᵖ ⥤ ModuleCat.{max w u} R where
  obj X := ModuleCat.of R (LocallyConstant ↥(unop X) R)
  map f := ModuleCat.ofHom (LocallyConstant.comapₗ R f.unop.hom.hom)
  map_id _ := by ext φ x; rfl
  map_comp _ _ := by ext φ x; rfl

/-- Definitional unfolding of `profiniteMapcModule`. -/
lemma profiniteMapcModule_def :
    (profiniteMapcModule R : Profinite.{w}ᵒᵖ ⥤ ModuleCat.{max w u} R) =
      { obj := fun X ↦ ModuleCat.of R (LocallyConstant ↥(unop X) R)
        map := fun f ↦ ModuleCat.ofHom (LocallyConstant.comapₗ R f.unop.hom.hom)
        map_id := fun _ ↦ by ext φ x; rfl
        map_comp := fun _ _ ↦ by ext φ x; rfl } := rfl

/-- Object evaluation of `profiniteMapcModule R` at a profinite space `X`. -/
@[simp, grind =]
lemma profiniteMapcModule_obj (X : Profinite.{w}ᵒᵖ) :
    (profiniteMapcModule R).obj X = ModuleCat.of R (LocallyConstant ↥(unop X) R) := rfl

/-- Underlying type of `(profiniteMapcModule R).obj (op X)` is `LocallyConstant X R`. -/
lemma profiniteMapcModule_obj_coe (X : Profinite.{w}) :
    ↥((profiniteMapcModule R).obj (op X)) = LocallyConstant X R := rfl

/-- Morphism action of `profiniteMapcModule R` is linear precomposition on locally constant
functions. -/
@[simp, grind =]
lemma profiniteMapcModule_map {X Y : Profinite.{w}ᵒᵖ} (f : X ⟶ Y) :
    (profiniteMapcModule R).map f = ModuleCat.ofHom (LocallyConstant.comapₗ R f.unop.hom.hom) :=
  rfl

/-- Over a nontrivial ring $R$, `(profiniteMapcModule R).obj X` is `[Nontrivial]` whenever
`unop X` is nonempty. -/
instance instNontrivialProfiniteMapcModuleObj [Nontrivial R] (X : Profinite.{w}ᵒᵖ)
    [Nonempty ↥(unop X)] : Nontrivial ((profiniteMapcModule R).obj X) := by
  obtain ⟨x⟩ := ‹Nonempty ↥(unop X)›
  refine ⟨⟨(0 : LocallyConstant ↥(unop X) R), (1 : LocallyConstant ↥(unop X) R), fun h ↦ ?_⟩⟩
  have h' : (0 : LocallyConstant ↥(unop X) R) = 1 := h
  exact zero_ne_one (DFunLike.congr_fun h' x)

variable {R}

/-- If a morphism $g : X \to Y$ in `Profinite` is surjective, then precomposition on
`LocallyConstant · R` is injective. -/
theorem injective_profiniteMapcModule_map_of_surjective {X Y : Profinite.{w}} {g : X ⟶ Y}
    (hg : Function.Surjective g) :
    Function.Injective ((profiniteMapcModule R).map g.op) :=
  LocallyConstant.comap_injective g.hom.hom hg

/-- If $g : X \to Y$ in `Profinite` is surjective, then `(profiniteMapcModule R).map g.op` is a
monomorphism in `ModuleCat R`. -/
theorem mono_profiniteMapcModule_map_of_surjective {X Y : Profinite.{w}} {g : X ⟶ Y}
    (hg : Function.Surjective g) :
    Mono ((profiniteMapcModule R).map g.op) :=
  (ModuleCat.mono_iff_injective _).mpr
    (injective_profiniteMapcModule_map_of_surjective (R := R) hg)

/-- Every epimorphism $g : X \twoheadrightarrow Y$ in `Profinite` induces a monomorphism in
`ModuleCat R` under `profiniteMapcModule R`. -/
theorem mono_profiniteMapcModule_map_of_epi {X Y : Profinite.{w}} (g : X ⟶ Y) [Epi g] :
    Mono ((profiniteMapcModule R).map g.op) :=
  mono_profiniteMapcModule_map_of_surjective ((Profinite.epi_iff_surjective g).mp ‹Epi g›)

variable (R) in
/-- `profiniteMapcModule R` preserves monomorphisms from `Profiniteᵒᵖ` to `ModuleCat R`. -/
instance instPreservesMonomorphismsProfiniteMapcModule :
    (profiniteMapcModule R : Profinite.{w}ᵒᵖ ⥤ ModuleCat.{max w u} R).PreservesMonomorphisms where
  preserves {_ _} f _ := by
    have : Epi f.unop := unop_epi_of_mono f
    simpa using mono_profiniteMapcModule_map_of_epi (R := R) f.unop

/-- Over a nontrivial ring $R$, if `(profiniteMapcModule R).map g.op` is injective, then
$g : X \to Y$ is surjective, separated outside the compact closed range of $g$ by a clopen
characteristic function. -/
theorem surjective_of_injective_profiniteMapcModule_map [Nontrivial R] {X Y : Profinite.{w}}
    {g : X ⟶ Y} (hinj : Function.Injective ((profiniteMapcModule R).map g.op)) :
    Function.Surjective g := by
  intro y
  by_contra hy
  have hclosed : IsClosed (Set.range g) := (isCompact_range g.hom.hom.continuous).isClosed
  obtain ⟨U, hUclopen, hyU, hUsub⟩ := exists_isClopen_mem_of_isOpen hclosed.isOpen_compl hy
  let φ : (profiniteMapcModule R).obj (op Y) := LocallyConstant.charFn R hUclopen
  have hzero : (profiniteMapcModule R).map g.op φ = 0 := LocallyConstant.ext fun x ↦
    (LocallyConstant.charFn_eq_zero R (g x) hUclopen).mpr fun hgx ↦ hUsub hgx ⟨x, rfl⟩
  have hφ0 : LocallyConstant.charFn R hUclopen = 0 := hinj (hzero.trans (map_zero _).symm)
  have h1 : LocallyConstant.charFn R hUclopen y = (1 : R) :=
    (LocallyConstant.charFn_eq_one R y hUclopen).mpr hyU
  exact one_ne_zero (h1.symm.trans (DFunLike.congr_fun hφ0 y))

/-- Over a nontrivial ring $R$, `(profiniteMapcModule R).map g.op` is injective if and only if
$g : X \to Y$ is surjective. -/
theorem injective_profiniteMapcModule_map_iff_surjective [Nontrivial R] {X Y : Profinite.{w}}
    (g : X ⟶ Y) :
    Function.Injective ((profiniteMapcModule R).map g.op) ↔ Function.Surjective g :=
  ⟨surjective_of_injective_profiniteMapcModule_map,
    injective_profiniteMapcModule_map_of_surjective⟩

/-- Over a nontrivial ring $R$, `(profiniteMapcModule R).map g.op` is a monomorphism in
`ModuleCat R` if and only if $g : X \to Y$ is surjective. -/
theorem mono_profiniteMapcModule_map_iff_surjective [Nontrivial R] {X Y : Profinite.{w}}
    (g : X ⟶ Y) :
    Mono ((profiniteMapcModule R).map g.op) ↔ Function.Surjective g :=
  (ModuleCat.mono_iff_injective _).trans (injective_profiniteMapcModule_map_iff_surjective g)

/-- Over a nontrivial ring $R$, `(profiniteMapcModule R).map g.op` is a monomorphism in
`ModuleCat R` if and only if $g : X \to Y$ is an epimorphism in `Profinite`. -/
theorem mono_profiniteMapcModule_map_iff_epi [Nontrivial R] {X Y : Profinite.{w}} (g : X ⟶ Y) :
    Mono ((profiniteMapcModule R).map g.op) ↔ Epi g :=
  (mono_profiniteMapcModule_map_iff_surjective g).trans (Profinite.epi_iff_surjective g).symm

variable (R) in
/-- Active `[Nontrivial]` positive witness on `discreteFiniteProfinite Bool`: boolean negation is
surjective and induces a monomorphism under `profiniteMapcModule R`. -/
theorem mono_profiniteMapcModule_map_bool_not :
    Mono ((profiniteMapcModule R).map (discreteFiniteProfiniteHom (!· : Bool → Bool)).op) :=
  mono_profiniteMapcModule_map_of_surjective fun b ↦ ⟨!b, Bool.not_not b⟩

variable (R) in
/-- Active `[Nontrivial]` negative witness on `discreteFiniteProfinite Bool`: over any nontrivial
ring $R$, the constant-`true` endomorphism of `discreteFiniteProfinite Bool` does not induce a
monomorphism under `profiniteMapcModule R`. -/
theorem not_mono_profiniteMapcModule_map_bool_const_true [Nontrivial R] :
    ¬ Mono ((profiniteMapcModule R).map
      (discreteFiniteProfiniteHom (fun _ : Bool ↦ true)).op) := by
  rw [mono_profiniteMapcModule_map_iff_surjective]
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj (false : discreteFiniteProfinite Bool)
  rw [discreteFiniteProfiniteHom_apply] at hx
  exact Bool.noConfusion hx

end CategoryTheory

end ProfiniteSpaceLinearization

section ProfinitePresheafLinearization

open CategoryTheory CompHausLike Limits Opposite

/- Universe variables `w`, `u`, `v₁`, `u₁` decouple the profinite space universe `w`, coefficient
ring universe `u`, and index category universes `v₁`, `u₁`. -/
universe w u v₁ u₁

namespace CategoryTheory

variable (C : Type u₁) [Category.{v₁} C] (R : Type u) [Ring R]

/-- Covariant continuous $R$-linearization functor
$\mathrm{Fun}(\mathcal{C}, \mathbf{Profinite}^{\mathrm{op}}) \to
\mathrm{Fun}(\mathcal{C}, \mathrm{Mod}\text{-}R)$ given by postcomposition with
`CategoryTheory.profiniteMapcModule`. -/
def profiniteCoPresheafLinearization :
    (C ⥤ Profinite.{w}ᵒᵖ) ⥤ (C ⥤ ModuleCat.{max w u} R) where
  obj H := H ⋙ profiniteMapcModule R
  map η := Functor.whiskerRight η (profiniteMapcModule R)

/-- Definitional unfolding of `profiniteCoPresheafLinearization`. -/
lemma profiniteCoPresheafLinearization_def :
    (profiniteCoPresheafLinearization C R :
      (C ⥤ Profinite.{w}ᵒᵖ) ⥤ (C ⥤ ModuleCat.{max w u} R)) =
      { obj := fun H ↦ H ⋙ profiniteMapcModule R
        map := fun η ↦ Functor.whiskerRight η (profiniteMapcModule R) } := rfl

/-- Object action of `profiniteCoPresheafLinearization C R` on a profinite copresheaf `H`. -/
@[grind =]
lemma profiniteCoPresheafLinearization_obj (H : C ⥤ Profinite.{w}ᵒᵖ) :
    (profiniteCoPresheafLinearization C R).obj H = H ⋙ profiniteMapcModule R := rfl

/-- Pointwise object evaluation of `(profiniteCoPresheafLinearization C R).obj H`. -/
@[simp, grind =]
lemma profiniteCoPresheafLinearization_obj_obj (H : C ⥤ Profinite.{w}ᵒᵖ) (V : C) :
    ((profiniteCoPresheafLinearization C R).obj H).obj V =
      ModuleCat.of R (LocallyConstant ↥(unop (H.obj V)) R) := rfl

/-- Morphism evaluation of `(profiniteCoPresheafLinearization C R).obj H`. -/
@[simp, grind =]
lemma profiniteCoPresheafLinearization_obj_map (H : C ⥤ Profinite.{w}ᵒᵖ) {U V : C}
    (f : U ⟶ V) :
    ((profiniteCoPresheafLinearization C R).obj H).map f =
      ModuleCat.ofHom (LocallyConstant.comapₗ R (H.map f).unop.hom.hom) := rfl

/-- Componentwise evaluation of `(profiniteCoPresheafLinearization C R).map η`. -/
@[simp, grind =]
lemma profiniteCoPresheafLinearization_map_app {H₁ H₂ : C ⥤ Profinite.{w}ᵒᵖ} (η : H₁ ⟶ H₂)
    (V : C) :
    ((profiniteCoPresheafLinearization C R).map η).app V =
      ModuleCat.ofHom (LocallyConstant.comapₗ R (η.app V).unop.hom.hom) := rfl

/-- Contravariant continuous $R$-linearization functor
$\mathrm{Fun}(\mathcal{C}^{\mathrm{op}}, \mathbf{Profinite})^{\mathrm{op}} \to
\mathrm{Fun}(\mathcal{C}, \mathrm{Mod}\text{-}R)$ sending a profinite presheaf $G$ to
$V \mapsto \mathrm{Map}_c(G(V), R)$. -/
def profinitePresheafLinearization :
    (Cᵒᵖ ⥤ Profinite.{w})ᵒᵖ ⥤ (C ⥤ ModuleCat.{max w u} R) where
  obj G := (unop G).rightOp ⋙ profiniteMapcModule R
  map η := Functor.whiskerRight (NatTrans.rightOp η.unop) (profiniteMapcModule R)

/-- Definitional unfolding of `profinitePresheafLinearization`. -/
lemma profinitePresheafLinearization_def :
    (profinitePresheafLinearization C R :
      (Cᵒᵖ ⥤ Profinite.{w})ᵒᵖ ⥤ (C ⥤ ModuleCat.{max w u} R)) =
      { obj := fun G ↦ (unop G).rightOp ⋙ profiniteMapcModule R
        map := fun η ↦ Functor.whiskerRight (NatTrans.rightOp η.unop)
          (profiniteMapcModule R) } := rfl

/-- Object action of `profinitePresheafLinearization C R` on a profinite presheaf `G`. -/
@[grind =]
lemma profinitePresheafLinearization_obj (G : Cᵒᵖ ⥤ Profinite.{w}) :
    (profinitePresheafLinearization C R).obj (op G) = G.rightOp ⋙ profiniteMapcModule R := rfl

/-- Pointwise object evaluation of `(profinitePresheafLinearization C R).obj (op G)`. -/
@[simp, grind =]
lemma profinitePresheafLinearization_obj_obj (G : Cᵒᵖ ⥤ Profinite.{w}) (V : C) :
    ((profinitePresheafLinearization C R).obj (op G)).obj V =
      ModuleCat.of R (LocallyConstant (G.obj (op V)) R) := rfl

/-- Morphism evaluation of `(profinitePresheafLinearization C R).obj (op G)`. -/
@[simp, grind =]
lemma profinitePresheafLinearization_obj_map (G : Cᵒᵖ ⥤ Profinite.{w}) {U V : C}
    (f : U ⟶ V) :
    ((profinitePresheafLinearization C R).obj (op G)).map f =
      ModuleCat.ofHom (LocallyConstant.comapₗ R (G.map f.op).hom.hom) := rfl

/-- Componentwise evaluation of `(profinitePresheafLinearization C R).map η.op`. -/
@[simp, grind =]
lemma profinitePresheafLinearization_map_app {G₁ G₂ : Cᵒᵖ ⥤ Profinite.{w}} (η : G₁ ⟶ G₂)
    (V : C) :
    ((profinitePresheafLinearization C R).map η.op).app V =
      ModuleCat.ofHom (LocallyConstant.comapₗ R (η.app (op V)).hom.hom) := rfl

/-- Compatibility isomorphism identifying `profinitePresheafLinearization C R` with the composite
of `(Functor.leftOpRightOpEquiv C Profinite).functor` and `profiniteCoPresheafLinearization C R`. -/
def profinitePresheafLinearizationIso :
    (Functor.leftOpRightOpEquiv C Profinite.{w}).functor ⋙
      profiniteCoPresheafLinearization C R ≅
      profinitePresheafLinearization C R :=
  Iso.refl _

/-- Definitional unfolding of `profinitePresheafLinearizationIso`. -/
lemma profinitePresheafLinearizationIso_def :
    (profinitePresheafLinearizationIso C R :
      (Functor.leftOpRightOpEquiv C Profinite.{w}).functor ⋙
        profiniteCoPresheafLinearization C R ≅
        profinitePresheafLinearization C R) = Iso.refl _ := rfl

/-- Forward component of `profinitePresheafLinearizationIso C R` at `G`. -/
@[simp, grind =]
lemma profinitePresheafLinearizationIso_hom_app (G : (Cᵒᵖ ⥤ Profinite.{w})ᵒᵖ) :
    (profinitePresheafLinearizationIso C R).hom.app G = 𝟙 _ := rfl

/-- Inverse component of `profinitePresheafLinearizationIso C R` at `G`. -/
@[simp, grind =]
lemma profinitePresheafLinearizationIso_inv_app (G : (Cᵒᵖ ⥤ Profinite.{w})ᵒᵖ) :
    (profinitePresheafLinearizationIso C R).inv.app G = 𝟙 _ := rfl

variable {C R}

/-- If $\eta : G_1 \to G_2$ in `Cᵒᵖ ⥤ Profinite` has surjective components at every object, then
its continuous $R$-linearization `Map_c(η, R)` is a monomorphism in `C ⥤ ModuleCat R`. -/
theorem mono_profinitePresheafLinearization_map_of_surjective {G₁ G₂ : Cᵒᵖ ⥤ Profinite.{w}}
    {η : G₁ ⟶ G₂} (hη : ∀ V : C, Function.Surjective (η.app (op V))) :
    Mono ((profinitePresheafLinearization C R).map η.op) :=
  (NatTrans.mono_iff_mono_app _).mpr fun V ↦ mono_profiniteMapcModule_map_of_surjective (hη V)

/-- Every epimorphism $\eta : G_1 \twoheadrightarrow G_2$ in `Cᵒᵖ ⥤ Profinite` induces a
monomorphism under `profinitePresheafLinearization C R`. -/
theorem mono_profinitePresheafLinearization_map_of_epi {G₁ G₂ : Cᵒᵖ ⥤ Profinite.{w}}
    (η : G₁ ⟶ G₂) [Epi η] :
    Mono ((profinitePresheafLinearization C R).map η.op) :=
  mono_profinitePresheafLinearization_map_of_surjective fun V ↦
    (epi_profinitePresheaf_iff_forall_surjective η).mp ‹Epi η› (op V)

variable (C R) in
/-- `profinitePresheafLinearization C R` preserves monomorphisms from `(Cᵒᵖ ⥤ Profinite)ᵒᵖ` (i.e.,
sends epimorphisms in `Cᵒᵖ ⥤ Profinite` to monomorphisms in `C ⥤ ModuleCat R`). -/
instance instPreservesMonomorphismsProfinitePresheafLinearization :
    (profinitePresheafLinearization C R :
      (Cᵒᵖ ⥤ Profinite.{w})ᵒᵖ ⥤ (C ⥤ ModuleCat.{max w u} R)).PreservesMonomorphisms where
  preserves {_ _} f _ := by
    have : Epi f.unop := unop_epi_of_mono f
    simpa using mono_profinitePresheafLinearization_map_of_epi (C := C) (R := R) f.unop

/-- Over a nontrivial ring $R$, `(profinitePresheafLinearization C R).map η.op` is a monomorphism
if and only if `η.app (op V)` is surjective for every `V : C`. -/
theorem mono_profinitePresheafLinearization_map_iff_forall_surjective [Nontrivial R]
    {G₁ G₂ : Cᵒᵖ ⥤ Profinite.{w}} (η : G₁ ⟶ G₂) :
    Mono ((profinitePresheafLinearization C R).map η.op) ↔
      ∀ V : C, Function.Surjective (η.app (op V)) :=
  (NatTrans.mono_iff_mono_app _).trans <|
    forall_congr' fun V ↦ mono_profiniteMapcModule_map_iff_surjective (η.app (op V))

/-- Over a nontrivial ring $R$, `(profinitePresheafLinearization C R).map η.op` is a monomorphism
if and only if $\eta$ is an epimorphism in `Cᵒᵖ ⥤ Profinite`. -/
theorem mono_profinitePresheafLinearization_map_iff_epi [Nontrivial R]
    {G₁ G₂ : Cᵒᵖ ⥤ Profinite.{w}} (η : G₁ ⟶ G₂) :
    Mono ((profinitePresheafLinearization C R).map η.op) ↔ Epi η := by
  rw [mono_profinitePresheafLinearization_map_iff_forall_surjective,
    epi_profinitePresheaf_iff_forall_surjective]
  exact ⟨fun h X ↦ h (unop X), fun h V ↦ h (op V)⟩

private lemma mono_copresheaf_iff_epi_leftOp {H₁ H₂ : C ⥤ Profinite.{w}ᵒᵖ} (η : H₁ ⟶ H₂) :
    Mono η ↔ Epi (NatTrans.leftOp η) := by
  have h1 : Mono ((Functor.leftOpRightOpEquiv C Profinite.{w}).inverse.map η) ↔ Mono η :=
    Functor.mono_map_iff_mono _ _
  change Mono (NatTrans.leftOp η).op ↔ Mono η at h1
  exact h1.symm.trans ⟨fun _ ↦ unop_epi_of_mono (NatTrans.leftOp η).op, fun _ ↦ inferInstance⟩

/-- Every monomorphism $\eta : H_1 \hookrightarrow H_2$ in `C ⥤ Profiniteᵒᵖ` induces a monomorphism
under `profiniteCoPresheafLinearization C R`. -/
theorem mono_profiniteCoPresheafLinearization_map_of_mono {H₁ H₂ : C ⥤ Profinite.{w}ᵒᵖ}
    (η : H₁ ⟶ H₂) [Mono η] :
    Mono ((profiniteCoPresheafLinearization C R).map η) := by
  have : Epi (NatTrans.leftOp η) := (mono_copresheaf_iff_epi_leftOp η).mp ‹Mono η›
  exact mono_profinitePresheafLinearization_map_of_epi (C := C) (R := R) (NatTrans.leftOp η)

variable (C R) in
/-- `profiniteCoPresheafLinearization C R` preserves monomorphisms from `C ⥤ Profiniteᵒᵖ` to
`C ⥤ ModuleCat R`. -/
instance instPreservesMonomorphismsProfiniteCoPresheafLinearization :
    (profiniteCoPresheafLinearization C R :
      (C ⥤ Profinite.{w}ᵒᵖ) ⥤ (C ⥤ ModuleCat.{max w u} R)).PreservesMonomorphisms where
  preserves η _ := mono_profiniteCoPresheafLinearization_map_of_mono η

/-- Over a nontrivial ring $R$, `(profiniteCoPresheafLinearization C R).map η` is a monomorphism in
`C ⥤ ModuleCat R` if and only if $\eta$ is a monomorphism in `C ⥤ Profiniteᵒᵖ`. -/
theorem mono_profiniteCoPresheafLinearization_map_iff_mono [Nontrivial R]
    {H₁ H₂ : C ⥤ Profinite.{w}ᵒᵖ} (η : H₁ ⟶ H₂) :
    Mono ((profiniteCoPresheafLinearization C R).map η) ↔ Mono η := by
  change Mono ((profinitePresheafLinearization C R).map (NatTrans.leftOp η).op) ↔ Mono η
  rw [mono_profinitePresheafLinearization_map_iff_epi, mono_copresheaf_iff_epi_leftOp]

end CategoryTheory

end ProfinitePresheafLinearization

section AnalyticProfinitePresheaf

open CategoryTheory Limits Opposite

/- Universe `w` parameterizes profinite section spaces and `u` parameterizes the ground field `𝔽`.
Keeping `universe w u` preserves `.{w, u}` parameter order on `analyticProfinitePresheafProp`. -/
universe w u

namespace CategoryTheory

variable (𝔽 : Type u) [Field 𝔽]

/-- A profinite presheaf
$G : (\mathrm{FGModuleCat}\,\mathbb{F})^{\mathrm{op}} \to \mathbf{Profinite}$
is analytic ($G \in \mathcal{G}_\omega^{\mathrm{op}}(\mathbb{F})$) if its continuous
$\mathbb{F}$-linearization $\mathrm{Map}_c(G, \mathbb{F})$ is an analytic functor. -/
def IsAnalyticProfinitePresheaf (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) : Prop :=
  IsAnalyticFunctor ((profinitePresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).obj (op G))

/-- Definitional unfolding of `IsAnalyticProfinitePresheaf`. -/
lemma isAnalyticProfinitePresheaf_def (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    IsAnalyticProfinitePresheaf 𝔽 G =
      IsAnalyticFunctor ((profinitePresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).obj (op G)) :=
  rfl

/-- Equivalence unfolding `IsAnalyticProfinitePresheaf 𝔽 G`. -/
@[simp, grind =]
lemma isAnalyticProfinitePresheaf_iff (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    IsAnalyticProfinitePresheaf 𝔽 G ↔
      IsAnalyticFunctor ((profinitePresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).obj (op G)) :=
  Iff.rfl

variable {𝔽} in
/-- Analytic profinite presheaves are closed under epimorphisms (quotients) in
`(FGModuleCat 𝔽)ᵒᵖ ⥤ Profinite`. -/
theorem IsAnalyticProfinitePresheaf.of_epi {G₁ G₂ : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (q : G₁ ⟶ G₂) [Epi q] (hG₁ : IsAnalyticProfinitePresheaf 𝔽 G₁) :
    IsAnalyticProfinitePresheaf 𝔽 G₂ := by
  rw [isAnalyticProfinitePresheaf_iff] at hG₁ ⊢
  have : Mono ((profinitePresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).map q.op) :=
    mono_profinitePresheafLinearization_map_of_epi q
  exact hG₁.of_mono ((profinitePresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).map q.op)

variable {𝔽} in
/-- Analytic profinite presheaves are closed under natural isomorphisms. -/
lemma IsAnalyticProfinitePresheaf.of_iso {G₁ G₂ : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (e : G₁ ≅ G₂) (hG₁ : IsAnalyticProfinitePresheaf 𝔽 G₁) :
    IsAnalyticProfinitePresheaf 𝔽 G₂ :=
  hG₁.of_epi e.hom

variable {𝔽} in
/-- Natural isomorphisms preserve and reflect `IsAnalyticProfinitePresheaf`. -/
lemma isAnalyticProfinitePresheaf_iff_of_iso {G₁ G₂ : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (e : G₁ ≅ G₂) :
    IsAnalyticProfinitePresheaf 𝔽 G₁ ↔ IsAnalyticProfinitePresheaf 𝔽 G₂ :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Object property $\mathcal{G}_\omega^{\mathrm{op}}(\mathbb{F})$ of analytic profinite
presheaves on `FGModuleCat 𝔽`. -/
def analyticProfinitePresheafProp : ObjectProperty ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :=
  IsAnalyticProfinitePresheaf 𝔽

/-- Definitional unfolding of `analyticProfinitePresheafProp`. -/
lemma analyticProfinitePresheafProp_def :
    (analyticProfinitePresheafProp.{w, u} 𝔽 :
      ObjectProperty ((FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w})) =
      IsAnalyticProfinitePresheaf 𝔽 := rfl

/-- Membership equivalence for `analyticProfinitePresheafProp 𝔽`. -/
@[simp, grind =]
lemma analyticProfinitePresheafProp_iff (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    analyticProfinitePresheafProp 𝔽 G ↔ IsAnalyticProfinitePresheaf 𝔽 G := Iff.rfl

/-- `analyticProfinitePresheafProp 𝔽` is closed under natural isomorphisms. -/
instance instIsClosedUnderIsomorphismsAnalyticProfinitePresheafProp :
    (analyticProfinitePresheafProp.{w, u} 𝔽).IsClosedUnderIsomorphisms where
  of_iso e h := h.of_iso e

/-- Covariant counterpart:
$H : \mathrm{FGModuleCat}\,\mathbb{F} \to \mathbf{Profinite}^{\mathrm{op}}$ is analytic
($H \in \mathcal{G}_\omega(\mathbb{F})$) if its continuous $\mathbb{F}$-linearization is
analytic. -/
def IsAnalyticProfiniteCoPresheaf (H : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) : Prop :=
  IsAnalyticFunctor ((profiniteCoPresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).obj H)

/-- Definitional unfolding of `IsAnalyticProfiniteCoPresheaf`. -/
lemma isAnalyticProfiniteCoPresheaf_def (H : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) :
    IsAnalyticProfiniteCoPresheaf 𝔽 H =
      IsAnalyticFunctor ((profiniteCoPresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).obj H) := rfl

/-- Equivalence unfolding `IsAnalyticProfiniteCoPresheaf 𝔽 H`. -/
@[simp, grind =]
lemma isAnalyticProfiniteCoPresheaf_iff (H : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) :
    IsAnalyticProfiniteCoPresheaf 𝔽 H ↔
      IsAnalyticFunctor ((profiniteCoPresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).obj H) :=
  Iff.rfl

/-- `G.rightOp` is an analytic profinite copresheaf if and only if `G` is an analytic profinite
presheaf. -/
@[grind =]
lemma isAnalyticProfiniteCoPresheaf_rightOp_iff (G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}) :
    IsAnalyticProfiniteCoPresheaf 𝔽 G.rightOp ↔ IsAnalyticProfinitePresheaf 𝔽 G := Iff.rfl

/-- `H.leftOp` is an analytic profinite presheaf if and only if `H` is an analytic profinite
copresheaf. -/
@[grind =]
lemma isAnalyticProfinitePresheaf_leftOp_iff (H : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) :
    IsAnalyticProfinitePresheaf 𝔽 H.leftOp ↔ IsAnalyticProfiniteCoPresheaf 𝔽 H := Iff.rfl

variable {𝔽} in
/-- Analytic profinite copresheaves are closed under monomorphisms in
`FGModuleCat 𝔽 ⥤ Profiniteᵒᵖ`. -/
theorem IsAnalyticProfiniteCoPresheaf.of_mono {H₁ H₂ : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ}
    (i : H₁ ⟶ H₂) [Mono i] (hH₂ : IsAnalyticProfiniteCoPresheaf 𝔽 H₂) :
    IsAnalyticProfiniteCoPresheaf 𝔽 H₁ := by
  rw [isAnalyticProfiniteCoPresheaf_iff] at hH₂ ⊢
  have : Mono ((profiniteCoPresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).map i) :=
    mono_profiniteCoPresheafLinearization_map_of_mono i
  exact hH₂.of_mono ((profiniteCoPresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).map i)

variable {𝔽} in
/-- Analytic profinite copresheaves are closed under natural isomorphisms. -/
lemma IsAnalyticProfiniteCoPresheaf.of_iso {H₁ H₂ : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ}
    (e : H₁ ≅ H₂) (hH₁ : IsAnalyticProfiniteCoPresheaf 𝔽 H₁) :
    IsAnalyticProfiniteCoPresheaf 𝔽 H₂ :=
  hH₁.of_mono e.inv

variable {𝔽} in
/-- Natural isomorphisms preserve and reflect `IsAnalyticProfiniteCoPresheaf`. -/
lemma isAnalyticProfiniteCoPresheaf_iff_of_iso {H₁ H₂ : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ}
    (e : H₁ ≅ H₂) :
    IsAnalyticProfiniteCoPresheaf 𝔽 H₁ ↔ IsAnalyticProfiniteCoPresheaf 𝔽 H₂ :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Object property $\mathcal{G}_\omega(\mathbb{F})$ of analytic profinite copresheaves on
`FGModuleCat 𝔽`. -/
def analyticProfiniteCoPresheafProp : ObjectProperty (FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) :=
  IsAnalyticProfiniteCoPresheaf 𝔽

/-- Definitional unfolding of `analyticProfiniteCoPresheafProp`. -/
lemma analyticProfiniteCoPresheafProp_def :
    (analyticProfiniteCoPresheafProp.{w, u} 𝔽 :
      ObjectProperty (FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ)) =
      IsAnalyticProfiniteCoPresheaf 𝔽 := rfl

/-- Membership equivalence for `analyticProfiniteCoPresheafProp 𝔽`. -/
@[simp, grind =]
lemma analyticProfiniteCoPresheafProp_iff (H : FGModuleCat.{u} 𝔽 ⥤ Profinite.{w}ᵒᵖ) :
    analyticProfiniteCoPresheafProp 𝔽 H ↔ IsAnalyticProfiniteCoPresheaf 𝔽 H := Iff.rfl

/-- `analyticProfiniteCoPresheafProp 𝔽` is closed under natural isomorphisms. -/
instance instIsClosedUnderIsomorphismsAnalyticProfiniteCoPresheafProp :
    (analyticProfiniteCoPresheafProp.{w, u} 𝔽).IsClosedUnderIsomorphisms where
  of_iso e h := h.of_iso e

end CategoryTheory

end AnalyticProfinitePresheaf

section AnalyticSubcategoryProfiniteQuotient

open CategoryTheory Opposite

universe w u

namespace CategoryTheory

variable (𝔽 : Type u) [Field 𝔽]

variable {𝔽} in
/-- For any object property $\mathcal{D}$ on `FGModuleCat 𝔽`, the quotient functor
`subcategoryProfinitePresheafQuotient D` preserves analytic profinite presheaves. -/
theorem IsAnalyticProfinitePresheaf.subcategoryQuotient
    (D : ObjectProperty (FGModuleCat.{u} 𝔽))
    {G : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w}}
    (hG : IsAnalyticProfinitePresheaf 𝔽 G) :
    IsAnalyticProfinitePresheaf 𝔽
      ((subcategoryProfinitePresheafQuotient D).obj G) :=
  let πG := (toSubcategoryProfinitePresheafQuotient D).app G
  have : Epi πG := epi_toSubcategoryProfinitePresheafQuotient_app D G
  hG.of_epi πG

/-- Restriction of `subcategoryProfinitePresheafQuotient D` to the full subcategory
$\mathcal{G}_\omega^{\mathrm{op}}(\mathbb{F})$ of analytic profinite presheaves. -/
def analyticSubcategoryProfinitePresheafQuotient
    (D : ObjectProperty (FGModuleCat.{u} 𝔽)) :
    (analyticProfinitePresheafProp.{w, u} 𝔽).FullSubcategory ⥤
      (analyticProfinitePresheafProp.{w, u} 𝔽).FullSubcategory :=
  ObjectProperty.lift _ ((analyticProfinitePresheafProp.{w, u} 𝔽).ι ⋙
    subcategoryProfinitePresheafQuotient D)
    fun G ↦ G.property.subcategoryQuotient D

/-- Definitional unfolding of `analyticSubcategoryProfinitePresheafQuotient`. -/
lemma analyticSubcategoryProfinitePresheafQuotient_def (D : ObjectProperty (FGModuleCat.{u} 𝔽)) :
    analyticSubcategoryProfinitePresheafQuotient.{w, u} 𝔽 D =
      ObjectProperty.lift _ ((analyticProfinitePresheafProp.{w, u} 𝔽).ι ⋙
        subcategoryProfinitePresheafQuotient D)
        fun G ↦ G.property.subcategoryQuotient D := rfl

/-- Underlying profinite presheaf of
`(analyticSubcategoryProfinitePresheafQuotient 𝔽 D).obj G`. -/
@[simp, grind =]
lemma analyticSubcategoryProfinitePresheafQuotient_obj_obj
    (D : ObjectProperty (FGModuleCat.{u} 𝔽))
    (G : (analyticProfinitePresheafProp.{w, u} 𝔽).FullSubcategory) :
    ((analyticSubcategoryProfinitePresheafQuotient.{w, u} 𝔽 D).obj G).obj =
      (subcategoryProfinitePresheafQuotient D).obj G.obj := rfl

/-- Underlying natural transformation of
`(analyticSubcategoryProfinitePresheafQuotient 𝔽 D).map η`. -/
@[simp, grind =]
lemma analyticSubcategoryProfinitePresheafQuotient_map_hom
    (D : ObjectProperty (FGModuleCat.{u} 𝔽))
    {G₁ G₂ : (analyticProfinitePresheafProp.{w, u} 𝔽).FullSubcategory} (η : G₁ ⟶ G₂) :
    ((analyticSubcategoryProfinitePresheafQuotient.{w, u} 𝔽 D).map η).hom =
      (subcategoryProfinitePresheafQuotient D).map η.hom := rfl

/-- Natural isomorphism intertwining `analyticSubcategoryProfinitePresheafQuotient 𝔽 D` with
`subcategoryProfinitePresheafQuotient D` along `(analyticProfinitePresheafProp 𝔽).ι`. -/
def analyticSubcategoryProfinitePresheafQuotientLiftIso
    (D : ObjectProperty (FGModuleCat.{u} 𝔽)) :
    analyticSubcategoryProfinitePresheafQuotient.{w, u} 𝔽 D ⋙
      (analyticProfinitePresheafProp.{w, u} 𝔽).ι ≅
      (analyticProfinitePresheafProp.{w, u} 𝔽).ι ⋙
        subcategoryProfinitePresheafQuotient D :=
  ObjectProperty.liftCompιIso (analyticProfinitePresheafProp.{w, u} 𝔽)
    ((analyticProfinitePresheafProp.{w, u} 𝔽).ι ⋙ subcategoryProfinitePresheafQuotient D)
    fun G ↦ G.property.subcategoryQuotient D

/-- Definitional unfolding of `analyticSubcategoryProfinitePresheafQuotientLiftIso`. -/
lemma analyticSubcategoryProfinitePresheafQuotientLiftIso_def
    (D : ObjectProperty (FGModuleCat.{u} 𝔽)) :
    analyticSubcategoryProfinitePresheafQuotientLiftIso.{w, u} 𝔽 D =
      ObjectProperty.liftCompιIso (analyticProfinitePresheafProp.{w, u} 𝔽)
        ((analyticProfinitePresheafProp.{w, u} 𝔽).ι ⋙ subcategoryProfinitePresheafQuotient D)
        fun G ↦ G.property.subcategoryQuotient D := rfl

/-- Forward component of `analyticSubcategoryProfinitePresheafQuotientLiftIso 𝔽 D` at `G`. -/
@[simp, grind =]
lemma analyticSubcategoryProfinitePresheafQuotientLiftIso_hom_app
    (D : ObjectProperty (FGModuleCat.{u} 𝔽))
    (G : (analyticProfinitePresheafProp.{w, u} 𝔽).FullSubcategory) :
    (analyticSubcategoryProfinitePresheafQuotientLiftIso.{w, u} 𝔽 D).hom.app G = 𝟙 _ := rfl

/-- Inverse component of `analyticSubcategoryProfinitePresheafQuotientLiftIso 𝔽 D` at `G`. -/
@[simp, grind =]
lemma analyticSubcategoryProfinitePresheafQuotientLiftIso_inv_app
    (D : ObjectProperty (FGModuleCat.{u} 𝔽))
    (G : (analyticProfinitePresheafProp.{w, u} 𝔽).FullSubcategory) :
    (analyticSubcategoryProfinitePresheafQuotientLiftIso.{w, u} 𝔽 D).inv.app G = 𝟙 _ := rfl

end CategoryTheory

end AnalyticSubcategoryProfiniteQuotient

section ConstantFiniteProfiniteWitness

open CategoryTheory Opposite

universe w u

namespace CategoryTheory

variable (𝔽 : Type u) [Field 𝔽]

/-- Constant profinite presheaf $G_{\mathrm{const}, B} : V \mapsto B_{\mathrm{disc}}$ on
`FGModuleCat 𝔽` associated to any finite type $B$. -/
def constFiniteProfinitePresheaf (B : Type w) [Finite B] :
    (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{w} :=
  (Functor.const (FGModuleCat.{u} 𝔽)ᵒᵖ).obj (discreteFiniteProfinite B)

/-- Definitional unfolding of `constFiniteProfinitePresheaf`. -/
lemma constFiniteProfinitePresheaf_def (B : Type w) [Finite B] :
    constFiniteProfinitePresheaf 𝔽 B =
      (Functor.const (FGModuleCat.{u} 𝔽)ᵒᵖ).obj (discreteFiniteProfinite B) := rfl

/-- Object evaluation of `constFiniteProfinitePresheaf 𝔽 B`. -/
@[simp, grind =]
lemma constFiniteProfinitePresheaf_obj (B : Type w) [Finite B] (V : (FGModuleCat.{u} 𝔽)ᵒᵖ) :
    (constFiniteProfinitePresheaf 𝔽 B).obj V = discreteFiniteProfinite B := rfl

/-- Morphism evaluation of `constFiniteProfinitePresheaf 𝔽 B` is the identity on
`discreteFiniteProfinite B`. -/
@[simp, grind =]
lemma constFiniteProfinitePresheaf_map (B : Type w) [Finite B]
    {U V : (FGModuleCat.{u} 𝔽)ᵒᵖ} (f : U ⟶ V) :
    (constFiniteProfinitePresheaf 𝔽 B).map f = 𝟙 (discreteFiniteProfinite B) := rfl

/-- When $B$ is `[Nontrivial]`, every section space of `constFiniteProfinitePresheaf 𝔽 B` is
`[Nontrivial]`. -/
scoped instance instNontrivialConstFiniteProfinitePresheafObj (B : Type w) [Finite B] [Nontrivial B]
    (V : (FGModuleCat.{u} 𝔽)ᵒᵖ) :
    Nontrivial ((constFiniteProfinitePresheaf 𝔽 B).obj V) :=
  inferInstanceAs (Nontrivial (discreteFiniteProfinite B))

/-- For any finite type $B$, the continuous $\mathbb{F}$-linearization of
`constFiniteProfinitePresheaf 𝔽 B` has finite length. -/
theorem isFiniteLengthFunctor_linearization_constFiniteProfinitePresheaf
    (B : Type w) [Finite B] :
    IsFiniteLengthFunctor
      ((profinitePresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).obj
        (op (constFiniteProfinitePresheaf 𝔽 B))) := by
  let F := (profinitePresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).obj
    (op (constFiniteProfinitePresheaf 𝔽 B))
  let V₀ : FGModuleCat.{u} 𝔽 := FGModuleCat.of 𝔽 (ULift.{u} PUnit)
  have hmap_id : ∀ {A C : FGModuleCat.{u} 𝔽} (g : A ⟶ C) (φ : F.obj A),
      (F.map g φ : LocallyConstant (discreteFiniteProfinite B) 𝔽) = φ :=
    fun _ φ ↦ LocallyConstant.ext fun _ ↦ rfl
  have hconst : ∀ (S : SubmoduleFunctor F) (U : FGModuleCat.{u} 𝔽),
      (S.obj U : Submodule 𝔽 (LocallyConstant (discreteFiniteProfinite B) 𝔽)) =
        S.obj V₀ := by
    intro S U
    refine le_antisymm (fun φ hφ ↦ ?_) (fun φ hφ ↦ ?_)
    · have hm := S.map_mem (0 : U ⟶ V₀) hφ
      rwa [hmap_id (0 : U ⟶ V₀) φ] at hm
    · have hm := S.map_mem (0 : V₀ ⟶ U) hφ
      rwa [hmap_id (0 : V₀ ⟶ U) φ] at hm
  let emb : SubmoduleFunctor F ↪o Submodule 𝔽 (F.obj V₀) :=
    OrderEmbedding.ofMapLEIff (fun S ↦ S.obj V₀) fun S T ↦
      ⟨fun h ↦ SubmoduleFunctor.le_iff.mpr fun U ↦ by
          rw [hconst S U, hconst T U]; exact h,
        fun h ↦ SubmoduleFunctor.le_iff.mp h V₀⟩
  let eqv : LocallyConstant (discreteFiniteProfinite B) 𝔽 ≃ₗ[𝔽]
      (discreteFiniteProfinite B → 𝔽) :=
    { toFun := fun φ b ↦ φ b
      invFun := fun f ↦ ⟨f, IsLocallyConstant.of_discrete f⟩
      left_inv := fun _ ↦ LocallyConstant.ext fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have : Module.Finite 𝔽 (F.obj V₀) :=
    Module.Finite.equiv (eqv.symm : (discreteFiniteProfinite B → 𝔽) ≃ₗ[𝔽] F.obj V₀)
  have : IsArtinian 𝔽 (F.obj V₀) := inferInstance
  have : IsNoetherian 𝔽 (F.obj V₀) := inferInstance
  exact ⟨emb.wellFoundedLT, emb.wellFoundedGT⟩

/-- For any finite type $B$, the constant profinite presheaf
`constFiniteProfinitePresheaf 𝔽 B` is analytic over $\mathbb{F}$. -/
theorem isAnalyticProfinitePresheaf_constFiniteProfinitePresheaf (B : Type w) [Finite B] :
    IsAnalyticProfinitePresheaf 𝔽 (constFiniteProfinitePresheaf 𝔽 B) :=
  (isFiniteLengthFunctor_linearization_constFiniteProfinitePresheaf 𝔽 B).isAnalyticFunctor

/-- For any finite type $B$, the covariant constant profinite copresheaf
`(constFiniteProfinitePresheaf 𝔽 B).rightOp` is analytic over $\mathbb{F}$. -/
theorem isAnalyticProfiniteCoPresheaf_constFiniteProfinitePresheaf_rightOp
    (B : Type w) [Finite B] :
    IsAnalyticProfiniteCoPresheaf 𝔽 (constFiniteProfinitePresheaf 𝔽 B).rightOp :=
  (isAnalyticProfiniteCoPresheaf_rightOp_iff 𝔽 (constFiniteProfinitePresheaf 𝔽 B)).mpr
    (isAnalyticProfinitePresheaf_constFiniteProfinitePresheaf 𝔽 B)

/-- Constant profinite presheaf on `FGModuleCat 𝔽` taking the nontrivial two-point value
`discreteFiniteProfinite (ULift Bool)`. -/
def constBoolProfinitePresheaf : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{u} :=
  constFiniteProfinitePresheaf 𝔽 (ULift.{u} Bool)

/-- Definitional unfolding of `constBoolProfinitePresheaf`. -/
lemma constBoolProfinitePresheaf_def :
    constBoolProfinitePresheaf 𝔽 =
      constFiniteProfinitePresheaf 𝔽 (ULift.{u} Bool) := rfl

/-- Object evaluation of `constBoolProfinitePresheaf 𝔽`. -/
@[simp, grind =]
lemma constBoolProfinitePresheaf_obj (V : (FGModuleCat.{u} 𝔽)ᵒᵖ) :
    (constBoolProfinitePresheaf 𝔽).obj V = discreteFiniteProfinite (ULift.{u} Bool) := rfl

/-- Morphism evaluation of `constBoolProfinitePresheaf 𝔽`. -/
@[simp, grind =]
lemma constBoolProfinitePresheaf_map {U V : (FGModuleCat.{u} 𝔽)ᵒᵖ} (f : U ⟶ V) :
    (constBoolProfinitePresheaf 𝔽).map f = 𝟙 (discreteFiniteProfinite (ULift.{u} Bool)) := rfl

/-- `[Nontrivial]` instance on sections of `constBoolProfinitePresheaf 𝔽`. -/
scoped instance instNontrivialConstBoolProfinitePresheafObj (V : (FGModuleCat.{u} 𝔽)ᵒᵖ) :
    Nontrivial ((constBoolProfinitePresheaf 𝔽).obj V) :=
  instNontrivialConstFiniteProfinitePresheafObj 𝔽 (ULift.{u} Bool) V

/-- Positive `[Nontrivial]` witness for `IsAnalyticProfinitePresheaf`: the constant two-point
profinite presheaf is analytic over any field $\mathbb{F}$. -/
theorem isAnalyticProfinitePresheaf_constBoolProfinitePresheaf :
    IsAnalyticProfinitePresheaf 𝔽 (constBoolProfinitePresheaf 𝔽) :=
  isAnalyticProfinitePresheaf_constFiniteProfinitePresheaf 𝔽 (ULift.{u} Bool)

/-- `[Nontrivial]` instance on underlying profinite carriers of
`(constBoolProfinitePresheaf 𝔽).rightOp`. -/
scoped instance instNontrivialConstBoolProfiniteCoPresheafObj (V : FGModuleCat.{u} 𝔽) :
    Nontrivial ↥(unop (((constBoolProfinitePresheaf 𝔽).rightOp).obj V)) :=
  instNontrivialConstBoolProfinitePresheafObj 𝔽 (op V)

/-- Positive `[Nontrivial]` witness for `IsAnalyticProfiniteCoPresheaf`: the covariant two-point
constant profinite copresheaf `(constBoolProfinitePresheaf 𝔽).rightOp` is analytic over any field
$\mathbb{F}$. -/
theorem isAnalyticProfiniteCoPresheaf_constBoolProfinitePresheaf_rightOp :
    IsAnalyticProfiniteCoPresheaf 𝔽 (constBoolProfinitePresheaf 𝔽).rightOp :=
  isAnalyticProfiniteCoPresheaf_constFiniteProfinitePresheaf_rightOp 𝔽 (ULift.{u} Bool)

end CategoryTheory

end ConstantFiniteProfiniteWitness

section BooleanPowerProfiniteWitness

open CategoryTheory CompHausLike Opposite
open scoped BigOperators

universe u

namespace CategoryTheory

variable (𝔽 : Type u) [Field 𝔽]

/-- Contravariant Boolean power profinite presheaf $V \mapsto \{0, 1\}^V$ on `FGModuleCat 𝔽`. -/
def booleanPowerProfinitePresheaf : (FGModuleCat.{u} 𝔽)ᵒᵖ ⥤ Profinite.{u} where
  obj V := Profinite.of (↥(unop V) → discreteFiniteProfinite Bool)
  map {V₁ V₂} f := CompHausLike.ofHom _
    { toFun := fun (s : ↥(unop V₁) → discreteFiniteProfinite Bool) u ↦ s (f.unop.hom.hom u)
      continuous_toFun := continuous_pi fun u ↦ continuous_apply (f.unop.hom.hom u) }
  map_id _ := by ext _; rfl
  map_comp _ _ := by ext _; rfl

/-- Definitional unfolding of `booleanPowerProfinitePresheaf`. -/
lemma booleanPowerProfinitePresheaf_def :
    booleanPowerProfinitePresheaf 𝔽 =
      { obj := fun V ↦ Profinite.of (↥(unop V) → discreteFiniteProfinite Bool)
        map := (booleanPowerProfinitePresheaf 𝔽).map
        map_id := (booleanPowerProfinitePresheaf 𝔽).map_id
        map_comp := (booleanPowerProfinitePresheaf 𝔽).map_comp } := rfl

/-- Underlying type of `(booleanPowerProfinitePresheaf 𝔽).obj (op V)`. -/
lemma booleanPowerProfinitePresheaf_obj_coe (V : FGModuleCat.{u} 𝔽) :
    ((booleanPowerProfinitePresheaf 𝔽).obj (op V) : Type u) =
      (V → discreteFiniteProfinite Bool) := rfl

/-- Restriction of a section of `booleanPowerProfinitePresheaf 𝔽` along a linear map `f`. -/
@[simp, grind =]
lemma booleanPowerProfinitePresheaf_map_apply {U V : FGModuleCat.{u} 𝔽} (f : U ⟶ V)
    (s : (booleanPowerProfinitePresheaf 𝔽).obj (op V)) (u : U) :
    ((booleanPowerProfinitePresheaf 𝔽).map f.op s : U → discreteFiniteProfinite Bool) u =
      (s : V → discreteFiniteProfinite Bool) (f.hom.hom u) := rfl

/-- `[Nontrivial]` instance on sections of `booleanPowerProfinitePresheaf 𝔽`. -/
scoped instance instNontrivialBooleanPowerProfinitePresheafObj (V : (FGModuleCat.{u} 𝔽)ᵒᵖ) :
    Nontrivial ((booleanPowerProfinitePresheaf 𝔽).obj V) :=
  ⟨⟨(fun _ ↦ false : ↥(unop V) → discreteFiniteProfinite Bool),
    (fun _ ↦ true : ↥(unop V) → discreteFiniteProfinite Bool),
    fun h ↦ Bool.false_ne_true (congrFun h 0)⟩⟩

/-- Coordinate evaluation cylinder $\{s \in \{0, 1\}^V \mid s(v) = \mathrm{true}\}$ is clopen in
`(booleanPowerProfinitePresheaf 𝔽).obj (op V)`. -/
lemma isClopen_booleanPowerEvalTrue {V : FGModuleCat.{u} 𝔽} (v : V) :
    IsClopen {s : (booleanPowerProfinitePresheaf 𝔽).obj (op V) |
      (s : V → discreteFiniteProfinite Bool) v = true} :=
  (isClopen_discrete ({true} : Set (discreteFiniteProfinite Bool))).preimage (continuous_apply v)

/-- Canonical monomorphism embedding `projectiveGeneratorFunctor 𝔽` into the continuous
$\mathbb{F}$-linearization of `booleanPowerProfinitePresheaf 𝔽` via coordinate indicators. -/
noncomputable def projectiveGeneratorToBooleanPower :
    projectiveGeneratorFunctor 𝔽 ⟶
      (profinitePresheafLinearization (FGModuleCat.{u} 𝔽) 𝔽).obj
        (op (booleanPowerProfinitePresheaf 𝔽)) where
  app V := ModuleCat.ofHom <|
    Finsupp.lsum 𝔽 fun v : V ↦
      LinearMap.toSpanSingleton 𝔽
        (LocallyConstant ((booleanPowerProfinitePresheaf 𝔽).obj (op V)) 𝔽)
        (LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 v))
  naturality {U V} f :=
    ModuleCat.hom_ext <| Finsupp.lhom_ext' fun u ↦ LinearMap.ext_ring <|
      LocallyConstant.ext fun s ↦ by
        change ((Finsupp.lsum 𝔽 fun v : V ↦
            LinearMap.toSpanSingleton 𝔽 _
              (LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 v)))
          (Finsupp.lmapDomain 𝔽 𝔽 f.hom.hom (Finsupp.single u 1)) :
          LocallyConstant _ 𝔽) s =
          (LocallyConstant.comapₗ 𝔽 ((booleanPowerProfinitePresheaf 𝔽).map f.op).hom.hom
            ((Finsupp.lsum 𝔽 fun v : U ↦
              LinearMap.toSpanSingleton 𝔽 _
                (LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 v)))
              (Finsupp.single u 1)) : LocallyConstant _ 𝔽) s
        rw [Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.lsum_single,
          Finsupp.lsum_single, LinearMap.toSpanSingleton_apply,
          LinearMap.toSpanSingleton_apply, one_smul, one_smul]
        change LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 (f.hom.hom u)) s =
          LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 u)
            ((booleanPowerProfinitePresheaf 𝔽).map f.op s)
        simp only [LocallyConstant.coe_charFn]
        rfl

/-- Definitional unfolding of `projectiveGeneratorToBooleanPower`. -/
lemma projectiveGeneratorToBooleanPower_def :
    projectiveGeneratorToBooleanPower 𝔽 =
      { app := fun V ↦ ModuleCat.ofHom
          (Finsupp.lsum 𝔽 fun v : V ↦
            LinearMap.toSpanSingleton 𝔽
              (LocallyConstant ((booleanPowerProfinitePresheaf 𝔽).obj (op V)) 𝔽)
              (LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 v)))
        naturality := fun {_ _} f ↦ (projectiveGeneratorToBooleanPower 𝔽).naturality f } := rfl

/-- Component of `projectiveGeneratorToBooleanPower 𝔽` at `V`. -/
@[simp, grind =]
lemma projectiveGeneratorToBooleanPower_app (V : FGModuleCat.{u} 𝔽) :
    (projectiveGeneratorToBooleanPower 𝔽).app V = ModuleCat.ofHom
      (Finsupp.lsum 𝔽 fun v : V ↦
        LinearMap.toSpanSingleton 𝔽
          (LocallyConstant ((booleanPowerProfinitePresheaf 𝔽).obj (op V)) 𝔽)
          (LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 v))) := rfl

/-- Evaluating `(projectiveGeneratorToBooleanPower 𝔽).app V` on a basis element
`Finsupp.single v c` yields `c` times the indicator of the cylinder `{s | s v = true}`. -/
@[grind =]
lemma projectiveGeneratorToBooleanPower_app_single (V : FGModuleCat.{u} 𝔽) (v : V) (c : 𝔽) :
    ((projectiveGeneratorToBooleanPower 𝔽).app V
      (Finsupp.single v c : (projectiveGeneratorFunctor 𝔽).obj V) :
      LocallyConstant ((booleanPowerProfinitePresheaf 𝔽).obj (op V)) 𝔽) =
      c • LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 v) := by
  change (Finsupp.lsum 𝔽 fun w : V ↦
    LinearMap.toSpanSingleton 𝔽
      (LocallyConstant ((booleanPowerProfinitePresheaf 𝔽).obj (op V)) 𝔽)
      (LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 w))) (Finsupp.single v c) = _
  rw [Finsupp.lsum_single, LinearMap.toSpanSingleton_apply]

/-- `projectiveGeneratorToBooleanPower 𝔽` is a monomorphism in `FGModuleCat 𝔽 ⥤ ModuleCat 𝔽`. -/
instance instMonoProjectiveGeneratorToBooleanPower :
    Mono (projectiveGeneratorToBooleanPower 𝔽) := by
  classical
  refine (NatTrans.mono_iff_mono_app _).mpr fun V ↦ (ModuleCat.mono_iff_injective _).mpr ?_
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  let x' : V →₀ 𝔽 := x
  let Lmap : (V →₀ 𝔽) →ₗ[𝔽]
      LocallyConstant ((booleanPowerProfinitePresheaf 𝔽).obj (op V)) 𝔽 :=
    Finsupp.lsum 𝔽 fun v : V ↦
      LinearMap.toSpanSingleton 𝔽
        (LocallyConstant ((booleanPowerProfinitePresheaf 𝔽).obj (op V)) 𝔽)
        (LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 v))
  have hxL : Lmap x' = 0 := LinearMap.mem_ker.mp hx
  change x' = 0
  apply Finsupp.ext
  intro v₀
  rw [Finsupp.zero_apply]
  let s₀ : (booleanPowerProfinitePresheaf 𝔽).obj (op V) :=
    (fun v : V ↦ decide (v = v₀) : V → discreteFiniteProfinite Bool)
  have heval : Lmap x' s₀ = 0 := by rw [hxL]; rfl
  have hsum : Lmap x' s₀ =
      ∑ v ∈ x'.support, x' v *
        (LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 v) s₀) := by
    let ev₀ := LocallyConstant.evalₗ 𝔽
      (X := (booleanPowerProfinitePresheaf 𝔽).obj (op V)) (Y := 𝔽) s₀
    change ev₀ (Lmap x') = _
    dsimp only [Lmap]
    rw [Finsupp.lsum_apply, Finsupp.sum, map_sum]
    simp [ev₀]
  by_cases hv₀ : v₀ ∈ x'.support
  · rw [Finset.sum_eq_single v₀] at hsum
    · have hs₀_mem : s₀ ∈ {s : (booleanPowerProfinitePresheaf 𝔽).obj (op V) |
          (s : V → discreteFiniteProfinite Bool) v₀ = true} := by
        change decide (v₀ = v₀) = true
        simp
      have h1 : LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 v₀) s₀ = 1 :=
        (LocallyConstant.charFn_eq_one 𝔽 s₀ (isClopen_booleanPowerEvalTrue 𝔽 v₀)).mpr hs₀_mem
      rw [h1, mul_one] at hsum
      exact hsum.symm.trans heval
    · intro v _ hne
      have hs₀_nmem : s₀ ∉ {s : (booleanPowerProfinitePresheaf 𝔽).obj (op V) |
          (s : V → discreteFiniteProfinite Bool) v = true} := by
        change ¬ (decide (v = v₀) = true)
        simp [hne]
      have h0 : LocallyConstant.charFn 𝔽 (isClopen_booleanPowerEvalTrue 𝔽 v) s₀ = 0 :=
        (LocallyConstant.charFn_eq_zero 𝔽 s₀ (isClopen_booleanPowerEvalTrue 𝔽 v)).mpr hs₀_nmem
      rw [h0, mul_zero]
    · intro hnot; exact absurd hv₀ hnot
  · exact Finsupp.notMem_support_iff.mp hv₀

/-- Negative `[Nontrivial]` witness for `IsAnalyticProfinitePresheaf`:
`booleanPowerProfinitePresheaf 𝔽` is not analytic over any field $\mathbb{F}$. -/
theorem not_isAnalyticProfinitePresheaf_booleanPowerProfinitePresheaf :
    ¬ IsAnalyticProfinitePresheaf 𝔽 (booleanPowerProfinitePresheaf 𝔽) := fun han ↦
  not_isAnalyticFunctor_projectiveGeneratorFunctor 𝔽
    (han.of_mono (projectiveGeneratorToBooleanPower 𝔽))

/-- `[Nontrivial]` instance on underlying profinite carriers of
`(booleanPowerProfinitePresheaf 𝔽).rightOp`. -/
scoped instance instNontrivialBooleanPowerProfiniteCoPresheafObj (V : FGModuleCat.{u} 𝔽) :
    Nontrivial ↥(unop (((booleanPowerProfinitePresheaf 𝔽).rightOp).obj V)) :=
  instNontrivialBooleanPowerProfinitePresheafObj 𝔽 (op V)

/-- Negative `[Nontrivial]` witness for `IsAnalyticProfiniteCoPresheaf`:
`(booleanPowerProfinitePresheaf 𝔽).rightOp` is not analytic over any field $\mathbb{F}$. -/
theorem not_isAnalyticProfiniteCoPresheaf_booleanPowerProfinitePresheaf_rightOp :
    ¬ IsAnalyticProfiniteCoPresheaf 𝔽 (booleanPowerProfinitePresheaf 𝔽).rightOp := by
  rw [isAnalyticProfiniteCoPresheaf_rightOp_iff]
  exact not_isAnalyticProfinitePresheaf_booleanPowerProfinitePresheaf 𝔽

end CategoryTheory

end BooleanPowerProfiniteWitness
