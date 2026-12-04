module

public import PaperLib.AlgebraicGeometry.MotivicHomotopy.NisnevichExcision.SheafExcision
public import PaperLib.AlgebraicGeometry.Variety.Basic
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Sites.Sheafification

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.RingTheory.Polynomial.Nilpotent
import TauCeti.AlgebraicGeometry.IrreducibleOfConnectedDomainStalk
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Stalk
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.RingTheory.Smooth.GeometricallyReduced
import TauCeti.Topology.NoetherianSpace.ConnectedComponents

/-!
# $\mathbb{A}^1$-Invariance, $\mathbb{A}^1$-Rigidity, and $\mathbb{A}^1$-Chain Connected Components

This module develops $\mathbb{A}^1$-invariance for presheaves and $\mathbb{A}^1$-rigidity for
schemes over a base $S$, proves the local $\mathbb{A}^1$-rigidity theorem for locally finite-type
$k$-schemes, constructs the $\mathbb{A}^1$-chain connected component functors
$\mathcal{S}^{\mathrm{pre}}$, $\mathcal{S}$, $\mathcal{S}^n$, and $\mathcal{L}$, and establishes
nontrivial positive and negative witnesses over fields and $\mathbb{Q}$.

## Main declarations

- `AlgebraicGeometry.SmoothOver.a1SectionZero`, `AlgebraicGeometry.SmoothOver.a1SectionOne`,
  `AlgebraicGeometry.SmoothOver.a1ZeroSection`, `AlgebraicGeometry.SmoothOver.a1OneSection`,
  `AlgebraicGeometry.SmoothOver.a1MulHomotopy`: the $0$- and $1$-sections and multiplicative
  contraction homotopy on $U \times_S \mathbb{A}^1_S$.
- `AlgebraicGeometry.SmoothOver.IsA1Invariant`, `AlgebraicGeometry.SmoothOver.IsA1Rigid`,
  `AlgebraicGeometry.Scheme.IsA1RigidOver`: $\mathbb{A}^1$-invariance and $\mathbb{A}^1$-rigidity
  for presheaves on $\mathrm{Sm}_S$ and $S$-schemes, permanence under monomorphisms and fiber
  products, $\mathbb{A}^1$-rigidity of $\mathbb{G}_{m, k}$, and local $\mathbb{A}^1$-rigidity
  (`AlgebraicGeometry.Scheme.exists_isA1RigidOver_open_mem_of_locallyOfFiniteType`).
- `AlgebraicGeometry.SmoothOver.a1ChainStep`, `AlgebraicGeometry.SmoothOver.a1ChainRel`,
  `AlgebraicGeometry.SmoothOver.chainPresheaf`, `AlgebraicGeometry.SmoothOver.toChainPresheaf`,
  `AlgebraicGeometry.SmoothOver.chainPresheaf_desc`, `AlgebraicGeometry.SmoothOver.yonedaSheaf`,
  `AlgebraicGeometry.SmoothOver.chainSheaf`, `AlgebraicGeometry.SmoothOver.toChainSheaf`,
  `AlgebraicGeometry.SmoothOver.chainSheaf_desc`, `AlgebraicGeometry.SmoothOver.chainSheafIter`,
  `AlgebraicGeometry.SmoothOver.chainSheafDiagram`, `AlgebraicGeometry.SmoothOver.a1LimitSheaf`,
  `AlgebraicGeometry.SmoothOver.toA1LimitSheaf`,
  `AlgebraicGeometry.SmoothOver.IsA1ChainConnected`: the chain presheaf
  $\mathcal{S}^{\mathrm{pre}}$, chain sheaf $\mathcal{S}$, iterates $\mathcal{S}^n$, limit
  sheaf $\mathcal{L}$, and $\mathbb{A}^1$-chain connectedness.
- `AlgebraicGeometry.SmoothOver.isA1Rigid_multiplicativeGroup_rat`,
  `AlgebraicGeometry.SmoothOver.not_isA1Rigid_affineLine_field`,
  `AlgebraicGeometry.SmoothOver.not_isA1Rigid_affineLine_rat`,
  `AlgebraicGeometry.SmoothOver.isA1ChainConnected_affineLine`,
  `AlgebraicGeometry.SmoothOver.not_isA1ChainConnected_multiplicativeGroup_rat`: domain-authentic
  nontrivial positive and negative witnesses over fields and $\mathbb{Q}$.
-/

@[expose] public noncomputable section

universe v u

open CategoryTheory Limits Opposite TopologicalSpace
  AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme

namespace AlgebraicGeometry

/-! ### 1. $\mathbb{A}^1$-Sections, $\mathbb{A}^1$-Invariance, and $\mathbb{A}^1$-Rigidity -/

namespace SmoothOver

/-- The $0$-section $S \to \mathbb{A}^1_S$ in `SmoothOver S`. -/
def a1SectionZero (S : Scheme.{u}) : base S ⟶ affineLine S :=
  homMk (X := base S) (Y := affineLine S)
    (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 S) (fun _ ↦ 0))
    (AffineSpace.homOfVector_over _ _)

/-- Definitional expansion of `SmoothOver.a1SectionZero S`. -/
theorem a1SectionZero_def (S : Scheme.{u}) :
    a1SectionZero S =
      homMk (X := base S) (Y := affineLine S)
        (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 S) (fun _ ↦ 0))
        (AffineSpace.homOfVector_over _ _) := rfl

/-- The $1$-section $S \to \mathbb{A}^1_S$ in `SmoothOver S`. -/
def a1SectionOne (S : Scheme.{u}) : base S ⟶ affineLine S :=
  homMk (X := base S) (Y := affineLine S)
    (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 S) (fun _ ↦ 1))
    (AffineSpace.homOfVector_over _ _)

/-- Definitional expansion of `SmoothOver.a1SectionOne S`. -/
theorem a1SectionOne_def (S : Scheme.{u}) :
    a1SectionOne S =
      homMk (X := base S) (Y := affineLine S)
        (AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 S) (fun _ ↦ 1))
        (AffineSpace.homOfVector_over _ _) := rfl

/-- The $0$-section $U \to U \times_S \mathbb{A}^1_S$ for `U : SmoothOver S`. -/
def a1ZeroSection {S : Scheme.{u}} (U : SmoothOver S) : U ⟶ U ⨯ affineLine S :=
  Limits.prod.lift (𝟙 U) ((isTerminalBase S).from U ≫ a1SectionZero S)

/-- Definitional expansion of `SmoothOver.a1ZeroSection U`. -/
theorem a1ZeroSection_def {S : Scheme.{u}} (U : SmoothOver S) :
    a1ZeroSection U = Limits.prod.lift (𝟙 U) ((isTerminalBase S).from U ≫ a1SectionZero S) := rfl

/-- The $1$-section $U \to U \times_S \mathbb{A}^1_S$ for `U : SmoothOver S`. -/
def a1OneSection {S : Scheme.{u}} (U : SmoothOver S) : U ⟶ U ⨯ affineLine S :=
  Limits.prod.lift (𝟙 U) ((isTerminalBase S).from U ≫ a1SectionOne S)

/-- Definitional expansion of `SmoothOver.a1OneSection U`. -/
theorem a1OneSection_def {S : Scheme.{u}} (U : SmoothOver S) :
    a1OneSection U = Limits.prod.lift (𝟙 U) ((isTerminalBase S).from U ≫ a1SectionOne S) := rfl

@[reassoc (attr := simp)]
theorem a1ZeroSection_fst {S : Scheme.{u}} (U : SmoothOver S) :
    a1ZeroSection U ≫ Limits.prod.fst = 𝟙 U :=
  Limits.prod.lift_fst _ _

@[reassoc (attr := simp)]
theorem a1ZeroSection_snd {S : Scheme.{u}} (U : SmoothOver S) :
    a1ZeroSection U ≫ Limits.prod.snd = (isTerminalBase S).from U ≫ a1SectionZero S :=
  Limits.prod.lift_snd _ _

@[reassoc (attr := simp)]
theorem a1OneSection_fst {S : Scheme.{u}} (U : SmoothOver S) :
    a1OneSection U ≫ Limits.prod.fst = 𝟙 U :=
  Limits.prod.lift_fst _ _

@[reassoc (attr := simp)]
theorem a1OneSection_snd {S : Scheme.{u}} (U : SmoothOver S) :
    a1OneSection U ≫ Limits.prod.snd = (isTerminalBase S).from U ≫ a1SectionOne S :=
  Limits.prod.lift_snd _ _

@[reassoc]
theorem a1ZeroSection_naturality {S : Scheme.{u}} {U V : SmoothOver S} (f : U ⟶ V) :
    f ≫ a1ZeroSection V = a1ZeroSection U ≫ Limits.prod.map f (𝟙 (affineLine S)) := by
  apply Limits.prod.hom_ext
  · simp
  · simp only [Category.assoc, a1ZeroSection_snd, Limits.prod.map_snd, Category.comp_id]
    rw [← Category.assoc,
      (isTerminalBase S).hom_ext (f ≫ (isTerminalBase S).from V) ((isTerminalBase S).from U)]

@[reassoc]
theorem a1OneSection_naturality {S : Scheme.{u}} {U V : SmoothOver S} (f : U ⟶ V) :
    f ≫ a1OneSection V = a1OneSection U ≫ Limits.prod.map f (𝟙 (affineLine S)) := by
  apply Limits.prod.hom_ext
  · simp
  · simp only [Category.assoc, a1OneSection_snd, Limits.prod.map_snd, Category.comp_id]
    rw [← Category.assoc,
      (isTerminalBase S).hom_ext (f ≫ (isTerminalBase S).from V) ((isTerminalBase S).from U)]

private lemma hom_affineLine_ext {S : Scheme.{u}} {X : SmoothOver S}
    {f g : X ⟶ affineLine S}
    (h : ((forgetToScheme S).map f).appTop (AffineSpace.coord S PUnit.unit) =
      ((forgetToScheme S).map g).appTop (AffineSpace.coord S PUnit.unit)) : f = g := by
  apply (forget S).map_injective
  apply Over.OverMorphism.ext
  change ((forgetToScheme S).map f : (forgetToScheme S).obj X ⟶ 𝔸(PUnit.{u + 1}; S)) =
    ((forgetToScheme S).map g : (forgetToScheme S).obj X ⟶ 𝔸(PUnit.{u + 1}; S))
  apply AffineSpace.hom_ext
  · exact (Over.w ((forget S).map f)).trans (Over.w ((forget S).map g)).symm
  · rintro ⟨⟩; exact h

/-- The multiplicative contraction homotopy $(u, t, s) \mapsto (u, t \cdot s)$ from
$(U \times_S \mathbb{A}^1_S) \times_S \mathbb{A}^1_S$ to $U \times_S \mathbb{A}^1_S$. -/
def a1MulHomotopy {S : Scheme.{u}} (U : SmoothOver S) :
    (U ⨯ affineLine S) ⨯ affineLine S ⟶ U ⨯ affineLine S :=
  let Z := (U ⨯ affineLine S) ⨯ affineLine S
  let p₁ : Z ⟶ U := Limits.prod.fst ≫ Limits.prod.fst
  let p₂ : Z ⟶ affineLine S := Limits.prod.fst ≫ Limits.prod.snd
  let p₃ : Z ⟶ affineLine S := Limits.prod.snd
  let t : Γ((forgetToScheme S).obj Z, ⊤) :=
    ((forgetToScheme S).map p₂).appTop (AffineSpace.coord S PUnit.unit)
  let s : Γ((forgetToScheme S).obj Z, ⊤) :=
    ((forgetToScheme S).map p₃).appTop (AffineSpace.coord S PUnit.unit)
  Limits.prod.lift p₁
    (homMk (AffineSpace.homOfVector (n := PUnit.{u + 1}) ((forget S).obj Z).hom (fun _ ↦ t * s))
      (AffineSpace.homOfVector_over _ _))

private lemma a1ZeroSection_snd_appTop_coord {S : Scheme.{u}} (U : SmoothOver S) :
    ((forgetToScheme S).map (a1ZeroSection U ≫ Limits.prod.snd)).appTop
      (AffineSpace.coord S PUnit.unit) = 0 := by
  rw [a1ZeroSection_snd]
  let g : (forgetToScheme S).obj U ⟶ S := (forgetToScheme S).map ((isTerminalBase S).from U)
  change (g ≫ AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 S) (fun _ ↦ 0)).appTop _ = 0
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
    map_zero]

private lemma a1OneSection_snd_appTop_coord {S : Scheme.{u}} (U : SmoothOver S) :
    ((forgetToScheme S).map (a1OneSection U ≫ Limits.prod.snd)).appTop
      (AffineSpace.coord S PUnit.unit) = 1 := by
  rw [a1OneSection_snd]
  let g : (forgetToScheme S).obj U ⟶ S := (forgetToScheme S).map ((isTerminalBase S).from U)
  change (g ≫ AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 S) (fun _ ↦ 1)).appTop _ = 1
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
    map_one]

private lemma map_comp_appTop_coord {S : Scheme.{u}} {X Y : SmoothOver S}
    (f : X ⟶ Y) (g : Y ⟶ affineLine S) :
    ((forgetToScheme S).map (f ≫ g)).appTop (AffineSpace.coord S PUnit.unit) =
      ((forgetToScheme S).map f).appTop
        (((forgetToScheme S).map g).appTop (AffineSpace.coord S PUnit.unit)) := by
  let f' : (forgetToScheme S).obj X ⟶ (forgetToScheme S).obj Y := (forgetToScheme S).map f
  let g' : (forgetToScheme S).obj Y ⟶ 𝔸(PUnit.{u + 1}; S) := (forgetToScheme S).map g
  change (f' ≫ g').appTop (AffineSpace.coord S PUnit.unit) =
    f'.appTop (g'.appTop (AffineSpace.coord S PUnit.unit))
  rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply]

private lemma a1MulHomotopy_snd_appTop_coord {S : Scheme.{u}} (U : SmoothOver S)
    {W : SmoothOver S} (f : W ⟶ (U ⨯ affineLine S) ⨯ affineLine S) :
    ((forgetToScheme S).map (f ≫ a1MulHomotopy U ≫ Limits.prod.snd)).appTop
        (AffineSpace.coord S PUnit.unit) =
      ((forgetToScheme S).map (f ≫ Limits.prod.fst ≫ Limits.prod.snd)).appTop
          (AffineSpace.coord S PUnit.unit) *
        ((forgetToScheme S).map (f ≫ Limits.prod.snd)).appTop
          (AffineSpace.coord S PUnit.unit) := by
  let Z := (U ⨯ affineLine S) ⨯ affineLine S
  let h : Z ⟶ affineLine S := a1MulHomotopy U ≫ Limits.prod.snd
  have hh : ((forgetToScheme S).map h).appTop (AffineSpace.coord S PUnit.unit) =
      ((forgetToScheme S).map (Limits.prod.fst ≫ Limits.prod.snd : Z ⟶ affineLine S)).appTop
          (AffineSpace.coord S PUnit.unit) *
        ((forgetToScheme S).map (Limits.prod.snd : Z ⟶ affineLine S)).appTop
          (AffineSpace.coord S PUnit.unit) := by
    dsimp only [h, a1MulHomotopy]
    rw [Limits.prod.lift_snd]
    exact AffineSpace.homOfVector_appTop_coord _ _ PUnit.unit
  rw [map_comp_appTop_coord f h, hh, map_mul, ← map_comp_appTop_coord, ← map_comp_appTop_coord]

@[reassoc (attr := simp)]
theorem a1ZeroSection_comp_a1MulHomotopy {S : Scheme.{u}} (U : SmoothOver S) :
    a1ZeroSection (U ⨯ affineLine S) ≫ a1MulHomotopy U =
      Limits.prod.fst ≫ a1ZeroSection U := by
  apply Limits.prod.hom_ext
  · simp [a1MulHomotopy]
  · apply hom_affineLine_ext
    rw [Category.assoc, a1MulHomotopy_snd_appTop_coord, a1ZeroSection_snd_appTop_coord, mul_zero,
      Category.assoc, map_comp_appTop_coord, a1ZeroSection_snd_appTop_coord, map_zero]

@[reassoc (attr := simp)]
theorem a1OneSection_comp_a1MulHomotopy {S : Scheme.{u}} (U : SmoothOver S) :
    a1OneSection (U ⨯ affineLine S) ≫ a1MulHomotopy U = 𝟙 (U ⨯ affineLine S) := by
  apply Limits.prod.hom_ext
  · simp [a1MulHomotopy]
  · apply hom_affineLine_ext
    rw [Category.assoc, a1MulHomotopy_snd_appTop_coord, a1OneSection_snd_appTop_coord, mul_one,
      a1OneSection_fst_assoc, Category.id_comp]

/-- For any presheaf `F` on `SmoothOver S` and any `U : SmoothOver S`, the pullback along the
projection `U ⨯ 𝔸¹_S ⟶ U` is injective because `a1ZeroSection U` is a section. -/
theorem injective_map_a1Proj {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v) (U : SmoothOver S) :
    Function.Injective (F.map (Limits.prod.fst : U ⨯ affineLine S ⟶ U).op) := by
  intro x y hxy
  have h := congrArg (F.map (a1ZeroSection U).op) hxy
  simpa [← Functor.map_comp_apply, ← op_comp] using h

/-- A presheaf `F : (SmoothOver S)ᵒᵖ ⥤ Type v` is **$\mathbb{A}^1$-invariant** if for every
`U : SmoothOver S`, the projection `U ⨯ 𝔸¹_S ⟶ U` induces a bijection
`F(U) → F(U ⨯ 𝔸¹_S)`. -/
def IsA1Invariant {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v) : Prop :=
  ∀ U : SmoothOver S, Function.Bijective (F.map (Limits.prod.fst : U ⨯ affineLine S ⟶ U).op)

/-- Definitional unfolding of `SmoothOver.IsA1Invariant`. -/
theorem isA1Invariant_def {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v) :
    IsA1Invariant F =
      ∀ U : SmoothOver S,
        Function.Bijective (F.map (Limits.prod.fst : U ⨯ affineLine S ⟶ U).op) := rfl

/-- A presheaf `F` is $\mathbb{A}^1$-invariant if and only if every `F(U) → F(U ⨯ 𝔸¹_S)` is
surjective. -/
@[grind =]
theorem isA1Invariant_iff {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v) :
    IsA1Invariant F ↔
      ∀ U : SmoothOver S,
        Function.Surjective (F.map (Limits.prod.fst : U ⨯ affineLine S ⟶ U).op) :=
  ⟨fun h U ↦ (h U).2, fun h U ↦ ⟨injective_map_a1Proj F U, h U⟩⟩

/-- $\mathbb{A}^1$-invariance transfers along natural isomorphisms of presheaves. -/
theorem IsA1Invariant.of_iso {S : Scheme.{u}} {F G : (SmoothOver S)ᵒᵖ ⥤ Type v}
    (e : F ≅ G) (hF : IsA1Invariant F) : IsA1Invariant G := by
  intro U
  have hnat : G.map (Limits.prod.fst : U ⨯ affineLine S ⟶ U).op =
      e.inv.app (op U) ≫ F.map (Limits.prod.fst : U ⨯ affineLine S ⟶ U).op ≫
        e.hom.app (op (U ⨯ affineLine S)) := by
    simp [Iso.inv_hom_id_app_assoc]
  rw [hnat]
  exact ((asIso (e.hom.app (op (U ⨯ affineLine S)))).toEquiv.bijective).comp
    ((hF U).comp (asIso (e.inv.app (op U))).toEquiv.bijective)

/-- Natural isomorphisms preserve and reflect $\mathbb{A}^1$-invariance. -/
theorem isA1Invariant_iff_of_iso {S : Scheme.{u}} {F G : (SmoothOver S)ᵒᵖ ⥤ Type v} (e : F ≅ G) :
    IsA1Invariant F ↔ IsA1Invariant G :=
  ⟨IsA1Invariant.of_iso e, IsA1Invariant.of_iso e.symm⟩

/-- On an $\mathbb{A}^1$-invariant presheaf, the $0$- and $1$-sections induce the same map
`F(U ⨯ 𝔸¹_S) → F(U)`. -/
theorem IsA1Invariant.map_a1ZeroSection_eq_a1OneSection {S : Scheme.{u}}
    {F : (SmoothOver S)ᵒᵖ ⥤ Type v} (hF : IsA1Invariant F) (U : SmoothOver S)
    (z : F.obj (op (U ⨯ affineLine S))) :
    F.map (a1ZeroSection U).op z = F.map (a1OneSection U).op z := by
  obtain ⟨x, rfl⟩ := (hF U).2 z
  simp [← Functor.map_comp_apply, ← op_comp]

/-- An object `X : SmoothOver S` is **$\mathbb{A}^1$-rigid** if its representable presheaf
`yoneda.obj X` is $\mathbb{A}^1$-invariant. -/
def IsA1Rigid {S : Scheme.{u}} (X : SmoothOver S) : Prop :=
  IsA1Invariant (yoneda.obj X)

/-- Definitional unfolding of `SmoothOver.IsA1Rigid`. -/
theorem isA1Rigid_def {S : Scheme.{u}} (X : SmoothOver S) :
    IsA1Rigid X = IsA1Invariant (yoneda.obj X) := rfl

/-- Characterization of `SmoothOver.IsA1Rigid` by surjectivity of precomposition with
`prod.fst : U ⨯ 𝔸¹_S ⟶ U`. -/
@[grind =]
theorem isA1Rigid_iff {S : Scheme.{u}} (X : SmoothOver S) :
    IsA1Rigid X ↔
      ∀ (U : SmoothOver S) (h : U ⨯ affineLine S ⟶ X),
        ∃ g : U ⟶ X, Limits.prod.fst ≫ g = h := by
  rw [isA1Rigid_def, isA1Invariant_iff]; rfl

end SmoothOver

/-- An arbitrary `S`-scheme `X` is **$\mathbb{A}^1$-rigid over $S$** if for every smooth
separated finite-type $S$-scheme `U`, precomposition with the projection `U ⨯ 𝔸¹_S ⟶ U` induces
a bijection `Hom_S(U, X) → Hom_S(U ⨯ 𝔸¹_S, X)`. -/
def Scheme.IsA1RigidOver (S X : Scheme.{u}) [X.Over S] : Prop :=
  SmoothOver.IsA1Invariant ((SmoothOver.forget S).op ⋙ yoneda.obj (Over.mk (X ↘ S)))

/-- Definitional unfolding of `Scheme.IsA1RigidOver`. -/
theorem Scheme.isA1RigidOver_def (S X : Scheme.{u}) [X.Over S] :
    Scheme.IsA1RigidOver S X =
      SmoothOver.IsA1Invariant ((SmoothOver.forget S).op ⋙ yoneda.obj (Over.mk (X ↘ S))) := rfl

/-- Characterization of `Scheme.IsA1RigidOver` in terms of $S$-morphisms from smooth schemes. -/
@[grind =]
theorem Scheme.isA1RigidOver_iff (S X : Scheme.{u}) [X.Over S] :
    Scheme.IsA1RigidOver S X ↔
      ∀ (U : SmoothOver S) (h : (SmoothOver.forget S).obj (U ⨯ SmoothOver.affineLine S) ⟶
          Over.mk (X ↘ S)),
        ∃ g : (SmoothOver.forget S).obj U ⟶ Over.mk (X ↘ S),
          (SmoothOver.forget S).map Limits.prod.fst ≫ g = h := by
  rw [Scheme.isA1RigidOver_def, SmoothOver.isA1Invariant_iff]; rfl

namespace SmoothOver

/-- For a smooth separated finite-type $S$-scheme `X`, `SmoothOver.IsA1Rigid (mk (X ↘ S))` is
equivalent to `Scheme.IsA1RigidOver S X`. -/
theorem isA1Rigid_mk_iff {S X : Scheme.{u}} [X.Over S] [Smooth (X ↘ S)] [IsSeparated (X ↘ S)]
    [LocallyOfFiniteType (X ↘ S)] [QuasiCompact (X ↘ S)] :
    IsA1Rigid (mk (X ↘ S)) ↔ Scheme.IsA1RigidOver S X :=
  isA1Invariant_iff_of_iso <| NatIso.ofComponents
    (fun _ ↦ (Functor.FullyFaithful.ofFullyFaithful (forget S)).homEquiv.toIso)
    (fun f ↦ by ext g; exact (forget S).map_comp f.unop g)

/-- Every `X : SmoothOver S` is $\mathbb{A}^1$-rigid in `SmoothOver S` if and only if its
underlying $S$-scheme is $\mathbb{A}^1$-rigid over $S$. -/
theorem isA1Rigid_iff_isA1RigidOver {S : Scheme.{u}} (X : SmoothOver S) :
    let _ : ((forgetToScheme S).obj X).Over S := ⟨((forget S).obj X).hom⟩
    IsA1Rigid X ↔ Scheme.IsA1RigidOver S ((forgetToScheme S).obj X) := by
  let _ : ((forgetToScheme S).obj X).Over S := ⟨((forget S).obj X).hom⟩
  exact isA1Invariant_iff_of_iso <| NatIso.ofComponents
    (fun _ ↦ (Functor.FullyFaithful.ofFullyFaithful (forget S)).homEquiv.toIso)
    (fun f ↦ by ext g; exact (forget S).map_comp f.unop g)

/-- The base scheme $S$ is $\mathbb{A}^1$-rigid in `SmoothOver S`. -/
theorem isA1Rigid_base (S : Scheme.{u}) : IsA1Rigid (base S) := by
  rw [isA1Rigid_iff]
  intro U _
  exact ⟨(isTerminalBase S).from U, (isTerminalBase S).hom_ext _ _⟩

end SmoothOver

/-- The base scheme $S$ is $\mathbb{A}^1$-rigid over itself. -/
theorem Scheme.isA1RigidOver_self (S : Scheme.{u}) : Scheme.IsA1RigidOver S S :=
  (SmoothOver.isA1Rigid_mk_iff (S := S) (X := S)).mp (SmoothOver.isA1Rigid_base S)

/-- Any monomorphism (in particular, any open immersion or closed immersion) of $S$-schemes into
an $\mathbb{A}^1$-rigid $S$-scheme has an $\mathbb{A}^1$-rigid domain. -/
theorem Scheme.isA1RigidOver_of_mono {S Y X : Scheme.{u}} [Scheme.Over Y S] [Scheme.Over X S]
    (f : Y ⟶ X) [Mono f] [f.IsOver S] (hX : Scheme.IsA1RigidOver S X) :
    Scheme.IsA1RigidOver S Y := by
  rw [Scheme.isA1RigidOver_iff] at hX ⊢
  intro U h
  let fO : Over.mk (Y ↘ S) ⟶ Over.mk (X ↘ S) := Over.homMk f (comp_over f S)
  obtain ⟨φ, hφ⟩ := hX U (h ≫ fO)
  refine ⟨(SmoothOver.forget S).map (SmoothOver.a1ZeroSection U) ≫ h, ?_⟩
  apply Over.OverMorphism.ext
  have hs0 : (SmoothOver.forget S).map (SmoothOver.a1ZeroSection U) ≫ h ≫ fO = φ := by
    rw [← hφ, ← Category.assoc, ← (SmoothOver.forget S).map_comp,
      SmoothOver.a1ZeroSection_fst, (SmoothOver.forget S).map_id, Category.id_comp]
  have h1 : (((SmoothOver.forget S).map Limits.prod.fst ≫
      (SmoothOver.forget S).map (SmoothOver.a1ZeroSection U) ≫ h) ≫ fO).left =
      (h ≫ fO).left := by
    rw [Category.assoc, Category.assoc, hs0, hφ]
  exact (cancel_mono f).mp (by simpa [fO] using h1)

/-- Any monomorphism in `SmoothOver S` into an $\mathbb{A}^1$-rigid object has an
$\mathbb{A}^1$-rigid domain. -/
theorem SmoothOver.isA1Rigid_of_mono {S : Scheme.{u}} {Y X : SmoothOver S} (f : Y ⟶ X) [Mono f]
    (hX : IsA1Rigid X) : IsA1Rigid Y := by
  rw [isA1Rigid_iff] at hX ⊢
  intro U h
  obtain ⟨φ, hφ⟩ := hX U (h ≫ f)
  refine ⟨a1ZeroSection U ≫ h, (cancel_mono f).mp ?_⟩
  have hs0 : a1ZeroSection U ≫ h ≫ f = φ := by rw [← hφ, a1ZeroSection_fst_assoc]
  rw [Category.assoc, Category.assoc, hs0, hφ]

/-- The fiber product over $S$ of two $\mathbb{A}^1$-rigid $S$-schemes is $\mathbb{A}^1$-rigid
over $S$. -/
theorem Scheme.isA1RigidOver_pullback {S X Y : Scheme.{u}} [Scheme.Over X S] [Scheme.Over Y S]
    (hX : Scheme.IsA1RigidOver S X) (hY : Scheme.IsA1RigidOver S Y) :
    let _ : (pullback (X ↘ S) (Y ↘ S)).Over S := ⟨pullback.fst (X ↘ S) (Y ↘ S) ≫ (X ↘ S)⟩
    Scheme.IsA1RigidOver S (pullback (X ↘ S) (Y ↘ S)) := by
  let _ : (pullback (X ↘ S) (Y ↘ S)).Over S := ⟨pullback.fst (X ↘ S) (Y ↘ S) ≫ (X ↘ S)⟩
  rw [Scheme.isA1RigidOver_iff] at hX hY ⊢
  intro U h
  let p₁ : Over.mk (pullback (X ↘ S) (Y ↘ S) ↘ S) ⟶ Over.mk (X ↘ S) :=
    Over.homMk (pullback.fst (X ↘ S) (Y ↘ S)) rfl
  let p₂ : Over.mk (pullback (X ↘ S) (Y ↘ S) ↘ S) ⟶ Over.mk (Y ↘ S) :=
    Over.homMk (pullback.snd (X ↘ S) (Y ↘ S)) pullback.condition.symm
  obtain ⟨g₁, hg₁⟩ := hX U (h ≫ p₁)
  obtain ⟨g₂, hg₂⟩ := hY U (h ≫ p₂)
  have hw₁ : g₁.left ≫ (X ↘ S) = ((SmoothOver.forget S).obj U).hom := Over.w g₁
  have hw : g₁.left ≫ (X ↘ S) = g₂.left ≫ (Y ↘ S) := hw₁.trans (Over.w g₂).symm
  refine ⟨Over.homMk (pullback.lift g₁.left g₂.left hw)
    (by change pullback.lift g₁.left g₂.left hw ≫ pullback.fst _ _ ≫ (X ↘ S) = _;
        rw [pullback.lift_fst_assoc, hw₁]), ?_⟩
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · have h1 : ((SmoothOver.forget S).map Limits.prod.fst).left ≫ g₁.left =
        h.left ≫ pullback.fst (X ↘ S) (Y ↘ S) := congrArg CommaMorphism.left hg₁
    simpa only [Over.comp_left, Over.homMk_left, pullback.lift_fst, Category.assoc] using h1
  · have h2 : ((SmoothOver.forget S).map Limits.prod.fst).left ≫ g₂.left =
        h.left ≫ pullback.snd (X ↘ S) (Y ↘ S) := congrArg CommaMorphism.left hg₂
    simpa only [Over.comp_left, Over.homMk_left, pullback.lift_snd, Category.assoc] using h2

/-- Binary products in `SmoothOver S` of $\mathbb{A}^1$-rigid objects are $\mathbb{A}^1$-rigid. -/
theorem SmoothOver.isA1Rigid_prod {S : Scheme.{u}} {X Y : SmoothOver S}
    (hX : IsA1Rigid X) (hY : IsA1Rigid Y) : IsA1Rigid (X ⨯ Y) := by
  rw [isA1Rigid_iff] at hX hY ⊢
  intro U h
  obtain ⟨g₁, hg₁⟩ := hX U (h ≫ Limits.prod.fst)
  obtain ⟨g₂, hg₂⟩ := hY U (h ≫ Limits.prod.snd)
  exact ⟨Limits.prod.lift g₁ g₂, by apply Limits.prod.hom_ext <;> simp [hg₁, hg₂]⟩

private lemma isReduced_of_smooth_over_reduced {X Y : Scheme.{u}} (f : X ⟶ Y)
    [Smooth f] [IsReduced Y] : IsReduced X := by
  let 𝒰Y := Y.affineOpenCover
  refine @IsReduced.of_openCover X (𝒰Y.openCover.pullback₁ f) fun i ↦ ?_
  have : IsReduced (Spec (𝒰Y.X i)) :=
    @isReduced_of_isOpenImmersion _ _ (𝒰Y.f i) (𝒰Y.map_prop i) ‹_›
  have : _root_.IsReduced (𝒰Y.X i) := (affine_isReduced_iff (𝒰Y.X i)).mp this
  have : _root_.IsReduced Γ(Spec (𝒰Y.X i), ⊤) :=
    isReduced_of_injective (Scheme.ΓSpecIso (𝒰Y.X i)).hom.hom
      (Scheme.ΓSpecIso (𝒰Y.X i)).commRingCatIsoToRingEquiv.injective
  let 𝒰V := ((𝒰Y.openCover.pullback₁ f).X i).affineOpenCover
  refine @IsReduced.of_openCover _ 𝒰V.openCover fun j ↦ ?_
  let g : Spec (𝒰V.X j) ⟶ Spec (𝒰Y.X i) := 𝒰V.f j ≫ pullback.snd f (𝒰Y.f i)
  have : IsOpenImmersion (𝒰V.f j) := 𝒰V.map_prop j
  have h_snd : Smooth (pullback.snd f (𝒰Y.f i)) := inferInstance
  have hg : Smooth g := MorphismProperty.comp_mem @Smooth _ _ inferInstance h_snd
  let _ : Algebra Γ(Spec (𝒰Y.X i), ⊤) Γ(Spec (𝒰V.X j), ⊤) := g.appTop.hom.toAlgebra
  have : Algebra.Smooth Γ(Spec (𝒰Y.X i), ⊤) Γ(Spec (𝒰V.X j), ⊤) :=
    (HasRingHomProperty.appTop @Smooth g hg).toAlgebra
  have : _root_.IsReduced Γ(Spec (𝒰V.X j), ⊤) :=
    TauCeti.isReduced_of_smooth Γ(Spec (𝒰Y.X i), ⊤) Γ(Spec (𝒰V.X j), ⊤)
  exact isReduced_of_isAffine_isReduced (Spec (𝒰V.X j))

private lemma mvPolynomial_pUnit_eq_C_eval_zero_of_isUnit {R : Type u} [CommRing R]
    [_root_.IsReduced R] {p : MvPolynomial PUnit.{u + 1} R} (hp : IsUnit p) :
    MvPolynomial.C (MvPolynomial.eval (fun _ ↦ 0) p) = p := by
  let e := MvPolynomial.uniqueAlgEquiv R PUnit.{u + 1}
  have hq := (Polynomial.isUnit_iff_coeff_isUnit_isNilpotent).mp (hp.map e.toRingHom)
  have heq : e p = Polynomial.C ((e p).coeff 0) := by
    ext i
    cases i with
    | zero => exact (Polynomial.coeff_C_zero).symm
    | succ n =>
      rw [Polynomial.coeff_C_of_ne_zero (Nat.succ_ne_zero n)]
      exact isNilpotent_iff_eq_zero.mp (hq.2 (n + 1) (Nat.succ_ne_zero n))
  have h0 : MvPolynomial.eval (fun _ ↦ 0) p = (e p).coeff 0 := by
    rw [← Polynomial.eval_C (a := (e p).coeff 0) (x := 0), ← heq]
    have hcomp : (Polynomial.aeval (0 : R)).comp e.toAlgHom =
        MvPolynomial.aeval (R := R) (fun _ : PUnit.{u + 1} ↦ (0 : R)) := by
      ext x; cases x; simp [e]
    exact (AlgHom.congr_fun hcomp p).symm
  rw [h0]
  exact e.injective ((e.commutes _).trans heq.symm)

private lemma isPullback_prod_affineLine {S : Scheme.{u}} (U : SmoothOver S) :
    IsPullback ((SmoothOver.forgetToScheme S).map (Limits.prod.fst :
        U ⨯ SmoothOver.affineLine S ⟶ U))
      ((SmoothOver.forgetToScheme S).map (Limits.prod.snd :
        U ⨯ SmoothOver.affineLine S ⟶ SmoothOver.affineLine S))
      ((SmoothOver.forget S).obj U).hom (𝔸(PUnit.{u + 1}; S) ↘ S) := by
  let _ := SmoothOver.createsBinaryProduct U (SmoothOver.affineLine S)
  let fan : BinaryFan ((SmoothOver.forget S).obj U)
      ((SmoothOver.forget S).obj (SmoothOver.affineLine S)) :=
    BinaryFan.mk ((SmoothOver.forget S).map Limits.prod.fst)
      ((SmoothOver.forget S).map Limits.prod.snd)
  refine Over.isPullback_of_binaryFan_isLimit fan <| IsLimit.ofIsoLimit
    ((IsLimit.postcomposeHomEquiv (diagramIsoPair (pair U (SmoothOver.affineLine S) ⋙
        SmoothOver.forget S)) _).symm
      (isLimitOfPreserves (SmoothOver.forget S) (limit.isLimit _)))
    (Cone.ext (Iso.refl _) (by rintro ⟨_ | _⟩ <;> simp [fan]))

private def a1ChartIso {S : Scheme.{u}} (U : SmoothOver S) {R : CommRingCat.{u}}
    (j : Spec R ⟶ (SmoothOver.forgetToScheme S).obj U) :
    Spec (.of (MvPolynomial PUnit.{u + 1} R)) ≅
      pullback ((SmoothOver.forgetToScheme S).map (Limits.prod.fst :
        U ⨯ SmoothOver.affineLine S ⟶ U)) j :=
  (AffineSpace.SpecIso PUnit.{u + 1} R).symm ≪≫
    ((AffineSpace.isPullback_map (n := PUnit.{u + 1})
        (j ≫ ((SmoothOver.forget S).obj U).hom)).isoIsPullback _ _
      ((IsPullback.of_hasPullback
          ((SmoothOver.forgetToScheme S).map (Limits.prod.fst :
            U ⨯ SmoothOver.affineLine S ⟶ U)) j).paste_horiz
        (isPullback_prod_affineLine U).flip))

private lemma a1ChartIso_snd {S : Scheme.{u}} (U : SmoothOver S) {R : CommRingCat.{u}}
    (j : Spec R ⟶ (SmoothOver.forgetToScheme S).obj U) :
    (a1ChartIso U j).hom ≫ pullback.snd _ j = Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
  dsimp only [a1ChartIso]
  rw [Iso.trans_hom, Category.assoc, IsPullback.isoIsPullback_hom_snd]
  exact AffineSpace.SpecIso_inv_over (n := PUnit.{u + 1}) R

private lemma a1ChartIso_fst_pr1 {S : Scheme.{u}} (U : SmoothOver S) {R : CommRingCat.{u}}
    (j : Spec R ⟶ (SmoothOver.forgetToScheme S).obj U) :
    (a1ChartIso U j).hom ≫ pullback.fst _ j ≫
        (SmoothOver.forgetToScheme S).map (Limits.prod.fst : U ⨯ SmoothOver.affineLine S ⟶ U) =
      Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ j := by
  rw [pullback.condition, ← Category.assoc, a1ChartIso_snd]

private lemma a1ChartIso_zero_comm {S : Scheme.{u}} (U : SmoothOver S) {R : CommRingCat.{u}}
    (j : Spec R ⟶ (SmoothOver.forgetToScheme S).obj U) :
    let pr₁ := (SmoothOver.forgetToScheme S).map (Limits.prod.fst :
      U ⨯ SmoothOver.affineLine S ⟶ U)
    let s₀ := (SmoothOver.forgetToScheme S).map (SmoothOver.a1ZeroSection U)
    let τ : Spec (.of (MvPolynomial PUnit.{u + 1} R)) ⟶
        Spec (.of (MvPolynomial PUnit.{u + 1} R)) :=
      Spec.map (CommRingCat.ofHom (MvPolynomial.C.comp (MvPolynomial.eval (fun _ ↦ 0))))
    τ ≫ (a1ChartIso U j).hom ≫ pullback.fst pr₁ j =
      ((a1ChartIso U j).hom ≫ pullback.fst pr₁ j) ≫ pr₁ ≫ s₀ := by
  intro pr₁ s₀ τ
  have h1 := a1ChartIso_fst_pr1 U j
  have hτC : τ ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) =
      Spec.map (CommRingCat.ofHom MvPolynomial.C) := by
    rw [← Spec.map_comp]; congr 1; ext x; simp
  let uHom : (SmoothOver.forgetToScheme S).obj U ⟶ S := ((SmoothOver.forget S).obj U).hom
  have h2 : (a1ChartIso U j).hom ≫ pullback.fst pr₁ j ≫
      (SmoothOver.forgetToScheme S).map Limits.prod.snd =
      (AffineSpace.SpecIso PUnit.{u + 1} R).inv ≫
        AffineSpace.map PUnit.{u + 1} (j ≫ uHom) := by
    dsimp only [a1ChartIso, uHom]
    rw [Iso.trans_hom, Category.assoc]
    exact congrArg ((AffineSpace.SpecIso PUnit.{u + 1} R).inv ≫ ·)
      (IsPullback.isoIsPullback_hom_fst _ _ _ _)
  have hs0_pr1 : s₀ ≫ pr₁ = 𝟙 ((SmoothOver.forgetToScheme S).obj U) := by
    dsimp only [s₀, pr₁]
    rw [← (SmoothOver.forgetToScheme S).map_comp, SmoothOver.a1ZeroSection_fst,
      (SmoothOver.forgetToScheme S).map_id]
  apply (isPullback_prod_affineLine U).hom_ext
  · calc (τ ≫ (a1ChartIso U j).hom ≫ pullback.fst pr₁ j) ≫ pr₁
        = τ ≫ (a1ChartIso U j).hom ≫ pullback.fst pr₁ j ≫ pr₁ := by
          simp only [Category.assoc]
      _ = (τ ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C)) ≫ j := by
          rw [h1, ← Category.assoc]
      _ = Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ j := by rw [hτC]
      _ = (a1ChartIso U j).hom ≫ pullback.fst pr₁ j ≫ pr₁ := h1.symm
      _ = (a1ChartIso U j).hom ≫ pullback.fst pr₁ j ≫ pr₁ ≫ (s₀ ≫ pr₁) := by
          rw [hs0_pr1, Category.comp_id]
      _ = (((a1ChartIso U j).hom ≫ pullback.fst pr₁ j) ≫ pr₁ ≫ s₀) ≫ pr₁ := by
          simp only [Category.assoc]
  · let pr₂ : (SmoothOver.forgetToScheme S).obj (U ⨯ SmoothOver.affineLine S) ⟶
        𝔸(PUnit.{u + 1}; S) := (SmoothOver.forgetToScheme S).map Limits.prod.snd
    change (τ ≫ (a1ChartIso U j).hom ≫ pullback.fst pr₁ j) ≫ pr₂ =
      (((a1ChartIso U j).hom ≫ pullback.fst pr₁ j) ≫ pr₁ ≫ s₀) ≫ pr₂
    rw [Category.assoc, Category.assoc]
    have h2' : (a1ChartIso U j).hom ≫ pullback.fst pr₁ j ≫ pr₂ =
        (AffineSpace.SpecIso PUnit.{u + 1} R).inv ≫ AffineSpace.map PUnit.{u + 1} (j ≫ uHom) := h2
    rw [h2', Category.assoc, Category.assoc]
    apply AffineSpace.hom_ext
    · have hws : (s₀ ≫ pr₂) ≫ 𝔸(PUnit.{u + 1}; S) ↘ S = uHom := by
        change ((SmoothOver.forgetToScheme S).map (SmoothOver.a1ZeroSection U) ≫
          (SmoothOver.forgetToScheme S).map Limits.prod.snd) ≫ 𝔸(PUnit.{u + 1}; S) ↘ S = uHom
        rw [← (SmoothOver.forgetToScheme S).map_comp]
        exact Over.w ((SmoothOver.forget S).map (SmoothOver.a1ZeroSection U ≫ Limits.prod.snd))
      calc (τ ≫ (AffineSpace.SpecIso PUnit.{u + 1} R).inv ≫
            AffineSpace.map PUnit.{u + 1} (j ≫ uHom)) ≫ 𝔸(PUnit.{u + 1}; S) ↘ S
          = (τ ≫ (AffineSpace.SpecIso PUnit.{u + 1} R).inv ≫
              (𝔸(PUnit.{u + 1}; Spec R) ↘ Spec R)) ≫ j ≫ uHom := by
            simp only [Category.assoc, AffineSpace.map_over]
        _ = (τ ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C)) ≫ j ≫ uHom := by
            rw [AffineSpace.SpecIso_inv_over (n := PUnit.{u + 1}) R]
        _ = (Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ j) ≫ uHom := by
            rw [hτC, Category.assoc]
        _ = ((a1ChartIso U j).hom ≫ pullback.fst pr₁ j ≫ pr₁) ≫ (s₀ ≫ pr₂) ≫
              𝔸(PUnit.{u + 1}; S) ↘ S := by
            rw [h1, hws]
        _ = ((a1ChartIso U j).hom ≫ pullback.fst pr₁ j ≫ pr₁ ≫ s₀ ≫ pr₂) ≫
              𝔸(PUnit.{u + 1}; S) ↘ S := by
            simp only [Category.assoc]
    · rintro ⟨⟩
      have hL : (τ ≫ (AffineSpace.SpecIso PUnit.{u + 1} R).inv ≫
          AffineSpace.map PUnit.{u + 1} (j ≫ uHom)).appTop
            (AffineSpace.coord S PUnit.unit) = 0 := by
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
          CommRingCat.comp_apply, AffineSpace.map_appTop_coord,
          AffineSpace.SpecIso_inv_appTop_coord]
        dsimp only [τ]
        rw [← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
        simp
      have hs0_coord : (s₀ ≫ pr₂).appTop (AffineSpace.coord S PUnit.unit) = 0 := by
        change ((SmoothOver.forgetToScheme S).map (SmoothOver.a1ZeroSection U) ≫
          (SmoothOver.forgetToScheme S).map Limits.prod.snd).appTop
            (AffineSpace.coord S PUnit.unit) = 0
        rw [← (SmoothOver.forgetToScheme S).map_comp]
        exact SmoothOver.a1ZeroSection_snd_appTop_coord U
      have hR : ((a1ChartIso U j).hom ≫ pullback.fst pr₁ j ≫ pr₁ ≫ s₀ ≫ pr₂).appTop
            (AffineSpace.coord S PUnit.unit) = 0 := by
        rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop,
          CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.comp_apply,
          hs0_coord, map_zero, map_zero, map_zero]
      exact hL.trans hR.symm

private lemma isA1RigidOver_basicOpen_prod_linear (k : Type u) [Field k] {ι : Type u} [Fintype ι]
    (α : ι → k) :
    let P : Scheme.{u} := Spec (.of (MvPolynomial ι k))
    let _ : P.Over (Spec (.of k)) := ⟨Spec.map (CommRingCat.ofHom MvPolynomial.C)⟩
    let f : MvPolynomial ι k := ∏ i : ι, (MvPolynomial.X i - MvPolynomial.C (α i))
    let V : P.Opens := P.basicOpen ((Scheme.ΓSpecIso (.of (MvPolynomial ι k))).inv f)
    Scheme.IsA1RigidOver (Spec (.of k)) V.toScheme := by
  intro P _ f V
  let S := Spec (.of k)
  rw [Scheme.isA1RigidOver_iff]
  intro U h
  refine ⟨(SmoothOver.forget S).map (SmoothOver.a1ZeroSection U) ≫ h, ?_⟩
  apply Over.OverMorphism.ext
  apply (cancel_mono V.ι).mp
  let UA := (SmoothOver.forgetToScheme S).obj (U ⨯ SmoothOver.affineLine S)
  let pr₁ : UA ⟶ (SmoothOver.forgetToScheme S).obj U :=
    (SmoothOver.forgetToScheme S).map Limits.prod.fst
  let s₀ : (SmoothOver.forgetToScheme S).obj U ⟶ UA :=
    (SmoothOver.forgetToScheme S).map (SmoothOver.a1ZeroSection U)
  let hP : UA ⟶ P := h.left ≫ V.ι
  have hredU : IsReduced ((SmoothOver.forgetToScheme S).obj U) :=
    @isReduced_of_smooth_over_reduced _ _ ((SmoothOver.forget S).obj U).hom U.prop.1.1.1
      inferInstance
  change pr₁ ≫ s₀ ≫ hP = hP
  apply ext_of_isAffine
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  let 𝒰 := ((SmoothOver.forgetToScheme S).obj U).affineOpenCover
  apply Scheme.OpenCover.ext_elem (𝒰 := 𝒰.openCover.pullback₁ pr₁)
  intro i0
  let i : 𝒰.I₀ := i0
  let R := 𝒰.X i
  have hredR : _root_.IsReduced R := (affine_isReduced_iff R).mp
    (@isReduced_of_isOpenImmersion _ _ (𝒰.f i) (𝒰.map_prop i) hredU)
  let e := a1ChartIso U (𝒰.f i)
  have he_inj : Function.Injective e.hom.appTop := fun a b hab ↦ by
    have h := congrArg e.inv.appTop hab
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      Iso.inv_hom_id, Scheme.Hom.id_appTop, CommRingCat.id_apply, CommRingCat.id_apply] at h
    exact h
  apply he_inj
  let ψ : Spec (.of (MvPolynomial PUnit.{u + 1} R)) ⟶ P :=
    (e.hom ≫ pullback.fst pr₁ (𝒰.f i)) ≫ hP
  let τ : Spec (.of (MvPolynomial PUnit.{u + 1} R)) ⟶
      Spec (.of (MvPolynomial PUnit.{u + 1} R)) :=
    Spec.map (CommRingCat.ofHom (MvPolynomial.C.comp (MvPolynomial.eval (fun _ ↦ 0))))
  suffices hτψ : τ ≫ ψ = ψ by
    have hcomm := a1ChartIso_zero_comm U (𝒰.f i)
    have hL_mor : e.hom ≫ pullback.fst pr₁ (𝒰.f i) ≫ pr₁ ≫ s₀ ≫ hP = τ ≫ ψ := by
      dsimp only [ψ]
      calc e.hom ≫ pullback.fst pr₁ (𝒰.f i) ≫ pr₁ ≫ s₀ ≫ hP
          = ((e.hom ≫ pullback.fst pr₁ (𝒰.f i)) ≫ pr₁ ≫ s₀) ≫ hP := by
              simp only [Category.assoc]
        _ = (τ ≫ e.hom ≫ pullback.fst pr₁ (𝒰.f i)) ≫ hP := by rw [← hcomm]
        _ = τ ≫ (e.hom ≫ pullback.fst pr₁ (𝒰.f i)) ≫ hP := by simp only [Category.assoc]
    have hL : e.hom.appTop ((pullback.fst pr₁ (𝒰.f i)).appTop ((pr₁ ≫ s₀ ≫ hP).appTop x)) =
        (τ ≫ ψ).appTop x := by
      rw [← hL_mor, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]; rfl
    have hR : e.hom.appTop ((pullback.fst pr₁ (𝒰.f i)).appTop (hP.appTop x)) = ψ.appTop x := by
      dsimp only [ψ]; rw [Category.assoc, Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]; rfl
    exact hL.trans (by rw [hτψ]; exact hR.symm)
  let φ : CommRingCat.of (MvPolynomial ι k) ⟶ CommRingCat.of (MvPolynomial PUnit.{u + 1} R) :=
    Spec.preimage ψ
  have hψ : Spec.map φ = ψ := Spec.map_preimage ψ
  rw [← hψ, ← Spec.map_comp]
  congr 1
  have hconst : ∀ c : k,
      MvPolynomial.C (MvPolynomial.eval (fun _ ↦ 0) (φ (MvPolynomial.C c))) =
        φ (MvPolynomial.C c) := by
    intro c
    let uHom : (SmoothOver.forgetToScheme S).obj U ⟶ S := ((SmoothOver.forget S).obj U).hom
    have hc_over : ψ ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) =
        Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ 𝒰.f i ≫ uHom := by
      have hhP : hP ≫ Spec.map (CommRingCat.ofHom MvPolynomial.C) =
          ((SmoothOver.forget S).obj (U ⨯ SmoothOver.affineLine S)).hom := by
        change (h.left ≫ V.ι) ≫ (P ↘ S) = _; rw [Category.assoc]; exact Over.w h
      have hpr : pr₁ ≫ uHom = ((SmoothOver.forget S).obj (U ⨯ SmoothOver.affineLine S)).hom :=
        Over.w ((SmoothOver.forget S).map Limits.prod.fst)
      have hch : e.hom ≫ pullback.fst pr₁ (𝒰.f i) ≫ pr₁ =
          Spec.map (CommRingCat.ofHom MvPolynomial.C) ≫ 𝒰.f i := a1ChartIso_fst_pr1 U (𝒰.f i)
      dsimp only [ψ]
      rw [Category.assoc, hhP, ← hpr, ← Category.assoc]
      exact (congrArg (· ≫ uHom) (by rw [Category.assoc]; exact hch)).trans (Category.assoc _ _ _)
    let ρ : CommRingCat.of k ⟶ R := Spec.preimage (𝒰.f i ≫ uHom)
    have heq : CommRingCat.ofHom MvPolynomial.C ≫ φ = ρ ≫ CommRingCat.ofHom MvPolynomial.C := by
      apply Spec.map_injective
      have hL : Spec.map (CommRingCat.ofHom MvPolynomial.C ≫ φ) =
          Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := PUnit.{u + 1}))) ≫ 𝒰.f i ≫ uHom := by
        rw [Spec.map_comp, hψ]; exact hc_over
      have hR : Spec.map (ρ ≫ CommRingCat.ofHom (MvPolynomial.C (σ := PUnit.{u + 1}))) =
          Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := PUnit.{u + 1}))) ≫ 𝒰.f i ≫ uHom :=
        (Spec.map_comp ρ _).trans (congrArg (Spec.map _ ≫ ·) (Spec.map_preimage (𝒰.f i ≫ uHom)))
      exact hL.trans hR.symm
    have hval : φ (MvPolynomial.C c) = MvPolynomial.C (ρ c) :=
      congrArg (fun g : CommRingCat.of k ⟶ CommRingCat.of (MvPolynomial PUnit.{u + 1} R) ↦ g c) heq
    rw [hval, MvPolynomial.eval_C]
  apply CommRingCat.hom_ext
  apply MvPolynomial.ringHom_ext
  · exact hconst
  · intro j
    have hunitf : IsUnit (φ f) := by
      have hψunit : IsUnit (ψ.appTop ((Scheme.ΓSpecIso _).inv f)) := by
        let hLeft : UA ⟶ V.toScheme := h.left
        have hfac : ψ.appTop ((Scheme.ΓSpecIso _).inv f) =
            (e.hom ≫ pullback.fst pr₁ (𝒰.f i) ≫ hLeft).appTop
              (V.ι.appTop ((Scheme.ΓSpecIso _).inv f)) := by
          have hmor : ψ = (e.hom ≫ pullback.fst pr₁ (𝒰.f i) ≫ hLeft) ≫ V.ι := by
            change (e.hom ≫ pullback.fst pr₁ (𝒰.f i)) ≫ hLeft ≫ V.ι = _
            simp only [Category.assoc]
          rw [hmor, Scheme.Hom.comp_appTop, CommRingCat.comp_apply]
        have hVunit : IsUnit (V.ι.appTop ((Scheme.ΓSpecIso _).inv f)) := by
          have hle : V.ι ''ᵁ ⊤ ≤ V := by simp [Scheme.Opens.opensRange_ι]
          have hres : V.ι.appTop ((Scheme.ΓSpecIso _).inv f) =
              P.presheaf.map (homOfLE hle).op
                (P.presheaf.map (homOfLE le_top).op ((Scheme.ΓSpecIso _).inv f)) := by
            rw [Scheme.Opens.ι_appTop, ← CommRingCat.comp_apply, ← Functor.map_comp]; rfl
          rw [hres]
          exact (P.toRingedSpace.isUnit_res_basicOpen ((Scheme.ΓSpecIso _).inv f)).map _
        rw [hfac]; exact hVunit.map _
      have hφeq : φ f = (Scheme.ΓSpecIso _).hom (ψ.appTop ((Scheme.ΓSpecIso _).inv f)) := by
        rw [← hψ, ← CommRingCat.comp_apply, Scheme.ΓSpecIso_naturality, CommRingCat.comp_apply,
          Iso.inv_hom_id_apply]
      rw [hφeq]; exact hψunit.map _
    have hunitj : IsUnit (φ (MvPolynomial.X j - MvPolynomial.C (α j))) :=
      isUnit_of_dvd_unit
        (map_dvd φ.hom (Finset.dvd_prod_of_mem (fun k ↦ MvPolynomial.X k - MvPolynomial.C (α k))
          (Finset.mem_univ j))) hunitf
    have hfix := mvPolynomial_pUnit_eq_C_eval_zero_of_isUnit hunitj
    change MvPolynomial.C (MvPolynomial.eval (fun _ ↦ 0) (φ (MvPolynomial.X j))) =
      φ (MvPolynomial.X j)
    rw [map_sub, map_sub, map_sub] at hfix
    have hadd := congrArg (· + φ (MvPolynomial.C (α j))) hfix
    rw [hconst (α j), sub_add_cancel, sub_add_cancel] at hadd
    exact hadd

/-- Over any field $k$, the multiplicative group scheme $\mathbb{G}_{m, k}$ is
$\mathbb{A}^1$-rigid in `SmoothOver (Spec (.of k))`. -/
theorem SmoothOver.isA1Rigid_multiplicativeGroup_field (k : Type u) [Field k] :
    IsA1Rigid (multiplicativeGroup (Spec (.of k))) := by
  let S := Spec (.of k)
  let P : Scheme.{u} := Spec (.of (MvPolynomial PUnit.{u + 1} k))
  let _ : P.Over S := ⟨Spec.map (CommRingCat.ofHom MvPolynomial.C)⟩
  let f : MvPolynomial PUnit.{u + 1} k := ∏ i : PUnit.{u + 1}, (MvPolynomial.X i - MvPolynomial.C 0)
  let D : P.Opens := P.basicOpen ((Scheme.ΓSpecIso (.of (MvPolynomial PUnit.{u + 1} k))).inv f)
  have hrigidD : Scheme.IsA1RigidOver S D.toScheme :=
    isA1RigidOver_basicOpen_prod_linear k (ι := PUnit.{u + 1}) (fun _ ↦ 0)
  let e : 𝔸(PUnit.{u + 1}; S) ≅ P := AffineSpace.SpecIso PUnit.{u + 1} (.of k)
  let G := (𝔸(PUnit.{u + 1}; S)).basicOpen (AffineSpace.coord S PUnit.unit)
  have hpre : e.hom ⁻¹ᵁ D = G := by
    have hf : f = MvPolynomial.X PUnit.unit := by simp [f]
    have he_inv_inj : Function.Injective e.inv.appTop := fun a b hab ↦ by
      have h := congrArg e.hom.appTop hab
      rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
        Iso.hom_inv_id, Scheme.Hom.id_appTop, CommRingCat.id_apply, CommRingCat.id_apply] at h
      exact h
    have happ : e.hom.appTop ((Scheme.ΓSpecIso _).inv f) = AffineSpace.coord S PUnit.unit := by
      apply he_inv_inj
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, Iso.inv_hom_id,
        Scheme.Hom.id_appTop, CommRingCat.id_apply, hf]
      exact (AffineSpace.SpecIso_inv_appTop_coord (n := PUnit.{u + 1}) (.of k) PUnit.unit).symm
    dsimp only [D, G]; rw [Scheme.preimage_basicOpen_top, happ]
  let eqIso : G.toScheme ≅ (e.hom ⁻¹ᵁ D).toScheme :=
    IsOpenImmersion.isoOfRangeEq G.ι (e.hom ⁻¹ᵁ D).ι
      (by rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι, hpre])
  let emb : G.toScheme ⟶ D.toScheme := eqIso.hom ≫ (e.hom ∣_ D)
  have hemb_ι : emb ≫ D.ι = G.ι ≫ e.hom := by
    dsimp only [emb]
    rw [Category.assoc, morphismRestrict_ι, ← Category.assoc,
      IsOpenImmersion.isoOfRangeEq_hom_fac]
  have hemb_over : emb.IsOver S := by
    constructor
    have he_over : e.hom ≫ (P ↘ S) = 𝔸(PUnit.{u + 1}; S) ↘ S := by
      have hinv : e.inv ≫ (𝔸(PUnit.{u + 1}; S) ↘ S) = P ↘ S :=
        AffineSpace.SpecIso_inv_over (n := PUnit.{u + 1}) (.of k)
      rw [← hinv, ← Category.assoc, Iso.hom_inv_id, Category.id_comp]
    calc emb ≫ (D.toScheme ↘ S)
        = (emb ≫ D.ι) ≫ (P ↘ S) := by rw [Category.assoc]; rfl
      _ = G.ι ≫ e.hom ≫ (P ↘ S) := by rw [hemb_ι, Category.assoc]
      _ = G.ι ≫ (𝔸(PUnit.{u + 1}; S) ↘ S) := by rw [he_over]
      _ = G.toScheme ↘ S := comp_over G.ι S
  have : Mono (emb ≫ D.ι) := hemb_ι.symm ▸ inferInstance
  have : Mono emb := mono_of_mono emb D.ι
  have hrigidG : Scheme.IsA1RigidOver S G.toScheme := Scheme.isA1RigidOver_of_mono emb hrigidD
  exact (isA1Rigid_iff_isA1RigidOver (multiplicativeGroup S)).mpr hrigidG

/-- **Local $\mathbb{A}^1$-rigidity (Local nature).** Every scheme `X` locally of finite type over
a field `k` admits a basis of $\mathbb{A}^1$-rigid open neighborhoods at every point: for every
`x : X` and every open `W : X.Opens` with `x ∈ W`, there exists an open neighborhood `V : X.Opens`
with `x ∈ V`, `V ≤ W`, and `Scheme.IsA1RigidOver (Spec (.of k)) V.toScheme`. -/
theorem Scheme.exists_isA1RigidOver_open_mem_of_locallyOfFiniteType (k : Type u) [Field k]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] [LocallyOfFiniteType (X ↘ Spec (.of k))]
    (x : X) (W : X.Opens) (hx : x ∈ W) :
    ∃ V : X.Opens, x ∈ V ∧ V ≤ W ∧ Scheme.IsA1RigidOver (Spec (.of k)) V.toScheme := by
  classical
  obtain ⟨_, ⟨U0, hU, rfl⟩, hxU, hUW⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
  let U : X.Opens := U0
  have hU_lft : LocallyOfFiniteType (U.toScheme ↘ Spec (.of k)) := by
    rw [← comp_over U.ι (Spec (.of k))]; infer_instance
  have hU_aff : IsAffine U.toScheme := hU
  let R := Γ(U.toScheme, ⊤)
  let _ : Algebra k R :=
    ((Scheme.ΓSpecIso (.of k)).inv ≫ (U.toScheme ↘ Spec (.of k)).appTop).hom.toAlgebra
  have hft : Algebra.FiniteType k R := by
    rw [← RingHom.finiteType_algebraMap]
    change ((Scheme.ΓSpecIso (.of k)).inv ≫ (U.toScheme ↘ Spec (.of k)).appTop).hom.FiniteType
    rw [CommRingCat.hom_comp]
    exact RingHom.FiniteType.comp
      (HasRingHomProperty.appTop @LocallyOfFiniteType (U.toScheme ↘ Spec (.of k)) hU_lft)
      (RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (.of k)).symm.commRingCatIsoToRingEquiv.surjective)
  obtain ⟨n, φ₀, hφ₀_surj⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp hft
  let φ : MvPolynomial (ULift.{u} (Fin n)) k →ₐ[k] R :=
    MvPolynomial.aeval (fun j : ULift.{u} (Fin n) ↦ φ₀ (MvPolynomial.X j.down))
  have hφ_surj : Function.Surjective φ := fun r ↦ by
    obtain ⟨p, rfl⟩ := hφ₀_surj r
    refine ⟨MvPolynomial.rename ULift.up p, ?_⟩
    have : φ.toRingHom.comp (MvPolynomial.rename ULift.up).toRingHom = φ₀.toRingHom := by
      apply MvPolynomial.ringHom_ext <;> intro c <;> simp [φ]
    exact congrFun (congrArg DFunLike.coe this) p
  let P : Scheme.{u} := Spec (.of (MvPolynomial (ULift.{u} (Fin n)) k))
  let _ : P.Over (Spec (.of k)) := ⟨Spec.map (CommRingCat.ofHom MvPolynomial.C)⟩
  let i : U.toScheme ⟶ P := U.toScheme.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom φ.toRingHom)
  have hi_over : i.IsOver (Spec (.of k)) := by
    constructor
    have hcomp : CommRingCat.ofHom MvPolynomial.C ≫ CommRingCat.ofHom φ.toRingHom =
        (Scheme.ΓSpecIso (.of k)).inv ≫ (U.toScheme ↘ Spec (.of k)).appTop := by
      ext c; exact φ.commutes c
    have hspec : Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom MvPolynomial.C) =
        Spec.map (U.toScheme ↘ Spec (.of k)).appTop ≫ Spec.map (Scheme.ΓSpecIso (.of k)).inv := by
      rw [← Spec.map_comp, hcomp, Spec.map_comp]
    calc i ≫ (P ↘ Spec (.of k))
        = U.toScheme.isoSpec.hom ≫ (Spec.map (CommRingCat.ofHom φ.toRingHom) ≫
            Spec.map (CommRingCat.ofHom MvPolynomial.C)) := by
          dsimp only [i]; rw [Category.assoc]; rfl
      _ = U.toScheme.isoSpec.hom ≫ (Spec.map (U.toScheme ↘ Spec (.of k)).appTop ≫
            Spec.map (Scheme.ΓSpecIso (.of k)).inv) := congrArg (U.toScheme.isoSpec.hom ≫ ·) hspec
      _ = (U.toScheme ↘ Spec (.of k)) ≫ (Spec (.of k)).isoSpec.hom ≫
            Spec.map (Scheme.ΓSpecIso (.of k)).inv := by rw [Scheme.isoSpec_hom_naturality_assoc]
      _ = U.toScheme ↘ Spec (.of k) := by
          rw [Scheme.isoSpec_Spec_hom, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id,
            Category.comp_id]
  have hi_closed : IsClosedImmersion i := by
    have h2 : IsClosedImmersion (Spec.map (CommRingCat.ofHom φ.toRingHom)) :=
      IsClosedImmersion.spec_of_surjective _ hφ_surj
    exact @IsClosedImmersion.comp _ _ _ U.toScheme.isoSpec.hom _ inferInstance h2
  let xU : U.toScheme := ⟨x, hxU⟩
  let q : PrimeSpectrum (MvPolynomial (ULift.{u} (Fin n)) k) := i xU
  let α : ULift.{u} (Fin n) → k := fun j ↦ if MvPolynomial.X j ∈ q.asIdeal then 1 else 0
  let f : MvPolynomial (ULift.{u} (Fin n)) k :=
    ∏ j : ULift.{u} (Fin n), (MvPolynomial.X j - MvPolynomial.C (α j))
  have hf_notMem : f ∉ q.asIdeal := by
    rw [q.isPrime.prod_mem_iff]; push Not
    intro j _
    by_cases hX : MvPolynomial.X j ∈ q.asIdeal
    · simp only [α, hX, ↓reduceIte, map_one]
      intro hsub
      exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
        (by simpa using q.asIdeal.sub_mem hX hsub) isUnit_one)
    · simpa only [α, hX, ↓reduceIte, map_zero, sub_zero] using hX
  let D : P.Opens := P.basicOpen ((Scheme.ΓSpecIso _).inv f)
  have hqD : i xU ∈ D := by
    change q ∈ P.basicOpen ((Scheme.ΓSpecIso _).inv f)
    rw [AlgebraicGeometry.basicOpen_eq_of_affine]
    exact hf_notMem
  let V' : U.toScheme.Opens := i ⁻¹ᵁ D
  let V : X.Opens := U.ι ''ᵁ V'
  refine ⟨V, ⟨xU, hqD, rfl⟩, le_trans (by rintro _ ⟨u, _, rfl⟩; exact u.2) hUW, ?_⟩
  have hrangeV : Set.range (V'.ι ≫ U.ι) = Set.range V.ι := by
    rw [Scheme.Hom.comp_base, TopCat.coe_comp, Set.range_comp, Scheme.Opens.range_ι,
      Scheme.Opens.range_ι]; rfl
  let eV : V.toScheme ≅ V'.toScheme := (IsOpenImmersion.isoOfRangeEq (V'.ι ≫ U.ι) V.ι hrangeV).symm
  let res : V'.toScheme ⟶ D.toScheme := i ∣_ D
  have : Mono res := by
    have : IsClosedImmersion res := by dsimp only [res]; infer_instance
    infer_instance
  let emb : V.toScheme ⟶ D.toScheme := eV.hom ≫ res
  have hemb_over : emb.IsOver (Spec (.of k)) := by
    constructor
    have heV : eV.hom ≫ V'.ι ≫ U.ι = V.ι :=
      IsOpenImmersion.isoOfRangeEq_inv_fac (V'.ι ≫ U.ι) V.ι hrangeV
    calc emb ≫ (D.toScheme ↘ Spec (.of k))
        = eV.hom ≫ (res ≫ D.ι) ≫ (P ↘ Spec (.of k)) := by
          dsimp only [emb]; rw [Category.assoc, Category.assoc]; rfl
      _ = eV.hom ≫ V'.ι ≫ (i ≫ (P ↘ Spec (.of k))) := by rw [morphismRestrict_ι, Category.assoc]
      _ = eV.hom ≫ V'.ι ≫ (U.toScheme ↘ Spec (.of k)) := by rw [comp_over i]
      _ = (eV.hom ≫ V'.ι ≫ U.ι) ≫ (X ↘ Spec (.of k)) := by
          rw [← comp_over U.ι, Category.assoc, Category.assoc]
      _ = V.toScheme ↘ Spec (.of k) := by rw [heV, comp_over V.ι]
  exact Scheme.isA1RigidOver_of_mono emb (isA1RigidOver_basicOpen_prod_linear k α)

/-! ### 2. $\mathbb{A}^1$-Chain Connected Component Presheaf and Sheaves -/

namespace SmoothOver

/-- Elementary $\mathbb{A}^1$-homotopy step on `F(U)`: sections `a, b : F(U)` connected by a
single section `h : F(U ⨯ 𝔸¹_S)` with `σ₀(h) = a` and `σ₁(h) = b`. -/
def a1ChainStep {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v) (U : SmoothOver S)
    (a b : F.obj (op U)) : Prop :=
  ∃ h : F.obj (op (U ⨯ affineLine S)),
    F.map (a1ZeroSection U).op h = a ∧ F.map (a1OneSection U).op h = b

/-- Characterization of `SmoothOver.a1ChainStep`. -/
@[grind =]
theorem a1ChainStep_iff {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v) (U : SmoothOver S)
    (a b : F.obj (op U)) :
    a1ChainStep F U a b ↔
      ∃ h : F.obj (op (U ⨯ affineLine S)),
        F.map (a1ZeroSection U).op h = a ∧ F.map (a1OneSection U).op h = b := Iff.rfl

/-- The $\mathbb{A}^1$-chain equivalence relation on `F(U)`: the equivalence relation generated by
`σ₀(h) ~ σ₁(h)` for all `h : F(U ⨯ 𝔸¹_S)`. -/
def a1ChainRel {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v) (U : SmoothOver S) :
    F.obj (op U) → F.obj (op U) → Prop :=
  Relation.EqvGen (a1ChainStep F U)

/-- Definitional unfolding of `SmoothOver.a1ChainRel`. -/
theorem a1ChainRel_def {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v) (U : SmoothOver S) :
    a1ChainRel F U = Relation.EqvGen (a1ChainStep F U) := rfl

/-- The setoid on `F(U)` determined by `a1ChainRel F U`. -/
def a1ChainSetoid {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v) (U : SmoothOver S) :
    Setoid (F.obj (op U)) where
  r := a1ChainRel F U
  iseqv := Relation.EqvGen.is_equivalence _

/-- Functoriality of `a1ChainRel` under pullback along `f : V ⟶ U` in `SmoothOver S`. -/
theorem a1ChainRel_map {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v)
    {U V : SmoothOver S} (f : V ⟶ U) {a b : F.obj (op U)} (h : a1ChainRel F U a b) :
    a1ChainRel F V (F.map f.op a) (F.map f.op b) := by
  induction h with
  | rel _ _ hxy =>
    obtain ⟨z, rfl, rfl⟩ := hxy
    refine Relation.EqvGen.rel _ _ ⟨F.map (Limits.prod.map f (𝟙 (affineLine S))).op z, ?_, ?_⟩
    · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        a1ZeroSection_naturality]
    · rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        a1OneSection_naturality]
  | refl _ => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2

/-- The $\mathbb{A}^1$-chain connected component presheaf $\mathcal{S}^{\mathrm{pre}}(F)$
sending `U : SmoothOver S` to `F(U) / a1ChainRel F U`. -/
def chainPresheaf {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v) :
    (SmoothOver S)ᵒᵖ ⥤ Type v where
  obj U := Quotient (a1ChainSetoid F U.unop)
  map {U V} f := TypeCat.ofHom <|
    Quotient.lift (fun a ↦ Quotient.mk (a1ChainSetoid F V.unop) (F.map f a))
      (fun _ _ hab ↦ Quotient.sound (a1ChainRel_map F f.unop hab))
  map_id U := by ext x; refine Quotient.inductionOn x fun _ ↦ by simp
  map_comp f g := by ext x; refine Quotient.inductionOn x fun _ ↦ by simp

/-- The canonical quotient map $F \to \mathcal{S}^{\mathrm{pre}}(F)$. -/
def toChainPresheaf {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v) :
    F ⟶ chainPresheaf F where
  app U := TypeCat.ofHom (Quotient.mk (a1ChainSetoid F U.unop))
  naturality _ _ _ := rfl

/-- `toChainPresheaf F` is componentwise surjective. -/
theorem toChainPresheaf_surjective {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v)
    (U : SmoothOver S) : Function.Surjective ((toChainPresheaf F).app (op U)) :=
  Quotient.mk_surjective

/-- Two sections in `F(U)` have the same image in `(chainPresheaf F)(U)` if and only if they are
related by `a1ChainRel F U`. -/
theorem toChainPresheaf_eq_iff {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v)
    (U : SmoothOver S) (a b : F.obj (op U)) :
    (toChainPresheaf F).app (op U) a = (toChainPresheaf F).app (op U) b ↔
      a1ChainRel F U a b :=
  Quotient.eq (r := a1ChainSetoid F U)

/-- Two sections connected by an $\mathbb{A}^1$-homotopy become equal in
$\mathcal{S}^{\mathrm{pre}}(F)(U)$. -/
theorem chainPresheaf_map_eq_of_homotopy {S : Scheme.{u}} (F : (SmoothOver S)ᵒᵖ ⥤ Type v)
    (U : SmoothOver S) (h : F.obj (op (U ⨯ affineLine S))) :
    (toChainPresheaf F).app (op U) (F.map (a1ZeroSection U).op h) =
      (toChainPresheaf F).app (op U) (F.map (a1OneSection U).op h) :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨h, rfl, rfl⟩)

/-- Universal descent of a presheaf morphism `α : F ⟶ G` killing $\mathbb{A}^1$-homotopies to
`chainPresheaf F ⟶ G`. -/
def chainPresheafDesc {S : Scheme.{u}} {F G : (SmoothOver S)ᵒᵖ ⥤ Type v} (α : F ⟶ G)
    (hα : ∀ (U : SmoothOver S) (h : F.obj (op (U ⨯ affineLine S))),
      α.app (op U) (F.map (a1ZeroSection U).op h) =
        α.app (op U) (F.map (a1OneSection U).op h)) :
    chainPresheaf F ⟶ G where
  app U := TypeCat.ofHom <|
    Quotient.lift (fun a ↦ α.app U a) (fun _ _ (hab : a1ChainRel F U.unop _ _) ↦ by
      induction hab with
      | rel _ _ hxy => obtain ⟨z, rfl, rfl⟩ := hxy; exact hα U.unop z
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)
  naturality U V f := by
    ext x; refine Quotient.inductionOn x fun a ↦
      congrArg (fun η : F.obj U ⟶ G.obj V ↦ η a) (α.naturality f)

@[simp]
theorem toChainPresheaf_comp_chainPresheafDesc {S : Scheme.{u}}
    {F G : (SmoothOver S)ᵒᵖ ⥤ Type v} (α : F ⟶ G)
    (hα : ∀ (U : SmoothOver S) (h : F.obj (op (U ⨯ affineLine S))),
      α.app (op U) (F.map (a1ZeroSection U).op h) =
        α.app (op U) (F.map (a1OneSection U).op h)) :
    toChainPresheaf F ≫ chainPresheafDesc α hα = α := by
  ext U a; rfl

/-- Universal property of $\mathcal{S}^{\mathrm{pre}}(F)$ as the presheaf coequalizer of the
$0$- and $1$-section maps. -/
theorem chainPresheaf_desc {S : Scheme.{u}} {F G : (SmoothOver S)ᵒᵖ ⥤ Type v} (α : F ⟶ G)
    (hα : ∀ (U : SmoothOver S) (h : F.obj (op (U ⨯ affineLine S))),
      α.app (op U) (F.map (a1ZeroSection U).op h) =
        α.app (op U) (F.map (a1OneSection U).op h)) :
    ∃! β : chainPresheaf F ⟶ G, toChainPresheaf F ≫ β = α := by
  refine ⟨chainPresheafDesc α hα, toChainPresheaf_comp_chainPresheafDesc α hα, fun β hβ ↦ ?_⟩
  ext U x
  obtain ⟨a, rfl⟩ := toChainPresheaf_surjective F U.unop x
  exact congrArg (fun η : F ⟶ G ↦ η.app U a) hβ

/-- If `F` is $\mathbb{A}^1$-invariant, then `toChainPresheaf F : F ⟶ chainPresheaf F` is an
isomorphism. -/
theorem isIso_toChainPresheaf_of_isA1Invariant {S : Scheme.{u}}
    {F : (SmoothOver S)ᵒᵖ ⥤ Type v} (hF : IsA1Invariant F) :
    IsIso (toChainPresheaf F) := by
  have : ∀ U, IsIso ((toChainPresheaf F).app U) := fun U ↦ by
    rw [isIso_iff_bijective]
    refine ⟨fun a b hab ↦ ?_, toChainPresheaf_surjective F U.unop⟩
    have hrel : a1ChainRel F U.unop a b := Quotient.exact hab
    clear hab
    induction hrel with
    | rel _ _ hxy =>
      obtain ⟨z, rfl, rfl⟩ := hxy
      exact hF.map_a1ZeroSection_eq_a1OneSection U.unop z
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  exact NatIso.isIso_of_isIso_app (toChainPresheaf F)

/-- Every `X : SmoothOver S` represents a Nisnevich sheaf in
`Sheaf (smoothNisnevichTopology S) (Type (u + 1))` since `smoothNisnevichTopology S` is
subcanonical. -/
def yonedaSheaf {S : Scheme.{u}} (X : SmoothOver S) :
    Sheaf (smoothNisnevichTopology S) (Type (u + 1)) :=
  (smoothNisnevichTopology S).uliftYoneda.{u + 1}.obj X

/-- Definitional unfolding of `SmoothOver.yonedaSheaf X`. -/
theorem yonedaSheaf_def {S : Scheme.{u}} (X : SmoothOver S) :
    yonedaSheaf X = (smoothNisnevichTopology S).uliftYoneda.{u + 1}.obj X := rfl

/-- The $\mathbb{A}^1$-chain connected component sheaf
$\mathcal{S}(F) = a_{\mathrm{Nis}}(\mathcal{S}^{\mathrm{pre}}(F))$ in
`Sheaf (smoothNisnevichTopology S) (Type (u + 1))`. -/
def chainSheaf {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    Sheaf (smoothNisnevichTopology S) (Type (u + 1)) :=
  (presheafToSheaf (smoothNisnevichTopology S) (Type (u + 1))).obj (chainPresheaf F.obj)

/-- Definitional unfolding of `SmoothOver.chainSheaf`. -/
theorem chainSheaf_def {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    chainSheaf F =
      (presheafToSheaf (smoothNisnevichTopology S) (Type (u + 1))).obj (chainPresheaf F.obj) := rfl

/-- The canonical morphism $F \to \mathcal{S}(F)$ in
`Sheaf (smoothNisnevichTopology S) (Type (u + 1))`. -/
def toChainSheaf {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    F ⟶ chainSheaf F :=
  Sheaf.homEquiv.symm
    (toChainPresheaf F.obj ≫ toSheafify (smoothNisnevichTopology S) (chainPresheaf F.obj))

/-- Underlying presheaf morphism of `SmoothOver.toChainSheaf F`. -/
theorem toChainSheaf_hom_eq {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    (toChainSheaf F).hom =
      toChainPresheaf F.obj ≫ toSheafify (smoothNisnevichTopology S) (chainPresheaf F.obj) := rfl

/-- Two sections of a sheaf `F` connected by an $\mathbb{A}^1$-homotopy become equal in
$\mathcal{S}(F)(U)$. -/
theorem toChainSheaf_map_eq_of_homotopy {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (U : SmoothOver S)
    (h : F.obj.obj (op (U ⨯ affineLine S))) :
    (toChainSheaf F).hom.app (op U) (F.obj.map (a1ZeroSection U).op h) =
      (toChainSheaf F).hom.app (op U) (F.obj.map (a1OneSection U).op h) :=
  congrArg ((toSheafify (smoothNisnevichTopology S) (chainPresheaf F.obj)).app (op U))
    (chainPresheaf_map_eq_of_homotopy F.obj U h)

/-- The canonical morphism `toChainSheaf F : F ⟶ chainSheaf F` is an epimorphism of sheaves. -/
instance epi_toChainSheaf {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    Epi (toChainSheaf F) := by
  refine ⟨fun {G} f g hfg ↦ Sheaf.hom_ext ?_⟩
  let f' : sheafify (smoothNisnevichTopology S) (chainPresheaf F.obj) ⟶ G.obj := f.hom
  let g' : sheafify (smoothNisnevichTopology S) (chainPresheaf F.obj) ⟶ G.obj := g.hom
  have hcomp : toChainPresheaf F.obj ≫
      (toSheafify (smoothNisnevichTopology S) (chainPresheaf F.obj) ≫ f') =
      toChainPresheaf F.obj ≫
      (toSheafify (smoothNisnevichTopology S) (chainPresheaf F.obj) ≫ g') := by
    have h0 : (toChainPresheaf F.obj ≫ toSheafify _ _) ≫ f' =
        (toChainPresheaf F.obj ≫ toSheafify _ _) ≫ g' := congrArg (fun η : F ⟶ G ↦ η.hom) hfg
    simpa only [Category.assoc] using h0
  have : ∀ U, Epi ((toChainPresheaf F.obj).app U) :=
    fun U ↦ (epi_iff_surjective _).mpr (toChainPresheaf_surjective F.obj U.unop)
  have : Epi (toChainPresheaf F.obj) := NatTrans.epi_of_epi_app (toChainPresheaf F.obj)
  have hsh : toSheafify (smoothNisnevichTopology S) (chainPresheaf F.obj) ≫ f' =
      toSheafify (smoothNisnevichTopology S) (chainPresheaf F.obj) ≫ g' :=
    (cancel_epi (toChainPresheaf F.obj)).mp hcomp
  exact (sheafifyLift_unique (smoothNisnevichTopology S) _ G.property f' hsh).trans
    (sheafifyLift_unique (smoothNisnevichTopology S) _ G.property g' rfl).symm

/-- Universal descent of a sheaf morphism `α : F ⟶ G` killing $\mathbb{A}^1$-homotopies to
`chainSheaf F ⟶ G`. -/
def chainSheafDesc {S : Scheme.{u}}
    {F G : Sheaf (smoothNisnevichTopology S) (Type (u + 1))} (α : F ⟶ G)
    (hα : ∀ (U : SmoothOver S) (h : F.obj.obj (op (U ⨯ affineLine S))),
      α.hom.app (op U) (F.obj.map (a1ZeroSection U).op h) =
        α.hom.app (op U) (F.obj.map (a1OneSection U).op h)) :
    chainSheaf F ⟶ G :=
  Sheaf.homEquiv.symm
    (sheafifyLift (smoothNisnevichTopology S) (chainPresheafDesc α.hom hα) G.property)

@[simp]
theorem toChainSheaf_comp_chainSheafDesc {S : Scheme.{u}}
    {F G : Sheaf (smoothNisnevichTopology S) (Type (u + 1))} (α : F ⟶ G)
    (hα : ∀ (U : SmoothOver S) (h : F.obj.obj (op (U ⨯ affineLine S))),
      α.hom.app (op U) (F.obj.map (a1ZeroSection U).op h) =
        α.hom.app (op U) (F.obj.map (a1OneSection U).op h)) :
    toChainSheaf F ≫ chainSheafDesc α hα = α := by
  apply Sheaf.hom_ext
  change toChainPresheaf F.obj ≫ toSheafify (smoothNisnevichTopology S) (chainPresheaf F.obj) ≫
    sheafifyLift (smoothNisnevichTopology S) (chainPresheafDesc α.hom hα) G.property = α.hom
  rw [toSheafify_sheafifyLift, toChainPresheaf_comp_chainPresheafDesc]

/-- Universal property of $\mathcal{S}(F)$ as the sheaf coequalizer of the $0$- and $1$-section
maps. -/
theorem chainSheaf_desc {S : Scheme.{u}}
    {F G : Sheaf (smoothNisnevichTopology S) (Type (u + 1))} (α : F ⟶ G)
    (hα : ∀ (U : SmoothOver S) (h : F.obj.obj (op (U ⨯ affineLine S))),
      α.hom.app (op U) (F.obj.map (a1ZeroSection U).op h) =
        α.hom.app (op U) (F.obj.map (a1OneSection U).op h)) :
    ∃! β : chainSheaf F ⟶ G, toChainSheaf F ≫ β = α :=
  ⟨chainSheafDesc α hα, toChainSheaf_comp_chainSheafDesc α hα, fun _ hβ ↦
    (cancel_epi (toChainSheaf F)).mp (hβ.trans (toChainSheaf_comp_chainSheafDesc α hα).symm)⟩

/-- If a Nisnevich sheaf `F` is $\mathbb{A}^1$-invariant, then `toChainSheaf F` is an
isomorphism. -/
theorem isIso_toChainSheaf_of_isA1Invariant {S : Scheme.{u}}
    {F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))} (hF : IsA1Invariant F.obj) :
    IsIso (toChainSheaf F) := by
  refine ⟨⟨chainSheafDesc (𝟙 F) (fun U h ↦ hF.map_a1ZeroSection_eq_a1OneSection U h),
    toChainSheaf_comp_chainSheafDesc (𝟙 F) _, ?_⟩⟩
  apply (cancel_epi (toChainSheaf F)).mp
  rw [← Category.assoc, toChainSheaf_comp_chainSheafDesc, Category.id_comp, Category.comp_id]

/-- The $n$-th iterate $\mathcal{S}^n(F)$ of the $\mathbb{A}^1$-chain component sheaf functor. -/
def chainSheafIter {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    ℕ → Sheaf (smoothNisnevichTopology S) (Type (u + 1))
  | 0 => F
  | n + 1 => chainSheaf (chainSheafIter F n)

@[simp] theorem chainSheafIter_zero {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) : chainSheafIter F 0 = F := rfl

@[simp] theorem chainSheafIter_succ {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (n : ℕ) :
    chainSheafIter F (n + 1) = chainSheaf (chainSheafIter F n) := rfl

/-- The transition morphism $\mathcal{S}^n(F) \to \mathcal{S}^{n+1}(F)$. -/
def chainSheafStep {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1)))
    (n : ℕ) : chainSheafIter F n ⟶ chainSheafIter F (n + 1) :=
  toChainSheaf (chainSheafIter F n)

/-- Definitional expansion of `SmoothOver.chainSheafStep`. -/
theorem chainSheafStep_eq {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1)))
    (n : ℕ) : chainSheafStep F n = toChainSheaf (chainSheafIter F n) := rfl

/-- The canonical morphism $F \to \mathcal{S}^n(F)$ obtained by composing `n` chain steps. -/
def toChainSheafIter {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    (n : ℕ) → F ⟶ chainSheafIter F n
  | 0 => 𝟙 F
  | n + 1 => toChainSheafIter F n ≫ chainSheafStep F n

@[simp] theorem toChainSheafIter_zero {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) : toChainSheafIter F 0 = 𝟙 F := rfl

@[simp] theorem toChainSheafIter_succ {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (n : ℕ) :
    toChainSheafIter F (n + 1) = toChainSheafIter F n ≫ chainSheafStep F n := rfl

/-- Transition morphisms $\mathcal{S}^m(F) \to \mathcal{S}^n(F)$ for $m \le n$. -/
def chainSheafTransition {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    ∀ {m n : ℕ}, m ≤ n → (chainSheafIter F m ⟶ chainSheafIter F n)
  | _, 0, h => eqToHom (by rw [Nat.eq_zero_of_le_zero h])
  | m, n + 1, h =>
    if hlt : m ≤ n then chainSheafTransition F hlt ≫ chainSheafStep F n
    else eqToHom (by rw [Nat.le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hlt))])

theorem chainSheafTransition_refl {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (n : ℕ) :
    chainSheafTransition F (le_refl n) = 𝟙 (chainSheafIter F n) := by
  cases n with
  | zero => dsimp [chainSheafTransition]; exact eqToHom_refl _ _
  | succ n =>
    unfold chainSheafTransition; split_ifs with h
    · exact False.elim (Nat.not_succ_le_self n h)
    · exact eqToHom_refl _ _

theorem chainSheafTransition_le_succ {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (n : ℕ) :
    chainSheafTransition F (Nat.le_succ n) = chainSheafStep F n := by
  simp only [chainSheafTransition, le_refl, ↓reduceDIte, chainSheafTransition_refl,
    Category.id_comp]

theorem chainSheafTransition_comp {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) {l m n : ℕ}
    (h1 : l ≤ m) (h2 : m ≤ n) :
    chainSheafTransition F h1 ≫ chainSheafTransition F h2 =
      chainSheafTransition F (le_trans h1 h2) := by
  induction n with
  | zero =>
    obtain rfl : m = 0 := Nat.eq_zero_of_le_zero h2
    obtain rfl : l = 0 := Nat.eq_zero_of_le_zero h1
    change eqToHom _ ≫ eqToHom _ = eqToHom _; exact eqToHom_trans _ _
  | succ n ih =>
    by_cases hm : m ≤ n
    · have hl : l ≤ n := le_trans h1 hm
      simp only [chainSheafTransition, hm, hl, ↓reduceDIte, ← Category.assoc, ih hm]
    · obtain rfl : m = n + 1 := Nat.le_antisymm h2 (Nat.succ_le_of_lt (Nat.lt_of_not_ge hm))
      rw [chainSheafTransition_refl, Category.comp_id]

theorem chainSheafTransition_zero_eq_toChainSheafIter {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (n : ℕ) :
    chainSheafTransition F (Nat.zero_le n) = toChainSheafIter F n := by
  induction n with
  | zero => exact chainSheafTransition_refl F 0
  | succ n ih =>
    simp only [chainSheafTransition, Nat.zero_le, ↓reduceDIte, ih, toChainSheafIter_succ]; rfl

/-- The sequential diagram $n \mapsto \mathcal{S}^n(F)$ in
`Sheaf (smoothNisnevichTopology S) (Type (u + 1))`. -/
def chainSheafDiagram {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    ℕ ⥤ Sheaf (smoothNisnevichTopology S) (Type (u + 1)) where
  obj := chainSheafIter F
  map f := chainSheafTransition F (leOfHom f)
  map_id n := chainSheafTransition_refl F n
  map_comp f g := (chainSheafTransition_comp F (leOfHom f) (leOfHom g)).symm

@[simp] theorem chainSheafDiagram_obj {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (n : ℕ) :
    (chainSheafDiagram F).obj n = chainSheafIter F n := rfl

@[simp] theorem chainSheafDiagram_map {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) {m n : ℕ} (f : m ⟶ n) :
    (chainSheafDiagram F).map f = chainSheafTransition F (leOfHom f) := rfl

/-- The $\mathbb{A}^1$-chain limit sheaf $\mathcal{L}(F) = \varinjlim_n \mathcal{S}^n(F)$. -/
def a1LimitSheaf {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    Sheaf (smoothNisnevichTopology S) (Type (u + 1)) :=
  Limits.colimit (chainSheafDiagram F)

/-- Definitional unfolding of `SmoothOver.a1LimitSheaf`. -/
theorem a1LimitSheaf_def {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    a1LimitSheaf F = Limits.colimit (chainSheafDiagram F) := rfl

/-- The canonical colimit injection $\mathcal{S}^n(F) \to \mathcal{L}(F)$. -/
def chainSheafIterToA1Limit {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1)))
    (n : ℕ) : chainSheafIter F n ⟶ a1LimitSheaf F :=
  Limits.colimit.ι (chainSheafDiagram F) n

/-- Definitional unfolding of `SmoothOver.chainSheafIterToA1Limit`. -/
theorem chainSheafIterToA1Limit_def {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (n : ℕ) :
    chainSheafIterToA1Limit F n = Limits.colimit.ι (chainSheafDiagram F) n := rfl

@[reassoc (attr := simp)] theorem chainSheafTransition_comp_chainSheafIterToA1Limit {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) {m n : ℕ} (h : m ≤ n) :
    chainSheafTransition F h ≫ chainSheafIterToA1Limit F n = chainSheafIterToA1Limit F m :=
  Limits.colimit.w (chainSheafDiagram F) (homOfLE h)

@[reassoc (attr := simp)] theorem chainSheafStep_comp_chainSheafIterToA1Limit {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (n : ℕ) :
    chainSheafStep F n ≫ chainSheafIterToA1Limit F (n + 1) = chainSheafIterToA1Limit F n := by
  rw [← chainSheafTransition_le_succ, chainSheafTransition_comp_chainSheafIterToA1Limit]

/-- The canonical morphism $F \to \mathcal{L}(F)$. -/
def toA1LimitSheaf {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    F ⟶ a1LimitSheaf F := chainSheafIterToA1Limit F 0

/-- Definitional expansion of `SmoothOver.toA1LimitSheaf`. -/
theorem toA1LimitSheaf_eq {S : Scheme.{u}} (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) :
    toA1LimitSheaf F = chainSheafIterToA1Limit F 0 := rfl

@[reassoc (attr := simp)] theorem toChainSheafIter_comp_chainSheafIterToA1Limit {S : Scheme.{u}}
    (F : Sheaf (smoothNisnevichTopology S) (Type (u + 1))) (n : ℕ) :
    toChainSheafIter F n ≫ chainSheafIterToA1Limit F n = toA1LimitSheaf F := by
  rw [← chainSheafTransition_zero_eq_toChainSheafIter, toA1LimitSheaf_eq]
  exact chainSheafTransition_comp_chainSheafIterToA1Limit F (Nat.zero_le n)

/-- An object `X : SmoothOver S` is **$\mathbb{A}^1$-chain connected** if
$\mathcal{S}(h_X) \to \ast$ is an isomorphism in the category of Nisnevich sheaves. -/
def IsA1ChainConnected {S : Scheme.{u}} (X : SmoothOver S) : Prop :=
  IsIso (Limits.terminal.from (chainSheaf (yonedaSheaf X)))

/-- Definitional unfolding of `SmoothOver.IsA1ChainConnected`. -/
theorem isA1ChainConnected_def {S : Scheme.{u}} (X : SmoothOver S) :
    IsA1ChainConnected X = IsIso (Limits.terminal.from (chainSheaf (yonedaSheaf X))) := rfl

/-! ### 3. Domain-Authentic Positive and Negative Witnesses over Fields and $\mathbb{Q}$ -/

/-- **Positive $\mathbb{A}^1$-rigidity witness over $\mathbb{Q}$.** The multiplicative group scheme
$\mathbb{G}_{m, \mathbb{Q}}$ is $\mathbb{A}^1$-rigid. -/
theorem isA1Rigid_multiplicativeGroup_rat : IsA1Rigid (multiplicativeGroup (Spec (.of ℚ))) :=
  isA1Rigid_multiplicativeGroup_field ℚ

/-- **Negative $\mathbb{A}^1$-rigidity witness over any field.** The affine line $\mathbb{A}^1_k$
is not $\mathbb{A}^1$-rigid. -/
theorem not_isA1Rigid_affineLine_field (k : Type u) [Field k] :
    ¬ IsA1Rigid (affineLine (Spec (.of k))) := by
  let S := Spec (.of k); rw [isA1Rigid_iff]; intro hrigid
  obtain ⟨g, hg⟩ := hrigid (base S) (Limits.prod.snd : base S ⨯ affineLine S ⟶ affineLine S)
  have h01 : a1SectionZero S = a1SectionOne S := by
    have h0 := congrArg (a1ZeroSection (base S) ≫ ·) hg
    have h1 := congrArg (a1OneSection (base S) ≫ ·) hg
    rw [← Category.assoc, a1ZeroSection_fst, Category.id_comp, a1ZeroSection_snd] at h0
    rw [← Category.assoc, a1OneSection_fst, Category.id_comp, a1OneSection_snd] at h1
    rw [(isTerminalBase S).hom_ext ((isTerminalBase S).from (base S)) (𝟙 (base S)),
      Category.id_comp] at h0 h1
    exact h0.symm.trans h1
  have h01' : AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 S) (fun _ ↦ 0) =
      AffineSpace.homOfVector (n := PUnit.{u + 1}) (𝟙 S) (fun _ ↦ 1) :=
    congrArg (forgetToScheme S).map h01
  have hcoord := congrArg (fun m ↦ m.appTop (AffineSpace.coord S PUnit.unit)) h01'
  rw [AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord] at hcoord
  have h01k : (0 : k) = 1 := by
    have := congrArg (Scheme.ΓSpecIso (.of k)).hom hcoord
    rw [map_zero, map_one] at this; exact this
  exact zero_ne_one h01k

/-- **Negative $\mathbb{A}^1$-rigidity witness over $\mathbb{Q}$.** The affine line
$\mathbb{A}^1_{\mathbb{Q}}$ is not $\mathbb{A}^1$-rigid. -/
theorem not_isA1Rigid_affineLine_rat : ¬ IsA1Rigid (affineLine (Spec (.of ℚ))) :=
  not_isA1Rigid_affineLine_field ℚ

/-- **Positive $\mathbb{A}^1$-chain-connectedness witness.** Over any base scheme $S$, the affine
line $\mathbb{A}^1_S$ is $\mathbb{A}^1$-chain connected. -/
theorem isA1ChainConnected_affineLine (S : Scheme.{u}) : IsA1ChainConnected (affineLine S) := by
  let F := yonedaSheaf (affineLine S)
  let z0 (U : (SmoothOver S)ᵒᵖ) : F.obj.obj U :=
    ULift.up ((isTerminalBase S).from U.unop ≫ a1SectionZero S)
  let s : Limits.terminal (Sheaf (smoothNisnevichTopology S) (Type (u + 1))) ⟶ chainSheaf F :=
    ⟨{ app := fun U ↦ TypeCat.ofHom fun _ ↦ (toChainSheaf F).hom.app U (z0 U)
       naturality := fun U V f ↦ by
         ext _
         have hnat := congrArg (fun η ↦ η (z0 U)) ((toChainSheaf F).hom.naturality f)
         change (toChainSheaf F).hom.app V (z0 V) =
           ((chainSheaf F).obj.map f) ((toChainSheaf F).hom.app U (z0 U))
         refine (congrArg ((toChainSheaf F).hom.app V) ?_).trans hnat
         change ULift.up ((isTerminalBase S).from V.unop ≫ a1SectionZero S) =
           ULift.up (f.unop ≫ (isTerminalBase S).from U.unop ≫ a1SectionZero S)
         rw [← Category.assoc, (isTerminalBase S).hom_ext
           (f.unop ≫ (isTerminalBase S).from U.unop) ((isTerminalBase S).from V.unop)] }⟩
  refine ⟨⟨s, ?_, Limits.terminal.hom_ext _ _⟩⟩
  apply (cancel_epi (toChainSheaf F)).mp; rw [Category.comp_id]
  apply Sheaf.hom_ext; ext U ⟨f⟩
  let g : U.unop ⟶ U.unop ⨯ affineLine S := Limits.prod.lift (𝟙 U.unop) f
  let h : U.unop ⨯ affineLine S ⟶ affineLine S :=
    Limits.prod.map g (𝟙 (affineLine S)) ≫ a1MulHomotopy U.unop ≫ Limits.prod.snd
  have h0 : a1ZeroSection U.unop ≫ h = (isTerminalBase S).from U.unop ≫ a1SectionZero S := by
    dsimp only [h]
    rw [← Category.assoc, ← Category.assoc, ← a1ZeroSection_naturality, Category.assoc,
      Category.assoc, a1ZeroSection_comp_a1MulHomotopy_assoc, a1ZeroSection_snd]
    dsimp only [g]; rw [Limits.prod.lift_fst_assoc, Category.id_comp]
  have h1 : a1OneSection U.unop ≫ h = f := by
    dsimp only [h]
    rw [← Category.assoc, ← Category.assoc, ← a1OneSection_naturality, Category.assoc,
      Category.assoc, a1OneSection_comp_a1MulHomotopy_assoc]
    exact Limits.prod.lift_snd (𝟙 U.unop) f
  have hhom := toChainSheaf_map_eq_of_homotopy F U.unop (ULift.up h)
  change (toChainSheaf F).hom.app U (ULift.up (a1ZeroSection U.unop ≫ h)) =
    (toChainSheaf F).hom.app U (ULift.up (a1OneSection U.unop ≫ h)) at hhom
  rw [h0, h1] at hhom; exact hhom

/-- **Negative $\mathbb{A}^1$-chain-connectedness witness over $\mathbb{Q}$.** The multiplicative
group scheme $\mathbb{G}_{m, \mathbb{Q}}$ is not $\mathbb{A}^1$-chain connected. -/
theorem not_isA1ChainConnected_multiplicativeGroup_rat :
    ¬ IsA1ChainConnected (multiplicativeGroup (Spec (.of ℚ))) := by
  let S := Spec (.of ℚ); let Gm := multiplicativeGroup S; intro hconn
  have hrigid : IsA1Rigid Gm := isA1Rigid_multiplicativeGroup_rat
  have hinv : IsA1Invariant (yonedaSheaf Gm).obj := fun U ↦
    ⟨fun ⟨x⟩ ⟨y⟩ hxy ↦ congrArg ULift.up ((hrigid U).1 (congrArg ULift.down hxy)),
      fun ⟨y⟩ ↦ let ⟨x, hx⟩ := (hrigid U).2 y; ⟨ULift.up x, congrArg ULift.up hx⟩⟩
  have : IsIso (toChainSheaf (yonedaSheaf Gm)) := isIso_toChainSheaf_of_isA1Invariant hinv
  have : IsIso (Limits.terminal.from (chainSheaf (yonedaSheaf Gm))) := hconn
  let φ : yonedaSheaf Gm ⟶ Limits.terminal _ :=
    toChainSheaf (yonedaSheaf Gm) ≫ Limits.terminal.from (chainSheaf (yonedaSheaf Gm))
  have hT : IsTerminal (yonedaSheaf Gm) := IsTerminal.ofIso Limits.terminalIsTerminal (asIso φ).symm
  have hsub : ∀ f g : base S ⟶ Gm, f = g := fun f g ↦ by
    have hmap : (smoothNisnevichTopology S).uliftYoneda.{1}.map f =
        (smoothNisnevichTopology S).uliftYoneda.{1}.map g := hT.hom_ext _ _
    have happ := congrArg (fun η ↦ (η.hom.app (op (base S)) (ULift.up (𝟙 (base S)))).down) hmap
    change 𝟙 (base S) ≫ f = 𝟙 (base S) ≫ g at happ
    rw [Category.id_comp, Category.id_comp] at happ; exact happ
  let G := (𝔸(PUnit.{1}; S)).basicOpen (AffineSpace.coord S PUnit.unit)
  let ιG : (forgetToScheme S).obj Gm ⟶ 𝔸(PUnit.{1}; S) :=
    (forgetToScheme S).map (multiplicativeGroupι S)
  have : IsOpenImmersion ιG := inferInstanceAs (IsOpenImmersion G.ι)
  let mkPt (c : Γ(S, ⊤)) (hc : IsUnit c) :
      { m : base S ⟶ Gm // (forgetToScheme S).map m ≫ ιG =
        AffineSpace.homOfVector (n := PUnit.{1}) (𝟙 S) (fun _ ↦ c) } :=
    let f := AffineSpace.homOfVector (n := PUnit.{1}) (𝟙 S) (fun _ ↦ c)
    have hrange : Set.range f ⊆ Set.range ιG := by
      change Set.range f ⊆ Set.range G.ι; rw [Scheme.Opens.range_ι]; rintro _ ⟨x, rfl⟩
      have hpre : f ⁻¹ᵁ G = ⊤ := by
        dsimp only [G]; rw [Scheme.preimage_basicOpen_top, AffineSpace.homOfVector_appTop_coord]
        exact Scheme.basicOpen_of_isUnit _ hc
      exact (SetLike.ext_iff.mp hpre x).mpr trivial
    let l : S ⟶ (forgetToScheme S).obj Gm := IsOpenImmersion.lift ιG f hrange
    ⟨homMk l (by
      have hw : ιG ≫ (𝔸(PUnit.{1}; S) ↘ S) = ((forget S).obj Gm).hom :=
        Over.w ((forget S).map (multiplicativeGroupι S))
      change l ≫ ((forget S).obj Gm).hom = 𝟙 S
      rw [← hw, ← Category.assoc, IsOpenImmersion.lift_fac]
      exact AffineSpace.homOfVector_over _ _),
      IsOpenImmersion.lift_fac ιG f hrange⟩
  let p1 := mkPt 1 isUnit_one; let pm1 := mkPt (-1) isUnit_one.neg
  have hf12 := p1.2.symm.trans
    ((congrArg (fun m ↦ (forgetToScheme S).map m ≫ ιG) (hsub p1.1 pm1.1)).trans pm1.2)
  have hcoord : (1 : Γ(S, ⊤)) = -1 := by
    have h1 := AffineSpace.homOfVector_appTop_coord (n := PUnit.{1}) (𝟙 S)
      (fun _ ↦ (1 : Γ(S, ⊤))) PUnit.unit
    have h2 := AffineSpace.homOfVector_appTop_coord (n := PUnit.{1}) (𝟙 S)
      (fun _ ↦ (-1 : Γ(S, ⊤))) PUnit.unit
    exact h1.symm.trans ((congrArg (fun m ↦ m.appTop (AffineSpace.coord S PUnit.unit)) hf12).trans
      h2)
  have h1m1 : (1 : ℚ) = -1 := by
    simpa [map_one, map_neg] using congrArg (Scheme.ΓSpecIso (.of ℚ)).hom hcoord
  exact absurd h1m1 (by decide)

end SmoothOver

end AlgebraicGeometry
