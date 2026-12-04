module

public import Mathlib.CategoryTheory.MorphismProperty.Descent
public import Mathlib.CategoryTheory.Sites.Hypercover.Subcanonical
public import Mathlib.LinearAlgebra.Complex.Module
public import TauCeti.AlgebraicGeometry.Sites.Nisnevich.Basic

import PaperLib.AlgebraicGeometry.Cover.Refinement
import Mathlib.AlgebraicGeometry.Morphisms.FlatDescent

/-!
# Subcanonical Cover Gluing, Monomorphism Descent, and Locally Split Morphisms

This module develops subcanonical cover amalgamation, relative $S$-morphism descent,
universe-polymorphic subcanonical descent of monomorphisms, isomorphisms, and pullback squares,
morphisms splitting along an indexed family, the characterization of isomorphisms as subcanonically
locally split monomorphisms, and `[Nontrivial]` sharpness and fppf/fpqc-splitting witnesses on
polynomial spectra:

1. **Subcanonical `0`-Hypercover Amalgamation (`CategoryTheory.Precoverage.ZeroHypercover`)**:
   Restriction along a subcanonical `0`-hypercover $\mathcal{U}$ (in any index universe $w$) gives
   `ZeroHypercover.homEquiv`, preserving $\mathrm{id}_X$ (`ZeroHypercover.glueMorphisms_f`,
   `ZeroHypercover.homEquiv_id`) and postcomposition (`ZeroHypercover.glueMorphisms_comp`,
   `ZeroHypercover.homEquiv_comp`).
2. **Universe-Polymorphic Subcanonical Descent (`CategoryTheory.Precoverage.ZeroHypercover`)**:
   Along arbitrary $J$-covers $\mathcal{U}$ (in any index universe $w$) for a base-change-stable
   subcanonical precoverage $J$, monomorphisms, isomorphisms, and pullback squares descend
   (`ZeroHypercover.mono_iff_forall_pullback_snd`, `ZeroHypercover.isIso_iff_forall_pullback_snd`,
   `ZeroHypercover.isPullback_iff_forall_zeroHypercover`,
   `ZeroHypercover.instIsLocalAtTargetMonomorphisms`).
3. **Morphisms Splitting Along a Family (`CategoryTheory.PreZeroHypercover.IsSplitAlong`)**:
   Splitting along $\mathcal{U}$ is equivalent to every projection $X \times_S U_i \to U_i$ being a
   split epimorphism (`PreZeroHypercover.isSplitAlong_iff_forall_isSplitEpi_pullback_snd`), is
   contravariant along refinements (`PreZeroHypercover.IsSplitAlong.of_hom`), is stable under base
   change (`PreZeroHypercover.IsSplitAlong.pullback₁`), and characterizes isomorphisms among
   monomorphisms on subcanonical covers (`ZeroHypercover.isIso_iff_mono_and_isSplitAlong`).
4. **Relative $S$-Scheme Descent and Subcanonical Topologies on `Scheme.{u}`**:
   On `Scheme.{u}`, amalgamation specializes to `Scheme.Cover.homEquiv`, relative $S$-morphism
   locality `Scheme.Cover.isOver_iff_of_cover`, `Scheme.Cover.overHomEquiv`, and
   `Scheme.Cover.overCatHomEquiv` (`Scheme.Cover.glueMorphismsOver`), together with cover descent
   across the fpqc, pro-étale, fppf, étale, Nisnevich, and Zariski precoverages, single-morphism
   fpqc descent, and fpqc/fppf `DescendsAlong` for monomorphisms.
5. **Sharpness and fppf/fpqc-Splitting Witnesses on Polynomial Spectra**:
   `AlgebraicGeometry.codiagSpecRatPoly` on $\mathrm{Spec}(\mathbb{Q}[X])$ splits along every
   indexed family yet is not a monomorphism, while `AlgebraicGeometry.specComplexOverRealPoly` on
   $\mathrm{Spec}(\mathbb{C}[X]) \to \mathrm{Spec}(\mathbb{R}[X])$ splits along its singleton
   fppf/fpqc cover yet admits no global section and is neither a monomorphism nor an isomorphism.

## Main declarations

- `CategoryTheory.Precoverage.ZeroHypercover.homEquiv`,
  `CategoryTheory.Precoverage.ZeroHypercover.glueMorphisms_f`,
  `CategoryTheory.Precoverage.ZeroHypercover.glueMorphisms_comp`: subcanonical amalgamation.
- `CategoryTheory.Precoverage.ZeroHypercover.mono_iff_forall_pullback_snd`,
  `CategoryTheory.Precoverage.ZeroHypercover.instIsLocalAtTargetMonomorphisms`,
  `CategoryTheory.Precoverage.ZeroHypercover.isIso_iff_forall_pullback_snd`,
  `CategoryTheory.Precoverage.ZeroHypercover.isPullback_iff_forall_zeroHypercover`:
  universe-polymorphic subcanonical descent of `Mono`, `IsIso`, and `IsPullback`.
- `CategoryTheory.PreZeroHypercover.IsSplitAlong`,
  `CategoryTheory.PreZeroHypercover.IsSplitAlong.sectionHom`,
  `CategoryTheory.Precoverage.ZeroHypercover.isIso_iff_mono_and_isSplitAlong`: local splitting and
  characterization of isomorphisms as locally split monomorphisms.
- `AlgebraicGeometry.Scheme.Cover.homEquiv`, `AlgebraicGeometry.Scheme.Cover.isOver_iff_of_cover`,
  `AlgebraicGeometry.Scheme.Cover.overHomEquiv`, `AlgebraicGeometry.Scheme.Cover.glueMorphismsOver`,
  `AlgebraicGeometry.Scheme.Cover.overCatHomEquiv`,
  `AlgebraicGeometry.instDescendsAlongMonomorphismsFpqc`: relative $S$-scheme descent and
  subcanonical scheme topologies.
- `AlgebraicGeometry.codiagSpecRatPoly`, `AlgebraicGeometry.specComplexOverRealPoly`:
  `[Nontrivial]` polynomial-spectrum witnesses.
-/

@[expose] public section

universe w w' v u

namespace CategoryTheory

open Limits

/-! ### 1. Subcanonical `0`-Hypercover Amalgamation and Universe-Polymorphic Descent -/

namespace Precoverage.ZeroHypercover

section Gluing

variable {C : Type u} [Category.{v} C] {J : Precoverage C} [J.toGrothendieck.Subcanonical]
  {X : C} (𝒰 : ZeroHypercover.{w} J X) [𝒰.HasPullbacks]

/-- Gluing the covering legs `𝒰.f` along a subcanonical `0`-hypercover `𝒰` recovers `𝟙 X`. -/
@[simp]
theorem glueMorphisms_f : 𝒰.glueMorphisms 𝒰.f (fun _ _ ↦ pullback.condition) = 𝟙 X :=
  𝒰.hom_ext fun i ↦ by rw [𝒰.f_glueMorphisms, Category.comp_id]

/-- Gluing along a subcanonical `0`-hypercover commutes with postcomposition by `g : Y ⟶ Z`. -/
@[reassoc]
theorem glueMorphisms_comp {Y Z : C} (f : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Y)
    (hf : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ f i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ f j)
    (g : Y ⟶ Z) :
    𝒰.glueMorphisms f hf ≫ g =
      𝒰.glueMorphisms (fun i ↦ f i ≫ g) (fun i j ↦ by rw [reassoc_of% (hf i j)]) :=
  𝒰.hom_ext fun i ↦ by rw [← Category.assoc, 𝒰.f_glueMorphisms, 𝒰.f_glueMorphisms]

/-- Restriction along a `0`-hypercover `𝒰` for a subcanonical precoverage `J` defines an
equivalence between morphisms `X ⟶ Y` and overlap-compatible families `∀ i : 𝒰.I₀, 𝒰.X i ⟶ Y`. -/
noncomputable def homEquiv (Y : C) :
    (X ⟶ Y) ≃ {g : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Y //
      ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j} where
  toFun f := ⟨fun i ↦ 𝒰.f i ≫ f, fun _ _ ↦ by rw [pullback.condition_assoc]⟩
  invFun g := 𝒰.glueMorphisms g.1 g.2
  left_inv f := 𝒰.hom_ext fun i ↦ by rw [𝒰.f_glueMorphisms]
  right_inv g := Subtype.ext <| funext fun i ↦ 𝒰.f_glueMorphisms g.1 g.2 i

/-- Definitional unfolding of `Precoverage.ZeroHypercover.homEquiv`. -/
theorem homEquiv_def (Y : C) : 𝒰.homEquiv Y =
    { toFun := fun f ↦ ⟨fun i ↦ 𝒰.f i ≫ f, fun _ _ ↦ by rw [pullback.condition_assoc]⟩
      invFun := fun g ↦ 𝒰.glueMorphisms g.1 g.2
      left_inv := fun f ↦ 𝒰.hom_ext fun i ↦ by rw [𝒰.f_glueMorphisms]
      right_inv := fun g ↦ Subtype.ext <| funext fun i ↦ 𝒰.f_glueMorphisms g.1 g.2 i } := rfl

/-- Forward evaluation of `Precoverage.ZeroHypercover.homEquiv` at cover index `i`. -/
@[simp, grind =]
theorem homEquiv_apply_coe (Y : C) (f : X ⟶ Y) (i : 𝒰.I₀) :
    (𝒰.homEquiv Y f).1 i = 𝒰.f i ≫ f := rfl

/-- Inverse evaluation of `Precoverage.ZeroHypercover.homEquiv` via `glueMorphisms`. -/
@[simp, grind =]
theorem homEquiv_symm_apply (Y : C)
    (g : {g : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Y //
      ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j}) :
    (𝒰.homEquiv Y).symm g = 𝒰.glueMorphisms g.1 g.2 := rfl

/-- Under `ZeroHypercover.homEquiv`, `𝟙 X` corresponds to the covering legs `𝒰.f`. -/
theorem homEquiv_id : 𝒰.homEquiv X (𝟙 X) = ⟨𝒰.f, fun _ _ ↦ pullback.condition⟩ := by ext i; simp

/-- `ZeroHypercover.homEquiv` commutes with postcomposition along any morphism `h : Y ⟶ Z`. -/
theorem homEquiv_comp {Y Z : C} (f : X ⟶ Y) (h : Y ⟶ Z) :
    (𝒰.homEquiv Z (f ≫ h)).1 = fun i ↦ (𝒰.homEquiv Y f).1 i ≫ h := by ext i; simp

end Gluing

section Descent

variable {C : Type u} [Category.{v} C] [Limits.HasPullbacks C]
  {J : Precoverage C} [J.IsStableUnderBaseChange] [J.toGrothendieck.Subcanonical]

/-- Universe-polymorphic subcanonical descent of monomorphisms: if `pullback.snd f (𝒰.f i)` is a
monomorphism for every leg of `𝒰 : ZeroHypercover.{w} J Y` (in an arbitrary index universe `w`),
then `f : X ⟶ Y` is a monomorphism. -/
theorem mono_of_pullback_snd {X Y : C} {f : X ⟶ Y} (𝒰 : ZeroHypercover.{w} J Y)
    (H : ∀ i : 𝒰.I₀, Mono (pullback.snd f (𝒰.f i))) : Mono f where
  right_cancellation {Z} g₁ g₂ hg := by
    refine (𝒰.pullback₁ (g₁ ≫ f)).hom_ext fun (i : 𝒰.I₀) ↦ ?_
    change pullback.fst (g₁ ≫ f) (𝒰.f i) ≫ g₁ = pullback.fst (g₁ ≫ f) (𝒰.f i) ≫ g₂
    let l₁ : pullback (g₁ ≫ f) (𝒰.f i) ⟶ pullback f (𝒰.f i) :=
      pullback.lift (pullback.fst (g₁ ≫ f) (𝒰.f i) ≫ g₁) (pullback.snd (g₁ ≫ f) (𝒰.f i))
        (by rw [Category.assoc, pullback.condition])
    let l₂ : pullback (g₁ ≫ f) (𝒰.f i) ⟶ pullback f (𝒰.f i) :=
      pullback.lift (pullback.fst (g₁ ≫ f) (𝒰.f i) ≫ g₂) (pullback.snd (g₁ ≫ f) (𝒰.f i))
        (by rw [Category.assoc, ← hg, pullback.condition])
    have hl : l₁ = l₂ := by
      have := H i; rw [← cancel_mono (pullback.snd f (𝒰.f i))]; simp [l₁, l₂]
    simpa [l₁, l₂] using hl =≫ pullback.fst f (𝒰.f i)

/-- `f : X ⟶ Y` is a monomorphism if and only if `pullback.snd f (𝒰.f i)` is a monomorphism for
every leg of `𝒰 : ZeroHypercover.{w} J Y`. -/
theorem mono_iff_forall_pullback_snd {X Y : C} {f : X ⟶ Y} (𝒰 : ZeroHypercover.{w} J Y) :
    Mono f ↔ ∀ i : 𝒰.I₀, Mono (pullback.snd f (𝒰.f i)) :=
  ⟨fun _ _ ↦ inferInstance, 𝒰.mono_of_pullback_snd⟩

/-- Symmetric `pullback.fst` form of subcanonical monomorphism descent along `𝒰`. -/
theorem mono_of_pullback_fst {X Y : C} {f : X ⟶ Y} (𝒰 : ZeroHypercover.{w} J Y)
    (H : ∀ i : 𝒰.I₀, Mono (pullback.fst (𝒰.f i) f)) : Mono f :=
  𝒰.mono_of_pullback_snd fun i ↦ by
    have := H i; rw [← pullbackSymmetry_hom_comp_fst f (𝒰.f i)]; exact mono_comp _ _

/-- Symmetric `pullback.fst` equivalence for subcanonical monomorphism descent along `𝒰`. -/
theorem mono_iff_forall_pullback_fst {X Y : C} {f : X ⟶ Y} (𝒰 : ZeroHypercover.{w} J Y) :
    Mono f ↔ ∀ i : 𝒰.I₀, Mono (pullback.fst (𝒰.f i) f) :=
  ⟨fun _ _ ↦ inferInstance, 𝒰.mono_of_pullback_fst⟩

/-- If `J` is a base-change-stable precoverage whose generated Grothendieck topology is
subcanonical, then monomorphisms are local at the target with respect to `J`. -/
instance instIsLocalAtTargetMonomorphisms : (MorphismProperty.monomorphisms C).IsLocalAtTarget J :=
  .mk_of_isStableUnderBaseChange fun f 𝒰 H ↦ (MorphismProperty.monomorphisms.iff f).mpr <|
    𝒰.mono_of_pullback_snd fun i ↦ (MorphismProperty.monomorphisms.iff _).mp (H i)

/-- Universe-polymorphic subcanonical descent of isomorphisms: if `pullback.snd f (𝒰.f i)` is an
isomorphism for every leg of `𝒰 : ZeroHypercover.{w} J Y` (in an arbitrary index universe `w`),
then `f : X ⟶ Y` is an isomorphism. -/
theorem isIso_of_pullback_snd {X Y : C} {f : X ⟶ Y} (𝒰 : ZeroHypercover.{w} J Y)
    (H : ∀ i : 𝒰.I₀, IsIso (pullback.snd f (𝒰.f i))) : IsIso f := by
  let sec (i : 𝒰.I₀) : 𝒰.X i ⟶ X :=
    @inv _ _ _ _ (pullback.snd f (𝒰.f i)) (H i) ≫ pullback.fst f (𝒰.f i)
  have hsec_comp (i : 𝒰.I₀) : sec i ≫ f = 𝒰.f i := by have := H i; simp [sec, pullback.condition]
  have hcompat (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ sec i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ sec j := by
    have := H j
    let ψ : pullback (𝒰.f i) (𝒰.f j) ⟶ pullback f (𝒰.f j) :=
      pullback.lift (pullback.fst (𝒰.f i) (𝒰.f j) ≫ sec i) (pullback.snd (𝒰.f i) (𝒰.f j))
        (by rw [Category.assoc, hsec_comp, pullback.condition])
    have hψ : ψ = pullback.snd (𝒰.f i) (𝒰.f j) ≫ inv (pullback.snd f (𝒰.f j)) := by
      rw [← cancel_mono (pullback.snd f (𝒰.f j))]; simp [ψ]
    simpa [ψ, sec] using hψ =≫ pullback.fst f (𝒰.f j)
  let s : Y ⟶ X := 𝒰.glueMorphisms sec hcompat
  refine ⟨⟨s, ?_, ?_⟩⟩
  · refine (𝒰.pullback₁ f).hom_ext fun (i : 𝒰.I₀) ↦ ?_
    have := H i
    change pullback.fst f (𝒰.f i) ≫ (f ≫ s) = pullback.fst f (𝒰.f i) ≫ 𝟙 X
    rw [← Category.assoc, pullback.condition, Category.assoc, 𝒰.f_glueMorphisms]; simp [sec]
  · exact 𝒰.hom_ext fun i ↦ by rw [← Category.assoc, 𝒰.f_glueMorphisms, hsec_comp, Category.comp_id]

/-- `f : X ⟶ Y` is an isomorphism if and only if `pullback.snd f (𝒰.f i)` is an isomorphism for
every leg of `𝒰 : ZeroHypercover.{w} J Y`. -/
theorem isIso_iff_forall_pullback_snd {X Y : C} {f : X ⟶ Y} (𝒰 : ZeroHypercover.{w} J Y) :
    IsIso f ↔ ∀ i : 𝒰.I₀, IsIso (pullback.snd f (𝒰.f i)) :=
  ⟨fun _ _ ↦ inferInstance, 𝒰.isIso_of_pullback_snd⟩

/-- Universe-polymorphic subcanonical descent of pullback squares along `𝒱 : ZeroHypercover.{w} J X`
in an arbitrary index universe `w`. -/
theorem isPullback_of_forall_zeroHypercover {P X W Z : C}
    (fst : P ⟶ X) (snd : P ⟶ W) (f : X ⟶ Z) (g : W ⟶ Z) (𝒱 : ZeroHypercover.{w} J X)
    (H : ∀ i : 𝒱.I₀,
      IsPullback (pullback.snd fst (𝒱.f i)) (pullback.fst fst (𝒱.f i) ≫ snd) (𝒱.f i ≫ f) g) :
    IsPullback fst snd f g := by
  have hw : fst ≫ f = snd ≫ g := (𝒱.pullback₁ fst).hom_ext fun (i : 𝒱.I₀) ↦ by
    change pullback.fst fst (𝒱.f i) ≫ (fst ≫ f) = pullback.fst fst (𝒱.f i) ≫ (snd ≫ g)
    rw [← Category.assoc, pullback.condition, Category.assoc, (H i).w, Category.assoc]
  suffices IsIso (pullback.lift fst snd hw) from
    .of_iso_pullback ⟨hw⟩ (asIso (pullback.lift fst snd hw)) (by simp) (by simp)
  refine (𝒱.pullbackCoverOfLeft f g).isIso_of_pullback_snd fun (i : 𝒱.I₀) ↦ ?_
  let m : pullback (𝒱.f i ≫ f) g ⟶ pullback f g :=
    pullback.map (𝒱.f i ≫ f) g f g (𝒱.f i) (𝟙 W) (𝟙 Z) (by simp) (by simp)
  have hpb_m : IsPullback (pullback.fst (𝒱.f i ≫ f) g) m (𝒱.f i) (pullback.fst f g) := by
    simpa [← IsPullback.paste_vert_iff (.of_hasPullback f g), m] using .of_hasPullback (𝒱.f i ≫ f) g
  have H' : IsPullback (pullback.fst fst (𝒱.f i))
      (pullback.lift (pullback.snd fst (𝒱.f i)) (pullback.fst fst (𝒱.f i) ≫ snd)
        (by simp [← hw, pullback.condition_assoc]))
      (pullback.lift fst snd hw) m := by
    rw [← IsPullback.paste_vert_iff hpb_m.flip (by ext <;> simp [m, pullback.condition])]
    simpa using IsPullback.of_hasPullback fst (𝒱.f i)
  have heq : pullback.snd (pullback.lift fst snd hw) m =
      H'.isoPullback.inv ≫ (H i).isoPullback.hom := by
    rw [Iso.eq_inv_comp]; ext <;> simp [m]
  change IsIso (pullback.snd (pullback.lift fst snd hw) m); rw [heq]; infer_instance

/-- `(fst, snd, f, g)` is a pullback square if and only if every base-changed square along
`𝒱 : ZeroHypercover.{w} J X` (in an arbitrary index universe `w`) is a pullback square. -/
theorem isPullback_iff_forall_zeroHypercover {P X W Z : C}
    (fst : P ⟶ X) (snd : P ⟶ W) (f : X ⟶ Z) (g : W ⟶ Z) (𝒱 : ZeroHypercover.{w} J X) :
    IsPullback fst snd f g ↔ ∀ i : 𝒱.I₀,
      IsPullback (pullback.snd fst (𝒱.f i)) (pullback.fst fst (𝒱.f i) ≫ snd) (𝒱.f i ≫ f) g :=
  ⟨fun h i ↦ (IsPullback.of_hasPullback fst (𝒱.f i)).flip.paste_vert h,
    isPullback_of_forall_zeroHypercover fst snd f g 𝒱⟩

end Descent

end Precoverage.ZeroHypercover

/-! ### 2. Morphisms Splitting Along an Indexed Family and Locally Split Monomorphisms -/

namespace PreZeroHypercover

variable {C : Type u} [Category.{v} C] {S : C}

/-- A morphism `π : X ⟶ S` *splits along* an indexed family `𝒰 : PreZeroHypercover.{w} S` if for
every index `i : 𝒰.I₀` there exists a morphism `s : 𝒰.X i ⟶ X` satisfying `s ≫ π = 𝒰.f i`. -/
def IsSplitAlong (𝒰 : PreZeroHypercover.{w} S) {X : C} (π : X ⟶ S) : Prop :=
  ∀ i : 𝒰.I₀, ∃ s : 𝒰.X i ⟶ X, s ≫ π = 𝒰.f i

/-- Definitional unfolding of `PreZeroHypercover.IsSplitAlong`. -/
theorem isSplitAlong_def (𝒰 : PreZeroHypercover.{w} S) {X : C} (π : X ⟶ S) :
    𝒰.IsSplitAlong π = ∀ i : 𝒰.I₀, ∃ s : 𝒰.X i ⟶ X, s ≫ π = 𝒰.f i := rfl

/-- Logical characterization of `PreZeroHypercover.IsSplitAlong`. -/
@[grind =]
theorem isSplitAlong_iff {𝒰 : PreZeroHypercover.{w} S} {X : C} {π : X ⟶ S} :
    𝒰.IsSplitAlong π ↔ ∀ i : 𝒰.I₀, ∃ s : 𝒰.X i ⟶ X, s ≫ π = 𝒰.f i := Iff.rfl

/-- Chosen local section `𝒰.X i ⟶ X` lifting `𝒰.f i` across `π` given `h : 𝒰.IsSplitAlong π`. -/
noncomputable def IsSplitAlong.sectionHom {𝒰 : PreZeroHypercover.{w} S} {X : C} {π : X ⟶ S}
    (h : 𝒰.IsSplitAlong π) (i : 𝒰.I₀) : 𝒰.X i ⟶ X := (h i).choose

/-- Definitional unfolding of `PreZeroHypercover.IsSplitAlong.sectionHom`. -/
theorem IsSplitAlong.sectionHom_def {𝒰 : PreZeroHypercover.{w} S} {X : C} {π : X ⟶ S}
    (h : 𝒰.IsSplitAlong π) (i : 𝒰.I₀) : h.sectionHom i = (h i).choose := rfl

/-- Each chosen local section `h.sectionHom i` lifts `𝒰.f i` across `π`. -/
@[reassoc (attr := simp)]
theorem IsSplitAlong.sectionHom_comp {𝒰 : PreZeroHypercover.{w} S} {X : C} {π : X ⟶ S}
    (h : 𝒰.IsSplitAlong π) (i : 𝒰.I₀) : h.sectionHom i ≫ π = 𝒰.f i := (h i).choose_spec

/-- Every isomorphism `π : X ⟶ S` splits along every indexed family over `S`. -/
theorem IsSplitAlong.of_isIso (𝒰 : PreZeroHypercover.{w} S) {X : C} (π : X ⟶ S) [IsIso π] :
    𝒰.IsSplitAlong π := fun i ↦ ⟨𝒰.f i ≫ inv π, by simp⟩

/-- When all fiber products `pullback π (𝒰.f i)` exist, `π : X ⟶ S` splits along `𝒰` if and only
if `pullback.snd π (𝒰.f i) : X ×_S U_i ⟶ U_i` is a split epimorphism for every `i : 𝒰.I₀`. -/
theorem isSplitAlong_iff_forall_isSplitEpi_pullback_snd (𝒰 : PreZeroHypercover.{w} S) {X : C}
    (π : X ⟶ S) [∀ i : 𝒰.I₀, HasPullback π (𝒰.f i)] :
    𝒰.IsSplitAlong π ↔ ∀ i : 𝒰.I₀, IsSplitEpi (pullback.snd π (𝒰.f i)) :=
  ⟨fun h i ↦ ⟨⟨{ section_ := pullback.lift (h.sectionHom i) (𝟙 (𝒰.X i)) (by simp) }⟩⟩,
    fun H i ↦ by
      have := H i
      exact ⟨section_ (pullback.snd π (𝒰.f i)) ≫ pullback.fst π (𝒰.f i),
        by rw [Category.assoc, pullback.condition, IsSplitEpi.id_assoc]⟩⟩

/-- Contravariance under refinement: if `π` splits along `𝒰` and `φ : 𝒱.Hom 𝒰` refines `𝒰`, then
`π` splits along `𝒱`. -/
theorem IsSplitAlong.of_hom {𝒱 : PreZeroHypercover.{w'} S} {𝒰 : PreZeroHypercover.{w} S}
    {X : C} {π : X ⟶ S} (h : 𝒰.IsSplitAlong π) (φ : 𝒱.Hom 𝒰) : 𝒱.IsSplitAlong π :=
  fun j ↦ ⟨φ.h₀ j ≫ h.sectionHom (φ.s₀ j), by rw [Category.assoc, h.sectionHom_comp, φ.w₀]⟩

/-- Isomorphic pre-`0`-hypercovers split the exact same morphisms `π : X ⟶ S`. -/
theorem isSplitAlong_iff_of_iso {𝒱 : PreZeroHypercover.{w} S} {𝒰 : PreZeroHypercover.{w} S}
    (e : 𝒱 ≅ 𝒰) {X : C} (π : X ⟶ S) : 𝒱.IsSplitAlong π ↔ 𝒰.IsSplitAlong π :=
  ⟨fun h ↦ h.of_hom e.inv, fun h ↦ h.of_hom e.hom⟩

/-- Stability under base change: if `π : X ⟶ S` splits along `𝒰` and `g : T ⟶ S` admits pullbacks
`pullback g π` and `pullback g (𝒰.f i)`, then `pullback.fst g π : T ×_S X ⟶ T` splits along
`𝒰.pullback₁ g`. -/
theorem IsSplitAlong.pullback₁ {T : C} (g : T ⟶ S) {𝒰 : PreZeroHypercover.{w} S}
    {X : C} {π : X ⟶ S} [HasPullback g π] [∀ i : 𝒰.I₀, HasPullback g (𝒰.f i)]
    (h : 𝒰.IsSplitAlong π) : (𝒰.pullback₁ g).IsSplitAlong (pullback.fst g π) := fun (i : 𝒰.I₀) ↦
  ⟨pullback.lift (pullback.fst g (𝒰.f i)) (pullback.snd g (𝒰.f i) ≫ h.sectionHom i)
      (pullback.condition.trans
        ((Category.assoc _ _ _).trans (congrArg _ (h.sectionHom_comp i))).symm),
    pullback.lift_fst _ _ _⟩

/-- Splitting along `PreZeroHypercover.singleton u` is equivalent to `∃ s : U ⟶ X, s ≫ π = u`. -/
theorem isSplitAlong_singleton_iff {U : C} (u : U ⟶ S) {X : C} (π : X ⟶ S) :
    (PreZeroHypercover.singleton.{w} u).IsSplitAlong π ↔ ∃ s : U ⟶ X, s ≫ π = u :=
  ⟨fun h ↦ h .unit, fun ⟨s, hs⟩ _ ↦ ⟨s, hs⟩⟩

/-- Every morphism `π : X ⟶ S` splits along `PreZeroHypercover.singleton π` via `𝟙 X`. -/
theorem isSplitAlong_singleton_self {X : C} (π : X ⟶ S) :
    (PreZeroHypercover.singleton.{w} π).IsSplitAlong π := fun _ ↦ ⟨𝟙 X, Category.id_comp π⟩

end PreZeroHypercover

namespace Precoverage.ZeroHypercover

variable {C : Type u} [Category.{v} C] {J : Precoverage C} [J.toGrothendieck.Subcanonical]

/-- Any monomorphism `π : X ⟶ S` splitting along a subcanonical `0`-hypercover `𝒰` with pairwise
pullbacks is an isomorphism. -/
theorem isIso_of_mono_of_isSplitAlong {S X : C} (𝒰 : ZeroHypercover.{w} J S) [𝒰.HasPullbacks]
    {π : X ⟶ S} [Mono π] (h : 𝒰.toPreZeroHypercover.IsSplitAlong π) : IsIso π := by
  have hcompat (i j : 𝒰.I₀) :
      pullback.fst (𝒰.f i) (𝒰.f j) ≫ h.sectionHom i =
        pullback.snd (𝒰.f i) (𝒰.f j) ≫ h.sectionHom j := by
    rw [← cancel_mono π, Category.assoc, Category.assoc, h.sectionHom_comp, h.sectionHom_comp,
      pullback.condition]
  let s : S ⟶ X := 𝒰.glueMorphisms h.sectionHom hcompat
  have hsπ : s ≫ π = 𝟙 S := 𝒰.hom_ext fun i ↦ by
    rw [← Category.assoc, 𝒰.f_glueMorphisms, h.sectionHom_comp, Category.comp_id]
  exact ⟨⟨s, by rw [← cancel_mono π, Category.assoc, hsπ, Category.comp_id, Category.id_comp], hsπ⟩⟩

/-- Characterization of isomorphisms as subcanonically locally split monomorphisms: for
`𝒰 : ZeroHypercover.{w} J S` (in an arbitrary index universe `w`) admitting pairwise fiber
products in a subcanonical precoverage `J`, `π : X ⟶ S` is an isomorphism if and only if `π` is a
monomorphism and `π` splits along `𝒰`. -/
theorem isIso_iff_mono_and_isSplitAlong {S X : C} (𝒰 : ZeroHypercover.{w} J S) [𝒰.HasPullbacks]
    (π : X ⟶ S) : IsIso π ↔ Mono π ∧ 𝒰.toPreZeroHypercover.IsSplitAlong π :=
  ⟨fun _ ↦ ⟨inferInstance, PreZeroHypercover.IsSplitAlong.of_isIso 𝒰.toPreZeroHypercover π⟩,
    fun ⟨hmono, hsplit⟩ ↦ @isIso_of_mono_of_isSplitAlong C _ J _ S X 𝒰 _ π hmono hsplit⟩

end Precoverage.ZeroHypercover

end CategoryTheory

/-! ### 3. Relative `S`-Scheme Descent and Subcanonical Topologies on `Scheme.{u}` -/

namespace AlgebraicGeometry

open CategoryTheory Limits
open scoped Polynomial

namespace Scheme

/-- The étale precoverage on `Scheme.{u}` is stable under base change. -/
instance instIsStableUnderBaseChangeEtalePrecoverage :
    etalePrecoverage.{u}.IsStableUnderBaseChange where
  mem_coverings_of_isPullback {_} S X f hf Y g T p₁ p₂ H := by
    let P : MorphismProperty Scheme.{u} := fun ⦃_ _⦄ h ↦ Etale h
    change Presieve.ofArrows X f ∈ precoverage P S at hf
    change Presieve.ofArrows T p₁ ∈ precoverage P Y
    rw [ofArrows_mem_precoverage_iff] at hf ⊢
    refine ⟨fun x ↦ ?_, fun i ↦ MorphismProperty.of_isPullback (P := @Etale) (H i).flip (hf.2 i)⟩
    obtain ⟨i, y, hy⟩ := hf.1 (g x)
    obtain ⟨w, hw, _⟩ := exists_preimage_of_isPullback (H i) x y hy.symm
    exact ⟨i, w, hw⟩

/-- The Grothendieck topology `etalePrecoverage.toGrothendieck` generated directly by the étale
precoverage on `Scheme.{u}` is subcanonical. -/
instance instSubcanonicalEtalePrecoverage : etalePrecoverage.{u}.toGrothendieck.Subcanonical :=
  .of_le (Precoverage.toGrothendieck_mono etalePrecoverage_le_proetalePrecoverage)

namespace Cover

section Subcanonical

variable {K : Precoverage Scheme.{u}} [K.toGrothendieck.Subcanonical]

/-- Subcanonical cover amalgamation on `Scheme.{u}` along `𝒰 : Cover.{w} K X`. -/
noncomputable def homEquiv {X : Scheme.{u}} (𝒰 : Cover.{w} K X) (Y : Scheme.{u}) :
    (X ⟶ Y) ≃ {g : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Y //
      ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j} :=
  Precoverage.ZeroHypercover.homEquiv 𝒰 Y

/-- Definitional unfolding of `Scheme.Cover.homEquiv`. -/
theorem homEquiv_def {X : Scheme.{u}} (𝒰 : Cover.{w} K X) (Y : Scheme.{u}) :
    Cover.homEquiv 𝒰 Y = Precoverage.ZeroHypercover.homEquiv 𝒰 Y := rfl

/-- Forward evaluation of `Scheme.Cover.homEquiv` at cover index `i`. -/
@[simp, grind =]
theorem homEquiv_apply_coe {X : Scheme.{u}} (𝒰 : Cover.{w} K X) (Y : Scheme.{u})
    (f : X ⟶ Y) (i : 𝒰.I₀) : (Cover.homEquiv 𝒰 Y f).1 i = 𝒰.f i ≫ f := rfl

/-- Inverse evaluation of `Scheme.Cover.homEquiv` via `ZeroHypercover.glueMorphisms`. -/
@[simp, grind =]
theorem homEquiv_symm_apply {X : Scheme.{u}} (𝒰 : Cover.{w} K X) (Y : Scheme.{u})
    (g : {g : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Y //
      ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j}) :
    (Cover.homEquiv 𝒰 Y).symm g = Precoverage.ZeroHypercover.glueMorphisms 𝒰 g.1 g.2 := rfl

/-- Under `Scheme.Cover.homEquiv`, `𝟙 X` corresponds to the cover legs `𝒰.f`. -/
theorem homEquiv_id {X : Scheme.{u}} (𝒰 : Cover.{w} K X) :
    Cover.homEquiv 𝒰 X (𝟙 X) = ⟨𝒰.f, fun _ _ ↦ pullback.condition⟩ :=
  Precoverage.ZeroHypercover.homEquiv_id 𝒰

/-- `Scheme.Cover.homEquiv` commutes with postcomposition along `h : Y ⟶ Z`. -/
theorem homEquiv_comp {X Y Z : Scheme.{u}} (𝒰 : Cover.{w} K X) (f : X ⟶ Y) (h : Y ⟶ Z) :
    (Cover.homEquiv 𝒰 Z (f ≫ h)).1 = fun i ↦ (Cover.homEquiv 𝒰 Y f).1 i ≫ h :=
  Precoverage.ZeroHypercover.homEquiv_comp 𝒰 f h

/-- A morphism of schemes `π : X ⟶ S` is an isomorphism if and only if `π` is a monomorphism and
`π` splits along a subcanonical cover `𝒰 : Cover.{w} K S`. -/
theorem isIso_iff_mono_and_isSplitAlong {S X : Scheme.{u}} (𝒰 : Cover.{w} K S) (π : X ⟶ S) :
    IsIso π ↔ Mono π ∧ 𝒰.toPreZeroHypercover.IsSplitAlong π :=
  Precoverage.ZeroHypercover.isIso_iff_mono_and_isSplitAlong 𝒰 π

section RelativeOver

variable (S : Scheme.{u}) {X : Scheme.{u}} (𝒰 : Cover.{w} K X)
  [Scheme.Over X S] [∀ i, Scheme.Over (𝒰.X i) S] [∀ i, Hom.IsOver (𝒰.f i) S]

/-- Relative `S`-morphism locality along a subcanonical cover: `f : X ⟶ Y` is an `S`-morphism if
and only if `𝒰.f i ≫ f` is an `S`-morphism for every `i : 𝒰.I₀`. -/
theorem isOver_iff_of_cover {Y : Scheme.{u}} [Scheme.Over Y S] (f : X ⟶ Y) :
    f.IsOver S ↔ ∀ i : 𝒰.I₀, (𝒰.f i ≫ f).IsOver S := by
  refine ⟨fun _ _ ↦ inferInstance, fun h ↦ ?_⟩
  rw [Hom.isOver_iff]; refine Precoverage.ZeroHypercover.hom_ext 𝒰 fun i ↦ ?_
  rw [← Category.assoc, (h i).comp_over, CategoryTheory.comp_over (𝒰.f i) S]

/-- Gluing an overlap-compatible family of `S`-morphisms along a subcanonical cover `𝒰` over `S`
produces an `S`-morphism `X ⟶ Y`. -/
instance isOver_glueMorphisms {Y : Scheme.{u}} [Scheme.Over Y S]
    (g : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Y) [∀ i, Hom.IsOver (g i) S]
    (hg : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j) :
    (Precoverage.ZeroHypercover.glueMorphisms 𝒰 g hg).IsOver S := by
  rw [𝒰.isOver_iff_of_cover S]; intro i
  rw [Precoverage.ZeroHypercover.f_glueMorphisms]; infer_instance

/-- Relative `S`-scheme morphism amalgamation: restriction along a subcanonical cover `𝒰` over `S`
identifies `{f : X ⟶ Y // f.IsOver S}` with overlap-compatible families of `S`-morphisms
`∀ i : 𝒰.I₀, {h : 𝒰.X i ⟶ Y // h.IsOver S}`. -/
noncomputable def overHomEquiv (Y : Scheme.{u}) [Scheme.Over Y S] :
    {f : X ⟶ Y // f.IsOver S} ≃ {g : ∀ i : 𝒰.I₀, {h : 𝒰.X i ⟶ Y // h.IsOver S} //
      ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ (g i).1 =
        pullback.snd (𝒰.f i) (𝒰.f j) ≫ (g j).1} where
  toFun f := ⟨fun i ↦ ⟨𝒰.f i ≫ f.1, by have := f.2; infer_instance⟩,
    fun _ _ ↦ by rw [pullback.condition_assoc]⟩
  invFun g := ⟨Precoverage.ZeroHypercover.glueMorphisms 𝒰 (fun i ↦ (g.1 i).1) g.2,
    by have (i : 𝒰.I₀) : ((g.1 i).1).IsOver S := (g.1 i).2; infer_instance⟩
  left_inv f := Subtype.ext <| Precoverage.ZeroHypercover.hom_ext 𝒰 fun i ↦ by
    rw [Precoverage.ZeroHypercover.f_glueMorphisms]
  right_inv g := Subtype.ext <| funext fun i ↦ Subtype.ext <|
    Precoverage.ZeroHypercover.f_glueMorphisms 𝒰 _ g.2 i

/-- Definitional unfolding of the forward map of `Scheme.Cover.overHomEquiv`. -/
theorem overHomEquiv_def (Y : Scheme.{u}) [Scheme.Over Y S] (f : {f : X ⟶ Y // f.IsOver S}) :
    (𝒰.overHomEquiv S Y f).1 = fun i ↦ ⟨𝒰.f i ≫ f.1, by have := f.2; infer_instance⟩ := rfl

/-- Forward evaluation of `Scheme.Cover.overHomEquiv` at cover index `i`. -/
@[simp, grind =]
theorem overHomEquiv_apply_coe (Y : Scheme.{u}) [Scheme.Over Y S]
    (f : {f : X ⟶ Y // f.IsOver S}) (i : 𝒰.I₀) :
    ((𝒰.overHomEquiv S Y f).1 i).1 = 𝒰.f i ≫ f.1 := rfl

/-- Inverse evaluation of `Scheme.Cover.overHomEquiv` via `ZeroHypercover.glueMorphisms`. -/
@[simp, grind =]
theorem overHomEquiv_symm_apply_coe (Y : Scheme.{u}) [Scheme.Over Y S]
    (g : {g : ∀ i : 𝒰.I₀, {h : 𝒰.X i ⟶ Y // h.IsOver S} //
      ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ (g i).1 =
        pullback.snd (𝒰.f i) (𝒰.f j) ≫ (g j).1}) :
    ((𝒰.overHomEquiv S Y).symm g).1 =
      Precoverage.ZeroHypercover.glueMorphisms 𝒰 (fun i ↦ (g.1 i).1) g.2 := rfl

/-- `Scheme.Cover.overHomEquiv` sends `𝟙 X` to the cover legs `𝒰.f`. -/
theorem overHomEquiv_id :
    (𝒰.overHomEquiv S X ⟨𝟙 X, inferInstance⟩).1 = fun i ↦ ⟨𝒰.f i, inferInstance⟩ := by ext i; simp

/-- `Scheme.Cover.overHomEquiv` commutes with postcomposition of `S`-morphisms. -/
theorem overHomEquiv_comp {Y Z : Scheme.{u}} [Scheme.Over Y S] [Scheme.Over Z S]
    (f : {f : X ⟶ Y // f.IsOver S}) (h : {h : Y ⟶ Z // h.IsOver S}) :
    (𝒰.overHomEquiv S Z ⟨f.1 ≫ h.1, by have := f.2; have := h.2; infer_instance⟩).1 = fun i ↦
      ⟨((𝒰.overHomEquiv S Y f).1 i).1 ≫ h.1,
        by have := ((𝒰.overHomEquiv S Y f).1 i).2; have := h.2; infer_instance⟩ := by ext i; simp

end RelativeOver

section OverCat

variable {S : Scheme.{u}} {X : CategoryTheory.Over S} (𝒰 : Cover.{w} K X.left)

/-- Extensionality of morphisms in `CategoryTheory.Over S` along a subcanonical cover `𝒰`. -/
theorem hom_ext_over {Y : CategoryTheory.Over S} {f₁ f₂ : X ⟶ Y}
    (h : ∀ i : 𝒰.I₀, 𝒰.f i ≫ f₁.left = 𝒰.f i ≫ f₂.left) : f₁ = f₂ :=
  CategoryTheory.Over.OverMorphism.ext (Precoverage.ZeroHypercover.hom_ext 𝒰 h)

/-- Glue an overlap-compatible family of morphisms `g i : 𝒰.X i ⟶ Y.left` commuting over `S` along
`𝒰 : Cover.{w} K X.left` into a morphism `X ⟶ Y` in `CategoryTheory.Over S`. -/
noncomputable def glueMorphismsOver {Y : CategoryTheory.Over S} (g : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Y.left)
    (hg : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j)
    (w : ∀ i, g i ≫ Y.hom = 𝒰.f i ≫ X.hom) : X ⟶ Y :=
  CategoryTheory.Over.homMk (Precoverage.ZeroHypercover.glueMorphisms 𝒰 g hg) <|
    Precoverage.ZeroHypercover.hom_ext 𝒰 fun i ↦ by
      rw [← Category.assoc, Precoverage.ZeroHypercover.f_glueMorphisms, w i]

/-- Underlying scheme morphism of `Scheme.Cover.glueMorphismsOver`. -/
theorem glueMorphismsOver_def {Y : CategoryTheory.Over S} (g : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Y.left)
    (hg : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j)
    (w : ∀ i, g i ≫ Y.hom = 𝒰.f i ≫ X.hom) :
    (𝒰.glueMorphismsOver g hg w).left = Precoverage.ZeroHypercover.glueMorphisms 𝒰 g hg := rfl

/-- Restricting the glued `Over S` morphism along cover leg `𝒰.f i` recovers `g i`. -/
@[reassoc (attr := simp)]
theorem f_glueMorphismsOver_left {Y : CategoryTheory.Over S} (g : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Y.left)
    (hg : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j)
    (w : ∀ i, g i ≫ Y.hom = 𝒰.f i ≫ X.hom) (i : 𝒰.I₀) :
    𝒰.f i ≫ (𝒰.glueMorphismsOver g hg w).left = g i :=
  Precoverage.ZeroHypercover.f_glueMorphisms 𝒰 g hg i

/-- Gluing the cover legs `𝒰.f` in `CategoryTheory.Over S` recovers `𝟙 X`. -/
@[simp]
theorem glueMorphismsOver_f :
    𝒰.glueMorphismsOver 𝒰.f (fun _ _ ↦ pullback.condition) (fun _ ↦ rfl) = 𝟙 X :=
  𝒰.hom_ext_over fun i ↦ by simp

/-- Gluing in `CategoryTheory.Over S` commutes with postcomposition along `h : Y ⟶ Z`. -/
@[reassoc]
theorem glueMorphismsOver_comp {Y Z : CategoryTheory.Over S} (g : ∀ i : 𝒰.I₀, 𝒰.X i ⟶ Y.left)
    (hg : ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ g i = pullback.snd (𝒰.f i) (𝒰.f j) ≫ g j)
    (w : ∀ i, g i ≫ Y.hom = 𝒰.f i ≫ X.hom) (h : Y ⟶ Z) :
    𝒰.glueMorphismsOver g hg w ≫ h =
      𝒰.glueMorphismsOver (fun i ↦ g i ≫ h.left) (fun i j ↦ by rw [reassoc_of% (hg i j)])
        (fun i ↦ by rw [Category.assoc, CategoryTheory.Over.w h, w i]) :=
  𝒰.hom_ext_over fun i ↦ by simp

/-- Equivalence between morphisms `X ⟶ Y` in `CategoryTheory.Over S` and overlap-compatible
families `∀ i : 𝒰.I₀, CategoryTheory.Over.mk (𝒰.f i ≫ X.hom) ⟶ Y` along `𝒰`. -/
noncomputable def overCatHomEquiv (Y : CategoryTheory.Over S) :
    (X ⟶ Y) ≃ {g : ∀ i : 𝒰.I₀, CategoryTheory.Over.mk (𝒰.f i ≫ X.hom) ⟶ Y //
      ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ (g i).left =
        pullback.snd (𝒰.f i) (𝒰.f j) ≫ (g j).left} where
  toFun f :=
    ⟨fun i ↦ CategoryTheory.Over.homMk (𝒰.f i ≫ f.left) (by simp [CategoryTheory.Over.w f]),
      fun _ _ ↦ by simp [pullback.condition_assoc]⟩
  invFun g :=
    𝒰.glueMorphismsOver (fun i ↦ (g.1 i).left) g.2 (fun i ↦ CategoryTheory.Over.w (g.1 i))
  left_inv f := 𝒰.hom_ext_over fun i ↦ by simp
  right_inv g := Subtype.ext <| funext fun i ↦ CategoryTheory.Over.OverMorphism.ext <| by simp

/-- Definitional unfolding of `Scheme.Cover.overCatHomEquiv` at index `i`. -/
theorem overCatHomEquiv_def (Y : CategoryTheory.Over S) (f : X ⟶ Y) (i : 𝒰.I₀) :
    (𝒰.overCatHomEquiv Y f).1 i =
      CategoryTheory.Over.homMk (𝒰.f i ≫ f.left) (by simp [CategoryTheory.Over.w f]) := rfl

/-- Underlying scheme morphism of `Scheme.Cover.overCatHomEquiv` at cover index `i`. -/
@[simp, grind =]
theorem overCatHomEquiv_apply_left (Y : CategoryTheory.Over S) (f : X ⟶ Y) (i : 𝒰.I₀) :
    ((𝒰.overCatHomEquiv Y f).1 i).left = 𝒰.f i ≫ f.left := rfl

/-- Inverse evaluation of `Scheme.Cover.overCatHomEquiv` via `glueMorphismsOver`. -/
@[simp, grind =]
theorem overCatHomEquiv_symm_apply (Y : CategoryTheory.Over S)
    (g : {g : ∀ i : 𝒰.I₀, CategoryTheory.Over.mk (𝒰.f i ≫ X.hom) ⟶ Y //
      ∀ i j, pullback.fst (𝒰.f i) (𝒰.f j) ≫ (g i).left =
        pullback.snd (𝒰.f i) (𝒰.f j) ≫ (g j).left}) :
    (𝒰.overCatHomEquiv Y).symm g =
      𝒰.glueMorphismsOver (fun i ↦ (g.1 i).left) g.2 (fun i ↦ CategoryTheory.Over.w (g.1 i)) := rfl

/-- `Scheme.Cover.overCatHomEquiv` sends `𝟙 X` to the cover leg morphisms into `X`. -/
theorem overCatHomEquiv_id :
    (𝒰.overCatHomEquiv X (𝟙 X)).1 = fun i ↦ CategoryTheory.Over.homMk (𝒰.f i) rfl := by
  ext i : 2; simp

/-- `Scheme.Cover.overCatHomEquiv` commutes with postcomposition in `CategoryTheory.Over S`. -/
theorem overCatHomEquiv_comp {Y Z : CategoryTheory.Over S} (f : X ⟶ Y) (h : Y ⟶ Z) :
    (𝒰.overCatHomEquiv Z (f ≫ h)).1 = fun i ↦ (𝒰.overCatHomEquiv Y f).1 i ≫ h := by
  ext i : 2; simp

end OverCat

end Subcanonical

end Cover

end Scheme

section SchemeTopologiesDescent

/-- Universe-polymorphic fpqc cover descent of monomorphisms on `Scheme.{u}`. -/
theorem mono_iff_forall_pullback_snd_of_fpqcCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : Scheme.Cover.{w} Scheme.fpqcPrecoverage Y) :
    Mono f ↔ ∀ i : 𝒰.I₀, Mono (pullback.snd f (𝒰.f i)) :=
  Precoverage.ZeroHypercover.mono_iff_forall_pullback_snd 𝒰

/-- Universe-polymorphic fpqc cover descent of isomorphisms on `Scheme.{u}`. -/
theorem isIso_iff_forall_pullback_snd_of_fpqcCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : Scheme.Cover.{w} Scheme.fpqcPrecoverage Y) :
    IsIso f ↔ ∀ i : 𝒰.I₀, IsIso (pullback.snd f (𝒰.f i)) :=
  Precoverage.ZeroHypercover.isIso_iff_forall_pullback_snd 𝒰

/-- Universe-polymorphic pro-étale cover descent of monomorphisms on `Scheme.{u}`. -/
theorem mono_iff_forall_pullback_snd_of_proetaleCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : Scheme.Cover.{w} Scheme.proetalePrecoverage Y) :
    Mono f ↔ ∀ i : 𝒰.I₀, Mono (pullback.snd f (𝒰.f i)) :=
  Precoverage.ZeroHypercover.mono_iff_forall_pullback_snd 𝒰

/-- Universe-polymorphic pro-étale cover descent of isomorphisms on `Scheme.{u}`. -/
theorem isIso_iff_forall_pullback_snd_of_proetaleCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : Scheme.Cover.{w} Scheme.proetalePrecoverage Y) :
    IsIso f ↔ ∀ i : 𝒰.I₀, IsIso (pullback.snd f (𝒰.f i)) :=
  Precoverage.ZeroHypercover.isIso_iff_forall_pullback_snd 𝒰

/-- Universe-polymorphic fppf cover descent of monomorphisms on `Scheme.{u}`. -/
theorem mono_iff_forall_pullback_snd_of_fppfCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : Scheme.Cover.{w} Scheme.fppfPrecoverage Y) :
    Mono f ↔ ∀ i : 𝒰.I₀, Mono (pullback.snd f (𝒰.f i)) :=
  Precoverage.ZeroHypercover.mono_iff_forall_pullback_snd 𝒰

/-- Universe-polymorphic fppf cover descent of isomorphisms on `Scheme.{u}`. -/
theorem isIso_iff_forall_pullback_snd_of_fppfCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : Scheme.Cover.{w} Scheme.fppfPrecoverage Y) :
    IsIso f ↔ ∀ i : 𝒰.I₀, IsIso (pullback.snd f (𝒰.f i)) :=
  Precoverage.ZeroHypercover.isIso_iff_forall_pullback_snd 𝒰

/-- Universe-polymorphic étale cover descent of monomorphisms on `Scheme.{u}`. -/
theorem mono_iff_forall_pullback_snd_of_etaleCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : Scheme.Cover.{w} Scheme.etalePrecoverage Y) :
    Mono f ↔ ∀ i : 𝒰.I₀, Mono (pullback.snd f (𝒰.f i)) :=
  Precoverage.ZeroHypercover.mono_iff_forall_pullback_snd 𝒰

/-- Universe-polymorphic étale cover descent of isomorphisms on `Scheme.{u}`. -/
theorem isIso_iff_forall_pullback_snd_of_etaleCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : Scheme.Cover.{w} Scheme.etalePrecoverage Y) :
    IsIso f ↔ ∀ i : 𝒰.I₀, IsIso (pullback.snd f (𝒰.f i)) :=
  Precoverage.ZeroHypercover.isIso_iff_forall_pullback_snd 𝒰

/-- Universe-polymorphic Nisnevich cover descent of monomorphisms on `Scheme.{u}`. -/
theorem mono_iff_forall_pullback_snd_of_nisnevichCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : Scheme.Cover.{w} TauCeti.AlgebraicGeometry.Scheme.nisnevichPrecoverage Y) :
    Mono f ↔ ∀ i : 𝒰.I₀, Mono (pullback.snd f (𝒰.f i)) :=
  Precoverage.ZeroHypercover.mono_iff_forall_pullback_snd 𝒰

/-- Universe-polymorphic Nisnevich cover descent of isomorphisms on `Scheme.{u}`. -/
theorem isIso_iff_forall_pullback_snd_of_nisnevichCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : Scheme.Cover.{w} TauCeti.AlgebraicGeometry.Scheme.nisnevichPrecoverage Y) :
    IsIso f ↔ ∀ i : 𝒰.I₀, IsIso (pullback.snd f (𝒰.f i)) :=
  Precoverage.ZeroHypercover.isIso_iff_forall_pullback_snd 𝒰

/-- Universe-polymorphic Zariski cover descent of monomorphisms on `Scheme.{u}`. -/
theorem mono_iff_forall_pullback_snd_of_zariskiCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : Scheme.Cover.{w} Scheme.zariskiPrecoverage Y) :
    Mono f ↔ ∀ i : 𝒰.I₀, Mono (pullback.snd f (𝒰.f i)) :=
  Precoverage.ZeroHypercover.mono_iff_forall_pullback_snd 𝒰

/-- Universe-polymorphic Zariski cover descent of isomorphisms on `Scheme.{u}`. -/
theorem isIso_iff_forall_pullback_snd_of_zariskiCover {X Y : Scheme.{u}} (f : X ⟶ Y)
    (𝒰 : Scheme.Cover.{w} Scheme.zariskiPrecoverage Y) :
    IsIso f ↔ ∀ i : 𝒰.I₀, IsIso (pullback.snd f (𝒰.f i)) :=
  Precoverage.ZeroHypercover.isIso_iff_forall_pullback_snd 𝒰

/-- Single-morphism fpqc monomorphism descent along flat, surjective, quasi-compact `g : Y' ⟶ Y`. -/
theorem mono_iff_pullback_snd_of_fpqc {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    [Flat g] [Surjective g] [QuasiCompact g] : Mono f ↔ Mono (pullback.snd f g) := by
  let 𝒰 : Scheme.Cover.{0} Scheme.fpqcPrecoverage Y :=
    Precoverage.ZeroHypercover.singleton g (Scheme.Hom.singleton_mem_fpqcPrecoverage g)
  rw [Precoverage.ZeroHypercover.mono_iff_forall_pullback_snd 𝒰]
  exact ⟨fun h ↦ h .unit, fun h _ ↦ h⟩

/-- Single-morphism fpqc isomorphism descent along flat, surjective, quasi-compact `g : Y' ⟶ Y`. -/
theorem isIso_iff_pullback_snd_of_fpqc {X Y Y' : Scheme.{u}} (f : X ⟶ Y) (g : Y' ⟶ Y)
    [Flat g] [Surjective g] [QuasiCompact g] : IsIso f ↔ IsIso (pullback.snd f g) := by
  let 𝒰 : Scheme.Cover.{0} Scheme.fpqcPrecoverage Y :=
    Precoverage.ZeroHypercover.singleton g (Scheme.Hom.singleton_mem_fpqcPrecoverage g)
  rw [Precoverage.ZeroHypercover.isIso_iff_forall_pullback_snd 𝒰]
  exact ⟨fun h ↦ h .unit, fun h _ ↦ h⟩

/-- Monomorphisms of schemes satisfy fpqc `DescendsAlong` (`Surjective ⊓ Flat ⊓ QuasiCompact`). -/
instance instDescendsAlongMonomorphismsFpqc :
    (MorphismProperty.monomorphisms Scheme.{u}).DescendsAlong
      (@Surjective ⊓ @Flat ⊓ @QuasiCompact) := by
  refine MorphismProperty.DescendsAlong.mk' fun {X Y Z f g} _ hf hfst ↦ ?_
  have : Surjective f := hf.1.1; have : Flat f := hf.1.2; have : QuasiCompact f := hf.2
  have hmono_fst : Mono (pullback.fst f g) := (MorphismProperty.monomorphisms.iff _).mp hfst
  have hmono_snd : Mono (pullback.snd g f) := by
    rw [← pullbackSymmetry_hom_comp_fst g f]; exact mono_comp _ _
  exact (MorphismProperty.monomorphisms.iff _).mpr
    ((mono_iff_pullback_snd_of_fpqc g f).mpr hmono_snd)

/-- Monomorphisms of schemes satisfy fppf descent (`DescendsAlong` surjective, flat morphisms
locally of finite presentation). -/
theorem monomorphisms_descendsAlong_fppf :
    (MorphismProperty.monomorphisms Scheme.{u}).DescendsAlong
      (@Surjective ⊓ @Flat ⊓ @LocallyOfFinitePresentation) := inferInstance

end SchemeTopologiesDescent

/-! ### 4. Sharpness and fppf/fpqc-Splitting Witnesses on Polynomial Spectra -/

section PolynomialSpectrumWitnesses

/-- The binary scheme coproduct `Spec (ℚ[X]) ⨿ Spec (ℚ[X])` has a nontrivial underlying space. -/
theorem nontrivial_coprod_spec_rat_polynomial :
    Nontrivial ↥(Spec (.of ℚ[X]) ⨿ Spec (.of ℚ[X])) := by
  have : Nontrivial ↥(Spec (.of ℚ[X])) := Scheme.nontrivial_spec_polynomial ℚ
  obtain ⟨x, _⟩ := exists_pair_ne ↥(Spec (.of ℚ[X]))
  exact ⟨⟨(coprod.inl : Spec (.of ℚ[X]) ⟶ _) x, (coprod.inr : Spec (.of ℚ[X]) ⟶ _) x,
    inl_ne_inr _ _ x x⟩⟩

/-- The codiagonal fold morphism `∇ : Spec (ℚ[X]) ⨿ Spec (ℚ[X]) ⟶ Spec (ℚ[X])` equal to the
identity on both coproduct summands. -/
noncomputable def codiagSpecRatPoly : Spec (.of ℚ[X]) ⨿ Spec (.of ℚ[X]) ⟶ Spec (.of ℚ[X]) :=
  coprod.desc (𝟙 _) (𝟙 _)

/-- Definitional unfolding of `AlgebraicGeometry.codiagSpecRatPoly`. -/
theorem codiagSpecRatPoly_def :
    codiagSpecRatPoly = coprod.desc (𝟙 (Spec (.of ℚ[X]))) (𝟙 (Spec (.of ℚ[X]))) := rfl

/-- Composing the left coproduct inclusion with `codiagSpecRatPoly` is the identity. -/
@[reassoc (attr := simp)]
theorem inl_codiagSpecRatPoly : coprod.inl ≫ codiagSpecRatPoly = 𝟙 (Spec (.of ℚ[X])) :=
  coprod.inl_desc _ _

/-- Composing the right coproduct inclusion with `codiagSpecRatPoly` is the identity. -/
@[reassoc (attr := simp)]
theorem inr_codiagSpecRatPoly : coprod.inr ≫ codiagSpecRatPoly = 𝟙 (Spec (.of ℚ[X])) :=
  coprod.inr_desc _ _

/-- `codiagSpecRatPoly` splits along every `𝒰 : PreZeroHypercover.{w} (Spec (.of ℚ[X]))`. -/
theorem isSplitAlong_codiagSpecRatPoly (𝒰 : PreZeroHypercover.{w} (Spec (.of ℚ[X]))) :
    𝒰.IsSplitAlong codiagSpecRatPoly := fun i ↦ ⟨𝒰.f i ≫ coprod.inl, by simp⟩

/-- `codiagSpecRatPoly` is not a monomorphism, showing that `Mono` cannot be omitted in
`ZeroHypercover.isIso_iff_mono_and_isSplitAlong`. -/
theorem not_mono_codiagSpecRatPoly : ¬ Mono codiagSpecRatPoly := by
  intro hmono
  have hinl_eq_inr :
      (coprod.inl : Spec (.of ℚ[X]) ⟶ Spec (.of ℚ[X]) ⨿ Spec (.of ℚ[X])) = coprod.inr := by
    rw [← cancel_mono codiagSpecRatPoly, inl_codiagSpecRatPoly, inr_codiagSpecRatPoly]
  have : Nontrivial ↥(Spec (.of ℚ[X])) := Scheme.nontrivial_spec_polynomial ℚ
  obtain ⟨x, _⟩ := exists_pair_ne ↥(Spec (.of ℚ[X]))
  exact inl_ne_inr _ _ x x (congr($hinl_eq_inr x))

/-- `codiagSpecRatPoly` is not an isomorphism. -/
theorem not_isIso_codiagSpecRatPoly : ¬ IsIso codiagSpecRatPoly :=
  fun _ ↦ not_mono_codiagSpecRatPoly inferInstance

/-- The morphism `Spec (ℂ[X]) ⟶ Spec (ℝ[X])` induced by coefficient extension `ℝ[X] ↪ ℂ[X]`. -/
noncomputable def specComplexOverRealPoly : Spec (.of ℂ[X]) ⟶ Spec (.of ℝ[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap ℝ ℂ)))

/-- Definitional unfolding of `AlgebraicGeometry.specComplexOverRealPoly`. -/
theorem specComplexOverRealPoly_def :
    specComplexOverRealPoly =
      Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap ℝ ℂ))) := rfl

private lemma coeff_addHom_sum_poly (L : ℂ →+ ℝ) (f : ℂ[X]) (n : ℕ) :
    (f.sum fun k z ↦ Polynomial.monomial k (L z)).coeff n = L (f.coeff n) := by
  rw [Polynomial.coeff_sum, Polynomial.sum_def]
  simp only [Polynomial.coeff_monomial, Finsupp.single_apply, Finset.sum_ite_eq',
    Polynomial.mem_support_iff]
  split_ifs with hn; · rfl
  rw [not_not.mp hn, map_zero]

private lemma faithfullyFlat_and_finitePresentation_real_complex_poly :
    (Polynomial.mapRingHom (algebraMap ℝ ℂ)).FaithfullyFlat ∧
      (Polynomial.mapRingHom (algebraMap ℝ ℂ)).FinitePresentation := by
  let φ : ℝ[X] →+* ℂ[X] := Polynomial.mapRingHom (algebraMap ℝ ℂ)
  let := φ.toAlgebra
  have hsmul (p : ℝ[X]) (f : ℂ[X]) : p • f = p.map (algebraMap ℝ ℂ) * f := rfl
  let reAdd : ℂ →+ ℝ := ⟨⟨Complex.re, Complex.zero_re⟩, Complex.add_re⟩
  let imAdd : ℂ →+ ℝ := ⟨⟨Complex.im, Complex.zero_im⟩, Complex.add_im⟩
  let e : (ℝ[X] × ℝ[X]) ≃ₗ[ℝ[X]] ℂ[X] :=
    { toFun pq := pq.1.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * pq.2.map (algebraMap ℝ ℂ)
      map_add' pq₁ pq₂ := by simp only [Prod.fst_add, Prod.snd_add, Polynomial.map_add]; ring
      map_smul' r pq := by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Polynomial.map_mul,
          RingHom.id_apply, hsmul]; ring
      invFun f := (f.sum fun k z ↦ Polynomial.monomial k (reAdd z),
        f.sum fun k z ↦ Polynomial.monomial k (imAdd z))
      left_inv pq := by
        ext n <;> dsimp only <;> rw [coeff_addHom_sum_poly] <;> simp [reAdd, imAdd]
      right_inv f := by
        ext n; dsimp only
        rw [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_map,
          Polynomial.coeff_map, coeff_addHom_sum_poly, coeff_addHom_sum_poly]
        simp [reAdd, imAdd, Complex.ext_iff] }
  have : Module.Free ℝ[X] ℂ[X] := Module.Free.of_equiv e
  have : Module.Finite ℝ[X] ℂ[X] := Module.Finite.equiv e
  refine ⟨?_, ?_⟩
  · change φ.FaithfullyFlat
    rw [← RingHom.algebraMap_toAlgebra φ, RingHom.faithfullyFlat_algebraMap_iff]; infer_instance
  · change φ.FinitePresentation
    rw [← RingHom.algebraMap_toAlgebra φ, RingHom.finitePresentation_algebraMap,
      ← Algebra.FinitePresentation.of_finiteType]; infer_instance

/-- `specComplexOverRealPoly : Spec (ℂ[X]) ⟶ Spec (ℝ[X])` is flat. -/
scoped instance instFlatSpecComplexOverRealPoly : Flat specComplexOverRealPoly :=
  ((flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap ℝ ℂ)))).mpr
      faithfullyFlat_and_finitePresentation_real_complex_poly.1).1

/-- `specComplexOverRealPoly : Spec (ℂ[X]) ⟶ Spec (ℝ[X])` is surjective. -/
scoped instance instSurjectiveSpecComplexOverRealPoly : Surjective specComplexOverRealPoly :=
  ((flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap ℝ ℂ)))).mpr
      faithfullyFlat_and_finitePresentation_real_complex_poly.1).2

/-- `specComplexOverRealPoly : Spec (ℂ[X]) ⟶ Spec (ℝ[X])` is quasi-compact. -/
scoped instance instQuasiCompactSpecComplexOverRealPoly : QuasiCompact specComplexOverRealPoly := by
  rw [specComplexOverRealPoly_def]; infer_instance

/-- `specComplexOverRealPoly : Spec (ℂ[X]) ⟶ Spec (ℝ[X])` is locally of finite presentation. -/
scoped instance instLocallyOfFinitePresentationSpecComplexOverRealPoly :
    LocallyOfFinitePresentation specComplexOverRealPoly :=
  (LocallyOfFinitePresentation.SpecMap_iff
    (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap ℝ ℂ)))).mpr
      faithfullyFlat_and_finitePresentation_real_complex_poly.2

/-- `Presieve.singleton specComplexOverRealPoly` is an fppf covering of `Spec (ℝ[X])`. -/
theorem singleton_specComplexOverRealPoly_mem_fppfPrecoverage :
    Presieve.singleton specComplexOverRealPoly ∈ Scheme.fppfPrecoverage (Spec (.of ℝ[X])) :=
  Scheme.Hom.singleton_mem_fppfPrecoverage specComplexOverRealPoly

/-- `Presieve.singleton specComplexOverRealPoly` is an fpqc covering of `Spec (ℝ[X])`. -/
theorem singleton_specComplexOverRealPoly_mem_fpqcPrecoverage :
    Presieve.singleton specComplexOverRealPoly ∈ Scheme.fpqcPrecoverage (Spec (.of ℝ[X])) :=
  Scheme.Hom.singleton_mem_fpqcPrecoverage specComplexOverRealPoly

/-- `specComplexOverRealPoly` splits along the singleton fppf cover it defines over `Spec ℝ[X]`. -/
theorem isSplitAlong_singleton_fppf_specComplexOverRealPoly :
    (Precoverage.ZeroHypercover.singleton.{0, 1, w} specComplexOverRealPoly
      singleton_specComplexOverRealPoly_mem_fppfPrecoverage).toPreZeroHypercover.IsSplitAlong
      specComplexOverRealPoly :=
  PreZeroHypercover.isSplitAlong_singleton_self specComplexOverRealPoly

/-- `specComplexOverRealPoly` splits along the singleton fpqc cover it defines over `Spec ℝ[X]`. -/
theorem isSplitAlong_singleton_fpqc_specComplexOverRealPoly :
    (Precoverage.ZeroHypercover.singleton.{0, 1, w} specComplexOverRealPoly
      singleton_specComplexOverRealPoly_mem_fpqcPrecoverage).toPreZeroHypercover.IsSplitAlong
      specComplexOverRealPoly :=
  PreZeroHypercover.isSplitAlong_singleton_self specComplexOverRealPoly

/-- There exists no scheme morphism `Spec (ℝ[X]) ⟶ Spec (ℂ[X])` (as `ℂ →+* ℝ` is empty). -/
scoped instance instIsEmptyHomSpecRealToComplexPoly :
    IsEmpty (Spec (.of ℝ[X]) ⟶ Spec (.of ℂ[X])) where
  false σ := by
    obtain ⟨φ, _⟩ := Spec.map_surjective σ
    let ψ : ℂ →+* ℝ := (Polynomial.evalRingHom (0 : ℝ)).comp (φ.hom.comp Polynomial.C)
    have hsq : ψ Complex.I ^ 2 = -1 := by rw [← map_pow, Complex.I_sq, map_neg, map_one]
    have hnonneg : (0 : ℝ) ≤ ψ Complex.I ^ 2 := sq_nonneg (ψ Complex.I)
    linarith

/-- `specComplexOverRealPoly` admits no global section `Spec (ℝ[X]) ⟶ Spec (ℂ[X])`. -/
theorem not_exists_section_specComplexOverRealPoly :
    ¬ ∃ s : Spec (.of ℝ[X]) ⟶ Spec (.of ℂ[X]), s ≫ specComplexOverRealPoly = 𝟙 _ :=
  fun ⟨s, _⟩ ↦ isEmptyElim s

/-- `specComplexOverRealPoly` does not split along the trivial identity cover of `Spec (ℝ[X])`,
exhibiting a `[Nontrivial]` negative witness for `PreZeroHypercover.IsSplitAlong`. -/
theorem not_isSplitAlong_id_specComplexOverRealPoly :
    ¬ (PreZeroHypercover.singleton.{w} (𝟙 (Spec (.of ℝ[X])))).IsSplitAlong
        specComplexOverRealPoly :=
  mt (PreZeroHypercover.isSplitAlong_singleton_iff _ _).mp
    not_exists_section_specComplexOverRealPoly

/-- `specComplexOverRealPoly` is not an isomorphism. -/
theorem not_isIso_specComplexOverRealPoly : ¬ IsIso specComplexOverRealPoly :=
  fun _ ↦ isEmptyElim (inv specComplexOverRealPoly)

/-- `specComplexOverRealPoly` is not a monomorphism (witnessed by conjugation on `Spec (ℂ[X])`). -/
theorem not_mono_specComplexOverRealPoly : ¬ Mono specComplexOverRealPoly := by
  intro hmono
  let conjHom : CommRingCat.of ℂ[X] ⟶ CommRingCat.of ℂ[X] :=
    CommRingCat.ofHom (Polynomial.mapRingHom (starRingEnd ℂ))
  let τ : Spec (.of ℂ[X]) ⟶ Spec (.of ℂ[X]) := Spec.map conjHom
  have hcomp : τ ≫ specComplexOverRealPoly = 𝟙 (Spec (.of ℂ[X])) ≫ specComplexOverRealPoly := by
    rw [Category.id_comp, specComplexOverRealPoly_def, ← Spec.map_comp]
    refine congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun p ↦ ?_))
    change Polynomial.map (starRingEnd ℂ) (Polynomial.map (algebraMap ℝ ℂ) p) =
      Polynomial.map (algebraMap ℝ ℂ) p
    have hconj : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by
      ext r; exact Complex.conj_ofReal r
    rw [Polynomial.map_map, hconj]
  have hτ_id : τ = 𝟙 (Spec (.of ℂ[X])) := (cancel_mono specComplexOverRealPoly).mp hcomp
  rw [← Spec.map_id] at hτ_id
  have hring_eq : conjHom = 𝟙 (CommRingCat.of ℂ[X]) := Spec.map_injective hτ_id
  have hI : (Polynomial.mapRingHom (starRingEnd ℂ) (Polynomial.C Complex.I)).coeff 0 =
      (Polynomial.C Complex.I).coeff 0 :=
    congrArg (fun φ : CommRingCat.of ℂ[X] ⟶ CommRingCat.of ℂ[X] ↦
      (φ.hom (Polynomial.C Complex.I)).coeff 0) hring_eq
  simp only [Polynomial.coe_mapRingHom, Polynomial.map_C, Polynomial.coeff_C_zero,
    Complex.conj_I] at hI
  have him : (-Complex.I).im = Complex.I.im := congrArg Complex.im hI; norm_num at him

end PolynomialSpectrumWitnesses

end AlgebraicGeometry
