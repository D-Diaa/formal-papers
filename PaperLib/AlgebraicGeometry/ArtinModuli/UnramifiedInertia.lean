module

public import PaperLib.AlgebraicGeometry.Stack.KeelMori
public import TauCeti.AlgebraicGeometry.DualNumber

import Mathlib.Algebra.Field.ULift
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import TauCeti.AlgebraicGeometry.Morphisms.FinitePresentation
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite

/-!
# Unramified Diagonal, Unramified Inertia, Infinitesimal Automorphisms, and Zariski's Main Theorem

Under standard Lean axioms, diagonal/inertia criteria, Zariski's Main Theorem finiteness results,
infinitesimal
automorphism groups (`stackLieAut`), the 3-way unramified diagonal TFAE, Deligne–Mumford
unramifiedness, and positive/negative witnesses (`B𝔾_m`) for stacks over `Scheme.{u}`.

## Main declarations

- Predicates: `HasAffineDiagonal`, `IsSeparatedStack`, `HasLfpDiagonal`, `HasUnramifiedDiagonal`,
  `HasUnramifiedInertia`, `IsLfpAlgebraicStack`, `IsLfpDeligneMumfordStack`.
- Zariski's Main Theorem: `hasFiniteDiagonal_iff_isSeparatedStack_and_hasAffineDiagonal`,
  `hasFiniteDiagonal_of_isSeparatedStack_of_hasUnramifiedDiagonal`,
  `hasFiniteInertia_of_isSeparatedStack_of_hasUnramifiedDiagonal`.
- Infinitesimal automorphisms & TFAE: `dualNumberProjHom`, `dualNumberZeroSection`,
  `dualNumberPullbackIdIso`, `autDualNumberEvalHom`, `stackLieAut`,
  `subsingleton_stackLieAut_of_hasUnramifiedInertia`,
  `subsingleton_stackLieAut_of_hasUnramifiedDiagonal`,
  `hasUnramifiedDiagonal_iff_forall_algClosed_subsingleton_stackLieAut`,
  `hasUnramifiedInertia_iff_hasUnramifiedDiagonal`, `hasUnramifiedDiagonal_tfae`,
  `subsingleton_stackLieAut_of_isDeligneMumfordStack`,
  `hasUnramifiedDiagonal_of_isDeligneMumfordStack`,
  `hasUnramifiedDiagonal_of_isLfpDeligneMumfordStack`.
- Witnesses: `hasUnramifiedDiagonal_discrete_of_isAlgebraicSpace`,
  `hasUnramifiedInertia_discrete_of_isAlgebraicSpace`,
  `hasLfpDiagonal_discrete_of_isAlgebraicSpace`, `hasLfpDiagonal_discrete_yoneda`,
  `subsingleton_stackLieAut_discrete`, `isSeparatedStack_discrete_yoneda_of_isSeparated`,
  `hasAffineDiagonal_discrete_yoneda_of_isSeparated`, `nontrivial_stackLieAut_invertibleSheafStack`,
  `not_hasUnramifiedInertia_invertibleSheafStack`, `not_hasUnramifiedDiagonal_invertibleSheafStack`,
  `not_isDeligneMumfordStack_invertibleSheafStack`.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped TensorProduct

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat
open PaperLib.AlgebraicGeometry.Stack
open PaperLib.CategoryTheory.Pseudofunctor (IsInGroupoids)
open scoped PaperLib.CategoryTheory.Pseudofunctor

universe u
attribute [local instance] uliftCategory

/-! ### 1. Diagonal, Inertia, and Locally Finitely Presented Stack Predicates -/

/-- `𝒳` has **affine diagonal** if every `totalHomPresheaf 𝒳 x y` is an affine `S`-scheme. -/
@[mk_iff] class HasAffineDiagonal (𝒳 : SchPseudofunctor.{u})
  : Prop where
  /-- Every `totalHomPresheaf 𝒳 x y` is represented by an affine `S`-scheme. -/
  exists_isAffineHom_totalHom : ∀ ⦃S : Scheme.{u}⦄ (x y : 𝒳.obj (.mk (op S))),
    ∃ (G : Scheme.{u}) (e : yoneda.obj G ≅ totalHomPresheaf 𝒳 x y),
      IsAffineHom (yoneda.preimage (e.hom ≫ totalHomProj 𝒳 x y))

/-- Every pseudofunctor with affine diagonal has scheme-representable diagonal. -/
theorem HasAffineDiagonal.toHasSchemeRepresentableDiagonal {𝒳 : SchPseudofunctor.{u}}
    (h : HasAffineDiagonal 𝒳) : HasSchemeRepresentableDiagonal 𝒳 :=
  ⟨fun _ x y ↦ let ⟨_, e, _⟩ := h.exists_isAffineHom_totalHom x y; Functor.IsRepresentable.mk' e⟩

/-- Typeclass instance deriving scheme-representable diagonal from affine diagonal. -/
instance (priority := 900) instHasSchemeRepresentableDiagonalOfHasAffineDiagonal
    (𝒳 : SchPseudofunctor.{u}) [h : HasAffineDiagonal 𝒳] :
    HasSchemeRepresentableDiagonal 𝒳 := h.toHasSchemeRepresentableDiagonal

/-- Every pseudofunctor with finite diagonal has affine diagonal. -/
theorem HasFiniteDiagonal.toHasAffineDiagonal {𝒳 : SchPseudofunctor.{u}}
    (h : HasFiniteDiagonal 𝒳) : HasAffineDiagonal 𝒳 :=
  ⟨fun _ x y ↦ let ⟨G, e, _⟩ := h.exists_finite_totalHom x y; ⟨G, e, inferInstance⟩⟩

/-- Typeclass instance deriving affine diagonal from finite diagonal. -/
instance (priority := 900) instHasAffineDiagonalOfHasFiniteDiagonal (𝒳 : SchPseudofunctor.{u})
    [h : HasFiniteDiagonal 𝒳] : HasAffineDiagonal 𝒳 := HasFiniteDiagonal.toHasAffineDiagonal h

/-- `𝒳` is a **separated stack** if every `totalHomPresheaf 𝒳 x y` is a proper `S`-scheme. -/
@[mk_iff] class IsSeparatedStack (𝒳 : SchPseudofunctor.{u})
  : Prop where
  /-- Every `totalHomPresheaf 𝒳 x y` is represented by a proper `S`-scheme. -/
  exists_isProper_totalHom : ∀ ⦃S : Scheme.{u}⦄ (x y : 𝒳.obj (.mk (op S))),
    ∃ (G : Scheme.{u}) (e : yoneda.obj G ≅ totalHomPresheaf 𝒳 x y),
      IsProper (yoneda.preimage (e.hom ≫ totalHomProj 𝒳 x y))

/-- Every separated stack has scheme-representable diagonal. -/
theorem IsSeparatedStack.toHasSchemeRepresentableDiagonal {𝒳 : SchPseudofunctor.{u}}
    (h : IsSeparatedStack 𝒳) : HasSchemeRepresentableDiagonal 𝒳 :=
  ⟨fun _ x y ↦ let ⟨_, e, _⟩ := h.exists_isProper_totalHom x y; Functor.IsRepresentable.mk' e⟩

/-- Typeclass instance deriving scheme-representable diagonal from `IsSeparatedStack`. -/
instance (priority := 900) instHasSchemeRepresentableDiagonalOfIsSeparatedStack
    (𝒳 : SchPseudofunctor.{u}) [h : IsSeparatedStack 𝒳] :
    HasSchemeRepresentableDiagonal 𝒳 := h.toHasSchemeRepresentableDiagonal

/-- Every pseudofunctor with finite diagonal is a separated stack. -/
theorem HasFiniteDiagonal.toIsSeparatedStack {𝒳 : SchPseudofunctor.{u}}
    (h : HasFiniteDiagonal 𝒳) : IsSeparatedStack 𝒳 :=
  ⟨fun _ x y ↦ let ⟨G, e, _⟩ := h.exists_finite_totalHom x y; ⟨G, e, inferInstance⟩⟩

/-- Typeclass instance deriving `IsSeparatedStack` from finite diagonal. -/
instance (priority := 900) instIsSeparatedStackOfHasFiniteDiagonal (𝒳 : SchPseudofunctor.{u})
    [h : HasFiniteDiagonal 𝒳] : IsSeparatedStack 𝒳 := HasFiniteDiagonal.toIsSeparatedStack h

/-- `𝒳` has **lfp diagonal** if its diagonal is algebraic-space representable with lfp atlases. -/
@[mk_iff] class HasLfpDiagonal (𝒳 : SchPseudofunctor.{u})
  : Prop where
  /-- The diagonal of `𝒳` is representable by algebraic spaces. -/
  algSpaceDiagonal : HasAlgSpaceDiagonal 𝒳
  /-- Every `totalHomPresheaf 𝒳 x y` admits an lfp étale atlas over `S`. -/
  exists_lfp_etaleAtlas_totalHom : ∀ ⦃S : Scheme.{u}⦄ (x y : 𝒳.obj (.mk (op S))),
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ totalHomPresheaf 𝒳 x y),
      Spaces.EtaleAtlas a ∧ LocallyOfFinitePresentation (yoneda.preimage (a ≫ totalHomProj 𝒳 x y))

/-- Typeclass instance deriving algebraic-space diagonal from lfp diagonal. -/
instance (priority := 900) instHasAlgSpaceDiagonalOfHasLfpDiagonal (𝒳 : SchPseudofunctor.{u})
    [h : HasLfpDiagonal 𝒳] : HasAlgSpaceDiagonal 𝒳 := h.algSpaceDiagonal

/-- `𝒳` has **unramified diagonal** if its diagonal is an algebraic space with unramified
atlases. -/
@[mk_iff] class HasUnramifiedDiagonal (𝒳 : SchPseudofunctor.{u})
  : Prop where
  /-- The diagonal of `𝒳` is representable by algebraic spaces. -/
  algSpaceDiagonal : HasAlgSpaceDiagonal 𝒳
  /-- Every `totalHomPresheaf 𝒳 x y` admits an unramified étale atlas over `S`. -/
  exists_unramified_etaleAtlas_totalHom : ∀ ⦃S : Scheme.{u}⦄ (x y : 𝒳.obj (.mk (op S))),
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ totalHomPresheaf 𝒳 x y),
      Spaces.EtaleAtlas a ∧ LocallyOfFiniteType (yoneda.preimage (a ≫ totalHomProj 𝒳 x y)) ∧
        FormallyUnramified (yoneda.preimage (a ≫ totalHomProj 𝒳 x y))

/-- Typeclass instance deriving algebraic-space diagonal from unramified diagonal. -/
instance (priority := 900) instHasAlgSpaceDiagonalOfHasUnramifiedDiagonal (𝒳 : SchPseudofunctor.{u})
    [h : HasUnramifiedDiagonal 𝒳] : HasAlgSpaceDiagonal 𝒳 := h.algSpaceDiagonal

/-- `𝒳` has **unramified inertia** if every inertia presheaf `totalHomPresheaf 𝒳 x x` is an
algebraic space admitting an unramified étale atlas over `S`. -/
@[mk_iff] class HasUnramifiedInertia (𝒳 : SchPseudofunctor.{u})
  : Prop where
  /-- Every inertia presheaf `totalHomPresheaf 𝒳 x x` is an algebraic space. -/
  isAlgebraicSpace_inertia :
    ∀ ⦃S : Scheme.{u}⦄ (x : 𝒳.obj (.mk (op S))), Spaces.IsAlgebraicSpace (totalHomPresheaf 𝒳 x x)
  /-- Every inertia presheaf `totalHomPresheaf 𝒳 x x` admits an unramified étale atlas. -/
  exists_unramified_etaleAtlas_inertia : ∀ ⦃S : Scheme.{u}⦄ (x : 𝒳.obj (.mk (op S))),
    ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ totalHomPresheaf 𝒳 x x),
      Spaces.EtaleAtlas a ∧ LocallyOfFiniteType (yoneda.preimage (a ≫ totalHomProj 𝒳 x x)) ∧
        FormallyUnramified (yoneda.preimage (a ≫ totalHomProj 𝒳 x x))

/-- Every pseudofunctor with unramified diagonal has unramified inertia. -/
theorem HasUnramifiedDiagonal.toHasUnramifiedInertia {𝒳 : SchPseudofunctor.{u}}
    (h : HasUnramifiedDiagonal 𝒳) : HasUnramifiedInertia 𝒳 :=
  ⟨fun _ x ↦ h.algSpaceDiagonal.isAlgebraicSpace_totalHomPresheaf x x,
   fun _ x ↦ h.exists_unramified_etaleAtlas_totalHom x x⟩

/-- Typeclass instance deriving unramified inertia from unramified diagonal. -/
instance (priority := 900) instHasUnramifiedInertiaOfHasUnramifiedDiagonal
    (𝒳 : SchPseudofunctor.{u}) [h : HasUnramifiedDiagonal 𝒳] :
    HasUnramifiedInertia 𝒳 := h.toHasUnramifiedInertia

/-- An algebraic stack with lfp diagonal and an lfp smooth atlas over `⊤`. -/
@[mk_iff] structure IsLfpAlgebraicStack (𝒳 : SchPseudofunctor.{u})
  : Prop where
  /-- `𝒳` is an algebraic stack. -/
  isAlgebraicStack : IsAlgebraicStack 𝒳
  /-- The diagonal of `𝒳` is locally of finite presentation. -/
  lfpDiagonal : HasLfpDiagonal 𝒳
  /-- `𝒳` admits a smooth atlas locally of finite presentation over `⊤`. -/
  exists_lfp_smoothAtlas : ∃ (U : Scheme.{u}) (u : 𝒳.obj (.mk (op U))),
    LocallyOfFinitePresentation (terminal.from U) ∧ StackSmoothAtlas 𝒳 u

/-- A Deligne–Mumford stack with lfp diagonal and an lfp étale atlas over `⊤`. -/
@[mk_iff] structure IsLfpDeligneMumfordStack (𝒳 : SchPseudofunctor.{u}) : Prop where
  /-- `𝒳` is a Deligne–Mumford stack. -/
  isDeligneMumfordStack : IsDeligneMumfordStack 𝒳
  /-- The diagonal of `𝒳` is locally of finite presentation. -/
  lfpDiagonal : HasLfpDiagonal 𝒳
  /-- `𝒳` admits an étale atlas locally of finite presentation over `⊤`. -/
  exists_lfp_etaleAtlas : ∃ (U : Scheme.{u}) (u : 𝒳.obj (.mk (op U))),
    LocallyOfFinitePresentation (terminal.from U) ∧ StackEtaleAtlas 𝒳 u

/-- Every lfp Deligne–Mumford stack is an lfp algebraic stack. -/
theorem IsLfpDeligneMumfordStack.toIsLfpAlgebraicStack {𝒳 : SchPseudofunctor.{u}}
    (h𝒳 : IsLfpDeligneMumfordStack 𝒳) : IsLfpAlgebraicStack 𝒳 :=
  ⟨h𝒳.isDeligneMumfordStack.toIsAlgebraicStack, h𝒳.lfpDiagonal,
   let ⟨U, u, hlfp, hu⟩ := h𝒳.exists_lfp_etaleAtlas; ⟨U, u, hlfp, hu.toStackSmoothAtlas⟩⟩

/-! ### 2. Zariski's Main Theorem and Finite Diagonal Criteria -/

/-- A scheme pseudofunctor has finite diagonal iff it is separated and has affine diagonal. -/
theorem hasFiniteDiagonal_iff_isSeparatedStack_and_hasAffineDiagonal (𝒳 : SchPseudofunctor.{u}) :
    HasFiniteDiagonal 𝒳 ↔ IsSeparatedStack 𝒳 ∧ HasAffineDiagonal 𝒳 := by
  refine ⟨fun h ↦ ⟨HasFiniteDiagonal.toIsSeparatedStack h,
      HasFiniteDiagonal.toHasAffineDiagonal h⟩,
    fun ⟨hSep, hAff⟩ ↦ ⟨fun _ x y ↦ ?_⟩⟩
  obtain ⟨G₁, e₁, hProp⟩ := hSep.exists_isProper_totalHom x y
  obtain ⟨G₂, e₂, _⟩ := hAff.exists_isAffineHom_totalHom x y
  have hcomp : (yoneda.preimageIso (e₁ ≪≫ e₂.symm)).hom ≫
      yoneda.preimage (e₂.hom ≫ totalHomProj 𝒳 x y) =
      yoneda.preimage (e₁.hom ≫ totalHomProj 𝒳 x y) := yoneda.map_injective <| by
    rw [yoneda.map_comp, show yoneda.map (yoneda.preimageIso (e₁ ≪≫ e₂.symm)).hom =
      e₁.hom ≫ e₂.inv from yoneda.map_preimage _, yoneda.map_preimage, yoneda.map_preimage,
      Category.assoc, Iso.inv_hom_id_assoc]
  have : IsAffineHom (yoneda.preimage (e₁.hom ≫ totalHomProj 𝒳 x y)) :=
    hcomp ▸ inferInstance
  exact ⟨G₁, e₁, IsFinite.iff_isProper_and_isAffineHom.mpr ⟨hProp, inferInstance⟩⟩

private lemma etaleAtlas_pb {F : SchemePresheaf.{u}} {U T : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : Spaces.EtaleAtlas a) (g : yoneda.obj T ⟶ F) :
    IsPullback (yoneda.map (ha.relativelyRepresentable.fst' g))
      (yoneda.map (ha.relativelyRepresentable.snd g)) a g := by
  simpa [Functor.relativelyRepresentable.map_fst'] using ha.relativelyRepresentable.isPullback g

private lemma etale_fst'_self {F : SchemePresheaf.{u}} {U : Scheme.{u}} {a : yoneda.obj U ⟶ F}
    (ha : Spaces.EtaleAtlas a) : Etale (ha.relativelyRepresentable.fst' a) :=
  ha.etale.property a (yoneda.map (ha.relativelyRepresentable.snd a)) _ (etaleAtlas_pb ha a).flip

private lemma etale_lift_of_formallyUnramified {F : SchemePresheaf.{u}} {U S₀ : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : Spaces.EtaleAtlas a) {fU : U ⟶ S₀}
    [LocallyOfFiniteType fU] [FormallyUnramified fU]
    (hrf : ha.relativelyRepresentable.fst' a ≫ fU = ha.relativelyRepresentable.snd a ≫ fU) :
    Etale (pullback.lift (ha.relativelyRepresentable.fst' a)
      (ha.relativelyRepresentable.snd a) hrf) := by
  have := etale_fst'_self ha
  have := MorphismProperty.of_isPullback (P := @LocallyOfFiniteType.{u})
    (IsPullback.of_hasPullback fU fU).flip ‹_›
  have := MorphismProperty.of_isPullback (P := @FormallyUnramified.{u})
    (IsPullback.of_hasPullback fU fU).flip ‹_›
  have : Etale (pullback.lift (ha.relativelyRepresentable.fst' a)
      (ha.relativelyRepresentable.snd a) hrf ≫ pullback.fst fU fU) := by
    rw [pullback.lift_fst]; infer_instance
  exact Etale.of_comp _ (pullback.fst fU fU)

private lemma descends_diag_pullback (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u})]
    {F : SchemePresheaf.{u}} {S₀ U T E : Scheme.{u}} (fU : U ⟶ S₀)
    {a : yoneda.obj U ⟶ F} (ha : Spaces.EtaleAtlas a)
    {y₁ y₂ : yoneda.obj T ⟶ F} {d : yoneda.obj E ⟶ F} {j : E ⟶ T}
    (hp : IsPullback d (yoneda.map j) (Limits.diag F) (Limits.prod.lift y₁ y₂))
    (hrf : ha.relativelyRepresentable.fst' a ≫ fU = ha.relativelyRepresentable.snd a ≫ fU)
    (hvf : ∀ (W : Scheme.{u}) (q : W ⟶ T) (v₁ v₂ : W ⟶ U),
      yoneda.map v₁ ≫ a = yoneda.map q ≫ y₁ → yoneda.map v₂ ≫ a = yoneda.map q ≫ y₂ →
      v₁ ≫ fU = v₂ ≫ fU)
    (hm : P (pullback.lift (ha.relativelyRepresentable.fst' a)
      (ha.relativelyRepresentable.snd a) hrf)) : P j := by
  let r₁ := ha.relativelyRepresentable.fst' a; let r₂ := ha.relativelyRepresentable.snd a
  let m := pullback.lift r₁ r₂ hrf; have hr' := etaleAtlas_pb ha a
  let q₁ := ha.relativelyRepresentable.snd y₁; let u₁ := ha.relativelyRepresentable.fst' y₁
  let q₂ := ha.relativelyRepresentable.snd (yoneda.map q₁ ≫ y₂)
  let u₂ := ha.relativelyRepresentable.fst' (yoneda.map q₁ ≫ y₂)
  have := ha.etale_snd y₁; have := ha.surjective_snd y₁
  have := ha.etale_snd (yoneda.map q₁ ≫ y₂); have := ha.surjective_snd (yoneda.map q₁ ≫ y₂)
  let q := q₂ ≫ q₁; let v₁ := q₂ ≫ u₁; let v₂ := u₂
  have hv₁ : yoneda.map v₁ ≫ a = yoneda.map q ≫ y₁ := by
    simp only [v₁, q, u₁, q₁, Functor.map_comp, Category.assoc, (etaleAtlas_pb ha y₁).w]
  have hv₂ : yoneda.map v₂ ≫ a = yoneda.map q ≫ y₂ := by
    simpa only [v₂, q, u₂, q₂, Functor.map_comp, Category.assoc] using
      (etaleAtlas_pb ha (yoneda.map q₁ ≫ y₂)).w
  let vp := pullback.lift v₁ v₂ (hvf _ q v₁ v₂ hv₁ hv₂)
  have hpR₁ : pullback.fst m vp ≫ r₁ = pullback.snd m vp ≫ v₁ := by
    simpa [m, vp] using (pullback.condition (f := m) (g := vp) =≫ pullback.fst fU fU)
  have hpR₂ : pullback.fst m vp ≫ r₂ = pullback.snd m vp ≫ v₂ := by
    simpa [m, vp] using (pullback.condition (f := m) (g := vp) =≫ pullback.snd fU fU)
  let fstP : pullback m vp ⟶ E := yoneda.preimage <| hp.lift
    (yoneda.map (pullback.snd m vp ≫ v₁) ≫ a) (yoneda.map (pullback.snd m vp ≫ q)) <|
    Limits.prod.hom_ext (by simp [Limits.diag, Category.assoc, hv₁]) <| by
      rw [Category.assoc, Limits.diag, Limits.prod.lift_snd, Category.comp_id, Category.assoc,
        Limits.prod.lift_snd, ← hpR₁, yoneda.map_comp, Category.assoc, hr'.w,
        ← yoneda.map_comp_assoc, hpR₂, yoneda.map_comp, Category.assoc, hv₂,
        ← yoneda.map_comp_assoc]
  have hfstP : fstP ≫ j = pullback.snd m vp ≫ q := yoneda.map_injective (by simp [fstP])
  have hdP : yoneda.map fstP ≫ d = yoneda.map (pullback.snd m vp ≫ v₁) ≫ a := by simp [fstP]
  have hy₁ : yoneda.map j ≫ y₁ = d := by simpa [Limits.diag] using (hp.w =≫ Limits.prod.fst).symm
  have hy₂ : yoneda.map j ≫ y₂ = d := by simpa [Limits.diag] using (hp.w =≫ Limits.prod.snd).symm
  let zR (s : PullbackCone q j) := yoneda.preimage <|
    hr'.lift (yoneda.map (s.fst ≫ v₁)) (yoneda.map (s.fst ≫ v₂)) <| by
      rw [yoneda.map_comp, Category.assoc, hv₁, ← yoneda.map_comp_assoc, s.condition,
        yoneda.map_comp, Category.assoc, hy₁, ← hy₂, ← yoneda.map_comp_assoc, ← s.condition,
        yoneda.map_comp, Category.assoc, ← hv₂, ← yoneda.map_comp_assoc]
  have hzR₁ (s) : zR s ≫ r₁ = s.fst ≫ v₁ := yoneda.map_injective (by simp [zR, r₁])
  have hzR₂ (s) : zR s ≫ r₂ = s.fst ≫ v₂ := yoneda.map_injective (by simp [zR, r₂])
  have hpb : IsPullback (pullback.snd m vp) fstP q j := IsPullback.of_isLimit <|
    PullbackCone.IsLimit.mk hfstP.symm
      (fun s ↦ pullback.lift (zR s) s.fst (pullback.hom_ext
        (by simpa [m, vp] using hzR₁ s) (by simpa [m, vp] using hzR₂ s)))
      (fun _ ↦ pullback.lift_snd _ _ _) (fun s ↦ yoneda.map_injective <| hp.hom_ext
        (by rw [yoneda.map_comp, Category.assoc, hdP, ← Functor.map_comp_assoc, ← Category.assoc,
          pullback.lift_snd, yoneda.map_comp, Category.assoc, hv₁, ← yoneda.map_comp_assoc,
          s.condition, yoneda.map_comp, Category.assoc, hy₁])
        (by rw [← yoneda.map_comp, Category.assoc, hfstP, ← Category.assoc, pullback.lift_snd,
          s.condition, yoneda.map_comp]))
      (fun s l hl₁ _ ↦ pullback.hom_ext (by
        simpa [pullback.lift_fst] using yoneda.map_injective (hr'.hom_ext
          (by rw [← yoneda.map_comp, Category.assoc, hpR₁, ← Category.assoc, hl₁, ← hzR₁ s,
            yoneda.map_comp]) (by rw [← yoneda.map_comp, Category.assoc, hpR₂, ← Category.assoc,
            hl₁, ← hzR₂ s, yoneda.map_comp]))) (hl₁.trans (pullback.lift_snd _ _ _).symm))
  have : Etale q := by dsimp only [q]; infer_instance
  have : Surjective q := by dsimp only [q]; infer_instance
  exact MorphismProperty.DescendsAlong.of_isPullback
    (P := P) (Q := @Surjective.{u} ⊓ @Flat.{u} ⊓ @LocallyOfFinitePresentation.{u})
    hpb ⟨⟨‹_›, inferInstance⟩, inferInstance⟩
    (MorphismProperty.of_isPullback (P := P) (IsPullback.of_hasPullback m vp) hm)

/-- **Zariski's Main Theorem for stacks**: every separated stack with unramified diagonal has
finite diagonal. -/
theorem hasFiniteDiagonal_of_isSeparatedStack_of_hasUnramifiedDiagonal (𝒳 : SchPseudofunctor.{u})
    [IsSeparatedStack 𝒳] [HasUnramifiedDiagonal 𝒳] : HasFiniteDiagonal 𝒳 where
  exists_finite_totalHom _ x y := by
    obtain ⟨G, e, _⟩ := IsSeparatedStack.exists_isProper_totalHom (𝒳 := 𝒳) x y
    obtain ⟨U, a, ha, _, _⟩ :=
      HasUnramifiedDiagonal.exists_unramified_etaleAtlas_totalHom (𝒳 := 𝒳) x y
    let f : G ⟶ _ := yoneda.preimage (e.hom ≫ totalHomProj 𝒳 x y)
    let fU : U ⟶ _ := yoneda.preimage (a ≫ totalHomProj 𝒳 x y)
    let a' : yoneda.obj U ⟶ yoneda.obj G := a ≫ e.inv
    have hfU_eq : a' ≫ yoneda.map f = yoneda.map fU := by
      simp only [a', f, fU, Category.assoc, yoneda.map_preimage, Iso.inv_hom_id_assoc]
    have ha' : Spaces.EtaleAtlas a' := ha.comp_iso e.symm
    have hpb : IsPullback (𝟙 (yoneda.obj G)) (yoneda.map (pullback.diagonal f))
        (Limits.diag (yoneda.obj G))
        (Limits.prod.lift (yoneda.map (pullback.fst f f)) (yoneda.map (pullback.snd f f))) :=
      IsPullback.of_isLimit <| PullbackCone.IsLimit.mk
        (Limits.prod.hom_ext (by ext T u; simp [Limits.diag]) (by ext T u; simp [Limits.diag]))
        (fun s ↦ s.fst) (fun _ ↦ Category.comp_id _) (fun s ↦ by
          ext T p
          have h1 := congrFun (congrArg (fun g ↦ g.app T) (s.condition =≫ Limits.prod.fst)) p
          have h2 := congrFun (congrArg (fun g ↦ g.app T) (s.condition =≫ Limits.prod.snd)) p
          simp only [Limits.diag, Limits.prod.lift_fst, Limits.prod.lift_snd, Category.assoc,
            Category.comp_id, NatTrans.comp_app, types_comp_apply, yoneda_map_app] at h1 h2
          exact pullback.hom_ext (by simp [h1]) (by simp [h2]))
        (fun _ _ hm _ ↦ (Category.comp_id _).symm.trans hm)
    have hrf : ha'.relativelyRepresentable.fst' a' ≫ fU = ha'.relativelyRepresentable.snd a' ≫ fU :=
      yoneda.map_injective <| by
        rw [yoneda.map_comp, yoneda.map_comp, ← hfU_eq,
          ← Category.assoc (yoneda.map (ha'.relativelyRepresentable.fst' a')),
          ← Category.assoc (yoneda.map (ha'.relativelyRepresentable.snd a')),
          (etaleAtlas_pb ha' a').w]
    have := HasRingHomProperty.instIsZariskiLocalAtTarget @Etale.{u} (Q := @RingHom.Etale)
    have : Etale (pullback.diagonal f) :=
      descends_diag_pullback (@Etale.{u}) fU ha' hpb hrf (fun W q v₁ v₂ hv₁ hv₂ ↦
        yoneda.map_injective <| by
          rw [yoneda.map_comp, yoneda.map_comp, ← hfU_eq, ← Category.assoc (yoneda.map v₁),
            ← Category.assoc (yoneda.map v₂), hv₁, hv₂, Category.assoc, Category.assoc,
            ← yoneda.map_comp, ← yoneda.map_comp, pullback.condition, yoneda.map_comp,
            yoneda.map_comp]) (etale_lift_of_formallyUnramified ha' hrf)
    have := IsSplitMono.mk' ⟨pullback.fst f f, pullback.diagonal_fst f⟩
    have := IsOpenImmersion.of_flat_of_mono (pullback.diagonal f)
    have := LocallyQuasiFinite.of_formallyUnramified f
    exact ⟨G, e, IsFinite.of_isProper_of_locallyQuasiFinite f⟩

/-- Every separated stack with unramified diagonal has finite inertia. -/
theorem hasFiniteInertia_of_isSeparatedStack_of_hasUnramifiedDiagonal (𝒳 : SchPseudofunctor.{u})
    [IsSeparatedStack 𝒳] [HasUnramifiedDiagonal 𝒳] : HasFiniteInertia 𝒳 :=
  (hasFiniteDiagonal_of_isSeparatedStack_of_hasUnramifiedDiagonal 𝒳).toHasFiniteInertia

/-! ### 3. Infinitesimal Automorphisms (`stackLieAut`) and 3-Way Unramified Diagonal TFAE -/

/-- Structure projection `Spec R[ε] ⟶ Spec R`. -/
noncomputable def dualNumberProjHom (R : Type u) [CommRing R] :
    Spec (CommRingCat.of (DualNumber R)) ⟶ Spec (CommRingCat.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R)))

/-- Definitional unfolding of `dualNumberProjHom`. -/
theorem dualNumberProjHom_def (R : Type u) [CommRing R] :
    dualNumberProjHom R = Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))) := rfl

/-- Zero section `Spec R ⟶ Spec R[ε]` induced by `ε ↦ 0`. -/
noncomputable def dualNumberZeroSection (R : Type u) [CommRing R] :
    Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (DualNumber R)) :=
  (dualNumberSplitEpi R).section_

/-- Definitional unfolding of `dualNumberZeroSection`. -/
theorem dualNumberZeroSection_def (R : Type u) [CommRing R] :
    dualNumberZeroSection R = (dualNumberSplitEpi R).section_ := rfl

/-- The zero section `Spec R ⟶ Spec R[ε]` splits `dualNumberProjHom R`. -/
@[reassoc (attr := simp), grind =]
theorem dualNumberZeroSection_comp_projHom (R : Type u) [CommRing R] :
    dualNumberZeroSection R ≫ dualNumberProjHom R = 𝟙 (Spec (CommRingCat.of R)) :=
  (dualNumberSplitEpi R).id

/-- Canonical coherence isomorphism `ι^* (π^* x) ≅ x` for `ι ≫ π = 𝟙`. -/
noncomputable def dualNumberPullbackIdIso (𝒳 : SchPseudofunctor.{u}) (R : Type u) [CommRing R]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of R))))) :
    (𝒳.map (dualNumberZeroSection R).op.toLoc).toFunctor.obj
      ((𝒳.map (dualNumberProjHom R).op.toLoc).toFunctor.obj x) ≅ x :=
  (Cat.Hom.toNatIso (𝒳.mapComp' (dualNumberProjHom R).op.toLoc (dualNumberZeroSection R).op.toLoc
    (𝟙 (Spec (CommRingCat.of R))).op.toLoc
    (by rw [← Quiver.Hom.comp_toLoc, ← op_comp, dualNumberZeroSection_comp_projHom]))).symm.app x ≪≫
    (Cat.Hom.toNatIso (𝒳.mapId (.mk (op (Spec (CommRingCat.of R)))))).app x

/-- Definitional unfolding of `dualNumberPullbackIdIso`. -/
theorem dualNumberPullbackIdIso_def (𝒳 : SchPseudofunctor.{u}) (R : Type u) [CommRing R]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of R))))) :
    dualNumberPullbackIdIso 𝒳 R x =
      (Cat.Hom.toNatIso (𝒳.mapComp' (dualNumberProjHom R).op.toLoc
        (dualNumberZeroSection R).op.toLoc (𝟙 (Spec (CommRingCat.of R))).op.toLoc
        (by rw [← Quiver.Hom.comp_toLoc, ← op_comp,
          dualNumberZeroSection_comp_projHom]))).symm.app x ≪≫
        (Cat.Hom.toNatIso (𝒳.mapId (.mk (op (Spec (CommRingCat.of R)))))).app x := rfl

/-- Evaluation homomorphism `Aut(π^* x) →* Aut(x)` induced by reduction modulo `ε`. -/
noncomputable def autDualNumberEvalHom (𝒳 : SchPseudofunctor.{u}) (k : Type u) [Field k]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    Aut ((𝒳.map (dualNumberProjHom k).op.toLoc).toFunctor.obj x) →* Aut x :=
  (Aut.autMulEquivOfIso (dualNumberPullbackIdIso 𝒳 k x)).toMonoidHom.comp
    ((𝒳.map (dualNumberZeroSection k).op.toLoc).toFunctor.mapAut _)

/-- Definitional unfolding of `autDualNumberEvalHom`. -/
theorem autDualNumberEvalHom_def (𝒳 : SchPseudofunctor.{u}) (k : Type u) [Field k]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    autDualNumberEvalHom 𝒳 k x =
      (Aut.autMulEquivOfIso (dualNumberPullbackIdIso 𝒳 k x)).toMonoidHom.comp
        ((𝒳.map (dualNumberZeroSection k).op.toLoc).toFunctor.mapAut _) := rfl

/-- The **infinitesimal automorphism group** `stackLieAut 𝒳 k x = Lie Aut_𝒳(x)`. -/
noncomputable def stackLieAut (𝒳 : SchPseudofunctor.{u}) (k : Type u) [Field k]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    Subgroup (Aut ((𝒳.map (dualNumberProjHom k).op.toLoc).toFunctor.obj x)) :=
  (autDualNumberEvalHom 𝒳 k x).ker

/-- Definitional unfolding of `stackLieAut`. -/
theorem stackLieAut_def (𝒳 : SchPseudofunctor.{u}) (k : Type u) [Field k]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    stackLieAut 𝒳 k x = (autDualNumberEvalHom 𝒳 k x).ker := rfl

/-- Membership characterization for `stackLieAut`. -/
@[simp, grind =]
theorem mem_stackLieAut_iff (𝒳 : SchPseudofunctor.{u}) (k : Type u) [Field k]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k)))))
    (γ : Aut ((𝒳.map (dualNumberProjHom k).op.toLoc).toFunctor.obj x)) :
    γ ∈ stackLieAut 𝒳 k x ↔ autDualNumberEvalHom 𝒳 k x γ = 1 := Iff.rfl

/-- `autDualNumberEvalHom 𝒳 k x` is injective iff `stackLieAut 𝒳 k x` is subsingleton. -/
theorem injective_autDualNumberEvalHom_iff_subsingleton_stackLieAut (𝒳 : SchPseudofunctor.{u})
    (k : Type u) [Field k] (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) :
    Function.Injective (autDualNumberEvalHom 𝒳 k x) ↔ Subsingleton (stackLieAut 𝒳 k x) := by
  rw [injective_iff_map_eq_one]
  exact ⟨fun h ↦ ⟨fun a b ↦ Subtype.ext ((h a.1 a.2).trans (h b.1 b.2).symm)⟩, fun h γ hγ ↦
    congrArg Subtype.val (Subsingleton.elim (⟨γ, hγ⟩ : stackLieAut 𝒳 k x) 1)⟩

private lemma exists_dualNumber_etale_retraction {k : Type u} [Field k] {E : Scheme.{u}}
    (j : E ⟶ Spec (CommRingCat.of (DualNumber k))) [Etale j]
    (σ₀ : Spec (CommRingCat.of k) ⟶ E) (hσ₀ : σ₀ ≫ j = dualNumberZeroSection k) :
    ∃ σ : Spec (CommRingCat.of (DualNumber k)) ⟶ E,
      σ ≫ j = 𝟙 _ ∧ dualNumberZeroSection k ≫ σ = σ₀ := by
  obtain ⟨_, ⟨V, hV', rfl⟩, hptV, -⟩ :=
    E.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (σ₀ default)) isOpen_univ
  have hV : IsAffineOpen V := hV'
  have hrange : Set.range σ₀ ⊆ Set.range hV.fromSpec := by
    rintro _ ⟨z, rfl⟩; rw [Subsingleton.elim z default, hV.range_fromSpec]; exact hptV
  let τ₀ := IsOpenImmersion.lift hV.fromSpec σ₀ hrange
  have hτ₀ : τ₀ ≫ hV.fromSpec = σ₀ := IsOpenImmersion.lift_fac hV.fromSpec σ₀ hrange
  let φj := Spec.preimage (hV.fromSpec ≫ j); let φτ := Spec.preimage τ₀
  have hφj : Spec.map φj = hV.fromSpec ≫ j := Spec.map_preimage _
  have hφτ : Spec.map φτ = τ₀ := Spec.map_preimage _
  have hcomm : φj ≫ φτ = CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom :=
    Spec.map_inj.mp (by rw [Spec.map_comp, hφτ, hφj, ← Category.assoc, hτ₀, hσ₀,
      dualNumberZeroSection, dualNumberSplitEpi_section])
  algebraize [φj.hom, (TrivSqZeroExt.fstHom k k k).toRingHom]
  have _ : Algebra.Etale (DualNumber k) Γ(E, V) := RingHom.etale_algebraMap.mp <|
    (HasRingHomProperty.Spec_iff (P := @Etale)).mp (hφj.symm ▸ (inferInstance : Etale _))
  let fAlg : Γ(E, V) →ₐ[DualNumber k] k :=
    { __ := φτ.hom, commutes' := fun d ↦
        congrArg (fun f : CommRingCat.of (DualNumber k) ⟶ CommRingCat.of k ↦ f.hom d) hcomm }
  have hsurj : Function.Surjective (Algebra.ofId (DualNumber k) k) :=
    fun x ↦ ⟨TrivSqZeroExt.inl x, by simp [Algebra.ofId, RingHom.algebraMap_toAlgebra]⟩
  have hnil : IsNilpotent (RingHom.ker (Algebra.ofId (DualNumber k) k : DualNumber k →+* k)) :=
    ⟨2, by
      change (RingHom.ker (Algebra.ofId (DualNumber k) k : DualNumber k →+* k)) ^ 2 = ⊥
      rw [eq_bot_iff, pow_two, Ideal.mul_le]; intro a ha b hb
      rw [Ideal.mem_bot]; ext <;> simp [show a.fst = 0 from ha, show b.fst = 0 from hb]⟩
  let l := Algebra.FormallySmooth.liftOfSurjective fAlg (Algebra.ofId (DualNumber k) k) hsurj hnil
  refine ⟨Spec.map (CommRingCat.ofHom l.toRingHom) ≫ hV.fromSpec, ?_, ?_⟩
  · rw [Category.assoc, ← hφj, ← Spec.map_comp, show φj ≫ CommRingCat.ofHom l.toRingHom = 𝟙 _ from
      CommRingCat.hom_ext (RingHom.ext fun d ↦ l.commutes d), Spec.map_id]
  · rw [← Category.assoc, dualNumberZeroSection, dualNumberSplitEpi_section, ← Spec.map_comp,
      show CommRingCat.ofHom l.toRingHom ≫
          CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom = φτ from
        CommRingCat.hom_ext (RingHom.ext fun c ↦
          Algebra.FormallySmooth.liftOfSurjective_apply fAlg _ hsurj hnil c), hφτ, hτ₀]

private lemma dualNumber_etale_section_eq {k : Type u} [Field k] {E : Scheme.{u}}
    (p : E ⟶ Spec (CommRingCat.of (DualNumber k))) [FormallyUnramified p]
    (σ₁ σ₂ : Spec (CommRingCat.of (DualNumber k)) ⟶ E)
    (hι : dualNumberZeroSection k ≫ σ₁ = dualNumberZeroSection k ≫ σ₂)
    (hp₁ : σ₁ ≫ p = 𝟙 _) (hp₂ : σ₂ ≫ p = 𝟙 _) : σ₁ = σ₂ := by
  let f : CommRingCat.of (DualNumber k) ⟶ CommRingCat.of k :=
    CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom
  have hι_eq : dualNumberZeroSection k = Spec.map f := dualNumberSplitEpi_section k
  have : IsClosedImmersion (dualNumberZeroSection k) :=
    hι_eq ▸ IsClosedImmersion.spec_of_surjective f fun x ↦ ⟨TrivSqZeroExt.inl x, by simp [f]⟩
  have hnil : IsNilpotent (dualNumberZeroSection k).ker := ⟨2, by
    apply Scheme.IdealSheafData.ext_of_isAffine
    change ((dualNumberZeroSection k).ker.ideal ⟨⊤, isAffineOpen_top _⟩) ^ 2 = ⊥
    rw [eq_bot_iff, pow_two, Ideal.mul_le]; intro a ha b hb
    let e := (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).commRingCatIsoToRingEquiv
    have hfst (x) (hx : x ∈ (dualNumberZeroSection k).ker.ideal ⟨⊤, isAffineOpen_top _⟩) :
        (e x).fst = 0 := by
      have h0 : (dualNumberZeroSection k).appTop x = 0 := by
        rw [Scheme.Hom.ker_apply] at hx; exact hx
      exact (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.injective <|
        ((by rw [← h0, hι_eq]; exact (congrArg (fun g : CommRingCat.of (DualNumber k) ⟶ _ ↦
          g (e x)) (Scheme.ΓSpecIso_inv_naturality f)).trans (by
            change (Spec.map f).appTop (e.symm (e x)) = _; rw [RingEquiv.symm_apply_apply]) :
          (Scheme.ΓSpecIso (CommRingCat.of k)).inv (f (e x)) = 0)).trans (map_zero _).symm
    rw [Ideal.mem_bot]
    exact e.injective (by rw [map_mul, map_zero]; ext <;> simp [hfst a ha, hfst b hb])⟩
  exact FormallyUnramified.hom_ext (dualNumberZeroSection k) hnil p hι (hp₁.trans hp₂.symm)

/-- If `𝒳` has unramified inertia, then `stackLieAut 𝒳 k x` is trivial for every field `k` and
object `x ∈ 𝒳(Spec k)`. -/
theorem subsingleton_stackLieAut_of_hasUnramifiedInertia {𝒳 : SchPseudofunctor.{u}}
    [HasUnramifiedInertia 𝒳] (k : Type u) [Field k]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) : Subsingleton (stackLieAut 𝒳 k x) := by
  rw [← injective_autDualNumberEvalHom_iff_subsingleton_stackLieAut]; intro γ₁ γ₂ heval
  have hmap_zero : (𝒳.map (dualNumberZeroSection k).op.toLoc).toFunctor.map γ₁.asIso.hom =
      (𝒳.map (dualNumberZeroSection k).op.toLoc).toFunctor.map γ₂.asIso.hom := congrArg
    (fun α ↦ α.asIso.hom) ((Aut.autMulEquivOfIso (dualNumberPullbackIdIso 𝒳 k x)).injective heval)
  let S₁ := Spec (CommRingCat.of (DualNumber k)); let F := totalHomPresheaf 𝒳 x x
  let p₁ : F.obj (op S₁) := ⟨dualNumberProjHom k, γ₁.asIso.hom⟩
  let p₂ : F.obj (op S₁) := ⟨dualNumberProjHom k, γ₂.asIso.hom⟩
  let y₁ : yoneda.obj S₁ ⟶ F := yonedaEquiv.symm p₁
  let y₂ : yoneda.obj S₁ ⟶ F := yonedaEquiv.symm p₂
  have hp₁ : y₁ ≫ totalHomProj 𝒳 x x = yoneda.map (dualNumberProjHom k) := yonedaEquiv.injective rfl
  have hp₂ : y₂ ≫ totalHomProj 𝒳 x x = yoneda.map (dualNumberProjHom k) := yonedaEquiv.injective rfl
  have hι : yoneda.map (dualNumberZeroSection k) ≫ y₁ =
      yoneda.map (dualNumberZeroSection k) ≫ y₂ := yonedaEquiv.injective <| by
    rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality]
    simp only [y₁, y₂, Equiv.apply_symm_apply]; refine Sigma.ext rfl (heq_of_eq ?_)
    change pullHom γ₁.asIso.hom (dualNumberZeroSection k) _ _ =
      pullHom γ₂.asIso.hom (dualNumberZeroSection k) _ _
    dsimp only [pullHom]; rw [hmap_zero]
  obtain ⟨U, a, ha, _, _⟩ := HasUnramifiedInertia.exists_unramified_etaleAtlas_inertia (𝒳 := 𝒳) x
  let fU : U ⟶ Spec (CommRingCat.of k) := yoneda.preimage (a ≫ totalHomProj 𝒳 x x)
  have hfU_map : yoneda.map fU = a ≫ totalHomProj 𝒳 x x := yoneda.map_preimage _
  have hdiag : yoneda.relativelyRepresentable (Limits.diag F) :=
    Spaces.representableDiagonal_iff_diag.mp
      (HasUnramifiedInertia.isAlgebraicSpace_inertia x).representableDiagonal
  let j : hdiag.pullback (Limits.prod.lift y₁ y₂) ⟶ S₁ := hdiag.snd _
  have hp := hdiag.isPullback (Limits.prod.lift y₁ y₂)
  have hrf : ha.relativelyRepresentable.fst' a ≫ fU = ha.relativelyRepresentable.snd a ≫ fU :=
    yoneda.map_injective <| by
      rw [yoneda.map_comp, yoneda.map_comp, hfU_map, ← Category.assoc, (etaleAtlas_pb ha a).w,
        Category.assoc]
  have := HasRingHomProperty.instIsZariskiLocalAtTarget @Etale.{u} (Q := @RingHom.Etale)
  have : Etale j := descends_diag_pullback (@Etale.{u}) fU ha hp hrf (fun W q v₁ v₂ hv₁ hv₂ ↦
    yoneda.map_injective <| by
      rw [yoneda.map_comp, yoneda.map_comp, hfU_map, ← Category.assoc, hv₁, Category.assoc, hp₁,
        ← Category.assoc, hv₂, Category.assoc, hp₂]) (etale_lift_of_formallyUnramified ha hrf)
  let σ₀ := yoneda.preimage (hp.lift (yoneda.map (dualNumberZeroSection k) ≫ y₁)
    (yoneda.map (dualNumberZeroSection k)) (Limits.prod.hom_ext (by simp) (by simp [hι])))
  obtain ⟨σ, hσj, -⟩ := exists_dualNumber_etale_retraction j σ₀
    (yoneda.map_injective (by rw [yoneda.map_comp, yoneda.map_preimage]; exact hp.lift_snd _ _ _))
  have hy12 : yoneda.map j ≫ y₁ = yoneda.map j ≫ y₂ :=
    (by simpa [Limits.diag] using (hp.w =≫ Limits.prod.fst).symm :
      yoneda.map j ≫ y₁ = hdiag.fst (Limits.prod.lift y₁ y₂)).trans
      (by simpa [Limits.diag] using (hp.w =≫ Limits.prod.snd))
  have hy_eq : y₁ = y₂ := by
    rw [← Category.id_comp y₁, ← yoneda.map_id, ← hσj, yoneda.map_comp, Category.assoc, hy12,
      ← Category.assoc, ← yoneda.map_comp, hσj, yoneda.map_id, Category.id_comp]
  exact Aut.ext (Iso.ext (eq_of_heq (Sigma.ext_iff.mp (yonedaEquiv.symm.injective hy_eq)).2))

/-- If `𝒳` has unramified diagonal, then `stackLieAut 𝒳 k x` is trivial. -/
theorem subsingleton_stackLieAut_of_hasUnramifiedDiagonal {𝒳 : SchPseudofunctor.{u}}
    [HasUnramifiedDiagonal 𝒳] (k : Type u) [Field k]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) : Subsingleton (stackLieAut 𝒳 k x) :=
  subsingleton_stackLieAut_of_hasUnramifiedInertia k x

/-! #### 3B. Kähler Differential Criterion and Infinitesimal Unramifiedness Converse -/

private lemma formallyUnramified_of_forall_algClosed_dualNumber_eq {R A : Type u}
    [CommRing R] [CommRing A] [Algebra R A] [Algebra.FiniteType R A]
    (hExt : ∀ (k : Type u) [Field k] [IsAlgClosed k] (εA : A →+* k) (g₁ : A →+* DualNumber k),
      g₁.comp (algebraMap R A) = ((TrivSqZeroExt.inlHom k k).comp εA).comp (algebraMap R A) →
      (TrivSqZeroExt.fstHom k k k).toRingHom.comp g₁ = εA →
      g₁ = (TrivSqZeroExt.inlHom k k).comp εA) : Algebra.FormallyUnramified R A := by
  have _ : Algebra.EssFiniteType R A := inferInstance
  have _ : Module.Finite A Ω[A⁄R] := inferInstance
  refine ⟨⟨fun x y ↦ ?_⟩⟩
  suffices hann : Module.annihilator A Ω[A⁄R] = ⊤ by
    have h1 := Module.mem_annihilator.mp (hann ▸ Submodule.mem_top : (1 : A) ∈ _)
    rw [← one_smul A x, ← one_smul A y, h1 x, h1 y]
  by_contra hne
  obtain ⟨𝔪, hmax, hle_ann⟩ := Ideal.exists_le_maximal (Module.annihilator A Ω[A⁄R]) hne
  suffices hle_smul : (⊤ : Submodule A Ω[A⁄R]) ≤ 𝔪 • (⊤ : Submodule A Ω[A⁄R]) by
    obtain ⟨r, hr1, hr0⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
      𝔪 (⊤ : Submodule A Ω[A⁄R]) Module.Finite.fg_top hle_smul
    exact hmax.ne_top (Ideal.eq_top_of_isUnit_mem 𝔪 (sub_sub_cancel r 1 ▸
      𝔪.sub_mem (hle_ann (Module.mem_annihilator.mpr fun ω ↦ hr0 ω trivial)) hr1) isUnit_one)
  intro ω₀ _; by_contra hω₀
  let κ : Type u := A ⧸ 𝔪; let _ : Field κ := Ideal.Quotient.field 𝔪; let k := AlgebraicClosure κ
  have _ : IsScalarTower R A k := IsScalarTower.of_algebraMap_eq fun r ↦ by
    rw [IsScalarTower.algebraMap_apply R κ k, IsScalarTower.algebraMap_apply R A κ,
      ← IsScalarTower.algebraMap_apply A κ k]
  have hv₀_ne : ((1 : κ) ⊗ₜ[A] ω₀ : TensorProduct A κ Ω[A⁄R]) ≠ 0 := fun hz ↦ hω₀ <| by
    have hq := congrArg (TensorProduct.quotTensorEquivQuotSMul Ω[A⁄R] 𝔪) hz
    rw [TensorProduct.quotTensorEquivQuotSMul_mk_one_tmul, map_zero] at hq
    exact (Submodule.Quotient.mk_eq_zero _).mp hq
  let b := Module.Basis.ofVectorSpace κ (TensorProduct A κ Ω[A⁄R])
  obtain ⟨idx, hidx⟩ : ∃ idx, b.repr ((1 : κ) ⊗ₜ[A] ω₀) idx ≠ 0 := by
    by_contra! hall; exact hv₀_ne (b.repr.injective (by rw [map_zero]; exact Finsupp.ext hall))
  let ψ : Ω[A⁄R] →ₗ[A] k :=
    { toFun ω := algebraMap κ k (((Finsupp.lapply idx).comp b.repr.toLinearMap) ((1 : κ) ⊗ₜ[A] ω))
      map_add' _ _ := by rw [TensorProduct.tmul_add, map_add, map_add]
      map_smul' a x := by
        rw [show (1 : κ) ⊗ₜ[A] (a • x) = Ideal.Quotient.mk 𝔪 a • ((1 : κ) ⊗ₜ[A] x) by
          rw [← TensorProduct.smul_tmul, TensorProduct.smul_tmul', Algebra.smul_def,
            Ideal.Quotient.algebraMap_eq, smul_eq_mul], map_smul, smul_eq_mul, map_mul,
          Algebra.smul_def, IsScalarTower.algebraMap_apply A κ k, RingHom.id_apply,
          Ideal.Quotient.algebraMap_eq] }
  let der : Derivation R A k := ψ.compDer (KaehlerDifferential.D R A)
  obtain ⟨a₀, ha₀⟩ : ∃ a₀, der a₀ ≠ 0 := by
    by_contra! hall
    have hψ0 : ψ = 0 := Derivation.liftKaehlerDifferential_unique ψ 0 (Derivation.ext hall)
    exact hidx ((injective_iff_map_eq_zero (algebraMap κ k)).mp (RingHom.injective _) _
      (by change ψ ω₀ = 0; rw [hψ0]; rfl))
  let g₁ : A →+* DualNumber k :=
    { toFun a := TrivSqZeroExt.inl (algebraMap A k a) + TrivSqZeroExt.inr (der a)
      map_one' := by simp [der.map_one_eq_zero]
      map_zero' := by simp
      map_add' _ _ := by ext <;> simp [map_add]
      map_mul' _ _ := by ext; · simp [map_mul]
                         · dsimp; rw [der.leibniz]; simp [Algebra.smul_def]; ring }
  have hg12 := hExt k (algebraMap A k) g₁ (by ext r <;> simp [g₁, k]) (by ext a; simp [g₁])
  exact ha₀ (by simpa [g₁] using congrArg (fun g : A →+* DualNumber k ↦
    TrivSqZeroExt.snd (g a₀)) hg12)

private lemma totalHom_dualNumber_eq_of_subsingleton_stackLieAut {𝒳 : SchPseudofunctor.{u}}
    [IsInGroupoids 𝒳] {S : Scheme.{u}} {x y : 𝒳.obj (.mk (op S))}
    {k : Type u} [Field k] (s : Spec (CommRingCat.of k) ⟶ S)
    (hLie : Subsingleton (stackLieAut 𝒳 k ((𝒳.map s.op.toLoc).toFunctor.obj x)))
    {p₁ p₂ : (totalHomPresheaf 𝒳 x y).obj (op (Spec (CommRingCat.of (DualNumber k))))}
    (hp₁ : p₁.1 = dualNumberProjHom k ≫ s) (hp₂ : p₂.1 = dualNumberProjHom k ≫ s)
    (hι : (totalHomPresheaf 𝒳 x y).map (dualNumberZeroSection k).op p₁ =
      (totalHomPresheaf 𝒳 x y).map (dualNumberZeroSection k).op p₂) : p₁ = p₂ := by
  rcases p₁ with ⟨_, φ₁⟩; rcases p₂ with ⟨_, φ₂⟩
  dsimp only at hp₁ hp₂; subst hp₁; subst hp₂; refine Sigma.ext rfl (heq_of_eq ?_)
  have hmap_ι : (𝒳.map (dualNumberZeroSection k).op.toLoc).toFunctor.map φ₁ =
      (𝒳.map (dualNumberZeroSection k).op.toLoc).toFunctor.map φ₂ := by
    have hpull : pullHom φ₁ (dualNumberZeroSection k)
        (dualNumberZeroSection k ≫ dualNumberProjHom k ≫ s)
        (dualNumberZeroSection k ≫ dualNumberProjHom k ≫ s) =
        pullHom φ₂ (dualNumberZeroSection k) (dualNumberZeroSection k ≫ dualNumberProjHom k ≫ s)
        (dualNumberZeroSection k ≫ dualNumberProjHom k ≫ s) := eq_of_heq (Sigma.ext_iff.mp hι).2
    dsimp only [pullHom] at hpull
    exact (cancel_mono ((𝒳.mapComp' _ _ _ _).inv.toNatTrans.app y)).mp
      ((cancel_epi ((𝒳.mapComp' _ _ _ _).hom.toNatTrans.app x)).mp hpull)
  have : IsGroupoid (𝒳.obj (.mk (op (Spec (CommRingCat.of (DualNumber k)))))) := inferInstance
  let i₁ := @asIso _ _ _ _ φ₁ (IsGroupoid.all_isIso φ₁)
  let i₂ := @asIso _ _ _ _ φ₂ (IsGroupoid.all_isIso φ₂)
  let δ : Aut ((𝒳.map (dualNumberProjHom k ≫ s).op.toLoc).toFunctor.obj x) := ⟨i₁ ≪≫ i₂.symm⟩
  let x₀ := (𝒳.map s.op.toLoc).toFunctor.obj x
  let cX : (𝒳.map (dualNumberProjHom k ≫ s).op.toLoc).toFunctor.obj x ≅
      (𝒳.map (dualNumberProjHom k).op.toLoc).toFunctor.obj x₀ :=
    (Cat.Hom.toNatIso (𝒳.mapComp' s.op.toLoc (dualNumberProjHom k).op.toLoc
      (dualNumberProjHom k ≫ s).op.toLoc rfl)).app x
  let γ := Aut.autMulEquivOfIso cX δ
  have hδ_ι : (𝒳.map (dualNumberZeroSection k).op.toLoc).toFunctor.map δ.asIso.hom = 𝟙 _ := by
    change (𝒳.map (dualNumberZeroSection k).op.toLoc).toFunctor.map (φ₁ ≫ i₂.inv) = 𝟙 _
    rw [Functor.map_comp, hmap_ι, ← Functor.map_comp, show φ₂ = i₂.hom from rfl, i₂.hom_inv_id,
      CategoryTheory.Functor.map_id]
  have hγ_one : autDualNumberEvalHom 𝒳 k x₀ γ = 1 := by
    apply (Aut.autMulEquivOfIso (dualNumberPullbackIdIso 𝒳 k x₀)).symm.injective
    simp only [autDualNumberEvalHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, map_one]
    apply Aut.ext; apply Iso.ext
    rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom, Aut.autMulEquivOfIso_apply_asIso]
    dsimp only [Iso.trans_hom, Iso.symm_hom, Aut.one_asIso, Iso.refl_hom]
    rw [Functor.map_comp, Functor.map_comp, hδ_ι, Category.id_comp, ← Functor.map_comp,
      cX.inv_hom_id, CategoryTheory.Functor.map_id]
  have hγ_id : γ = 1 := (injective_autDualNumberEvalHom_iff_subsingleton_stackLieAut 𝒳 k x₀).mpr
    hLie (hγ_one.trans (map_one _).symm)
  have hcomp := congrArg (· ≫ i₂.hom) (congrArg (fun α ↦ α.asIso.hom)
    ((Aut.autMulEquivOfIso cX).injective (hγ_id.trans (map_one _).symm)))
  change (φ₁ ≫ i₂.inv) ≫ i₂.hom = 𝟙 _ ≫ i₂.hom at hcomp
  rwa [Category.assoc, i₂.inv_hom_id, Category.comp_id, Category.id_comp] at hcomp

/-- For a groupoid-fibered pseudofunctor with lfp diagonal, the diagonal is unramified iff
`stackLieAut 𝒳 k x` is trivial over every algebraically closed field `k`. -/
theorem hasUnramifiedDiagonal_iff_forall_algClosed_subsingleton_stackLieAut
    (𝒳 : SchPseudofunctor.{u}) [IsInGroupoids 𝒳] [hLfp : HasLfpDiagonal 𝒳] :
    HasUnramifiedDiagonal 𝒳 ↔
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))),
        Subsingleton (stackLieAut 𝒳 k x) := by
  refine ⟨fun hUnram k _ _ x ↦ @subsingleton_stackLieAut_of_hasUnramifiedDiagonal 𝒳 hUnram k _ x,
    fun hLie ↦ ⟨hLfp.algSpaceDiagonal, fun S x y ↦ ?_⟩⟩
  obtain ⟨U, a, ha, _⟩ := hLfp.exists_lfp_etaleAtlas_totalHom x y
  let fU : U ⟶ S := yoneda.preimage (a ≫ totalHomProj 𝒳 x y)
  have hfU_map : yoneda.map fU = a ≫ totalHomProj 𝒳 x y := yoneda.map_preimage _
  have : LocallyOfFiniteType fU := inferInstance
  refine ⟨U, a, ha, inferInstance, ⟨fun {V hV W hW hWV} ↦ ?_⟩⟩
  let φ := fU.appLE V W hWV; let _ : Algebra Γ(S, V) Γ(U, W) := φ.hom.toAlgebra
  have _ : Algebra.FiniteType Γ(S, V) Γ(U, W) := fU.finiteType_appLE hV hW hWV
  refine formallyUnramified_of_forall_algClosed_dualNumber_eq fun k _ _ εA g₁ hgR hg_fst ↦ ?_
  let g₂ : Γ(U, W) →+* DualNumber k := (TrivSqZeroExt.inlHom k k).comp εA
  let s : Spec (.of k) ⟶ S := Spec.map (CommRingCat.ofHom (εA.comp φ.hom)) ≫ hV.fromSpec
  have hu_over (g : Γ(U, W) →+* DualNumber k) (hg : g.comp φ.hom = g₂.comp φ.hom) :
      (Spec.map (CommRingCat.ofHom g) ≫ hW.fromSpec) ≫ fU = dualNumberProjHom k ≫ s := by
    rw [Category.assoc, ← hV.SpecMap_appLE_fromSpec fU hW hWV, ← Category.assoc, ← Spec.map_comp,
      show φ ≫ CommRingCat.ofHom g = CommRingCat.ofHom (εA.comp φ.hom) ≫
        CommRingCat.ofHom (TrivSqZeroExt.inlHom k k) from CommRingCat.hom_ext hg, Spec.map_comp]
    rfl
  let u₁ := Spec.map (CommRingCat.ofHom g₁) ≫ hW.fromSpec
  let u₂ := Spec.map (CommRingCat.ofHom g₂) ≫ hW.fromSpec
  have hι_u : dualNumberZeroSection k ≫ u₁ = dualNumberZeroSection k ≫ u₂ := by
    dsimp only [u₁, u₂]; rw [← Category.assoc, ← Category.assoc, dualNumberZeroSection,
      dualNumberSplitEpi_section, ← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (Spec.map · ≫ hW.fromSpec)
      (CommRingCat.hom_ext (hg_fst.trans (RingHom.ext fun _ ↦ by simp [g₂])))
  have hproj (u : Spec (.of (DualNumber k)) ⟶ U) (hu : u ≫ fU = dualNumberProjHom k ≫ s) :
      (yonedaEquiv (yoneda.map u ≫ a)).1 = dualNumberProjHom k ≫ s := by
    change yonedaEquiv ((yoneda.map u ≫ a) ≫ totalHomProj 𝒳 x y) = _
    rw [Category.assoc, ← hfU_map, ← yoneda.map_comp, yonedaEquiv_yoneda_map, hu]
  have ha_eq : yoneda.map u₁ ≫ a = yoneda.map u₂ ≫ a := yonedaEquiv.injective <|
    totalHom_dualNumber_eq_of_subsingleton_stackLieAut s (hLie k _)
      (hproj u₁ (hu_over g₁ hgR)) (hproj u₂ (hu_over g₂ rfl)) <| by
        rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality, ← Functor.map_comp_apply,
          ← Functor.map_comp_apply, ← op_comp, ← op_comp, hι_u]
  have hp := etaleAtlas_pb ha (yoneda.map u₂ ≫ a); have := ha.etale_snd (yoneda.map u₂ ≫ a)
  let σ₁ := yoneda.preimage (hp.lift (yoneda.map u₁) (𝟙 _) (by simp [ha_eq]))
  let σ₂ := yoneda.preimage (hp.lift (yoneda.map u₂) (𝟙 _) (by simp))
  have hσ₁U : σ₁ ≫ ha.relativelyRepresentable.fst' _ = u₁ := yoneda.map_injective (by simp [σ₁])
  have hσ₂U : σ₂ ≫ ha.relativelyRepresentable.fst' _ = u₂ := yoneda.map_injective (by simp [σ₂])
  have hσ₁T : σ₁ ≫ ha.relativelyRepresentable.snd _ = 𝟙 _ := yoneda.map_injective (by simp [σ₁])
  have hσ₂T : σ₂ ≫ ha.relativelyRepresentable.snd _ = 𝟙 _ := yoneda.map_injective (by simp [σ₂])
  have hu_eq : u₁ = u₂ := by
    rw [← hσ₁U, dualNumber_etale_section_eq (ha.relativelyRepresentable.snd _) σ₁ σ₂
      (yoneda.map_injective <| hp.hom_ext
        (by rw [← yoneda.map_comp, Category.assoc, hσ₁U, ← yoneda.map_comp, Category.assoc, hσ₂U,
          hι_u])
        (by rw [← yoneda.map_comp, Category.assoc, hσ₁T, ← yoneda.map_comp, Category.assoc, hσ₂T]))
      hσ₁T hσ₂T, hσ₂U]
  exact CommRingCat.hom_ext_iff.mp (Spec.map_inj.mp ((cancel_mono hW.fromSpec).mp hu_eq))

/-- For a groupoid-fibered pseudofunctor with lfp diagonal, unramified inertia is equivalent to
unramified diagonal. -/
theorem hasUnramifiedInertia_iff_hasUnramifiedDiagonal (𝒳 : SchPseudofunctor.{u})
    [IsInGroupoids 𝒳] [HasLfpDiagonal 𝒳] :
    HasUnramifiedInertia 𝒳 ↔ HasUnramifiedDiagonal 𝒳 :=
  ⟨fun hInert ↦ (hasUnramifiedDiagonal_iff_forall_algClosed_subsingleton_stackLieAut 𝒳).mpr
      fun k _ _ x ↦ @subsingleton_stackLieAut_of_hasUnramifiedInertia 𝒳 hInert k _ x,
    fun hDiag ↦ hDiag.toHasUnramifiedInertia⟩

/-- **3-way unramified diagonal equivalence** (`List.TFAE`): `HasUnramifiedDiagonal 𝒳`,
`HasUnramifiedInertia 𝒳`, and triviality of `stackLieAut 𝒳 k x` over all algebraically closed
fields `k` are equivalent. -/
theorem hasUnramifiedDiagonal_tfae (𝒳 : SchPseudofunctor.{u})
    [IsInGroupoids 𝒳] [HasLfpDiagonal 𝒳] :
    [HasUnramifiedDiagonal 𝒳, HasUnramifiedInertia 𝒳,
      ∀ (k : Type u) [Field k] [IsAlgClosed k] (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))),
        Subsingleton (stackLieAut 𝒳 k x)].TFAE := by
  tfae_have 1 ↔ 2 := (hasUnramifiedInertia_iff_hasUnramifiedDiagonal 𝒳).symm
  tfae_have 1 ↔ 3 := hasUnramifiedDiagonal_iff_forall_algClosed_subsingleton_stackLieAut 𝒳
  tfae_finish

/-! #### 3C. Deligne–Mumford Stacks Have Vanishing `stackLieAut` and Unramified Diagonal -/

private lemma twoFiberPoint_iso_eq {𝒳 : SchPseudofunctor.{u}} {U V T : Scheme.{u}}
    {u : 𝒳.obj (.mk (op U))} {v : 𝒳.obj (.mk (op V))} {f : T ⟶ U} {g : T ⟶ V}
    {i₁ i₂ : (𝒳.map f.op.toLoc).toFunctor.obj u ≅ (𝒳.map g.op.toLoc).toFunctor.obj v}
    (h : (⟨f, g, i₁⟩ : TwoFiberPoint 𝒳 u v T) = ⟨f, g, i₂⟩) : i₁ = i₂ := by cases h; rfl

private lemma exists_section_of_etale_surjective_algClosed {k : Type u} [Field k] [IsAlgClosed k]
    {W : Scheme.{u}} (p : W ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType p] [Surjective p] :
    ∃ s : Spec (CommRingCat.of k) ⟶ W, s ≫ p = 𝟙 _ := by
  obtain ⟨w, -⟩ := p.surjective (default : Spec (CommRingCat.of k))
  obtain ⟨_, ⟨V, hV', rfl⟩, hwV, -⟩ :=
    W.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ w) isOpen_univ
  have hV : IsAffineOpen V := hV'
  have : Nontrivial Γ(W, V) := not_subsingleton_iff_nontrivial.mp fun _ ↦
    (hV.isoSpec.hom ⟨w, hwV⟩).isPrime.ne_top (Subsingleton.elim _ _)
  obtain ⟨𝔪, hmax⟩ := Ideal.exists_maximal Γ(W, V)
  let z₀ : Spec Γ(W, V) := ⟨𝔪, hmax.isPrime⟩
  have hz₀ : IsClosed ({z₀} : Set (Spec Γ(W, V))) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal z₀).mpr hmax
  have : LocallyOfFiniteType (hV.fromSpec ≫ p) := inferInstance
  exact ⟨pointOfClosedPoint (hV.fromSpec ≫ p) z₀ hz₀ ≫ hV.fromSpec,
    by rw [Category.assoc, pointOfClosedPoint_comp]⟩

/-- Every Deligne–Mumford stack has trivial `stackLieAut 𝒳 k x` over every algebraically closed
field `k`. -/
theorem subsingleton_stackLieAut_of_isDeligneMumfordStack {𝒳 : SchPseudofunctor.{u}}
    (hDM : IsDeligneMumfordStack 𝒳) (k : Type u) [Field k] [IsAlgClosed k]
    (x : 𝒳.obj (.mk (op (Spec (CommRingCat.of k))))) : Subsingleton (stackLieAut 𝒳 k x) := by
  obtain ⟨U, u, hu⟩ := hDM.exists_etaleAtlas
  let S₁ := Spec (CommRingCat.of (DualNumber k))
  let x₁ := (𝒳.map (dualNumberProjHom k).op.toLoc).toFunctor.obj x
  obtain ⟨W, a, ha, _, _⟩ := hu.exists_etaleAtlas_etale_surjective x₁
  let p : W ⟶ S₁ := yoneda.preimage (a ≫ twoFiberSnd 𝒳 u x₁)
  have hp_map : yoneda.map p = a ≫ twoFiberSnd 𝒳 u x₁ := yoneda.map_preimage _
  obtain ⟨s₀, hs₀⟩ := exists_section_of_etale_surjective_algClosed
    (pullback.snd p (dualNumberZeroSection k))
  obtain ⟨τ, hτp, -⟩ := exists_dualNumber_etale_retraction p
    (s₀ ≫ pullback.fst p (dualNumberZeroSection k))
    (by rw [Category.assoc, pullback.condition, ← Category.assoc, hs₀, Category.id_comp])
  suffices h1 : ∀ γ ∈ stackLieAut 𝒳 k x, γ = 1 from
    ⟨fun ⟨γ₁, hγ₁⟩ ⟨γ₂, hγ₂⟩ ↦ Subtype.ext ((h1 γ₁ hγ₁).trans (h1 γ₂ hγ₂).symm)⟩
  intro γ hγ
  have hγ_ι : (𝒳.map (dualNumberZeroSection k).op.toLoc).toFunctor.map γ.asIso.hom = 𝟙 _ := by
    simpa [Functor.mapAut] using congrArg (fun α ↦ α.asIso.hom)
      ((Aut.autMulEquivOfIso (dualNumberPullbackIdIso 𝒳 k x)).injective (hγ.trans (map_one _).symm))
  let y₁ : yoneda.obj S₁ ⟶ twoFiberPresheaf 𝒳 u x₁ := yoneda.map τ ≫ a
  let q₁ : (twoFiberPresheaf 𝒳 u x₁).obj (op S₁) := yonedaEquiv y₁
  have hq₁_snd : q₁.snd = 𝟙 S₁ := by
    change yonedaEquiv (y₁ ≫ twoFiberSnd 𝒳 u x₁) = 𝟙 S₁
    rw [Category.assoc, ← hp_map, ← yoneda.map_comp, hτp, yoneda.map_id]; rfl
  let q₂ : (twoFiberPresheaf 𝒳 u x₁).obj (op S₁) :=
    ⟨q₁.fst, q₁.snd, q₁.iso ≪≫ (𝒳.map q₁.snd.op.toLoc).toFunctor.mapIso γ.asIso⟩
  let y₂ : yoneda.obj S₁ ⟶ twoFiberPresheaf 𝒳 u x₁ := yonedaEquiv.symm q₂
  have hy₂_snd : y₂ ≫ twoFiberSnd 𝒳 u x₁ = 𝟙 (yoneda.obj S₁) :=
    yonedaEquiv.injective (by change q₂.snd = 𝟙 S₁; exact hq₁_snd)
  have hι_y : yoneda.map (dualNumberZeroSection k) ≫ y₁ =
      yoneda.map (dualNumberZeroSection k) ≫ y₂ := yonedaEquiv.injective <| by
    rw [← yonedaEquiv_naturality y₁, ← yonedaEquiv_naturality y₂]
    simp only [y₂, Equiv.apply_symm_apply]
    change TwoFiberPoint.mk (dualNumberZeroSection k ≫ q₁.fst) (dualNumberZeroSection k ≫ q₁.snd)
        _ = TwoFiberPoint.mk (dualNumberZeroSection k ≫ q₁.fst) (dualNumberZeroSection k ≫ q₁.snd) _
    refine congrArg (TwoFiberPoint.mk _ _) (Iso.ext ?_)
    change pullHom q₁.iso.hom (dualNumberZeroSection k) _ _ =
      pullHom (q₁.iso.hom ≫ (𝒳.map q₁.snd.op.toLoc).toFunctor.map γ.asIso.hom)
        (dualNumberZeroSection k) _ _
    have hmap_γ : ∀ (s : S₁ ⟶ S₁), s = 𝟙 S₁ →
        (𝒳.map (dualNumberZeroSection k).op.toLoc).toFunctor.map
          ((𝒳.map s.op.toLoc).toFunctor.map γ.asIso.hom) = 𝟙 _ := by
      rintro _ rfl
      let hid : (𝒳.map (𝟙 (.mk (op S₁)))).toFunctor.obj x₁ ≅ x₁ :=
        (Cat.Hom.toNatIso (𝒳.mapId (.mk (op S₁)))).app x₁
      have hnat : (𝒳.map (𝟙 (.mk (op S₁)))).toFunctor.map γ.asIso.hom ≫ hid.hom =
          hid.hom ≫ γ.asIso.hom :=
        (Cat.Hom.toNatIso (𝒳.mapId (.mk (op S₁)))).hom.naturality γ.asIso.hom
      apply (cancel_mono ((𝒳.map (dualNumberZeroSection k).op.toLoc).toFunctor.map hid.hom)).mp
      change (𝒳.map (dualNumberZeroSection k).op.toLoc).toFunctor.map
        ((𝒳.map (𝟙 (.mk (op S₁)))).toFunctor.map γ.asIso.hom) ≫ _ = 𝟙 _ ≫ _
      rw [Category.id_comp, ← Functor.map_comp, hnat, Functor.map_comp, hγ_ι, Category.comp_id]
    dsimp only [pullHom]; rw [Functor.map_comp, hmap_γ q₁.snd hq₁_snd, Category.comp_id]
  have hp₂ := etaleAtlas_pb ha y₂; have := ha.etale_snd y₂
  let σ₂₀ := yoneda.preimage (hp₂.lift (yoneda.map (dualNumberZeroSection k ≫ τ))
    (yoneda.map (dualNumberZeroSection k)) (by rw [yoneda.map_comp, Category.assoc]; exact hι_y))
  have hσ₂₀_w : σ₂₀ ≫ ha.relativelyRepresentable.fst' y₂ = dualNumberZeroSection k ≫ τ :=
    yoneda.map_injective (by simp [σ₂₀])
  obtain ⟨σ₂, hσ₂p, hσ₂_ι⟩ := exists_dualNumber_etale_retraction
    (ha.relativelyRepresentable.snd y₂) σ₂₀ (yoneda.map_injective (by simp [σ₂₀]))
  have hτ_eq : τ = σ₂ ≫ ha.relativelyRepresentable.fst' y₂ := dualNumber_etale_section_eq p τ _
    (by rw [← hσ₂₀_w, ← hσ₂_ι, Category.assoc]) hτp (yoneda.map_injective <| by
      rw [yoneda.map_comp, hp_map, yoneda.map_comp, Category.assoc,
        ← Category.assoc (yoneda.map (ha.relativelyRepresentable.fst' y₂)), hp₂.w, Category.assoc,
        hy₂_snd, Category.comp_id, ← yoneda.map_comp, hσ₂p])
  have hy_eq : y₁ = y₂ := by
    change yoneda.map τ ≫ a = y₂
    rw [hτ_eq, yoneda.map_comp, Category.assoc, hp₂.w, ← yoneda.map_comp_assoc, hσ₂p,
      yoneda.map_id, Category.id_comp]
  have hq_iso := twoFiberPoint_iso_eq
    ((congrArg yonedaEquiv hy_eq).trans (Equiv.apply_symm_apply yonedaEquiv q₂))
  have hmap_id : (𝒳.map (𝟙 (.mk (op S₁)))).toFunctor.map γ.asIso.hom = 𝟙 _ := by
    have h1 := (cancel_epi q₁.iso.hom).mp
      ((Category.comp_id q₁.iso.hom).trans (congrArg Iso.hom hq_iso))
    rw [hq₁_snd] at h1; exact h1.symm
  let hid := (Cat.Hom.toNatIso (𝒳.mapId (.mk (op S₁)))).app x₁
  have hnat := (Cat.Hom.toNatIso (𝒳.mapId (.mk (op S₁)))).hom.naturality γ.asIso.hom
  dsimp at hnat; rw [hmap_id, Category.id_comp] at hnat
  exact Aut.ext (Iso.ext ((cancel_epi hid.hom).mp (hnat.symm.trans (Category.comp_id _).symm)))

/-- Every Deligne–Mumford stack with lfp diagonal has unramified diagonal. -/
theorem hasUnramifiedDiagonal_of_isDeligneMumfordStack {𝒳 : SchPseudofunctor.{u}}
    (hDM : IsDeligneMumfordStack 𝒳) [HasLfpDiagonal 𝒳] : HasUnramifiedDiagonal 𝒳 :=
  have := ((satisfiesArtinStackAxiom_iff 𝒳).mp hDM.artinStackAxiom).2
  (hasUnramifiedDiagonal_iff_forall_algClosed_subsingleton_stackLieAut 𝒳).mpr fun k _ _ x ↦
    subsingleton_stackLieAut_of_isDeligneMumfordStack hDM k x

/-- Every lfp Deligne–Mumford stack has unramified diagonal. -/
theorem hasUnramifiedDiagonal_of_isLfpDeligneMumfordStack {𝒳 : SchPseudofunctor.{u}}
    (hDM : IsLfpDeligneMumfordStack 𝒳) : HasUnramifiedDiagonal 𝒳 :=
  have := hDM.lfpDiagonal
  hasUnramifiedDiagonal_of_isDeligneMumfordStack hDM.isDeligneMumfordStack

/-! ### 4. standard Lean axioms Positive and Negative Witnesses -/

private lemma sigma_discrete_ext {F : SchemePresheaf.{u}} {S T : Scheme.{u}}
    {x y : (discreteSchPseudofunctor F).obj (.mk (op S))}
    {p q : (totalHomPresheaf (discreteSchPseudofunctor F) x y).obj (op T)} (h : p.1 = q.1) :
    p = q := by
  rcases p with ⟨p₁, _⟩; rcases q with ⟨q₁, _⟩; dsimp only at h; subst h
  exact congrArg (Sigma.mk p₁)
    (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _)

private noncomputable def discreteTotalHomIsoDiagPullback {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F) {S : Scheme.{u}}
    (x y : (discreteSchPseudofunctor F).obj (.mk (op S))) :
    let hdiag := Spaces.representableDiagonal_iff_diag.mp hF.representableDiagonal
    let gxy := Limits.prod.lift (yonedaEquiv.symm x.down.as) (yonedaEquiv.symm y.down.as)
    yoneda.obj (hdiag.pullback gxy) ≅ totalHomPresheaf (discreteSchPseudofunctor F) x y := by
  intro hdiag gxy; let gx := yonedaEquiv.symm x.down.as; let gy := yonedaEquiv.symm y.down.as
  refine NatIso.ofComponents (fun T ↦ Equiv.toIso
    { toFun := fun u ↦ ⟨u ≫ hdiag.snd gxy, Discrete.eqToHom (by
        have h1 := congrArg (yoneda.map u ≫ · ≫ Limits.prod.fst) (hdiag.w gxy)
        have h2 := congrArg (yoneda.map u ≫ · ≫ Limits.prod.snd) (hdiag.w gxy)
        simp only [Category.assoc, Limits.diag, Limits.prod.lift_fst, Limits.prod.lift_snd,
          Category.comp_id, gxy, ← yoneda.map_comp_assoc] at h1 h2
        have h3 := congrArg yonedaEquiv (h1.symm.trans h2)
        rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality] at h3
        change (((discreteSchPseudofunctor F).map
            (u ≫ hdiag.snd gxy).op.toLoc).toFunctor.obj x).down.as =
          (((discreteSchPseudofunctor F).map
            (u ≫ hdiag.snd gxy).op.toLoc).toFunctor.obj y).down.as
        rw [discreteSchPseudofunctor_map_obj_down_as, discreteSchPseudofunctor_map_obj_down_as]
        simpa [gx, gy, ← Functor.map_comp_apply, ← op_comp] using h3)⟩
      invFun := fun p ↦ hdiag.lift (yoneda.map p.1 ≫ gx) p.1 (by
        have hxy : yoneda.map p.1 ≫ gx = yoneda.map p.1 ≫ gy := yonedaEquiv.injective <| by
          rw [← yonedaEquiv_naturality, ← yonedaEquiv_naturality]
          have hp2 := Discrete.eq_of_hom (p.2 : Discrete.mk _ ⟶ Discrete.mk _)
          change F.map p.1.op x.down.as = F.map p.1.op y.down.as at hp2
          simpa [gx, gy] using hp2
        apply Limits.prod.hom_ext <;> simp [gxy, gx, gy, hxy])
      left_inv := fun u ↦ hdiag.hom_ext (by
        change yoneda.map (hdiag.lift _ (u ≫ hdiag.snd gxy) _) ≫ hdiag.fst gxy = _
        rw [hdiag.lift_fst]
        have h1 := congrArg (yoneda.map u ≫ · ≫ Limits.prod.fst) (hdiag.w gxy)
        simp only [Category.assoc, Limits.diag, Limits.prod.lift_fst, Category.comp_id, gxy,
          ← yoneda.map_comp_assoc] at h1
        exact h1.symm) (hdiag.lift_snd _ _ _)
      right_inv := fun _ ↦ sigma_discrete_ext (hdiag.lift_snd _ _ _) })
    fun {_ _} f ↦ by ext u; exact sigma_discrete_ext (Category.assoc f.unop u _).symm

private lemma discreteTotalHom_descends (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [IsZariskiLocalAtTarget P]
    [P.DescendsAlong (@Surjective.{u} ⊓ @Flat.{u} ⊓ @QuasiCompact.{u})]
    {F : SchemePresheaf.{u}} (hF : Spaces.IsAlgebraicSpace F) {U : Scheme.{u}}
    {a : yoneda.obj U ⟶ F} (ha : Spaces.EtaleAtlas a)
    (hm : P (pullback.lift (f := terminal.from U) (g := terminal.from U)
      (ha.relativelyRepresentable.fst' a) (ha.relativelyRepresentable.snd a)
      (terminal.hom_ext _ _)))
    {S : Scheme.{u}} (x y : (discreteSchPseudofunctor F).obj (.mk (op S))) :
    P (yoneda.preimage ((discreteTotalHomIsoDiagPullback hF x y).hom ≫
      totalHomProj (discreteSchPseudofunctor F) x y)) := by
  let hdiag := Spaces.representableDiagonal_iff_diag.mp hF.representableDiagonal
  let gxy := Limits.prod.lift (yonedaEquiv.symm x.down.as) (yonedaEquiv.symm y.down.as)
  have hcomp : (discreteTotalHomIsoDiagPullback hF x y).hom ≫
      totalHomProj (discreteSchPseudofunctor F) x y = yoneda.map (hdiag.snd gxy) := by ext T u; rfl
  rw [hcomp, yoneda.preimage_map]
  exact descends_diag_pullback P (terminal.from U) ha (hdiag.isPullback gxy)
    (terminal.hom_ext _ _) (fun _ _ _ _ _ _ ↦ terminal.hom_ext _ _) hm

/-- Every algebraic space `F` has unramified diagonal as a discrete stack. -/
theorem hasUnramifiedDiagonal_discrete_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F) : HasUnramifiedDiagonal (discreteSchPseudofunctor F) where
  algSpaceDiagonal :=
    (hasSchemeRepresentableDiagonal_discrete_of_isAlgebraicSpace hF).toHasAlgSpaceDiagonal
  exists_unramified_etaleAtlas_totalHom {S} x y := by
    obtain ⟨U, a, ha⟩ := hF.exists_etaleAtlas
    let π₁ := pullback.fst (terminal.from U) (terminal.from U)
    let m := pullback.lift (f := terminal.from U) (g := terminal.from U)
      (ha.relativelyRepresentable.fst' a) (ha.relativelyRepresentable.snd a) (terminal.hom_ext _ _)
    have := etale_fst'_self ha
    have : LocallyOfFiniteType (m ≫ π₁) := by rw [pullback.lift_fst]; infer_instance
    have : FormallyUnramified (m ≫ π₁) := by rw [pullback.lift_fst]; infer_instance
    have := HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFiniteType.{u}
      (Q := @RingHom.FiniteType)
    have := HasRingHomProperty.instIsZariskiLocalAtTarget @FormallyUnramified.{u}
      (Q := @RingHom.FormallyUnramified)
    exact ⟨_, (discreteTotalHomIsoDiagPullback hF x y).hom, Spaces.EtaleAtlas.of_isIso _,
      discreteTotalHom_descends (@LocallyOfFiniteType.{u}) hF ha
        (locallyOfFiniteType_of_comp m π₁) x y,
      discreteTotalHom_descends (@FormallyUnramified.{u}) hF ha
        (FormallyUnramified.of_comp m π₁) x y⟩

/-- Every algebraic space `F` has unramified inertia as a discrete stack. -/
theorem hasUnramifiedInertia_discrete_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F) : HasUnramifiedInertia (discreteSchPseudofunctor F) :=
  (hasUnramifiedDiagonal_discrete_of_isAlgebraicSpace hF).toHasUnramifiedInertia

/-- Every algebraic space admitting an étale atlas locally of finite type over `⊤` has lfp
diagonal as a discrete stack. -/
theorem hasLfpDiagonal_discrete_of_isAlgebraicSpace {F : SchemePresheaf.{u}}
    (hF : Spaces.IsAlgebraicSpace F)
    (hLft : ∃ (U : Scheme.{u}) (a : yoneda.obj U ⟶ F),
      Spaces.EtaleAtlas a ∧ LocallyOfFiniteType (terminal.from U)) :
    HasLfpDiagonal (discreteSchPseudofunctor F) where
  algSpaceDiagonal :=
    (hasSchemeRepresentableDiagonal_discrete_of_isAlgebraicSpace hF).toHasAlgSpaceDiagonal
  exists_lfp_etaleAtlas_totalHom {S} x y := by
    obtain ⟨U, a, ha, hU_lft⟩ := hLft
    let π₁ := pullback.fst (terminal.from U) (terminal.from U)
    let m := pullback.lift (f := terminal.from U) (g := terminal.from U)
      (ha.relativelyRepresentable.fst' a) (ha.relativelyRepresentable.snd a) (terminal.hom_ext _ _)
    have := etale_fst'_self ha
    have : LocallyOfFinitePresentation (m ≫ π₁) := by rw [pullback.lift_fst]; infer_instance
    have : LocallyOfFiniteType π₁ := MorphismProperty.of_isPullback
      (P := @LocallyOfFiniteType.{u})
      (IsPullback.of_hasPullback (terminal.from U) (terminal.from U)).flip hU_lft
    have := HasRingHomProperty.instIsZariskiLocalAtTarget @LocallyOfFinitePresentation.{u}
      (Q := @RingHom.FinitePresentation)
    exact ⟨_, (discreteTotalHomIsoDiagPullback hF x y).hom, Spaces.EtaleAtlas.of_isIso _,
      discreteTotalHom_descends (@LocallyOfFinitePresentation.{u}) hF ha
        (locallyOfFinitePresentation_of_comp m π₁) x y⟩

/-- Every scheme locally of finite type over `⊤` has lfp diagonal as a discrete stack. -/
theorem hasLfpDiagonal_discrete_yoneda (X : Scheme.{u}) [LocallyOfFiniteType (terminal.from X)] :
    HasLfpDiagonal (discreteSchPseudofunctor (yoneda.obj X)) :=
  hasLfpDiagonal_discrete_of_isAlgebraicSpace (Spaces.IsAlgebraicSpace.yoneda_obj X)
    ⟨X, 𝟙 _, Spaces.EtaleAtlas.of_isIso _, inferInstance⟩

/-- Every discrete stack `discreteSchPseudofunctor F` has trivial `stackLieAut`. -/
theorem subsingleton_stackLieAut_discrete (F : SchemePresheaf.{u}) (k : Type u) [Field k]
    (x : (discreteSchPseudofunctor F).obj (.mk (op (Spec (CommRingCat.of k))))) :
    Subsingleton (stackLieAut (discreteSchPseudofunctor F) k x) :=
  ⟨fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (Aut.ext (Iso.ext
    (@Subsingleton.elim (Discrete.mk _ ⟶ Discrete.mk _) inferInstance _ _)))⟩

/-- Every separated scheme is a separated stack as a discrete stack. -/
theorem isSeparatedStack_discrete_yoneda_of_isSeparated (X : Scheme.{u}) [X.IsSeparated] :
    IsSeparatedStack (discreteSchPseudofunctor (yoneda.obj X)) :=
  HasFiniteDiagonal.toIsSeparatedStack (hasFiniteDiagonal_discrete_yoneda_of_isSeparated X)

/-- Every separated scheme has affine diagonal as a discrete stack. -/
theorem hasAffineDiagonal_discrete_yoneda_of_isSeparated (X : Scheme.{u}) [X.IsSeparated] :
    HasAffineDiagonal (discreteSchPseudofunctor (yoneda.obj X)) :=
  HasFiniteDiagonal.toHasAffineDiagonal (hasFiniteDiagonal_discrete_yoneda_of_isSeparated X)

section BGMObstruction

open PaperLib.AlgebraicGeometry (invertibleSheafStack)

/-- **Sharpness witness (`B𝔾_m`)**: over every field `k`, `1 + ε ∈ k[ε]ˣ` defines a nontrivial
infinitesimal automorphism in `stackLieAut invertibleSheafStack k 𝒪_{Spec k}`. -/
theorem nontrivial_stackLieAut_invertibleSheafStack (k : Type u) [Field k] :
    Nontrivial (stackLieAut invertibleSheafStack.{u} k
      (invertibleSheafStack.trivialObj (Spec (CommRingCat.of k)))) := by
  let S₁ := Spec (CommRingCat.of (DualNumber k))
  let x := invertibleSheafStack.trivialObj (Spec (CommRingCat.of k))
  let y := (invertibleSheafStack.map (dualNumberProjHom k).op.toLoc).toFunctor.obj x
  let u₀ : (DualNumber k)ˣ :=
    ⟨1 + DualNumber.eps, 1 - DualNumber.eps, by ext <;> simp, by ext <;> simp⟩
  let isoΓ := (Scheme.ΓSpecIso (CommRingCat.of (DualNumber k))).symm.commRingCatIsoToRingEquiv
  let u : Γ(S₁, ⊤)ˣ := Units.map isoΓ.toMonoidHom u₀
  let eAut : Aut y ≃* Aut y.of.obj := (coreAutMulEquiv y.of).trans
    (fullyFaithfulAutMulEquiv (SheafOfModules.isInvertible S₁).fullyFaithfulι y.of)
  let α : Aut y := eAut.symm (Scheme.Modules.unitsGlobalSectionsMulEquivAut y.of.obj u)
  have hα_hom : α.asIso.hom.iso.hom.hom = y.of.obj.globalSectionsSmul u :=
    Scheme.Modules.unitsGlobalSectionsMulEquivAut_apply_hom y.of.obj u
  have hι_u : (dualNumberZeroSection k).appTop u = 1 := by
    have h1 : (dualNumberZeroSection k).appTop u = (Scheme.ΓSpecIso (CommRingCat.of k)).inv
        ((TrivSqZeroExt.fstHom k k k).toRingHom u₀.val) := by
      change ((Scheme.ΓSpecIso _).inv ≫ (dualNumberZeroSection k).appTop) u₀.val = _
      rw [dualNumberZeroSection, dualNumberSplitEpi_section,
        ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)]
      rfl
    rw [h1, show (TrivSqZeroExt.fstHom k k k).toRingHom u₀.val = 1 by simp [u₀], map_one]
  have hmem : α ∈ stackLieAut invertibleSheafStack.{u} k x := by
    rw [mem_stackLieAut_iff]
    apply (Aut.autMulEquivOfIso (dualNumberPullbackIdIso invertibleSheafStack k x)).symm.injective
    simp only [autDualNumberEvalHom, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply, map_one]
    apply Aut.ext; apply Iso.ext; apply Core.hom_ext; apply InducedCategory.hom_ext
    change (Scheme.Modules.pullback (dualNumberZeroSection k)).map α.asIso.hom.iso.hom.hom = 𝟙 _
    rw [hα_hom, Scheme.Modules.pullback_map_globalSectionsSmul, hι_u,
      Scheme.Modules.globalSectionsSmul_one]
  refine ⟨⟨⟨α, hmem⟩, 1, fun h ↦ ?_⟩⟩
  have hMod : Scheme.Modules.unitsGlobalSectionsMulEquivAut y.of.obj u = 1 :=
    (eAut.apply_symm_apply _).symm.trans ((congrArg (eAut ·) (congrArg Subtype.val h)).trans
      (map_one eAut))
  have hu₀ : u₀ = 1 := (Units.mapEquiv isoΓ.toMulEquiv).injective
    (((Scheme.Modules.unitsGlobalSectionsMulEquivAut y.of.obj).injective
      (hMod.trans (map_one _).symm)).trans (map_one _).symm)
  simpa [u₀] using congrArg (fun v : (DualNumber k)ˣ ↦ TrivSqZeroExt.snd v.val) hu₀

/-- **Sharpness counterexample (`B𝔾_m`)**: `invertibleSheafStack` fails `HasUnramifiedInertia`. -/
theorem not_hasUnramifiedInertia_invertibleSheafStack :
    ¬ HasUnramifiedInertia invertibleSheafStack.{u} := fun h ↦
  let x := invertibleSheafStack.trivialObj (Spec (CommRingCat.of (ULift.{u} ℚ)))
  have := @subsingleton_stackLieAut_of_hasUnramifiedInertia _ h (ULift.{u} ℚ) _ x
  have := nontrivial_stackLieAut_invertibleSheafStack (ULift.{u} ℚ)
  false_of_nontrivial_of_subsingleton (stackLieAut invertibleSheafStack.{u} (ULift.{u} ℚ) x)

/-- **Sharpness counterexample (`B𝔾_m`)**: `invertibleSheafStack` fails
`HasUnramifiedDiagonal`. -/
theorem not_hasUnramifiedDiagonal_invertibleSheafStack :
    ¬ HasUnramifiedDiagonal invertibleSheafStack.{u} := fun h ↦
  not_hasUnramifiedInertia_invertibleSheafStack h.toHasUnramifiedInertia

/-- **Sharpness counterexample (`B𝔾_m`)**: `invertibleSheafStack` is not Deligne–Mumford. -/
theorem not_isDeligneMumfordStack_invertibleSheafStack :
    ¬ IsDeligneMumfordStack invertibleSheafStack.{u} := fun h ↦
  let k := AlgebraicClosure (ULift.{u} ℚ)
  let x := invertibleSheafStack.trivialObj (Spec (CommRingCat.of k))
  have := subsingleton_stackLieAut_of_isDeligneMumfordStack h k x
  have := nontrivial_stackLieAut_invertibleSheafStack k
  false_of_nontrivial_of_subsingleton (stackLieAut invertibleSheafStack.{u} k x)

end BGMObstruction

end TauCeti.AlgebraicGeometry
