module

public import PaperLib.CategoryTheory.Sites.ColimCoequalizer
public import Mathlib.CategoryTheory.Balanced
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Generator.Basic
public import Mathlib.CategoryTheory.RegularCategory.Basic
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.RegularEpi

import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.DisjointCoproduct
import Mathlib.CategoryTheory.Limits.Types.Coequalizers
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Limits.VanKampen
import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Giraud's Axioms, Stably Exact Forks, and Sheaf Necessity

This module defines exact and stably exact forks, Giraud's axioms (`SatisfiesGiraudAxioms.{v}`),
and Grothendieck topoi (`IsGrothendieckTopos.{v}`), proves Mac Lane--Moerdijk's epimorphism theorem
and `Regular` / `Balanced` instances from Giraud's axioms, proves equivalence invariance of
Giraud's axioms, and verifies that `Sheaf J (Type v)` satisfies Giraud's axioms for every
`v`-small site `(C, J)`.

## Main declarations

- `CategoryTheory.IsExactFork`, `CategoryTheory.IsStablyExactFork`,
  `CategoryTheory.isExactFork_of_isRegularEpi_of_isKernelPair`,
  `CategoryTheory.isKernelPair_pullback`.
- `CategoryTheory.SatisfiesGiraudAxioms`, `CategoryTheory.IsGrothendieckTopos`.
- `CategoryTheory.SatisfiesGiraudAxioms.universalEffectiveEpi_of_epi`,
  `CategoryTheory.SatisfiesGiraudAxioms.regular`,
  `CategoryTheory.SatisfiesGiraudAxioms.balanced`.
- `CategoryTheory.SatisfiesGiraudAxioms.of_equivalence`.
- `CategoryTheory.Types.isVanKampenColimit_of_isColimit_cofan`,
  `CategoryTheory.Sheaf.satisfiesGiraudAxioms`.
-/

@[expose] public section

universe w v' u' v u

namespace CategoryTheory

open Category Limits Opposite PaperLib.CategoryTheory

section Forks

/-- A fork `d₀, d₁ : R ⟶ E` with `q : E ⟶ Q` (`w : d₀ ≫ q = d₁ ≫ q`) is *exact* if `(d₀, d₁)`
is a kernel pair for `q` and `q` exhibits `Q` as a coequalizer of `(d₀, d₁)`. -/
structure IsExactFork {C : Type u} [Category.{v} C] {R E Q : C}
    (d₀ d₁ : R ⟶ E) (q : E ⟶ Q) (w : d₀ ≫ q = d₁ ≫ q) : Prop where
  /-- `(d₀, d₁)` is a kernel pair of `q`. -/
  isKernelPair : IsKernelPair q d₀ d₁
  /-- `q` is a coequalizer of `(d₀, d₁)`. -/
  isCoequalizer : Nonempty (IsColimit (Cofork.ofπ q w))

/-- An exact fork `(d₀, d₁, q)` is *stably exact* if its pullback along every morphism `f : Z' ⟶ Q`
is again an exact fork. -/
structure IsStablyExactFork {C : Type u} [Category.{v} C] [HasPullbacks C] {R E Q : C}
    (d₀ d₁ : R ⟶ E) (q : E ⟶ Q) (w : d₀ ≫ q = d₁ ≫ q) : Prop where
  /-- The original fork is exact. -/
  exact : IsExactFork d₀ d₁ q w
  /-- Pullback along any `f : Z' ⟶ Q` yields an exact fork. -/
  stable : ∀ ⦃Z' : C⦄ (f : Z' ⟶ Q),
    IsExactFork
      (pullback.map (d₀ ≫ q) f q f d₀ (𝟙 Z') (𝟙 Q) (by simp) (by simp))
      (pullback.map (d₀ ≫ q) f q f d₁ (𝟙 Z') (𝟙 Q) (by simp [w]) (by simp))
      (pullback.snd q f)
      (by simp)

/-- Every morphism `q : E ⟶ Q` that is both a regular epimorphism and admits a kernel pair
`(d₀, d₁)` forms an exact fork. -/
theorem isExactFork_of_isRegularEpi_of_isKernelPair {C : Type u} [Category.{v} C] {R E Q : C}
    {d₀ d₁ : R ⟶ E} {q : E ⟶ Q} (hk : IsKernelPair q d₀ d₁) [IsRegularEpi q] :
    IsExactFork d₀ d₁ q hk.w := by
  let hreg := IsRegularEpi.getStruct q
  let hpair (s : Cofork d₀ d₁) : hreg.left ≫ s.π = hreg.right ≫ s.π := by
    have h : hreg.left ≫ q = hreg.right ≫ q := hreg.w
    have hu₁ : hk.lift hreg.left hreg.right h ≫ d₀ = hreg.left := hk.lift_fst _ _ _
    have hu₂ : hk.lift hreg.left hreg.right h ≫ d₁ = hreg.right := hk.lift_snd _ _ _
    calc hreg.left ≫ s.π = (hk.lift hreg.left hreg.right h ≫ d₀) ≫ s.π := by rw [hu₁]
      _ = hk.lift hreg.left hreg.right h ≫ d₀ ≫ s.π := assoc _ _ _
      _ = hk.lift hreg.left hreg.right h ≫ d₁ ≫ s.π := by rw [s.condition]
      _ = (hk.lift hreg.left hreg.right h ≫ d₁) ≫ s.π := (assoc _ _ _).symm
      _ = hreg.right ≫ s.π := by rw [hu₂]
  refine ⟨hk, ⟨Cofork.IsColimit.mk _ (fun s ↦ hreg.isColimit.desc (Cofork.ofπ s.π (hpair s)))
    (fun s ↦ hreg.isColimit.fac (Cofork.ofπ s.π (hpair s)) WalkingParallelPair.one)
    (fun s m hm ↦ by
      rw [← cancel_epi q]
      exact hm.trans (by
        simpa using (hreg.isColimit.fac (Cofork.ofπ s.π (hpair s))
          WalkingParallelPair.one).symm))⟩⟩

/-- Pullback pasting for kernel pairs: if `(d₀, d₁)` is a kernel pair of `q : E ⟶ Q`, then its
pullback along `f : Z' ⟶ Q` is a kernel pair of `pullback.snd q f`. -/
theorem isKernelPair_pullback {C : Type u} [Category.{v} C] [HasPullbacks C] {R E Q Z' : C}
    {d₀ d₁ : R ⟶ E} {q : E ⟶ Q} (hk : IsKernelPair q d₀ d₁) (f : Z' ⟶ Q) :
    IsKernelPair (pullback.snd q f)
      (pullback.map (d₀ ≫ q) f q f d₀ (𝟙 Z') (𝟙 Q) (by simp) (by simp))
      (pullback.map (d₀ ≫ q) f q f d₁ (𝟙 Z') (𝟙 Q) (by simp [hk.w]) (by simp)) := by
  let d₀' := pullback.map (d₀ ≫ q) f q f d₀ (𝟙 Z') (𝟙 Q) (by simp) (by simp)
  let d₁' := pullback.map (d₀ ≫ q) f q f d₁ (𝟙 Z') (𝟙 Q) (by simp [hk.w]) (by simp)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (by simp) (fun s ↦ ?_)
    (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_))
  · let u : s.pt ⟶ R :=
      hk.lift (s.fst ≫ pullback.fst q f) (s.snd ≫ pullback.fst q f) (by
        rw [assoc, assoc, pullback.condition, reassoc_of% s.condition])
    refine pullback.lift u (s.fst ≫ pullback.snd q f) ?_
    dsimp only [u]
    rw [hk.lift_fst_assoc, assoc, pullback.condition, ← assoc]
  · apply pullback.hom_ext
    · dsimp [d₀']
      rw [assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact hk.lift_fst _ _ _
    · dsimp [d₀']
      rw [assoc, pullback.lift_snd, comp_id, pullback.lift_snd]
  · apply pullback.hom_ext
    · dsimp [d₁']
      rw [assoc, pullback.lift_fst, pullback.lift_fst_assoc]
      exact hk.lift_snd _ _ _
    · dsimp [d₁']
      rw [assoc, pullback.lift_snd, comp_id, pullback.lift_snd]
      exact s.condition
  · have h₁ : m ≫ d₀' = s.fst := hm₁
    have h₂ : m ≫ d₁' = s.snd := hm₂
    refine pullback.hom_ext (f := d₀ ≫ q) (g := f) (hk.hom_ext ?_ ?_) ?_
    · have h₁' : (m ≫ pullback.fst (d₀ ≫ q) f) ≫ d₀ = s.fst ≫ pullback.fst q f := by
        simpa [d₀', assoc] using h₁ =≫ pullback.fst q f
      rw [h₁', pullback.lift_fst, hk.lift_fst]
    · have h₂' : (m ≫ pullback.fst (d₀ ≫ q) f) ≫ d₁ = s.snd ≫ pullback.fst q f := by
        simpa [d₁', assoc] using h₂ =≫ pullback.fst q f
      rw [h₂', pullback.lift_fst, hk.lift_snd]
    · have h₁'' : m ≫ pullback.snd (d₀ ≫ q) f = s.fst ≫ pullback.snd q f := by
        simpa [d₀', assoc] using h₁ =≫ pullback.snd q f
      rw [h₁'', pullback.lift_snd]

private lemma isExactFork_of_iso {C : Type u} [Category.{v} C] {R R' E E' Q Q' : C}
    {d₀ d₁ : R ⟶ E} {q : E ⟶ Q} {w : d₀ ≫ q = d₁ ≫ q}
    {d₀' d₁' : R' ⟶ E'} {q' : E' ⟶ Q'} {w' : d₀' ≫ q' = d₁' ≫ q'}
    (eR : R ≅ R') (eE : E ≅ E') (eQ : Q ≅ Q')
    (hd₀ : d₀ ≫ eE.hom = eR.hom ≫ d₀') (hd₁ : d₁ ≫ eE.hom = eR.hom ≫ d₁')
    (hq : q ≫ eQ.hom = eE.hom ≫ q') (hx : IsExactFork d₀ d₁ q w) :
    IsExactFork d₀' d₁' q' w' := by
  refine ⟨?_, ⟨?_⟩⟩
  · exact hx.isKernelPair.of_iso eR eE eE eQ hd₀ hd₁ hq hq
  · exact (Cofork.isColimitEquivOfIsos (Cofork.ofπ q w) (Cofork.ofπ q' w')
      eR eE eQ hd₀.symm hd₁.symm (by simp [hq])) hx.isCoequalizer.some

private lemma isExactFork_map_of_equivalence {ℰ₁ : Type u} [Category.{v} ℰ₁]
    {ℰ₂ : Type u'} [Category.{v'} ℰ₂] (F : ℰ₁ ⥤ ℰ₂) [F.IsEquivalence]
    {R E Q : ℰ₁} {d₀ d₁ : R ⟶ E} {q : E ⟶ Q} {w : d₀ ≫ q = d₁ ≫ q}
    (hx : IsExactFork d₀ d₁ q w) :
    IsExactFork (F.map d₀) (F.map d₁) (F.map q) (by rw [← F.map_comp, w, F.map_comp]) where
  isKernelPair := hx.isKernelPair.map F
  isCoequalizer := ⟨isColimitCoforkMapOfIsColimit F _ hx.isCoequalizer.some⟩

private noncomputable def equivalenceRelation_map {C : Type*} [Category* C]
    {D : Type*} [Category* D] {R X : C} {p₁ p₂ : R ⟶ X}
    (e : EquivalenceRelation p₁ p₂) (F : C ⥤ D)
    [JointlyMono₂ (F.map p₁) (F.map p₂)] [PreservesLimitsOfShape WalkingCospan F] :
    EquivalenceRelation (F.map p₁) (F.map p₂) where
  __ := e.toReflexiveRelation.map F
  __ := e.toSymmetricRelation.map F
  __ := e.toTransitiveRelation.map F

private noncomputable def pullbackMapIso {C : Type*} [Category* C]
    {X₁ Y₁ Z₁ X₂ Y₂ Z₂ : C} (f₁ : X₁ ⟶ Z₁) (g₁ : Y₁ ⟶ Z₁) (f₂ : X₂ ⟶ Z₂) (g₂ : Y₂ ⟶ Z₂)
    [HasPullback f₁ g₁] [HasPullback f₂ g₂]
    (eX : X₁ ≅ X₂) (eY : Y₁ ≅ Y₂) (eZ : Z₁ ≅ Z₂)
    (hf : f₁ ≫ eZ.hom = eX.hom ≫ f₂) (hg : g₁ ≫ eZ.hom = eY.hom ≫ g₂) :
    pullback f₁ g₁ ≅ pullback f₂ g₂ where
  hom := pullback.map f₁ g₁ f₂ g₂ eX.hom eY.hom eZ.hom hf hg
  inv := pullback.map f₂ g₂ f₁ g₁ eX.inv eY.inv eZ.inv
    (by
      calc f₂ ≫ eZ.inv = (eX.inv ≫ eX.hom ≫ f₂) ≫ eZ.inv := by simp
        _ = eX.inv ≫ (f₁ ≫ eZ.hom) ≫ eZ.inv := by rw [← hf, assoc]
        _ = eX.inv ≫ f₁ := by simp)
    (by
      calc g₂ ≫ eZ.inv = (eY.inv ≫ eY.hom ≫ g₂) ≫ eZ.inv := by simp
        _ = eY.inv ≫ (g₁ ≫ eZ.hom) ≫ eZ.inv := by rw [← hg, assoc]
        _ = eY.inv ≫ g₁ := by simp)
  hom_inv_id := by ext <;> simp
  inv_hom_id := by ext <;> simp

end Forks

section Axioms

/-- Giraud's five axioms for a category `ℰ : Type u` with `v`-small hom-sets and finite limits. -/
@[pp_with_univ]
structure SatisfiesGiraudAxioms (ℰ : Type u) [Category.{v} ℰ] [HasFiniteLimits ℰ] : Prop where
  /-- (i.a) `ℰ` has `v`-small coproducts. -/
  hasCoproducts : HasCoproducts.{v} ℰ
  /-- (i.b) `v`-small coproducts in `ℰ` are disjoint. -/
  coproductsDisjoint : ∀ (α : Type v), CoproductsOfShapeDisjoint ℰ α
  /-- (i.c) `v`-small coproducts in `ℰ` are universal (stable under pullback). -/
  hasUniversalCoproducts : HasUniversalCoproducts.{v} ℰ
  /-- (ii) Every epimorphism in `ℰ` is a regular epimorphism (coequalizer). -/
  isRegularEpiCategory : IsRegularEpiCategory ℰ
  /-- (iii) Every equivalence relation in `ℰ` is a kernel pair of its quotient coequalizer. -/
  allEquivalenceRelationsEffective : ∀ {R E : ℰ} (p₁ p₂ : R ⟶ E),
    IsEquivalenceRelation p₁ p₂ →
      ∃ (Q : ℰ) (q : E ⟶ Q) (w : p₁ ≫ q = p₂ ≫ q), IsExactFork p₁ p₂ q w
  /-- (iv) Every exact fork in `ℰ` is stably exact. -/
  stablyExactForks : ∀ {R E Q : ℰ} (d₀ d₁ : R ⟶ E) (q : E ⟶ Q) (w : d₀ ≫ q = d₁ ≫ q),
    IsExactFork d₀ d₁ q w → IsStablyExactFork d₀ d₁ q w
  /-- (v) `ℰ` admits a `v`-small generating (separating) set of objects. -/
  hasSmallGeneratingSet : ∃ (I : Type v) (G : I → ℰ),
    ObjectProperty.IsSeparating (ObjectProperty.ofObj G)

/-- A locally `v`-small category `ℰ` is a Grothendieck topos (relative to universe `v`) if there
exists a `v`-small category `C` and a Grothendieck topology `J` on `C` such that `ℰ` is
equivalent to `Sheaf J (Type v)`. -/
@[pp_with_univ]
def IsGrothendieckTopos (ℰ : Type u) [Category.{v} ℰ] : Prop :=
  ∃ (C : Type v) (_ : SmallCategory C) (J : GrothendieckTopology C),
    Nonempty (ℰ ≌ Sheaf J (Type v))

/-- Every sheaf category `Sheaf J (Type v)` over a `v`-small site `(C, J)` is a Grothendieck
topos relative to universe `v`. -/
@[simp]
theorem isGrothendieckTopos_sheaf {C : Type v} [SmallCategory C] (J : GrothendieckTopology C) :
    IsGrothendieckTopos.{v} (Sheaf J (Type v)) :=
  ⟨C, inferInstance, J, ⟨Equivalence.refl⟩⟩

namespace SatisfiesGiraudAxioms

variable {ℰ : Type u} [Category.{v} ℰ] [HasFiniteLimits ℰ]

/-- Mac Lane--Moerdijk epimorphism lemma: in a category satisfying Giraud's axioms, every
epimorphism is a universally effective epimorphism. -/
theorem universalEffectiveEpi_of_epi (hG : SatisfiesGiraudAxioms.{v} ℰ)
    {X Y : ℰ} (f : X ⟶ Y) [Epi f] : UniversalEffectiveEpi f := by
  have instReg : IsRegularEpiCategory ℰ := hG.isRegularEpiCategory
  have instRegF : IsRegularEpi f := IsRegularEpiCategory.regularEpiOfEpi f
  have hex : IsExactFork (pullback.fst f f) (pullback.snd f f) f pullback.condition :=
    isExactFork_of_isRegularEpi_of_isKernelPair (IsKernelPair.of_hasPullback f)
  have hst := hG.stablyExactForks _ _ f pullback.condition hex
  rw [universalEffectiveEpi_iff_forall_pullback_fst]
  intro Z g
  have hco := (hst.stable g).isCoequalizer.some
  have instRegSnd : IsRegularEpi (pullback.snd f g) := ⟨⟨Cofork.IsColimit.regularEpi hco⟩⟩
  have instEffSnd : EffectiveEpi (pullback.snd f g) := inferInstance
  let e : Arrow.mk (pullback.snd f g) ≅ Arrow.mk (pullback.fst g f) :=
    Arrow.isoMk (pullbackSymmetry f g) (Iso.refl Z) (by simp)
  exact (effectiveEpi_iff_of_arrowIso e).mp instEffSnd

/-- Every category satisfying Giraud's axioms is a regular category. -/
theorem regular (hG : SatisfiesGiraudAxioms.{v} ℰ) : Regular ℰ where
  hasCoequalizer_of_isKernelPair {X Y Z f g₁ g₂} hk := by
    have : IsEquivalenceRelation g₁ g₂ :=
      ⟨⟨hk.equivalenceRelation f g₁ g₂ (pullback.isLimit g₂ g₁)⟩⟩
    obtain ⟨Q, q, w, hfork⟩ := hG.allEquivalenceRelationsEffective g₁ g₂ ‹_›
    exact HasColimit.mk ⟨Cofork.ofπ q w, hfork.isCoequalizer.some⟩
  regularEpiIsStableUnderBaseChange := ⟨fun {X Y Y' S f g f' g'} hpb hg ↦ by
    have instReg : IsRegularEpiCategory ℰ := hG.isRegularEpiCategory
    rw [MorphismProperty.regularEpi_iff] at hg ⊢
    have instEff : EffectiveEpi g := inferInstance
    have instUni : UniversalEffectiveEpi g := hG.universalEffectiveEpi_of_epi g
    have instEffSnd : EffectiveEpi g' := PaperLib.CategoryTheory.IsPullback.effectiveEpi_snd hpb
    infer_instance⟩

/-- Every category satisfying Giraud's axioms is balanced. -/
theorem balanced (hG : SatisfiesGiraudAxioms.{v} ℰ) : Balanced ℰ where
  isIso_of_mono_of_epi {X Y} f _ _ := by
    have instReg : IsRegularEpiCategory ℰ := hG.isRegularEpiCategory
    have instRegF : IsRegularEpi f := IsRegularEpiCategory.regularEpiOfEpi f
    exact isIso_of_mono_of_strongEpi f

/-- Equivalence invariance of Giraud's axioms across categories with the same hom universe `v`. -/
theorem of_equivalence {ℰ₁ : Type u} [Category.{v} ℰ₁] [HasFiniteLimits ℰ₁]
    {ℰ₂ : Type u'} [Category.{v} ℰ₂] [HasFiniteLimits ℰ₂]
    (e : ℰ₁ ≌ ℰ₂) (hG : SatisfiesGiraudAxioms.{v} ℰ₁) :
    SatisfiesGiraudAxioms.{v} ℰ₂ := by
  have instCop₁ : HasCoproducts.{v} ℰ₁ := hG.hasCoproducts
  have instReg₁ : IsRegularEpiCategory ℰ₁ := hG.isRegularEpiCategory
  have instCop₂ : HasCoproducts.{v} ℰ₂ := fun _ ↦
    Adjunction.hasColimitsOfShape_of_equivalence e.inverse
  have hDisj₂ : ∀ α : Type v, CoproductsOfShapeDisjoint ℰ₂ α := fun α ↦ ⟨fun X ↦ by
    have instD₁ : CoproductDisjoint (fun i ↦ e.inverse.obj (X i)) :=
      (hG.coproductsDisjoint α).coproductDisjoint _
    refine ⟨fun {c} hc {i j} hij s hs ↦ ?_, fun {c} hc i ↦ ?_⟩
    · let eDisc : Discrete.functor (fun k ↦ e.inverse.obj (X k)) ≅
          Discrete.functor X ⋙ e.inverse := Discrete.natIso fun _ ↦ Iso.refl _
      let c₁ : Cofan (fun k ↦ e.inverse.obj (X k)) :=
        (Cocone.precompose eDisc.hom).obj (e.inverse.mapCocone c)
      have hc₁ : IsColimit c₁ :=
        (IsColimit.precomposeHomEquiv eDisc _).symm (isColimitOfPreserves e.inverse hc)
      have hinj (k : α) : c₁.inj k = e.inverse.map (c.inj k) := by
        simp [c₁, eDisc, Cofan.inj]
      let s₁ : PullbackCone (c₁.inj i) (c₁.inj j) :=
        PullbackCone.mk (e.inverse.map s.fst) (e.inverse.map s.snd) (by
          rw [hinj, hinj, ← e.inverse.map_comp, ← e.inverse.map_comp, s.condition])
      have hs_mk : IsLimit (PullbackCone.mk s.fst s.snd s.condition) :=
        IsLimit.ofIsoLimit hs (PullbackCone.ext (Iso.refl _) (by simp) (by simp))
      have hs' := isLimitPullbackConeMapOfIsLimit e.inverse s.condition hs_mk
      have hs₁ : IsLimit s₁ := by
        let mkT (t : PullbackCone (c₁.inj i) (c₁.inj j)) :
            PullbackCone (e.inverse.map (c.inj i)) (e.inverse.map (c.inj j)) :=
          PullbackCone.mk t.fst t.snd (by rw [← hinj, ← hinj]; exact t.condition)
        refine PullbackCone.IsLimit.mk _ (fun t ↦ hs'.lift (mkT t))
          (fun t ↦ hs'.fac (mkT t) WalkingCospan.left)
          (fun t ↦ hs'.fac (mkT t) WalkingCospan.right)
          fun t m hm₁ hm₂ ↦ hs'.hom_ext (fun k ↦ match k with
            | WalkingCospan.left =>
                hm₁.trans (hs'.fac (mkT t) WalkingCospan.left).symm
            | WalkingCospan.right =>
                hm₂.trans (hs'.fac (mkT t) WalkingCospan.right).symm
            | WalkingCospan.one => by
                have hleft : m ≫ e.inverse.map s.fst = hs'.lift (mkT t) ≫ e.inverse.map s.fst :=
                  hm₁.trans (hs'.fac (mkT t) WalkingCospan.left).symm
                simpa only [PullbackCone.mk_π_app, cospan_left, assoc] using
                  hleft =≫ e.inverse.map (c.inj i))
      have hinit₁ : IsInitial (e.inverse.obj s.pt) :=
        Limits.IsInitial.ofCoproductDisjointOfIsColimitOfIsLimit hij hc₁ hs₁
      exact ⟨{
        desc sZ := e.counitIso.inv.app s.pt ≫
          e.functor.map (hinit₁.to (e.inverse.obj sZ.pt)) ≫ e.counitIso.hom.app sZ.pt
        uniq sZ m _ := by
          have hm : (e.counitIso.app s.pt).hom ≫ m =
              e.functor.map (hinit₁.to (e.inverse.obj sZ.pt)) ≫ e.counitIso.hom.app sZ.pt :=
            (e.toAdjunction.homEquiv (e.inverse.obj s.pt) sZ.pt).injective
              (hinit₁.hom_ext _ _)
          have hm' := congrArg ((e.counitIso.app s.pt).inv ≫ ·) hm
          simpa [assoc] using hm' }⟩
    · let eDisc : Discrete.functor (fun k ↦ e.inverse.obj (X k)) ≅
          Discrete.functor X ⋙ e.inverse := Discrete.natIso fun _ ↦ Iso.refl _
      let c₁ : Cofan (fun k ↦ e.inverse.obj (X k)) :=
        (Cocone.precompose eDisc.hom).obj (e.inverse.mapCocone c)
      have hc₁ : IsColimit c₁ :=
        (IsColimit.precomposeHomEquiv eDisc _).symm (isColimitOfPreserves e.inverse hc)
      have hmono : Mono (c₁.inj i) := instD₁.mono_inj hc₁ i
      have hmono' : Mono (e.inverse.map (c.inj i)) := by simpa [c₁, Cofan.inj] using hmono
      exact e.inverse.mono_of_mono_map hmono'⟩
  have hUni₂ : HasUniversalCoproducts.{v} ℰ₂ := fun α ↦ ⟨fun B c hc ↦ by
    apply IsUniversalColimit.of_mapCocone e.inverse
    let eDisc : Discrete.functor (fun k ↦ e.inverse.obj (B k)) ≅
        Discrete.functor B ⋙ e.inverse := Discrete.natIso fun _ ↦ Iso.refl _
    let c₁ : Cofan (fun k ↦ e.inverse.obj (B k)) :=
      (Cocone.precompose eDisc.hom).obj (e.inverse.mapCocone c)
    have hc₁ : IsColimit c₁ :=
      (IsColimit.precomposeHomEquiv eDisc _).symm (isColimitOfPreserves e.inverse hc)
    have huc₁ : IsUniversalColimit c₁ :=
      (hG.hasUniversalCoproducts α).isUniversalColimit _ c₁ hc₁
    exact (IsUniversalColimit.precompose_isIso eDisc.inv huc₁).of_iso
      (Cocone.ext (Iso.refl _) fun j ↦ by simp [c₁])⟩
  have hnat_inv {A B : ℰ₂} (k : A ⟶ B) :
      k ≫ e.counitIso.inv.app B =
        e.counitIso.inv.app A ≫ e.functor.map (e.inverse.map k) := by
    simp
  have hnat_hom {A B : ℰ₂} (k : A ⟶ B) :
      e.functor.map (e.inverse.map k) ≫ e.counitIso.hom.app B =
        e.counitIso.hom.app A ≫ k := by
    simp
  have instReg₂ : IsRegularEpiCategory ℰ₂ := ⟨fun {X Y} f _ ↦ by
    have : Epi (e.inverse.map f) := inferInstance
    have hreg := (IsRegularEpiCategory.regularEpiOfEpi (e.inverse.map f)).getStruct
    have hc₁ := isColimitCoforkMapOfIsColimit e.functor _ hreg.isColimit
    refine ⟨⟨{
      W := e.functor.obj hreg.W
      left := e.functor.map hreg.left ≫ e.counitIso.hom.app X
      right := e.functor.map hreg.right ≫ e.counitIso.hom.app X
      w := by
        rw [assoc, assoc, ← hnat_hom f, ← e.functor.map_comp_assoc, hreg.w,
          e.functor.map_comp_assoc]
      isColimit := (Cofork.isColimitEquivOfIsos _ _ (Iso.refl _) (e.counitIso.app X)
        (e.counitIso.app Y) (by simp) (by simp) (by simp)) hc₁ }⟩⟩⟩
  refine ⟨instCop₂, hDisj₂, hUni₂, instReg₂, ?_, ?_, ?_⟩
  · intro R E p₁ p₂ hp
    obtain ⟨⟨eqv⟩⟩ := hp
    have : JointlyMono₂ (e.inverse.map p₁) (e.inverse.map p₂) := ⟨fun {Z} f g h₁ h₂ ↦ by
      apply e.functor.map_injective
      rw [← cancel_mono (e.counitIso.hom.app R)]
      apply eqv.right_cancellation
      · rw [assoc, assoc, ← hnat_hom p₁, ← e.functor.map_comp_assoc, h₁,
          e.functor.map_comp_assoc]
      · rw [assoc, assoc, ← hnat_hom p₂, ← e.functor.map_comp_assoc, h₂,
          e.functor.map_comp_assoc]⟩
    have : IsEquivalenceRelation (e.inverse.map p₁) (e.inverse.map p₂) :=
      ⟨⟨equivalenceRelation_map eqv e.inverse⟩⟩
    obtain ⟨Q₁, q₁, w₁, hfork₁⟩ := hG.allEquivalenceRelationsEffective _ _ ‹_›
    let q : E ⟶ e.functor.obj Q₁ := e.counitIso.inv.app E ≫ e.functor.map q₁
    have hw : p₁ ≫ q = p₂ ≫ q := by
      dsimp only [q]
      rw [← assoc, hnat_inv p₁, ← assoc, hnat_inv p₂, assoc, assoc, ← e.functor.map_comp,
        ← e.functor.map_comp, w₁]
    refine ⟨e.functor.obj Q₁, q, hw, ?_⟩
    refine isExactFork_of_iso (e.counitIso.app R) (e.counitIso.app E) (Iso.refl _)
      (hnat_hom p₁) (hnat_hom p₂)
      (by
        rw [Iso.refl_hom, comp_id]
        dsimp only [q]
        change e.functor.map q₁ = (e.counitIso.app E).hom ≫ (e.counitIso.app E).inv ≫ _
        rw [Iso.hom_inv_id_assoc])
      (isExactFork_map_of_equivalence e.functor hfork₁)
  · intro R E Q d₀ d₁ q w hx
    refine ⟨hx, fun {Z'} f ↦ ?_⟩
    have hx₁ : IsExactFork (e.inverse.map d₀) (e.inverse.map d₁) (e.inverse.map q)
        (by rw [← e.inverse.map_comp, w, e.inverse.map_comp]) :=
      isExactFork_map_of_equivalence e.inverse hx
    have hst₁ := (hG.stablyExactForks _ _ _ _ hx₁).stable (e.inverse.map f)
    have hco₂ := isExactFork_map_of_equivalence e.functor hst₁
    let pbE : e.functor.obj (pullback (e.inverse.map q) (e.inverse.map f)) ≅ pullback q f :=
      PreservesPullback.iso e.functor _ _ ≪≫
        pullbackMapIso _ _ q f (e.counitIso.app E) (e.counitIso.app Z') (e.counitIso.app Q)
          (by simp) (by simp)
    let pbR : e.functor.obj
        (pullback (e.inverse.map d₀ ≫ e.inverse.map q) (e.inverse.map f)) ≅
          pullback (d₀ ≫ q) f :=
      PreservesPullback.iso e.functor _ _ ≪≫
        pullbackMapIso _ _ (d₀ ≫ q) f (e.counitIso.app R) (e.counitIso.app Z') (e.counitIso.app Q)
          (by simp) (by simp)
    refine isExactFork_of_iso pbR pbE (e.counitIso.app Z') ?_ ?_ ?_ hco₂
    · apply pullback.hom_ext
      · simp [pbR, pbE, pullbackMapIso]
      · simp [pbR, pbE, pullbackMapIso]
    · apply pullback.hom_ext
      · simp [pbR, pbE, pullbackMapIso]
      · simp [pbR, pbE, pullbackMapIso]
    · simp [pbE, pullbackMapIso]
  · obtain ⟨I, G, hsep⟩ := hG.hasSmallGeneratingSet
    refine ⟨I, fun i ↦ e.functor.obj (G i), fun X Y u v huv ↦ ?_⟩
    apply e.inverse.map_injective
    refine hsep _ _ fun A hA h ↦ ?_
    obtain ⟨i, rfl⟩ := (ObjectProperty.ofObj_iff G A).mp hA
    have h1 := huv _ (ObjectProperty.ofObj_apply _ i) (e.functor.map h ≫ e.counitIso.hom.app X)
    have h2 : e.inverse.map (e.functor.map h ≫ e.counitIso.hom.app X ≫ u) =
        e.inverse.map (e.functor.map h ≫ e.counitIso.hom.app X ≫ v) := by
      simpa [assoc] using congrArg e.inverse.map h1
    have hnat : h ≫ e.unit.app (e.inverse.obj X) =
        e.unit.app (G i) ≫ e.inverse.map (e.functor.map h) := by
      simp
    calc
      h ≫ e.inverse.map u
          = h ≫ (e.unit.app (e.inverse.obj X) ≫ e.inverse.map (e.counit.app X)) ≫
              e.inverse.map u := by simp
      _ = (h ≫ e.unit.app (e.inverse.obj X)) ≫
            (e.inverse.map (e.counit.app X) ≫ e.inverse.map u) := by simp only [assoc]
      _ = (e.unit.app (G i) ≫ e.inverse.map (e.functor.map h)) ≫
            (e.inverse.map (e.counit.app X) ≫ e.inverse.map u) := by rw [hnat]
      _ = e.unit.app (G i) ≫ e.inverse.map (e.functor.map h ≫ e.counit.app X ≫ u) := by
          simp only [assoc, e.inverse.map_comp]
      _ = e.unit.app (G i) ≫ e.inverse.map (e.functor.map h ≫ e.counit.app X ≫ v) :=
          congrArg (e.unit.app (G i) ≫ ·) h2
      _ = (e.unit.app (G i) ≫ e.inverse.map (e.functor.map h)) ≫
            (e.inverse.map (e.counit.app X) ≫ e.inverse.map v) := by
          simp only [assoc, e.inverse.map_comp]
      _ = h ≫ (e.unit.app (e.inverse.obj X) ≫ e.inverse.map (e.counit.app X)) ≫
            e.inverse.map v := by rw [← hnat]; simp only [assoc]
      _ = h ≫ e.inverse.map v := by simp

end SatisfiesGiraudAxioms

end Axioms

section SheafNecessity

namespace Types

/-- Every colimit cofan in `Type u` is a van Kampen colimit. -/
theorem isVanKampenColimit_of_isColimit_cofan {ι : Type w} {X : ι → Type u}
    {c : Cofan X} (hc : IsColimit c) : IsVanKampenColimit c := by
  intro F' c' α f h hα
  refine ⟨?_, (Types.instHasUniversalCoproductsOfShape ι).isUniversalColimit X c hc c' α f h hα⟩
  rintro ⟨hc'⟩ ⟨i⟩
  let B' : ι → Type u := fun j ↦ F'.obj ⟨j⟩
  have hF' : F' = Discrete.functor B' :=
    Functor.hext (fun _ ↦ rfl) (by rintro ⟨a⟩ ⟨b⟩ ⟨⟨rfl : a = b⟩⟩; simp [B'])
  clear_value B'
  subst hF'
  change Cofan B' at c'
  refine IsPullback.of_isLimit ((PullbackCone.isLimitEquivBijective
    (PullbackCone.mk (c'.ι.app ⟨i⟩) (α.app ⟨i⟩) (congr_app h ⟨i⟩).symm)).symm ?_)
  constructor
  · intro y₁ y₂ heq
    have hfst : c'.inj i y₁ = c'.inj i y₂ := congrArg (fun p ↦ p.1.1) heq
    exact Cofan.inj_injective_of_isColimit hc' i hfst
  · rintro ⟨⟨z, x⟩, hz⟩
    dsimp at hz
    obtain ⟨j, y, hy⟩ := Cofan.inj_jointly_surjective_of_isColimit hc' z
    have hcomm : ∀ k, α.app ⟨k⟩ ≫ c.inj k = c'.inj k ≫ f := fun k ↦
      NatTrans.congr_app h ⟨k⟩
    have himg : c.inj j (α.app ⟨j⟩ y) = c.inj i x := by
      have h1 : c.inj j (α.app ⟨j⟩ y) = f (c'.inj j y) := ConcreteCategory.congr_hom (hcomm j) y
      rw [h1, hy]
      exact hz
    obtain rfl := Cofan.eq_of_inj_apply_eq_of_isColimit hc _ _ himg
    refine ⟨y, Subtype.ext (Prod.ext hy (Cofan.inj_injective_of_isColimit hc j himg))⟩

end Types

namespace Sheaf

private lemma equivalenceRelation_kernelPair_of_types {R E : Type v} (p₁ p₂ : R ⟶ E)
    (heqv : EquivalenceRelation p₁ p₂) :
    IsKernelPair (coequalizer.π p₁ p₂) p₁ p₂ := by
  let e : _root_.Equivalence (TypeCat.Rel.ofPair p₁ p₂) :=
    TypeCat.equivalence_of_equivalenceRelation heqv
  have hrel : ∀ x y : E, Function.Coequalizer.Rel p₁ p₂ x y → TypeCat.Rel.ofPair p₁ p₂ x y := by
    rintro _ _ ⟨r⟩
    exact ⟨r, rfl, rfl⟩
  have hgen : ∀ x y : E, Relation.EqvGen (Function.Coequalizer.Rel p₁ p₂) x y ↔
      TypeCat.Rel.ofPair p₁ p₂ x y := by
    intro x y
    refine ⟨fun h ↦ ?_, fun ⟨r, hr₁, hr₂⟩ ↦ ?_⟩
    · exact Relation.EqvGen.rec (fun _ _ hr ↦ hr) (fun _ ↦ e.refl _)
        (fun _ _ _ ih ↦ e.symm ih) (fun _ _ _ _ _ ih₁ ih₂ ↦ e.trans ih₁ ih₂)
        (Relation.EqvGen.mono hrel x y h)
    · subst hr₁ hr₂
      exact Relation.EqvGen.rel _ _ ⟨r⟩
  let q := ↾(Function.Coequalizer.mk p₁ p₂)
  have hkp : IsKernelPair q p₁ p₂ := by
    refine IsPullback.of_isLimit ((PullbackCone.isLimitEquivBijective
      (PullbackCone.mk p₁ p₂ (by ext r; exact Function.Coequalizer.condition p₁ p₂ r))).symm ?_)
    constructor
    · intro r₁ r₂ heq
      exact congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom
        (heqv.right_cancellation (↾(fun (_ : PUnit.{v + 1}) ↦ r₁))
          (↾(fun (_ : PUnit.{v + 1}) ↦ r₂))
          (by ext; exact congrArg (fun p ↦ p.1.1) heq)
          (by ext; exact congrArg (fun p ↦ p.1.2) heq)))) PUnit.unit
    · rintro ⟨⟨x, y⟩, hxy⟩
      have hq : Function.Coequalizer.mk p₁ p₂ x = Function.Coequalizer.mk p₁ p₂ y := hxy
      obtain ⟨r, hr₁, hr₂⟩ := (hgen x y).mp (Quot.eqvGen_exact hq)
      exact ⟨r, Subtype.ext (Prod.ext hr₁ hr₂)⟩
  let iso := Types.coequalizerIso p₁ p₂
  exact hkp.of_iso (Iso.refl R) (Iso.refl E) (Iso.refl E) iso.symm
    (by simp) (by simp) (by simp [q, iso]) (by simp [q, iso])

/-- Every Grothendieck sheaf category `Sheaf J (Type v)` over a `v`-small site `(C, J)` satisfies
Giraud's axioms relative to universe `v`. -/
theorem satisfiesGiraudAxioms {C : Type v} [SmallCategory C] (J : GrothendieckTopology C) :
    SatisfiesGiraudAxioms.{v} (Sheaf J (Type v)) := by
  let L := presheafToSheaf J (Type v)
  let adj := sheafificationAdjunction J (Type v)
  let ε := asIso adj.counit
  have instLFin : PreservesFiniteLimits L := HasSheafify.isLeftExact
  have _ : PreservesColimits L := adj.leftAdjoint_preservesColimits
  have hVK : ∀ {α : Type v} (X : α → Sheaf J (Type v)) (c : Cofan X),
      IsColimit c → IsVanKampenColimit c := by
    intro α X c hc
    let F_pre : Discrete α ⥤ Cᵒᵖ ⥤ Type v := Discrete.functor X ⋙ sheafToPresheaf J (Type v)
    let c_pre : Cocone F_pre := colimit.cocone F_pre
    have hc_pre : IsColimit c_pre := colimit.isColimit F_pre
    have hc_vk_pre : IsVanKampenColimit c_pre :=
      isVanKampenColimit_of_evaluation F_pre c_pre fun x ↦ by
        let ev := (evaluation Cᵒᵖ (Type v)).obj x
        let e_x : Discrete.functor (fun i ↦ (X i).obj.obj x) ≅ F_pre ⋙ ev :=
          Discrete.natIso fun _ ↦ Iso.refl _
        let c_x : Cofan (fun i ↦ (X i).obj.obj x) :=
          (Cocone.precompose e_x.hom).obj (ev.mapCocone c_pre)
        have hc_x : IsColimit c_x :=
          (IsColimit.precomposeHomEquiv e_x _).symm (isColimitOfPreserves ev hc_pre)
        exact ((IsVanKampenColimit.precompose_isIso_iff e_x.hom).mp
          (Types.isVanKampenColimit_of_isColimit_cofan hc_x))
    have hc_vk_sh : IsVanKampenColimit (L.mapCocone c_pre) :=
      hc_vk_pre.map_reflective adj
    let β : F_pre ⋙ L ≅ Discrete.functor X := Functor.isoWhiskerLeft (Discrete.functor X) ε
    let c' : Cocone (Discrete.functor X) := (Cocone.precompose β.inv).obj (L.mapCocone c_pre)
    have hc' : IsColimit c' := (IsColimit.precomposeHomEquiv β.symm _).symm
      (isColimitOfPreserves L hc_pre)
    have hvk' : IsVanKampenColimit c' :=
      (IsVanKampenColimit.precompose_isIso_iff β.inv).mpr hc_vk_sh
    exact hvk'.of_iso (hc'.uniqueUpToIso hc)
  have hDisj : ∀ α : Type v, CoproductsOfShapeDisjoint (Sheaf J (Type v)) α := fun α ↦ ⟨fun X ↦ by
    refine ⟨fun {c} hc {i j} hij s hs ↦ ?_, fun {c} hc i ↦ ?_⟩
    · refine ⟨Limits.IsInitial.ofIso ?_
        ((isPullback_initial_to_of_cofan_isVanKampen (hVK X c hc) ⟨i⟩ ⟨j⟩
          (by simpa)).isoIsPullback _ _ (IsPullback.of_isLimit hs))⟩
      exact initialIsInitial
    · exact mono_of_cofan_isVanKampen (hVK X c hc) ⟨i⟩⟩
  have hUni : HasUniversalCoproducts.{v} (Sheaf J (Type v)) := fun α ↦ ⟨fun X c hc ↦
    (hVK X c hc).isUniversal⟩
  refine ⟨inferInstance, hDisj, hUni, inferInstance, ?_, ?_, ?_⟩
  · intro R E p₁ p₂ hp
    obtain ⟨⟨eqv⟩⟩ := hp
    have hjm : ∀ c : Cᵒᵖ, JointlyMono₂ (p₁.hom.app c) (p₂.hom.app c) := fun c ↦
      ⟨fun {Z} f g h₁ h₂ ↦ by
        rcases c with ⟨c⟩
        ext z
        let φ (x : R.obj.obj (op c)) : L.obj (yoneda.obj c) ⟶ R :=
          (adj.homEquiv (yoneda.obj c) R).symm (yonedaEquiv.symm x)
        have h1' : (p₁.hom.app (op c)) (f z) = (p₁.hom.app (op c)) (g z) :=
          congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom h₁)) z
        have h2' : (p₂.hom.app (op c)) (f z) = (p₂.hom.app (op c)) (g z) :=
          congrFun (congrArg TypeCat.Fun.toFun (congrArg ConcreteCategory.hom h₂)) z
        have heq₁ : φ (f z) ≫ p₁ = φ (g z) ≫ p₁ := by
          apply (adj.homEquiv (yoneda.obj c) E).injective
          rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
          dsimp only [φ]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          apply yonedaEquiv.injective
          dsimp only [sheafToPresheaf]
          rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact h1'
        have heq₂ : φ (f z) ≫ p₂ = φ (g z) ≫ p₂ := by
          apply (adj.homEquiv (yoneda.obj c) E).injective
          rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right]
          dsimp only [φ]
          rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          apply yonedaEquiv.injective
          dsimp only [sheafToPresheaf]
          rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          exact h2'
        have hφ := eqv.right_cancellation _ _ heq₁ heq₂
        have hφ' := congrArg (fun k ↦ yonedaEquiv ((adj.homEquiv (yoneda.obj c) R) k)) hφ
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] at hφ'
        exact hφ'⟩
    have heqv_pre : ∀ c : Cᵒᵖ, EquivalenceRelation (p₁.hom.app c) (p₂.hom.app c) := fun c ↦
      let ev := sheafToPresheaf J (Type v) ⋙ (evaluation Cᵒᵖ (Type v)).obj c
      have : JointlyMono₂ (ev.map p₁) (ev.map p₂) := hjm c
      equivalenceRelation_map eqv ev
    let π := coequalizer.π p₁.hom p₂.hom
    have hkp_pre : IsKernelPair π p₁.hom p₂.hom := by
      refine IsPullback.of_isLimit (evaluationJointlyReflectsLimits
        (PullbackCone.mk p₁.hom p₂.hom (coequalizer.condition p₁.hom p₂.hom)) fun c ↦ ?_)
      have hev := equivalenceRelation_kernelPair_of_types _ _ (heqv_pre c)
      let iso := PreservesCoequalizer.iso ((evaluation Cᵒᵖ (Type v)).obj c) p₁.hom p₂.hom
      have hfac : coequalizer.π (p₁.hom.app c) (p₂.hom.app c) ≫ iso.hom =
          (Iso.refl (E.obj.obj c)).hom ≫ ((evaluation Cᵒᵖ (Type v)).obj c).map π := by
        rw [Iso.refl_hom, id_comp]
        change coequalizer.π (((evaluation Cᵒᵖ (Type v)).obj c).map p₁.hom)
            (((evaluation Cᵒᵖ (Type v)).obj c).map p₂.hom) ≫ iso.hom = _
        rw [← map_π_preserves_coequalizer_inv, assoc, Iso.inv_hom_id, comp_id]
      have hkp_c : IsKernelPair (((evaluation Cᵒᵖ (Type v)).obj c).map π)
          (p₁.hom.app c) (p₂.hom.app c) :=
        hev.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) iso (by simp) (by simp) hfac hfac
      exact (isLimitMapConePullbackConeEquiv ((evaluation Cᵒᵖ (Type v)).obj c)
        (coequalizer.condition p₁.hom p₂.hom)).symm hkp_c.isLimit
    let Q := L.obj (coequalizer p₁.hom p₂.hom)
    let q : E ⟶ Q := ε.inv.app E ≫ L.map π
    have hε_inv (g : R ⟶ E) : g ≫ ε.inv.app E = ε.inv.app R ≫ L.map g.hom := by
      simpa using ε.inv.naturality g
    have hw : p₁ ≫ q = p₂ ≫ q := by
      dsimp only [q]
      rw [← assoc, hε_inv p₁, ← assoc, hε_inv p₂, assoc, assoc, ← L.map_comp,
        ← L.map_comp, coequalizer.condition]
    refine ⟨Q, q, hw, ?_⟩
    have hkp_L : IsKernelPair (L.map π) (L.map p₁.hom) (L.map p₂.hom) := hkp_pre.map L
    have hw_L : L.map p₁.hom ≫ L.map π = L.map p₂.hom ≫ L.map π := by
      rw [← L.map_comp, coequalizer.condition, L.map_comp]
    have hco_L : IsColimit (Cofork.ofπ (L.map π) hw_L) :=
      isColimitCoforkMapOfIsColimit L _ (coequalizerIsCoequalizer p₁.hom p₂.hom)
    have hfork_L : IsExactFork (L.map p₁.hom) (L.map p₂.hom) (L.map π) hw_L := ⟨hkp_L, ⟨hco_L⟩⟩
    exact isExactFork_of_iso (ε.app R) (ε.app E) (Iso.refl Q)
      (ε.hom.naturality p₁) (ε.hom.naturality p₂)
      (by
        rw [Iso.refl_hom, comp_id]
        dsimp only [q]
        change L.map π = (ε.app E).hom ≫ (ε.app E).inv ≫ L.map π
        rw [Iso.hom_inv_id_assoc])
      hfork_L
  · intro R E Q d₀ d₁ q w hx
    refine ⟨hx, fun {Z'} f ↦ ?_⟩
    have instReg : IsRegularEpi q :=
      hx.isCoequalizer.some |> fun hc ↦ ⟨⟨Cofork.IsColimit.regularEpi hc⟩⟩
    have : Epi q := inferInstance
    have hls : Sheaf.IsLocallySurjective q := (Sheaf.isLocallySurjective_iff_epi q).mpr ‹_›
    have hls_pb : Presheaf.IsLocallySurjective J (pullback.snd q f).hom := ⟨fun {U} z ↦ by
      refine J.superset_covering ?_ (hls.imageSieve_mem (f.hom.app (op U) z))
      intro V g ⟨e, he⟩
      let pbIso := ((evaluation Cᵒᵖ (Type v)).obj (op V)).mapIso
          (PreservesPullback.iso (sheafToPresheaf J (Type v)) q f) ≪≫
        pullbackObjIso ((sheafToPresheaf J (Type v)).map q) ((sheafToPresheaf J (Type v)).map f)
          (op V)
      have he' : q.hom.app (op V) e = f.hom.app (op V) (Z'.obj.map g.op z) := by
        simpa [NatTrans.naturality_apply] using he
      obtain ⟨w, _, hw₂⟩ := Limits.Types.exists_of_isPullback
        (IsPullback.of_hasPullback (q.hom.app (op V)) (f.hom.app (op V))) e
        (Z'.obj.map g.op z) he'
      refine ⟨pbIso.inv w, ?_⟩
      change (pbIso.inv ≫ ((sheafToPresheaf J (Type v)).map (pullback.snd q f)).app (op V)) w =
        Z'.obj.map g.op z
      simp only [pbIso, Iso.trans_inv, Functor.mapIso_inv, assoc, evaluation_obj_map]
      rw [← NatTrans.comp_app, PreservesPullback.iso_inv_snd, pullbackObjIso_inv_comp_snd]
      exact hw₂⟩
    have : Epi (pullback.snd q f) :=
      (Sheaf.isLocallySurjective_iff_epi (pullback.snd q f)).mp hls_pb
    have : IsRegularEpi (pullback.snd q f) := IsRegularEpiCategory.regularEpiOfEpi _
    exact isExactFork_of_isRegularEpi_of_isKernelPair (isKernelPair_pullback hx.isKernelPair f)
  · refine ⟨C, fun c ↦ L.obj (yoneda.obj c), fun F G u v huv ↦ ?_⟩
    apply (sheafToPresheaf J (Type v)).map_injective
    ext ⟨c⟩ x
    let φ : L.obj (yoneda.obj c) ⟶ F := (adj.homEquiv _ _).symm (yonedaEquiv.symm x)
    have hφ := huv _ (ObjectProperty.ofObj_apply _ c) φ
    have hφ' := congrArg (fun k ↦ yonedaEquiv (adj.homEquiv _ _ k)) hφ
    rw [adj.homEquiv_naturality_right, adj.homEquiv_naturality_right] at hφ'
    simpa [φ, yonedaEquiv_comp] using hφ'

end Sheaf

end SheafNecessity

end CategoryTheory
