module

public import PaperLib.CategoryTheory.FiberedCategory.DiscreteFibration
public import PaperLib.CategoryTheory.Monad.ComonadicComparison
public import PaperLib.CategoryTheory.Monad.CoregularTaut
public import PaperLib.CategoryTheory.RegularCategory.Coslice
public import Mathlib.CategoryTheory.Adjunction.Opposites
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Coproducts
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Monad.Coequalizer
public import Mathlib.CategoryTheory.Monad.Products

/-!
# Comonads on Types, Opposite Powerset Monadicity, and Coalgebra Slices

General theory of comonads on `Type u`, crude monadic/comonadic composition, opposite monadicity of
`G.Coalgebraᵒᵖ` via the contravariant powerset functor, strict comonadicity of coalgebra slice
projections (the comonad of elements), and étale comonad morphisms.

## Main declarations

- Set intersections and coregularity:
  `CategoryTheory.Types.isSplitPullback_of_isPullback_nonempty`,
  `CategoryTheory.Functor.preservesNonemptyIntersections_types`,
  `CategoryTheory.Comonad.isEmpty_obj_types`, `CategoryTheory.Comonad.preservesMono_types`,
  `CategoryTheory.Comonad.preservesFiniteIntersections_types`,
  `CategoryTheory.Comonad.isCrude_types`, `CategoryTheory.Types.instCoregular`,
  `CategoryTheory.Types.isRegularMono_iff_injective`,
  `CategoryTheory.Comonad.coregular_coalgebra_types`,
  `CategoryTheory.Comonad.isRegularMono_coalgebra_types_iff_injective`,
  `CategoryTheory.Comonad.hasLimitsOfSize_coalgebra_types`,
  `CategoryTheory.Comonad.reflectsEqualizers_forget_types`,
  `CategoryTheory.Comonad.reflectsPullbackOfRegularMono_forget_types`.
- Crude composition and opposite powerset monadicity:
  `CategoryTheory.Monad.monadicCompOfPreservesReflexiveCoequalizers`,
  `CategoryTheory.Comonad.comonadicCompOfPreservesCoreflexiveEqualizers`,
  `CategoryTheory.Types.contraPowersetFunctor`, `CategoryTheory.Types.contraPowersetAdj`,
  `CategoryTheory.Types.monadicContraPowersetFunctor`,
  `CategoryTheory.Comonad.monadicCoalgebraOpTypes`.
- Fundamental slice theorem, comonad of elements, and étale comonad morphisms:
  `CategoryTheory.Comonad.sliceAdj`, `CategoryTheory.Comonad.comonadicSliceForget`,
  `CategoryTheory.Comonad.bijective_comparison_sliceAdj`,
  `CategoryTheory.Comonad.strictSliceComparisonInv`,
  `CategoryTheory.Comonad.elementsComonad`, `CategoryTheory.Comonad.elementsProj`,
  `CategoryTheory.Comonad.elementsFunctor`, `CategoryTheory.ComonadHom.IsEtale`,
  `CategoryTheory.Functor.isDiscreteFibration_iff_iso_over_of_isTerminal`,
  `CategoryTheory.Comonad.isEtale_elementsProj`.
-/

@[expose] public section

namespace CategoryTheory

open Category Limits

/-! ### 1. Split intersections, coregularity, and completeness for comonads on `Type u` -/

section TypeIntersectionsAndCoregularity

universe u v

/-- Any pullback square of monomorphisms in `Type u` with nonempty apex `U` is a split pullback. -/
theorem Types.isSplitPullback_of_isPullback_nonempty {U S₁ S₂ T : Type u}
    {m₁ : U ⟶ S₁} {m₂ : U ⟶ S₂} {f₁ : S₁ ⟶ T} {f₂ : S₂ ⟶ T} [Mono f₁] [Mono f₂] [Nonempty U]
    (hpb : IsPullback m₁ m₂ f₁ f₂) : IsSplitPullback m₁ m₂ f₁ f₂ := by
  classical
  have : Mono m₁ := hpb.mono_fst_of_mono
  have hm₁ : Function.Injective m₁ := (mono_iff_injective m₁).mp inferInstance
  have hf₁ : Function.Injective f₁ := (mono_iff_injective f₁).mp inferInstance
  have hf₂ : Function.Injective f₂ := (mono_iff_injective f₂).mp inferInstance
  let u₀ : U := Classical.arbitrary U
  let e₁ : S₁ ⟶ U := TypeCat.ofHom fun s₁ ↦ if h : ∃ u, m₁ u = s₁ then h.choose else u₀
  let r₁ : T ⟶ S₁ := TypeCat.ofHom fun t ↦ if h : ∃ s₁, f₁ s₁ = t then h.choose else m₁ u₀
  let r₂ : T ⟶ S₂ := TypeCat.ofHom fun t ↦ if h : ∃ s₂, f₂ s₂ = t then h.choose else m₂ u₀
  refine ⟨hpb.w, ⟨e₁, r₁, r₂, ?_, ?_, ?_, ?_⟩⟩
  · ext u
    change (if h : ∃ u', m₁ u' = m₁ u then h.choose else u₀) = u
    split_ifs with hex
    · exact hm₁ hex.choose_spec
    · exact False.elim (hex ⟨u, rfl⟩)
  · ext s₁
    change (if h : ∃ s₁', f₁ s₁' = f₁ s₁ then h.choose else m₁ u₀) = s₁
    split_ifs with hex
    · exact hf₁ hex.choose_spec
    · exact False.elim (hex ⟨s₁, rfl⟩)
  · ext s₂
    change (if h : ∃ s₂', f₂ s₂' = f₂ s₂ then h.choose else m₂ u₀) = s₂
    split_ifs with hex
    · exact hf₂ hex.choose_spec
    · exact False.elim (hex ⟨s₂, rfl⟩)
  · ext s₁
    change (if h : ∃ s₂', f₂ s₂' = f₁ s₁ then h.choose else m₂ u₀) =
      m₂ (if h : ∃ u', m₁ u' = s₁ then h.choose else u₀)
    split_ifs with hex₂ hexU hexU
    · let s₂ := hex₂.choose
      have hs₂ : f₁ s₁ = f₂ s₂ := hex₂.choose_spec.symm
      let c₁ : PUnit.{u + 1} ⟶ S₁ := TypeCat.ofHom fun _ ↦ s₁
      let c₂ : PUnit.{u + 1} ⟶ S₂ := TypeCat.ofHom fun _ ↦ s₂
      have hc : c₁ ≫ f₁ = c₂ ≫ f₂ := by ext; exact hs₂
      let l : PUnit.{u + 1} ⟶ U := hpb.lift c₁ c₂ hc
      let u := l PUnit.unit
      have hu₁ : m₁ u = s₁ := ConcreteCategory.congr_hom (hpb.lift_fst c₁ c₂ hc) PUnit.unit
      have hu₂ : m₂ u = s₂ := ConcreteCategory.congr_hom (hpb.lift_snd c₁ c₂ hc) PUnit.unit
      have hchooseU : hexU.choose = u := hm₁ (hexU.choose_spec.trans hu₁.symm)
      rw [hchooseU, hu₂]
    · let s₂ := hex₂.choose
      have hs₂ : f₁ s₁ = f₂ s₂ := hex₂.choose_spec.symm
      let c₁ : PUnit.{u + 1} ⟶ S₁ := TypeCat.ofHom fun _ ↦ s₁
      let c₂ : PUnit.{u + 1} ⟶ S₂ := TypeCat.ofHom fun _ ↦ s₂
      have hc : c₁ ≫ f₁ = c₂ ≫ f₂ := by ext; exact hs₂
      let l : PUnit.{u + 1} ⟶ U := hpb.lift c₁ c₂ hc
      exact False.elim (hexU ⟨l PUnit.unit,
        ConcreteCategory.congr_hom (hpb.lift_fst c₁ c₂ hc) PUnit.unit⟩)
    · rcases hexU with ⟨u', rfl⟩
      exact False.elim (hex₂ ⟨m₂ u', ConcreteCategory.congr_hom hpb.w.symm u'⟩)
    · rfl

/-- **Trnková's Theorem**: every functor `F : Type u ⥤ D` preserves nonempty intersections
(pullback squares of monomorphisms with nonempty apex) and preserves their monic legs. -/
theorem Functor.preservesNonemptyIntersections_types {D : Type*} [Category* D] (F : Type u ⥤ D)
    {U S₁ S₂ T : Type u} {m₁ : U ⟶ S₁} {m₂ : U ⟶ S₂} {f₁ : S₁ ⟶ T} {f₂ : S₂ ⟶ T}
    [Mono f₁] [Mono f₂] [Nonempty U] (hpb : IsPullback m₁ m₂ f₁ f₂) :
    Mono (F.map f₁) ∧ Mono (F.map f₂) ∧
      IsPullback (F.map m₁) (F.map m₂) (F.map f₁) (F.map f₂) := by
  have hsp := Types.isSplitPullback_of_isPullback_nonempty hpb
  rcases (hsp.map F).exists_retractions with ⟨_, r₁, r₂, _, hr₁, hr₂, _⟩
  have : IsSplitMono (F.map f₁) := ⟨⟨⟨r₁, hr₁⟩⟩⟩
  have : IsSplitMono (F.map f₂) := ⟨⟨⟨r₂, hr₂⟩⟩⟩
  exact ⟨inferInstance, inferInstance, (hsp.map F).isPullback⟩

/-- Every comonad on `Type u` sends an empty type to an empty type. -/
theorem Comonad.isEmpty_obj_types (G : Comonad (Type u)) (X : Type u) [IsEmpty X] :
    IsEmpty (G.obj X) :=
  ⟨fun z ↦
    let x : X := (G.ε.app X : G.obj X ⟶ X) z
    isEmptyElim x⟩

/-- Every comonad on `Type u` preserves monomorphisms. -/
theorem Comonad.preservesMono_types (G : Comonad (Type u)) {X Y : Type u} (m : X ⟶ Y) [Mono m] :
    Mono (G.map m) := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have hm : Function.Injective m := (mono_iff_injective m).mp inferInstance
    let r : Y ⟶ X := TypeCat.ofHom fun y ↦ if h : ∃ x, m x = y then h.choose else x₀
    have hmr : m ≫ r = 𝟙 X := by
      ext x
      change (if h : ∃ x', m x' = m x then h.choose else x₀) = x
      split_ifs with hex
      · exact hm hex.choose_spec
      · exact False.elim (hex ⟨x, rfl⟩)
    have : IsSplitMono (G.map m) :=
      ⟨⟨⟨G.map r, by rw [← G.map_comp, hmr, G.map_id]⟩⟩⟩
    exact inferInstance
  · have : IsEmpty X := not_nonempty_iff.mp hX
    have : IsEmpty (G.obj X) := G.isEmpty_obj_types X
    exact (mono_iff_injective (G.map m)).mpr fun z _ _ ↦ isEmptyElim z

/-- Every comonad on `Type u` preserves all finite intersections (pullbacks of monomorphisms). -/
theorem Comonad.preservesFiniteIntersections_types (G : Comonad (Type u))
    {U S₁ S₂ T : Type u} {m₁ : U ⟶ S₁} {m₂ : U ⟶ S₂} {f₁ : S₁ ⟶ T} {f₂ : S₂ ⟶ T}
    [Mono f₁] [Mono f₂] (hpb : IsPullback m₁ m₂ f₁ f₂) :
    IsPullback (G.map m₁) (G.map m₂) (G.map f₁) (G.map f₂) := by
  by_cases hU : Nonempty U
  · exact (G.toFunctor.preservesNonemptyIntersections_types hpb).2.2
  · have hEmptyU : IsEmpty U := not_nonempty_iff.mp hU
    have hEmptyGU : IsEmpty (G.obj U) := G.isEmpty_obj_types U
    have noOverlap : ∀ (x₁ : G.obj S₁) (x₂ : G.obj S₂), G.map f₁ x₁ = G.map f₂ x₂ → False := by
      intro x₁ x₂ hx
      have h₁ : (G.ε.app T : G.obj T ⟶ T) (G.map f₁ x₁) = f₁ ((G.ε.app S₁ : G.obj S₁ ⟶ S₁) x₁) :=
        ConcreteCategory.congr_hom (G.ε.naturality f₁) x₁
      have h₂ : (G.ε.app T : G.obj T ⟶ T) (G.map f₂ x₂) = f₂ ((G.ε.app S₂ : G.obj S₂ ⟶ S₂) x₂) :=
        ConcreteCategory.congr_hom (G.ε.naturality f₂) x₂
      have hf : f₁ ((G.ε.app S₁ : G.obj S₁ ⟶ S₁) x₁) = f₂ ((G.ε.app S₂ : G.obj S₂ ⟶ S₂) x₂) := by
        rw [← h₁, hx, h₂]
      let c₁ : PUnit.{u + 1} ⟶ S₁ := TypeCat.ofHom fun _ ↦ (G.ε.app S₁ : G.obj S₁ ⟶ S₁) x₁
      let c₂ : PUnit.{u + 1} ⟶ S₂ := TypeCat.ofHom fun _ ↦ (G.ε.app S₂ : G.obj S₂ ⟶ S₂) x₂
      exact hEmptyU.false (hpb.lift c₁ c₂ (by ext; exact hf) PUnit.unit)
    refine IsPullback.of_isLimit' ⟨by rw [← G.map_comp, hpb.w, G.map_comp]⟩
      (PullbackCone.IsLimit.mk _
        (fun s ↦ TypeCat.ofHom fun w ↦ False.elim (noOverlap (s.fst w) (s.snd w)
          (ConcreteCategory.congr_hom s.condition w)))
        (fun s ↦ by
          ext w; exact False.elim (noOverlap (s.fst w) (s.snd w)
            (ConcreteCategory.congr_hom s.condition w)))
        (fun s ↦ by
          ext w; exact False.elim (noOverlap (s.fst w) (s.snd w)
            (ConcreteCategory.congr_hom s.condition w)))
        (fun _ m _ _ ↦ by ext w; exact hEmptyGU.elim (m w)))

/-- In `Type u`, a morphism is a regular monomorphism if and only if it is injective (`Mono`). -/
theorem Types.isRegularMono_iff_injective {X Y : Type u} (f : X ⟶ Y) :
    IsRegularMono f ↔ Function.Injective f := by
  classical
  constructor
  · rintro ⟨⟨rf⟩⟩
    have : Mono f := rf.mono
    exact (mono_iff_injective f).mp inferInstance
  · intro hf
    let g₁ : Y ⟶ ULift.{u} Bool := TypeCat.ofHom fun _ ↦ ULift.up true
    let g₂ : Y ⟶ ULift.{u} Bool :=
      TypeCat.ofHom fun y ↦ ULift.up (decide (∃ x : X, f x = y))
    have hw : f ≫ g₁ = f ≫ g₂ := by ext x; simp [g₁, g₂]
    have hexOf {W : Type u} (ι : W ⟶ Y) (hcond : ι ≫ g₁ = ι ≫ g₂) (z : W) :
        ∃ x : X, f x = ι z := by
      have hz := ConcreteCategory.congr_hom hcond z
      dsimp [g₁, g₂] at hz
      exact of_decide_eq_true (ULift.up.inj hz).symm
    refine ⟨⟨{
      Z := ULift.{u} Bool
      left := g₁
      right := g₂
      w := hw
      isLimit := Fork.IsLimit.mk _
        (fun s ↦ TypeCat.ofHom fun z ↦ (hexOf s.ι s.condition z).choose)
        (fun s ↦ by ext z; exact (hexOf s.ι s.condition z).choose_spec)
        (fun s k hk ↦ by
          ext z; apply hf
          exact (ConcreteCategory.congr_hom hk z).trans
            (hexOf s.ι s.condition z).choose_spec.symm) }⟩⟩

/-- The category `Type u` is coregular. -/
instance Types.instCoregular : Coregular (Type u) where
  exists_epi_regularMono_fac {X Y} f := by
    let I : Type u := Set.range f
    let e : X ⟶ I := TypeCat.ofHom fun x ↦ ⟨f x, x, rfl⟩
    let m : I ⟶ Y := TypeCat.ofHom Subtype.val
    have he : Epi e := (epi_iff_surjective e).mpr fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
    have hm : IsRegularMono m := (Types.isRegularMono_iff_injective m).mpr Subtype.val_injective
    exact ⟨I, e, m, he, hm, rfl⟩
  regularMonoIsStableUnderCobaseChange := ⟨fun {A A' B B' f g f' g'} hpo hreg ↦ by
    classical
    rw [MorphismProperty.regularMono_iff, Types.isRegularMono_iff_injective] at hreg ⊢
    intro b₁ b₂ hb
    let p : B ⟶ ULift.{u} Prop := TypeCat.ofHom fun b ↦ ULift.up (b = b₁)
    let q : A' ⟶ ULift.{u} Prop := TypeCat.ofHom fun a' ↦ ULift.up (∃ a : A, f a = a' ∧ g a = b₁)
    have hcomm : f ≫ q = g ≫ p := by
      ext a
      change (∃ a₀ : A, f a₀ = f a ∧ g a₀ = b₁) ↔ g a = b₁
      exact ⟨fun ⟨a₀, ha₀, hg₀⟩ ↦ hreg ha₀ ▸ hg₀, fun h ↦ ⟨a, rfl, h⟩⟩
    let d : B' ⟶ ULift.{u} Prop := hpo.desc p q hcomm.symm
    have hd_f' : f' ≫ d = p := hpo.inl_desc p q hcomm.symm
    have h₁ : d (f' b₁) = ULift.up (b₁ = b₁) := ConcreteCategory.congr_hom hd_f' b₁
    have h₂ : d (f' b₂) = ULift.up (b₂ = b₁) := ConcreteCategory.congr_hom hd_f' b₂
    have heq : (b₂ = b₁) = (b₁ = b₁) := ULift.up.inj (h₂.symm.trans (hb ▸ h₁))
    exact (heq.symm ▸ rfl : b₂ = b₁).symm⟩

/-- Every comonad on `Type u` preserves regular finite intersections. -/
instance Comonad.instPreservesRegularFiniteIntersectionsTypes (G : Comonad (Type u)) :
    G.toFunctor.PreservesRegularFiniteIntersections where
  map_regularMono {X Y} m _ := by
    have : Mono m := (IsRegularMono.getStruct m).mono
    have : Mono (G.map m) := G.preservesMono_types m
    exact (Types.isRegularMono_iff_injective (G.map m)).mpr
      ((mono_iff_injective (G.map m)).mp inferInstance)
  map_isPullback {_ _ _ _ _ _ u₁ u₂} _ _ hpb := by
    have : Mono u₁ := (IsRegularMono.getStruct u₁).mono
    have : Mono u₂ := (IsRegularMono.getStruct u₂).mono
    exact G.preservesFiniteIntersections_types hpb

/-- **Linton–Paré Theorem**: every comonad on `Type u` is crude (preserves coreflexive equalizers).
-/
instance Comonad.isCrude_types (G : Comonad (Type u)) : G.IsCrude :=
  (G.toFunctor.preservesRegularFiniteIntersections_iff_preservesCoreflexiveEqualizers).mp
    inferInstance

/-- For every comonad `G` on `Type u`, `G.Coalgebra` is coregular. -/
instance Comonad.coregular_coalgebra_types (G : Comonad (Type u)) : Coregular G.Coalgebra :=
  coregularCoalgebra (fun _ _ m hm ↦ by
    have : IsRegularMono m := hm
    exact Functor.PreservesRegularFiniteIntersections.map_regularMono (F := G.toFunctor) m)

/-- In `G.Coalgebra` for `G : Comonad (Type u)`, a morphism is a regular monomorphism iff its
underlying function is injective. -/
theorem Comonad.isRegularMono_coalgebra_types_iff_injective (G : Comonad (Type u))
    {E₁ E₂ : G.Coalgebra} (m : E₁ ⟶ E₂) :
    IsRegularMono m ↔ Function.Injective m.f :=
  (isRegularMono_coalgebra_iff (fun _ _ u hu ↦ by
    have : IsRegularMono u := hu
    exact Functor.PreservesRegularFiniteIntersections.map_regularMono (F := G.toFunctor) u) m).trans
    (Types.isRegularMono_iff_injective m.f)

/-- For every comonad `G` on `Type u`, `G.Coalgebra` is complete (has all limits in universe `u`).
-/
instance Comonad.hasLimitsOfSize_coalgebra_types (G : Comonad (Type u)) :
    HasLimitsOfSize.{u, u} G.Coalgebra :=
  hasLimitsOfSize_coalgebra_of_isCrude G.isCrude_types

/-- For any comonad `G` on `Type u`, `G.forget` reflects all equalizers. -/
theorem Comonad.reflectsEqualizers_forget_types (G : Comonad (Type u))
    {E₁ E₂ : G.Coalgebra} (f g : E₁ ⟶ E₂) : ReflectsLimit (parallelPair f g) G.forget where
  reflects {s} hc := by
    let fkS : Fork f.f g.f := Fork.ofι (s.π.app .zero).f
      (congrArg Coalgebra.Hom.f ((s.w WalkingParallelPairHom.left).trans
        (s.w WalkingParallelPairHom.right).symm))
    let toC (t : Fork f.f g.f) : Cone (parallelPair f g ⋙ G.forget) :=
      { pt := t.pt
        π :=
          { app := fun j ↦ match j with | .zero => t.ι | .one => t.ι ≫ f.f
            naturality := fun i j u ↦ by
              cases u with
              | id _ => simp
              | left => simp
              | right => simp [t.condition] } }
    have hfkS : IsLimit fkS :=
      Fork.IsLimit.mk _ (fun t ↦ hc.lift (toC t)) (fun t ↦ hc.fac (toC t) .zero)
        (fun t m hm ↦ hc.uniq (toC t) m fun j ↦ by
          cases j
          · exact hm
          · have hs_w : (s.π.app .zero).f ≫ f.f = (s.π.app .one).f :=
              congrArg Coalgebra.Hom.f (s.w WalkingParallelPairHom.left)
            have hm' : m ≫ (s.π.app .zero).f = t.ι := hm
            dsimp [toC]; rw [← hs_w, ← assoc, hm'])
    have : Mono (s.π.app .zero).f := Fork.IsLimit.mono hfkS
    have : IsRegularMono (s.π.app .zero) :=
      (G.isRegularMono_coalgebra_types_iff_injective (s.π.app .zero)).mpr
        ((mono_iff_injective (s.π.app .zero).f).mp inferInstance)
    exact ⟨reflectsLimitOfRegularMonoProj
      (fun _ _ u hu ↦ by
        have : IsRegularMono u := hu
        exact Functor.PreservesRegularFiniteIntersections.map_regularMono (F := G.toFunctor) u)
      s .zero hc⟩

/-- For any comonad `G` on `Type u`, `G.forget` reflects pullbacks along any regular monomorphism
`m` in `G.Coalgebra` (equivalently any coalgebra morphism with `Mono m.f`). -/
theorem Comonad.reflectsPullbackOfRegularMono_forget_types (G : Comonad (Type u))
    {A B X : G.Coalgebra} (f : A ⟶ X) (m : B ⟶ X) [IsRegularMono m] :
    ReflectsLimit (cospan f m) G.forget where
  reflects {s} hc := by
    have hm_inj : Function.Injective m.f := (G.isRegularMono_coalgebra_types_iff_injective m).mp ‹_›
    have : Mono m.f := (mono_iff_injective m.f).mpr hm_inj
    let pcS : PullbackCone f.f m.f :=
      PullbackCone.mk (s.π.app .left).f (s.π.app .right).f
        (congrArg Coalgebra.Hom.f
          ((s.w WalkingCospan.Hom.inl).trans (s.w WalkingCospan.Hom.inr).symm))
    let toC (t : PullbackCone f.f m.f) : Cone (cospan f m ⋙ G.forget) :=
      { pt := t.pt
        π :=
          { app := fun j ↦ match j with
              | none => t.fst ≫ f.f
              | some .left => t.fst
              | some .right => t.snd
            naturality := fun i j u ↦ by
              cases u with
              | id _ => simp
              | term j' =>
                  cases j' with
                  | left => simp
                  | right => simp [t.condition] } }
    have hpcS : IsLimit pcS :=
      PullbackCone.IsLimit.mk _ (fun t ↦ hc.lift (toC t)) (fun t ↦ hc.fac (toC t) .left)
        (fun t ↦ hc.fac (toC t) .right)
        (fun t k hk₁ hk₂ ↦ hc.uniq (toC t) k fun j ↦ by
          cases j with
          | none =>
              have hs_w : (s.π.app .left).f ≫ f.f = (s.π.app .one).f :=
                congrArg Coalgebra.Hom.f (s.w WalkingCospan.Hom.inl)
              dsimp [toC]; rw [← hs_w, ← assoc, hk₁]
          | some j' =>
              cases j' with
              | left => exact hk₁
              | right => exact hk₂)
    have hpbS : IsPullback (s.π.app .left).f (s.π.app .right).f f.f m.f :=
      IsPullback.of_isLimit (c := pcS) hpcS
    have : Mono (s.π.app .left).f := hpbS.mono_fst_of_mono
    have : IsRegularMono (s.π.app .left) :=
      (G.isRegularMono_coalgebra_types_iff_injective (s.π.app .left)).mpr
        ((mono_iff_injective (s.π.app .left).f).mp inferInstance)
    exact ⟨reflectsLimitOfRegularMonoProj
      (fun _ _ u hu ↦ by
        have : IsRegularMono u := hu
        exact Functor.PreservesRegularFiniteIntersections.map_regularMono (F := G.toFunctor) u)
      s .left hc⟩

end TypeIntersectionsAndCoregularity

/-! ### 2. Crude composition and opposite powerset monadicity -/

section CrudeCompositionAndOpMonadicity

universe v u₁ u₂ u₃ u

theorem reflectsIsomorphisms_of_monadic {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (R : D ⥤ C) [MonadicRightAdjoint R] :
    R.ReflectsIsomorphisms :=
  ⟨fun {_ _} f hf ↦ by
    let adj := monadicAdjunction R
    have : IsIso ((Monad.comparison adj ⋙ adj.toMonad.forget).map f) :=
      (NatIso.isIso_map_iff (Monad.comparisonForget adj) f).mpr hf
    have : IsIso (adj.toMonad.forget.map ((Monad.comparison adj).map f)) := this
    have : IsIso ((Monad.comparison adj).map f) :=
      isIso_of_reflects_iso ((Monad.comparison adj).map f) adj.toMonad.forget
    exact isIso_of_reflects_iso f (Monad.comparison adj)⟩

theorem reflectsIsomorphisms_of_comonadic {C : Type u₁} [Category.{v} C]
    {D : Type u₂} [Category.{v} D] (L : C ⥤ D) [ComonadicLeftAdjoint L] :
    L.ReflectsIsomorphisms :=
  ⟨fun {_ _} f hf ↦ by
    let adj := comonadicAdjunction L
    have : IsIso ((Comonad.comparison adj ⋙ adj.toComonad.forget).map f) :=
      (NatIso.isIso_map_iff (Comonad.comparisonForget adj) f).mpr hf
    have : IsIso (adj.toComonad.forget.map ((Comonad.comparison adj).map f)) := this
    have : IsIso ((Comonad.comparison adj).map f) :=
      isIso_of_reflects_iso ((Comonad.comparison adj).map f) adj.toComonad.forget
    exact isIso_of_reflects_iso f (Comonad.comparison adj)⟩

/-- **Crude Monadic Composition**: if `C₁` has reflexive coequalizers, `G₁ : C₁ ⥤ C₂` has a left
adjoint, reflects isomorphisms, and preserves reflexive coequalizers, and `G₂ : C₂ ⥤ C₃` is a
monadic right adjoint, then `G₁ ⋙ G₂` is a monadic right adjoint. -/
@[instance_reducible]
noncomputable def Monad.monadicCompOfPreservesReflexiveCoequalizers
    {C₁ : Type u₁} [Category.{v} C₁] {C₂ : Type u₂} [Category.{v} C₂]
    {C₃ : Type u₃} [Category.{v} C₃] [HasReflexiveCoequalizers C₁]
    {F₁ : C₂ ⥤ C₁} {G₁ : C₁ ⥤ C₂} (adj₁ : F₁ ⊣ G₁) [G₁.ReflectsIsomorphisms]
    [Monad.PreservesColimitOfIsReflexivePair G₁]
    (G₂ : C₂ ⥤ C₃) [MonadicRightAdjoint G₂] :
    MonadicRightAdjoint (G₁ ⋙ G₂) := by
  let L₂ := monadicLeftAdjoint G₂
  let adj := (monadicAdjunction G₂).comp adj₁
  have : G₂.ReflectsIsomorphisms := reflectsIsomorphisms_of_monadic G₂
  have : (G₁ ⋙ G₂).ReflectsIsomorphisms := inferInstance
  have hHasSplit : ∀ A : adj.toMonad.Algebra,
      HasCoequalizer ((L₂ ⋙ F₁).map A.a) (adj.counit.app ((L₂ ⋙ F₁).obj A.A)) := fun A ↦ by
    have : IsReflexivePair ((L₂ ⋙ F₁).map A.a) (adj.counit.app ((L₂ ⋙ F₁).obj A.A)) :=
      Monad.MonadicityInternal.main_pair_reflexive adj A
    exact HasReflexiveCoequalizers.has_coeq _ _
  have hPres : ∀ X : adj.toMonad.Algebra,
      PreservesColimit
        (parallelPair ((L₂ ⋙ F₁).map X.a) (adj.counit.app ((L₂ ⋙ F₁).obj X.A))) (G₁ ⋙ G₂) :=
    fun X ↦ by
      let p := (L₂ ⋙ F₁).map X.a
      let q := adj.counit.app ((L₂ ⋙ F₁).obj X.A)
      have : IsReflexivePair p q := Monad.MonadicityInternal.main_pair_reflexive adj X
      have hpq_split : (G₁ ⋙ G₂).IsSplitPair p q :=
        Monad.MonadicityInternal.main_pair_G_split adj X
      have : G₂.IsSplitPair (G₁.map p) (G₁.map q) :=
        ⟨let ⟨Z, π, ⟨sc⟩⟩ := hpq_split.splittable; ⟨Z, π, ⟨sc⟩⟩⟩
      have : CreatesColimit (parallelPair (G₁.map p) (G₁.map q)) G₂ :=
        Monad.createsGSplitCoequalizersOfMonadic G₂ (G₁.map p) (G₁.map q)
      have : HasColimit (parallelPair (G₁.map p) (G₁.map q) ⋙ G₂) := by
        rw [hasColimit_iff_of_iso (diagramIsoParallelPair _)]
        exact inferInstanceAs (HasCoequalizer (G₂.map (G₁.map p)) (G₂.map (G₁.map q)))
      have : PreservesColimit (parallelPair (G₁.map p) (G₁.map q)) G₂ :=
        preservesColimit_of_createsColimit_and_hasColimit _ _
      have : PreservesColimit (parallelPair p q ⋙ G₁) G₂ := by
        apply @preservesColimit_of_iso_diagram _ _ _ _ _ _ _ _ G₂
          (diagramIsoParallelPair (parallelPair p q ⋙ G₁)).symm ?_
        dsimp
        exact ‹_›
      have : PreservesColimit (parallelPair p q) G₁ :=
        Monad.PreservesColimitOfIsReflexivePair.out p q
      exact comp_preservesColimit G₁ G₂
  refine { L := L₂ ⋙ F₁, adj := adj, eqv := ?_ }
  have : ∀ X : adj.toMonad.Algebra,
      IsIso ((Monad.MonadicityInternal.comparisonAdjunction adj).unit.app X) := by
    intro X
    have := hPres X
    apply @isIso_of_reflects_iso _ _ _ _ _ _ _ (Monad.forget adj.toMonad) ?_ _
    change IsIso ((Monad.MonadicityInternal.comparisonAdjunction adj).unit.app X).f
    rw [Monad.MonadicityInternal.comparisonAdjunction_unit_f]
    exact (IsColimit.coconePointUniqueUpToIso (Monad.beckCoequalizer X)
      (Monad.MonadicityInternal.unitColimitOfPreservesCoequalizer X)).isIso_hom
  have : ∀ Y : C₁, IsIso ((Monad.MonadicityInternal.comparisonAdjunction adj).counit.app Y) := by
    intro Y
    rw [Monad.MonadicityInternal.comparisonAdjunction_counit_app]
    change IsIso (IsColimit.coconePointUniqueUpToIso _ ?_).hom
    · exact inferInstance
    · apply @Monad.MonadicityInternal.counitCoequalizerOfReflectsCoequalizer _ _ _ _ _ _ _ _ ?_
      have : HasColimit (parallelPair ((L₂ ⋙ F₁).map ((G₁ ⋙ G₂).map (adj.counit.app Y)))
          (adj.counit.app ((L₂ ⋙ F₁).obj ((G₁ ⋙ G₂).obj Y)))) :=
        hHasSplit ((Monad.comparison adj).obj Y)
      have : PreservesColimit (parallelPair ((L₂ ⋙ F₁).map ((G₁ ⋙ G₂).map (adj.counit.app Y)))
          (adj.counit.app ((L₂ ⋙ F₁).obj ((G₁ ⋙ G₂).obj Y)))) (G₁ ⋙ G₂) :=
        hPres ((Monad.comparison adj).obj Y)
      exact reflectsColimit_of_reflectsIsomorphisms _ (G₁ ⋙ G₂)
  exact (Monad.MonadicityInternal.comparisonAdjunction adj).toEquivalence.isEquivalence_inverse

/-- **Crude Comonadic Composition**: if `B₁` has coreflexive equalizers, `L₁ : B₁ ⥤ B₂` has a right
adjoint, reflects isomorphisms, and preserves coreflexive equalizers, and `L₂ : B₂ ⥤ B₃` is a
comonadic left adjoint, then `L₁ ⋙ L₂` is a comonadic left adjoint. -/
@[instance_reducible]
noncomputable def Comonad.comonadicCompOfPreservesCoreflexiveEqualizers
    {B₁ : Type u₁} [Category.{v} B₁] {B₂ : Type u₂} [Category.{v} B₂]
    {B₃ : Type u₃} [Category.{v} B₃] [HasCoreflexiveEqualizers B₁]
    {L₁ : B₁ ⥤ B₂} {R₁ : B₂ ⥤ B₁} (adj₁ : L₁ ⊣ R₁) [L₁.ReflectsIsomorphisms]
    [Comonad.PreservesLimitOfIsCoreflexivePair L₁]
    (L₂ : B₂ ⥤ B₃) [ComonadicLeftAdjoint L₂] :
    ComonadicLeftAdjoint (L₁ ⋙ L₂) := by
  let R₂ := comonadicRightAdjoint L₂
  let adj := adj₁.comp (comonadicAdjunction L₂)
  have : L₂.ReflectsIsomorphisms := reflectsIsomorphisms_of_comonadic L₂
  have : (L₁ ⋙ L₂).ReflectsIsomorphisms := inferInstance
  have hHasCosplit : ∀ A : adj.toComonad.Coalgebra,
      HasEqualizer ((R₂ ⋙ R₁).map A.a) (adj.unit.app ((R₂ ⋙ R₁).obj A.A)) := fun A ↦ by
    have : IsCoreflexivePair ((R₂ ⋙ R₁).map A.a) (adj.unit.app ((R₂ ⋙ R₁).obj A.A)) :=
      Comonad.ComonadicityInternal.main_pair_coreflexive adj A
    exact HasCoreflexiveEqualizers.has_eq _ _
  have hPres : ∀ X : adj.toComonad.Coalgebra,
      PreservesLimit
        (parallelPair ((R₂ ⋙ R₁).map X.a) (adj.unit.app ((R₂ ⋙ R₁).obj X.A))) (L₁ ⋙ L₂) :=
    fun X ↦ by
      let p := (R₂ ⋙ R₁).map X.a
      let q := adj.unit.app ((R₂ ⋙ R₁).obj X.A)
      have : IsCoreflexivePair p q := Comonad.ComonadicityInternal.main_pair_coreflexive adj X
      have hpq_cosplit : (L₁ ⋙ L₂).IsCosplitPair p q :=
        Comonad.ComonadicityInternal.main_pair_F_cosplit adj X
      have : L₂.IsCosplitPair (L₁.map p) (L₁.map q) :=
        ⟨let ⟨Z, ι, ⟨se⟩⟩ := hpq_cosplit.splittable; ⟨Z, ι, ⟨se⟩⟩⟩
      have : CreatesLimit (parallelPair (L₁.map p) (L₁.map q)) L₂ :=
        Comonad.createsFSplitEqualizersOfComonadic (F := L₂) (L₁.map p) (L₁.map q)
      have : HasLimit (parallelPair (L₁.map p) (L₁.map q) ⋙ L₂) := by
        rw [hasLimit_iff_of_iso (diagramIsoParallelPair _)]
        exact inferInstanceAs (HasEqualizer (L₂.map (L₁.map p)) (L₂.map (L₁.map q)))
      have : PreservesLimit (parallelPair (L₁.map p) (L₁.map q)) L₂ :=
        preservesLimit_of_createsLimit_and_hasLimit _ _
      have : PreservesLimit (parallelPair p q ⋙ L₁) L₂ := by
        apply @preservesLimit_of_iso_diagram _ _ _ _ _ _ _ _ L₂
          (diagramIsoParallelPair (parallelPair p q ⋙ L₁)).symm ?_
        dsimp
        exact ‹_›
      have : PreservesLimit (parallelPair p q) L₁ :=
        Comonad.PreservesLimitOfIsCoreflexivePair.out p q
      exact comp_preservesLimit L₁ L₂
  refine { R := R₂ ⋙ R₁, adj := adj, eqv := ?_ }
  have : ∀ X : adj.toComonad.Coalgebra,
      IsIso ((Comonad.ComonadicityInternal.comparisonAdjunction adj).counit.app X) := by
    intro X
    have := hPres X
    apply @isIso_of_reflects_iso _ _ _ _ _ _ _ (Comonad.forget adj.toComonad) ?_ _
    change IsIso ((Comonad.ComonadicityInternal.comparisonAdjunction adj).counit.app X).f
    rw [Comonad.ComonadicityInternal.comparisonAdjunction_counit_f]
    exact (IsLimit.conePointUniqueUpToIso (Comonad.beckEqualizer X)
      (Comonad.ComonadicityInternal.counitLimitOfPreservesEqualizer X)).isIso_inv
  have : ∀ Y : B₁, IsIso ((Comonad.ComonadicityInternal.comparisonAdjunction adj).unit.app Y) := by
    intro Y
    rw [Comonad.ComonadicityInternal.comparisonAdjunction_unit_app]
    change IsIso (IsLimit.conePointUniqueUpToIso _ ?_).inv
    · exact inferInstance
    · apply @Comonad.ComonadicityInternal.unitEqualizerOfCoreflectsEqualizer _ _ _ _ _ _ _ _ ?_
      have : HasLimit (parallelPair ((R₂ ⋙ R₁).map ((L₁ ⋙ L₂).map (adj.unit.app Y)))
          (adj.unit.app ((R₂ ⋙ R₁).obj ((L₁ ⋙ L₂).obj Y)))) :=
        hHasCosplit ((Comonad.comparison adj).obj Y)
      have : PreservesLimit (parallelPair ((R₂ ⋙ R₁).map ((L₁ ⋙ L₂).map (adj.unit.app Y)))
          (adj.unit.app ((R₂ ⋙ R₁).obj ((L₁ ⋙ L₂).obj Y)))) (L₁ ⋙ L₂) :=
        hPres ((Comonad.comparison adj).obj Y)
      exact reflectsLimit_of_reflectsIsomorphisms _ (L₁ ⋙ L₂)
  exact
    (Comonad.ComonadicityInternal.comparisonAdjunction adj).toEquivalence.symm.isEquivalence_inverse

/-- Contravariant powerset functor `𝒫 : (Type u)ᵒᵖ ⥤ Type u` sending `X` to `Set X` and `f` to
preimage `Set.preimage f`. -/
@[implicit_reducible]
def Types.contraPowersetFunctor : (Type u)ᵒᵖ ⥤ Type u where
  obj X := Set X.unop
  map f := TypeCat.ofHom (Set.preimage f.unop)

@[simp]
lemma Types.contraPowersetFunctor_obj (X : (Type u)ᵒᵖ) :
    Types.contraPowersetFunctor.obj X = Set X.unop := rfl

lemma Types.contraPowersetFunctor_map_apply {X Y : (Type u)ᵒᵖ} (f : X ⟶ Y) (S : Set X.unop) :
    Types.contraPowersetFunctor.map f S = f.unop ⁻¹' S := rfl

/-- Self-dual adjunction `contraPowersetFunctor.rightOp ⊣ contraPowersetFunctor`. -/
def Types.contraPowersetAdj :
    Types.contraPowersetFunctor.{u}.rightOp ⊣ Types.contraPowersetFunctor.{u} :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun X Y ↦
        { toFun := fun φ ↦ TypeCat.ofHom fun x ↦
            ({ y : Y.unop |
               let S : Set X := (φ.unop : Y.unop ⟶ Set X) y
               x ∈ S } : Set Y.unop)
          invFun := fun ψ ↦ Quiver.Hom.op <| TypeCat.ofHom fun y ↦
            ({ x : X |
               let T : Set Y.unop := (ψ : X ⟶ Set Y.unop) x
               y ∈ T } : Set X)
          left_inv := fun _ ↦ by apply Quiver.Hom.unop_inj; rfl
          right_inv := fun _ ↦ rfl }
      homEquiv_naturality_left_symm := fun _ _ ↦ by apply Quiver.Hom.unop_inj; rfl
      homEquiv_naturality_right := fun _ _ ↦ rfl }

/-- The contravariant powerset functor reflects isomorphisms. -/
instance Types.instReflectsIsomorphismsContraPowersetFunctor :
    Types.contraPowersetFunctor.{u}.ReflectsIsomorphisms where
  reflects {Y X} fOp hf := by
    let f : X.unop ⟶ Y.unop := fOp.unop
    have hbij : Function.Bijective (Types.contraPowersetFunctor.map fOp) :=
      (isIso_iff_bijective (Types.contraPowersetFunctor.map fOp)).mp hf
    have hinj : Function.Injective f := by
      intro x₁ x₂ hx
      obtain ⟨S, hS⟩ := hbij.2 ({x₁} : Set X.unop)
      let S' : Set Y.unop := S
      have hS' : f ⁻¹' S' = ({x₁} : Set X.unop) := hS
      have hx₁S : f x₁ ∈ S' := by
        have hmem : x₁ ∈ f ⁻¹' S' := by rw [hS']; rfl
        exact hmem
      have hx₂ : x₂ ∈ ({x₁} : Set X.unop) := by
        rw [← hS']; change f x₂ ∈ S'; rwa [← hx]
      exact hx₂.symm
    have hsurj : Function.Surjective f := by
      intro y
      by_contra hny
      let Sy : Set Y.unop := {y}
      let S0 : Set Y.unop := ∅
      have hempty : f ⁻¹' Sy = f ⁻¹' S0 := by
        ext x; simp only [Sy, S0, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false,
          iff_false]
        intro hxy; exact hny ⟨x, hxy⟩
      have hy : Sy = S0 := hbij.1 hempty
      exact Set.singleton_ne_empty y hy
    have : IsIso f := (isIso_iff_bijective f).mpr ⟨hinj, hsurj⟩
    exact inferInstanceAs (IsIso f.op)

/-- Every reflexive pair in `(Type u)ᵒᵖ` maps under `contraPowersetFunctor` to a split coequalizer,
so `contraPowersetFunctor` preserves all reflexive coequalizers. -/
instance Types.instPreservesColimitOfIsReflexivePairContraPowersetFunctor :
    Monad.PreservesColimitOfIsReflexivePair Types.contraPowersetFunctor.{u} where
  out {Y X} fOp gOp _ := by
    let f : X.unop ⟶ Y.unop := fOp.unop
    let g : X.unop ⟶ Y.unop := gOp.unop
    let r : Y.unop ⟶ X.unop := (commonSection fOp gOp).unop
    have hfr : f ≫ r = 𝟙 X.unop := Quiver.Hom.op_inj (section_comp_left fOp gOp)
    have hgr : g ≫ r = 𝟙 X.unop := Quiver.Hom.op_inj (section_comp_right fOp gOp)
    have hg_inj : Function.Injective g := fun x₁ x₂ hx ↦ by
      have h₁ : r (g x₁) = x₁ := ConcreteCategory.congr_hom hgr x₁
      have h₂ : r (g x₂) = x₂ := ConcreteCategory.congr_hom hgr x₂
      exact h₁.symm.trans ((congrArg r hx).trans h₂)
    refine ⟨fun {c} hc ↦ ?_⟩
    let i : c.pt.unop ⟶ X.unop := (c.ι.app .one).unop
    have hi_cond : i ≫ f = i ≫ g :=
      Quiver.Hom.op_inj ((c.w WalkingParallelPairHom.left).trans
        (c.w WalkingParallelPairHom.right).symm)
    let fk : Fork f g := Fork.ofι i hi_cond
    let toCocone (s : Fork f g) : Cocone (parallelPair fOp gOp) :=
      Cofork.ofπ (f := fOp) (g := gOp) s.ι.op (Quiver.Hom.unop_inj s.condition)
    have hfk : IsLimit fk :=
      Fork.IsLimit.mk _
        (fun s ↦ (hc.desc (toCocone s)).unop)
        (fun s ↦ Quiver.Hom.op_inj (hc.fac (toCocone s) .one))
        (fun s m hm ↦ Quiver.Hom.op_inj <|
          hc.uniq (toCocone s) m.op fun j ↦ by
            cases j
            · have hc_w : fOp ≫ c.ι.app .one = c.ι.app .zero := c.w WalkingParallelPairHom.left
              have hm' : c.ι.app .one ≫ m.op = s.ι.op := Quiver.Hom.unop_inj hm
              dsimp [toCocone]; rw [← hc_w, assoc, hm']
            · exact Quiver.Hom.unop_inj hm)
    have hi_inj : Function.Injective i := (mono_iff_injective i).mp (Fork.IsLimit.mono hfk)
    have hrange_i : ∀ x : X.unop, (∃ e : c.pt.unop, i e = x) ↔ f x = g x := by
      intro x
      constructor
      · rintro ⟨e, rfl⟩; exact ConcreteCategory.congr_hom hi_cond e
      · intro hfx
        let fkX : Fork f g := Fork.ofι (TypeCat.ofHom fun _ : PUnit.{u + 1} ↦ x) (by ext; exact hfx)
        let l := hfk.lift fkX
        exact ⟨l PUnit.unit, ConcreteCategory.congr_hom (hfk.fac fkX .zero) PUnit.unit⟩
    let P := Types.contraPowersetFunctor.{u}
    let sc : IsSplitCoequalizer (P.map fOp) (P.map gOp) (P.map (c.ι.app .one)) :=
      { rightSection := TypeCat.ofHom (Set.image i)
        leftSection := TypeCat.ofHom (Set.image g)
        condition := by
          rw [← P.map_comp, ← P.map_comp]
          exact congrArg P.map
            ((c.w WalkingParallelPairHom.left).trans (c.w WalkingParallelPairHom.right).symm)
        rightSection_π := by
          ext S
          exact Set.ext fun z ↦ by
            let S' : Set c.pt.unop := S
            change (∃ z' ∈ S', i z' = i z) ↔ z ∈ S'
            exact ⟨fun ⟨z', hz', hiz⟩ ↦ hi_inj hiz ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
        leftSection_bottom := by
          ext B
          exact Set.ext fun x ↦ by
            let B' : Set X.unop := B
            change (∃ b ∈ B', g b = g x) ↔ x ∈ B'
            exact ⟨fun ⟨b, hb, hgb⟩ ↦ hg_inj hgb ▸ hb, fun hx ↦ ⟨x, hx, rfl⟩⟩
        leftSection_top := by
          ext B
          exact Set.ext fun x ↦ by
            let B' : Set X.unop := B
            change (∃ b ∈ B', g b = f x) ↔ ∃ e ∈ i ⁻¹' B', i e = x
            constructor
            · rintro ⟨b, hb, hgb⟩
              have hbx : b = x := by
                have h₁ : r (g b) = b := ConcreteCategory.congr_hom hgr b
                have h₂ : r (f x) = x := ConcreteCategory.congr_hom hfr x
                exact h₁.symm.trans ((congrArg r hgb).trans h₂)
              subst hbx
              obtain ⟨e, rfl⟩ := (hrange_i b).mpr hgb.symm
              exact ⟨e, hb, rfl⟩
            · rintro ⟨e, heB, rfl⟩
              exact ⟨i e, heB, (ConcreteCategory.congr_hom hi_cond e).symm⟩ }
    have hcfP : IsColimit sc.asCofork := sc.isCoequalizer
    let cfOf (t : Cocone (parallelPair fOp gOp ⋙ P)) : Cofork (P.map fOp) (P.map gOp) :=
      Cofork.ofπ (t.ι.app .one : P.obj X ⟶ t.pt)
        ((t.w WalkingParallelPairHom.left).trans (t.w WalkingParallelPairHom.right).symm)
    let descT (t : Cocone (parallelPair fOp gOp ⋙ P)) : P.obj c.pt ⟶ t.pt := hcfP.desc (cfOf t)
    refine ⟨{ desc := descT, fac := fun t j ↦ ?_, uniq := fun t m hm ↦ ?_ }⟩
    · cases j
      · have h₁ : P.map (c.ι.app .one) ≫ descT t = (t.ι.app .one : P.obj X ⟶ t.pt) :=
          hcfP.fac (cfOf t) .one
        have hc_w : fOp ≫ c.ι.app .one = c.ι.app .zero := c.w WalkingParallelPairHom.left
        change P.map (c.ι.app .zero) ≫ descT t = t.ι.app .zero
        rw [← hc_w, P.map_comp, assoc, h₁]
        exact t.w WalkingParallelPairHom.left
      · exact hcfP.fac (cfOf t) .one
    · exact Cofork.IsColimit.hom_ext hcfP ((hm .one).trans (hcfP.fac (cfOf t) .one).symm)

/-- The contravariant powerset functor `𝒫 : (Type u)ᵒᵖ ⥤ Type u` is a monadic right adjoint. -/
@[instance_reducible]
noncomputable def Types.monadicContraPowersetFunctor :
    MonadicRightAdjoint Types.contraPowersetFunctor.{u} := by
  have : HasReflexiveCoequalizers (Type u)ᵒᵖ := inferInstance
  exact Monad.monadicOfHasPreservesReflexiveCoequalizersOfReflectsIsomorphisms
    Types.contraPowersetAdj.{u}

/-- **Linton–Paré Opposite Monadicity Theorem**: for every comonad `G` on `Type u`,
`(G.Coalgebra)ᵒᵖ` is monadic over `Type u` via `G.forget.op ⋙ contraPowersetFunctor`. -/
@[instance_reducible]
noncomputable def Comonad.monadicCoalgebraOpTypes (G : Comonad (Type u)) :
    MonadicRightAdjoint (G.forget.op ⋙ Types.contraPowersetFunctor.{u}) := by
  have : HasReflexiveCoequalizers G.Coalgebraᵒᵖ :=
    ⟨fun {E₁ E₂} f g _ ↦ by
      have : HasEqualizer f.unop g.unop := inferInstance
      let cf : Cofork f g :=
        Cofork.ofπ (equalizer.ι f.unop g.unop).op
          (Quiver.Hom.unop_inj (equalizer.condition f.unop g.unop))
      have hcf : IsColimit cf :=
        Cofork.IsColimit.mk _
          (fun s ↦ (equalizer.lift s.π.unop (Quiver.Hom.op_inj s.condition)).op)
          (fun s ↦ Quiver.Hom.unop_inj (equalizer.lift_ι s.π.unop (Quiver.Hom.op_inj s.condition)))
          (fun s m hm ↦ Quiver.Hom.unop_inj <| equalizer.hom_ext <| by
            have hm' : m.unop ≫ equalizer.ι f.unop g.unop = s.π.unop := Quiver.Hom.op_inj hm
            exact hm'.trans (equalizer.lift_ι s.π.unop (Quiver.Hom.op_inj s.condition)).symm)
      exact HasColimit.mk ⟨cf, hcf⟩⟩
  have : G.forget.op.ReflectsIsomorphisms :=
    ⟨fun f hf ↦ by
      have : IsIso (G.forget.map f.unop) := inferInstanceAs (IsIso (G.forget.op.map f).unop)
      have : IsIso f.unop := isIso_of_reflects_iso f.unop G.forget
      exact inferInstanceAs (IsIso f.unop.op)⟩
  have : Monad.PreservesColimitOfIsReflexivePair G.forget.op :=
    ⟨fun {E₁ E₂} f g _ ↦ by
      have : IsCoreflexivePair f.unop g.unop :=
        IsCoreflexivePair.mk' (commonSection f g).unop
          (Quiver.Hom.op_inj (section_comp_left f g))
          (Quiver.Hom.op_inj (section_comp_right f g))
      let r := commonRetraction f.unop g.unop
      have hfr : f.unop.f ≫ r.f = 𝟙 _ :=
        congrArg Coalgebra.Hom.f (left_comp_retraction f.unop g.unop)
      have hgr : g.unop.f ≫ r.f = 𝟙 _ :=
        congrArg Coalgebra.Hom.f (right_comp_retraction f.unop g.unop)
      have : IsCoreflexivePair f.unop.f g.unop.f := IsCoreflexivePair.mk' r.f hfr hgr
      have : IsCoreflexivePair (G.map f.unop.f) (G.map g.unop.f) :=
        IsCoreflexivePair.mk' (G.map r.f)
          (by rw [← G.map_comp, hfr, G.map_id]) (by rw [← G.map_comp, hgr, G.map_id])
      have : PreservesLimit (parallelPair f.unop g.unop ⋙ G.forget) G.toFunctor := by
        apply @preservesLimit_of_iso_diagram _ _ _ _ _ _ _ _ G.toFunctor
          (diagramIsoParallelPair (parallelPair f.unop g.unop ⋙ G.forget)).symm ?_
        dsimp
        exact Comonad.PreservesLimitOfIsCoreflexivePair.out _ _
      have : PreservesLimit ((parallelPair f.unop g.unop ⋙ G.forget) ⋙ G.toFunctor)
          G.toFunctor := by
        apply @preservesLimit_of_iso_diagram _ _ _ _ _ _ _ _ G.toFunctor
          (diagramIsoParallelPair ((parallelPair f.unop g.unop ⋙ G.forget) ⋙ G.toFunctor)).symm ?_
        dsimp
        exact Comonad.PreservesLimitOfIsCoreflexivePair.out _ _
      have : CreatesLimit (parallelPair f.unop g.unop) G.forget :=
        Comonad.forgetCreatesLimit (parallelPair f.unop g.unop)
      have hPresF : PreservesLimit (parallelPair f.unop g.unop) G.forget :=
        preservesLimit_of_createsLimit_and_hasLimit _ _
      refine ⟨fun {c} hc ↦ ⟨?_⟩⟩
      let fk : Fork f.unop g.unop :=
        Fork.ofι (c.ι.app .one).unop
          (Quiver.Hom.op_inj ((c.w WalkingParallelPairHom.left).trans
            (c.w WalkingParallelPairHom.right).symm))
      let toCocone (s : Fork f.unop g.unop) : Cocone (parallelPair f g) :=
        Cofork.ofπ (f := f) (g := g) s.ι.op (Quiver.Hom.unop_inj s.condition)
      have hfk : IsLimit fk :=
        Fork.IsLimit.mk _
          (fun s ↦ (hc.desc (toCocone s)).unop)
          (fun s ↦ Quiver.Hom.op_inj (hc.fac (toCocone s) .one))
          (fun s m hm ↦ Quiver.Hom.op_inj <|
            hc.uniq (toCocone s) m.op fun j ↦ by
              cases j
              · have hc_w : f ≫ c.ι.app .one = c.ι.app .zero := c.w WalkingParallelPairHom.left
                have hm' : c.ι.app .one ≫ m.op = s.ι.op := Quiver.Hom.unop_inj hm
                dsimp [toCocone]; rw [← hc_w, assoc, hm']
              · exact Quiver.Hom.unop_inj hm)
      have hfkF : IsLimit (G.forget.mapCone fk) := Classical.choice (hPresF.preserves hfk)
      let toConeT (t : Cocone (parallelPair f g ⋙ G.forget.op)) :
          Cone (parallelPair f.unop g.unop ⋙ G.forget) :=
        { pt := t.pt.unop
          π :=
            { app := fun j ↦ match j with
                | .zero => (t.ι.app .one).unop
                | .one => (t.ι.app .one).unop ≫ f.unop.f
              naturality := fun i j u ↦ by
                cases u with
                | id _ => simp
                | left => simp
                | right =>
                    have htw : (t.ι.app .one).unop ≫ f.unop.f = (t.ι.app .one).unop ≫ g.unop.f :=
                      Quiver.Hom.op_inj ((t.w WalkingParallelPairHom.left).trans
                        (t.w WalkingParallelPairHom.right).symm)
                    simpa using htw } }
      refine
        { desc := fun t ↦ (hfkF.lift (toConeT t)).op
          fac := fun t j ↦ Quiver.Hom.unop_inj <| by
            cases j
            · have h₁ : hfkF.lift (toConeT t) ≫ (c.ι.app .one).unop.f = (t.ι.app .one).unop :=
                hfkF.fac (toConeT t) .zero
              have hc_w : (c.ι.app .one).unop.f ≫ f.unop.f = (c.ι.app .zero).unop.f :=
                congrArg Coalgebra.Hom.f (Quiver.Hom.op_inj (c.w WalkingParallelPairHom.left))
              have ht_w : (t.ι.app .one).unop ≫ f.unop.f = (t.ι.app .zero).unop :=
                Quiver.Hom.op_inj (t.w WalkingParallelPairHom.left)
              change hfkF.lift (toConeT t) ≫ (c.ι.app .zero).unop.f = (t.ι.app .zero).unop
              rw [← hc_w, ← assoc, h₁, ht_w]
            · exact hfkF.fac (toConeT t) .zero
          uniq := fun t m hm ↦ Quiver.Hom.unop_inj <|
            hfkF.uniq (toConeT t) m.unop fun j ↦ by
              cases j
              · exact Quiver.Hom.op_inj (hm .one)
              · have hfk_w : (c.ι.app .one).unop.f ≫ f.unop.f = (fk.π.app .one).f := rfl
                have hm₁ : m.unop ≫ (c.ι.app .one).unop.f = (t.ι.app .one).unop :=
                  Quiver.Hom.op_inj (hm .one)
                change m.unop ≫ (fk.π.app .one).f = (t.ι.app .one).unop ≫ f.unop.f
                rw [← hfk_w, ← assoc, hm₁] }⟩
  let _ : MonadicRightAdjoint Types.contraPowersetFunctor.{u} :=
    Types.monadicContraPowersetFunctor.{u}
  exact Monad.monadicCompOfPreservesReflexiveCoequalizers G.adj.op Types.contraPowersetFunctor.{u}

end CrudeCompositionAndOpMonadicity

/-! ### 3. Fundamental slice theorem, comonad of elements, and étale comonad morphisms -/

section SliceAndEtaleComonads

universe v u

lemma coalgebra_eq_of_hom_eqToHom {S : Type u} [Category.{v} S] {M : Comonad S}
    {W₁ W₂ : M.Coalgebra} (i : W₁ ⟶ W₂) (hA : W₁.A = W₂.A) (hi : i.f = eqToHom hA) :
    W₁ = W₂ := by
  have hh : W₁.a ≫ M.map i.f = i.f ≫ W₂.a := i.h
  generalize hf : i.f = f at hh hi
  clear i hf
  rcases W₁ with ⟨A₁, a₁, c₁, d₁⟩
  rcases W₂ with ⟨A₂, a₂, c₂, d₂⟩
  dsimp at hA hi hh
  subst hA
  rw [hi, eqToHom_refl, M.map_id, comp_id, id_comp] at hh
  subst hh
  rfl

lemma coalgebra_eqToHom_f {S : Type u} [Category.{v} S] {M : Comonad S}
    {W₁ W₂ : M.Coalgebra} (h : W₁ = W₂) :
    (eqToHom h).f = eqToHom (congrArg Comonad.Coalgebra.A h) := by
  cases h; rfl

lemma comma_eqToHom_left {A B T : Type*} [Category* A] [Category* B] [Category* T]
    {L : A ⥤ T} {R : B ⥤ T} {u₁ u₂ : Comma L R} (h : u₁ = u₂) :
    (eqToHom h).left = eqToHom (congrArg Comma.left h) := by
  cases h; rfl

lemma over_mk_eq_of_eqToHom {𝒮 : Type*} [Category* 𝒮] {S₀ A B : 𝒮}
    {f : A ⟶ S₀} {g : B ⟶ S₀} (hAB : A = B) (hfg : f = eqToHom hAB ≫ g) :
    Over.mk f = Over.mk g := by
  subst hAB
  rw [eqToHom_refl, id_comp] at hfg
  subst hfg
  rfl

lemma isHomLift_of_comp {𝒜 𝒳 𝒮 : Type*} [Category* 𝒜] [Category* 𝒳] [Category* 𝒮]
    (F : 𝒜 ⥤ 𝒳) (p : 𝒳 ⥤ 𝒮) {R S : 𝒮} {a b : 𝒜} (f : R ⟶ S) (φ : a ⟶ b)
    [(F ⋙ p).IsHomLift f φ] : p.IsHomLift f (F.map φ) :=
  IsHomLift.of_fac' p f (F.map φ)
    (IsHomLift.domain_eq (F ⋙ p) f φ)
    (IsHomLift.codomain_eq (F ⋙ p) f φ)
    (IsHomLift.fac' (F ⋙ p) f φ)

/-- Composite slice-forgetful adjunction
`(Over.forget E ⋙ G.forget) ⊣ (G.cofree ⋙ Over.star E)` for `E : G.Coalgebra`. -/
noncomputable def Comonad.sliceAdj {S : Type u} [Category.{v} S] (G : Comonad S)
    [HasBinaryProducts G.Coalgebra] (E : G.Coalgebra) :
    (Over.forget E ⋙ G.forget) ⊣ (G.cofree ⋙ Over.star E) :=
  (Over.forgetAdjStar E).comp G.adj

/-- For any crude comonad `G` on a finitely complete category `S` (in particular any comonad on
`Type u`) and any `E : G.Coalgebra`, `Over.forget E ⋙ G.forget : Over E ⥤ S` is comonadic. -/
@[instance_reducible]
noncomputable def Comonad.comonadicSliceForget {S : Type u} [Category.{v} S] [HasFiniteLimits S]
    (G : Comonad S) [G.IsCrude] (E : G.Coalgebra) :
    ComonadicLeftAdjoint (Over.forget E ⋙ G.forget) := by
  have : HasFiniteLimits (Over E) := inferInstance
  have : Comonad.PreservesLimitOfIsCoreflexivePair (Over.forget E) :=
    ⟨fun {U₁ U₂} f g _ ↦ inferInstance⟩
  exact Comonad.comonadicCompOfPreservesCoreflexiveEqualizers (Over.forgetAdjStar E) G.forget

/-- Strictness of coalgebra slice comonadicity: under `[HasFiniteLimits S]` and `[G.IsCrude]`, the
comparison functor `Comonad.comparison (G.sliceAdj E) : Over E ⥤ (G.sliceAdj E).toComonad.Coalgebra`
is bijective on objects (hence an isomorphism of categories). -/
theorem Comonad.bijective_comparison_sliceAdj {S : Type u} [Category.{v} S] [HasFiniteLimits S]
    (G : Comonad S) [G.IsCrude] (E : G.Coalgebra) :
    Function.Bijective (Comonad.comparison (G.sliceAdj E)).obj := by
  let K := Comonad.comparison (G.sliceAdj E)
  have : K.IsEquivalence := (G.comonadicSliceForget E).eqv
  constructor
  · intro u₁ u₂ h
    have hA₀ := congrArg Comonad.Coalgebra.A h
    have hA : u₁.left.A = u₂.left.A := hA₀
    let k : u₁ ⟶ u₂ := K.preimage (eqToHom h)
    have hkK : K.map k = eqToHom h := K.map_preimage (eqToHom h)
    have hkf : k.left.f = eqToHom hA :=
      (congrArg Comonad.Coalgebra.Hom.f hkK).trans (coalgebra_eqToHom_f h)
    have hleft : u₁.left = u₂.left := coalgebra_eq_of_hom_eqToHom k.left hA hkf
    rcases u₁ with ⟨L₁, ⟨⟨⟩⟩, hom₁⟩
    rcases u₂ with ⟨L₂, ⟨⟨⟩⟩, hom₂⟩
    change L₁ = L₂ at hleft
    subst hleft
    have hk_id : k.left = 𝟙 L₁ := Coalgebra.Hom.ext (hkf.trans (eqToHom_refl L₁.A hA))
    have hhom : hom₁ = hom₂ := by
      have hw : k.left ≫ hom₂ = hom₁ := Over.w k
      rw [hk_id, id_comp] at hw
      exact hw.symm
    subst hhom
    rfl
  · intro Z
    let u₀ : Over E := K.objPreimage Z
    let e : K.obj u₀ ≅ Z := K.objObjPreimageIso Z
    let eS : u₀.left.A ≅ Z.A := (G.sliceAdj E).toComonad.forget.mapIso e
    let Y : G.Coalgebra :=
      { A := Z.A
        a := eS.inv ≫ u₀.left.a ≫ G.map eS.hom
        counit := by
          rw [assoc, assoc, G.ε.naturality, Functor.id_map, ← assoc u₀.left.a, u₀.left.counit,
            id_comp, eS.inv_hom_id]
        coassoc := by
          have hδ : G.map eS.hom ≫ G.δ.app Z.A = G.δ.app u₀.left.A ≫ G.map (G.map eS.hom) :=
            G.δ.naturality eS.hom
          rw [assoc, assoc, hδ, ← assoc u₀.left.a, u₀.left.coassoc, assoc u₀.left.a,
            G.map_comp, G.map_comp, assoc, assoc, ← G.map_comp_assoc, eS.hom_inv_id,
            G.map_id, id_comp] }
    let φY : u₀.left ≅ Y :=
      { hom := { f := eS.hom
                 h := by dsimp [Y]; rw [← assoc, eS.hom_inv_id, id_comp] }
        inv := { f := eS.inv
                 h := by dsimp [Y]; rw [assoc, assoc, ← G.map_comp, eS.hom_inv_id, G.map_id,
                   comp_id] }
        hom_inv_id := Coalgebra.Hom.ext eS.hom_inv_id
        inv_hom_id := Coalgebra.Hom.ext eS.inv_hom_id }
    let u : Over E := Over.mk (φY.inv ≫ u₀.hom)
    let φU : u₀ ≅ u := Over.isoMk φY (by simp [u])
    let ψ : K.obj u ≅ Z := (K.mapIso φU).symm ≪≫ e
    have hψ_id : ψ.hom.f = 𝟙 Z.A := eS.inv_hom_id
    exact ⟨u, coalgebra_eq_of_hom_eqToHom ψ.hom rfl hψ_id⟩

/-- Strict two-sided inverse functor to `Comonad.comparison (G.sliceAdj E)`. -/
noncomputable def Comonad.strictSliceComparisonInv {S : Type u} [Category.{v} S]
    [HasFiniteLimits S] (G : Comonad S) [G.IsCrude] (E : G.Coalgebra) :
    (G.sliceAdj E).toComonad.Coalgebra ⥤ Over E := by
  let K := Comonad.comparison (G.sliceAdj E)
  have : K.IsEquivalence := (G.comonadicSliceForget E).eqv
  let eObj := Equiv.ofBijective K.obj (G.bijective_comparison_sliceAdj E)
  have hZ (Z : (G.sliceAdj E).toComonad.Coalgebra) : K.obj (eObj.symm Z) = Z :=
    eObj.apply_symm_apply Z
  exact
    { obj := eObj.symm
      map := fun {Z₁ Z₂} f ↦ K.preimage (eqToHom (hZ Z₁) ≫ f ≫ eqToHom (hZ Z₂).symm)
      map_id := fun Z ↦ K.map_injective <| by
        rw [K.map_preimage, K.map_id, id_comp, eqToHom_trans, eqToHom_refl]
      map_comp := fun {Z₁ Z₂ Z₃} f g ↦ K.map_injective <| by
        rw [K.map_comp, K.map_preimage, K.map_preimage, K.map_preimage]
        simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp] }

/-- Strict two-sided category isomorphism identities for `strictSliceComparisonInv`. -/
theorem Comonad.strictSliceComparisonInv_comp {S : Type u} [Category.{v} S] [HasFiniteLimits S]
    (G : Comonad S) [G.IsCrude] (E : G.Coalgebra) :
    Comonad.comparison (G.sliceAdj E) ⋙ G.strictSliceComparisonInv E = 𝟭 (Over E) ∧
      G.strictSliceComparisonInv E ⋙ Comonad.comparison (G.sliceAdj E) = 𝟭 _ := by
  let K := Comonad.comparison (G.sliceAdj E)
  have : K.IsEquivalence := (G.comonadicSliceForget E).eqv
  let eObj := Equiv.ofBijective K.obj (G.bijective_comparison_sliceAdj E)
  have hZ (Z : (G.sliceAdj E).toComonad.Coalgebra) : K.obj (eObj.symm Z) = Z :=
    eObj.apply_symm_apply Z
  constructor
  · refine CategoryTheory.Functor.ext
      (fun u ↦ by change eObj.symm (eObj u) = u; exact eObj.symm_apply_apply u) fun u₁ u₂ f ↦ ?_
    apply K.map_injective
    change K.map (K.preimage (eqToHom (hZ (K.obj u₁)) ≫ K.map f ≫ eqToHom (hZ (K.obj u₂)).symm)) =
      K.map (eqToHom (eObj.symm_apply_apply u₁) ≫ f ≫ eqToHom (eObj.symm_apply_apply u₂).symm)
    rw [K.map_preimage, K.map_comp, K.map_comp, eqToHom_map, eqToHom_map]
  · refine CategoryTheory.Functor.ext
      (fun Z ↦ by change K.obj (eObj.symm Z) = Z; exact hZ Z) fun Z₁ Z₂ f ↦ ?_
    change K.map (K.preimage (eqToHom (hZ Z₁) ≫ f ≫ eqToHom (hZ Z₂).symm)) =
      eqToHom (hZ Z₁) ≫ f ≫ eqToHom (hZ Z₂).symm
    exact K.map_preimage _

/-- **Comonad of elements** `El(E)` on `S` associated to a coalgebra `E : G.Coalgebra`. -/
@[implicit_reducible]
noncomputable def Comonad.elementsComonad {S : Type u} [Category.{v} S] (G : Comonad S)
    [HasBinaryProducts G.Coalgebra] (E : G.Coalgebra) : Comonad S :=
  (G.sliceAdj E).toComonad

/-- Canonical comonad morphism `π_E : El(E) ⟶ G` induced by `Over.forget E : Over E ⥤ G.Coalgebra`.
-/
noncomputable def Comonad.elementsProj {S : Type u} [Category.{v} S] (G : Comonad S)
    [HasBinaryProducts G.Coalgebra] (E : G.Coalgebra) :
    G.elementsComonad E ⟶ G :=
  comonadComparison (G.sliceAdj E) G.adj (Iso.refl (Over.forget E ⋙ G.forget)) ≫
    (Adjunction.adjToComonadIso G).hom

/-- Functor `El : G.Coalgebra ⥤ Over G` in `Comonad S` sending `E` to `elementsProj G E`. -/
noncomputable def Comonad.elementsFunctor {S : Type u} [Category.{v} S] (G : Comonad S)
    [HasBinaryProducts G.Coalgebra] :
    G.Coalgebra ⥤ Over G where
  obj E := Over.mk (G.elementsProj E)
  map {E₁ E₂} u :=
    Over.homMk
      (comonadComparison (G.sliceAdj E₁) (G.sliceAdj E₂)
        (Iso.refl (Over.map u ⋙ Over.forget E₂ ⋙ G.forget)))
      (by
        dsimp [elementsProj]
        rw [← assoc]
        congr 1
        have hcomp := comonadComparison_comp (G.sliceAdj E₁) (G.sliceAdj E₂) G.adj
          (F₁ := Over.map u) (F₂ := Over.forget E₂)
          (Iso.refl (Over.map u ⋙ Over.forget E₂ ⋙ G.forget))
          (Iso.refl (Over.forget E₂ ⋙ G.forget))
        refine hcomp.trans ((comonadComparison_congr (G.sliceAdj E₁) G.adj
          (NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ by dsimp; rw [id_comp, comp_id]))
          _ _ ?_).symm)
        ext x; dsimp; rw [id_comp, id_comp, id_comp])
  map_id E := by
    apply Over.OverMorphism.ext
    refine (comonadComparison_congr (G.sliceAdj E) (G.sliceAdj E) (Over.mapId E)
      (Iso.refl _) (Functor.leftUnitor _) ?_).trans (comonadComparison_id (G.sliceAdj E))
    ext ⟨L, ⟨⟨⟩⟩, hom⟩
    simp
  map_comp {E₁ E₂ E₃} u v := by
    apply Over.OverMorphism.ext
    have hcomp := comonadComparison_comp (G.sliceAdj E₁) (G.sliceAdj E₂) (G.sliceAdj E₃)
      (F₁ := Over.map u) (F₂ := Over.map v)
      (Iso.refl (Over.map u ⋙ Over.forget E₂ ⋙ G.forget))
      (Iso.refl (Over.map v ⋙ Over.forget E₃ ⋙ G.forget))
    refine (comonadComparison_congr (G.sliceAdj E₁) (G.sliceAdj E₃) (Over.mapComp u v)
      _ _ ?_).trans hcomp.symm
    ext ⟨L, ⟨⟨⟩⟩, hom⟩
    simp

/-- A comonad morphism `φ : D ⟶ G` is **étale** if its coalgebra pushforward functor
`coalgebraFunctorOfComonadHom φ : D.Coalgebra ⥤ G.Coalgebra` is a discrete fibration. -/
def ComonadHom.IsEtale {S : Type u} [Category.{v} S] {D G : Comonad S} (φ : D ⟶ G) : Prop :=
  (Comonad.coalgebraFunctorOfComonadHom φ).IsDiscreteFibration

@[simp]
lemma ComonadHom.isEtale_iff {S : Type u} [Category.{v} S] {D G : Comonad S} (φ : D ⟶ G) :
    φ.IsEtale ↔ (Comonad.coalgebraFunctorOfComonadHom φ).IsDiscreteFibration := Iff.rfl

/-- Every slice projection `Over.forget S₀ : Over S₀ ⥤ 𝒮` is a discrete fibration. -/
instance Functor.isDiscreteFibration_overForget {𝒮 : Type*} [Category* 𝒮] (S₀ : 𝒮) :
    (Over.forget S₀).IsDiscreteFibration :=
  Functor.IsDiscreteFibration.of_exists_unique
    (fun {x R} f ↦ by
      let u₀ : Over S₀ := Over.mk (f ≫ x.hom)
      let k₀ : u₀ ⟶ x := Over.homMk f rfl
      exact ⟨u₀, k₀, IsHomLift.of_fac' (Over.forget S₀) f k₀ rfl rfl
        (by rw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]; rfl)⟩)
    (fun {x y₁ y₂ R} f φ₁ φ₂ _ _ ↦ by
      have hy₁ : y₁.left = R := IsHomLift.domain_eq (Over.forget S₀) f φ₁
      have hy₂ : y₂.left = R := IsHomLift.domain_eq (Over.forget S₀) f φ₂
      have hx : x.left = _ := IsHomLift.codomain_eq (Over.forget S₀) f φ₁
      have hφ₁ : φ₁.left = eqToHom hy₁ ≫ f ≫ eqToHom hx.symm :=
        IsHomLift.fac' (Over.forget S₀) f φ₁
      have hφ₂ : φ₂.left = eqToHom hy₂ ≫ f ≫ eqToHom hx.symm :=
        IsHomLift.fac' (Over.forget S₀) f φ₂
      have hy₂₁ : y₂.left = y₁.left := hy₂.trans hy₁.symm
      have hφ₂₁ : φ₂.left = eqToHom hy₂₁ ≫ φ₁.left := by
        rw [hφ₂, hφ₁, eqToHom_trans_assoc]
      rcases y₁ with ⟨L₁, ⟨⟨⟩⟩, hom₁⟩
      rcases y₂ with ⟨L₂, ⟨⟨⟩⟩, hom₂⟩
      change L₂ = L₁ at hy₂₁
      subst hy₂₁
      change φ₂.left = eqToHom rfl ≫ φ₁.left at hφ₂₁
      rw [eqToHom_refl, id_comp] at hφ₂₁
      have hhom : hom₁ = hom₂ := by
        have hw₁ : φ₁.left ≫ x.hom = hom₁ := Over.w φ₁
        have hw₂ : φ₂.left ≫ x.hom = hom₂ := Over.w φ₂
        rw [← hw₁, ← hw₂, hφ₂₁]
      subst hhom
      exact ⟨rfl, Over.OverMorphism.ext (by simpa using hφ₂₁.symm)⟩)

/-- Canonical functor `𝒳 ⥤ Over (p.obj T)` induced by a terminal object `T` of `𝒳`. -/
@[simps!]
def Functor.toOverTerminal {𝒳 𝒮 : Type*} [Category* 𝒳] [Category* 𝒮] (p : 𝒳 ⥤ 𝒮) {T : 𝒳}
    (hT : IsTerminal T) : 𝒳 ⥤ Over (p.obj T) where
  obj x := Over.mk (p.map (hT.from x))
  map {x₁ x₂} φ := Over.homMk (p.map φ)
    (by dsimp; rw [← p.map_comp, hT.hom_ext (φ ≫ hT.from x₂) (hT.from x₁)])

/-- When `𝒳` has a terminal object `T`, a functor `p : 𝒳 ⥤ 𝒮` is a discrete fibration if and only
if `p` factors strictly through a category isomorphism `𝒳 ≅ Over (p.obj T)` over `𝒮`. -/
theorem Functor.isDiscreteFibration_iff_iso_over_of_isTerminal {𝒳 𝒮 : Type*} [Category* 𝒳]
    [Category* 𝒮] (p : 𝒳 ⥤ 𝒮) {T : 𝒳} (hT : IsTerminal T) :
    p.IsDiscreteFibration ↔
      ∃ (G : Over (p.obj T) ⥤ 𝒳),
        p.toOverTerminal hT ⋙ G = 𝟭 𝒳 ∧
          G ⋙ p.toOverTerminal hT = 𝟭 (Over (p.obj T)) ∧
          p.toOverTerminal hT ⋙ Over.forget (p.obj T) = p := by
  let F := p.toOverTerminal hT
  constructor
  · intro _
    have hFaith : F.Faithful :=
      ⟨fun {_ _ _ _} h ↦ p.map_injective (congrArg CommaMorphism.left h)⟩
    have hFull : F.Full :=
      { map_surjective := fun {x₁ x₂} k ↦ by
          let kL : p.obj x₁ ⟶ p.obj x₂ := k.left
          let y := Functor.IsDiscreteFibration.liftObj p x₂ kL
          let ψ : y ⟶ x₂ := Functor.IsDiscreteFibration.liftHom p x₂ kL
          have hy : p.obj y = p.obj x₁ := Functor.IsDiscreteFibration.liftObj_proj p x₂ kL
          have hk : kL ≫ p.map (hT.from x₂) = p.map (hT.from x₁) := Over.w k
          have hmapψ : p.map ψ = eqToHom hy ≫ kL :=
            Functor.IsDiscreteFibration.map_liftHom p x₂ kL
          have : p.IsHomLift (p.map (hT.from x₁)) (ψ ≫ hT.from x₂) :=
            IsHomLift.of_fac' p (p.map (hT.from x₁)) (ψ ≫ hT.from x₂) hy rfl
              (by rw [p.map_comp, hmapψ, assoc, hk, eqToHom_refl, comp_id])
          have hyx : y = x₁ :=
            Functor.IsDiscreteFibration.domain_eq_of_isHomLift p (p.map (hT.from x₁))
              (ψ ≫ hT.from x₂) (hT.from x₁)
          refine ⟨eqToHom hyx.symm ≫ ψ, Over.OverMorphism.ext ?_⟩
          change p.map (eqToHom hyx.symm ≫ ψ) = kL
          rw [p.map_comp, eqToHom_map, hmapψ, eqToHom_trans_assoc, eqToHom_refl, id_comp] }
    have hBij : Function.Bijective F.obj := by
      constructor
      · intro x₁ x₂ h
        have hp : p.obj x₁ = p.obj x₂ := congrArg Comma.left h
        have hhom : eqToHom hp ≫ p.map (hT.from x₂) = p.map (hT.from x₁) := by
          have hk :
              ((eqToHom h : F.obj x₁ ⟶ F.obj x₂).left : p.obj x₁ ⟶ p.obj x₂) ≫
                p.map (hT.from x₂) = p.map (hT.from x₁) := Over.w (eqToHom h)
          have hleft :
              ((eqToHom h : F.obj x₁ ⟶ F.obj x₂).left : p.obj x₁ ⟶ p.obj x₂) = eqToHom hp :=
            comma_eqToHom_left h
          rwa [hleft] at hk
        have : p.IsHomLift (p.map (hT.from x₁)) (hT.from x₂) :=
          IsHomLift.of_fac' p (p.map (hT.from x₁)) (hT.from x₂) hp.symm rfl
            (by rw [eqToHom_refl, comp_id, ← cancel_epi (eqToHom hp), eqToHom_trans_assoc,
              eqToHom_refl, id_comp, hhom])
        exact Functor.IsDiscreteFibration.domain_eq_of_isHomLift p (p.map (hT.from x₁))
          (hT.from x₁) (hT.from x₂)
      · rintro ⟨R, ⟨⟨⟩⟩, hom⟩
        let y := Functor.IsDiscreteFibration.liftObj p T hom
        have hy : p.obj y = R := Functor.IsDiscreteFibration.liftObj_proj p T hom
        have hψ : Functor.IsDiscreteFibration.liftHom p T hom = hT.from y := hT.hom_ext _ _
        have hmap : p.map (hT.from y) = eqToHom hy ≫ hom := by
          rw [← hψ, Functor.IsDiscreteFibration.map_liftHom]
        exact ⟨y, over_mk_eq_of_eqToHom hy hmap⟩
    let eObj := Equiv.ofBijective F.obj hBij
    have hU (u : Over (p.obj T)) : F.obj (eObj.symm u) = u := eObj.apply_symm_apply u
    let G : Over (p.obj T) ⥤ 𝒳 :=
      { obj := eObj.symm
        map := fun {u₁ u₂} k ↦ F.preimage (eqToHom (hU u₁) ≫ k ≫ eqToHom (hU u₂).symm)
        map_id := fun u ↦ F.map_injective <| by
          rw [F.map_preimage, F.map_id, id_comp, eqToHom_trans, eqToHom_refl]
        map_comp := fun {u₁ u₂ u₃} f g ↦ F.map_injective <| by
          rw [F.map_comp, F.map_preimage, F.map_preimage, F.map_preimage]
          simp only [assoc, eqToHom_trans_assoc, eqToHom_refl, id_comp] }
    refine ⟨G, ?_, ?_, rfl⟩
    · refine CategoryTheory.Functor.ext
        (fun x ↦ by change eObj.symm (eObj x) = x; exact eObj.symm_apply_apply x) fun x₁ x₂ φ ↦ ?_
      apply F.map_injective
      change F.map (F.preimage (eqToHom (hU (F.obj x₁)) ≫ F.map φ ≫ eqToHom (hU (F.obj x₂)).symm)) =
        F.map (eqToHom (eObj.symm_apply_apply x₁) ≫ φ ≫ eqToHom (eObj.symm_apply_apply x₂).symm)
      rw [F.map_preimage, F.map_comp, F.map_comp, eqToHom_map, eqToHom_map]
    · refine CategoryTheory.Functor.ext
        (fun u ↦ by change F.obj (eObj.symm u) = u; exact hU u) fun u₁ u₂ k ↦ ?_
      change F.map (F.preimage (eqToHom (hU u₁) ≫ k ≫ eqToHom (hU u₂).symm)) =
        eqToHom (hU u₁) ≫ k ≫ eqToHom (hU u₂).symm
      exact F.map_preimage _
  · rintro ⟨G, hFG, hGF, hp_eq⟩
    rw [← hp_eq]
    exact Functor.IsDiscreteFibration.of_exists_unique
      (fun {x R} f ↦ by
        let u₀ : Over (p.obj T) := Over.mk (f ≫ (F.obj x).hom)
        let k₀ : u₀ ⟶ F.obj x := Over.homMk f rfl
        let y : 𝒳 := G.obj u₀
        have hGF_u₀ : F.obj y = u₀ := congrArg (fun H ↦ H.obj u₀) hGF
        have hFG_x : G.obj (F.obj x) = x := congrArg (fun H ↦ H.obj x) hFG
        let φ : y ⟶ x := G.map k₀ ≫ eqToHom hFG_x
        have hFk₀ : F.map φ = eqToHom hGF_u₀ ≫ k₀ := by
          have hm : F.map (G.map k₀) = eqToHom hGF_u₀ ≫ k₀ ≫
              eqToHom (congrArg (fun H ↦ H.obj (F.obj x)) hGF).symm :=
            CategoryTheory.Functor.congr_hom hGF k₀
          dsimp [φ]
          rw [Functor.map_comp, hm, eqToHom_map]
          have hcoh : eqToHom (congrArg (fun H ↦ H.obj (F.obj x)) hGF).symm ≫
              eqToHom (congrArg F.obj hFG_x) = 𝟙 (F.obj x) := by
            dsimp only [Functor.comp_obj, Functor.id_obj]
            rw [eqToHom_trans, eqToHom_refl]
          rw [assoc, assoc, hcoh, comp_id]
        exact ⟨y, φ, IsHomLift.of_fac' (F ⋙ Over.forget (p.obj T)) f φ
          (congrArg Comma.left hGF_u₀) rfl
          (by simpa [u₀, k₀] using congrArg CommaMorphism.left hFk₀)⟩)
      (fun {x y₁ y₂ R} f φ₁ φ₂ h₁ h₂ ↦ by
        have : (Over.forget (p.obj T)).IsHomLift f (F.map φ₁) :=
          isHomLift_of_comp F (Over.forget (p.obj T)) f φ₁
        have : (Over.forget (p.obj T)).IsHomLift f (F.map φ₂) :=
          isHomLift_of_comp F (Over.forget (p.obj T)) f φ₂
        have hu : F.obj y₁ = F.obj y₂ :=
          Functor.IsDiscreteFibration.domain_eq_of_isHomLift (Over.forget (p.obj T)) f
            (F.map φ₁) (F.map φ₂)
        have hy : y₁ = y₂ := by
          have h₁' : G.obj (F.obj y₁) = y₁ := congrArg (fun H ↦ H.obj y₁) hFG
          have h₂' : G.obj (F.obj y₂) = y₂ := congrArg (fun H ↦ H.obj y₂) hFG
          exact h₁'.symm.trans ((congrArg G.obj hu).trans h₂')
        subst hy
        refine ⟨rfl, ?_⟩
        rw [eqToHom_refl, id_comp]
        have hFφ : F.map φ₁ = F.map φ₂ :=
          Functor.IsDiscreteFibration.hom_ext_of_isHomLift (Over.forget (p.obj T)) f
            (F.map φ₁) (F.map φ₂)
        have hm₁ : G.map (F.map φ₁) = eqToHom (congrArg (fun H ↦ H.obj y₁) hFG) ≫ φ₁ ≫
            eqToHom (congrArg (fun H ↦ H.obj x) hFG).symm :=
          CategoryTheory.Functor.congr_hom hFG φ₁
        have hm₂ : G.map (F.map φ₂) = eqToHom (congrArg (fun H ↦ H.obj y₁) hFG) ≫ φ₂ ≫
            eqToHom (congrArg (fun H ↦ H.obj x) hFG).symm :=
          CategoryTheory.Functor.congr_hom hFG φ₂
        rw [hFφ] at hm₁
        have hmid := (cancel_epi (eqToHom (congrArg (fun H ↦ H.obj y₁) hFG))).mp
          (hm₁.symm.trans hm₂)
        exact (cancel_mono (eqToHom (congrArg (fun H ↦ H.obj x) hFG).symm)).mp hmid)

lemma coalgebra_functor_ext {S : Type u} [Category.{v} S] {C : Type*} [Category* C]
    {G : Comonad S} {F₁ F₂ : C ⥤ G.Coalgebra} (hObj : ∀ x : C, F₁.obj x = F₂.obj x)
    (hMap : ∀ {x y : C} (f : x ⟶ y),
      (F₁.map f).f = eqToHom (congrArg Comonad.Coalgebra.A (hObj x)) ≫ (F₂.map f).f ≫
        eqToHom (congrArg Comonad.Coalgebra.A (hObj y)).symm) :
    F₁ = F₂ := by
  refine CategoryTheory.Functor.ext hObj fun x y f ↦ ?_
  apply G.forget.map_injective
  change (F₁.map f).f = (eqToHom (hObj x)).f ≫ (F₂.map f).f ≫ (eqToHom (hObj y).symm).f
  rw [coalgebra_eqToHom_f (hObj x), coalgebra_eqToHom_f (hObj y).symm]
  exact hMap f

/-- For any crude comonad `G` on a finitely complete category `S` and any `E : G.Coalgebra`, the
projection `elementsProj G E : G.elementsComonad E ⟶ G` is étale. -/
theorem Comonad.isEtale_elementsProj {S : Type u} [Category.{v} S] [HasFiniteLimits S]
    (G : Comonad S) [G.IsCrude] (E : G.Coalgebra) :
    (G.elementsProj E).IsEtale := by
  let K := Comonad.comparison (G.sliceAdj E)
  let Kinv := G.strictSliceComparisonInv E
  obtain ⟨hKKinv, hKinvK⟩ := G.strictSliceComparisonInv_comp E
  let P : (G.sliceAdj E).toComonad.Coalgebra ⥤ G.Coalgebra :=
    Comonad.coalgebraFunctorOfComonadHom (G.elementsProj E)
  have hKP : K ⋙ P = Over.forget E := by
    let φ₀ := comonadComparison (G.sliceAdj E) G.adj (Iso.refl (Over.forget E ⋙ G.forget))
    let eComp := Comonad.coalgebraFunctorOfComonadHomComp φ₀ (Adjunction.adjToComonadIso G).hom
    let eTri := Comonad.comparisonCompCoalgebraFunctorIso (G.sliceAdj E) G.adj
      (F := Over.forget E) (Iso.refl _)
    have hObj : ∀ u : Over E, (K ⋙ P).obj u = (Over.forget E).obj u := fun u ↦ by
      let i₁ := eComp.app (K.obj u)
      let i₂ :=
        (Comonad.coalgebraFunctorOfComonadHom (Adjunction.adjToComonadIso G).hom).mapIso
          (eTri.app u)
      let a₃ : u.left.A ⟶ G.obj u.left.A :=
        ((Comonad.coalgebraFunctorOfComonadHom (Adjunction.adjToComonadIso G).hom).obj
          ((Comonad.comparison G.adj).obj u.left)).a
      have ha₃ : a₃ = u.left.a := by
        change (u.left.a ≫ G.toFunctor.map (𝟙 u.left.A)) ≫ 𝟙 (G.obj u.left.A) = u.left.a
        rw [G.toFunctor.map_id, comp_id, comp_id]
      let i₃ :
          (Comonad.coalgebraFunctorOfComonadHom (Adjunction.adjToComonadIso G).hom).obj
            ((Comonad.comparison G.adj).obj u.left) ≅ u.left :=
        Coalgebra.isoMk (Iso.refl u.left.A) (by
          change a₃ ≫ G.toFunctor.map (𝟙 u.left.A) = 𝟙 u.left.A ≫ u.left.a
          rw [ha₃, G.toFunctor.map_id, comp_id, id_comp])
      let i : (K ⋙ P).obj u ≅ u.left := i₁ ≪≫ i₂ ≪≫ i₃
      let f₁ : u.left.A ⟶ u.left.A := i₁.hom.f
      let f₂ : u.left.A ⟶ u.left.A := i₂.hom.f
      let f₃ : u.left.A ⟶ u.left.A := i₃.hom.f
      have hf₁ : f₁ = 𝟙 u.left.A := rfl
      have hf₂ : f₂ = 𝟙 u.left.A :=
        comparisonCompCoalgebraFunctorIso_hom_app_f (G.sliceAdj E) G.adj
          (Iso.refl (Over.forget E ⋙ G.forget)) u
      have hf₃ : f₃ = 𝟙 u.left.A := rfl
      have hif : i.hom.f = 𝟙 u.left.A := by
        change f₁ ≫ f₂ ≫ f₃ = 𝟙 u.left.A
        rw [hf₁, hf₂, hf₃, id_comp, id_comp]
      exact coalgebra_eq_of_hom_eqToHom i.hom rfl hif
    refine coalgebra_functor_ext hObj fun {u₁ u₂} k ↦ ?_
    change k.left.f = eqToHom (rfl : u₁.left.A = u₁.left.A) ≫ k.left.f ≫
      eqToHom (rfl : u₂.left.A = u₂.left.A)
    rw [eqToHom_refl, eqToHom_refl, id_comp, comp_id]
  have hP_eq : P = Kinv ⋙ Over.forget E := by
    calc
      P = 𝟭 (G.sliceAdj E).toComonad.Coalgebra ⋙ P := rfl
      _ = (Kinv ⋙ K) ⋙ P := by rw [hKinvK]
      _ = Kinv ⋙ (K ⋙ P) := rfl
      _ = Kinv ⋙ Over.forget E := by rw [hKP]
  change P.IsDiscreteFibration
  rw [hP_eq]
  exact Functor.IsDiscreteFibration.of_exists_unique
    (fun {Z R} f ↦ by
      let u := Kinv.obj Z
      let u₀ : Over E := Over.mk (f ≫ u.hom)
      let k₀ : u₀ ⟶ u := Over.homMk f rfl
      have hKZ : K.obj (Kinv.obj Z) = Z := congrArg (fun H ↦ H.obj Z) hKinvK
      let φ : K.obj u₀ ⟶ Z := K.map k₀ ≫ eqToHom hKZ
      have hKinv_Ku₀ : Kinv.obj (K.obj u₀) = u₀ := congrArg (fun H ↦ H.obj u₀) hKKinv
      have hm : Kinv.map (K.map k₀) = eqToHom hKinv_Ku₀ ≫ k₀ ≫
          eqToHom (congrArg (fun H ↦ H.obj u) hKKinv).symm :=
        CategoryTheory.Functor.congr_hom hKKinv k₀
      have hKinvφ : Kinv.map φ = eqToHom hKinv_Ku₀ ≫ k₀ := by
        dsimp [φ]
        rw [Functor.map_comp, hm, eqToHom_map]
        have hcoh : eqToHom (congrArg (fun H ↦ H.obj u) hKKinv).symm ≫
            eqToHom (congrArg Kinv.obj hKZ) = 𝟙 u := by
          dsimp only [Functor.comp_obj, Functor.id_obj]
          rw [eqToHom_trans, eqToHom_refl]
        rw [assoc, assoc, hcoh, comp_id]
      exact ⟨K.obj u₀, φ, IsHomLift.of_fac' (Kinv ⋙ Over.forget E) f φ
        (congrArg Comma.left hKinv_Ku₀) rfl
        (by simpa [u₀, k₀] using congrArg CommaMorphism.left hKinvφ)⟩)
    (fun {Z Y₁ Y₂ R} f φ₁ φ₂ h₁ h₂ ↦ by
      have : (Over.forget E).IsHomLift f (Kinv.map φ₁) :=
        isHomLift_of_comp Kinv (Over.forget E) f φ₁
      have : (Over.forget E).IsHomLift f (Kinv.map φ₂) :=
        isHomLift_of_comp Kinv (Over.forget E) f φ₂
      have hu : Kinv.obj Y₁ = Kinv.obj Y₂ :=
        Functor.IsDiscreteFibration.domain_eq_of_isHomLift (Over.forget E) f
          (Kinv.map φ₁) (Kinv.map φ₂)
      have hY : Y₁ = Y₂ := by
        have h₁' : K.obj (Kinv.obj Y₁) = Y₁ := congrArg (fun H ↦ H.obj Y₁) hKinvK
        have h₂' : K.obj (Kinv.obj Y₂) = Y₂ := congrArg (fun H ↦ H.obj Y₂) hKinvK
        exact h₁'.symm.trans ((congrArg K.obj hu).trans h₂')
      subst hY
      refine ⟨rfl, ?_⟩
      rw [eqToHom_refl, id_comp]
      have hk : Kinv.map φ₁ = Kinv.map φ₂ :=
        Functor.IsDiscreteFibration.hom_ext_of_isHomLift (Over.forget E) f
          (Kinv.map φ₁) (Kinv.map φ₂)
      have hm₁ : K.map (Kinv.map φ₁) = eqToHom (congrArg (fun H ↦ H.obj Y₁) hKinvK) ≫ φ₁ ≫
          eqToHom (congrArg (fun H ↦ H.obj Z) hKinvK).symm :=
        CategoryTheory.Functor.congr_hom hKinvK φ₁
      have hm₂ : K.map (Kinv.map φ₂) = eqToHom (congrArg (fun H ↦ H.obj Y₁) hKinvK) ≫ φ₂ ≫
          eqToHom (congrArg (fun H ↦ H.obj Z) hKinvK).symm :=
        CategoryTheory.Functor.congr_hom hKinvK φ₂
      rw [hk] at hm₁
      have hmid := (cancel_epi (eqToHom (congrArg (fun H ↦ H.obj Y₁) hKinvK))).mp
        (hm₁.symm.trans hm₂)
      exact (cancel_mono (eqToHom (congrArg (fun H ↦ H.obj Z) hKinvK).symm)).mp hmid)

end SliceAndEtaleComonads

end CategoryTheory
