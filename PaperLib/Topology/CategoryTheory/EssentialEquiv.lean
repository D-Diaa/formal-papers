module

public import PaperLib.Topology.CategoryTheory.CechGroupoid
public import Mathlib.Topology.WithTopology

import PaperLib.Topology.Constructions.FiberProduct
import TauCeti.CategoryTheory.IsomorphismClasses

/-!
# Local-Section Surjections and Topological Essential Equivalences

Develops the calculus of continuous local-section surjections and topological essential
equivalences between topological categories and topological groupoids:

1. **Continuous local-section surjections**: `Topology.HasContinuousLocalSections` characterizes
   continuous maps admitting continuous local sections around every codomain point (and its
   `ContinuousOn` ambient-map formulation), shows every such map is a surjective quotient map, and
   proves closure under identities, homeomorphisms, composition, topological fiber-product base
   change, and open-cover disjoint-union projections.
2. **Topological full faithfulness and essential surjectivity**:
   `CategoryTheory.Functor.arrowPullbackMap`, `CategoryTheory.Functor.IsTopologicallyFullyFaithful`,
   `CategoryTheory.Functor.IsTopologicallyEssentiallySurjective`, and
   `CategoryTheory.Functor.IsTopologicalEssentialEquiv`, closed under identities and composition.
3. **Sufficient criteria, coarse-space homeomorphism, and sharpness**: continuous quasi-inverse
   equivalences and pullback refinements `inducedFunctor f` along local-section maps (in particular
   Čech open covers `CechCoverGroupoid U ⥤ Discrete B`) are topological essential equivalences;
   every topological essential equivalence between groupoids is an abstract equivalence inducing
   automorphism isomorphisms and a canonical homeomorphism of coarse spaces
   `Quotient (isIsomorphicSetoid C) ≃ₜ Quotient (isIsomorphicSetoid D)`; and the
   discrete-to-Euclidean unit-groupoid map `Discrete (WithTopology ℝ ⊥) ⥤ Discrete ℝ` witnesses
   sharpness.

## Main declarations

* `Topology.HasContinuousLocalSections`, `Topology.hasContinuousLocalSections_iff`,
  `Topology.hasContinuousLocalSections_iff_continuousOn`,
  `Topology.HasContinuousLocalSections.isQuotientMap`,
  `Topology.HasContinuousLocalSections.comp`,
  `Function.Pullback.hasContinuousLocalSections_snd`,
  `Function.Pullback.hasContinuousLocalSections_fst`,
  `CategoryTheory.CechCoverGroupoid.hasContinuousLocalSections_coverProj`.
* `CategoryTheory.Functor.arrowPullbackMap`,
  `CategoryTheory.Functor.IsTopologicallyFullyFaithful`,
  `CategoryTheory.Functor.IsTopologicallyEssentiallySurjective`,
  `CategoryTheory.Functor.IsTopologicalEssentialEquiv`,
  `CategoryTheory.Functor.isTopologicalEssentialEquiv_id`,
  `CategoryTheory.Functor.IsTopologicalEssentialEquiv.comp`.
* `CategoryTheory.Functor.isTopologicalEssentialEquiv_of_quasiInverse`,
  `CategoryTheory.InducedCategory.isTopologicalEssentialEquiv_inducedFunctor`,
  `CategoryTheory.CechCoverGroupoid.isTopologicalEssentialEquiv_inducedFunctor`,
  `CategoryTheory.Functor.IsTopologicalEssentialEquiv.isEquivalence`,
  `CategoryTheory.Functor.IsTopologicallyFullyFaithful.autMulEquiv`,
  `CategoryTheory.Functor.IsTopologicalEssentialEquiv.isomorphismClassesHomeomorph`,
  `CategoryTheory.Functor.isTopologicalEssentialEquiv_id_discrete_real`,
  `CategoryTheory.Functor.discreteRealBotFunctor_sharpness`.
-/

@[expose] public section

open CategoryTheory Function Topology

namespace Topology

section LocalSections

variable {E B C : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace C]

/-- A continuous map `π : E → B` admits continuous local sections if every point `b : B` has an
open neighborhood `V` carrying a continuous section `σ : V → E` with `π (σ y) = y`. -/
def HasContinuousLocalSections (π : E → B) : Prop :=
  Continuous π ∧
    ∀ b : B, ∃ V : Set B, IsOpen V ∧ b ∈ V ∧ ∃ σ : V → E, Continuous σ ∧ ∀ y : V, π (σ y) = y

theorem hasContinuousLocalSections_iff {π : E → B} :
    HasContinuousLocalSections π ↔
      Continuous π ∧
        ∀ b : B, ∃ V : Set B, IsOpen V ∧ b ∈ V ∧ ∃ σ : V → E, Continuous σ ∧ ∀ y : V, π (σ y) = y :=
  Iff.rfl

/-- Equivalent ambient-map characterization of `HasContinuousLocalSections`: every `b : B` has an
open neighborhood `V` and a map `σ : B → E`, continuous on `V`, satisfying `π (σ y) = y` on `V`. -/
theorem hasContinuousLocalSections_iff_continuousOn {π : E → B} :
    HasContinuousLocalSections π ↔
      Continuous π ∧
        ∀ b : B, ∃ V : Set B, IsOpen V ∧ b ∈ V ∧
          ∃ σ : B → E, ContinuousOn σ V ∧ ∀ y ∈ V, π (σ y) = y := by
  classical
  refine ⟨fun ⟨hc, hloc⟩ ↦ ⟨hc, fun b ↦ ?_⟩, fun ⟨hc, hloc⟩ ↦ ⟨hc, fun b ↦ ?_⟩⟩
  · obtain ⟨V, hVo, hb, σ, hσc, hσs⟩ := hloc b
    let τ : B → E := fun y ↦ if hy : y ∈ V then σ ⟨y, hy⟩ else σ ⟨b, hb⟩
    refine ⟨V, hVo, hb, τ, ?_, fun y hy ↦ by simp [τ, hy, hσs ⟨y, hy⟩]⟩
    exact continuousOn_iff_continuous_domRestrict.mpr (hσc.congr fun y ↦ by simp [τ, y.2])
  · obtain ⟨V, hVo, hb, σ, hσc, hσs⟩ := hloc b
    exact ⟨V, hVo, hb, V.domRestrict σ, hσc.domRestrict, fun y ↦ hσs y.1 y.2⟩

/-- Every map admitting continuous local sections is continuous. -/
theorem HasContinuousLocalSections.continuous {π : E → B} (hπ : HasContinuousLocalSections π) :
    Continuous π :=
  hπ.1

/-- Every map admitting continuous local sections is surjective. -/
theorem HasContinuousLocalSections.surjective {π : E → B} (hπ : HasContinuousLocalSections π) :
    Surjective π := fun b ↦ by
  obtain ⟨V, _, hb, σ, _, hσ⟩ := hπ.2 b
  exact ⟨σ ⟨b, hb⟩, hσ ⟨b, hb⟩⟩

/-- Every continuous map admitting continuous local sections is a quotient map. -/
theorem HasContinuousLocalSections.isQuotientMap {π : E → B} (hπ : HasContinuousLocalSections π) :
    IsQuotientMap π := by
  refine ⟨⟨TopologicalSpace.ext_iff.mpr fun s ↦ ⟨fun hs ↦ hs.preimage hπ.1, fun hs ↦ ?_⟩⟩,
    hπ.surjective⟩
  refine isOpen_iff_mem_nhds.mpr fun b hb ↦ ?_
  obtain ⟨V, hVo, hbV, σ, hσc, hσs⟩ := hπ.2 b
  refine mem_nhds_iff.mpr ⟨Subtype.val '' (σ ⁻¹' (π ⁻¹' s)), ?_, ?_, ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    simpa [hσs y] using hy
  · exact hVo.isOpenEmbedding_subtypeVal.isOpenMap _ (hs.preimage hσc)
  · exact ⟨⟨b, hbV⟩, by simpa [hσs ⟨b, hbV⟩] using hb, rfl⟩

/-- The identity map admits a global continuous section. -/
theorem hasContinuousLocalSections_id : HasContinuousLocalSections (id : B → B) :=
  ⟨continuous_id, fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, Subtype.val, continuous_subtype_val,
    fun _ ↦ rfl⟩⟩

/-- Any homeomorphism admits continuous local sections. -/
theorem _root_.Homeomorph.hasContinuousLocalSections (e : E ≃ₜ B) :
    HasContinuousLocalSections e :=
  ⟨e.continuous, fun _ ↦ ⟨Set.univ, isOpen_univ, trivial, fun y ↦ e.symm y.1,
    e.symm.continuous.comp continuous_subtype_val, fun y ↦ e.apply_symm_apply y.1⟩⟩

/-- Maps admitting continuous local sections are closed under composition. -/
theorem HasContinuousLocalSections.comp {π₁ : B → C} {π₂ : E → B}
    (h₁ : HasContinuousLocalSections π₁) (h₂ : HasContinuousLocalSections π₂) :
    HasContinuousLocalSections (π₁ ∘ π₂) := by
  refine ⟨h₁.1.comp h₂.1, fun c ↦ ?_⟩
  obtain ⟨V₁, hV₁o, hc, σ₁, hσ₁c, hσ₁s⟩ := h₁.2 c
  obtain ⟨V₂, hV₂o, hb, σ₂, hσ₂c, hσ₂s⟩ := h₂.2 (σ₁ ⟨c, hc⟩)
  let W : Set V₁ := σ₁ ⁻¹' V₂
  have hWo : IsOpen W := hV₂o.preimage hσ₁c
  let V : Set C := Subtype.val '' W
  have hVo : IsOpen V := hV₁o.isOpenEmbedding_subtypeVal.isOpenMap _ hWo
  have hcV : c ∈ V := ⟨⟨c, hc⟩, hb, rfl⟩
  have hmem₁ : ∀ y : V, y.1 ∈ V₁ := fun y ↦ by
    rcases y.2 with ⟨x, -, hx⟩; exact hx ▸ x.2
  have hmem₂ : ∀ y : V, σ₁ ⟨y.1, hmem₁ y⟩ ∈ V₂ := fun y ↦ by
    rcases y.2 with ⟨x, hx, hxeq⟩
    have hx' : (⟨y.1, hmem₁ y⟩ : V₁) = x := Subtype.ext hxeq.symm
    have hx2 : σ₁ x ∈ V₂ := hx
    simpa [hx'] using hx2
  refine ⟨V, hVo, hcV, fun y ↦ σ₂ ⟨σ₁ ⟨y.1, hmem₁ y⟩, hmem₂ y⟩, ?_, fun y ↦ ?_⟩
  · exact hσ₂c.comp ((hσ₁c.comp (continuous_subtype_val.subtype_mk hmem₁)).subtype_mk hmem₂)
  · simp [Function.comp_apply, hσ₂s, hσ₁s]

end LocalSections

end Topology

namespace Function.Pullback

variable {E B B' : Type*} [TopologicalSpace E] [TopologicalSpace B] [TopologicalSpace B']

/-- Base change of continuous local sections along any continuous map `g : B' → B` (second
projection `Pullback.snd : π.Pullback g → B'`). -/
theorem hasContinuousLocalSections_snd {π : E → B} {g : B' → B}
    (hπ : HasContinuousLocalSections π) (hg : Continuous g) :
    HasContinuousLocalSections (Pullback.snd : π.Pullback g → B') := by
  refine ⟨(PaperLib.Function.Pullback.continuous_iff.mp continuous_id).2, fun b' ↦ ?_⟩
  obtain ⟨V, hVo, hgb', σ, hσc, hσs⟩ := hπ.2 (g b')
  refine ⟨g ⁻¹' V, hVo.preimage hg, hgb',
    fun y ↦ ⟨(σ ⟨g y.1, y.2⟩, y.1), hσs ⟨g y.1, y.2⟩⟩, ?_, fun _ ↦ rfl⟩
  exact ((hσc.comp ((hg.comp continuous_subtype_val).subtype_mk fun y ↦ y.2)).prodMk
    continuous_subtype_val).subtype_mk _

/-- Symmetric base change of continuous local sections along `Pullback.fst : g.Pullback π → B'`. -/
theorem hasContinuousLocalSections_fst {π : E → B} {g : B' → B}
    (hπ : HasContinuousLocalSections π) (hg : Continuous g) :
    HasContinuousLocalSections (Pullback.fst : g.Pullback π → B') := by
  have hcomp :
      (Pullback.fst : g.Pullback π → B') =
        (Pullback.snd : π.Pullback g → B') ∘ ⇑(PaperLib.Function.Pullback.swapHomeomorph g π) := by
    funext p
    exact (PaperLib.Function.Pullback.snd_swapHomeomorph_apply g π p).symm
  rw [hcomp]
  exact (hasContinuousLocalSections_snd hπ hg).comp
    (PaperLib.Function.Pullback.swapHomeomorph g π).hasContinuousLocalSections

end Function.Pullback

namespace CategoryTheory.CechCoverGroupoid

/-- For any open cover `U : ι → Opens B`, the disjoint-union projection `(Σ i, U i) → B` admits
continuous local sections. -/
theorem hasContinuousLocalSections_coverProj {B : Type*} [TopologicalSpace B] {ι : Type*}
    {U : ι → TopologicalSpace.Opens B} (hU : TopologicalSpace.IsOpenCover U) :
    HasContinuousLocalSections (fun q : Σ i, U i ↦ (q.2 : B)) := by
  refine ⟨continuous_sigma fun _ ↦ continuous_subtype_val, fun b ↦ ?_⟩
  obtain ⟨i, hi⟩ := hU.exists_mem b
  refine ⟨(U i : Set B), (U i).isOpen, hi, fun y ↦ ⟨i, ⟨y.1, y.2⟩⟩, ?_, fun _ ↦ rfl⟩
  exact continuous_sigmaMk (σ := fun j ↦ ↥(U j)) (i := i)

end CategoryTheory.CechCoverGroupoid

namespace CategoryTheory

namespace Functor

section FullyFaithful

section

variable {C D : Type*} [Category C] [Category D]

/-- The arrow-pullback comparison map `Ψ_F : Quiver.Total C → (C × C) ×_{D × D} Quiver.Total D`
associated to a functor `F : C ⥤ D`. -/
def arrowPullbackMap (F : C ⥤ D) :
    Quiver.Total C →
      Function.Pullback (Prod.map F.obj F.obj) (fun d : Quiver.Total D ↦ (d.left, d.right)) :=
  fun a ↦ ⟨((a.left, a.right), F.toPrefunctor.mapTotal a), rfl⟩

@[simp, grind =]
theorem arrowPullbackMap_coe (F : C ⥤ D) (a : Quiver.Total C) :
    (F.arrowPullbackMap a).1 = ((a.left, a.right), F.toPrefunctor.mapTotal a) := rfl

end

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace E]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]
  [TopologicalSpace (Quiver.Total E)]

/-- A functor `F : C ⥤ D` is topologically fully faithful if it is topologically continuous and its
arrow-pullback comparison map `Ψ_F` is a homeomorphism. -/
def IsTopologicallyFullyFaithful (F : C ⥤ D) : Prop :=
  F.IsTopologicallyContinuous ∧ IsHomeomorph F.arrowPullbackMap

theorem isTopologicallyFullyFaithful_iff (F : C ⥤ D) :
    F.IsTopologicallyFullyFaithful ↔
      F.IsTopologicallyContinuous ∧ IsHomeomorph F.arrowPullbackMap :=
  Iff.rfl

/-- Equivalently, `F` is topologically fully faithful iff it is topologically continuous and its
arrow-pullback comparison map `Ψ_F` is an inducing bijection. -/
theorem isTopologicallyFullyFaithful_iff_bijective_isInducing (F : C ⥤ D) :
    F.IsTopologicallyFullyFaithful ↔
      F.IsTopologicallyContinuous ∧ Bijective F.arrowPullbackMap ∧ IsInducing F.arrowPullbackMap :=
  ⟨fun ⟨hc, hh⟩ ↦ ⟨hc, hh.bijective, hh.isInducing⟩, fun ⟨hc, hbij, hind⟩ ↦
    ⟨hc, ((Equiv.ofBijective _ hbij).toHomeomorphOfIsInducing hind).isHomeomorph⟩⟩

/-- Every topologically fully faithful functor is topologically continuous. -/
theorem IsTopologicallyFullyFaithful.isTopologicallyContinuous {F : C ⥤ D}
    (hF : F.IsTopologicallyFullyFaithful) : F.IsTopologicallyContinuous :=
  hF.1

/-- The arrow-pullback comparison map `F.arrowPullbackMap` of a topologically fully faithful
functor `F` is a homeomorphism. -/
theorem IsTopologicallyFullyFaithful.isHomeomorph_arrowPullbackMap {F : C ⥤ D}
    (hF : F.IsTopologicallyFullyFaithful) : IsHomeomorph F.arrowPullbackMap :=
  hF.2

/-- Bundled homeomorphism `Quiver.Total C ≃ₜ (C × C) ×_{D × D} Quiver.Total D` for a topologically
fully faithful functor `F`. -/
noncomputable def IsTopologicallyFullyFaithful.arrowPullbackHomeomorph {F : C ⥤ D}
    (hF : F.IsTopologicallyFullyFaithful) :
    Quiver.Total C ≃ₜ
      Function.Pullback (Prod.map F.obj F.obj) (fun d : Quiver.Total D ↦ (d.left, d.right)) :=
  hF.2.homeomorph F.arrowPullbackMap

@[simp, grind =]
theorem IsTopologicallyFullyFaithful.arrowPullbackHomeomorph_apply {F : C ⥤ D}
    (hF : F.IsTopologicallyFullyFaithful) (a : Quiver.Total C) :
    hF.arrowPullbackHomeomorph a = F.arrowPullbackMap a := rfl

/-- The identity functor is topologically fully faithful whenever source and target are
continuous. -/
theorem isTopologicallyFullyFaithful_id_of_continuous_source_target
    (hs : Continuous (Quiver.Total.left : Quiver.Total C → C))
    (ht : Continuous (Quiver.Total.right : Quiver.Total C → C)) :
    (𝟭 C).IsTopologicallyFullyFaithful := by
  refine ⟨isTopologicallyContinuous_id, ?_⟩
  let e : Quiver.Total C ≃ₜ
      Function.Pullback (Prod.map (𝟭 C).obj (𝟭 C).obj)
        (fun d : Quiver.Total C ↦ (d.left, d.right)) :=
    { toFun := (𝟭 C).arrowPullbackMap
      invFun p := p.1.2
      left_inv _ := rfl
      right_inv p := by
        rcases p with ⟨⟨⟨x, y⟩, ⟨u, v, f⟩⟩, h⟩
        simp only [Prod.map_apply, Functor.id_obj, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        rfl
      continuous_toFun := ((hs.prodMk ht).prodMk continuous_id).subtype_mk _
      continuous_invFun := continuous_snd.comp continuous_subtype_val }
  exact e.isHomeomorph

/-- The identity functor of any topological category is topologically fully faithful. -/
theorem isTopologicallyFullyFaithful_id [IsTopologicalCategory C] :
    (𝟭 C).IsTopologicallyFullyFaithful :=
  isTopologicallyFullyFaithful_id_of_continuous_source_target
    IsTopologicalCategory.continuous_source IsTopologicalCategory.continuous_target

/-- Topologically fully faithful functors are closed under composition. -/
theorem IsTopologicallyFullyFaithful.comp {F : C ⥤ D} {G : D ⥤ E}
    (hF : F.IsTopologicallyFullyFaithful) (hG : G.IsTopologicallyFullyFaithful) :
    (F ⋙ G).IsTopologicallyFullyFaithful := by
  refine ⟨hF.1.comp hG.1, ?_⟩
  let eF := hF.arrowPullbackHomeomorph
  let eG := hG.arrowPullbackHomeomorph
  have hstC : Continuous (fun a : Quiver.Total C ↦ (a.left, a.right)) :=
    (continuous_fst.comp continuous_subtype_val).comp eF.continuous
  let invMap :
      Function.Pullback (Prod.map (F ⋙ G).obj (F ⋙ G).obj)
        (fun e : Quiver.Total E ↦ (e.left, e.right)) → Quiver.Total C := fun q ↦
    let qG : Function.Pullback (Prod.map G.obj G.obj)
        (fun e : Quiver.Total E ↦ (e.left, e.right)) :=
      ⟨((F.obj q.1.1.1, F.obj q.1.1.2), q.1.2), q.2⟩
    let d : Quiver.Total D := eG.symm qG
    have hd : (d.left, d.right) = (F.obj q.1.1.1, F.obj q.1.1.2) :=
      congrArg (fun p ↦ p.1.1) (eG.apply_symm_apply qG)
    eF.symm ⟨(q.1.1, d), hd.symm⟩
  let eComp : Quiver.Total C ≃ₜ
      Function.Pullback (Prod.map (F ⋙ G).obj (F ⋙ G).obj)
        (fun e : Quiver.Total E ↦ (e.left, e.right)) :=
    { toFun := (F ⋙ G).arrowPullbackMap
      invFun := invMap
      left_inv a := by
        dsimp only [invMap]
        set qG : Function.Pullback (Prod.map G.obj G.obj)
            (fun e : Quiver.Total E ↦ (e.left, e.right)) :=
          ⟨((F.obj a.left, F.obj a.right),
            G.toPrefunctor.mapTotal (F.toPrefunctor.mapTotal a)), rfl⟩
        have hGeq : eG.symm qG = F.toPrefunctor.mapTotal a :=
          eG.symm_apply_apply (F.toPrefunctor.mapTotal a)
        have hFeq :
            (⟨((a.left, a.right), eG.symm qG),
              (congrArg (fun p ↦ p.1.1) (eG.apply_symm_apply qG)).symm⟩ :
              Function.Pullback (Prod.map F.obj F.obj)
                (fun d : Quiver.Total D ↦ (d.left, d.right))) = eF a :=
          Subtype.ext (Prod.ext rfl hGeq)
        change eF.symm ⟨((a.left, a.right), eG.symm qG), _⟩ = a
        rw [hFeq]
        exact eF.symm_apply_apply a
      right_inv q := by
        dsimp only [invMap]
        set qG : Function.Pullback (Prod.map G.obj G.obj)
            (fun e : Quiver.Total E ↦ (e.left, e.right)) :=
          ⟨((F.obj q.1.1.1, F.obj q.1.1.2), q.1.2), q.2⟩
        set d : Quiver.Total D := eG.symm qG
        have hd : (d.left, d.right) = (F.obj q.1.1.1, F.obj q.1.1.2) :=
          congrArg (fun p ↦ p.1.1) (eG.apply_symm_apply qG)
        set qF : Function.Pullback (Prod.map F.obj F.obj)
            (fun d : Quiver.Total D ↦ (d.left, d.right)) := ⟨(q.1.1, d), hd.symm⟩
        have hFapp : eF (eF.symm qF) = qF := eF.apply_symm_apply qF
        have hGapp : eG d = qG := eG.apply_symm_apply qG
        apply Subtype.ext
        refine Prod.ext (congrArg (fun p ↦ p.1.1) hFapp) ?_
        have hFtot : F.toPrefunctor.mapTotal (eF.symm qF) = d := congrArg (fun p ↦ p.1.2) hFapp
        change G.toPrefunctor.mapTotal (F.toPrefunctor.mapTotal (eF.symm qF)) = q.1.2
        rw [hFtot]
        exact congrArg (fun p ↦ p.1.2) hGapp
      continuous_toFun :=
        (hstC.prodMk (hG.1.continuous_mapTotal.comp hF.1.continuous_mapTotal)).subtype_mk _
      continuous_invFun := by
        have h1 : Continuous (fun q : Function.Pullback (Prod.map (F ⋙ G).obj (F ⋙ G).obj)
            (fun e : Quiver.Total E ↦ (e.left, e.right)) ↦ q.1.1) :=
          continuous_fst.comp continuous_subtype_val
        have h2 : Continuous (fun q : Function.Pullback (Prod.map (F ⋙ G).obj (F ⋙ G).obj)
            (fun e : Quiver.Total E ↦ (e.left, e.right)) ↦ q.1.2) :=
          continuous_snd.comp continuous_subtype_val
        have hqG : Continuous (fun q : Function.Pullback (Prod.map (F ⋙ G).obj (F ⋙ G).obj)
            (fun e : Quiver.Total E ↦ (e.left, e.right)) ↦
            (⟨((F.obj q.1.1.1, F.obj q.1.1.2), q.1.2), q.2⟩ :
              Function.Pullback (Prod.map G.obj G.obj)
                (fun e : Quiver.Total E ↦ (e.left, e.right)))) :=
          (((hF.1.continuous_obj.comp (continuous_fst.comp h1)).prodMk
            (hF.1.continuous_obj.comp (continuous_snd.comp h1))).prodMk h2).subtype_mk _
        exact eF.symm.continuous.comp ((h1.prodMk (eG.symm.continuous.comp hqG)).subtype_mk _) }
  exact eComp.isHomeomorph

/-- Every topologically fully faithful functor is algebraically `FullyFaithful`. -/
noncomputable def IsTopologicallyFullyFaithful.fullyFaithful {F : C ⥤ D}
    (hF : F.IsTopologicallyFullyFaithful) : F.FullyFaithful :=
  have hfull : ∀ {x y : C} (g : F.obj x ⟶ F.obj y), ∃ f : x ⟶ y, F.map f = g := by
    intro x y g
    obtain ⟨⟨u, v, f⟩, h⟩ := hF.2.surjective ⟨((x, y), ⟨F.obj x, F.obj y, g⟩), rfl⟩
    have hl : u = x := congrArg (fun p ↦ p.1.1.1) h
    have hr : v = y := congrArg (fun p ↦ p.1.1.2) h
    have htot : F.toPrefunctor.mapTotal ⟨u, v, f⟩ = ⟨F.obj x, F.obj y, g⟩ :=
      congrArg (fun p ↦ p.1.2) h
    subst hl hr
    exact ⟨f, eq_of_heq ((Quiver.Total.mk.injEq _ _ _ _ _ _).mp htot).2.2⟩
  have hinj : ∀ {x y : C} {g₁ g₂ : x ⟶ y}, F.map g₁ = F.map g₂ → g₁ = g₂ := by
    intro x y g₁ g₂ h
    have htot : (⟨x, y, g₁⟩ : Quiver.Total C) = ⟨x, y, g₂⟩ :=
      hF.2.injective (Subtype.ext (Prod.ext rfl (Quiver.Total.ext rfl rfl (heq_of_eq h))))
    exact eq_of_heq ((Quiver.Total.mk.injEq _ _ _ _ _ _).mp htot).2.2
  { preimage g := (hfull g).choose
    map_preimage g := (hfull g).choose_spec
    preimage_map f := hinj (hfull (F.map f)).choose_spec }

/-- Every topologically fully faithful functor is full. -/
theorem IsTopologicallyFullyFaithful.full {F : C ⥤ D} (hF : F.IsTopologicallyFullyFaithful) :
    F.Full :=
  hF.fullyFaithful.full

/-- Every topologically fully faithful functor is faithful. -/
theorem IsTopologicallyFullyFaithful.faithful {F : C ⥤ D} (hF : F.IsTopologicallyFullyFaithful) :
    F.Faithful :=
  hF.fullyFaithful.faithful

/-- Every topologically fully faithful functor reflects isomorphisms. -/
theorem IsTopologicallyFullyFaithful.reflectsIsomorphisms {F : C ⥤ D}
    (hF : F.IsTopologicallyFullyFaithful) : F.ReflectsIsomorphisms :=
  hF.fullyFaithful.reflectsIsomorphisms

/-- A topologically fully faithful functor induces a group isomorphism `Aut x ≃* Aut (F.obj x)` at
every object `x : C`. -/
noncomputable def IsTopologicallyFullyFaithful.autMulEquiv {F : C ⥤ D}
    (hF : F.IsTopologicallyFullyFaithful) (x : C) : Aut x ≃* Aut (F.obj x) :=
  hF.fullyFaithful.autMulEquivOfFullyFaithful x

@[simp, grind =]
theorem IsTopologicallyFullyFaithful.autMulEquiv_apply {F : C ⥤ D}
    (hF : F.IsTopologicallyFullyFaithful) (x : C) (e : Aut x) :
    hF.autMulEquiv x e = F.mapAut x e := rfl

end FullyFaithful

section EssentialEquiv

private lemma total_eq_of_eqToHom_right {C : Type*} [Category C] {x y y' : C}
    (f : x ⟶ y) (h : y = y') :
    (⟨x, y, f⟩ : Quiver.Total C) = ⟨x, y', f ≫ eqToHom h⟩ := by
  subst h; simp

private lemma total_unit_eq_eqToHom {C : Type*} [Category C] {x y : C} (h : x = y) :
    (⟨y, y, 𝟙 y⟩ : Quiver.Total C) = ⟨x, y, eqToHom h⟩ := by
  subst h; rfl

variable {C D E : Type*} [Category C] [Category D] [Category E]
  [TopologicalSpace C] [TopologicalSpace D] [TopologicalSpace E]
  [TopologicalSpace (Quiver.Total C)] [TopologicalSpace (Quiver.Total D)]
  [TopologicalSpace (Quiver.Total E)]

/-- A functor `F : C ⥤ D` is topologically essentially surjective if it is topologically continuous
and the right comma projection `Comma.right : Comma F (𝟭 D) → D` admits continuous local
sections. -/
def IsTopologicallyEssentiallySurjective (F : C ⥤ D) : Prop :=
  F.IsTopologicallyContinuous ∧ HasContinuousLocalSections (Comma.right : Comma F (𝟭 D) → D)

theorem isTopologicallyEssentiallySurjective_iff (F : C ⥤ D) :
    F.IsTopologicallyEssentiallySurjective ↔
      F.IsTopologicallyContinuous ∧
        HasContinuousLocalSections (Comma.right : Comma F (𝟭 D) → D) :=
  Iff.rfl

/-- Every topologically essentially surjective functor is topologically continuous. -/
theorem IsTopologicallyEssentiallySurjective.isTopologicallyContinuous {F : C ⥤ D}
    (hF : F.IsTopologicallyEssentiallySurjective) : F.IsTopologicallyContinuous :=
  hF.1

/-- For a topologically essentially surjective functor `F : C ⥤ D`, the right comma projection
`Comma.right : Comma F (𝟭 D) → D` admits continuous local sections. -/
theorem IsTopologicallyEssentiallySurjective.hasContinuousLocalSections {F : C ⥤ D}
    (hF : F.IsTopologicallyEssentiallySurjective) :
    HasContinuousLocalSections (Comma.right : Comma F (𝟭 D) → D) :=
  hF.2

/-- When `D` is a groupoid, any topologically essentially surjective functor `F : C ⥤ D` is
algebraically essentially surjective. -/
theorem IsTopologicallyEssentiallySurjective.essSurj [IsGroupoid D] {F : C ⥤ D}
    (hF : F.IsTopologicallyEssentiallySurjective) : F.EssSurj :=
  ⟨fun y ↦ by
    obtain ⟨X, hX⟩ := hF.2.surjective y
    refine ⟨X.left, ⟨asIso (X.hom ≫ eqToHom hX)⟩⟩⟩

/-- The identity functor is topologically essentially surjective whenever the unit section is
continuous. -/
theorem isTopologicallyEssentiallySurjective_id_of_continuous_unit
    (hu : Continuous fun x : C ↦ (⟨x, x, 𝟙 x⟩ : Quiver.Total C)) :
    (𝟭 C).IsTopologicallyEssentiallySurjective := by
  refine ⟨isTopologicallyContinuous_id, Comma.continuous_right, fun _ ↦ ?_⟩
  refine ⟨Set.univ, isOpen_univ, trivial,
    fun x : (Set.univ : Set C) ↦ ⟨x.1, x.1, 𝟙 x.1⟩, ?_, fun _ ↦ rfl⟩
  exact Comma.continuous_iff.mpr ⟨continuous_subtype_val, hu.comp continuous_subtype_val,
    continuous_subtype_val⟩

/-- The identity functor of any topological category is topologically essentially surjective. -/
theorem isTopologicallyEssentiallySurjective_id [IsTopologicalCategory C] :
    (𝟭 C).IsTopologicallyEssentiallySurjective :=
  isTopologicallyEssentiallySurjective_id_of_continuous_unit IsTopologicalCategory.continuous_unit

/-- Topologically essentially surjective functors are closed under composition when the target is a
topological category. -/
theorem IsTopologicallyEssentiallySurjective.comp [IsTopologicalCategory E]
    {F : C ⥤ D} {G : D ⥤ E}
    (hF : F.IsTopologicallyEssentiallySurjective) (hG : G.IsTopologicallyEssentiallySurjective) :
    (F ⋙ G).IsTopologicallyEssentiallySurjective := by
  refine ⟨hF.1.comp hG.1, Comma.continuous_right, fun z₀ ↦ ?_⟩
  obtain ⟨VG, hVGo, hz₀, σG, hσGc, hσGs⟩ := hG.2.2 z₀
  obtain ⟨VF, hVFo, hw₀, σF, hσFc, hσFs⟩ := hF.2.2 (σG ⟨z₀, hz₀⟩).left
  let proj : VG → D := fun z ↦ (σG z).left
  have hproj : Continuous proj := (Comma.continuous_left (L := G) (R := 𝟭 E)).comp hσGc
  let W : Set VG := proj ⁻¹' VF
  have hWo : IsOpen W := hVFo.preimage hproj
  let V : Set E := Subtype.val '' W
  have hVo : IsOpen V := hVGo.isOpenEmbedding_subtypeVal.isOpenMap _ hWo
  have hz₀V : z₀ ∈ V := ⟨⟨z₀, hz₀⟩, hw₀, rfl⟩
  have hmemG : ∀ z : V, z.1 ∈ VG := fun z ↦ by
    rcases z.2 with ⟨x, -, hx⟩; exact hx ▸ x.2
  have hmemF : ∀ z : V, (σG ⟨z.1, hmemG z⟩).left ∈ VF := fun z ↦ by
    rcases z.2 with ⟨x, hx, hxeq⟩
    have hx' : (⟨z.1, hmemG z⟩ : VG) = x := Subtype.ext hxeq.symm
    have hx2 : proj x ∈ VF := hx
    simpa [hx', proj] using hx2
  let zG : V → VG := fun z ↦ ⟨z.1, hmemG z⟩
  let wF : V → VF := fun z ↦ ⟨(σG (zG z)).left, hmemF z⟩
  have hzGc : Continuous zG := continuous_subtype_val.subtype_mk hmemG
  have hwFc : Continuous wF :=
    ((Comma.continuous_left (L := G) (R := 𝟭 E)).comp (hσGc.comp hzGc)).subtype_mk hmemF
  let σ : V → Comma (F ⋙ G) (𝟭 E) := fun z ↦
    { left := (σF (wF z)).left
      right := z.1
      hom := G.map (σF (wF z)).hom ≫
        eqToHom (congrArg G.obj (hσFs (wF z))) ≫
        (σG (zG z)).hom ≫ eqToHom (hσGs (zG z)) }
  refine ⟨V, hVo, hz₀V, σ, ?_, fun _ ↦ rfl⟩
  refine Comma.continuous_iff.mpr
    ⟨(Comma.continuous_left (L := F) (R := 𝟭 D)).comp (hσFc.comp hwFc), ?_,
      continuous_subtype_val⟩
  have h1 : Continuous fun z : V ↦
      (⟨_, _, G.map (σF (wF z)).hom⟩ : Quiver.Total E) :=
    hG.1.continuous_mapTotal.comp
      ((Comma.continuous_totalHom (L := F) (R := 𝟭 D)).comp (hσFc.comp hwFc))
  have h2 : Continuous fun z : V ↦
      (⟨_, _, (σG (zG z)).hom⟩ : Quiver.Total E) :=
    (Comma.continuous_totalHom (L := G) (R := 𝟭 E)).comp (hσGc.comp hzGc)
  have hpair : Continuous fun z : V ↦
      (⟨(⟨_, _, G.map (σF (wF z)).hom⟩, ⟨_, _, (σG (zG z)).hom⟩),
        congrArg G.obj (hσFs (wF z))⟩ :
        {p : Quiver.Total E × Quiver.Total E // p.1.right = p.2.left}) :=
    (h1.prodMk h2).subtype_mk _
  refine (IsTopologicalCategory.continuous_comp.comp hpair).congr fun z ↦ ?_
  simp only [Function.comp_apply, Quiver.Total.comp_def, σ]
  exact (total_eq_of_eqToHom_right
    (G.map (σF (wF z)).hom ≫ eqToHom (congrArg G.obj (hσFs (wF z))) ≫ (σG (zG z)).hom)
    (hσGs (zG z))).trans (by simp [Category.assoc, zG])

/-- A functor `F : C ⥤ D` is a topological essential equivalence if it is both topologically fully
faithful and topologically essentially surjective. -/
def IsTopologicalEssentialEquiv (F : C ⥤ D) : Prop :=
  F.IsTopologicallyFullyFaithful ∧ F.IsTopologicallyEssentiallySurjective

theorem isTopologicalEssentialEquiv_iff (F : C ⥤ D) :
    F.IsTopologicalEssentialEquiv ↔
      F.IsTopologicallyFullyFaithful ∧ F.IsTopologicallyEssentiallySurjective :=
  Iff.rfl

/-- Every topological essential equivalence is topologically fully faithful. -/
theorem IsTopologicalEssentialEquiv.isTopologicallyFullyFaithful {F : C ⥤ D}
    (hF : F.IsTopologicalEssentialEquiv) : F.IsTopologicallyFullyFaithful :=
  hF.1

/-- Every topological essential equivalence is topologically essentially surjective. -/
theorem IsTopologicalEssentialEquiv.isTopologicallyEssentiallySurjective {F : C ⥤ D}
    (hF : F.IsTopologicalEssentialEquiv) : F.IsTopologicallyEssentiallySurjective :=
  hF.2

/-- Every topological essential equivalence is topologically continuous. -/
theorem IsTopologicalEssentialEquiv.isTopologicallyContinuous {F : C ⥤ D}
    (hF : F.IsTopologicalEssentialEquiv) : F.IsTopologicallyContinuous :=
  hF.1.1

/-- The identity functor of any topological category is a topological essential equivalence. -/
theorem isTopologicalEssentialEquiv_id [IsTopologicalCategory C] :
    (𝟭 C).IsTopologicalEssentialEquiv :=
  ⟨isTopologicallyFullyFaithful_id, isTopologicallyEssentiallySurjective_id⟩

/-- Topological essential equivalences are closed under composition when the target is a
topological category. -/
theorem IsTopologicalEssentialEquiv.comp [IsTopologicalCategory E]
    {F : C ⥤ D} {G : D ⥤ E}
    (hF : F.IsTopologicalEssentialEquiv) (hG : G.IsTopologicalEssentialEquiv) :
    (F ⋙ G).IsTopologicalEssentialEquiv :=
  ⟨hF.1.comp hG.1, hF.2.comp hG.2⟩

/-- A topologically continuous, full functor admitting a topologically continuous quasi-inverse
`(G, η, ε)` with continuous unit and counit component maps is a topological essential equivalence
(faithfulness follows automatically from `η : 𝟭 C ≅ F ⋙ G`). -/
theorem isTopologicalEssentialEquiv_of_quasiInverse [IsGroupoid C]
    [TauCeti.IsTopologicalGroupoid C]
    {F : C ⥤ D} (hF_cont : F.IsTopologicallyContinuous) [F.Full]
    {G : D ⥤ C} (hG_cont : G.IsTopologicallyContinuous)
    (η : 𝟭 C ≅ F ⋙ G) (ε : G ⋙ F ≅ 𝟭 D)
    (hη : Continuous fun x : C ↦ (⟨x, G.obj (F.obj x), η.hom.app x⟩ : Quiver.Total C))
    (hε : Continuous fun y : D ↦ (⟨F.obj (G.obj y), y, ε.hom.app y⟩ : Quiver.Total D)) :
    F.IsTopologicalEssentialEquiv := by
  refine ⟨⟨hF_cont, ?_⟩, ⟨hF_cont, Comma.continuous_right, fun _ ↦ ?_⟩⟩
  · have hηinv : Continuous fun y : C ↦ (⟨G.obj (F.obj y), y, η.inv.app y⟩ : Quiver.Total C) :=
      ((TauCeti.IsTopologicalGroupoid.inverseHomeomorph C).continuous.comp hη).congr fun y ↦ by
        simp only [Function.comp_apply, TauCeti.IsTopologicalGroupoid.inverseHomeomorph_apply]
        refine Quiver.Total.ext rfl rfl (heq_of_eq ?_)
        exact IsIso.inv_eq_of_hom_inv_id (η.hom_inv_id_app y)
    let P := Function.Pullback (Prod.map F.obj F.obj) (fun d : Quiver.Total D ↦ (d.left, d.right))
    let invFn : P → Quiver.Total C := fun p ↦
      have hl : F.obj p.1.1.1 = p.1.2.left := congrArg (_root_.Prod.fst : D × D → D) p.2
      have hr : F.obj p.1.1.2 = p.1.2.right := congrArg (_root_.Prod.snd : D × D → D) p.2
      ⟨p.1.1.1, p.1.1.2,
        η.hom.app p.1.1.1 ≫ eqToHom (congrArg G.obj hl) ≫ G.map p.1.2.hom ≫
          eqToHom (congrArg G.obj hr.symm) ≫ η.inv.app p.1.1.2⟩
    have hinv_cont : Continuous invFn := by
      have hx : Continuous (fun p : P ↦ p.1.1.1) :=
        continuous_fst.comp (continuous_fst.comp continuous_subtype_val)
      have hy : Continuous (fun p : P ↦ p.1.1.2) :=
        continuous_snd.comp (continuous_fst.comp continuous_subtype_val)
      have hd : Continuous (fun p : P ↦ p.1.2) := continuous_snd.comp continuous_subtype_val
      have hstep1 : Continuous fun p : P ↦
          (⟨p.1.1.1, G.obj p.1.2.right,
            η.hom.app p.1.1.1 ≫
              eqToHom (congrArg G.obj (congrArg (_root_.Prod.fst : D × D → D) p.2)) ≫
              G.map p.1.2.hom⟩ : Quiver.Total C) :=
        (IsTopologicalCategory.continuous_comp.comp
          (((hη.comp hx).prodMk (hG_cont.continuous_mapTotal.comp hd)).subtype_mk
            fun p ↦ congrArg G.obj (congrArg (_root_.Prod.fst : D × D → D) p.2))).congr fun p ↦ by
          simp only [Function.comp_apply, Quiver.Total.comp_def]; rfl
      refine (IsTopologicalCategory.continuous_comp.comp
        ((hstep1.prodMk (hηinv.comp hy)).subtype_mk
          fun p ↦ congrArg G.obj (congrArg (_root_.Prod.snd : D × D → D) p.2).symm)).congr
        fun p ↦ ?_
      simp only [Function.comp_apply, Quiver.Total.comp_def, invFn, Category.assoc]
    let e : Quiver.Total C ≃ₜ P :=
      { toFun := F.arrowPullbackMap
        invFun := invFn
        left_inv a := by
          rcases a with ⟨x, y, f⟩
          dsimp only [invFn, arrowPullbackMap]
          refine Quiver.Total.ext rfl rfl (heq_of_eq ?_)
          have hnat : f ≫ η.hom.app y = η.hom.app x ≫ G.map (F.map f) := η.hom.naturality f
          calc
            η.hom.app x ≫ eqToHom rfl ≫ G.map (F.map f) ≫ eqToHom rfl ≫ η.inv.app y
                = (η.hom.app x ≫ G.map (F.map f)) ≫ η.inv.app y := by simp [Category.assoc]
            _ = (f ≫ η.hom.app y) ≫ η.inv.app y := by rw [← hnat]
            _ = f := by rw [Category.assoc, η.hom_inv_id_app]; simp
        right_inv p := by
          rcases p with ⟨⟨⟨x, y⟩, ⟨u, v, d⟩⟩, hp⟩
          simp only [Prod.map_apply, Prod.mk.injEq] at hp
          rcases hp with ⟨rfl, rfl⟩
          apply Subtype.ext
          refine Prod.ext rfl ?_
          dsimp only [invFn, arrowPullbackMap]
          refine Quiver.Total.ext rfl rfl (heq_of_eq ?_)
          change F.map (η.hom.app x ≫ eqToHom rfl ≫ G.map d ≫ eqToHom rfl ≫ η.inv.app y) = d
          have hpre : F.map (F.preimage d) = d := F.map_preimage d
          have hnat : F.preimage d ≫ η.hom.app y = η.hom.app x ≫ G.map d := by
            simpa [hpre] using η.hom.naturality (F.preimage d)
          have hEq : η.hom.app x ≫ eqToHom rfl ≫ G.map d ≫ eqToHom rfl ≫ η.inv.app y =
              F.preimage d := by
            calc
              η.hom.app x ≫ eqToHom rfl ≫ G.map d ≫ eqToHom rfl ≫ η.inv.app y
                  = (η.hom.app x ≫ G.map d) ≫ η.inv.app y := by simp [Category.assoc]
              _ = (F.preimage d ≫ η.hom.app y) ≫ η.inv.app y := by rw [← hnat]
              _ = F.preimage d := by rw [Category.assoc, η.hom_inv_id_app]; simp
          rw [hEq, hpre]
        continuous_toFun :=
          (((IsTopologicalCategory.continuous_source.prodMk
            IsTopologicalCategory.continuous_target).prodMk
            hF_cont.continuous_mapTotal).subtype_mk _)
        continuous_invFun := hinv_cont }
    exact e.isHomeomorph
  · refine ⟨Set.univ, isOpen_univ, trivial,
      fun y : (Set.univ : Set D) ↦ ⟨G.obj y.1, y.1, ε.hom.app y.1⟩, ?_, fun _ ↦ rfl⟩
    exact Comma.continuous_iff.mpr ⟨hG_cont.continuous_obj.comp continuous_subtype_val,
      hε.comp continuous_subtype_val, continuous_subtype_val⟩

/-- Every topological essential equivalence into a groupoid is an equivalence of abstract
categories. -/
theorem IsTopologicalEssentialEquiv.isEquivalence [IsGroupoid D] {F : C ⥤ D}
    (hF : F.IsTopologicalEssentialEquiv) : F.IsEquivalence :=
  ⟨hF.1.faithful, hF.1.full, hF.2.essSurj⟩

/-- Every topological essential equivalence `F : C ⥤ D` into a groupoid induces a canonical
homeomorphism of coarse spaces `Quotient (isIsomorphicSetoid C) ≃ₜ Quotient (isIsomorphicSetoid D)`.
-/
noncomputable def IsTopologicalEssentialEquiv.isomorphismClassesHomeomorph [IsGroupoid D]
    {F : C ⥤ D} (hF : F.IsTopologicalEssentialEquiv) :
    _root_.Quotient (isIsomorphicSetoid C) ≃ₜ _root_.Quotient (isIsomorphicSetoid D) := by
  let φ : _root_.Quotient (isIsomorphicSetoid C) → _root_.Quotient (isIsomorphicSetoid D) :=
    _root_.Quotient.lift (fun x : C ↦ _root_.Quotient.mk (isIsomorphicSetoid D) (F.obj x))
      fun _ _ ⟨e⟩ ↦ _root_.Quotient.sound (s := isIsomorphicSetoid D) ⟨F.mapIso e⟩
  have hφ_cont : Continuous φ :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr
      (continuous_quotient_mk'.comp hF.isTopologicallyContinuous.continuous_obj)
  have hfac :
      (_root_.Quotient.mk (isIsomorphicSetoid D) ∘ (Comma.right : Comma F (𝟭 D) → D)) =
        φ ∘ (_root_.Quotient.mk (isIsomorphicSetoid C) ∘ (Comma.left : Comma F (𝟭 D) → C)) := by
    funext X
    exact (_root_.Quotient.sound (s := isIsomorphicSetoid D) ⟨asIso X.hom⟩).symm
  have hqR : IsQuotientMap
      (_root_.Quotient.mk (isIsomorphicSetoid D) ∘ (Comma.right : Comma F (𝟭 D) → D)) :=
    isQuotientMap_quotient_mk'.comp hF.2.2.isQuotientMap
  have hqφ : IsQuotientMap φ :=
    IsQuotientMap.of_comp (continuous_quotient_mk'.comp Comma.continuous_left) hφ_cont (hfac ▸ hqR)
  have hinj : Injective φ := by
    intro q₁ q₂ h
    induction q₁ using _root_.Quotient.inductionOn with
    | h x =>
      induction q₂ using _root_.Quotient.inductionOn with
      | h y =>
        obtain ⟨e⟩ := _root_.Quotient.exact h
        exact _root_.Quotient.sound (s := isIsomorphicSetoid C)
          ⟨hF.1.fullyFaithful.preimageIso e⟩
  exact (isHomeomorph_iff_isQuotientMap_injective.mpr ⟨hqφ, hinj⟩).homeomorph φ

@[simp, grind =]
theorem IsTopologicalEssentialEquiv.isomorphismClassesHomeomorph_apply_mk [IsGroupoid D]
    {F : C ⥤ D} (hF : F.IsTopologicalEssentialEquiv) (x : C) :
    hF.isomorphismClassesHomeomorph (_root_.Quotient.mk _ x) = _root_.Quotient.mk _ (F.obj x) :=
  rfl

end EssentialEquiv

end Functor

namespace InducedCategory

variable {X D : Type*} [Category D] [TopologicalSpace X] [TopologicalSpace D]
  [TopologicalSpace (Quiver.Total D)]

/-- For any continuous base map `f : X → D`, `inducedFunctor f : InducedCategory D f ⥤ D` is
topologically fully faithful. -/
theorem isTopologicallyFullyFaithful_inducedFunctor {f : X → D} (hf : Continuous f) :
    (inducedFunctor f).IsTopologicallyFullyFaithful := by
  refine ⟨isTopologicallyContinuous_inducedFunctor hf, ?_⟩
  have heq : (inducedFunctor f).arrowPullbackMap = ⇑(totalHomeomorph f) := by
    funext a
    exact (totalHomeomorph_apply f a).symm
  rw [heq]
  exact (totalHomeomorph f).isHomeomorph

/-- For any continuous map `f : X → D` admitting continuous local sections on a category `D` with
continuous units, `inducedFunctor f : InducedCategory D f ⥤ D` is topologically essentially
surjective. -/
theorem isTopologicallyEssentiallySurjective_inducedFunctor {f : X → D}
    (hf : HasContinuousLocalSections f)
    (hu : Continuous fun d : D ↦ (⟨d, d, 𝟙 d⟩ : Quiver.Total D)) :
    (inducedFunctor f).IsTopologicallyEssentiallySurjective := by
  refine ⟨isTopologicallyContinuous_inducedFunctor hf.1, Comma.continuous_right, fun d ↦ ?_⟩
  obtain ⟨V, hVo, hd, σ, hσc, hσs⟩ := hf.2 d
  refine ⟨V, hVo, hd, fun y : V ↦ ⟨σ y, y.1, eqToHom (hσs y)⟩, ?_, fun _ ↦ rfl⟩
  refine Comma.continuous_iff.mpr ⟨hσc, ?_, continuous_subtype_val⟩
  exact (hu.comp continuous_subtype_val).congr fun y ↦ Functor.total_unit_eq_eqToHom (hσs y)

/-- If `f : X → D` admits continuous local sections on a topological category `D`, then
`inducedFunctor f : InducedCategory D f ⥤ D` is a topological essential equivalence. -/
theorem isTopologicalEssentialEquiv_inducedFunctor [IsTopologicalCategory D] {f : X → D}
    (hf : HasContinuousLocalSections f) :
    (inducedFunctor f).IsTopologicalEssentialEquiv :=
  ⟨isTopologicallyFullyFaithful_inducedFunctor hf.1,
    isTopologicallyEssentiallySurjective_inducedFunctor hf IsTopologicalCategory.continuous_unit⟩

end InducedCategory

namespace CechCoverGroupoid

/-- For any open cover `U : ι → Opens B`, the canonical projection
`CechCoverGroupoid U ⥤ Discrete B` is a topological essential equivalence. -/
theorem isTopologicalEssentialEquiv_inducedFunctor {B : Type*} [TopologicalSpace B] {ι : Type*}
    {U : ι → TopologicalSpace.Opens B} (hU : TopologicalSpace.IsOpenCover U) :
    (inducedFunctor (Discrete.mk ∘ fun q : Σ i, U i ↦ (q.2 : B)) :
        CechCoverGroupoid U ⥤ Discrete B).IsTopologicalEssentialEquiv := by
  have hcomp :
      (Discrete.mk ∘ fun q : Σ i, U i ↦ (q.2 : B)) =
        ⇑(TauCeti.UnitGroupoid.objectHomeomorph B).symm ∘ (fun q : Σ i, U i ↦ (q.2 : B)) := by
    funext q
    exact (TauCeti.UnitGroupoid.objectHomeomorph_symm_apply B q.2.1).symm
  exact InducedCategory.isTopologicalEssentialEquiv_inducedFunctor
    (hcomp ▸ (TauCeti.UnitGroupoid.objectHomeomorph B).symm.hasContinuousLocalSections.comp
      (hasContinuousLocalSections_coverProj hU))

end CechCoverGroupoid

namespace Functor

section SharpnessWitness

/-- Positive `[Nontrivial]` witness: `Discrete ℝ` is nontrivial and its identity functor is a
topological essential equivalence. -/
theorem isTopologicalEssentialEquiv_id_discrete_real :
    Nontrivial (Discrete ℝ) ∧ (𝟭 (Discrete ℝ)).IsTopologicalEssentialEquiv :=
  ⟨⟨Discrete.mk 0, Discrete.mk 1, fun h ↦ zero_ne_one (Discrete.mk.inj h)⟩,
    isTopologicalEssentialEquiv_id⟩

/-- The identity functor `Discrete (WithTopology ℝ ⊥) ⥤ Discrete ℝ` from the unit groupoid of the
discrete real line to the unit groupoid of the Euclidean real line. -/
def discreteRealBotFunctor : Discrete (WithTopology ℝ ⊥) ⥤ Discrete ℝ :=
  Discrete.functor (Discrete.mk ∘ WithTopology.ofTopology)

@[simp, grind =]
theorem discreteRealBotFunctor_obj (x : Discrete (WithTopology ℝ ⊥)) :
    discreteRealBotFunctor.obj x = Discrete.mk (WithTopology.ofTopology x.as) := rfl

/-- `discreteRealBotFunctor : Discrete (WithTopology ℝ ⊥) ⥤ Discrete ℝ` is topologically fully
faithful and an equivalence of abstract categories, yet fails to be topologically essentially
surjective and its induced coarse-space map is not a homeomorphism. -/
theorem discreteRealBotFunctor_sharpness :
    discreteRealBotFunctor.IsTopologicallyFullyFaithful ∧
      discreteRealBotFunctor.IsEquivalence ∧
      ¬ discreteRealBotFunctor.IsTopologicallyEssentiallySurjective ∧
      ¬ IsHomeomorph (X := _root_.Quotient (isIsomorphicSetoid (Discrete (WithTopology ℝ ⊥))))
        (Y := _root_.Quotient (isIsomorphicSetoid (Discrete ℝ)))
        (isomorphismClasses.map discreteRealBotFunctor.toCatHom) := by
  have : DiscreteTopology (WithTopology ℝ ⊥) := ⟨rfl⟩
  have h1 : Continuous (WithTopology.ofTopology : WithTopology ℝ ⊥ → ℝ) :=
    continuous_of_discreteTopology
  have hobj_cont : Continuous discreteRealBotFunctor.obj :=
    ((TauCeti.UnitGroupoid.objectHomeomorph ℝ).symm.continuous.comp
      (h1.comp (TauCeti.UnitGroupoid.objectHomeomorph (WithTopology ℝ ⊥)).continuous)).congr
      fun ⟨x⟩ ↦ by
        simp [TauCeti.UnitGroupoid.objectHomeomorph_apply,
          TauCeti.UnitGroupoid.objectHomeomorph_symm_apply]
  have htot_cont : Continuous discreteRealBotFunctor.toPrefunctor.mapTotal :=
    ((TauCeti.UnitGroupoid.arrowHomeomorph ℝ).symm.continuous.comp
      (h1.comp (TauCeti.UnitGroupoid.arrowHomeomorph (WithTopology ℝ ⊥)).continuous)).congr
      fun ⟨⟨x⟩, ⟨y⟩, f⟩ ↦ by
        obtain rfl : x = y := Discrete.eq_of_hom f
        simp [TauCeti.UnitGroupoid.arrowHomeomorph_apply,
          TauCeti.UnitGroupoid.arrowHomeomorph_symm_apply]
  have hcont : discreteRealBotFunctor.IsTopologicallyContinuous := ⟨hobj_cont, htot_cont⟩
  have hff : discreteRealBotFunctor.IsTopologicallyFullyFaithful := by
    refine ⟨hcont, ?_⟩
    let invFn : Function.Pullback
        (Prod.map discreteRealBotFunctor.obj discreteRealBotFunctor.obj)
        (fun d : Quiver.Total (Discrete ℝ) ↦ (d.left, d.right)) →
          Quiver.Total (Discrete (WithTopology ℝ ⊥)) := fun p ↦
      (TauCeti.UnitGroupoid.arrowHomeomorph (WithTopology ℝ ⊥)).symm p.1.1.1.as
    let e : Quiver.Total (Discrete (WithTopology ℝ ⊥)) ≃ₜ
        Function.Pullback (Prod.map discreteRealBotFunctor.obj discreteRealBotFunctor.obj)
          (fun d : Quiver.Total (Discrete ℝ) ↦ (d.left, d.right)) :=
      { toFun := discreteRealBotFunctor.arrowPullbackMap
        invFun := invFn
        left_inv := by
          rintro ⟨⟨x⟩, ⟨y⟩, f⟩
          obtain rfl : x = y := Discrete.eq_of_hom f
          simp only [invFn, arrowPullbackMap, TauCeti.UnitGroupoid.arrowHomeomorph_symm_apply]
          refine Quiver.Total.ext rfl rfl (heq_of_eq (Subsingleton.elim _ _))
        right_inv := by
          rintro ⟨⟨⟨⟨x⟩, ⟨y⟩⟩, ⟨⟨u⟩, ⟨v⟩, g⟩⟩, h⟩
          simp only [Prod.map_apply, discreteRealBotFunctor_obj, Prod.mk.injEq,
            Discrete.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have huv : WithTopology.ofTopology x = WithTopology.ofTopology y := Discrete.eq_of_hom g
          have hxy : x = y := WithTopology.ofTopology_injective _ huv
          subst hxy
          apply Subtype.ext
          refine Prod.ext ?_ ?_
          · simp [invFn, arrowPullbackMap, TauCeti.UnitGroupoid.arrowHomeomorph_symm_apply]
          · simp only [invFn, arrowPullbackMap, TauCeti.UnitGroupoid.arrowHomeomorph_symm_apply]
            refine Quiver.Total.ext rfl rfl (heq_of_eq (Subsingleton.elim _ _))
        continuous_toFun :=
          (((IsTopologicalCategory.continuous_source.prodMk
            IsTopologicalCategory.continuous_target).prodMk htot_cont).subtype_mk _)
        continuous_invFun :=
          ((TauCeti.UnitGroupoid.arrowHomeomorph (WithTopology ℝ ⊥)).symm.continuous.comp
            ((TauCeti.UnitGroupoid.objectHomeomorph (WithTopology ℝ ⊥)).continuous.comp
              (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))).congr fun p ↦ by
            simp [invFn, TauCeti.UnitGroupoid.objectHomeomorph_apply] }
    exact e.isHomeomorph
  have heq : discreteRealBotFunctor.IsEquivalence :=
    ⟨hff.faithful, hff.full,
      ⟨fun y ↦ ⟨Discrete.mk (WithTopology.toTopology ⊥ y.as), ⟨Iso.refl _⟩⟩⟩⟩
  have hnot_homeo_real : ¬ IsHomeomorph (WithTopology.ofTopology : WithTopology ℝ ⊥ → ℝ) := by
    intro h
    have hopen : IsOpen (WithTopology.ofTopology ''
        ({WithTopology.toTopology ⊥ (0 : ℝ)} : Set (WithTopology ℝ ⊥))) :=
      h.isOpenMap _ (isOpen_discrete _)
    have heq0 : WithTopology.ofTopology ''
        ({WithTopology.toTopology ⊥ (0 : ℝ)} : Set (WithTopology ℝ ⊥)) = {(0 : ℝ)} := by
      ext r; simp
    rw [heq0] at hopen
    have hne : (0 : ℝ) ∉ interior ({(0 : ℝ)} : Set ℝ) := by
      rw [interior_singleton]
      exact Set.notMem_empty 0
    exact hne (hopen.interior_eq.symm ▸ Set.mem_singleton 0)
  have hnot_coarse :
      ¬ IsHomeomorph (X := _root_.Quotient (isIsomorphicSetoid (Discrete (WithTopology ℝ ⊥))))
        (Y := _root_.Quotient (isIsomorphicSetoid (Discrete ℝ)))
        (isomorphismClasses.map discreteRealBotFunctor.toCatHom) := by
    intro h
    let fCoarse : _root_.Quotient (isIsomorphicSetoid (Discrete (WithTopology ℝ ⊥))) →
        _root_.Quotient (isIsomorphicSetoid (Discrete ℝ)) :=
      isomorphismClasses.map discreteRealBotFunctor.toCatHom
    have hcomp :
        (WithTopology.ofTopology : WithTopology ℝ ⊥ → ℝ) =
          ⇑(TauCeti.UnitGroupoid.isomorphismClassesHomeomorph ℝ) ∘ fCoarse ∘
            ⇑(TauCeti.UnitGroupoid.isomorphismClassesHomeomorph (WithTopology ℝ ⊥)).symm := by
      funext x
      change WithTopology.ofTopology x =
        TauCeti.UnitGroupoid.isomorphismClassesHomeomorph ℝ
          (fCoarse ((TauCeti.UnitGroupoid.isomorphismClassesHomeomorph
            (WithTopology ℝ ⊥)).symm x))
      rw [TauCeti.UnitGroupoid.isomorphismClassesHomeomorph_symm_apply]
      have hmk : fCoarse (_root_.Quotient.mk _ (Discrete.mk x)) =
          _root_.Quotient.mk _ (discreteRealBotFunctor.obj (Discrete.mk x)) :=
        Functor.isomorphismClasses_map_mk discreteRealBotFunctor (Discrete.mk x)
      rw [hmk, discreteRealBotFunctor_obj,
        TauCeti.UnitGroupoid.isomorphismClassesHomeomorph_apply_mk]
    apply hnot_homeo_real
    rw [hcomp]
    exact (TauCeti.UnitGroupoid.isomorphismClassesHomeomorph ℝ).isHomeomorph.comp
      (h.comp (TauCeti.UnitGroupoid.isomorphismClassesHomeomorph
        (WithTopology ℝ ⊥)).symm.isHomeomorph)
  refine ⟨hff, heq, fun hess ↦ hnot_coarse ?_, hnot_coarse⟩
  have hequiv : IsTopologicalEssentialEquiv discreteRealBotFunctor := ⟨hff, hess⟩
  have hsame :
      (isomorphismClasses.map discreteRealBotFunctor.toCatHom :
        _root_.Quotient (isIsomorphicSetoid (Discrete (WithTopology ℝ ⊥))) →
          _root_.Quotient (isIsomorphicSetoid (Discrete ℝ))) =
      ⇑hequiv.isomorphismClassesHomeomorph := by
    funext q
    induction q using _root_.Quotient.inductionOn with
    | h x => exact Functor.isomorphismClasses_map_mk _ x
  rw [hsame]
  exact hequiv.isomorphismClassesHomeomorph.isHomeomorph

end SharpnessWitness

end Functor

end CategoryTheory
