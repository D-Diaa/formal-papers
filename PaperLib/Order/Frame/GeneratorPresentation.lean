module

public import PaperLib.Order.Frame.Subframe
public import PaperLib.Order.Frame.PartialFrame.Congruence

import PaperLib.Order.Frame.Regular

/-!
# Free Frames, Frame Expressions, and Frame Presentations

Constructs the universe-polymorphic free frame `Order.FreeGenFrame G` over a set of generators `G`,
inductive frame expressions `Order.FrameTerm`, and presented frames `Order.GenPresentedFrame G R`
via congruence quotients with cross-universe universal properties (`Order.FreeGenFrame.lift`,
`Order.GenPresentedFrame.lift`, `Order.GenPresentedFrame.IsPresentation`), isomorphism uniqueness
(`Order.GenPresentedFrame.isoOfIsPresentation`), and a nontrivial finite presentation witness
(`Order.GenPresentedFrame.unitPresentationEquivFinThree`).

## Main declarations

- `Order.FreeGenFrame`: upward-closed subsets of `Finset G` ordered by inclusion, carrying
  `Order.Frame`, generator map `Order.FreeGenFrame.of`, cross-universe `Order.FreeGenFrame.lift`,
  `Order.FreeGenFrame.lift_unique`, and `Order.FreeGenFrame.subframe_closure_range_of`.
- `Order.FrameTerm`: inductive syntax of frame expressions over `G` with `Order.FrameTerm.eval` and
  `Order.FrameTerm.toFreeFrame`.
- `Order.GenPresentedFrame`: quotient frame `FreeGenFrame G / closure R`, cross-universe
  `Order.GenPresentedFrame.lift`, `Order.GenPresentedFrame.IsPresentation`,
  `Order.GenPresentedFrame.isPresentation`, `Order.GenPresentedFrame.isoOfIsPresentation`, and
  `Order.GenPresentedFrame.unitPresentationEquivFinThree`.
-/

@[expose] public section

universe u v w

namespace Order

open PaperLib.Order

/-! ### Free frames over a set of generators -/

/-- The free frame `Order.FreeGenFrame G` over a set of generators `G : Type u`, realized as
subsets of `Finset G` upward-closed with respect to `⊆` and ordered by inclusion `⊆`. Each
`S : Finset G` represents the formal finite meet `⋀_{g ∈ S} g`. -/
structure FreeGenFrame (G : Type u) : Type u where
  /-- Underlying family of formal finite meets. -/
  carrier : Set (Finset G)
  /-- Closure under enlarging finite meet sets (weakening in the free meet-semilattice). -/
  isUpperSet' : ∀ ⦃S T : Finset G⦄, S ⊆ T → S ∈ carrier → T ∈ carrier

namespace FreeGenFrame

section Basic

variable {G : Type u}

/-- `SetLike` instance identifying `Order.FreeGenFrame G` with its carrier subset of `Finset G`. -/
instance instSetLike : SetLike (FreeGenFrame G) (Finset G) where
  coe U := U.carrier
  coe_injective U V h := by cases U; cases V; congr

/-- Partial order on `Order.FreeGenFrame G` by inclusion. -/
instance instPartialOrder : PartialOrder (FreeGenFrame G) := .ofSetLike (FreeGenFrame G)

@[ext] lemma ext {U V : FreeGenFrame G} (h : ∀ S, S ∈ U ↔ S ∈ V) : U = V := SetLike.ext h

@[simp] lemma mem_mk {s : Set (Finset G)} {hup} {S : Finset G} :
    S ∈ FreeGenFrame.mk s hup ↔ S ∈ s := Iff.rfl

@[simp, norm_cast] lemma coe_mk {s : Set (Finset G)} {hup} :
    (FreeGenFrame.mk s hup : Set (Finset G)) = s := rfl

lemma isUpperSet {U : FreeGenFrame G} {S T : Finset G} (hST : S ⊆ T) (hS : S ∈ U) : T ∈ U :=
  U.isUpperSet' hST hS

instance instBot : Bot (FreeGenFrame G) where
  bot := ⟨∅, fun _ _ _ h ↦ h.elim⟩

instance instTop : Top (FreeGenFrame G) where
  top := ⟨Set.univ, fun _ _ _ _ ↦ trivial⟩

instance instInhabited : Inhabited (FreeGenFrame G) := ⟨⊥⟩

instance instSup : Max (FreeGenFrame G) where
  max U V := ⟨(U : Set (Finset G)) ∪ V,
    fun _ _ hST hS ↦ hS.elim (fun h ↦ Or.inl (U.isUpperSet hST h))
      (fun h ↦ Or.inr (V.isUpperSet hST h))⟩

instance instInf : Min (FreeGenFrame G) where
  min U V := ⟨(U : Set (Finset G)) ∩ V,
    fun _ _ hST hS ↦ ⟨U.isUpperSet hST hS.1, V.isUpperSet hST hS.2⟩⟩

instance instSupSet : SupSet (FreeGenFrame G) where
  sSup 𝒮 := ⟨⋃ U ∈ 𝒮, (U : Set (Finset G)), fun _ _ hST hS ↦ by
    rcases Set.mem_iUnion₂.mp hS with ⟨U, hU, hSU⟩
    exact Set.mem_iUnion₂.mpr ⟨U, hU, U.isUpperSet hST hSU⟩⟩

instance instInfSet : InfSet (FreeGenFrame G) where
  sInf 𝒮 := ⟨⋂ U ∈ 𝒮, (U : Set (Finset G)), fun _ _ hST hS ↦
    Set.mem_iInter₂.mpr fun U hU ↦ U.isUpperSet hST (Set.mem_iInter₂.mp hS U hU)⟩

@[simp, norm_cast] lemma coe_bot : ((⊥ : FreeGenFrame G) : Set (Finset G)) = ∅ := rfl

@[simp] lemma mem_bot {S : Finset G} : S ∈ (⊥ : FreeGenFrame G) ↔ False := Iff.rfl

@[simp, norm_cast] lemma coe_top : ((⊤ : FreeGenFrame G) : Set (Finset G)) = Set.univ := rfl

@[simp] lemma mem_top (S : Finset G) : S ∈ (⊤ : FreeGenFrame G) := trivial

@[simp, norm_cast] lemma coe_sup (U V : FreeGenFrame G) :
    ((U ⊔ V : FreeGenFrame G) : Set (Finset G)) = (U : Set (Finset G)) ∪ V := rfl

@[simp, grind =] lemma mem_sup {U V : FreeGenFrame G} {S : Finset G} :
    S ∈ U ⊔ V ↔ S ∈ U ∨ S ∈ V := Iff.rfl

@[simp, norm_cast] lemma coe_inf (U V : FreeGenFrame G) :
    ((U ⊓ V : FreeGenFrame G) : Set (Finset G)) = (U : Set (Finset G)) ∩ V := rfl

@[simp, grind =] lemma mem_inf {U V : FreeGenFrame G} {S : Finset G} :
    S ∈ U ⊓ V ↔ S ∈ U ∧ S ∈ V := Iff.rfl

@[simp, norm_cast] lemma coe_sSup (𝒮 : Set (FreeGenFrame G)) :
    ((sSup 𝒮 : FreeGenFrame G) : Set (Finset G)) = ⋃ U ∈ 𝒮, (U : Set (Finset G)) := rfl

@[simp, grind =] lemma mem_sSup {𝒮 : Set (FreeGenFrame G)} {S : Finset G} :
    S ∈ sSup 𝒮 ↔ ∃ U ∈ 𝒮, S ∈ U := by
  change S ∈ ⋃ U ∈ 𝒮, (U : Set (Finset G)) ↔ _
  simp only [Set.mem_iUnion, exists_prop, SetLike.mem_coe]

@[simp, norm_cast] lemma coe_sInf (𝒮 : Set (FreeGenFrame G)) :
    ((sInf 𝒮 : FreeGenFrame G) : Set (Finset G)) = ⋂ U ∈ 𝒮, (U : Set (Finset G)) := rfl

@[simp, grind =] lemma mem_sInf {𝒮 : Set (FreeGenFrame G)} {S : Finset G} :
    S ∈ sInf 𝒮 ↔ ∀ U ∈ 𝒮, S ∈ U := by
  change S ∈ ⋂ U ∈ 𝒮, (U : Set (Finset G)) ↔ _
  exact Set.mem_iInter₂

/-- Complete lattice structure on `Order.FreeGenFrame G`. -/
instance instCompleteLattice : CompleteLattice (FreeGenFrame G) where
  bot := ⊥
  bot_le _ _ h := h.elim
  top := ⊤
  le_top _ _ _ := trivial
  sup := (· ⊔ ·)
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ hU hV := Set.union_subset hU hV
  inf := (· ⊓ ·)
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ hU hV := Set.subset_inter hU hV
  sSup := sSup
  isLUB_sSup _ := ⟨fun _ hU ↦ Set.subset_biUnion_of_mem hU, fun _ hU ↦ Set.iUnion₂_subset hU⟩
  sInf := sInf
  isGLB_sInf _ := ⟨fun _ hU ↦ Set.biInter_subset_of_mem hU, fun _ hU ↦ Set.subset_iInter₂ hU⟩

/-- Frame structure on `Order.FreeGenFrame G`. -/
instance instOrderFrame : Order.Frame (FreeGenFrame G) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun U 𝒮 S ⟨hSU, hS𝒮⟩ ↦ by
        obtain ⟨V, hV𝒮, hSV⟩ := mem_sSup.mp hS𝒮
        exact le_biSup (fun W ↦ U ⊓ W) hV𝒮 ⟨hSU, hSV⟩ }

/-- Canonical generator embedding `G → Order.FreeGenFrame G`. -/
def of (g : G) : FreeGenFrame G where
  carrier := {S : Finset G | g ∈ S}
  isUpperSet' _ _ hST hg := hST hg

/-- Unfolding equation for `Order.FreeGenFrame.of`. -/
theorem of_def (g : G) : (of g : Set (Finset G)) = {S : Finset G | g ∈ S} := rfl

@[simp, grind =] lemma mem_of {g : G} {S : Finset G} : S ∈ of g ↔ g ∈ S := Iff.rfl

private lemma mem_finset_inf_of {S T : Finset G} :
    T ∈ S.inf (of (G := G)) ↔ S ⊆ T := by
  classical
  induction S using Finset.induction_on generalizing T with
  | empty => simp
  | insert g S _ ih =>
    rw [Finset.inf_insert, mem_inf, mem_of, ih, Finset.insert_subset_iff]

/-- Every element `U : Order.FreeGenFrame G` is the supremum of the finite meets of generators in
`U`. -/
theorem eq_iSup_finset_inf (U : FreeGenFrame G) :
    U = ⨆ S ∈ U, S.inf (of (G := G)) := by
  refine le_antisymm (fun S hS ↦ ?_) (iSup₂_le fun S hS T hT ↦ ?_)
  · exact le_biSup (fun K : Finset G ↦ K.inf (of (G := G))) hS
      (mem_finset_inf_of.mpr (Finset.Subset.refl S))
  · exact U.isUpperSet (mem_finset_inf_of.mp hT) hS

/-- The range of `Order.FreeGenFrame.of` generates `Order.FreeGenFrame G` as a subframe. -/
theorem subframe_closure_range_of :
    Subframe.closure (Set.range (of (G := G))) = ⊤ := by
  rw [Subframe.eq_top_iff]
  intro U
  rw [eq_iSup_finset_inf U]
  refine Subframe.iSup_mem fun S ↦ Subframe.iSup_mem fun _ ↦ ?_
  exact Subframe.finset_inf_mem S fun g _ ↦ Subframe.mem_closure_of_mem ⟨g, rfl⟩

end Basic

section Universal

variable {G : Type u} {M : Type v} [Order.Frame M]

/-- Universal property of `Order.FreeGenFrame G`: any map `f : G → M` into an arbitrary frame `M`
(possibly in a different universe) extends to a frame homomorphism `Order.FreeGenFrame G → M`. -/
def lift (f : G → M) : FrameHom (FreeGenFrame G) M where
  toFun U := ⨆ S ∈ U, S.inf f
  map_inf' U V := by
    classical
    refine le_antisymm (le_inf (iSup₂_le fun S hS ↦ le_biSup (fun K : Finset G ↦ K.inf f) hS.1)
      (iSup₂_le fun S hS ↦ le_biSup (fun K : Finset G ↦ K.inf f) hS.2)) ?_
    rw [iSup₂_inf_eq]
    refine iSup₂_le fun S hS ↦ ?_
    rw [inf_iSup₂_eq]
    refine iSup₂_le fun T hT ↦ ?_
    rw [← Finset.inf_union]
    exact le_biSup (fun K : Finset G ↦ K.inf f)
      ⟨U.isUpperSet Finset.subset_union_left hS,
       V.isUpperSet Finset.subset_union_right hT⟩
  map_top' := eq_top_iff.mpr (by
    calc (⊤ : M) = (∅ : Finset G).inf f := (Finset.inf_empty).symm
      _ ≤ ⨆ S ∈ (⊤ : FreeGenFrame G), S.inf f :=
        le_biSup (fun K : Finset G ↦ K.inf f) (mem_top ∅))
  map_sSup' 𝒮 := by
    refine le_antisymm ?_ (sSup_le ?_)
    · refine iSup₂_le fun S hS ↦ ?_
      obtain ⟨U, hU, hSU⟩ := mem_sSup.mp hS
      exact le_trans (le_biSup (fun K : Finset G ↦ K.inf f) hSU)
        (le_sSup ⟨U, hU, rfl⟩)
    · rintro _ ⟨U, hU, rfl⟩
      exact iSup₂_le fun S hS ↦
        le_biSup (fun K : Finset G ↦ K.inf f) (mem_sSup.mpr ⟨U, hU, hS⟩)

/-- Unfolding equation for `Order.FreeGenFrame.lift`. -/
theorem lift_def (f : G → M) : ⇑(lift f) = fun U : FreeGenFrame G ↦ ⨆ S ∈ U, S.inf f := rfl

/-- Evaluation formula for `Order.FreeGenFrame.lift`. -/
theorem lift_apply (f : G → M) (U : FreeGenFrame G) : lift f U = ⨆ S ∈ U, S.inf f := rfl

/-- `Order.FreeGenFrame.lift f` extends `f` along `Order.FreeGenFrame.of`. -/
@[simp] theorem lift_of (f : G → M) (g : G) : lift f (of g) = f g := by
  refine le_antisymm (iSup₂_le fun S hgS ↦ Finset.inf_le hgS) ?_
  calc f g = ({g} : Finset G).inf f := (Finset.inf_singleton).symm
    _ ≤ lift f (of g) := le_biSup (fun K : Finset G ↦ K.inf f) (Finset.mem_singleton_self g)

/-- Uniqueness in the universal property of `Order.FreeGenFrame G`. -/
theorem lift_unique (f : G → M) (h : FrameHom (FreeGenFrame G) M) (hf : ∀ g, h (of g) = f g) :
    h = lift f := by
  ext U
  conv_lhs => rw [eq_iSup_finset_inf U]
  simp only [map_iSup, map_finset_inf]
  rw [lift_apply]
  exact iSup_congr fun S ↦ iSup_congr fun _ ↦ Finset.inf_congr rfl fun g _ ↦ hf g

/-- Extensionality for frame homomorphisms out of `Order.FreeGenFrame G` on generators `of g`. -/
theorem frameHom_ext {h₁ h₂ : FrameHom (FreeGenFrame G) M}
    (h : ∀ g, h₁ (of g) = h₂ (of g)) : h₁ = h₂ := by
  rw [lift_unique (fun g ↦ h₁ (of g)) h₁ fun _ ↦ rfl,
    lift_unique (fun g ↦ h₁ (of g)) h₂ fun g ↦ (h g).symm]

end Universal

end FreeGenFrame

/-! ### Frame expressions over generators -/

/-- Inductive syntax of formal frame expressions over generators `G : Type u` built using `⊤`, `⊥`,
binary `⊓`, binary `⊔`, and `Type w`-indexed `⨆`. -/
inductive FrameTerm (G : Type u) : Type (max u (w + 1)) where
  /-- Generator variable. -/
  | var : G → FrameTerm G
  /-- Formal top element. -/
  | top : FrameTerm G
  /-- Formal bottom element. -/
  | bot : FrameTerm G
  /-- Formal binary meet. -/
  | inf : FrameTerm G → FrameTerm G → FrameTerm G
  /-- Formal binary join. -/
  | sup : FrameTerm G → FrameTerm G → FrameTerm G
  /-- Formal indexed join. -/
  | iSup : {ι : Type w} → (ι → FrameTerm G) → FrameTerm G

namespace FrameTerm

/-- Evaluate an `Order.FrameTerm G` in any frame `M` along an assignment `f : G → M`. -/
def eval {G : Type u} {M : Type v} [Order.Frame M] (f : G → M) : FrameTerm.{u, w} G → M
  | var g => f g
  | top => ⊤
  | bot => ⊥
  | inf a b => eval f a ⊓ eval f b
  | sup a b => eval f a ⊔ eval f b
  | iSup φ => ⨆ i, eval f (φ i)

@[simp] lemma eval_var {G : Type u} {M : Type v} [Order.Frame M] (f : G → M) (g : G) :
    eval f (var g : FrameTerm.{u, w} G) = f g := rfl

@[simp] lemma eval_top {G : Type u} {M : Type v} [Order.Frame M] (f : G → M) :
    eval f (top : FrameTerm.{u, w} G) = ⊤ := rfl

@[simp] lemma eval_bot {G : Type u} {M : Type v} [Order.Frame M] (f : G → M) :
    eval f (bot : FrameTerm.{u, w} G) = ⊥ := rfl

@[simp] lemma eval_inf {G : Type u} {M : Type v} [Order.Frame M] (f : G → M)
    (a b : FrameTerm.{u, w} G) : eval f (inf a b) = eval f a ⊓ eval f b := rfl

@[simp] lemma eval_sup {G : Type u} {M : Type v} [Order.Frame M] (f : G → M)
    (a b : FrameTerm.{u, w} G) : eval f (sup a b) = eval f a ⊔ eval f b := rfl

@[simp] lemma eval_iSup {G : Type u} {M : Type v} [Order.Frame M] (f : G → M)
    {ι : Type w} (φ : ι → FrameTerm.{u, w} G) :
    eval f (iSup φ) = ⨆ i, eval f (φ i) := rfl

/-- Canonical interpretation of a frame expression inside `Order.FreeGenFrame G`. -/
def toFreeFrame {G : Type u} : FrameTerm.{u, w} G → FreeGenFrame G :=
  eval FreeGenFrame.of

/-- Unfolding equation for `Order.FrameTerm.toFreeFrame`. -/
theorem toFreeFrame_def {G : Type u} :
    (toFreeFrame : FrameTerm.{u, w} G → FreeGenFrame G) = eval FreeGenFrame.of := rfl

@[simp] lemma toFreeFrame_var {G : Type u} (g : G) :
    (var g : FrameTerm.{u, w} G).toFreeFrame = FreeGenFrame.of g := rfl

@[simp] lemma toFreeFrame_top {G : Type u} :
    (top : FrameTerm.{u, w} G).toFreeFrame = ⊤ := rfl

@[simp] lemma toFreeFrame_bot {G : Type u} :
    (bot : FrameTerm.{u, w} G).toFreeFrame = ⊥ := rfl

@[simp] lemma toFreeFrame_inf {G : Type u} (a b : FrameTerm.{u, w} G) :
    (inf a b).toFreeFrame = a.toFreeFrame ⊓ b.toFreeFrame := rfl

@[simp] lemma toFreeFrame_sup {G : Type u} (a b : FrameTerm.{u, w} G) :
    (sup a b).toFreeFrame = a.toFreeFrame ⊔ b.toFreeFrame := rfl

@[simp] lemma toFreeFrame_iSup {G : Type u} {ι : Type w} (φ : ι → FrameTerm.{u, w} G) :
    (iSup φ).toFreeFrame = ⨆ i, (φ i).toFreeFrame := rfl

/-- Evaluating a frame expression along `f : G → M` factors through `Order.FreeGenFrame.lift f`. -/
@[simp] theorem lift_toFreeFrame {G : Type u} {M : Type v} [Order.Frame M]
    (f : G → M) (e : FrameTerm.{u, w} G) :
    FreeGenFrame.lift f e.toFreeFrame = eval f e := by
  induction e with
  | var g => simp
  | top => simp
  | bot => simp
  | inf a b iha ihb => simp [iha, ihb]
  | sup a b iha ihb => simp [iha, ihb]
  | iSup φ ih => simp [ih]

end FrameTerm

/-! ### Frames presented by generators and relations -/

section Presented

variable {G : Type u}

/-- The frame congruence on `Order.FreeGenFrame G` generated by a relation `R`. -/
def FreeGenFrame.relCongr (R : Set (FreeGenFrame G × FreeGenFrame G)) :
    SCongruence SelectionFunction.all (FreeGenFrame G) :=
  SCongruence.closure R

/-- The frame presented by generators `G` and relations
`R : Set (FreeGenFrame G × FreeGenFrame G)`. -/
def GenPresentedFrame (G : Type u) (R : Set (FreeGenFrame G × FreeGenFrame G)) : Type u :=
  (FreeGenFrame.relCongr R).Quotient

namespace GenPresentedFrame

/-- Full frame structure on `Order.GenPresentedFrame G R`. -/
noncomputable instance instOrderFrame (R : Set (FreeGenFrame G × FreeGenFrame G)) :
    Order.Frame (GenPresentedFrame G R) :=
  let _ : DistribLattice (GenPresentedFrame G R) :=
    SCongruence.instDistribLatticeQuotient (FreeGenFrame.relCongr R)
  let _ : BoundedOrder (GenPresentedFrame G R) :=
    SCongruence.instBoundedOrderQuotient (FreeGenFrame.relCongr R)
  let _ : PartialFrame SelectionFunction.all (GenPresentedFrame G R) :=
    SCongruence.instPartialFrameQuotient (FreeGenFrame.relCongr R)
  PartialFrame.toFrameOfAll

/-- Canonical quotient frame homomorphism `Order.FreeGenFrame G → Order.GenPresentedFrame G R`. -/
noncomputable def mkHom (R : Set (FreeGenFrame G × FreeGenFrame G)) :
    FrameHom (FreeGenFrame G) (GenPresentedFrame G R) where
  toFun := SCongruence.mkHom (FreeGenFrame.relCongr R)
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' B := by
    let _ : DistribLattice (GenPresentedFrame G R) :=
      SCongruence.instDistribLatticeQuotient (FreeGenFrame.relCongr R)
    let _ : BoundedOrder (GenPresentedFrame G R) :=
      SCongruence.instBoundedOrderQuotient (FreeGenFrame.relCongr R)
    let _ : PartialFrame SelectionFunction.all (GenPresentedFrame G R) :=
      SCongruence.instPartialFrameQuotient (FreeGenFrame.relCongr R)
    have h1 := (SCongruence.mkHom (FreeGenFrame.relCongr R)).map_sJoin
      (SelectionFunction.mem_all_selected B)
    rw [PartialFrame.sJoin_eq_sSup] at h1
    exact h1

/-- Generator embedding `G → Order.GenPresentedFrame G R`. -/
noncomputable def of (R : Set (FreeGenFrame G × FreeGenFrame G)) (g : G) : GenPresentedFrame G R :=
  mkHom R (FreeGenFrame.of g)

/-- Unfolding equation for `Order.GenPresentedFrame.of`. -/
theorem of_def (R : Set (FreeGenFrame G × FreeGenFrame G)) (g : G) :
    of R g = mkHom R (FreeGenFrame.of g) := rfl

@[simp] lemma mkHom_of (R : Set (FreeGenFrame G × FreeGenFrame G)) (g : G) :
    mkHom R (FreeGenFrame.of g) = of R g := rfl

/-- `Order.GenPresentedFrame.mkHom R` equates every pair in `R`. -/
theorem mkHom_eq_of_mem {R : Set (FreeGenFrame G × FreeGenFrame G)}
    {p : FreeGenFrame G × FreeGenFrame G} (hp : p ∈ R) :
    mkHom R p.1 = mkHom R p.2 := by
  change (FreeGenFrame.relCongr R).mkQuotient p.1 = (FreeGenFrame.relCongr R).mkQuotient p.2
  rw [SCongruence.mkQuotient_eq_iff]
  exact SCongruence.subset_closure R hp

/-- Helper relation pair encoding an inequality `x ≤ y` as `x ⊔ y = y`. -/
def relOfLE (x y : FreeGenFrame G) : FreeGenFrame G × FreeGenFrame G := (x ⊔ y, y)

@[simp] lemma relOfLE_eq_iff {M : Type v} [Order.Frame M] (h : FrameHom (FreeGenFrame G) M)
    (x y : FreeGenFrame G) : h (relOfLE x y).1 = h (relOfLE x y).2 ↔ h x ≤ h y := by
  change h (x ⊔ y) = h y ↔ h x ≤ h y
  rw [map_sup, sup_eq_right]

/-- Every relation `relOfLE x y ∈ R` yields `mkHom R x ≤ mkHom R y` in `GenPresentedFrame G R`. -/
theorem mkHom_le_of_relOfLE {R : Set (FreeGenFrame G × FreeGenFrame G)} {x y : FreeGenFrame G}
    (h : relOfLE x y ∈ R) : mkHom R x ≤ mkHom R y :=
  (relOfLE_eq_iff (mkHom R) x y).mp (mkHom_eq_of_mem h)

/-- Surjectivity of `Order.GenPresentedFrame.mkHom R`. -/
theorem mkHom_surjective (R : Set (FreeGenFrame G × FreeGenFrame G)) :
    Function.Surjective (mkHom R) :=
  SCongruence.mkHom_surjective (FreeGenFrame.relCongr R)

/-- The generators `Order.GenPresentedFrame.of R` generate `Order.GenPresentedFrame G R` as a
subframe. -/
theorem subframe_closure_range_of (R : Set (FreeGenFrame G × FreeGenFrame G)) :
    Subframe.closure (Set.range (of R)) = ⊤ := by
  have himg : (mkHom R) '' Set.range (FreeGenFrame.of (G := G)) = Set.range (of R) := by
    ext z
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, mkHom_of]
  rw [← himg, ← Subframe.map_closure, FreeGenFrame.subframe_closure_range_of, Subframe.eq_top_iff]
  intro q
  obtain ⟨x, rfl⟩ := mkHom_surjective R q
  exact ⟨x, Subframe.mem_top x, rfl⟩

/-- Universal property of `Order.GenPresentedFrame G R` into any frame `M`
(in any universe `Type v`): if `f : G → M` respects all relations in `R`, it extends uniquely to
a frame homomorphism `Order.GenPresentedFrame G R → M`. -/
noncomputable def lift (R : Set (FreeGenFrame G × FreeGenFrame G)) {M : Type v} [Order.Frame M]
    (f : G → M) (hf : ∀ p ∈ R, FreeGenFrame.lift f p.1 = FreeGenFrame.lift f p.2) :
    FrameHom (GenPresentedFrame G R) M :=
  let hker : SCongruence SelectionFunction.all (FreeGenFrame G) :=
    { carrier := {p : FreeGenFrame G × FreeGenFrame G | FreeGenFrame.lift f p.1 =
      FreeGenFrame.lift f p.2}
      refl' := fun _ ↦ rfl
      symm' := Eq.symm
      trans' := Eq.trans
      inf' := fun h₁ h₂ ↦ by
        change FreeGenFrame.lift f (_ ⊓ _) = FreeGenFrame.lift f (_ ⊓ _)
        rw [map_inf, map_inf, h₁, h₂]
      sJoin' := fun {A} hA _ _ ↦ by
        change FreeGenFrame.lift f (PartialFrame.sJoin (Prod.fst '' A)) =
          FreeGenFrame.lift f (PartialFrame.sJoin (Prod.snd '' A))
        rw [PartialFrame.sJoin_eq_sSup, PartialFrame.sJoin_eq_sSup, map_sSup, map_sSup]
        congr 1; ext z
        exact ⟨by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.2, ⟨p, hp, rfl⟩, (hA hp).symm⟩,
          by rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p.1, ⟨p, hp, rfl⟩, hA hp⟩⟩ }
  let θ := FreeGenFrame.relCongr R
  let hθ : θ ≤ hker := SCongruence.closure_min hf
  let g : GenPresentedFrame G R → M :=
    _root_.Quotient.lift (FreeGenFrame.lift f) fun _ _ h ↦ hθ (SCongruence.mem_toSetoid.mp h)
  { toFun := g
    map_inf' := SCongruence.Quotient.ind fun a ↦ SCongruence.Quotient.ind fun b ↦
      map_inf (FreeGenFrame.lift f) a b
    map_top' := map_top (FreeGenFrame.lift f)
    map_sSup' := fun B ↦ by
      have hpre : mkHom R '' (mkHom R ⁻¹' B) = B :=
        Set.image_preimage_eq B (mkHom_surjective R)
      have hsup : sSup B = mkHom R (sSup (mkHom R ⁻¹' B)) := by
        conv_lhs => rw [← hpre, ← map_sSup (mkHom R)]
      rw [hsup]
      have hgmk : ∀ x : FreeGenFrame G, g (mkHom R x) = FreeGenFrame.lift f x := fun _ ↦ rfl
      have himg : (FreeGenFrame.lift f) '' (mkHom R ⁻¹' B) = g '' B := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩
          exact ⟨mkHom R x, hx, (hgmk x).symm⟩
        · rintro ⟨q, hq, rfl⟩
          obtain ⟨x, rfl⟩ := mkHom_surjective R q
          exact ⟨x, hq, hgmk x⟩
      rw [hgmk, map_sSup, himg] }

/-- Unfolding equation for `Order.GenPresentedFrame.lift`. -/
theorem lift_def (R : Set (FreeGenFrame G × FreeGenFrame G)) {M : Type v} [Order.Frame M]
    (f : G → M) (hf : ∀ p ∈ R, FreeGenFrame.lift f p.1 =
      FreeGenFrame.lift f p.2) (x : FreeGenFrame G) :
    lift R f hf (mkHom R x) = FreeGenFrame.lift f x := rfl

@[simp] lemma lift_mkHom (R : Set (FreeGenFrame G × FreeGenFrame G)) {M : Type v} [Order.Frame M]
    (f : G → M) (hf : ∀ p ∈ R, FreeGenFrame.lift f p.1 =
      FreeGenFrame.lift f p.2) (x : FreeGenFrame G) :
    lift R f hf (mkHom R x) = FreeGenFrame.lift f x := rfl

@[simp] theorem lift_of (R : Set (FreeGenFrame G × FreeGenFrame G)) {M : Type v} [Order.Frame M]
    (f : G → M) (hf : ∀ p ∈ R, FreeGenFrame.lift f p.1 = FreeGenFrame.lift f p.2) (g : G) :
    lift R f hf (of R g) = f g :=
  FreeGenFrame.lift_of f g

/-- Uniqueness in the universal property of `Order.GenPresentedFrame G R`. -/
theorem lift_unique (R : Set (FreeGenFrame G × FreeGenFrame G)) {M : Type v} [Order.Frame M]
    (f : G → M) (hf : ∀ p ∈ R, FreeGenFrame.lift f p.1 = FreeGenFrame.lift f p.2)
    (h : FrameHom (GenPresentedFrame G R) M) (hh : ∀ g, h (of R g) = f g) :
    h = lift R f hf := by
  have hcomp : h.comp (mkHom R) = FreeGenFrame.lift f :=
    FreeGenFrame.frameHom_ext fun g ↦ by simp [hh g]
  ext q
  obtain ⟨x, rfl⟩ := mkHom_surjective R q
  exact DFunLike.congr_fun hcomp x

/-- Extensionality for frame homomorphisms out of `Order.GenPresentedFrame G R` on generators. -/
theorem frameHom_ext {R : Set (FreeGenFrame G × FreeGenFrame G)} {M : Type v} [Order.Frame M]
    {h₁ h₂ : FrameHom (GenPresentedFrame G R) M} (h : ∀ g, h₁ (of R g) = h₂ (of R g)) :
    h₁ = h₂ := by
  have hrel : ∀ p ∈ R, FreeGenFrame.lift (fun g ↦ h₁ (of R g)) p.1 =
      FreeGenFrame.lift (fun g ↦ h₁ (of R g)) p.2 := fun p hp ↦ by
    have hcomp : h₁.comp (mkHom R) = FreeGenFrame.lift (fun g ↦ h₁ (of R g)) :=
      FreeGenFrame.frameHom_ext fun _ ↦ by simp
    rw [← hcomp]; exact congrArg h₁ (mkHom_eq_of_mem hp)
  rw [lift_unique R (fun g ↦ h₁ (of R g)) hrel h₁ fun _ ↦ rfl,
    lift_unique R (fun g ↦ h₁ (of R g)) hrel h₂ fun g ↦ (h g).symm]

/-- Relation set in `Order.FreeGenFrame G` induced by formal expression relations. -/
def relOfExpr (R : Set (FrameTerm.{u, w} G × FrameTerm.{u, w} G)) :
    Set (FreeGenFrame G × FreeGenFrame G) :=
  Prod.map FrameTerm.toFreeFrame FrameTerm.toFreeFrame '' R

lemma forall_mem_relOfExpr_iff (R : Set (FrameTerm.{u, w} G × FrameTerm.{u, w} G))
    {M : Type v} [Order.Frame M] (f : G → M) :
    (∀ q ∈ relOfExpr R, FreeGenFrame.lift f q.1 = FreeGenFrame.lift f q.2) ↔
      ∀ p ∈ R, FrameTerm.eval f p.1 = FrameTerm.eval f p.2 := by
  constructor
  · intro h p hp
    have := h _ ⟨p, hp, rfl⟩
    simpa [FrameTerm.lift_toFreeFrame] using this
  · rintro h _ ⟨p, hp, rfl⟩
    simpa [FrameTerm.lift_toFreeFrame] using h p hp

/-- Abstract specification of when `(F, f)` is presented by `(G, R)`: (i) `Set.range f` generates
`F`, (ii) `f` respects `R`, and (iii) every `f' : G → F'` respecting `R` factors through `f` via a
frame homomorphism `F → F'`. -/
structure IsPresentation (G : Type u) (R : Set (FreeGenFrame G × FreeGenFrame G))
    (F : Type v) [Order.Frame F] (f : G → F) : Prop where
  /-- Generators `Set.range f` generate `F` as a subframe. -/
  generates : Subframe.closure (Set.range f) = ⊤
  /-- Assignment `f` satisfies all relations in `R`. -/
  respects : ∀ p ∈ R, FreeGenFrame.lift f p.1 = FreeGenFrame.lift f p.2
  /-- Universal property for frame homomorphisms out of `F`. -/
  universal : ∀ {F' : Type v} [Order.Frame F'] (f' : G → F'),
    (∀ p ∈ R, FreeGenFrame.lift f' p.1 = FreeGenFrame.lift f' p.2) →
    ∃ h : FrameHom F F', ∀ g, h (f g) = f' g

/-- `Order.GenPresentedFrame G R` together with `Order.GenPresentedFrame.of R` is a presentation of
`(G, R)`. -/
theorem isPresentation (R : Set (FreeGenFrame G × FreeGenFrame G)) :
    IsPresentation G R (GenPresentedFrame G R) (of R) where
  generates := subframe_closure_range_of R
  respects _ hp := by
    have hcomp : (mkHom R : FrameHom (FreeGenFrame G) (GenPresentedFrame G R)) =
        FreeGenFrame.lift (of R) := FreeGenFrame.frameHom_ext fun _ ↦ by simp
    rw [← hcomp]
    exact mkHom_eq_of_mem hp
  universal f' hf' := ⟨lift R f' hf', lift_of R f' hf'⟩

/-- Uniqueness of presentations up to order/frame isomorphism: any presentation `(F, f)` of
`(G, R)` is order-isomorphic to any other presentation `(F', f')` of `(G, R)` in the same
universe. -/
noncomputable def isoOfIsPresentation {R : Set (FreeGenFrame G × FreeGenFrame G)}
    {F F' : Type v} [Order.Frame F] [Order.Frame F'] {f : G → F} {f' : G → F'}
    (hF : IsPresentation G R F f) (hF' : IsPresentation G R F' f') : F ≃o F' :=
  have eq_of_gen : ∀ {A : Type v} [Order.Frame A] {S : Set A},
      Subframe.closure S = ⊤ → ∀ {B : Type v} [Order.Frame B] (u₁ u₂ : FrameHom A B),
      (∀ x ∈ S, u₁ x = u₂ x) → u₁ = u₂ := by
    intro A _ S hgen B _ u₁ u₂ hS
    ext x
    have hx : x ∈ Subframe.closure S := hgen ▸ Subframe.mem_top x
    induction hx using Subframe.closure_induction with
    | mem y hy => exact hS y hy
    | top => simp
    | inf x y _ _ ihx ihy => simp [ihx, ihy]
    | sSup_mem U _ ihU =>
      rw [map_sSup, map_sSup]
      congr 1; ext z
      exact ⟨by rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (ihU u hu).symm⟩,
        by rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, ihU u hu⟩⟩
  let h : FrameHom F F' := (hF.universal f' hF'.respects).choose
  let hh : ∀ g, h (f g) = f' g := (hF.universal f' hF'.respects).choose_spec
  let k : FrameHom F' F := (hF'.universal f hF.respects).choose
  let hk : ∀ g, k (f' g) = f g := (hF'.universal f hF.respects).choose_spec
  have hkh : k.comp h = FrameHom.id F := eq_of_gen hF.generates _ _
    (by rintro _ ⟨g, rfl⟩; simp [hh g, hk g])
  have hhk : h.comp k = FrameHom.id F' := eq_of_gen hF'.generates _ _
    (by rintro _ ⟨g, rfl⟩; simp [hh g, hk g])
  { toFun := h
    invFun := k
    left_inv := DFunLike.congr_fun hkh
    right_inv := DFunLike.congr_fun hhk
    map_rel_iff' {a b} :=
      ⟨fun hab ↦ calc
        a = k (h a) := (DFunLike.congr_fun hkh a).symm
        _ ≤ k (h b) := OrderHomClass.mono k hab
        _ = b := DFunLike.congr_fun hkh b,
       fun hab ↦ OrderHomClass.mono h hab⟩ }

/-- `[Nontrivial]` witness: presenting `Fin 3` by one generator `Unit.unit` with empty relations
yields a nontrivial presented frame isomorphic to `Fin 3`. -/
noncomputable def unitPresentationEquivFinThree :
    GenPresentedFrame Unit (∅ : Set (FreeGenFrame Unit × FreeGenFrame Unit)) ≃o Fin 3 :=
  let f : Unit → Fin 3 := fun _ ↦ 1
  have hf : ∀ p ∈ (∅ : Set (FreeGenFrame Unit × FreeGenFrame Unit)),
      FreeGenFrame.lift f p.1 = FreeGenFrame.lift f p.2 := fun _ h ↦ h.elim
  have hpres : IsPresentation Unit (∅ : Set (FreeGenFrame Unit × FreeGenFrame Unit)) (Fin 3) f :=
    { generates := by
        rw [Subframe.eq_top_iff]
        intro x
        fin_cases x
        · exact Subframe.bot_mem _
        · exact Subframe.mem_closure_of_mem ⟨Unit.unit, rfl⟩
        · exact Subframe.top_mem _
      respects := hf
      universal := fun {F'} _ f' _ ↦
        ⟨{ toFun := fun x ↦ if x = 0 then ⊥ else if x = 1 then f' () else ⊤
           map_inf' := fun a b ↦ by fin_cases a <;> fin_cases b <;> simp
           map_top' := by
             have h0 : (⊤ : Fin 3) ≠ 0 := by decide
             have h1 : (⊤ : Fin 3) ≠ 1 := by decide
             simp [h0, h1]
           map_sSup' := fun S ↦ by
             classical
             by_cases h2 : (2 : Fin 3) ∈ S
             · have hs : sSup S = 2 := eq_top_iff.mpr (le_sSup h2)
               have h02 : (2 : Fin 3) ≠ 0 := by decide
               have h12 : (2 : Fin 3) ≠ 1 := by decide
               rw [hs]
               simp only [h02, ↓reduceIte, h12]
               refine le_antisymm ?_ le_top
               exact le_sSup ⟨2, h2, by simp [h02, h12]⟩
             · by_cases h1 : (1 : Fin 3) ∈ S
               · have hle : sSup S ≤ 1 := sSup_le fun u hu ↦ by
                   fin_cases u
                   · exact bot_le
                   · exact le_rfl
                   · exact absurd hu h2
                 have hs : sSup S = 1 := le_antisymm hle (le_sSup h1)
                 have h01 : (1 : Fin 3) ≠ 0 := by decide
                 rw [hs]
                 simp only [h01, ↓reduceIte]
                 refine le_antisymm (le_sSup ⟨1, h1, by simp [h01]⟩) (sSup_le ?_)
                 rintro _ ⟨u, hu, rfl⟩
                 fin_cases u
                 · simp
                 · simp [h01]
                 · exact absurd hu h2
               · have hle : sSup S ≤ 0 := sSup_le fun u hu ↦ by
                   fin_cases u
                   · exact le_rfl
                   · exact absurd hu h1
                   · exact absurd hu h2
                 have hs : sSup S = 0 := le_bot_iff.mp hle
                 rw [hs]
                 simp only [↓reduceIte]
                 refine le_antisymm bot_le (sSup_le ?_)
                 rintro _ ⟨u, hu, rfl⟩
                 fin_cases u
                 · simp
                 · exact absurd hu h1
                 · exact absurd hu h2 },
         fun u ↦ by rcases u with ⟨⟩; simp [f]⟩ }
  isoOfIsPresentation (isPresentation ∅) hpres

end GenPresentedFrame

end Presented

end Order
