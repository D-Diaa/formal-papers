module

public import PaperLib.Topology.DomainTopology.DirectedDetermined
public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Dynamics.FixedPoints.Defs
public import Mathlib.Order.ScottContinuity.Complete
import Mathlib.Tactic.Basic

/-!
# Preframes, Scott-Continuous Morphisms, and Preframe Homomorphisms

This module develops API for bundled Scott-continuous morphisms (`Order.ScottContinuousHom`),
preframes (`Order.IsPreframe`), bundled preframe homomorphisms (`Order.PreframeHom`), fixed-point
sub-preframes and retractions along idempotent preframe endomorphisms, and the domain-authentic
`[Nontrivial]` negative witness `Order.NonPreframeDcpo` separating directed-complete
meet-semilattices with top from preframes.

## Main declarations

- `Order.ScottContinuousHom.instOrderHomClass`, `Order.ScottContinuousHom.mk'`,
  `Order.ScottContinuousHom.const`, `Order.ScottContinuousHom.instPartialOrder`,
  `Order.ScottContinuousHom.instOrderTop`, `Order.ScottContinuousHom.map_directedSup`,
  `sSupHom.toScottContinuousHom`, `FrameHom.toScottContinuousHom`,
  `OrderIso.toScottContinuousHom`: algebraic and order-theoretic API for `Order.ScottContinuousHom`.
- `Order.IsPreframe`: `Prop`-valued mixin on a directed-complete meet-semilattice with top `P`
  asserting joint Scott-continuity of binary meet (`Order.isPreframe_iff`,
  `Order.inf_directedSup_eq`, `Order.directedSup_inf_eq`, `Order.instIsPreframeOfFrame`,
  `Order.instIsPreframePUnit`, `Order.instIsPreframeProd`, `Order.IsPreframe.of_orderIso`).
- `Order.PreframeHom`: bundled Scott-continuous `InfTopHom` morphisms (`FunLike`, `InfTopHomClass`,
  `OrderHomClass`, `@[ext]`, `Order.PreframeHom.mk'`, `Order.PreframeHom.toScottContinuousHom`,
  `Order.PreframeHom.id`, `Order.PreframeHom.comp`, `PartialOrder`, `OrderTop`, `SemilatticeInf`,
  `Order.PreframeHom.map_directedSup`, `Order.PreframeHom.map_finset_inf`,
  `FrameHom.toPreframeHom`, `OrderIso.toPreframeHom`).
- `Order.PreframeHom.instSemilatticeInfFixedPoints`, `Order.PreframeHom.instOrderTopFixedPoints`,
  `Order.PreframeHom.instIsDirectedCompleteFixedPoints`,
  `Order.PreframeHom.instIsPreframeFixedPoints`, `Order.PreframeHom.fixedPointsSubtype`,
  `Order.PreframeHom.fixedPointsRetract`: fixed-point sub-preframe on `Function.fixedPoints p` and
  retraction for idempotent `p : Order.PreframeHom P P`.
- `Order.NonPreframeDcpo`, `Order.NonPreframeDcpo.not_isPreframe`: `[Nontrivial]` directed-complete
  meet-semilattice with top (`bot`, `side`, `chain n`, `top`) failing `Order.IsPreframe`.
-/

@[expose] public section

open Function Set

/-! ### Order and Lattice API for `Order.ScottContinuousHom` -/

namespace Order.ScottContinuousHom

section Preorder
variable {α β γ δ : Type*} [Preorder α] [Preorder β] [Preorder γ] [Preorder δ]

/-- `OrderHomClass` instance witnessing monotonicity of every `Order.ScottContinuousHom`. -/
instance instOrderHomClass : OrderHomClass (ScottContinuousHom α β) α β where
  map_rel f _ _ h := f.monotone h

@[simp] lemma toFun_eq_coe (f : ScottContinuousHom α β) : f.toFun = f := rfl

@[simp, grind =] lemma mk_apply (f : α → β) (hf : ScottContinuous f) (a : α) :
    (⟨f, hf⟩ : ScottContinuousHom α β) a = f a := rfl

/-- Alias constructor for `Order.ScottContinuousHom` from `f : α → β` and `ScottContinuous f`. -/
def mk' (f : α → β) (hf : ScottContinuous f) : ScottContinuousHom α β := ⟨f, hf⟩

/-- Unfolding equation for `Order.ScottContinuousHom.mk'`. -/
theorem mk'_def (f : α → β) (hf : ScottContinuous f) : mk' f hf = ⟨f, hf⟩ := rfl

@[simp] theorem coe_mk' (f : α → β) (hf : ScottContinuous f) : ⇑(mk' f hf) = f := rfl

@[simp, grind =] theorem mk'_apply (f : α → β) (hf : ScottContinuous f) (a : α) :
    mk' f hf a = f a := rfl

/-- `Order.ScottContinuousHom α α` is inhabited by `Order.ScottContinuousHom.id α`. -/
instance instInhabited : Inhabited (ScottContinuousHom α α) := ⟨ScottContinuousHom.id α⟩

@[simp, norm_cast] theorem coe_id : ⇑(ScottContinuousHom.id α) = _root_.id := rfl

/-- Unfolding equation for `Order.ScottContinuousHom.comp`. -/
theorem comp_def (g : ScottContinuousHom β γ) (f : ScottContinuousHom α β) :
    g.comp f = ⟨g ∘ f, f.scottContinuous.comp g.scottContinuous⟩ := rfl

@[simp] theorem coe_comp (g : ScottContinuousHom β γ) (f : ScottContinuousHom α β) :
    ⇑(g.comp f) = g ∘ f := rfl

@[simp] theorem comp_assoc (h : ScottContinuousHom γ δ) (g : ScottContinuousHom β γ)
    (f : ScottContinuousHom α β) : (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] theorem comp_id (f : ScottContinuousHom α β) :
    f.comp (ScottContinuousHom.id α) = f := DFunLike.ext _ _ fun _ ↦ rfl

@[simp] theorem id_comp (f : ScottContinuousHom α β) :
    (ScottContinuousHom.id β).comp f = f := DFunLike.ext _ _ fun _ ↦ rfl

variable (α) in
/-- Constant map `x ↦ b` bundled as an `Order.ScottContinuousHom`. -/
def const (b : β) : ScottContinuousHom α β := ⟨Function.const α b, ScottContinuous.const b⟩

/-- Unfolding equation for `Order.ScottContinuousHom.const`. -/
theorem const_def (b : β) : const α b = ⟨Function.const α b, ScottContinuous.const b⟩ := rfl

@[simp] theorem coe_const (b : β) : ⇑(const α b) = Function.const α b := rfl

@[simp, grind =] theorem const_apply (b : β) (a : α) : const α b a = b := rfl

/-- An `Order.ScottContinuousHom` maps any least upper bound of a nonempty upward-directed set `D`
to a least upper bound of `f '' D`. -/
theorem isLUB_image (f : ScottContinuousHom α β) {D : Set α} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) {a : α} (ha : IsLUB D a) : IsLUB (f '' D) (f a) :=
  f.scottContinuous hne hdir ha

end Preorder

section PartialOrder
variable {α β : Type*} [Preorder α] [PartialOrder β]

/-- Pointwise partial order on `Order.ScottContinuousHom α β`. -/
instance instPartialOrder : PartialOrder (ScottContinuousHom α β) :=
  PartialOrder.lift _ DFunLike.coe_injective

@[simp, grind =] theorem le_def {f g : ScottContinuousHom α β} : f ≤ g ↔ ∀ a, f a ≤ g a := Iff.rfl

/-- Pointwise greatest `Order.ScottContinuousHom` when `β` has a top element. -/
instance instOrderTop [OrderTop β] : OrderTop (ScottContinuousHom α β) where
  top := const α ⊤
  le_top _ _ := le_top

@[simp] theorem coe_top [OrderTop β] : ⇑(⊤ : ScottContinuousHom α β) = ⊤ := rfl

@[simp, grind =] theorem top_apply [OrderTop β] (a : α) : (⊤ : ScottContinuousHom α β) a = ⊤ := rfl

/-- An `Order.ScottContinuousHom` into a directed-complete partial order commutes with
`Order.directedSup` on nonempty upward-directed subsets. -/
theorem map_directedSup [Order.IsDirectedComplete α] [Order.IsDirectedComplete β]
    (f : ScottContinuousHom α β) {D : Set α} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    f (Order.directedSup D hne hdir) =
      Order.directedSup (f '' D) (hne.image f)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ OrderHomClass.mono f h)) :=
  (f.isLUB_image hne hdir (Order.isLUB_directedSup hne hdir)).unique
    (Order.isLUB_directedSup (hne.image f)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ OrderHomClass.mono f h)))

end PartialOrder
end Order.ScottContinuousHom

/-! ### Canonical conversions to `Order.ScottContinuousHom` -/

namespace sSupHom
variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- Every arbitrary-supremum homomorphism `sSupHom α β` between complete lattices is
Scott-continuous and therefore defines an `Order.ScottContinuousHom α β`. -/
def toScottContinuousHom (f : sSupHom α β) : Order.ScottContinuousHom α β :=
  ⟨f, ScottContinuous.of_map_sSup fun d _ _ ↦ map_sSup f d⟩

/-- Unfolding equation for `sSupHom.toScottContinuousHom`. -/
theorem toScottContinuousHom_def (f : sSupHom α β) :
    f.toScottContinuousHom = ⟨f, ScottContinuous.of_map_sSup fun d _ _ ↦ map_sSup f d⟩ := rfl

@[simp] theorem coe_toScottContinuousHom (f : sSupHom α β) : ⇑f.toScottContinuousHom = f := rfl

@[simp, grind =] theorem toScottContinuousHom_apply (f : sSupHom α β) (a : α) :
    f.toScottContinuousHom a = f a := rfl

end sSupHom

namespace FrameHom
variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- Every `FrameHom α β` between complete lattices forgets to an `Order.ScottContinuousHom α β`. -/
def toScottContinuousHom (f : FrameHom α β) : Order.ScottContinuousHom α β :=
  (f : sSupHom α β).toScottContinuousHom

/-- Unfolding equation for `FrameHom.toScottContinuousHom`. -/
theorem toScottContinuousHom_def (f : FrameHom α β) :
    f.toScottContinuousHom = (f : sSupHom α β).toScottContinuousHom := rfl

@[simp] theorem coe_toScottContinuousHom (f : FrameHom α β) : ⇑f.toScottContinuousHom = f := rfl

@[simp, grind =] theorem toScottContinuousHom_apply (f : FrameHom α β) (a : α) :
    f.toScottContinuousHom a = f a := rfl

end FrameHom

namespace OrderIso
variable {α β γ : Type*} [Preorder α] [Preorder β] [Preorder γ]

/-- Every order isomorphism `α ≃o β` between preorders preserves all least upper bounds and hence
defines an `Order.ScottContinuousHom α β`. -/
def toScottContinuousHom (e : α ≃o β) : Order.ScottContinuousHom α β where
  toFun := e
  scottContinuous' _ _ _ _ ha := e.isLUB_image.mpr (by simpa only [e.symm_apply_apply] using ha)

/-- Unfolding equation for `OrderIso.toScottContinuousHom`. -/
theorem toScottContinuousHom_def (e : α ≃o β) : ⇑e.toScottContinuousHom = ⇑e := rfl

@[simp] theorem coe_toScottContinuousHom (e : α ≃o β) : ⇑e.toScottContinuousHom = e := rfl

@[simp, grind =] theorem toScottContinuousHom_apply (e : α ≃o β) (a : α) :
    e.toScottContinuousHom a = e a := rfl

@[simp] theorem toScottContinuousHom_refl :
    (OrderIso.refl α).toScottContinuousHom = Order.ScottContinuousHom.id α := rfl

@[simp] theorem toScottContinuousHom_trans (e₁ : α ≃o β) (e₂ : β ≃o γ) :
    (e₁.trans e₂).toScottContinuousHom =
      e₂.toScottContinuousHom.comp e₁.toScottContinuousHom := rfl

@[simp] theorem symm_toScottContinuousHom_comp (e : α ≃o β) :
    e.symm.toScottContinuousHom.comp e.toScottContinuousHom =
      Order.ScottContinuousHom.id α := by ext a; simp

@[simp] theorem toScottContinuousHom_comp_symm (e : α ≃o β) :
    e.toScottContinuousHom.comp e.symm.toScottContinuousHom =
      Order.ScottContinuousHom.id β := by ext b; simp

end OrderIso

/-! ### Preframes (`Order.IsPreframe`) -/

namespace Order

/-- A *preframe* is a directed-complete meet-semilattice with top `P` in which binary meet
`(p.1 ⊓ p.2)` is jointly Scott-continuous on `P × P` (equivalently, binary meet distributes over
directed joins in each variable). -/
class IsPreframe (P : Type*) [SemilatticeInf P] [OrderTop P] [IsDirectedComplete P] : Prop where
  /-- Joint Scott-continuity of binary meet on `P × P`. -/
  scottContinuous_inf : ScottContinuous (fun p : P × P ↦ p.1 ⊓ p.2)

section Characterization
variable {P : Type*} [SemilatticeInf P] [OrderTop P] [IsDirectedComplete P]

/-- Left-fixed binary meet `d ↦ b ⊓ d` is Scott-continuous in any preframe. -/
theorem scottContinuous_inf_left [IsPreframe P] (b : P) : ScottContinuous (fun d : P ↦ b ⊓ d) :=
  ((ScottContinuous.const b).prodMk ScottContinuous.id).comp IsPreframe.scottContinuous_inf

/-- Right-fixed binary meet `d ↦ d ⊓ b` is Scott-continuous in any preframe. -/
theorem scottContinuous_inf_right [IsPreframe P] (b : P) : ScottContinuous (fun d : P ↦ d ⊓ b) :=
  (ScottContinuous.id.prodMk (ScottContinuous.const b)).comp IsPreframe.scottContinuous_inf

/-- Single-variable characterization of preframes: a directed-complete meet-semilattice with top
`P` is a preframe if and only if `d ↦ b ⊓ d` preserves least upper bounds of nonempty
upward-directed subsets for every `b : P`. -/
@[simp, grind =]
theorem isPreframe_iff :
    IsPreframe P ↔
      ∀ (b : P) ⦃D : Set P⦄, D.Nonempty → DirectedOn (· ≤ ·) D →
        ∀ ⦃a : P⦄, IsLUB D a → IsLUB ((fun d ↦ b ⊓ d) '' D) (b ⊓ a) := by
  refine ⟨fun _ b ↦ scottContinuous_inf_left b, fun h ↦ ⟨ScottContinuous.fromProd h fun b ↦ ?_⟩⟩
  intro D hne hdir a ha
  have hcomm : (fun d : P ↦ d ⊓ b) = fun d : P ↦ b ⊓ d := funext fun d ↦ inf_comm d b
  rw [hcomm]; exact h b hne hdir ha

/-- In a preframe, binary meet on the left distributes over `Order.directedSup`. -/
theorem inf_directedSup_eq [IsPreframe P] (b : P) {D : Set P} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) :
    b ⊓ directedSup D hne hdir =
      directedSup ((fun d ↦ b ⊓ d) '' D) (hne.image _)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ inf_le_inf_left b h)) :=
  (scottContinuous_inf_left b hne hdir (isLUB_directedSup hne hdir)).unique
    (isLUB_directedSup (hne.image _)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ inf_le_inf_left b h)))

/-- In a preframe, binary meet on the right distributes over `Order.directedSup`. -/
theorem directedSup_inf_eq [IsPreframe P] (b : P) {D : Set P} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) :
    directedSup D hne hdir ⊓ b =
      directedSup ((fun d ↦ d ⊓ b) '' D) (hne.image _)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ inf_le_inf_right b h)) :=
  (scottContinuous_inf_right b hne hdir (isLUB_directedSup hne hdir)).unique
    (isLUB_directedSup (hne.image _)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ inf_le_inf_right b h)))

end Characterization

section Permanence

/-- Every frame is a preframe. -/
instance instIsPreframeOfFrame {L : Type*} [Frame L] : IsPreframe L :=
  isPreframe_iff.mpr fun b D _ _ a ha ↦ by
    rw [isLUB_iff_sSup_eq] at ha ⊢; rw [← ha, inf_sSup_eq, sSup_image]

/-- `PUnit` is a preframe. -/
instance instIsPreframePUnit : IsPreframe PUnit := inferInstance

/-- A binary Cartesian product of preframes is a preframe. -/
instance instIsPreframeProd {P Q : Type*} [SemilatticeInf P] [OrderTop P] [IsDirectedComplete P]
    [IsPreframe P] [SemilatticeInf Q] [OrderTop Q] [IsDirectedComplete Q] [IsPreframe Q] :
    IsPreframe (P × Q) where
  scottContinuous_inf :=
    (((ScottContinuous.fst.comp ScottContinuous.fst).prodMk
        (ScottContinuous.snd.comp ScottContinuous.fst)).comp IsPreframe.scottContinuous_inf).prodMk
      (((ScottContinuous.fst.comp ScottContinuous.snd).prodMk
        (ScottContinuous.snd.comp ScottContinuous.snd)).comp IsPreframe.scottContinuous_inf)

/-- Transfer of `Order.IsPreframe` along an order isomorphism `P ≃o Q`. -/
theorem IsPreframe.of_orderIso {P Q : Type*} [SemilatticeInf P] [OrderTop P] [IsDirectedComplete P]
    [IsPreframe P] [SemilatticeInf Q] [OrderTop Q] [IsDirectedComplete Q] (e : P ≃o Q) :
    IsPreframe Q := by
  refine isPreframe_iff.mpr fun b D hne hdir a ha ↦ ?_
  have hpre_ne : (e.symm '' D).Nonempty := hne.image e.symm
  have hpre_dir : DirectedOn (· ≤ ·) (e.symm '' D) :=
    directedOn_image.mpr (hdir.mono fun _ _ h ↦ e.symm.monotone h)
  have hpre_lub : IsLUB (e.symm '' D) (e.symm a) :=
    e.symm.toScottContinuousHom.isLUB_image hne hdir ha
  have hinf_P := scottContinuous_inf_left (e.symm b) hpre_ne hpre_dir hpre_lub
  have hinf := e.toScottContinuousHom.isLUB_image (hpre_ne.image _)
    (directedOn_image.mpr (hpre_dir.mono fun _ _ h ↦ inf_le_inf_left (e.symm b) h)) hinf_P
  have himg : (e.toScottContinuousHom '' ((fun x ↦ e.symm b ⊓ x) '' (e.symm '' D))) =
      (fun d ↦ b ⊓ d) '' D := by
    ext y
    simp only [OrderIso.coe_toScottContinuousHom, mem_image, exists_exists_and_eq_and, map_inf,
      OrderIso.apply_symm_apply]
  have htop : e.toScottContinuousHom (e.symm b ⊓ e.symm a) = b ⊓ a := by
    simp only [OrderIso.toScottContinuousHom_apply, map_inf, OrderIso.apply_symm_apply]
  rwa [himg, htop] at hinf

/-- Order-isomorphism invariance of `Order.IsPreframe`. -/
theorem isPreframe_iff_of_orderIso {P Q : Type*} [SemilatticeInf P] [OrderTop P]
    [IsDirectedComplete P] [SemilatticeInf Q] [OrderTop Q] [IsDirectedComplete Q] (e : P ≃o Q) :
    IsPreframe P ↔ IsPreframe Q :=
  ⟨fun h ↦ @IsPreframe.of_orderIso P Q _ _ _ h _ _ _ e,
    fun h ↦ @IsPreframe.of_orderIso Q P _ _ _ h _ _ _ e.symm⟩

end Permanence

/-! ### Bundled Preframe Homomorphisms (`Order.PreframeHom`) -/

/-- Bundled preframe homomorphisms from `α` to `β`: maps between meet-semilattices with top that
preserve binary meets, preserve `⊤`, and are Scott-continuous. -/
structure PreframeHom (α β : Type*) [SemilatticeInf α] [OrderTop α] [SemilatticeInf β]
    [OrderTop β] extends InfTopHom α β where
  /-- A `PreframeHom` is Scott-continuous on directed subsets. -/
  scottContinuous' : ScottContinuous toFun

/-- The underlying `InfTopHom` of an `Order.PreframeHom`. -/
add_decl_doc PreframeHom.toInfTopHom

namespace PreframeHom

section Basic
variable {α β γ δ : Type*} [SemilatticeInf α] [OrderTop α] [SemilatticeInf β] [OrderTop β]
  [SemilatticeInf γ] [OrderTop γ] [SemilatticeInf δ] [OrderTop δ]

/-- `FunLike` instance coercing an `Order.PreframeHom α β` to a function `α → β`. -/
instance instFunLike : FunLike (PreframeHom α β) α β where
  coe f := f.toFun
  coe_injective f g h := by obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := f; obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := g; congr

/-- `InfTopHomClass` instance witnessing preservation of `⊓` and `⊤`. -/
instance instInfTopHomClass : InfTopHomClass (PreframeHom α β) α β where
  map_inf f := f.map_inf'
  map_top f := f.map_top'

/-- Explicit `OrderHomClass` instance for `Order.PreframeHom α β`. -/
instance instOrderHomClass : OrderHomClass (PreframeHom α β) α β := InfHomClass.toOrderHomClass

@[simp] lemma toFun_eq_coe (f : PreframeHom α β) : f.toFun = f := rfl

@[simp] lemma coe_toInfTopHom (f : PreframeHom α β) : ⇑f.toInfTopHom = f := rfl

@[simp, grind =] lemma toInfTopHom_apply (f : PreframeHom α β) (a : α) : f.toInfTopHom a = f a :=
  rfl

@[simp] lemma coe_mk (f : InfTopHom α β) (hf : ScottContinuous f) : ⇑(mk f hf) = f := rfl

@[simp, grind =] lemma mk_apply (f : InfTopHom α β) (hf : ScottContinuous f) (a : α) :
    mk f hf a = f a := rfl

/-- Two `Order.PreframeHom`s are equal if they agree pointwise. -/
@[ext] theorem ext {f g : PreframeHom α β} (h : ∀ a, f a = g a) : f = g := DFunLike.ext f g h

/-- Every bundled `Order.PreframeHom` is `ScottContinuous`. -/
theorem scottContinuous (f : PreframeHom α β) : ScottContinuous f := f.scottContinuous'

/-- Construct an `Order.PreframeHom` directly from `f : α → β` with binary-meet, top, and
Scott-continuity proofs. -/
def mk' (f : α → β) (h_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (h_top : f ⊤ = ⊤)
    (hf : ScottContinuous f) : PreframeHom α β := ⟨⟨⟨f, h_inf⟩, h_top⟩, hf⟩

/-- Unfolding equation for `Order.PreframeHom.mk'`. -/
theorem mk'_def (f : α → β) (h_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (h_top : f ⊤ = ⊤)
    (hf : ScottContinuous f) : mk' f h_inf h_top hf = ⟨⟨⟨f, h_inf⟩, h_top⟩, hf⟩ := rfl

@[simp] theorem coe_mk' (f : α → β) (h_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b) (h_top : f ⊤ = ⊤)
    (hf : ScottContinuous f) : ⇑(mk' f h_inf h_top hf) = f := rfl

@[simp, grind =] theorem mk'_apply (f : α → β) (h_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (h_top : f ⊤ = ⊤) (hf : ScottContinuous f) (a : α) : mk' f h_inf h_top hf a = f a := rfl

/-- Forget the finite-meet structure of an `Order.PreframeHom α β` to obtain an
`Order.ScottContinuousHom α β`. -/
def toScottContinuousHom (f : PreframeHom α β) : ScottContinuousHom α β :=
  ⟨f, f.scottContinuous⟩

/-- Unfolding equation for `Order.PreframeHom.toScottContinuousHom`. -/
theorem toScottContinuousHom_def (f : PreframeHom α β) :
    f.toScottContinuousHom = ⟨f, f.scottContinuous⟩ := rfl

@[simp] theorem coe_toScottContinuousHom (f : PreframeHom α β) :
    ⇑f.toScottContinuousHom = f := rfl

@[simp, grind =] theorem toScottContinuousHom_apply (f : PreframeHom α β) (a : α) :
    f.toScottContinuousHom a = f a := rfl

variable (α) in
/-- Identity morphism on `α` as an `Order.PreframeHom`. -/
protected def id : PreframeHom α α := ⟨InfTopHom.id α, ScottContinuous.id⟩

/-- `Order.PreframeHom α α` is inhabited by `Order.PreframeHom.id α`. -/
instance instInhabited : Inhabited (PreframeHom α α) := ⟨PreframeHom.id α⟩

@[simp, norm_cast] theorem coe_id : ⇑(PreframeHom.id α) = _root_.id := rfl

@[simp, grind =] theorem id_apply (a : α) : PreframeHom.id α a = a := rfl

@[simp] theorem id_toScottContinuousHom :
    (PreframeHom.id α).toScottContinuousHom = ScottContinuousHom.id α := rfl

/-- Composition of two `Order.PreframeHom`s as an `Order.PreframeHom`. -/
def comp (g : PreframeHom β γ) (f : PreframeHom α β) : PreframeHom α γ :=
  ⟨g.toInfTopHom.comp f.toInfTopHom, f.scottContinuous.comp g.scottContinuous⟩

/-- Unfolding equation for `Order.PreframeHom.comp`. -/
theorem comp_def (g : PreframeHom β γ) (f : PreframeHom α β) :
    g.comp f = ⟨g.toInfTopHom.comp f.toInfTopHom, f.scottContinuous.comp g.scottContinuous⟩ := rfl

@[simp] theorem coe_comp (g : PreframeHom β γ) (f : PreframeHom α β) : ⇑(g.comp f) = g ∘ f := rfl

@[simp, grind =] theorem comp_apply (g : PreframeHom β γ) (f : PreframeHom α β) (a : α) :
    g.comp f a = g (f a) := rfl

@[simp] theorem comp_toScottContinuousHom (g : PreframeHom β γ) (f : PreframeHom α β) :
    (g.comp f).toScottContinuousHom = g.toScottContinuousHom.comp f.toScottContinuousHom := rfl

@[simp] theorem comp_assoc (h : PreframeHom γ δ) (g : PreframeHom β γ) (f : PreframeHom α β) :
    (h.comp g).comp f = h.comp (g.comp f) := rfl

@[simp] theorem comp_id (f : PreframeHom α β) : f.comp (PreframeHom.id α) = f := ext fun _ ↦ rfl

@[simp] theorem id_comp (f : PreframeHom α β) : (PreframeHom.id β).comp f = f := ext fun _ ↦ rfl

/-- Pointwise partial order on `Order.PreframeHom α β`. -/
instance instPartialOrder : PartialOrder (PreframeHom α β) :=
  PartialOrder.lift _ DFunLike.coe_injective

@[simp, grind =] theorem le_def {f g : PreframeHom α β} : f ≤ g ↔ ∀ a, f a ≤ g a := Iff.rfl

/-- Pointwise greatest `Order.PreframeHom α β`, sending every element to `⊤`. -/
instance instOrderTop : OrderTop (PreframeHom α β) where
  top := { toInfTopHom := ⊤, scottContinuous' := ScottContinuous.const ⊤ }
  le_top _ _ := le_top

@[simp] theorem coe_top : ⇑(⊤ : PreframeHom α β) = ⊤ := rfl

@[simp, grind =] theorem top_apply (a : α) : (⊤ : PreframeHom α β) a = ⊤ := rfl

/-- When the codomain `β` is a preframe, `Order.PreframeHom α β` carries pointwise binary meets. -/
instance instSemilatticeInf [Order.IsDirectedComplete β] [Order.IsPreframe β] :
    SemilatticeInf (PreframeHom α β) where
  inf f g :=
    { toInfTopHom := f.toInfTopHom ⊓ g.toInfTopHom
      scottContinuous' :=
        (f.scottContinuous.prodMk g.scottContinuous).comp Order.IsPreframe.scottContinuous_inf }
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h₁ h₂ a := le_inf (h₁ a) (h₂ a)

@[simp] theorem coe_inf [Order.IsDirectedComplete β] [Order.IsPreframe β]
    (f g : PreframeHom α β) : ⇑(f ⊓ g) = ⇑f ⊓ ⇑g := rfl

@[simp, grind =] theorem inf_apply [Order.IsDirectedComplete β] [Order.IsPreframe β]
    (f g : PreframeHom α β) (a : α) : (f ⊓ g) a = f a ⊓ g a := rfl

/-- An `Order.PreframeHom` between directed-complete meet-semilattices with top commutes with
`Order.directedSup` on nonempty upward-directed subsets. -/
theorem map_directedSup [Order.IsDirectedComplete α] [Order.IsDirectedComplete β]
    (f : PreframeHom α β) {D : Set α} (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    f (Order.directedSup D hne hdir) =
      Order.directedSup (f '' D) (hne.image f)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ OrderHomClass.mono f h)) :=
  f.toScottContinuousHom.map_directedSup hne hdir

/-- Every `Order.PreframeHom` preserves finitary infima `Finset.inf`. -/
@[grind =]
theorem map_finset_inf {ι : Type*} (f : PreframeHom α β) (s : Finset ι) (g : ι → α) :
    f (s.inf g) = s.inf (fun i ↦ f (g i)) := by
  refine Finset.cons_induction_on s ?_ fun i t _ ih ↦ ?_
  · simp only [Finset.inf_empty, map_top]
  · simp only [Finset.inf_cons, map_inf, ih]

end Basic
end PreframeHom
end Order

/-! ### Canonical conversions to `Order.PreframeHom` -/

namespace FrameHom
variable {α β : Type*} [CompleteLattice α] [CompleteLattice β]

/-- Every `FrameHom α β` between complete lattices is an `Order.PreframeHom α β`. -/
def toPreframeHom (f : FrameHom α β) : Order.PreframeHom α β :=
  ⟨f.toInfTopHom, f.toScottContinuousHom.scottContinuous⟩

/-- Unfolding equation for `FrameHom.toPreframeHom`. -/
theorem toPreframeHom_def (f : FrameHom α β) :
    f.toPreframeHom = ⟨f.toInfTopHom, f.toScottContinuousHom.scottContinuous⟩ := rfl

@[simp] theorem coe_toPreframeHom (f : FrameHom α β) : ⇑f.toPreframeHom = f := rfl

@[simp, grind =] theorem toPreframeHom_apply (f : FrameHom α β) (a : α) :
    f.toPreframeHom a = f a := rfl

@[simp] theorem toPreframeHom_toScottContinuousHom (f : FrameHom α β) :
    f.toPreframeHom.toScottContinuousHom = f.toScottContinuousHom := rfl

end FrameHom

namespace OrderIso
variable {α β γ : Type*} [SemilatticeInf α] [OrderTop α] [SemilatticeInf β] [OrderTop β]
  [SemilatticeInf γ] [OrderTop γ]

/-- Every order isomorphism `α ≃o β` between meet-semilattices with top is an
`Order.PreframeHom α β`. -/
def toPreframeHom (e : α ≃o β) : Order.PreframeHom α β :=
  ⟨⟨⟨e, e.map_inf⟩, e.map_top⟩, e.toScottContinuousHom.scottContinuous⟩

/-- Unfolding equation for `OrderIso.toPreframeHom`. -/
theorem toPreframeHom_def (e : α ≃o β) : ⇑e.toPreframeHom = ⇑e := rfl

@[simp] theorem coe_toPreframeHom (e : α ≃o β) : ⇑e.toPreframeHom = e := rfl

@[simp, grind =] theorem toPreframeHom_apply (e : α ≃o β) (a : α) : e.toPreframeHom a = e a := rfl

@[simp] theorem toPreframeHom_toScottContinuousHom (e : α ≃o β) :
    e.toPreframeHom.toScottContinuousHom = e.toScottContinuousHom := rfl

@[simp] theorem toPreframeHom_refl :
    (OrderIso.refl α).toPreframeHom = Order.PreframeHom.id α := rfl

@[simp] theorem toPreframeHom_trans (e₁ : α ≃o β) (e₂ : β ≃o γ) :
    (e₁.trans e₂).toPreframeHom = e₂.toPreframeHom.comp e₁.toPreframeHom := rfl

end OrderIso

/-! ### Fixed-point sub-preframes and idempotent retractions -/

namespace Order.PreframeHom

section FixedPoints
variable {P : Type*} [SemilatticeInf P] [OrderTop P]

/-- For any `p : Order.PreframeHom P P`, the top element `⊤` is a fixed point of `p`. -/
theorem top_mem_fixedPoints (p : PreframeHom P P) : (⊤ : P) ∈ fixedPoints p := map_top p

/-- For any `p : Order.PreframeHom P P`, `Function.fixedPoints p` is closed under binary meets. -/
theorem inf_mem_fixedPoints (p : PreframeHom P P) {x y : P} (hx : x ∈ fixedPoints p)
    (hy : y ∈ fixedPoints p) : x ⊓ y ∈ fixedPoints p := by
  change p (x ⊓ y) = x ⊓ y; rw [map_inf, hx, hy]

/-- `OrderTop` instance on `Function.fixedPoints p` with top element `⟨⊤, map_top p⟩`. -/
instance instOrderTopFixedPoints (p : PreframeHom P P) : OrderTop (fixedPoints p) :=
  Subtype.orderTop p.top_mem_fixedPoints

@[simp] theorem coe_top_fixedPoints (p : PreframeHom P P) :
    ((⊤ : fixedPoints p) : P) = ⊤ := rfl

/-- `SemilatticeInf` instance on `Function.fixedPoints p` with ambient binary meets. -/
instance instSemilatticeInfFixedPoints (p : PreframeHom P P) : SemilatticeInf (fixedPoints p) :=
  Subtype.semilatticeInf fun _ _ ↦ p.inf_mem_fixedPoints

@[simp, grind =] theorem coe_inf_fixedPoints (p : PreframeHom P P) (x y : fixedPoints p) :
    ((x ⊓ y : fixedPoints p) : P) = (x : P) ⊓ (y : P) := rfl

/-- An idempotent preframe endomorphism `p : Order.PreframeHom P P` (`∀ x, p (p x) = p x`)
corestricts to a preframe homomorphism retraction `Order.PreframeHom P (Function.fixedPoints p)`. -/
def fixedPointsRetract (p : PreframeHom P P) (hp : ∀ x : P, p (p x) = p x) :
    PreframeHom P (fixedPoints p) where
  toFun x := ⟨p x, hp x⟩
  map_inf' x y := Subtype.ext (map_inf p x y)
  map_top' := Subtype.ext (map_top p)
  scottContinuous' D hne hdir a ha := by
    have hp_lub : IsLUB (p '' D) (p a) := p.scottContinuous hne hdir ha
    refine ⟨?_, fun b hb ↦ hp_lub.2 ?_⟩
    · rintro _ ⟨d, hd, rfl⟩; exact hp_lub.1 ⟨d, hd, rfl⟩
    · rintro _ ⟨d, hd, rfl⟩; exact hb ⟨d, hd, rfl⟩

/-- Unfolding equation for `Order.PreframeHom.fixedPointsRetract`. -/
theorem fixedPointsRetract_apply_mk (p : PreframeHom P P) (hp : ∀ x : P, p (p x) = p x) (x : P) :
    p.fixedPointsRetract hp x = ⟨p x, hp x⟩ := rfl

@[simp, grind =] theorem coe_fixedPointsRetract_apply (p : PreframeHom P P)
    (hp : ∀ x : P, p (p x) = p x) (x : P) :
    ((p.fixedPointsRetract hp x : fixedPoints p) : P) = p x := rfl

@[simp, grind =] theorem fixedPointsRetract_apply_coe (p : PreframeHom P P)
    (hp : ∀ x : P, p (p x) = p x) (x : fixedPoints p) :
    p.fixedPointsRetract hp (x : P) = x := Subtype.ext x.2

/-- For an idempotent preframe endomorphism `p`, `p.fixedPointsRetract hp` is surjective. -/
theorem fixedPointsRetract_surjective (p : PreframeHom P P) (hp : ∀ x : P, p (p x) = p x) :
    Surjective (p.fixedPointsRetract hp) :=
  fun x ↦ ⟨x.1, p.fixedPointsRetract_apply_coe hp x⟩

section DirectedComplete
variable [Order.IsDirectedComplete P]

/-- In a directed-complete meet-semilattice with top `P`, the ambient `Order.directedSup` of any
nonempty upward-directed subset of `Function.fixedPoints p` is again a fixed point of `p`. -/
theorem directedSup_mem_fixedPoints (p : PreframeHom P P) {D : Set (fixedPoints p)}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    Order.directedSup (Subtype.val '' D) (hne.image Subtype.val)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)) ∈ fixedPoints p := by
  let D' : Set P := Subtype.val '' D
  have hne' : D'.Nonempty := hne.image Subtype.val
  have hdir' : DirectedOn (· ≤ ·) D' := directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)
  have hlub : IsLUB D' (Order.directedSup D' hne' hdir') := Order.isLUB_directedSup hne' hdir'
  have hplub : IsLUB (p '' D') (p (Order.directedSup D' hne' hdir')) :=
    p.scottContinuous hne' hdir' hlub
  have himg : p '' D' = D' := by
    ext y; simp only [D', mem_image, exists_exists_and_eq_and]
    exact ⟨fun ⟨d, hd, hy⟩ ↦ ⟨d, hd, d.2.symm.trans hy⟩, fun ⟨d, hd, hy⟩ ↦ ⟨d, hd, d.2.trans hy⟩⟩
  rw [himg] at hplub; exact hplub.unique hlub

/-- For any nonempty upward-directed subset `D` of `Function.fixedPoints p`, `u` is the least upper
bound of `D` in `Function.fixedPoints p` if and only if `(u : P)` is the least upper bound of
`Subtype.val '' D` in `P`. -/
theorem isLUB_fixedPoints_iff (p : PreframeHom P P) {D : Set (fixedPoints p)} (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) {u : fixedPoints p} :
    IsLUB D u ↔ IsLUB (Subtype.val '' D) (u : P) := by
  let u₀ : fixedPoints p :=
    ⟨Order.directedSup (Subtype.val '' D) (hne.image Subtype.val)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)), p.directedSup_mem_fixedPoints hne hdir⟩
  have hu₀_amb : IsLUB (Subtype.val '' D) (u₀ : P) :=
    Order.isLUB_directedSup (hne.image Subtype.val)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h))
  have hu₀_sub : IsLUB D u₀ := by
    refine ⟨fun d hd ↦ hu₀_amb.1 ⟨d, hd, rfl⟩, fun b hb ↦ hu₀_amb.2 ?_⟩
    rintro _ ⟨d, hd, rfl⟩; exact hb hd
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · obtain rfl : u = u₀ := hu.unique hu₀_sub; exact hu₀_amb
  · obtain rfl : u = u₀ := Subtype.ext (hu.unique hu₀_amb); exact hu₀_sub

/-- `Function.fixedPoints p` inherits `Order.IsDirectedComplete` from `P` for every
`p : Order.PreframeHom P P`. -/
instance instIsDirectedCompleteFixedPoints (p : PreframeHom P P) :
    Order.IsDirectedComplete (fixedPoints p) where
  exists_isLUB D hne hdir :=
    ⟨⟨Order.directedSup (Subtype.val '' D) (hne.image Subtype.val)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)),
      p.directedSup_mem_fixedPoints hne hdir⟩,
     (p.isLUB_fixedPoints_iff hne hdir).mpr
       (Order.isLUB_directedSup (hne.image Subtype.val)
         (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)))⟩

@[simp, grind =]
theorem coe_directedSup_fixedPoints (p : PreframeHom P P) {D : Set (fixedPoints p)}
    (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D) :
    ((Order.directedSup D hne hdir : fixedPoints p) : P) =
      Order.directedSup (Subtype.val '' D) (hne.image Subtype.val)
        (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)) :=
  ((p.isLUB_fixedPoints_iff hne hdir).mp (Order.isLUB_directedSup hne hdir)).unique
    (Order.isLUB_directedSup (hne.image Subtype.val)
      (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)))

/-- Canonical subtype inclusion `Order.PreframeHom (Function.fixedPoints p) P`. -/
def fixedPointsSubtype (p : PreframeHom P P) : PreframeHom (fixedPoints p) P :=
  ⟨⟨⟨Subtype.val, fun _ _ ↦ rfl⟩, rfl⟩,
    fun _ hne hdir _ ha ↦ (p.isLUB_fixedPoints_iff hne hdir).mp ha⟩

/-- Unfolding equation for `Order.PreframeHom.fixedPointsSubtype`. -/
theorem fixedPointsSubtype_def (p : PreframeHom P P) :
    ⇑p.fixedPointsSubtype = (Subtype.val : fixedPoints p → P) := rfl

@[simp] theorem coe_fixedPointsSubtype (p : PreframeHom P P) :
    ⇑p.fixedPointsSubtype = Subtype.val := rfl

@[simp, grind =] theorem fixedPointsSubtype_apply (p : PreframeHom P P) (x : fixedPoints p) :
    p.fixedPointsSubtype x = (x : P) := rfl

/-- `Order.PreframeHom.fixedPointsSubtype` is injective. -/
theorem fixedPointsSubtype_injective (p : PreframeHom P P) : Injective p.fixedPointsSubtype :=
  Subtype.val_injective

@[simp]
theorem fixedPointsRetract_comp_fixedPointsSubtype (p : PreframeHom P P)
    (hp : ∀ x : P, p (p x) = p x) :
    (p.fixedPointsRetract hp).comp p.fixedPointsSubtype = PreframeHom.id (fixedPoints p) :=
  PreframeHom.ext fun x ↦ p.fixedPointsRetract_apply_coe hp x

@[simp]
theorem fixedPointsSubtype_comp_fixedPointsRetract (p : PreframeHom P P)
    (hp : ∀ x : P, p (p x) = p x) :
    p.fixedPointsSubtype.comp (p.fixedPointsRetract hp) = p :=
  PreframeHom.ext fun _ ↦ rfl

/-- If `P` is a preframe and `p : Order.PreframeHom P P`, then `Function.fixedPoints p` is a
preframe. -/
instance instIsPreframeFixedPoints [Order.IsPreframe P] (p : PreframeHom P P) :
    Order.IsPreframe (fixedPoints p) := by
  refine Order.isPreframe_iff.mpr fun b D hne hdir a ha ↦ ?_
  have hinf_amb := Order.scottContinuous_inf_left (b : P) (hne.image Subtype.val)
    (directedOn_image.mpr (hdir.mono fun _ _ h ↦ h)) ((p.isLUB_fixedPoints_iff hne hdir).mp ha)
  rw [p.isLUB_fixedPoints_iff (hne.image _)
    (directedOn_image.mpr (hdir.mono fun _ _ h ↦ inf_le_inf_left b h))]
  have himg : Subtype.val '' ((fun d : fixedPoints p ↦ b ⊓ d) '' D) =
      (fun x : P ↦ (b : P) ⊓ x) '' (Subtype.val '' D) := by
    ext y; simp only [mem_image, exists_exists_and_eq_and, coe_inf_fixedPoints]
  rwa [himg]

end DirectedComplete
end FixedPoints
end Order.PreframeHom

/-! ### Domain-authentic `[Nontrivial]` positive and negative preframe witnesses -/

namespace Order

/-- Positive `[Nontrivial]` witness: `Set ℕ` is a nontrivial preframe. -/
theorem isPreframe_set_nat : IsPreframe (Set ℕ) := inferInstance

/-- Positive `[Nontrivial]` witness: `Prop × Prop` is a nontrivial product preframe. -/
theorem isPreframe_prop_prod : IsPreframe (Prop × Prop) := inferInstance

/-- Explicit directed-complete meet-semilattice with top $(\mathbb{N}_\infty \oplus 1)$ whose
binary meet fails Scott-continuity: `bot` is least, `top` is greatest, `chain (n : ℕ)` forms a
strictly ascending chain whose directed supremum is `top`, and `side` is incomparable with every
`chain n` (`side ⊓ top = side`, whereas `side ⊓ chain n = bot`). -/
inductive NonPreframeDcpo : Type
  /-- Least element $\bot$. -/
  | bot : NonPreframeDcpo
  /-- Element incomparable with every `chain n`. -/
  | side : NonPreframeDcpo
  /-- Strictly ascending $\mathbb{N}$-indexed chain with supremum `top`. -/
  | chain (n : ℕ) : NonPreframeDcpo
  /-- Greatest element $\top$. -/
  | top : NonPreframeDcpo

namespace NonPreframeDcpo

/-- Partial-order relation on `Order.NonPreframeDcpo`. -/
def leRel : NonPreframeDcpo → NonPreframeDcpo → Prop
  | .bot, _ => True
  | _, .top => True
  | .side, .side => True
  | .chain m, .chain n => m ≤ n
  | _, _ => False

/-- Binary meet operation on `Order.NonPreframeDcpo`. -/
def infOp : NonPreframeDcpo → NonPreframeDcpo → NonPreframeDcpo
  | .top, y => y
  | x, .top => x
  | .side, .side => .side
  | .chain m, .chain n => .chain (min m n)
  | _, _ => .bot

/-- `SemilatticeInf` structure on `Order.NonPreframeDcpo`. -/
instance instSemilatticeInf : SemilatticeInf NonPreframeDcpo where
  le := leRel
  inf := infOp
  le_refl x := by cases x <;> simp [leRel]
  le_trans x y z hxy hyz := by
    cases x <;> cases y <;> cases z <;> simp only [leRel] at hxy hyz ⊢; omega
  le_antisymm x y hxy hyx := by
    cases x <;> cases y <;> simp only [leRel] at hxy hyx
    · rfl
    · rfl
    · exact congrArg chain (Nat.le_antisymm hxy hyx)
    · rfl
  inf_le_left x y := by cases x <;> cases y <;> simp [leRel, infOp]
  inf_le_right x y := by cases x <;> cases y <;> simp [leRel, infOp]
  le_inf x y z hxy hxz := by
    cases x <;> cases y <;> cases z <;> simp only [leRel, infOp] at hxy hxz ⊢ <;> omega

/-- `OrderTop` structure on `Order.NonPreframeDcpo` with greatest element `top`. -/
instance instOrderTop : OrderTop NonPreframeDcpo where
  top := .top
  le_top x := by cases x <;> trivial

/-- `OrderBot` structure on `Order.NonPreframeDcpo` with least element `bot`. -/
instance instOrderBot : OrderBot NonPreframeDcpo where
  bot := .bot
  bot_le x := by cases x <;> trivial

/-- `Order.NonPreframeDcpo` is `[Nontrivial]`. -/
instance instNontrivial : Nontrivial NonPreframeDcpo :=
  ⟨⟨.bot, .top, fun h ↦ NonPreframeDcpo.noConfusion h⟩⟩

@[simp, grind =] theorem top_eq : (⊤ : NonPreframeDcpo) = .top := rfl

@[simp, grind =] theorem bot_eq : (⊥ : NonPreframeDcpo) = .bot := rfl

@[simp, grind =] theorem chain_le_chain_iff {m n : ℕ} : chain m ≤ chain n ↔ m ≤ n := Iff.rfl

/-- `side ⊓ top = side` in `Order.NonPreframeDcpo`. -/
@[simp, grind =] theorem side_inf_top : side ⊓ top = side := rfl

/-- `side ⊓ chain n = bot` for every `n : ℕ` in `Order.NonPreframeDcpo`. -/
@[simp, grind =] theorem side_inf_chain (n : ℕ) : side ⊓ chain n = bot := rfl

private lemma exists_max_of_bdd {S : Set ℕ} (hne : S.Nonempty) :
    ∀ {N : ℕ}, (∀ n ∈ S, n ≤ N) → ∃ M ∈ S, ∀ n ∈ S, n ≤ M
  | 0, hN => let ⟨m, hm⟩ := hne; ⟨0, Nat.eq_zero_of_le_zero (hN m hm) ▸ hm, hN⟩
  | k + 1, hN => by
      by_cases hk : k + 1 ∈ S
      · exact ⟨k + 1, hk, hN⟩
      · refine exists_max_of_bdd hne (N := k) fun n hn ↦ ?_
        have hle : n ≤ k + 1 := hN n hn
        have hne_k : n ≠ k + 1 := fun h ↦ hk (h ▸ hn)
        omega

/-- `Order.NonPreframeDcpo` is directed-complete (`Order.IsDirectedComplete`). -/
instance instIsDirectedComplete : IsDirectedComplete NonPreframeDcpo where
  exists_isLUB D _ hdir := by
    by_cases htop : top ∈ D
    · exact ⟨top, ⟨fun _ _ ↦ le_top, fun b hb ↦ hb htop⟩⟩
    by_cases hside : side ∈ D
    · refine ⟨side, ⟨fun x hx ↦ ?_, fun b hb ↦ hb hside⟩⟩
      obtain ⟨z, hzD, hxz, hsz⟩ := hdir x hx side hside
      cases z with
      | bot | chain _ => cases hsz
      | side => exact hxz
      | top => exact absurd hzD htop
    let S : Set ℕ := {n : ℕ | chain n ∈ D}
    have hmem_cases : ∀ x ∈ D, x = bot ∨ ∃ n ∈ S, x = chain n := fun x hx ↦ by
      cases x with
      | bot => exact Or.inl rfl
      | side => exact absurd hx hside
      | chain n => exact Or.inr ⟨n, hx, rfl⟩
      | top => exact absurd hx htop
    by_cases hSne : S.Nonempty
    · by_cases hSbdd : ∃ N : ℕ, ∀ n ∈ S, n ≤ N
      · obtain ⟨N, hN⟩ := hSbdd
        obtain ⟨M, hMS, hMmax⟩ := exists_max_of_bdd hSne hN
        refine ⟨chain M, ⟨fun x hx ↦ ?_, fun b hb ↦ hb hMS⟩⟩
        rcases hmem_cases x hx with rfl | ⟨n, hnS, rfl⟩
        · exact bot_le
        · exact hMmax n hnS
      · push Not at hSbdd
        refine ⟨top, ⟨fun _ _ ↦ le_top, fun b hb ↦ ?_⟩⟩
        cases b with
        | bot | side => obtain ⟨n, hnS⟩ := hSne; cases hb hnS
        | chain N => obtain ⟨n, hnS, hgt⟩ := hSbdd N; have hle : n ≤ N := hb hnS; omega
        | top => exact le_rfl
    · refine ⟨bot, ⟨fun x hx ↦ ?_, fun _ _ ↦ bot_le⟩⟩
      rcases hmem_cases x hx with rfl | ⟨n, hnS, _⟩
      · exact le_rfl
      · exact absurd ⟨n, hnS⟩ hSne

/-- In `Order.NonPreframeDcpo`, the ascending chain `{chain n | n : ℕ}` has least upper bound
`top`. -/
theorem isLUB_range_chain : IsLUB {x : NonPreframeDcpo | ∃ n : ℕ, chain n = x} top := by
  refine ⟨fun _ _ ↦ le_top, fun b hb ↦ ?_⟩
  cases b with
  | bot | side => cases hb ⟨0, rfl⟩
  | chain N => have hle : N + 1 ≤ N := hb ⟨N + 1, rfl⟩; omega
  | top => exact le_rfl

/-- Negative `[Nontrivial]` witness: `Order.NonPreframeDcpo` is a directed-complete meet-semilattice
with top that is *not* a preframe, because `IsLUB {chain n | n : ℕ} top` and `side ⊓ top = side`,
whereas `side ⊓ chain n = bot` for every `n : ℕ`. -/
theorem not_isPreframe : ¬ IsPreframe NonPreframeDcpo := by
  intro hP
  have hne : ({x : NonPreframeDcpo | ∃ n : ℕ, chain n = x}).Nonempty := ⟨chain 0, 0, rfl⟩
  have hdir : DirectedOn (· ≤ ·) {x : NonPreframeDcpo | ∃ n : ℕ, chain n = x} := by
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩
    exact ⟨chain (max m n), ⟨max m n, rfl⟩, le_max_left m n, le_max_right m n⟩
  have hlub := (isPreframe_iff (P := NonPreframeDcpo)).mp hP side hne hdir isLUB_range_chain
  have hle_bot : side ⊓ top ≤ bot := by
    refine hlub.2 ?_; rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; dsimp only; rw [side_inf_chain]
  rw [side_inf_top] at hle_bot; cases hle_bot

end NonPreframeDcpo
end Order
