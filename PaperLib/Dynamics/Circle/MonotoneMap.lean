module

public import PaperLib.Order.Circular.MonotoneCircleMap
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Closed Circular Arcs, Circular Order Equivalences, and Monotone Circle Maps

This module extends `PaperLib.Order.Circular.MonotoneCircleMap` with circular-order pullbacks,
singleton and pushforward APIs and carrier injectivity for closed circular arcs, openness of
circular intervals in linear order topologies, canonical circular orders on `AddCircle p` and
`Circle` with their angle-parametrization circular order equivalence, gaps, cores, and the
core-in-gap relation for bundled monotone circle maps, and concrete witnesses on `Fin 4`, `Fin 8`,
and `ℝ`.

## Main declarations

- `CircularOrder.comap`: pullback of a `CircularOrder` along an injective map.
- `Order.Circular.ClosedArc.IsSingleton`, `Order.Circular.ClosedArc.map`,
  `Order.Circular.ClosedArc.isClosed_carrier_of_isProper`,
  `Order.Circular.ClosedArc.eq_of_carrier_eq`: singleton arcs, endpoint pushforwards, closedness of
  proper arc carriers, and injectivity of `ClosedArc.carrier` away from `Set.univ`.
- `Order.Circular.PreservesCyclicOrder.of_monotone`,
  `Order.Circular.isOpen_cIoo_of_orderTopology`,
  `Order.Circular.CircleOrderEquiv.ofPreservesCyclicOrder`, `AddCircle.instCircularOrder`,
  `Circle.instCircularOrder`, `AddCircle.circleOrderEquivCircle`: order-topological openness of
  `Set.cIoo`, circular order equivalences from cyclic-order-preserving `≃`s, and canonical circular
  orders on $\mathbb{R}/p\mathbb{Z}$ and $S^1 \subseteq \mathbb{C}$.
- `Order.Circular.MonotoneCircleMap.IsGap`, `Order.Circular.MonotoneCircleMap.core`,
  `Order.Circular.MonotoneCircleMap.CoreInGap`,
  `Order.Circular.MonotoneCircleMap.fin4Collapse01Map`,
  `Order.Circular.MonotoneCircleMap.fin8Collapse16Map`,
  `Order.Circular.MonotoneCircleMap.fin8Collapse52Map`,
  `Order.Circular.MonotoneCircleMap.realCollapse01Map`: gaps, cores, core-in-gap compatibility, and
  concrete surjective monotone collapse maps on `Fin 4`, `Fin 8`, and `ℝ`.
-/

@[expose] public section

namespace CircularOrder
variable {S₁ S₂ : Type*} [CircularOrder S₂]

/-- Pullback of a `CircularOrder` along an injective map $f : S_1 \to S_2$. -/
@[instance_reducible] def comap {f : S₁ → S₂} (hf : Function.Injective f) : CircularOrder S₁ where
  btw a b c := btw (f a) (f b) (f c)
  sbtw a b c := sbtw (f a) (f b) (f c)
  btw_refl a := btw_refl (f a)
  btw_cyclic_left h := btw_cyclic_left h
  sbtw_iff_btw_not_btw := sbtw_iff_btw_not_btw
  sbtw_trans_left h₁ h₂ := sbtw_trans_left h₁ h₂
  btw_antisymm h₁ h₂ := (btw_antisymm h₁ h₂).imp (fun h ↦ hf h)
    (fun h ↦ h.imp (fun h' ↦ hf h') (fun h' ↦ hf h'))
  btw_total a b c := btw_total (f a) (f b) (f c)

/-- Characterization of `Btw.btw` for the pulled-back circular order `CircularOrder.comap hf`. -/
@[simp] lemma comap_btw_iff {f : S₁ → S₂} (hf : Function.Injective f) {a b c : S₁} :
    @Btw.btw S₁ (comap hf).toBtw a b c ↔ btw (f a) (f b) (f c) := Iff.rfl

/-- Characterization of `SBtw.sbtw` for the pulled-back circular order `CircularOrder.comap hf`. -/
@[simp] lemma comap_sbtw_iff {f : S₁ → S₂} (hf : Function.Injective f) {a b c : S₁} :
    @SBtw.sbtw S₁ (comap hf).toSBtw a b c ↔ sbtw (f a) (f b) (f c) := Iff.rfl

end CircularOrder

namespace Order.Circular
section ClosedArcCombinatorics

/-- A closed arc $I$ is a singleton when its leftmost and rightmost endpoints coincide. -/
def ClosedArc.IsSingleton {S : Type*} (I : ClosedArc S) : Prop := I.leftEndpoint = I.rightEndpoint

/-- Definitional equality for `ClosedArc.IsSingleton`. -/
lemma ClosedArc.isSingleton_def {S : Type*} (I : ClosedArc S) :
    I.IsSingleton = (I.leftEndpoint = I.rightEndpoint) := rfl

/-- Characterization of `ClosedArc.IsSingleton` by equality of endpoints. -/
@[simp, grind =] lemma ClosedArc.isSingleton_iff {S : Type*} (I : ClosedArc S) :
    I.IsSingleton ↔ I.leftEndpoint = I.rightEndpoint := Iff.rfl

/-- Every `ClosedArc.singleton x` is a singleton closed arc. -/
lemma ClosedArc.isSingleton_singleton {S : Type*} (x : S) :
    (ClosedArc.singleton x).IsSingleton := by simp

/-- A closed arc fails to be proper if and only if it is a singleton. -/
lemma ClosedArc.not_isProper_iff_isSingleton {S : Type*} {I : ClosedArc S} :
    ¬ I.IsProper ↔ I.IsSingleton := by
  rw [ClosedArc.isProper_iff, ClosedArc.isSingleton_iff, not_ne_iff]

/-- A closed arc fails to be a singleton if and only if it is proper. -/
lemma ClosedArc.not_isSingleton_iff_isProper {S : Type*} {I : ClosedArc S} :
    ¬ I.IsSingleton ↔ I.IsProper := by rw [ClosedArc.isSingleton_iff, ClosedArc.isProper_iff]

/-- Decidability of `ClosedArc.IsProper` when $S$ has decidable equality. -/
@[instance_reducible] def ClosedArc.decidableIsProper {S : Type*} [DecidableEq S]
    (I : ClosedArc S) : Decidable I.IsProper :=
  decidable_of_iff (I.leftEndpoint ≠ I.rightEndpoint) I.isProper_iff.symm

/-- Pushforward of a closed arc $I$ along $f : S_1 \to S_2$ by mapping its endpoints. -/
def ClosedArc.map {S₁ S₂ : Type*} (f : S₁ → S₂) (I : ClosedArc S₁) : ClosedArc S₂ :=
  ⟨f I.leftEndpoint, f I.rightEndpoint⟩

/-- Definitional equality for `ClosedArc.map`. -/
lemma ClosedArc.map_def {S₁ S₂ : Type*} (f : S₁ → S₂) (I : ClosedArc S₁) :
    I.map f = ⟨f I.leftEndpoint, f I.rightEndpoint⟩ := rfl

/-- Left endpoint of the pushed-forward closed arc `I.map f`. -/
@[simp, grind =] lemma ClosedArc.map_leftEndpoint {S₁ S₂ : Type*} (f : S₁ → S₂)
    (I : ClosedArc S₁) : (I.map f).leftEndpoint = f I.leftEndpoint := rfl

/-- Right endpoint of the pushed-forward closed arc `I.map f`. -/
@[simp, grind =] lemma ClosedArc.map_rightEndpoint {S₁ S₂ : Type*} (f : S₁ → S₂)
    (I : ClosedArc S₁) : (I.map f).rightEndpoint = f I.rightEndpoint := rfl

/-- Pushing forward a closed arc along `id` fixes it. -/
@[simp, grind =] lemma ClosedArc.map_id {S : Type*} (I : ClosedArc S) : I.map id = I := rfl

/-- Pushing forward a closed arc respects function composition. -/
@[simp, grind =] lemma ClosedArc.map_comp {S₁ S₂ S₃ : Type*} (g : S₂ → S₃) (f : S₁ → S₂)
    (I : ClosedArc S₁) : (I.map f).map g = I.map (g ∘ f) := rfl

/-- Pushforward of `ClosedArc.singleton x` along `f` is `ClosedArc.singleton (f x)`. -/
@[simp, grind =] lemma ClosedArc.map_singleton {S₁ S₂ : Type*} (f : S₁ → S₂) (x : S₁) :
    (ClosedArc.singleton x).map f = ClosedArc.singleton (f x) := by ext <;> simp

/-- Every singleton closed arc equals `ClosedArc.singleton I.leftEndpoint`. -/
lemma ClosedArc.eq_singleton_leftEndpoint_of_isSingleton {S : Type*} {I : ClosedArc S}
    (h : I.IsSingleton) : I = ClosedArc.singleton I.leftEndpoint := by
  ext <;> [simp; simpa using h.symm]

end ClosedArcCombinatorics
section CircularIntervalsAndCarriers
variable {S : Type*} [CircularOrder S]

/-- Membership in `Set.cIcc b a` is equivalent to non-membership in `Set.cIoo a b`. -/
@[grind =] theorem mem_cIcc_iff_notMem_cIoo {a b x : S} : x ∈ Set.cIcc b a ↔ x ∉ Set.cIoo a b := by
  rw [← Set.mem_compl_iff, Set.compl_cIoo]

namespace ClosedArc

/-- When $I$ is a singleton closed arc, its carrier is `{I.leftEndpoint}`. -/
theorem carrier_eq_singleton_of_isSingleton {I : ClosedArc S} (h : I.IsSingleton) :
    I.carrier = {I.leftEndpoint} := by
  nth_rw 1 [eq_singleton_leftEndpoint_of_isSingleton h]; exact carrier_singleton _

/-- When $I$ is a singleton closed arc, its open interior is empty. -/
theorem interiorSet_eq_empty_of_isSingleton {I : ClosedArc S} (h : I.IsSingleton) :
    I.interiorSet = ∅ := by rw [eq_singleton_leftEndpoint_of_isSingleton h, interiorSet_singleton]

/-- Whenever every `Set.cIoo a b` is open in $S$, the carrier of any proper closed arc is closed. -/
theorem isClosed_carrier_of_isProper [TopologicalSpace S]
    (hopen : ∀ a b : S, IsOpen (Set.cIoo a b)) {G : ClosedArc S} (hG : G.IsProper) :
    IsClosed G.carrier := by
  rw [carrier_eq_cIcc_of_isProper hG, ← Set.compl_cIoo]
  exact (hopen G.rightEndpoint G.leftEndpoint).isClosed_compl

/-- If $I_1$ is a singleton closed arc and `I₁.carrier = I₂.carrier`, then $I_1 = I_2$. -/
theorem eq_of_carrier_eq_of_isSingleton {I₁ I₂ : ClosedArc S} (h₁ : I₁.IsSingleton)
    (h : I₁.carrier = I₂.carrier) : I₁ = I₂ := by
  have hcar : I₂.carrier = {I₁.leftEndpoint} :=
    h.symm.trans (carrier_eq_singleton_of_isSingleton h₁)
  have hl : I₂.leftEndpoint = I₁.leftEndpoint :=
    Set.mem_singleton_iff.mp (hcar ▸ I₂.leftEndpoint_mem_carrier)
  have hr : I₂.rightEndpoint = I₁.leftEndpoint :=
    Set.mem_singleton_iff.mp (hcar ▸ I₂.rightEndpoint_mem_carrier)
  ext; exacts [hl.symm, ((isSingleton_iff I₁).mp h₁).symm.trans hr.symm]

private lemma sbtw_of_mem_cIcc_of_notMem_cIcc {a₁ b₁ a₂ z : S}
    (ha : a₂ ∈ Set.cIcc a₁ b₁) (hz : z ∉ Set.cIcc a₁ b₁) (hne : a₁ ≠ a₂) : sbtw a₂ z a₁ := by
  have hz' : sbtw b₁ z a₁ := by rwa [mem_cIcc_iff_notMem_cIoo, not_not, Set.mem_cIoo] at hz
  rcases eq_or_ne a₂ b₁ with rfl | hab₁; · exact hz'
  exact (sbtw_iff_btw_and_ne.mpr
    ⟨ha, hne, hab₁, ne_endpoints_of_sbtw hz'⟩).cyclic_left.trans_left hz'

/-- Any closed arc with `I₁.carrier ≠ Set.univ` is uniquely determined by its carrier. -/
theorem eq_of_carrier_eq {I₁ I₂ : ClosedArc S} (huniv : I₁.carrier ≠ Set.univ)
    (h : I₁.carrier = I₂.carrier) : I₁ = I₂ := by
  by_cases h₁ : I₁.IsSingleton; · exact eq_of_carrier_eq_of_isSingleton h₁ h
  by_cases h₂ : I₂.IsSingleton; · exact (eq_of_carrier_eq_of_isSingleton h₂ h.symm).symm
  have hp₁ : I₁.IsProper := not_isSingleton_iff_isProper.mp h₁
  have hp₂ : I₂.IsProper := not_isSingleton_iff_isProper.mp h₂
  obtain ⟨z, hz₁⟩ := Set.nonempty_compl.mpr huniv
  have hc₁ := carrier_eq_cIcc_of_isProper hp₁; have hc₂ := carrier_eq_cIcc_of_isProper hp₂
  have hl : I₁.leftEndpoint = I₂.leftEndpoint := by
    rcases eq_or_ne I₁.leftEndpoint I₂.leftEndpoint with hl | hne; · exact hl
    exact False.elim ((sbtw_of_mem_cIcc_of_notMem_cIcc (hc₁ ▸ h ▸ I₂.leftEndpoint_mem_carrier)
      (hc₁ ▸ hz₁) hne).not_sbtw (sbtw_of_mem_cIcc_of_notMem_cIcc
      (hc₂ ▸ h.symm ▸ I₁.leftEndpoint_mem_carrier) (hc₂ ▸ h ▸ hz₁) hne.symm))
  have hr : I₁.rightEndpoint = I₂.rightEndpoint := by
    have hb₂ : I₂.rightEndpoint ∈ Set.cIcc I₁.leftEndpoint I₁.rightEndpoint :=
      hc₁ ▸ h ▸ I₂.rightEndpoint_mem_carrier
    have hb₁ : I₁.rightEndpoint ∈ Set.cIcc I₁.leftEndpoint I₂.rightEndpoint :=
      hl.symm ▸ (hc₂ ▸ h.symm ▸ I₁.rightEndpoint_mem_carrier)
    rcases btw_antisymm (Set.mem_cIcc.mp hb₂) (Set.mem_cIcc.mp hb₁).cyclic_left with heq | heq | heq
    · exact False.elim ((isProper_iff I₂).mp hp₂ (hl.symm.trans heq))
    · exact heq.symm
    · exact False.elim ((isProper_iff I₁).mp hp₁ heq.symm)
  exact ClosedArc.ext hl hr

/-- When every open circular interval between distinct points is nonempty, `ClosedArc.carrier` is
globally injective on `ClosedArc S`. -/
theorem eq_of_carrier_eq_of_cIoo_nonempty (hdense : ∀ a b : S, a ≠ b → (Set.cIoo a b).Nonempty)
    {I₁ I₂ : ClosedArc S} (h : I₁.carrier = I₂.carrier) : I₁ = I₂ := by
  by_cases h₁ : I₁.IsSingleton; · exact eq_of_carrier_eq_of_isSingleton h₁ h
  have hp₁ : I₁.IsProper := not_isSingleton_iff_isProper.mp h₁
  obtain ⟨z, hz⟩ := hdense I₁.rightEndpoint I₁.leftEndpoint ((isProper_iff I₁).mp hp₁).symm
  refine eq_of_carrier_eq (Set.nonempty_compl.mp ⟨z, ?_⟩) h
  change z ∉ I₁.carrier; rwa [carrier_eq_cIcc_of_isProper hp₁, mem_cIcc_iff_notMem_cIoo, not_not]

end ClosedArc
end CircularIntervalsAndCarriers
section MonotoneAndOrderTopology
attribute [local instance] LinearOrder.toCircularOrder

/-- Every monotone map between linear orders preserves `LinearOrder.toCircularOrder`. -/
theorem PreservesCyclicOrder.of_monotone {L₁ L₂ : Type*} [LinearOrder L₁] [LinearOrder L₂]
    {f : L₁ → L₂} (hf : Monotone f) : PreservesCyclicOrder f := by
  rw [preservesCyclicOrder_iff]; rintro a b c (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩)
  exacts [Or.inl ⟨hf h1, hf h2⟩, Or.inr (Or.inl ⟨hf h1, hf h2⟩), Or.inr (Or.inr ⟨hf h1, hf h2⟩)]

/-- In any linear order with its order topology, every circular interval `Set.cIoo a b` is open. -/
theorem isOpen_cIoo_of_orderTopology {S : Type*} [LinearOrder S] [TopologicalSpace S]
    [OrderTopology S] (a b : S) : IsOpen (Set.cIoo a b) := by
  have heq : Set.cIoo a b = if a < b then Set.Ioo a b
      else if b < a then Set.Ioi a ∪ Set.Iio b else ∅ := by
    ext x; rw [Set.mem_cIoo, sbtw_iff]; split_ifs with hab hba <;> grind
  rw [heq]; split_ifs; exacts [isOpen_Ioo, isOpen_Ioi.union isOpen_Iio, isOpen_empty]

end MonotoneAndOrderTopology

namespace CircleOrderEquiv
variable {S₁ S₂ : Type*} [CircularOrder S₁] [CircularOrder S₂]

/-- Every circular order equivalence maps `Set.cIcc a b` onto `Set.cIcc (e a) (e b)`. -/
theorem image_cIcc (e : CircleOrderEquiv S₁ S₂) (a b : S₁) :
    (e : S₁ → S₂) '' Set.cIcc a b = Set.cIcc (e a) (e b) := by
  ext y; refine ⟨by rintro ⟨x, hx, rfl⟩; exact e.map_btw_iff.mpr hx,
    fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  rwa [Set.mem_cIcc, ← e.map_btw_iff, e.apply_symm_apply]

/-- Every circular order equivalence maps `I.interiorSet` onto `(I.map e).interiorSet`. -/
theorem image_interiorSet (e : CircleOrderEquiv S₁ S₂) (I : ClosedArc S₁) :
    (e : S₁ → S₂) '' I.interiorSet = (I.map e).interiorSet := by
  ext y; simp only [Set.mem_image, ClosedArc.mem_interiorSet_iff, ClosedArc.map_leftEndpoint,
    ClosedArc.map_rightEndpoint]
  refine ⟨by rintro ⟨x, hx, rfl⟩; exact e.map_sbtw_iff.mpr hx,
    fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
  rwa [← e.map_sbtw_iff, e.apply_symm_apply]

/-- Construct a `CircleOrderEquiv` from an equivalence $e : S_1 \simeq S_2$ preserving `btw`. -/
def ofPreservesCyclicOrder (e : S₁ ≃ S₂) (he : PreservesCyclicOrder e) :
    CircleOrderEquiv S₁ S₂ where
  toEquiv := e
  map_btw' h := he h

/-- Definitional unfolding of `CircleOrderEquiv.ofPreservesCyclicOrder`. -/
lemma ofPreservesCyclicOrder_def (e : S₁ ≃ S₂) (he : PreservesCyclicOrder e) :
    ofPreservesCyclicOrder e he = ⟨e, fun h ↦ he h⟩ := rfl

/-- Evaluating `CircleOrderEquiv.ofPreservesCyclicOrder e he` agrees with `e`. -/
@[simp, grind =] lemma ofPreservesCyclicOrder_apply (e : S₁ ≃ S₂) (he : PreservesCyclicOrder e)
    (x : S₁) : ofPreservesCyclicOrder e he x = e x := rfl

/-- Evaluating `(CircleOrderEquiv.ofPreservesCyclicOrder e he).symm` agrees with `e.symm`. -/
@[simp, grind =] lemma ofPreservesCyclicOrder_symm_apply (e : S₁ ≃ S₂)
    (he : PreservesCyclicOrder e) (y : S₂) :
    (ofPreservesCyclicOrder e he).symm y = e.symm y := symm_apply e (fun h ↦ he h) y

end CircleOrderEquiv
end Order.Circular

section AddCircleAndCircle
attribute [local instance] LinearOrder.toCircularOrder

namespace AddCircle

/-- Canonical `CircularOrder` on `AddCircle p` ($p > 0$), pulled back along `equivIco p 0`. -/
@[instance_reducible] noncomputable def instCircularOrder {p : ℝ} [Fact (0 < p)] :
    CircularOrder (AddCircle p) := CircularOrder.comap (AddCircle.equivIco p 0).injective

/-- Positivity fact $0 < 2\pi$ for the standard period of `AddCircle (2 * Real.pi)`. -/
instance instFactTwoPiPos : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

end AddCircle

attribute [local instance] AddCircle.instCircularOrder

namespace Circle

/-- Canonical `CircularOrder` on `Circle`, pulled back along `AddCircle.homeomorphCircle'.symm`. -/
@[instance_reducible] noncomputable def instCircularOrder : CircularOrder Circle :=
  CircularOrder.comap AddCircle.homeomorphCircle'.symm.injective

end Circle

attribute [local instance] Circle.instCircularOrder

namespace AddCircle

/-- `AddCircle.homeomorphCircle'` preserves the canonical circular order. -/
theorem preservesCyclicOrder_homeomorphCircle' :
    Order.Circular.PreservesCyclicOrder (⇑AddCircle.homeomorphCircle') := by
  rw [Order.Circular.preservesCyclicOrder_iff]
  intro a b c h; rw [CircularOrder.comap_btw_iff]; simpa only [Homeomorph.symm_apply_apply] using h

/-- Canonical `CircleOrderEquiv` between `AddCircle (2 * Real.pi)` and `Circle`. -/
noncomputable def circleOrderEquivCircle :
    Order.Circular.CircleOrderEquiv (AddCircle (2 * Real.pi)) Circle :=
  Order.Circular.CircleOrderEquiv.ofPreservesCyclicOrder
    AddCircle.homeomorphCircle'.toEquiv AddCircle.preservesCyclicOrder_homeomorphCircle'

/-- Definitional unfolding of `AddCircle.circleOrderEquivCircle`. -/
lemma circleOrderEquivCircle_def :
    AddCircle.circleOrderEquivCircle =
      Order.Circular.CircleOrderEquiv.ofPreservesCyclicOrder
        AddCircle.homeomorphCircle'.toEquiv AddCircle.preservesCyclicOrder_homeomorphCircle' := rfl

/-- Evaluating `circleOrderEquivCircle` agrees with `AddCircle.homeomorphCircle'`. -/
@[simp, grind =] lemma circleOrderEquivCircle_apply (x : AddCircle (2 * Real.pi)) :
    AddCircle.circleOrderEquivCircle x = AddCircle.homeomorphCircle' x := rfl

/-- Evaluating `circleOrderEquivCircle.symm` agrees with `AddCircle.homeomorphCircle'.symm`. -/
@[simp, grind =] lemma circleOrderEquivCircle_symm_apply (z : Circle) :
    AddCircle.circleOrderEquivCircle.symm z = AddCircle.homeomorphCircle'.symm z := rfl

end AddCircle

end AddCircleAndCircle

namespace Order.Circular
section GapsAndCores
namespace MonotoneCircleMap
variable {S₁ S₂ S₃ : Type*} [CircularOrder S₁] [CircularOrder S₂] [CircularOrder S₃]

/-- Every fiber arc of `MonotoneCircleMap.id S₁` is `ClosedArc.singleton ξ`. -/
@[simp, grind =] lemma id_fiberArc (ξ : S₁) :
    (MonotoneCircleMap.id S₁).fiberArc ξ = ClosedArc.singleton ξ := by
  refine (ClosedArc.eq_of_carrier_eq_of_isSingleton (ClosedArc.isSingleton_singleton ξ) ?_).symm
  ext x; rw [mem_fiberArc_carrier_iff, id_apply, ClosedArc.carrier_singleton, Set.mem_singleton_iff]

/-- When $S_2$ is nontrivial, any closed arc $I$ with $g^{-1}(\{\xi\}) = |I|$ equals
`g.fiberArc ξ`. -/
theorem fiberArc_eq_of_preimage_eq [Nontrivial S₂] (g : MonotoneCircleMap S₁ S₂) {ξ : S₂}
    {I : ClosedArc S₁} (h : g ⁻¹' {ξ} = I.carrier) : g.fiberArc ξ = I := by
  obtain ⟨η, hη⟩ := exists_ne ξ; obtain ⟨z, hz⟩ := g.surjective η
  have huniv : (g.fiberArc ξ).carrier ≠ Set.univ := fun hall ↦
    hη (hz.symm.trans (g.mem_fiberArc_carrier_iff.mp (hall ▸ Set.mem_univ z)))
  exact ClosedArc.eq_of_carrier_eq huniv ((g.preimage_eq_carrier ξ).symm.trans h)

/-- A closed arc $G$ on $S_1$ is a *gap* of $g$ if $G$ is proper and $G = V_\xi$ for some $\xi$. -/
def IsGap (g : MonotoneCircleMap S₁ S₂) (G : ClosedArc S₁) : Prop :=
  G.IsProper ∧ ∃ ξ : S₂, g.fiberArc ξ = G

/-- Definitional unfolding of `MonotoneCircleMap.IsGap`. -/
lemma isGap_def (g : MonotoneCircleMap S₁ S₂) (G : ClosedArc S₁) :
    g.IsGap G = (G.IsProper ∧ ∃ ξ : S₂, g.fiberArc ξ = G) := rfl

/-- Equivalence unfolding `MonotoneCircleMap.IsGap`. -/
@[simp, grind =] lemma isGap_iff (g : MonotoneCircleMap S₁ S₂) {G : ClosedArc S₁} :
    g.IsGap G ↔ G.IsProper ∧ ∃ ξ : S₂, g.fiberArc ξ = G := Iff.rfl

/-- The *core* of $g : S_1 \to S_2$ is the complement of the union of open interiors of all gaps. -/
def core (g : MonotoneCircleMap S₁ S₂) : Set S₁ :=
  (⋃ (G : ClosedArc S₁) (_ : g.IsGap G), G.interiorSet)ᶜ

/-- Definitional unfolding of `MonotoneCircleMap.core`. -/
lemma core_def (g : MonotoneCircleMap S₁ S₂) :
    g.core = (⋃ (G : ClosedArc S₁) (_ : g.IsGap G), G.interiorSet)ᶜ := rfl

/-- Membership characterization of `MonotoneCircleMap.core`. -/
@[simp, grind =] lemma mem_core_iff (g : MonotoneCircleMap S₁ S₂) {x : S₁} :
    x ∈ g.core ↔ ∀ G : ClosedArc S₁, g.IsGap G → x ∉ G.interiorSet := by simp [core]

/-- `g.core` equals `(⋃ ξ : S₂, (g.fiberArc ξ).interiorSet)ᶜ`. -/
theorem core_eq_compl_iUnion_fiberArc_interiorSet (g : MonotoneCircleMap S₁ S₂) :
    g.core = (⋃ ξ : S₂, (g.fiberArc ξ).interiorSet)ᶜ := by
  ext x; simp only [mem_core_iff, isGap_iff, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
  refine ⟨fun hx ξ hxξ ↦ ?_, fun hx _ ⟨_, ξ, hξ⟩ ↦ hξ ▸ hx ξ⟩
  by_cases hprop : (g.fiberArc ξ).IsProper
  · exact hx (g.fiberArc ξ) ⟨hprop, ξ, rfl⟩ hxξ
  · rwa [ClosedArc.interiorSet_eq_empty_of_isSingleton
      (ClosedArc.not_isProper_iff_isSingleton.mp hprop)] at hxξ

/-- The open interior of every gap $G$ of $g$ is disjoint from `g.core`. -/
theorem disjoint_interiorSet_core_of_isGap (g : MonotoneCircleMap S₁ S₂) {G : ClosedArc S₁}
    (hG : g.IsGap G) : Disjoint G.interiorSet g.core :=
  Set.disjoint_left.mpr fun _ hx hcore ↦ g.mem_core_iff.mp hcore G hG hx

private lemma mem_core_of_mem_carrier_of_notMem_interiorSet (g : MonotoneCircleMap S₁ S₂)
    {ξ : S₂} {x : S₁} (hmem : x ∈ (g.fiberArc ξ).carrier)
    (hnot : x ∉ (g.fiberArc ξ).interiorSet) : x ∈ g.core := by
  rw [mem_core_iff]; rintro _ ⟨_, ξ', rfl⟩ hxξ'
  have h1 : g x = ξ := g.mem_fiberArc_carrier_iff.mp hmem
  have h2 : g x = ξ' :=
    g.mem_fiberArc_carrier_iff.mp (ClosedArc.interiorSet_subset_carrier (g.fiberArc ξ') hxξ')
  exact hnot (h2.symm.trans h1 ▸ hxξ')

/-- For every gap $G$ of $g$, the leftmost endpoint `G.leftEndpoint` belongs to `g.core`. -/
theorem leftEndpoint_mem_core_of_isGap (g : MonotoneCircleMap S₁ S₂) {G : ClosedArc S₁}
    (hG : g.IsGap G) : G.leftEndpoint ∈ g.core := by
  rcases hG with ⟨_, ξ, rfl⟩; exact mem_core_of_mem_carrier_of_notMem_interiorSet g
    (ClosedArc.leftEndpoint_mem_carrier _) (ClosedArc.leftEndpoint_notMem_interiorSet _)

/-- For every gap $G$ of $g$, the rightmost endpoint `G.rightEndpoint` belongs to `g.core`. -/
theorem rightEndpoint_mem_core_of_isGap (g : MonotoneCircleMap S₁ S₂) {G : ClosedArc S₁}
    (hG : g.IsGap G) : G.rightEndpoint ∈ g.core := by
  rcases hG with ⟨_, ξ, rfl⟩; exact mem_core_of_mem_carrier_of_notMem_interiorSet g
    (ClosedArc.rightEndpoint_mem_carrier _) (ClosedArc.rightEndpoint_notMem_interiorSet _)

/-- The core-in-gap compatibility relation: `g₁.core` lies in the carrier of some gap of `g₂`. -/
def CoreInGap (g₁ : MonotoneCircleMap S₁ S₂) (g₂ : MonotoneCircleMap S₁ S₃) : Prop :=
  ∃ G : ClosedArc S₁, g₂.IsGap G ∧ g₁.core ⊆ G.carrier

/-- Definitional unfolding of `MonotoneCircleMap.CoreInGap`. -/
lemma coreInGap_def (g₁ : MonotoneCircleMap S₁ S₂) (g₂ : MonotoneCircleMap S₁ S₃) :
    g₁.CoreInGap g₂ = (∃ G : ClosedArc S₁, g₂.IsGap G ∧ g₁.core ⊆ G.carrier) := rfl

/-- Equivalence unfolding `MonotoneCircleMap.CoreInGap`. -/
@[simp, grind =] lemma coreInGap_iff (g₁ : MonotoneCircleMap S₁ S₂)
    (g₂ : MonotoneCircleMap S₁ S₃) :
    g₁.CoreInGap g₂ ↔ ∃ G : ClosedArc S₁, g₂.IsGap G ∧ g₁.core ⊆ G.carrier := Iff.rfl

end MonotoneCircleMap
end GapsAndCores
section ConcreteMonotoneCircleMaps

/-- Decidability of membership in `ClosedArc.carrier` on `Fin n`. -/
@[instance_reducible] def decidableMemClosedArcCarrierFin {n : ℕ} (I : ClosedArc (Fin n))
    (x : Fin n) : Decidable (x ∈ I.carrier) :=
  have : Decidable (btw I.leftEndpoint x I.rightEndpoint) :=
    decidableBtwFin I.leftEndpoint x I.rightEndpoint
  decidable_of_iff (x = I.leftEndpoint ∨
    (I.leftEndpoint ≠ I.rightEndpoint ∧ btw I.leftEndpoint x I.rightEndpoint))
    (ClosedArc.mem_carrier_iff I).symm

/-- Decidability of membership in `ClosedArc.interiorSet` on `Fin n`. -/
@[instance_reducible] def decidableMemClosedArcInteriorSetFin {n : ℕ} (I : ClosedArc (Fin n))
    (x : Fin n) : Decidable (x ∈ I.interiorSet) :=
  have : Decidable (sbtw I.leftEndpoint x I.rightEndpoint) :=
    decidableSbtwFin I.leftEndpoint x I.rightEndpoint
  decidable_of_iff (sbtw I.leftEndpoint x I.rightEndpoint) (ClosedArc.mem_interiorSet_iff I).symm

/-- Decidability of membership in `Set.cIcc a b` on `Fin n`. -/
@[instance_reducible] def decidableMemCIccFin {n : ℕ} (a b x : Fin n) :
    Decidable (x ∈ Set.cIcc a b) :=
  have : Decidable (btw a x b) := decidableBtwFin a x b
  decidable_of_iff (btw a x b) Set.mem_cIcc.symm

namespace MonotoneCircleMap
attribute [local instance] decidableBtwFin decidableSbtwFin ClosedArc.decidableIsProper
  decidableMemClosedArcCarrierFin decidableMemClosedArcInteriorSetFin decidableMemCIccFin
  LinearOrder.toCircularOrder

/-- Positive witness on `Fin 4`: `ClosedArc.singleton 0` satisfies `ClosedArc.IsSingleton`. -/
theorem isSingleton_fin4_singleton_zero : (ClosedArc.singleton (0 : Fin 4)).IsSingleton :=
  ClosedArc.isSingleton_singleton 0

/-- Negative witness on `Fin 4`: the proper closed arc `⟨0, 1⟩` is not a singleton arc. -/
theorem not_isSingleton_fin4_01 : ¬ (⟨0, 1⟩ : ClosedArc (Fin 4)).IsSingleton := by
  rw [ClosedArc.isSingleton_iff]; decide

/-- Negative witness on `Fin 4`: `Equiv.swap 0 1` fails to preserve the canonical circular order. -/
theorem not_preservesCyclicOrder_fin4_swap :
    ¬ PreservesCyclicOrder (⇑(Equiv.swap (0 : Fin 4) 1)) := by
  rw [preservesCyclicOrder_iff]; exact fun h ↦ absurd (@h 0 1 2 (by decide)) (by decide)

/-- Negative witness on `Fin 4`: `Equiv.swap 0 1` does not underlie any `CircleOrderEquiv`. -/
theorem not_exists_circleOrderEquiv_fin4_swap :
    ¬ ∃ e : CircleOrderEquiv (Fin 4) (Fin 4), ⇑e = ⇑(Equiv.swap (0 : Fin 4) 1) :=
  fun ⟨e, he⟩ ↦ not_preservesCyclicOrder_fin4_swap (he ▸ e.preservesCyclicOrder)

/-- Negative witness on `Fin 4`: `Equiv.swap 0 1` is not a monotone circle map. -/
theorem not_isMonotoneCircleMap_fin4_swap :
    ¬ IsMonotoneCircleMap (⇑(Equiv.swap (0 : Fin 4) 1)) := by
  rw [isMonotoneCircleMap_iff]; exact fun h ↦ not_preservesCyclicOrder_fin4_swap h.1

/-- Surjective monotone circle map `Fin 4 → Fin 3` collapsing `⟨0, 1⟩` to `0` (`2 ↦ 1`, `3 ↦ 2`). -/
def fin4Collapse01Map : MonotoneCircleMap (Fin 4) (Fin 3) where
  toFun i := if i = 0 ∨ i = 1 then 0 else if i = 2 then 1 else 2
  map_btw' h := by rw [Fin.btw_iff] at h ⊢; grind
  exists_fiberArc' ξ :=
    ⟨if ξ = 0 then ⟨0, 1⟩ else if ξ = 1 then ClosedArc.singleton 2 else ClosedArc.singleton 3, by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]; revert ξ x; decide⟩

/-- Pointwise evaluation of `fin4Collapse01Map` on `Fin 4`. -/
@[simp, grind =] lemma fin4Collapse01Map_apply (i : Fin 4) :
    fin4Collapse01Map i = if i = 0 ∨ i = 1 then 0 else if i = 2 then 1 else 2 := rfl

/-- Explicit fiber arcs of `fin4Collapse01Map` over `Fin 3`. -/
@[simp, grind =] lemma fin4Collapse01Map_fiberArc (ξ : Fin 3) :
    fin4Collapse01Map.fiberArc ξ = if ξ = 0 then ⟨0, 1⟩
      else if ξ = 1 then ClosedArc.singleton 2 else ClosedArc.singleton 3 := by
  refine fin4Collapse01Map.fiberArc_eq_of_preimage_eq ?_
  ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, fin4Collapse01Map_apply]
  revert ξ x; decide

/-- `fin4Collapse01Map` preserves the cyclic order on `Fin 4`. -/
theorem preservesCyclicOrder_fin4Collapse01Map : PreservesCyclicOrder fin4Collapse01Map :=
  fin4Collapse01Map.preservesCyclicOrder

/-- `fin4Collapse01Map` satisfies `IsMonotoneCircleMap`. -/
theorem isMonotoneCircleMap_fin4Collapse01Map : IsMonotoneCircleMap fin4Collapse01Map :=
  fin4Collapse01Map.isMonotoneCircleMap

/-- The fiber of `fin4Collapse01Map` over `0` is not equal to `(ClosedArc.singleton 0).carrier`. -/
theorem not_preimage_eq_singleton_zero_fin4Collapse01Map :
    fin4Collapse01Map ⁻¹' {(0 : Fin 3)} ≠ (ClosedArc.singleton (0 : Fin 4)).carrier := by
  intro h; have h1 : (1 : Fin 4) ∈ (ClosedArc.singleton (0 : Fin 4)).carrier :=
    h ▸ (by decide : fin4Collapse01Map 1 ∈ ({0} : Set (Fin 3)))
  simp at h1

/-- Positive witness: `⟨0, 1⟩` is a gap of `fin4Collapse01Map`. -/
theorem isGap_fin4Collapse01Map : fin4Collapse01Map.IsGap ⟨0, 1⟩ :=
  ⟨isProper_finFour_zero_one, 0, by simp⟩

/-- Negative witness: `ClosedArc.singleton 2` is not a gap of `fin4Collapse01Map`. -/
theorem not_isGap_fin4Collapse01Map_singleton_two :
    ¬ fin4Collapse01Map.IsGap (ClosedArc.singleton 2) := by simp

/-- Negative witness: the core of `fin4Collapse01Map` lies in no gap of `fin4Collapse01Map`. -/
theorem not_coreInGap_fin4Collapse01Map_self :
    ¬ fin4Collapse01Map.CoreInGap fin4Collapse01Map := by
  rintro ⟨G, ⟨hprop, ξ, rfl⟩, hsub⟩
  have h2core : (2 : Fin 4) ∈ fin4Collapse01Map.core := by
    rw [mem_core_iff]; rintro H ⟨-, η, rfl⟩ hmem
    rw [fin4Collapse01Map_fiberArc] at hmem; revert η hmem; decide
  have h2mem := hsub h2core; rw [fin4Collapse01Map_fiberArc] at hprop h2mem
  clear hsub h2core; revert ξ hprop h2mem; decide

/-- Surjective monotone circle map `Fin 8 → Fin 3` collapsing `⟨1, 6⟩` to `1` (`0 ↦ 0`, `7 ↦ 2`). -/
def fin8Collapse16Map : MonotoneCircleMap (Fin 8) (Fin 3) where
  toFun i := if i = 0 then 0 else if i ≤ 6 then 1 else 2
  map_btw' h := by rw [Fin.btw_iff] at h ⊢; grind
  exists_fiberArc' ξ :=
    ⟨if ξ = 0 then ClosedArc.singleton 0
      else if ξ = 1 then ⟨1, 6⟩ else ClosedArc.singleton 7, by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]; revert ξ x; decide⟩

/-- Pointwise evaluation of `fin8Collapse16Map` on `Fin 8`. -/
@[simp, grind =] lemma fin8Collapse16Map_apply (i : Fin 8) :
    fin8Collapse16Map i = if i = 0 then 0 else if i ≤ 6 then 1 else 2 := rfl

/-- Explicit fiber arcs of `fin8Collapse16Map` over `Fin 3`. -/
@[simp, grind =] lemma fin8Collapse16Map_fiberArc (ξ : Fin 3) :
    fin8Collapse16Map.fiberArc ξ = if ξ = 0 then ClosedArc.singleton 0
      else if ξ = 1 then ⟨1, 6⟩ else ClosedArc.singleton 7 := by
  refine fin8Collapse16Map.fiberArc_eq_of_preimage_eq ?_
  ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, fin8Collapse16Map_apply]
  revert ξ x; decide

/-- Surjective monotone circle map `Fin 8 → Fin 3` collapsing `⟨5, 2⟩` to `0` (`3 ↦ 1`, `4 ↦ 2`). -/
def fin8Collapse52Map : MonotoneCircleMap (Fin 8) (Fin 3) where
  toFun i := if i = 3 then 1 else if i = 4 then 2 else 0
  map_btw' h := by rw [Fin.btw_iff] at h ⊢; grind
  exists_fiberArc' ξ :=
    ⟨if ξ = 0 then ⟨5, 2⟩ else if ξ = 1 then ClosedArc.singleton 3 else ClosedArc.singleton 4, by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]; revert ξ x; decide⟩

/-- Pointwise evaluation of `fin8Collapse52Map` on `Fin 8`. -/
@[simp, grind =] lemma fin8Collapse52Map_apply (i : Fin 8) :
    fin8Collapse52Map i = if i = 3 then 1 else if i = 4 then 2 else 0 := rfl

/-- Explicit fiber arcs of `fin8Collapse52Map` over `Fin 3`. -/
@[simp, grind =] lemma fin8Collapse52Map_fiberArc (ξ : Fin 3) :
    fin8Collapse52Map.fiberArc ξ = if ξ = 0 then ⟨5, 2⟩
      else if ξ = 1 then ClosedArc.singleton 3 else ClosedArc.singleton 4 := by
  refine fin8Collapse52Map.fiberArc_eq_of_preimage_eq ?_
  ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, fin8Collapse52Map_apply]
  revert ξ x; decide

/-- `fin8Collapse16Map` satisfies `IsMonotoneCircleMap`. -/
theorem isMonotoneCircleMap_fin8Collapse16Map : IsMonotoneCircleMap fin8Collapse16Map :=
  fin8Collapse16Map.isMonotoneCircleMap

/-- `fin8Collapse52Map` satisfies `IsMonotoneCircleMap`. -/
theorem isMonotoneCircleMap_fin8Collapse52Map : IsMonotoneCircleMap fin8Collapse52Map :=
  fin8Collapse52Map.isMonotoneCircleMap

/-- The proper closed arc `⟨1, 6⟩` is a gap of `fin8Collapse16Map`. -/
theorem isGap_fin8Collapse16Map : fin8Collapse16Map.IsGap ⟨1, 6⟩ := ⟨by decide, 1, by simp⟩

/-- The proper closed arc `⟨5, 2⟩` is a gap of `fin8Collapse52Map`. -/
theorem isGap_fin8Collapse52Map : fin8Collapse52Map.IsGap ⟨5, 2⟩ := ⟨by decide, 0, by simp⟩

/-- The core of `fin8Collapse16Map` on `Fin 8` is `{0, 1, 6, 7}`. -/
theorem core_fin8Collapse16Map : fin8Collapse16Map.core = ({0, 1, 6, 7} : Set (Fin 8)) := by
  ext x; rw [core_eq_compl_iUnion_fiberArc_interiorSet, Set.mem_compl_iff, Set.mem_iUnion,
    not_exists]; simp only [fin8Collapse16Map_fiberArc, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert x; decide

/-- Positive witness: `fin8Collapse16Map.core` lies in the gap `⟨5, 2⟩` of `fin8Collapse52Map`. -/
theorem coreInGap_fin8Collapse16Map_fin8Collapse52Map :
    fin8Collapse16Map.CoreInGap fin8Collapse52Map := by
  refine ⟨⟨5, 2⟩, isGap_fin8Collapse52Map, fun x hx ↦ ?_⟩
  rw [core_fin8Collapse16Map] at hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx; revert x hx; decide

/-- Surjective monotone circle map `ℝ → ℝ` fixing `(-∞, 0)`, collapsing `[0, 1]` to `0`, and
translating `(1, ∞)` down by `1`. -/
noncomputable def realCollapse01Map : MonotoneCircleMap ℝ ℝ where
  toFun x := if x < 0 then x else if x ≤ 1 then 0 else x - 1
  map_btw' h := PreservesCyclicOrder.of_monotone
    (f := fun x : ℝ ↦ if x < 0 then x else if x ≤ 1 then 0 else x - 1)
    (fun x y hxy ↦ by dsimp only; split_ifs <;> linarith) h
  exists_fiberArc' ξ :=
    ⟨if ξ < 0 then ClosedArc.singleton ξ
      else if ξ = 0 then ⟨0, 1⟩ else ClosedArc.singleton (ξ + 1), by
      split_ifs with hξ1 hξ0
      · rw [ClosedArc.carrier_singleton]
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]; split_ifs <;> grind
      · ext x; rw [Set.mem_preimage, Set.mem_singleton_iff, ClosedArc.mem_carrier_iff, btw_iff]
        split_ifs <;> grind
      · rw [ClosedArc.carrier_singleton]
        ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]; split_ifs <;> grind⟩

/-- Pointwise evaluation of `realCollapse01Map` on `ℝ`. -/
@[simp, grind =] lemma realCollapse01Map_apply (x : ℝ) :
    realCollapse01Map x = if x < 0 then x else if x ≤ 1 then 0 else x - 1 := rfl

/-- Explicit fiber arcs of `realCollapse01Map` over `ℝ`. -/
@[simp, grind =] lemma realCollapse01Map_fiberArc (ξ : ℝ) :
    realCollapse01Map.fiberArc ξ = if ξ < 0 then ClosedArc.singleton ξ
      else if ξ = 0 then ⟨0, 1⟩ else ClosedArc.singleton (ξ + 1) := by
  refine realCollapse01Map.fiberArc_eq_of_preimage_eq ?_; split_ifs with hξ1 hξ0
  · rw [ClosedArc.carrier_singleton]
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, realCollapse01Map_apply]
    split_ifs <;> grind
  · ext x; rw [Set.mem_preimage, Set.mem_singleton_iff, realCollapse01Map_apply,
      ClosedArc.mem_carrier_iff, btw_iff]; split_ifs <;> grind
  · rw [ClosedArc.carrier_singleton]
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, realCollapse01Map_apply]
    split_ifs <;> grind

/-- `realCollapse01Map` is monotone on `ℝ`. -/
theorem monotone_realCollapse01Map : Monotone realCollapse01Map := by
  intro x y hxy; simp only [realCollapse01Map_apply]; split_ifs <;> linarith

/-- `realCollapse01Map` satisfies `IsMonotoneCircleMap` on `ℝ`. -/
theorem isMonotoneCircleMap_realCollapse01Map : IsMonotoneCircleMap realCollapse01Map :=
  realCollapse01Map.isMonotoneCircleMap

end MonotoneCircleMap
end ConcreteMonotoneCircleMaps
end Order.Circular
