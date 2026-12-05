module

public import PaperLib.Order.Category.FreeSemilattice
public import PaperLib.Order.Frame.Subframe
public import Mathlib.Order.Sublocale
public import Mathlib.Order.UpperLower.Closure

/-!
# Universal Frame Presentations, Suplattice Presentations, and Suplattice Coverage

Develops universal presentations of frames and suplattices (complete join-semilattices) by
generators and relations in the same universe `Type u` as the generator type `G : Type u`,
structured relation sets encoding poset, meet-semilattice, join-semilattice, and bounded-lattice
data, countably presented frames, and the **Abramsky–Vickers Suplattice Coverage Theorem**
identifying the frame presented by a meet-semilattice with top modulo meet-stable suplattice
relations with the presented suplattice of `R`-closed lower sets.

## Main declarations

- `Order.FrameExpr`, `Order.FrameExpr.eval`, `FrameHom.comp_eval`: formal frame expressions over
  `G : Type u`, evaluation in any complete lattice, and naturality along frame homomorphisms.
- `Order.FrameRel`, `Order.FrameRel.Holds`, `Order.FrameRel.AllHold`: formal inequality and equality
  relations between frame expressions and their satisfaction predicates.
- `Order.FreeInfWord`, `Order.freeFrameGen`, `Order.freeFrameLift`, `Order.quotientSublocale`:
  small-carrier free frame `LowerSet (FreeInfWord G)` and universal sublocale quotient of a frame.
- `Order.PresentedFrame`, `Order.PresentedFrame.instFrame`, `Order.PresentedFrame.gen`,
  `Order.PresentedFrame.allHold_gen`, `Order.PresentedFrame.lift`, `Order.PresentedFrame.hom_ext`,
  `Order.PresentedFrame.liftEquiv`, `Order.PresentedFrame.orderIsoOfAllHoldIff`: universal presented
  frame in `Type u` and presentation equivalence criterion.
- `Order.posetFrameRels`, `Order.infTopFrameRels`, `Order.supBotFrameRels`,
  `Order.bddLatticeFrameRels`, `Order.IsCountablyPresentedFrame`: canonical relation sets preserving
  order/semilattice/lattice operations and the countably presented frame predicate.
- `Order.SupRel`, `Order.SupRel.Holds`, `Order.SupRel.AllHold`, `Order.SupRel.toFrameRel`,
  `Order.SupRel.toFrameRels`: formal suplattice relations and translation into frame relations.
- `Order.PresentedSuplattice`, `Order.PresentedSuplattice.gen`, `Order.PresentedSuplattice.lift`,
  `Order.PresentedSuplattice.liftEquiv`, `Order.PresentedSuplattice.eq_iSup_gen`: universal
  suplattice presented by `R : Set (SupRel G)` realized on `R`-closed lower sets of `G`.
- `Order.IsSupTypeRel`, `Order.IsSupCongruenceStable`, `Order.PresentedSuplattice.toNucleus`,
  `Order.PresentedSuplattice.frameOfStable`, `Order.supCoverageOrderIsoOfStable`,
  `Order.supCoverageOrderIso`: meet-stability conditions, nuclearity of suplattice closure, and the
  Abramsky–Vickers Suplattice Coverage Theorem.
- `Order.nonMeetStableSupRels`, `Order.not_isSupTypeRel_nonMeetStableSupRels`,
  `Order.isEmpty_presentedFrame_orderIso_presentedSuplattice_nonMeetStableSupRels`: `[Nontrivial]`
  hypothesis-sharpness counterexample on `Bool × Bool`.
-/

@[expose] public section

universe u v w

/-! ### Formal frame expressions and relations -/

namespace Order

/-- Formal syntactic expressions in the signature of frames (`⊤`, `⊥`, binary `⊓`, binary `⊔`,
`Type u`-indexed joins `iSup`, and `Finset`-indexed meets `finInf`) over `G : Type u`. -/
inductive FrameExpr (G : Type u) : Type (u + 1)
  /-- A formal generator `g : G`. -/
  | gen (g : G) : FrameExpr G
  /-- Formal top element. -/
  | top : FrameExpr G
  /-- Formal bottom element. -/
  | bot : FrameExpr G
  /-- Formal binary meet of two expressions. -/
  | inf (a b : FrameExpr G) : FrameExpr G
  /-- Formal binary join of two expressions. -/
  | sup (a b : FrameExpr G) : FrameExpr G
  /-- Formal `Type u`-indexed supremum of expressions. -/
  | iSup {ι : Type u} (f : ι → FrameExpr G) : FrameExpr G
  /-- Formal `Finset`-indexed infimum of expressions. -/
  | finInf {ι : Type u} (s : Finset ι) (f : ι → FrameExpr G) : FrameExpr G

namespace FrameExpr
variable {G : Type u}

/-- `FrameExpr G` is inhabited by `FrameExpr.top`. -/
instance instInhabited : Inhabited (FrameExpr G) := ⟨.top⟩

section Eval
variable {L : Type*} [CompleteLattice L]

/-- Evaluate a formal frame expression `FrameExpr G` in `L` along `f : G → L`. -/
def eval (f : G → L) : FrameExpr G → L
  | .gen g => f g
  | .top => ⊤
  | .bot => ⊥
  | .inf a b => a.eval f ⊓ b.eval f
  | .sup a b => a.eval f ⊔ b.eval f
  | .iSup g => ⨆ i, (g i).eval f
  | .finInf s g => s.inf fun i ↦ (g i).eval f

@[simp, grind =] lemma eval_gen (f : G → L) (g : G) : (gen g).eval f = f g := rfl

@[simp, grind =] lemma eval_top (f : G → L) : (top : FrameExpr G).eval f = ⊤ := rfl

@[simp, grind =] lemma eval_bot (f : G → L) : (bot : FrameExpr G).eval f = ⊥ := rfl

@[simp, grind =] lemma eval_inf (f : G → L) (a b : FrameExpr G) :
    (inf a b).eval f = a.eval f ⊓ b.eval f := rfl

@[simp, grind =] lemma eval_sup (f : G → L) (a b : FrameExpr G) :
    (sup a b).eval f = a.eval f ⊔ b.eval f := rfl

@[simp, grind =] lemma eval_iSup {ι : Type u} (f : G → L) (g : ι → FrameExpr G) :
    (iSup g).eval f = ⨆ i, (g i).eval f := rfl

@[simp, grind =] lemma eval_finInf {ι : Type u} (f : G → L) (s : Finset ι) (g : ι → FrameExpr G) :
    (finInf s g).eval f = s.inf fun i ↦ (g i).eval f := rfl

lemma eval_finInf_eq_iInf {ι : Type u} (f : G → L) (s : Finset ι) (g : ι → FrameExpr G) :
    (finInf s g).eval f = ⨅ i ∈ s, (g i).eval f := Finset.inf_eq_iInf s fun i ↦ (g i).eval f
end Eval
end FrameExpr
end Order

namespace FrameHom

/-- Every frame homomorphism `h : FrameHom L M` commutes with `Order.FrameExpr.eval`. -/
theorem comp_eval {G : Type u} {L M : Type*} [CompleteLattice L] [CompleteLattice M]
    (h : FrameHom L M) (f : G → L) (e : Order.FrameExpr G) :
    h (e.eval f) = e.eval (h ∘ f) := by
  induction e with
  | gen _ => rfl
  | top => exact map_top h
  | bot => exact map_bot h
  | inf a b iha ihb => rw [Order.FrameExpr.eval_inf, map_inf, iha, ihb, Order.FrameExpr.eval_inf]
  | sup a b iha ihb => rw [Order.FrameExpr.eval_sup, map_sup, iha, ihb, Order.FrameExpr.eval_sup]
  | iSup g ih =>
    rw [Order.FrameExpr.eval_iSup, map_iSup, Order.FrameExpr.eval_iSup]; exact iSup_congr ih
  | finInf s g ih =>
    rw [Order.FrameExpr.eval_finInf, map_finset_inf, Order.FrameExpr.eval_finInf]
    exact Finset.inf_congr rfl fun i _ ↦ ih i

end FrameHom

namespace Order

/-- A formal frame relation over `G : Type u` (`lhs ≤ rhs` or `lhs = rhs`). -/
inductive FrameRel (G : Type u) : Type (u + 1)
  /-- Formal inequality relation `lhs ≤ rhs`. -/
  | le (lhs rhs : FrameExpr G) : FrameRel G
  /-- Formal equality relation `lhs = rhs`. -/
  | eq (lhs rhs : FrameExpr G) : FrameRel G

namespace FrameRel
variable {G : Type u}

/-- `FrameRel G` is inhabited by `FrameRel.eq .top .top`. -/
instance instInhabited : Inhabited (FrameRel G) := ⟨.eq .top .top⟩

section CompleteLattice
variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]

/-- Satisfaction of a single `FrameRel G` in `L` under `f : G → L`. -/
def Holds (f : G → L) : FrameRel G → Prop
  | .le a b => a.eval f ≤ b.eval f
  | .eq a b => a.eval f = b.eval f

@[simp, grind =] lemma holds_le (f : G → L) (a b : FrameExpr G) :
    (le a b).Holds f ↔ a.eval f ≤ b.eval f := Iff.rfl

@[simp, grind =] lemma holds_eq (f : G → L) (a b : FrameExpr G) :
    (eq a b).Holds f ↔ a.eval f = b.eval f := Iff.rfl

/-- Frame homomorphisms preserve satisfaction of individual frame relations. -/
theorem Holds.comp {f : G → L} {r : FrameRel G} (hr : r.Holds f) (h : FrameHom L M) :
    r.Holds (h ∘ f) := by
  cases r with
  | le a b => rw [holds_le, ← h.comp_eval, ← h.comp_eval]; exact OrderHomClass.mono h hr
  | eq a b => rw [holds_eq, ← h.comp_eval, ← h.comp_eval, hr]

/-- Satisfaction of all relations in `R : Set (FrameRel G)` under `f : G → L`. -/
def AllHold (f : G → L) (R : Set (FrameRel G)) : Prop := ∀ r ∈ R, r.Holds f

lemma allHold_def (f : G → L) (R : Set (FrameRel G)) : AllHold f R = (∀ r ∈ R, r.Holds f) := rfl

lemma allHold_iff {f : G → L} {R : Set (FrameRel G)} : AllHold f R ↔ ∀ r ∈ R, r.Holds f := Iff.rfl

@[simp] lemma allHold_empty (f : G → L) : AllHold f (∅ : Set (FrameRel G)) :=
  fun _ h ↦ False.elim (Set.notMem_empty _ h)

@[simp, grind =] lemma allHold_singleton {f : G → L} {r : FrameRel G} :
    AllHold f {r} ↔ r.Holds f := Set.forall_mem_singleton

@[simp, grind =] lemma allHold_insert {f : G → L} {r : FrameRel G} {R : Set (FrameRel G)} :
    AllHold f (insert r R) ↔ r.Holds f ∧ AllHold f R := Set.forall_mem_insert

@[simp, grind =] lemma allHold_union {f : G → L} {R₁ R₂ : Set (FrameRel G)} :
    AllHold f (R₁ ∪ R₂) ↔ AllHold f R₁ ∧ AllHold f R₂ := Set.forall_mem_union

@[simp, grind =] lemma allHold_iUnion {ι : Sort*} {f : G → L} {R : ι → Set (FrameRel G)} :
    AllHold f (⋃ i, R i) ↔ ∀ i, AllHold f (R i) := Set.forall_mem_iUnion

@[simp, grind =] lemma allHold_sUnion {f : G → L} {𝒮 : Set (Set (FrameRel G))} :
    AllHold f (⋃₀ 𝒮) ↔ ∀ R ∈ 𝒮, AllHold f R :=
  ⟨fun h R hR r hr ↦ h r ⟨R, hR, hr⟩, fun h _ ⟨R, hR, hr⟩ ↦ h R hR _ hr⟩

/-- `FrameRel.AllHold` is antitone in `R`. -/
theorem AllHold.mono {f : G → L} {R₁ R₂ : Set (FrameRel G)} (hR : R₁ ⊆ R₂)
    (h : AllHold f R₂) : AllHold f R₁ := fun r hr ↦ h r (hR hr)

/-- Frame homomorphisms preserve `FrameRel.AllHold`. -/
theorem AllHold.comp {f : G → L} {R : Set (FrameRel G)} (hf : AllHold f R) (h : FrameHom L M) :
    AllHold (h ∘ f) R := fun r hr ↦ (hf r hr).comp h
end CompleteLattice
end FrameRel

/-! ### Small free frame and universal sublocale quotient -/

/-- Formal finite meet-words on `G : Type u`, realized in `Type u` as `(FreeSemilatSup G)ᵒᵈ`. -/
abbrev FreeInfWord (G : Type u) : Type u := (FreeSemilatSup G)ᵒᵈ

section FreeFrame
variable {G : Type u}

/-- Canonical formal generator word `{g}` in `FreeInfWord G`. -/
def freeInfWordGen (g : G) : FreeInfWord G := OrderDual.toDual (FreeSemilatSup.singleton g)

lemma freeInfWordGen_def (g : G) :
    freeInfWordGen g = OrderDual.toDual (FreeSemilatSup.singleton g) := rfl

/-- Canonical generator lower set `↓{g}` in the free frame `LowerSet (FreeInfWord G)`. -/
def freeFrameGen (g : G) : LowerSet (FreeInfWord G) := LowerSet.Iic (freeInfWordGen g)

lemma freeFrameGen_def (g : G) : freeFrameGen g = LowerSet.Iic (freeInfWordGen g) := rfl

/-- Evaluate a formal meet-word `w : FreeInfWord G` in a meet-semilattice with top `L`. -/
noncomputable def evalFreeInfWord {L : Type*} [SemilatticeInf L] [OrderTop L]
    (f : G → L) (w : FreeInfWord G) : L :=
  OrderDual.ofDual (FreeSemilatSup.lift (S := Lᵒᵈ) (OrderDual.toDual ∘ f) w.ofDual)

private lemma evalFreeInfWord_top {L : Type*} [SemilatticeInf L] [OrderTop L] (f : G → L) :
    evalFreeInfWord f (⊤ : FreeInfWord G) = ⊤ := by
  change OrderDual.ofDual (FreeSemilatSup.lift (S := Lᵒᵈ) (OrderDual.toDual ∘ f) ⊥) = ⊤
  rw [map_bot]; rfl

private lemma evalFreeInfWord_inf {L : Type*} [SemilatticeInf L] [OrderTop L] (f : G → L)
    (v w : FreeInfWord G) :
    evalFreeInfWord f (v ⊓ w) = evalFreeInfWord f v ⊓ evalFreeInfWord f w := by
  change OrderDual.ofDual (FreeSemilatSup.lift (S := Lᵒᵈ) (OrderDual.toDual ∘ f)
    (v.ofDual ⊔ w.ofDual)) = _
  rw [map_sup]; rfl

private lemma evalFreeInfWord_mono {L : Type*} [SemilatticeInf L] [OrderTop L] (f : G → L) :
    Monotone (evalFreeInfWord f) := fun _ _ hvw ↦
  OrderHomClass.mono (FreeSemilatSup.lift (S := Lᵒᵈ) (OrderDual.toDual ∘ f)) hvw

private lemma evalFreeInfWord_gen {L : Type*} [SemilatticeInf L] [OrderTop L] (f : G → L)
    (g : G) : evalFreeInfWord f (freeInfWordGen g) = f g := by
  change OrderDual.ofDual (FreeSemilatSup.lift (S := Lᵒᵈ) (OrderDual.toDual ∘ f)
    (FreeSemilatSup.singleton g)) = f g
  rw [FreeSemilatSup.lift_singleton]; rfl

private lemma lowerSet_Iic_eq_finset_inf_freeFrameGen (w : FreeInfWord G) :
    LowerSet.Iic w = w.ofDual.toFinset.inf freeFrameGen := by
  refine SetLike.ext fun u ↦ ?_
  rw [Finset.inf_eq_iInf, LowerSet.mem_Iic_iff, LowerSet.mem_iInf_iff]
  refine ⟨fun h g ↦ LowerSet.mem_iInf_iff.mpr fun hg ↦ ?_, fun h g hg ↦ ?_⟩
  · rw [freeFrameGen_def, LowerSet.mem_Iic_iff]
    exact FreeSemilatSup.singleton_le_iff.mpr (h (FreeSemilatSup.mem_toFinset.mp hg))
  · have hu := LowerSet.mem_iInf_iff.mp (h g) (FreeSemilatSup.mem_toFinset.mpr hg)
    rw [freeFrameGen_def, LowerSet.mem_Iic_iff] at hu
    exact FreeSemilatSup.singleton_le_iff.mp hu

/-- Universal frame homomorphism out of `LowerSet (FreeInfWord G)` into any frame `L`. -/
noncomputable def freeFrameLift {L : Type*} [Order.Frame L] (f : G → L) :
    FrameHom (LowerSet (FreeInfWord G)) L where
  toFun I := ⨆ w ∈ (I : Set (FreeInfWord G)), evalFreeInfWord f w
  map_inf' I J := by
    refine le_antisymm (iSup₂_le fun w hw ↦ le_inf (le_biSup _ hw.1) (le_biSup _ hw.2)) ?_
    rw [iSup₂_inf_eq]; refine iSup₂_le fun v hv ↦ ?_
    rw [inf_iSup₂_eq]; refine iSup₂_le fun w hw ↦ ?_
    rw [← evalFreeInfWord_inf]
    exact le_biSup (evalFreeInfWord f) ⟨I.lower inf_le_left hv, J.lower inf_le_right hw⟩
  map_top' := by
    exact eq_top_iff.mpr <|
      (evalFreeInfWord_top f).symm.trans_le (le_biSup (evalFreeInfWord f) LowerSet.mem_top)
  map_sSup' 𝒮 := by
    refine le_antisymm (iSup₂_le fun w hw ↦ ?_) (sSup_le ?_)
    · obtain ⟨I, hI, hwI⟩ := LowerSet.mem_sSup_iff.mp hw
      exact le_sSup_of_le (Set.mem_image_of_mem _ hI) (le_biSup (evalFreeInfWord f) hwI)
    · rintro _ ⟨I, hI, rfl⟩
      exact iSup₂_le fun w hwI ↦
        le_biSup (evalFreeInfWord f) (LowerSet.mem_sSup_iff.mpr ⟨I, hI, hwI⟩)

@[simp, grind =] lemma freeFrameLift_gen {L : Type*} [Order.Frame L] (f : G → L) (g : G) :
    freeFrameLift f (freeFrameGen g) = f g := by
  refine le_antisymm (iSup₂_le fun w hw ↦ (evalFreeInfWord_mono f hw).trans_eq
    (evalFreeInfWord_gen f g)) ?_
  have hmem : freeInfWordGen g ∈ (freeFrameGen g : Set (FreeInfWord G)) :=
    LowerSet.mem_Iic_iff.mpr le_rfl
  exact (evalFreeInfWord_gen f g).symm.trans_le (le_biSup (evalFreeInfWord f) hmem)

/-- Uniqueness of frame homomorphisms out of `LowerSet (FreeInfWord G)`. -/
theorem freeFrame_hom_ext {L : Type*} [Order.Frame L]
    {h₁ h₂ : FrameHom (LowerSet (FreeInfWord G)) L}
    (H : ∀ g : G, h₁ (freeFrameGen g) = h₂ (freeFrameGen g)) : h₁ = h₂ := by
  have hIic : ∀ w : FreeInfWord G, h₁ (LowerSet.Iic w) = h₂ (LowerSet.Iic w) := fun w ↦ by
    rw [lowerSet_Iic_eq_finset_inf_freeFrameGen, map_finset_inf, map_finset_inf]
    exact Finset.inf_congr rfl fun g _ ↦ H g
  ext I
  have hI : I = ⨆ w ∈ (I : Set (FreeInfWord G)), LowerSet.Iic w :=
    SetLike.ext fun u ↦ by
      rw [LowerSet.mem_iSup₂_iff]
      exact ⟨fun hu ↦ ⟨u, hu, LowerSet.mem_Iic_iff.mpr le_rfl⟩,
        fun ⟨w, hw, huw⟩ ↦ I.lower (LowerSet.mem_Iic_iff.mp huw) hw⟩
  conv_lhs => rw [hI]
  conv_rhs => rw [hI]
  simp only [map_iSup, hIic]
end FreeFrame

section QuotientSublocale
variable {F₀ L : Type*} [Order.Frame F₀] [Order.Frame L]

/-- Universal sublocale of `F₀` forcing `p.1 ≤ p.2` for all `p ∈ P`, with carrier
`{x : F₀ | ∀ p ∈ P, ∀ c : F₀, p.2 ⊓ c ≤ x → p.1 ⊓ c ≤ x}`. -/
def quotientSublocale (P : Set (F₀ × F₀)) : Sublocale F₀ where
  carrier := {x : F₀ | ∀ p ∈ P, ∀ c : F₀, p.2 ⊓ c ≤ x → p.1 ⊓ c ≤ x}
  sInf_mem' s hs p hp c hle := le_sInf fun y hy ↦ hs hy p hp c (hle.trans (sInf_le hy))
  himp_mem' a b hb p hp c hle := by
    rw [le_himp_iff, inf_assoc] at hle ⊢; exact hb p hp (c ⊓ a) hle

@[simp, grind =] lemma mem_quotientSublocale {P : Set (F₀ × F₀)} {x : F₀} :
    x ∈ quotientSublocale P ↔ ∀ p ∈ P, ∀ c : F₀, p.2 ⊓ c ≤ x → p.1 ⊓ c ≤ x := Iff.rfl

/-- `(quotientSublocale P).restrict` forces `p.1 ≤ p.2` for every `p ∈ P`. -/
theorem restrict_quotientSublocale_le {P : Set (F₀ × F₀)} {p : F₀ × F₀} (hp : p ∈ P) :
    (quotientSublocale P).restrict p.1 ≤ (quotientSublocale P).restrict p.2 := by
  rw [(quotientSublocale P).giRestrict.gc]
  have hmem := ((quotientSublocale P).restrict p.2).2
  have hle : p.2 ⊓ ⊤ ≤ ((quotientSublocale P).restrict p.2 : F₀) := by
    rw [inf_top_eq]; exact (quotientSublocale P).giRestrict.gc.le_u_l p.2
  simpa only [inf_top_eq] using hmem p hp ⊤ hle

private lemma rightAdjoint_mem_quotientSublocale {P : Set (F₀ × F₀)} {h : FrameHom F₀ L}
    (hP : ∀ p ∈ P, h p.1 ≤ h p.2) (y : L) : h.rightAdjoint y ∈ quotientSublocale P := by
  intro p hp c hle; rw [h.le_rightAdjoint_iff, map_inf] at hle ⊢
  exact (inf_le_inf_right (h c) (hP p hp)).trans hle

private lemma apply_coe_restrict_quotientSublocale {P : Set (F₀ × F₀)} {h : FrameHom F₀ L}
    (hP : ∀ p ∈ P, h p.1 ≤ h p.2) (x : F₀) :
    h ((quotientSublocale P).restrict x : F₀) = h x := by
  refine le_antisymm ?_ (OrderHomClass.mono h ((quotientSublocale P).giRestrict.gc.le_u_l x))
  rw [← h.le_rightAdjoint_iff]
  let t : quotientSublocale P := ⟨h.rightAdjoint (h x), rightAdjoint_mem_quotientSublocale hP (h x)⟩
  change ((quotientSublocale P).restrict x : F₀) ≤ (t : F₀)
  rw [Subtype.coe_le_coe, (quotientSublocale P).giRestrict.gc]; exact h.le_rightAdjoint_apply x

/-- Universal factorization of `h : FrameHom F₀ L` across `(quotientSublocale P).restrict`. -/
def quotientSublocaleLift {P : Set (F₀ × F₀)} (h : FrameHom F₀ L)
    (hP : ∀ p ∈ P, h p.1 ≤ h p.2) : FrameHom (quotientSublocale P) L where
  toFun s := h (s : F₀)
  map_inf' a b := by exact map_inf h (a : F₀) (b : F₀)
  map_top' := by exact map_top h
  map_sSup' U := by
    have hsSup : sSup U = (quotientSublocale P).restrict (sSup (Subtype.val '' U)) := by
      rw [map_sSup, ← Set.image_comp]
      have hid : ((quotientSublocale P).restrict ∘ Subtype.val) '' U = U := by
        ext s; simp only [Set.mem_image, Function.comp_apply]
        exact ⟨by rintro ⟨u, hu, rfl⟩; rwa [(quotientSublocale P).giRestrict.l_u_eq u],
          fun hs ↦ ⟨s, hs, (quotientSublocale P).giRestrict.l_u_eq s⟩⟩
      rw [hid]
    rw [hsSup, apply_coe_restrict_quotientSublocale hP, map_sSup, Set.image_image]

@[simp, grind =] lemma quotientSublocaleLift_restrict {P : Set (F₀ × F₀)} (h : FrameHom F₀ L)
    (hP : ∀ p ∈ P, h p.1 ≤ h p.2) (x : F₀) :
    quotientSublocaleLift h hP ((quotientSublocale P).restrict x) = h x :=
  apply_coe_restrict_quotientSublocale hP x

/-- Uniqueness of frame homomorphisms out of `quotientSublocale P`. -/
theorem quotientSublocale_hom_ext {P : Set (F₀ × F₀)}
    {k₁ k₂ : FrameHom (quotientSublocale P) L}
    (H : ∀ x : F₀, k₁ ((quotientSublocale P).restrict x) = k₂ ((quotientSublocale P).restrict x)) :
    k₁ = k₂ := by ext s; rw [← (quotientSublocale P).giRestrict.l_u_eq s, H]
end QuotientSublocale

/-! ### Presented frames in `Type u` and universal property -/

/-- Inequality pairs in `LowerSet (FreeInfWord G)` induced by `R : Set (FrameRel G)`. -/
def presentedFramePairs {G : Type u} (R : Set (FrameRel G)) :
    Set (LowerSet (FreeInfWord G) × LowerSet (FreeInfWord G)) :=
  {p | (∃ a b : FrameExpr G, FrameRel.le a b ∈ R ∧
          p = (a.eval freeFrameGen, b.eval freeFrameGen)) ∨
        (∃ a b : FrameExpr G, FrameRel.eq a b ∈ R ∧
          (p = (a.eval freeFrameGen, b.eval freeFrameGen) ∨
            p = (b.eval freeFrameGen, a.eval freeFrameGen)))}

/-- The frame presented in `Type u` by a generator type `G : Type u` and `R : Set (FrameRel G)`. -/
def PresentedFrame {G : Type u} (R : Set (FrameRel G)) : Type u :=
  quotientSublocale (presentedFramePairs R)

namespace PresentedFrame
section General
variable {G : Type u}

/-- Canonical `Order.Frame` structure on `PresentedFrame R`. -/
instance instFrame (R : Set (FrameRel G)) : Order.Frame (PresentedFrame R) :=
  Sublocale.carrier.instFrame (S := quotientSublocale (presentedFramePairs R))

/-- `PresentedFrame R` is inhabited by `⊥`. -/
instance instInhabited (R : Set (FrameRel G)) : Inhabited (PresentedFrame R) := ⟨⊥⟩

/-- Canonical quotient frame homomorphism from `LowerSet (FreeInfWord G)` onto `PresentedFrame R`.
-/
def quotientHom (R : Set (FrameRel G)) :
    FrameHom (LowerSet (FreeInfWord G)) (PresentedFrame R) :=
  (quotientSublocale (presentedFramePairs R)).restrict

/-- Canonical generator map `G → PresentedFrame R`. -/
def gen (R : Set (FrameRel G)) (g : G) : PresentedFrame R := quotientHom R (freeFrameGen g)

/-- All defining relations `R` hold on `PresentedFrame.gen R`. -/
theorem allHold_gen (R : Set (FrameRel G)) : FrameRel.AllHold (gen R) R := by
  intro r hr
  have hq : gen R = quotientHom R ∘ freeFrameGen := rfl
  cases r with
  | le a b =>
    rw [FrameRel.holds_le, hq, ← (quotientHom R).comp_eval, ← (quotientHom R).comp_eval]
    exact restrict_quotientSublocale_le (P := presentedFramePairs R)
      (p := (a.eval freeFrameGen, b.eval freeFrameGen)) (Or.inl ⟨a, b, hr, rfl⟩)
  | eq a b =>
    rw [FrameRel.holds_eq, hq, ← (quotientHom R).comp_eval, ← (quotientHom R).comp_eval]
    exact le_antisymm
      (restrict_quotientSublocale_le (P := presentedFramePairs R)
        (p := (a.eval freeFrameGen, b.eval freeFrameGen)) (Or.inr ⟨a, b, hr, Or.inl rfl⟩))
      (restrict_quotientSublocale_le (P := presentedFramePairs R)
        (p := (b.eval freeFrameGen, a.eval freeFrameGen)) (Or.inr ⟨a, b, hr, Or.inr rfl⟩))

/-- Universal lift of `f : G → L` satisfying `R` to `FrameHom (PresentedFrame R) L`. -/
noncomputable def lift {L : Type*} [Order.Frame L] {R : Set (FrameRel G)}
    (f : G → L) (hf : FrameRel.AllHold f R) : FrameHom (PresentedFrame R) L :=
  quotientSublocaleLift (P := presentedFramePairs R) (freeFrameLift f) <| by
    have hcomp : (freeFrameLift f ∘ freeFrameGen) = f := funext (freeFrameLift_gen f)
    rintro p (⟨a, b, hab, rfl⟩ | ⟨a, b, hab, rfl | rfl⟩) <;> dsimp only <;>
      rw [(freeFrameLift f).comp_eval, (freeFrameLift f).comp_eval, hcomp]
    · exact hf _ hab
    · exact (hf _ hab).le
    · exact (hf _ hab).ge

@[simp, grind =] lemma lift_gen {L : Type*} [Order.Frame L] {R : Set (FrameRel G)}
    (f : G → L) (hf : FrameRel.AllHold f R) (g : G) :
    lift f hf (gen R g) = f g :=
  (quotientSublocaleLift_restrict (P := presentedFramePairs R) (freeFrameLift f) _
    (freeFrameGen g)).trans (freeFrameLift_gen f g)

/-- Two frame homomorphisms out of `PresentedFrame R` are equal if they agree on all generators. -/
theorem hom_ext {L : Type*} [Order.Frame L] {R : Set (FrameRel G)}
    {h₁ h₂ : FrameHom (PresentedFrame R) L}
    (H : ∀ g : G, h₁ (gen R g) = h₂ (gen R g)) : h₁ = h₂ := by
  have hq : h₁.comp (quotientHom R) = h₂.comp (quotientHom R) := freeFrame_hom_ext H
  exact quotientSublocale_hom_ext (P := presentedFramePairs R) (k₁ := h₁) (k₂ := h₂)
    fun x ↦ DFunLike.congr_fun hq x

@[simp] lemma lift_comp_gen {L : Type*} [Order.Frame L] {R : Set (FrameRel G)}
    (h : FrameHom (PresentedFrame R) L) :
    lift (fun g ↦ h (gen R g)) ((allHold_gen R).comp h) = h := hom_ext fun g ↦ lift_gen _ _ g

/-- Universal-property equivalence `FrameHom (PresentedFrame R) L ≃ {f : G → L // AllHold f R}`. -/
noncomputable def liftEquiv (R : Set (FrameRel G)) (L : Type*) [Order.Frame L] :
    FrameHom (PresentedFrame R) L ≃ {f : G → L // FrameRel.AllHold f R} where
  toFun h := ⟨fun g ↦ h (gen R g), (allHold_gen R).comp h⟩
  invFun f := lift f.1 f.2
  left_inv h := by exact lift_comp_gen h
  right_inv f := by exact Subtype.ext (funext fun g ↦ lift_gen f.1 f.2 g)

@[simp, grind =] lemma liftEquiv_apply {L : Type*} [Order.Frame L] (R : Set (FrameRel G))
    (h : FrameHom (PresentedFrame R) L) (g : G) :
    (liftEquiv R L h : G → L) g = h (gen R g) := rfl

@[simp, grind =] lemma liftEquiv_symm_apply {L : Type*} [Order.Frame L] (R : Set (FrameRel G))
    (f : {f : G → L // FrameRel.AllHold f R}) : (liftEquiv R L).symm f = lift f.1 f.2 := rfl

/-- Canonical quotient frame homomorphism induced by `R₁ ⊆ R₂`. -/
noncomputable def ofSubset {R₁ R₂ : Set (FrameRel G)} (h : R₁ ⊆ R₂) :
    FrameHom (PresentedFrame R₁) (PresentedFrame R₂) := lift (gen R₂) ((allHold_gen R₂).mono h)

@[simp, grind =] lemma ofSubset_gen {R₁ R₂ : Set (FrameRel G)} (h : R₁ ⊆ R₂) (g : G) :
    ofSubset h (gen R₁ g) = gen R₂ g := lift_gen _ _ g

/-- Relation sets `R₁, R₂` having the same `Type u`-frame models present isomorphic frames. -/
noncomputable def orderIsoOfAllHoldIff {R₁ R₂ : Set (FrameRel G)}
    (h : ∀ {L : Type u} [Order.Frame L] (f : G → L),
      FrameRel.AllHold f R₁ ↔ FrameRel.AllHold f R₂) :
    PresentedFrame R₁ ≃o PresentedFrame R₂ :=
  OrderIso.ofHomInv
    (OrderHom.ofClass (lift (gen R₂) (by exact (h (gen R₂)).mpr (allHold_gen R₂))))
    (OrderHom.ofClass (lift (gen R₁) (by exact (h (gen R₁)).mp (allHold_gen R₁))))
    (by
      ext y
      have hφψ : (lift (gen R₂) ((h (gen R₂)).mpr (allHold_gen R₂))).comp
          (lift (gen R₁) ((h (gen R₁)).mp (allHold_gen R₁))) = FrameHom.id _ :=
        hom_ext fun g ↦ by simp
      exact DFunLike.congr_fun hφψ y)
    (by
      ext x
      have hψφ : (lift (gen R₁) ((h (gen R₁)).mp (allHold_gen R₁))).comp
          (lift (gen R₂) ((h (gen R₂)).mpr (allHold_gen R₂))) = FrameHom.id _ :=
        hom_ext fun g ↦ by simp
      exact DFunLike.congr_fun hψφ x)

@[simp, grind =] lemma orderIsoOfAllHoldIff_gen {R₁ R₂ : Set (FrameRel G)}
    (h : ∀ {L : Type u} [Order.Frame L] (f : G → L),
      FrameRel.AllHold f R₁ ↔ FrameRel.AllHold f R₂) (g : G) :
    orderIsoOfAllHoldIff h (gen R₁ g) = gen R₂ g :=
  lift_gen (gen R₂) ((h (gen R₂)).mpr (allHold_gen R₂)) g

@[simp, grind =] lemma orderIsoOfAllHoldIff_symm_gen {R₁ R₂ : Set (FrameRel G)}
    (h : ∀ {L : Type u} [Order.Frame L] (f : G → L),
      FrameRel.AllHold f R₁ ↔ FrameRel.AllHold f R₂) (g : G) :
    (orderIsoOfAllHoldIff h).symm (gen R₂ g) = gen R₁ g :=
  lift_gen (gen R₁) ((h (gen R₁)).mp (allHold_gen R₁)) g
end General
end PresentedFrame

/-! ### Structured relation sets and countably presented frames -/

section PosetFrameRels
/-- Formal frame inequalities `.le (.gen a) (.gen b)` for `a ≤ b` in a preorder `G`. -/
def posetFrameRels (G : Type u) [Preorder G] : Set (FrameRel G) :=
  {r | ∃ a b : G, a ≤ b ∧ r = .le (.gen a) (.gen b)}

lemma posetFrameRels_def (G : Type u) [Preorder G] :
    posetFrameRels G = {r | ∃ a b : G, a ≤ b ∧ r = .le (.gen a) (.gen b)} := rfl

@[simp, grind =] lemma mem_posetFrameRels {G : Type u} [Preorder G] {r : FrameRel G} :
    r ∈ posetFrameRels G ↔ ∃ a b : G, a ≤ b ∧ r = .le (.gen a) (.gen b) := Iff.rfl

/-- `posetFrameRels G` holds under `f : G → L` if and only if `f` is monotone. -/
@[simp, grind =] theorem FrameRel.allHold_posetFrameRels_iff {G : Type u} [Preorder G]
    {L : Type*} [CompleteLattice L] {f : G → L} :
    FrameRel.AllHold f (posetFrameRels G) ↔ Monotone f where
  mp h _ _ hab := h _ ⟨_, _, hab, rfl⟩
  mpr hf _ := by rintro ⟨a, b, hab, rfl⟩; exact hf hab

/-- For a countable preorder `G`, `posetFrameRels G` is countable. -/
theorem countable_posetFrameRels (G : Type u) [Preorder G] [Countable G] :
    (posetFrameRels G).Countable := by
  refine ((Set.countable_univ : (Set.univ : Set {p : G × G // p.1 ≤ p.2}).Countable).image
    (fun p ↦ FrameRel.le (.gen p.1.1) (.gen p.1.2))).mono ?_
  rintro _ ⟨a, b, hab, rfl⟩; exact ⟨⟨(a, b), hab⟩, Set.mem_univ _, rfl⟩
end PosetFrameRels

section InfTopFrameRels
/-- Formal frame equalities encoding preservation of `⊤` and binary `⊓` on `G`. -/
def infTopFrameRels (G : Type u) [SemilatticeInf G] [OrderTop G] : Set (FrameRel G) :=
  {.eq .top (.gen ⊤)} ∪ {r | ∃ a b : G, r = .eq (.inf (.gen a) (.gen b)) (.gen (a ⊓ b))}

lemma infTopFrameRels_def (G : Type u) [SemilatticeInf G] [OrderTop G] :
    infTopFrameRels G =
      {.eq .top (.gen ⊤)} ∪ {r | ∃ a b : G, r = .eq (.inf (.gen a) (.gen b)) (.gen (a ⊓ b))} := rfl

/-- `infTopFrameRels G` holds under `f : G → L` iff `f` preserves `⊤` and binary `⊓`. -/
@[simp, grind =] theorem FrameRel.allHold_infTopFrameRels_iff {G : Type u}
    [SemilatticeInf G] [OrderTop G] {L : Type*} [CompleteLattice L] {f : G → L} :
    FrameRel.AllHold f (infTopFrameRels G) ↔ f ⊤ = ⊤ ∧ ∀ a b : G, f (a ⊓ b) = f a ⊓ f b where
  mp h := by
    rw [infTopFrameRels_def, allHold_union, allHold_singleton, holds_eq] at h
    exact ⟨h.1.symm, fun a b ↦ (h.2 _ ⟨a, b, rfl⟩).symm⟩
  mpr := by
    rintro ⟨htop, hinf⟩; rw [infTopFrameRels_def, allHold_union, allHold_singleton, holds_eq]
    exact ⟨htop.symm, by rintro _ ⟨a, b, rfl⟩; exact (hinf a b).symm⟩

/-- Any map `f : G → L` satisfying `infTopFrameRels G` is monotone. -/
theorem FrameRel.AllHold.monotone_of_infTopFrameRels {G : Type u} [SemilatticeInf G] [OrderTop G]
    {L : Type*} [CompleteLattice L] {f : G → L} (h : FrameRel.AllHold f (infTopFrameRels G)) :
    Monotone f := by
  obtain ⟨_, hinf⟩ := FrameRel.allHold_infTopFrameRels_iff.mp h
  intro a b hab; rw [← inf_eq_left.mpr hab, hinf]; exact inf_le_right

/-- For a countable meet-semilattice with top `G`, `infTopFrameRels G` is countable. -/
theorem countable_infTopFrameRels (G : Type u) [SemilatticeInf G] [OrderTop G] [Countable G] :
    (infTopFrameRels G).Countable := by
  refine (Set.countable_singleton _).union ?_
  refine ((Set.countable_univ : (Set.univ : Set (G × G)).Countable).image
    (fun p ↦ FrameRel.eq (.inf (.gen p.1) (.gen p.2)) (.gen (p.1 ⊓ p.2)))).mono ?_
  rintro _ ⟨a, b, rfl⟩; exact ⟨(a, b), Set.mem_univ _, rfl⟩
end InfTopFrameRels

section SupBotFrameRels
/-- Formal frame equalities encoding preservation of `⊥` and binary `⊔` on `G`. -/
def supBotFrameRels (G : Type u) [SemilatticeSup G] [OrderBot G] : Set (FrameRel G) :=
  {.eq .bot (.gen ⊥)} ∪ {r | ∃ a b : G, r = .eq (.sup (.gen a) (.gen b)) (.gen (a ⊔ b))}

lemma supBotFrameRels_def (G : Type u) [SemilatticeSup G] [OrderBot G] :
    supBotFrameRels G =
      {.eq .bot (.gen ⊥)} ∪ {r | ∃ a b : G, r = .eq (.sup (.gen a) (.gen b)) (.gen (a ⊔ b))} := rfl

/-- `supBotFrameRels G` holds under `f : G → L` iff `f` preserves `⊥` and binary `⊔`. -/
@[simp, grind =] theorem FrameRel.allHold_supBotFrameRels_iff {G : Type u}
    [SemilatticeSup G] [OrderBot G] {L : Type*} [CompleteLattice L] {f : G → L} :
    FrameRel.AllHold f (supBotFrameRels G) ↔ f ⊥ = ⊥ ∧ ∀ a b : G, f (a ⊔ b) = f a ⊔ f b where
  mp h := by
    rw [supBotFrameRels_def, allHold_union, allHold_singleton, holds_eq] at h
    exact ⟨h.1.symm, fun a b ↦ (h.2 _ ⟨a, b, rfl⟩).symm⟩
  mpr := by
    rintro ⟨hbot, hsup⟩; rw [supBotFrameRels_def, allHold_union, allHold_singleton, holds_eq]
    exact ⟨hbot.symm, by rintro _ ⟨a, b, rfl⟩; exact (hsup a b).symm⟩

/-- Any map `f : G → L` satisfying `supBotFrameRels G` is monotone. -/
theorem FrameRel.AllHold.monotone_of_supBotFrameRels {G : Type u} [SemilatticeSup G] [OrderBot G]
    {L : Type*} [CompleteLattice L] {f : G → L} (h : FrameRel.AllHold f (supBotFrameRels G)) :
    Monotone f := by
  obtain ⟨_, hsup⟩ := FrameRel.allHold_supBotFrameRels_iff.mp h
  intro a b hab; rw [← sup_eq_right.mpr hab, hsup]; exact le_sup_left

/-- For a countable join-semilattice with bottom `G`, `supBotFrameRels G` is countable. -/
theorem countable_supBotFrameRels (G : Type u) [SemilatticeSup G] [OrderBot G] [Countable G] :
    (supBotFrameRels G).Countable := by
  refine (Set.countable_singleton _).union ?_
  refine ((Set.countable_univ : (Set.univ : Set (G × G)).Countable).image
    (fun p ↦ FrameRel.eq (.sup (.gen p.1) (.gen p.2)) (.gen (p.1 ⊔ p.2)))).mono ?_
  rintro _ ⟨a, b, rfl⟩; exact ⟨(a, b), Set.mem_univ _, rfl⟩
end SupBotFrameRels

section BddLatticeFrameRels
/-- Formal frame equalities encoding preservation of `⊤`, `⊥`, `⊓`, and `⊔` on `G`. -/
def bddLatticeFrameRels (G : Type u) [Lattice G] [BoundedOrder G] : Set (FrameRel G) :=
  infTopFrameRels G ∪ supBotFrameRels G

lemma bddLatticeFrameRels_def (G : Type u) [Lattice G] [BoundedOrder G] :
    bddLatticeFrameRels G = infTopFrameRels G ∪ supBotFrameRels G := rfl

/-- `bddLatticeFrameRels G` holds under `f : G → L` iff `f` preserves `⊤`, `⊓`, `⊥`, and `⊔`. -/
@[simp, grind =] theorem FrameRel.allHold_bddLatticeFrameRels_iff {G : Type u}
    [Lattice G] [BoundedOrder G] {L : Type*} [CompleteLattice L] {f : G → L} :
    FrameRel.AllHold f (bddLatticeFrameRels G) ↔
      (f ⊤ = ⊤ ∧ ∀ a b : G, f (a ⊓ b) = f a ⊓ f b) ∧
        (f ⊥ = ⊥ ∧ ∀ a b : G, f (a ⊔ b) = f a ⊔ f b) := by
  rw [bddLatticeFrameRels_def, allHold_union, allHold_infTopFrameRels_iff,
    allHold_supBotFrameRels_iff]

/-- Any map `f : G → L` satisfying `bddLatticeFrameRels G` is monotone. -/
theorem FrameRel.AllHold.monotone_of_bddLatticeFrameRels {G : Type u} [Lattice G] [BoundedOrder G]
    {L : Type*} [CompleteLattice L] {f : G → L} (h : FrameRel.AllHold f (bddLatticeFrameRels G)) :
    Monotone f := (h.mono Set.subset_union_left).monotone_of_infTopFrameRels

/-- For a countable bounded lattice `G`, `bddLatticeFrameRels G` is countable. -/
theorem countable_bddLatticeFrameRels (G : Type u) [Lattice G] [BoundedOrder G] [Countable G] :
    (bddLatticeFrameRels G).Countable :=
  (countable_infTopFrameRels G).union (countable_supBotFrameRels G)
end BddLatticeFrameRels

section CountablyPresented
/-- A frame `L : Type u` is countably presented if it is order-isomorphic to `PresentedFrame R` for
some countable `G : Type u` and countable `R : Set (FrameRel G)`. -/
def IsCountablyPresentedFrame (L : Type u) [Order.Frame L] : Prop :=
  ∃ (G : Type u) (_ : Countable G) (R : Set (FrameRel G)),
    R.Countable ∧ Nonempty (L ≃o PresentedFrame R)

lemma isCountablyPresentedFrame_def (L : Type u) [Order.Frame L] :
    IsCountablyPresentedFrame L =
      (∃ (G : Type u) (_ : Countable G) (R : Set (FrameRel G)),
        R.Countable ∧ Nonempty (L ≃o PresentedFrame R)) := rfl

@[simp, grind =] lemma isCountablyPresentedFrame_iff {L : Type u} [Order.Frame L] :
    IsCountablyPresentedFrame L ↔
      ∃ (G : Type u) (_ : Countable G) (R : Set (FrameRel G)),
        R.Countable ∧ Nonempty (L ≃o PresentedFrame R) := Iff.rfl

/-- Any frame presented by countable relations on a countable generator type is countably presented.
-/
theorem isCountablyPresentedFrame_presentedFrame {G : Type u} [Countable G]
    {R : Set (FrameRel G)} (hR : R.Countable) :
    IsCountablyPresentedFrame (PresentedFrame R) := ⟨G, inferInstance, R, hR, ⟨OrderIso.refl _⟩⟩

/-- Transfer of `IsCountablyPresentedFrame` across an order isomorphism in `Type u`. -/
theorem IsCountablyPresentedFrame.of_orderIso {L M : Type u} [Order.Frame L] [Order.Frame M]
    (hL : IsCountablyPresentedFrame L) (e : L ≃o M) : IsCountablyPresentedFrame M := by
  obtain ⟨G, hG, R, hR, ⟨eL⟩⟩ := hL; exact ⟨G, hG, R, hR, ⟨e.symm.trans eL⟩⟩

/-- Order-isomorphic frames in `Type u` are simultaneously countably presented. -/
theorem isCountablyPresentedFrame_congr {L M : Type u} [Order.Frame L] [Order.Frame M]
    (e : L ≃o M) : IsCountablyPresentedFrame L ↔ IsCountablyPresentedFrame M :=
  ⟨fun h ↦ h.of_orderIso e, fun h ↦ h.of_orderIso e.symm⟩
end CountablyPresented

/-! ### Suplattice presentations -/

/-- A formal suplattice relation `(S, T)` over `G : Type u`, representing
`(⨆ a ∈ S, f a) ≤ (⨆ b ∈ T, f b)`. -/
abbrev SupRel (G : Type u) : Type u := Set G × Set G

namespace SupRel
variable {G : Type u}

section CompleteLattice
variable {M N : Type*} [CompleteLattice M] [CompleteLattice N]

/-- Satisfaction of a formal suplattice relation `r : SupRel G` in `M` under `f : G → M`. -/
def Holds (f : G → M) (r : SupRel G) : Prop := (⨆ a ∈ r.1, f a) ≤ (⨆ b ∈ r.2, f b)

lemma holds_def (f : G → M) (r : SupRel G) : Holds f r = ((⨆ a ∈ r.1, f a) ≤ (⨆ b ∈ r.2, f b)) :=
  rfl

@[simp, grind =] lemma holds_iff {f : G → M} {r : SupRel G} :
    Holds f r ↔ (⨆ a ∈ r.1, f a) ≤ (⨆ b ∈ r.2, f b) := Iff.rfl

/-- Join-preserving maps (`sSupHom`) preserve satisfaction of suplattice relations. -/
theorem Holds.comp {f : G → M} {r : SupRel G} (hr : Holds f r) (h : sSupHom M N) :
    Holds (h ∘ f) r := by
  rw [holds_iff]
  calc ⨆ a ∈ r.1, h (f a)
    _ = h (⨆ a ∈ r.1, f a) := by simp only [map_iSup]
    _ ≤ h (⨆ b ∈ r.2, f b) := OrderHomClass.mono h hr
    _ = ⨆ b ∈ r.2, h (f b) := by simp only [map_iSup]

/-- Satisfaction of all suplattice relations in `R : Set (SupRel G)` under `f : G → M`. -/
def AllHold (f : G → M) (R : Set (SupRel G)) : Prop := ∀ r ∈ R, Holds f r

lemma allHold_def (f : G → M) (R : Set (SupRel G)) : AllHold f R = (∀ r ∈ R, Holds f r) := rfl

lemma allHold_iff {f : G → M} {R : Set (SupRel G)} : AllHold f R ↔ ∀ r ∈ R, Holds f r := Iff.rfl

@[simp] lemma allHold_empty (f : G → M) : AllHold f (∅ : Set (SupRel G)) :=
  fun _ h ↦ False.elim (Set.notMem_empty _ h)

@[simp, grind =] lemma allHold_singleton {f : G → M} {r : SupRel G} :
    AllHold f {r} ↔ Holds f r := Set.forall_mem_singleton

@[simp, grind =] lemma allHold_insert {f : G → M} {r : SupRel G} {R : Set (SupRel G)} :
    AllHold f (insert r R) ↔ Holds f r ∧ AllHold f R := Set.forall_mem_insert

@[simp, grind =] lemma allHold_union {f : G → M} {R₁ R₂ : Set (SupRel G)} :
    AllHold f (R₁ ∪ R₂) ↔ AllHold f R₁ ∧ AllHold f R₂ := Set.forall_mem_union

/-- Join-preserving maps (`sSupHom`) preserve `SupRel.AllHold`. -/
theorem AllHold.comp {f : G → M} {R : Set (SupRel G)} (hf : AllHold f R) (h : sSupHom M N) :
    AllHold (h ∘ f) R := fun r hr ↦ (hf r hr).comp h
end CompleteLattice

/-- Translate `r : SupRel G` into a formal frame inequality in `FrameRel G`. -/
def toFrameRel (r : SupRel G) : FrameRel G :=
  .le (.iSup fun a : r.1 ↦ .gen a.1) (.iSup fun b : r.2 ↦ .gen b.1)

lemma toFrameRel_def (r : SupRel G) :
    toFrameRel r = .le (.iSup fun a : r.1 ↦ .gen a.1) (.iSup fun b : r.2 ↦ .gen b.1) := rfl

@[simp, grind =] lemma holds_toFrameRel_iff {M : Type*} [CompleteLattice M] {f : G → M}
    {r : SupRel G} : (toFrameRel r).Holds f ↔ Holds f r := by
  simp only [toFrameRel_def, FrameRel.holds_le, FrameExpr.eval_iSup, FrameExpr.eval_gen,
    iSup_subtype, holds_iff]

/-- Translate a set of suplattice relations `R : Set (SupRel G)` into `Set (FrameRel G)`. -/
def toFrameRels (R : Set (SupRel G)) : Set (FrameRel G) := toFrameRel '' R

lemma toFrameRels_def (R : Set (SupRel G)) : toFrameRels R = toFrameRel '' R := rfl

/-- Countability of `SupRel.toFrameRels R` from countability of `R`. -/
theorem countable_toFrameRels {R : Set (SupRel G)} (hR : R.Countable) :
    (toFrameRels R).Countable := hR.image toFrameRel
end SupRel

/-- `SupRel.toFrameRels R` holds in a complete lattice iff `SupRel.AllHold f R` holds. -/
@[simp, grind =] theorem FrameRel.allHold_toFrameRels_iff {G : Type u} {M : Type*}
    [CompleteLattice M] {f : G → M} {R : Set (SupRel G)} :
    FrameRel.AllHold f (SupRel.toFrameRels R) ↔ SupRel.AllHold f R := by
  rw [FrameRel.allHold_iff, SupRel.toFrameRels_def, Set.forall_mem_image, SupRel.allHold_iff]
  exact forall₂_congr fun _ _ ↦ SupRel.holds_toFrameRel_iff

/-- The suplattice (complete join-semilattice) presented in `Type u` by a preorder `G : Type u` and
relations `R : Set (SupRel G)`, realized as the subtype of `R`-closed lower sets of `G`. -/
abbrev PresentedSuplattice {G : Type u} [Preorder G] (R : Set (SupRel G)) : Type u :=
  {I : LowerSet G // ∀ r ∈ R, r.2 ⊆ (I : Set G) → r.1 ⊆ (I : Set G)}

namespace PresentedSuplattice
section Preorder
variable {G : Type u} [Preorder G]

private lemma isClosed_sInf_aux {R : Set (SupRel G)} {𝒮 : Set (LowerSet G)}
    (h𝒮 : ∀ J ∈ 𝒮, ∀ r ∈ R, r.2 ⊆ (J : Set G) → r.1 ⊆ (J : Set G)) :
    ∀ r ∈ R, r.2 ⊆ ((sInf 𝒮 : LowerSet G) : Set G) → r.1 ⊆ ((sInf 𝒮 : LowerSet G) : Set G) :=
  fun r hr hsub x hx ↦ by
    rw [LowerSet.coe_sInf, Set.mem_iInter₂]; intro J hJ
    exact h𝒮 J hJ r hr
      (hsub.trans (by rw [LowerSet.coe_sInf]; exact Set.biInter_subset_of_mem hJ)) hx

/-- Closure operator on `LowerSet G` sending each lower set to its `R`-closure. -/
def closureOperator (R : Set (SupRel G)) : ClosureOperator (LowerSet G) where
  toFun I := sInf {J : LowerSet G | I ≤ J ∧ ∀ r ∈ R, r.2 ⊆ (J : Set G) → r.1 ⊆ (J : Set G)}
  monotone' _ _ hIJ := by exact le_sInf fun _ hJ ↦ sInf_le ⟨hIJ.trans hJ.1, hJ.2⟩
  le_closure' _ := by exact le_sInf fun _ hJ ↦ hJ.1
  idempotent' I := by
    refine le_antisymm ?_ (le_sInf fun _ hJ ↦ hJ.1)
    exact sInf_le ⟨le_rfl, isClosed_sInf_aux fun _ hJ ↦ hJ.2⟩
  IsClosed I := ∀ r ∈ R, r.2 ⊆ (I : Set G) → r.1 ⊆ (I : Set G)
  isClosed_iff {I} := by
    exact ⟨fun hI ↦ le_antisymm (sInf_le ⟨le_rfl, hI⟩) (le_sInf fun _ hJ ↦ hJ.1),
      fun hEq ↦ hEq ▸ isClosed_sInf_aux fun _ hJ ↦ hJ.2⟩

/-- Canonical `R`-closure projection `LowerSet G → PresentedSuplattice R`. -/
def toPresentedSuplattice (R : Set (SupRel G)) (I : LowerSet G) : PresentedSuplattice R :=
  ⟨closureOperator R I, by exact (closureOperator R).isClosed_closure I⟩

/-- Galois insertion between `PresentedSuplattice R` and `LowerSet G`. -/
def gi (R : Set (SupRel G)) :
    GaloisInsertion (toPresentedSuplattice R)
      (Subtype.val : PresentedSuplattice R → LowerSet G) where
  choice I hI := ⟨I, by exact (closureOperator R).isClosed_iff_closure_le.mpr hI⟩
  gc I u := by
    change closureOperator R I ≤ u.1 ↔ I ≤ u.1
    exact ((closureOperator R).isClosed_iff.mp u.2) ▸ (closureOperator R).le_closure_iff.symm
  le_l_u I := by exact (closureOperator R).le_closure I
  choice_eq I hI := by exact Subtype.ext (le_antisymm ((closureOperator R).le_closure I) hI)

/-- Complete lattice structure on `PresentedSuplattice R` lifted along `PresentedSuplattice.gi`. -/
instance instCompleteLattice (R : Set (SupRel G)) : CompleteLattice (PresentedSuplattice R) :=
  (gi R).liftCompleteLattice

/-- `PresentedSuplattice R` is inhabited by `⊥`. -/
instance instInhabited (R : Set (SupRel G)) : Inhabited (PresentedSuplattice R) := ⟨⊥⟩

lemma coe_top (R : Set (SupRel G)) : ((⊤ : PresentedSuplattice R).1 : LowerSet G) = ⊤ :=
  (gi R).gc.u_top

lemma coe_inf {R : Set (SupRel G)} (u v : PresentedSuplattice R) :
    ((u ⊓ v : PresentedSuplattice R).1 : LowerSet G) = u.1 ⊓ v.1 := (gi R).gc.u_inf

lemma coe_sSup {R : Set (SupRel G)} (𝒮 : Set (PresentedSuplattice R)) :
    ((sSup 𝒮 : PresentedSuplattice R).1 : LowerSet G) =
      closureOperator R (sSup (Subtype.val '' 𝒮)) := rfl

/-- Canonical monotone generator map `G →o PresentedSuplattice R`. -/
def gen (R : Set (SupRel G)) : G →o PresentedSuplattice R where
  toFun g := toPresentedSuplattice R (LowerSet.Iic g)
  monotone' _ _ hab := by exact (closureOperator R).monotone (Set.Iic_subset_Iic.mpr hab)

lemma gen_def (R : Set (SupRel G)) (g : G) :
    gen R g = toPresentedSuplattice R (LowerSet.Iic g) := rfl

@[simp, grind =] lemma gen_le_iff {R : Set (SupRel G)} {g : G} {u : PresentedSuplattice R} :
    gen R g ≤ u ↔ g ∈ u.1 := by rw [gen_def, (gi R).gc, LowerSet.Iic_le]

/-- Every element `u : PresentedSuplattice R` is the join of the generators lying in `u.1`. -/
theorem eq_iSup_gen {R : Set (SupRel G)} (u : PresentedSuplattice R) :
    u = ⨆ g ∈ (u.1 : Set G), gen R g := by
  refine le_antisymm ?_ (iSup₂_le fun g hg ↦ gen_le_iff.mpr hg)
  change (u.1 : Set G) ⊆ ((⨆ g ∈ (u.1 : Set G), gen R g).1 : Set G)
  exact fun g hg ↦ gen_le_iff.mp (le_biSup (fun x ↦ gen R x) hg)

/-- All defining suplattice relations `R` hold for `PresentedSuplattice.gen R`. -/
theorem allHold_gen (R : Set (SupRel G)) : SupRel.AllHold (gen R) R := by
  intro r hr; rw [SupRel.holds_iff]
  set v : PresentedSuplattice R := ⨆ b ∈ r.2, gen R b
  have hv₂ : r.2 ⊆ (v.1 : Set G) := fun b hb ↦ gen_le_iff.mp (le_biSup (fun x ↦ gen R x) hb)
  exact iSup₂_le fun a ha ↦ gen_le_iff.mpr (v.2 r hr hv₂ ha)

private def rightAdjointObj {M : Type*} [CompleteLattice M] {R : Set (SupRel G)}
    (f : G →o M) (hf : SupRel.AllHold f R) (m : M) : PresentedSuplattice R :=
  ⟨⟨{g : G | f g ≤ m}, fun _ _ hba ha ↦ (f.monotone hba).trans ha⟩, fun r hr hsub _ ha ↦
    (le_biSup (fun x ↦ f x) ha).trans ((hf r hr).trans (iSup₂_le fun _ hb ↦ hsub hb))⟩

private lemma gc_liftFun {M : Type*} [CompleteLattice M] {R : Set (SupRel G)}
    (f : G →o M) (hf : SupRel.AllHold f R) :
    GaloisConnection (fun u : PresentedSuplattice R ↦ ⨆ g ∈ (u.1 : Set G), f g)
      (rightAdjointObj f hf) := fun u m ↦ by
  change (⨆ g ∈ (u.1 : Set G), f g) ≤ m ↔ (u.1 : Set G) ⊆ {g : G | f g ≤ m}
  exact ⟨fun h g hg ↦ (le_biSup (fun x ↦ f x) hg).trans h, fun h ↦ iSup₂_le fun g hg ↦ h hg⟩

/-- Universal `sSupHom` out of `PresentedSuplattice R` extending `f : G →o M`. -/
def lift {M : Type*} [CompleteLattice M] {R : Set (SupRel G)}
    (f : G →o M) (hf : SupRel.AllHold f R) : sSupHom (PresentedSuplattice R) M where
  toFun u := ⨆ g ∈ (u.1 : Set G), f g
  map_sSup' 𝒮 := by exact ((gc_liftFun f hf).l_sSup (s := 𝒮)).trans sSup_image.symm

lemma lift_def {M : Type*} [CompleteLattice M] {R : Set (SupRel G)}
    (f : G →o M) (hf : SupRel.AllHold f R) (u : PresentedSuplattice R) :
    lift f hf u = ⨆ g ∈ (u.1 : Set G), f g := rfl

@[simp, grind =] lemma lift_gen {M : Type*} [CompleteLattice M] {R : Set (SupRel G)}
    (f : G →o M) (hf : SupRel.AllHold f R) (g : G) : lift f hf (gen R g) = f g :=
  eq_of_forall_ge_iff fun m ↦ ((gc_liftFun f hf) (gen R g) m).trans gen_le_iff

/-- Two `sSupHom`s out of `PresentedSuplattice R` are equal if they agree on all generators. -/
theorem hom_ext {M : Type*} [CompleteLattice M] {R : Set (SupRel G)}
    {h₁ h₂ : sSupHom (PresentedSuplattice R) M}
    (H : ∀ g : G, h₁ (gen R g) = h₂ (gen R g)) : h₁ = h₂ := by
  ext u; conv_lhs => rw [eq_iSup_gen u]
  conv_rhs => rw [eq_iSup_gen u]
  simp only [map_iSup, H]

@[simp] lemma lift_comp_gen {M : Type*} [CompleteLattice M] {R : Set (SupRel G)}
    (h : sSupHom (PresentedSuplattice R) M) :
    lift ((OrderHom.ofClass h).comp (gen R)) ((allHold_gen R).comp h) = h :=
  hom_ext fun g ↦ lift_gen _ _ g

/-- Universal-property equivalence identifying `sSupHom (PresentedSuplattice R) M` with monotone
assignments `{f : G →o M // SupRel.AllHold f R}`. -/
def liftEquiv (R : Set (SupRel G)) (M : Type*) [CompleteLattice M] :
    sSupHom (PresentedSuplattice R) M ≃ {f : G →o M // SupRel.AllHold f R} where
  toFun h := ⟨(OrderHom.ofClass h).comp (gen R), (allHold_gen R).comp h⟩
  invFun f := lift f.1 f.2
  left_inv h := by exact lift_comp_gen h
  right_inv f := by exact Subtype.ext (OrderHom.ext _ _ (funext fun g ↦ lift_gen f.1 f.2 g))

@[simp, grind =] lemma liftEquiv_apply {M : Type*} [CompleteLattice M] (R : Set (SupRel G))
    (h : sSupHom (PresentedSuplattice R) M) (g : G) :
    (liftEquiv R M h : G →o M) g = h (gen R g) := rfl

@[simp, grind =] lemma liftEquiv_symm_apply {M : Type*} [CompleteLattice M] (R : Set (SupRel G))
    (f : {f : G →o M // SupRel.AllHold f R}) : (liftEquiv R M).symm f = lift f.1 f.2 := rfl
end Preorder

section PreorderOrderTop
variable {G : Type u} [Preorder G] [OrderTop G]

/-- `PresentedSuplattice.gen R` sends `⊤ : G` to `⊤`. -/
@[simp, grind =] theorem gen_top (R : Set (SupRel G)) : gen R (⊤ : G) = ⊤ := by
  apply Subtype.ext
  have hIic : LowerSet.Iic (⊤ : G) = ⊤ := SetLike.ext fun _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ le_top⟩
  change closureOperator R (LowerSet.Iic ⊤) = (⊤ : PresentedSuplattice R).1
  rw [hIic, (closureOperator R).closure_top, coe_top]
end PreorderOrderTop
end PresentedSuplattice

/-! ### Meet-stable suplattice relations and the Abramsky–Vickers Suplattice Coverage Theorem -/

section SemilatticeInfStability
variable {G : Type u} [SemilatticeInf G]

/-- Syntactic meet-stability of `R : Set (SupRel G)` on `G`:
`∀ r ∈ R, ∀ c : G, ((· ⊓ c) '' r.1, (· ⊓ c) '' r.2) ∈ R`. -/
def IsSupTypeRel (R : Set (SupRel G)) : Prop :=
  ∀ r ∈ R, ∀ c : G, ((· ⊓ c) '' r.1, (· ⊓ c) '' r.2) ∈ R

lemma isSupTypeRel_def (R : Set (SupRel G)) :
    IsSupTypeRel R = (∀ r ∈ R, ∀ c : G, ((· ⊓ c) '' r.1, (· ⊓ c) '' r.2) ∈ R) := rfl

@[simp, grind =] lemma isSupTypeRel_iff {R : Set (SupRel G)} :
    IsSupTypeRel R ↔ ∀ r ∈ R, ∀ c : G, ((· ⊓ c) '' r.1, (· ⊓ c) '' r.2) ∈ R := Iff.rfl

/-- Congruence-stability of `R : Set (SupRel G)`: for every `r ∈ R` and `c : G`,
`((· ⊓ c) '' r.1, (· ⊓ c) '' r.2)` holds in `PresentedSuplattice R` under `gen R`. -/
def IsSupCongruenceStable (R : Set (SupRel G)) : Prop :=
  ∀ r ∈ R, ∀ c : G, SupRel.Holds (PresentedSuplattice.gen R) (((· ⊓ c) '' r.1, (· ⊓ c) '' r.2))

lemma isSupCongruenceStable_def (R : Set (SupRel G)) :
    IsSupCongruenceStable R =
      (∀ r ∈ R, ∀ c : G,
        SupRel.Holds (PresentedSuplattice.gen R) (((· ⊓ c) '' r.1, (· ⊓ c) '' r.2))) := rfl

@[simp, grind =] lemma isSupCongruenceStable_iff {R : Set (SupRel G)} :
    IsSupCongruenceStable R ↔
      ∀ r ∈ R, ∀ c : G,
        SupRel.Holds (PresentedSuplattice.gen R) (((· ⊓ c) '' r.1, (· ⊓ c) '' r.2)) := Iff.rfl

/-- Every `IsSupTypeRel` relation set is `IsSupCongruenceStable`. -/
theorem IsSupTypeRel.isSupCongruenceStable {R : Set (SupRel G)} (hR : IsSupTypeRel R) :
    IsSupCongruenceStable R :=
  fun r hr c ↦ PresentedSuplattice.allHold_gen R _ (hR r hr c)

namespace PresentedSuplattice

private def residualClosed {R : Set (SupRel G)} (hR : IsSupCongruenceStable R)
    (c : G) (K : PresentedSuplattice R) : PresentedSuplattice R :=
  ⟨⟨{x : G | x ⊓ c ∈ K.1}, fun _ _ hyx hx ↦ K.1.lower (inf_le_inf_right c hyx) hx⟩,
    fun r hr hsub a ha ↦ by
      have hle₂ : (⨆ y ∈ (· ⊓ c) '' r.2, gen R y) ≤ K := by
        refine iSup₂_le ?_; rintro _ ⟨b, hb, rfl⟩; exact gen_le_iff.mpr (hsub hb)
      have hle₁ : (⨆ x ∈ (· ⊓ c) '' r.1, gen R x) ≤ K :=
        (SupRel.holds_iff.mp (hR r hr c)).trans hle₂
      have hmem : a ⊓ c ∈ (· ⊓ c) '' r.1 := Set.mem_image_of_mem _ ha
      exact gen_le_iff.mp <| (le_biSup (fun x ↦ gen R x) hmem).trans hle₁⟩

private lemma inf_closureOperator_le {R : Set (SupRel G)} (hR : IsSupCongruenceStable R)
    (A B : LowerSet G) : A ⊓ closureOperator R B ≤ closureOperator R (A ⊓ B) := by
  let K : PresentedSuplattice R := (closureOperator R).toCloseds (A ⊓ B)
  intro z ⟨hzA, hzB⟩
  have hBres : B ≤ (residualClosed hR z K).1 := fun x hxB ↦
    (closureOperator R).le_closure (A ⊓ B) ⟨A.lower inf_le_right hzA, B.lower inf_le_left hxB⟩
  have hzz : z ⊓ z ∈ K.1 :=
    (closureOperator R).closure_min hBres (residualClosed hR z K).2 hzB
  rwa [inf_idem] at hzz

/-- Under `IsSupCongruenceStable R`, `PresentedSuplattice.closureOperator R` preserves binary meets
and therefore forms a `Nucleus (LowerSet G)`. -/
def toNucleus {R : Set (SupRel G)} (hR : IsSupCongruenceStable R) : Nucleus (LowerSet G) where
  toFun := closureOperator R
  map_inf' I J := by
    refine le_antisymm ((closureOperator R).closure_inf_le I J) ?_
    have h₁ := inf_closureOperator_le hR (closureOperator R I) J
    have h₂ : closureOperator R I ⊓ J ≤ closureOperator R (I ⊓ J) := by
      rw [inf_comm, inf_comm I J]; exact inf_closureOperator_le hR J I
    exact h₁.trans (((closureOperator R).monotone h₂).trans_eq ((closureOperator R).idempotent _))
  idempotent' x := by exact ((closureOperator R).idempotent x).le
  le_apply' x := by exact (closureOperator R).le_closure x

@[simp, grind =] lemma toNucleus_apply {R : Set (SupRel G)} (hR : IsSupCongruenceStable R)
    (I : LowerSet G) : toNucleus hR I = closureOperator R I := rfl

/-- Under `IsSupCongruenceStable R`, `PresentedSuplattice R` carries an `Order.Frame` structure
extending its `CompleteLattice` structure. -/
@[instance_reducible]
def frameOfStable {R : Set (SupRel G)} (hR : IsSupCongruenceStable R) :
    Order.Frame (PresentedSuplattice R) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun u 𝒮 ↦ by
        change (u ⊓ sSup 𝒮).1 ≤ (⨆ v ∈ 𝒮, u ⊓ v).1
        rw [coe_inf, coe_sSup]
        have hu : toNucleus hR u.1 = u.1 := (closureOperator R).isClosed_iff.mp u.2
        have hsup : toNucleus hR ((⨆ v ∈ 𝒮, u ⊓ v).1) = (⨆ v ∈ 𝒮, u ⊓ v).1 :=
          (closureOperator R).isClosed_iff.mp (⨆ v ∈ 𝒮, u ⊓ v).2
        calc u.1 ⊓ closureOperator R (sSup (Subtype.val '' 𝒮))
          _ = toNucleus hR u.1 ⊓ toNucleus hR (sSup (Subtype.val '' 𝒮)) := by
            rw [hu, toNucleus_apply]
          _ = toNucleus hR (u.1 ⊓ sSup (Subtype.val '' 𝒮)) := (toNucleus hR).map_inf.symm
          _ = toNucleus hR (⨆ v ∈ 𝒮, u.1 ⊓ v.1) := by rw [inf_sSup_eq, iSup_image]
          _ ≤ toNucleus hR ((⨆ v ∈ 𝒮, u ⊓ v).1) :=
            (toNucleus hR).monotone <| iSup₂_le fun v hv ↦ by
              rw [← coe_inf]; exact le_biSup (fun w ↦ u ⊓ w) hv
          _ = (⨆ v ∈ 𝒮, u ⊓ v).1 := hsup }

/-- Under `IsSupTypeRel R`, `PresentedSuplattice R` carries an `Order.Frame` structure. -/
@[instance_reducible]
def frameOfIsSupTypeRel {R : Set (SupRel G)} (hR : IsSupTypeRel R) :
    Order.Frame (PresentedSuplattice R) := frameOfStable hR.isSupCongruenceStable

/-- Under `IsSupCongruenceStable R`, `PresentedSuplattice.gen R` preserves binary meets `⊓`. -/
theorem gen_inf {R : Set (SupRel G)} (hR : IsSupCongruenceStable R) (a b : G) :
    gen R (a ⊓ b) = gen R a ⊓ gen R b := by
  apply Subtype.ext
  have hIic : LowerSet.Iic (a ⊓ b) = LowerSet.Iic a ⊓ LowerSet.Iic b :=
    LowerSet.ext Set.Iic_inter_Iic.symm
  change toNucleus hR (LowerSet.Iic (a ⊓ b)) = ((gen R a ⊓ gen R b).1 : LowerSet G)
  rw [hIic, (toNucleus hR).map_inf, coe_inf]; rfl
end PresentedSuplattice
end SemilatticeInfStability

section Coverage
variable {G : Type u} [SemilatticeInf G] [OrderTop G]

private lemma allHold_gen_supCoverage {R : Set (SupRel G)} (hR : IsSupCongruenceStable R) :
    FrameRel.AllHold (PresentedSuplattice.gen R)
      (infTopFrameRels G ∪ SupRel.toFrameRels R) := by
  rw [FrameRel.allHold_union, FrameRel.allHold_infTopFrameRels_iff,
    FrameRel.allHold_toFrameRels_iff]
  exact ⟨⟨PresentedSuplattice.gen_top R, PresentedSuplattice.gen_inf hR⟩,
    PresentedSuplattice.allHold_gen R⟩

/-- Forward monotone homomorphism of the Abramsky–Vickers Suplattice Coverage isomorphism. -/
noncomputable def supCoverageForward {R : Set (SupRel G)} (hR : IsSupCongruenceStable R) :
    PresentedFrame (infTopFrameRels G ∪ SupRel.toFrameRels R) →o PresentedSuplattice R where
  toFun := @PresentedFrame.lift G (PresentedSuplattice R) (PresentedSuplattice.frameOfStable hR)
    (infTopFrameRels G ∪ SupRel.toFrameRels R) (PresentedSuplattice.gen R)
    (by exact allHold_gen_supCoverage hR)
  monotone' x y hxy := by
    let instF : Order.Frame (PresentedSuplattice R) := PresentedSuplattice.frameOfStable hR
    let φ : @FrameHom _ (PresentedSuplattice R) _ instF.toCompleteLattice :=
      @PresentedFrame.lift G (PresentedSuplattice R) instF _
        (PresentedSuplattice.gen R) (allHold_gen_supCoverage hR)
    exact OrderHomClass.mono φ hxy

/-- Inverse `sSupHom` of the Abramsky–Vickers Suplattice Coverage isomorphism. -/
def supCoverageBackward {R : Set (SupRel G)} :
    sSupHom (PresentedSuplattice R)
      (PresentedFrame (infTopFrameRels G ∪ SupRel.toFrameRels R)) :=
  PresentedSuplattice.lift
    ⟨PresentedFrame.gen (infTopFrameRels G ∪ SupRel.toFrameRels R), by
      exact ((PresentedFrame.allHold_gen _).mono Set.subset_union_left).monotone_of_infTopFrameRels⟩
    (by
      exact FrameRel.allHold_toFrameRels_iff.mp
        ((PresentedFrame.allHold_gen _).mono Set.subset_union_right))

private lemma supCoverageBackward_gen {R : Set (SupRel G)} (g : G) :
    supCoverageBackward (PresentedSuplattice.gen R g) =
      PresentedFrame.gen (infTopFrameRels G ∪ SupRel.toFrameRels R) g :=
  PresentedSuplattice.lift_gen
    ⟨PresentedFrame.gen (infTopFrameRels G ∪ SupRel.toFrameRels R), by
      exact ((PresentedFrame.allHold_gen _).mono Set.subset_union_left).monotone_of_infTopFrameRels⟩
    (by
      exact FrameRel.allHold_toFrameRels_iff.mp
        ((PresentedFrame.allHold_gen _).mono Set.subset_union_right)) g

/-- Congruence-stable **Abramsky–Vickers Suplattice Coverage Theorem**: for a meet-semilattice with
top `G` and a congruence-stable suplattice relation set `R`, the frame presented by
`infTopFrameRels G ∪ SupRel.toFrameRels R` is order-isomorphic to `PresentedSuplattice R`. -/
noncomputable def supCoverageOrderIsoOfStable {R : Set (SupRel G)} (hR : IsSupCongruenceStable R) :
    PresentedFrame (infTopFrameRels G ∪ SupRel.toFrameRels R) ≃o PresentedSuplattice R :=
  OrderIso.ofHomInv (supCoverageForward hR) (OrderHom.ofClass supCoverageBackward)
    (by
      refine OrderHom.ext _ _ (funext fun u ↦ ?_)
      let instF : Order.Frame (PresentedSuplattice R) := PresentedSuplattice.frameOfStable hR
      let φ_frm : @FrameHom (PresentedFrame (infTopFrameRels G ∪ SupRel.toFrameRels R))
          (PresentedSuplattice R) _ instF.toCompleteLattice :=
        @PresentedFrame.lift G (PresentedSuplattice R) instF _
          (PresentedSuplattice.gen R) (allHold_gen_supCoverage hR)
      have hφψ : (φ_frm : sSupHom _ _).comp supCoverageBackward =
          sSupHom.id (PresentedSuplattice R) :=
        PresentedSuplattice.hom_ext fun g ↦ by
          change φ_frm (supCoverageBackward (PresentedSuplattice.gen R g)) =
            PresentedSuplattice.gen R g
          rw [supCoverageBackward_gen]
          exact @PresentedFrame.lift_gen G (PresentedSuplattice R) instF _
            (PresentedSuplattice.gen R) (allHold_gen_supCoverage hR) g
      exact DFunLike.congr_fun hφψ u)
    (by
      let instF : Order.Frame (PresentedSuplattice R) := PresentedSuplattice.frameOfStable hR
      set R_frm := infTopFrameRels G ∪ SupRel.toFrameRels R
      refine OrderHom.ext _ _ (funext fun x ↦ ?_)
      obtain ⟨hftop, hfinf⟩ := FrameRel.allHold_infTopFrameRels_iff.mp
        ((PresentedFrame.allHold_gen R_frm).mono Set.subset_union_left)
      let ψ_frm : FrameHom (PresentedSuplattice R) (PresentedFrame R_frm) :=
        { toFun := supCoverageBackward
          map_top' := eq_top_iff.mpr <| hftop.symm.trans_le
            (le_biSup (PresentedFrame.gen R_frm)
              (by rw [PresentedSuplattice.coe_top]; exact LowerSet.mem_top))
          map_inf' := fun u v ↦ by
            refine le_antisymm (le_inf (OrderHomClass.mono supCoverageBackward inf_le_left)
              (OrderHomClass.mono supCoverageBackward inf_le_right)) ?_
            change (⨆ a ∈ (u.1 : Set G), PresentedFrame.gen R_frm a) ⊓
              (⨆ b ∈ (v.1 : Set G), PresentedFrame.gen R_frm b) ≤
              ⨆ c ∈ ((u ⊓ v).1 : Set G), PresentedFrame.gen R_frm c
            rw [iSup₂_inf_eq]; refine iSup₂_le fun a ha ↦ ?_
            rw [inf_iSup₂_eq]; refine iSup₂_le fun b hb ↦ ?_
            rw [← hfinf a b, PresentedSuplattice.coe_inf]
            exact le_biSup (PresentedFrame.gen R_frm)
              ⟨u.1.lower inf_le_left ha, v.1.lower inf_le_right hb⟩
          map_sSup' := supCoverageBackward.map_sSup' }
      let φ_frm : @FrameHom (PresentedFrame R_frm) (PresentedSuplattice R) _
          instF.toCompleteLattice :=
        @PresentedFrame.lift G (PresentedSuplattice R) instF R_frm
          (PresentedSuplattice.gen R) (allHold_gen_supCoverage hR)
      have hψφ : ψ_frm.comp φ_frm = FrameHom.id (PresentedFrame R_frm) :=
        PresentedFrame.hom_ext fun g ↦ by
          change supCoverageBackward (φ_frm (PresentedFrame.gen R_frm g)) =
            PresentedFrame.gen R_frm g
          rw [@PresentedFrame.lift_gen G (PresentedSuplattice R) instF R_frm]
          exact supCoverageBackward_gen g
      exact DFunLike.congr_fun hψφ x)

@[simp, grind =] lemma supCoverageOrderIsoOfStable_gen {R : Set (SupRel G)}
    (hR : IsSupCongruenceStable R) (g : G) :
    supCoverageOrderIsoOfStable hR
      (PresentedFrame.gen (infTopFrameRels G ∪ SupRel.toFrameRels R) g) =
      PresentedSuplattice.gen R g := by
  exact @PresentedFrame.lift_gen G (PresentedSuplattice R) (PresentedSuplattice.frameOfStable hR)
    (infTopFrameRels G ∪ SupRel.toFrameRels R) (PresentedSuplattice.gen R)
    (allHold_gen_supCoverage hR) g

@[simp, grind =] lemma supCoverageOrderIsoOfStable_symm_gen {R : Set (SupRel G)}
    (hR : IsSupCongruenceStable R) (g : G) :
    (supCoverageOrderIsoOfStable hR).symm (PresentedSuplattice.gen R g) =
      PresentedFrame.gen (infTopFrameRels G ∪ SupRel.toFrameRels R) g := by
  exact supCoverageBackward_gen g

/-- **Abramsky–Vickers Suplattice Coverage Theorem**: for a meet-semilattice with top `G` and a
meet-stable suplattice relation set `R` (`IsSupTypeRel R`), the frame presented by
`infTopFrameRels G ∪ SupRel.toFrameRels R` is order-isomorphic to `PresentedSuplattice R`. -/
noncomputable def supCoverageOrderIso {R : Set (SupRel G)} (hR : IsSupTypeRel R) :
    PresentedFrame (infTopFrameRels G ∪ SupRel.toFrameRels R) ≃o PresentedSuplattice R :=
  supCoverageOrderIsoOfStable hR.isSupCongruenceStable

@[simp, grind =] lemma supCoverageOrderIso_gen {R : Set (SupRel G)} (hR : IsSupTypeRel R) (g : G) :
    supCoverageOrderIso hR
      (PresentedFrame.gen (infTopFrameRels G ∪ SupRel.toFrameRels R) g) =
      PresentedSuplattice.gen R g :=
  supCoverageOrderIsoOfStable_gen hR.isSupCongruenceStable g

@[simp, grind =] lemma supCoverageOrderIso_symm_gen {R : Set (SupRel G)} (hR : IsSupTypeRel R)
    (g : G) :
    (supCoverageOrderIso hR).symm (PresentedSuplattice.gen R g) =
      PresentedFrame.gen (infTopFrameRels G ∪ SupRel.toFrameRels R) g :=
  supCoverageOrderIsoOfStable_symm_gen hR.isSupCongruenceStable g
end Coverage

/-! ### `[Nontrivial]` hypothesis-sharpness counterexample on `Bool × Bool` -/

section Counterexample

/-- Non-meet-stable singleton suplattice relation `{({(true, true)}, {(true, false)})}` on the
nontrivial 4-element diamond meet-semilattice `Bool × Bool`. -/
def nonMeetStableSupRels : Set (SupRel (Bool × Bool)) := {({(true, true)}, {(true, false)})}

/-- `nonMeetStableSupRels` fails `IsSupTypeRel` because pulling back along `(false, true)` sends
`({(true, true)}, {(true, false)})` to `({(false, true)}, {(false, false)})`. -/
theorem not_isSupTypeRel_nonMeetStableSupRels : ¬ IsSupTypeRel nonMeetStableSupRels := by
  intro h
  have hmem := h ({(true, true)}, {(true, false)}) (Set.mem_singleton _) (false, true)
  rw [nonMeetStableSupRels, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  have hft : (false, true) ∈ (fun x : Bool × Bool ↦ x ⊓ (false, true)) '' {(true, true)} :=
    ⟨(true, true), Set.mem_singleton _, rfl⟩
  rw [hmem.1, Set.mem_singleton_iff] at hft
  exact Bool.false_ne_true (congrArg Prod.fst hft)

private lemma isSubframe_bot_elem_top {L : Type*} [Order.Frame L] (a : L) :
    IsSubframe ({⊥, a, ⊤} : Set L) := by
  refine ⟨Or.inr (Or.inr rfl), ?_, fun U hU ↦ ?_⟩
  · rintro _ _ (rfl | rfl | rfl) (rfl | rfl | rfl) <;> simp
  · by_cases htop : (⊤ : L) ∈ U
    · rw [eq_top_iff.mpr (le_sSup htop)]; exact Or.inr (Or.inr rfl)
    · by_cases ha : a ∈ U
      · have hle : sSup U ≤ a := sSup_le fun u hu ↦ by
          rcases hU hu with rfl | rfl | rfl
          · exact bot_le
          · exact le_rfl
          · exact False.elim (htop hu)
        rw [le_antisymm hle (le_sSup ha)]; exact Or.inr (Or.inl rfl)
      · have hle : sSup U ≤ ⊥ := sSup_le fun u hu ↦ by
          rcases hU hu with rfl | rfl | rfl
          · exact le_rfl
          · exact False.elim (ha hu)
          · exact False.elim (htop hu)
        rw [le_bot_iff.mp hle]; exact Or.inl rfl

private lemma eq_bot_or_gen_or_top_nonMeetStable :
    ∀ x : PresentedFrame
      (infTopFrameRels (Bool × Bool) ∪ SupRel.toFrameRels nonMeetStableSupRels),
      x = ⊥ ∨ x = PresentedFrame.gen _ (false, true) ∨ x = ⊤ := by
  set R_frm := infTopFrameRels (Bool × Bool) ∪ SupRel.toFrameRels nonMeetStableSupRels
  intro x
  set a := PresentedFrame.gen R_frm (false, true)
  let S : Subframe (PresentedFrame R_frm) := Subframe.ofSet {⊥, a, ⊤} (isSubframe_bot_elem_top a)
  have hall := PresentedFrame.allHold_gen R_frm
  rw [FrameRel.allHold_union, FrameRel.allHold_infTopFrameRels_iff,
    FrameRel.allHold_toFrameRels_iff, nonMeetStableSupRels, SupRel.allHold_singleton,
    SupRel.holds_iff] at hall
  obtain ⟨⟨htop, hinf⟩, hrel⟩ := hall
  simp only [Set.mem_singleton_iff, iSup_iSup_eq_left] at hrel
  have h10 : PresentedFrame.gen R_frm (true, false) = ⊤ := eq_top_iff.mpr (htop ▸ hrel)
  have h00 : PresentedFrame.gen R_frm (false, false) = a := by
    have hmeet : ((true, false) : Bool × Bool) ⊓ (false, true) = (false, false) := rfl
    rw [← hmeet, hinf, h10, top_inf_eq]
  have hmem : ∀ p : Bool × Bool, PresentedFrame.gen R_frm p ∈ S := fun ⟨b₁, b₂⟩ ↦ by
    cases b₁ <;> cases b₂
    · rw [h00]; exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · rw [h10]; exact Or.inr (Or.inr rfl)
    · change PresentedFrame.gen R_frm ⊤ ∈ S; rw [htop]; exact Or.inr (Or.inr rfl)
  let gS : Bool × Bool → S := fun p ↦ ⟨PresentedFrame.gen R_frm p, hmem p⟩
  have hgS : FrameRel.AllHold gS R_frm := by
    rw [FrameRel.allHold_union, FrameRel.allHold_infTopFrameRels_iff,
      FrameRel.allHold_toFrameRels_iff, nonMeetStableSupRels, SupRel.allHold_singleton,
      SupRel.holds_iff]
    refine ⟨⟨Subtype.ext htop, fun p q ↦ Subtype.ext (hinf p q)⟩, ?_⟩
    simp only [Set.mem_singleton_iff, iSup_iSup_eq_left, ← Subtype.coe_le_coe]
    exact hrel
  have hid : S.subtype.comp (PresentedFrame.lift gS hgS) = FrameHom.id _ :=
    PresentedFrame.hom_ext fun p ↦ by simp [gS]
  have hx : x = S.subtype (PresentedFrame.lift gS hgS x) := (DFunLike.congr_fun hid x).symm
  rw [hx]; exact (PresentedFrame.lift gS hgS x).2

/-- Both `PresentedFrame` and `PresentedSuplattice` for `nonMeetStableSupRels` are nontrivial, yet
no order isomorphism exists between them (they have cardinalities `3` and `4` respectively),
witnessing sharpness of `IsSupTypeRel` and `IsSupCongruenceStable` in the Abramsky–Vickers
Suplattice Coverage Theorem. -/
theorem isEmpty_presentedFrame_orderIso_presentedSuplattice_nonMeetStableSupRels :
    IsEmpty (PresentedFrame
      (infTopFrameRels (Bool × Bool) ∪ SupRel.toFrameRels nonMeetStableSupRels) ≃o
        PresentedSuplattice nonMeetStableSupRels) := by
  refine ⟨fun e ↦ ?_⟩
  let u₀ : PresentedSuplattice nonMeetStableSupRels :=
    ⟨⊥, by rintro _ rfl hsub; exact False.elim (hsub (Set.mem_singleton (true, false)))⟩
  let u₁ : PresentedSuplattice nonMeetStableSupRels :=
    ⟨LowerSet.Iic (false, false), by
      rintro _ rfl hsub
      have hle : ((true, false) : Bool × Bool) ≤ (false, false) := hsub (Set.mem_singleton _)
      exact False.elim (Bool.false_ne_true (le_antisymm (Bool.false_le true) hle.1))⟩
  let u₂ : PresentedSuplattice nonMeetStableSupRels :=
    ⟨LowerSet.Iic (false, true), by
      rintro _ rfl hsub
      have hle : ((true, false) : Bool × Bool) ≤ (false, true) := hsub (Set.mem_singleton _)
      exact False.elim (Bool.false_ne_true (le_antisymm (Bool.false_le true) hle.1))⟩
  let u₃ : PresentedSuplattice nonMeetStableSupRels := ⟨⊤, by rintro _ rfl _ _ _; trivial⟩
  have h01 : u₀ < u₁ := lt_of_le_of_ne (bot_le : u₀.1 ≤ u₁.1) fun h ↦ by
    have hmem : (false, false) ∈ u₁.1.carrier := LowerSet.mem_Iic_iff.mpr le_rfl
    have hEq := congrArg (fun v : PresentedSuplattice nonMeetStableSupRels ↦ v.1.carrier) h
    rw [← hEq] at hmem; exact hmem
  have h12 : u₁ < u₂ := lt_of_le_of_ne
    (Set.Iic_subset_Iic.mpr ⟨le_rfl, Bool.false_le true⟩) fun h ↦ by
      have hmem : (false, true) ∈ u₂.1.carrier := LowerSet.mem_Iic_iff.mpr le_rfl
      have hEq := congrArg (fun v : PresentedSuplattice nonMeetStableSupRels ↦ v.1.carrier) h
      rw [← hEq] at hmem
      exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hmem.2)
  have h23 : u₂ < u₃ := lt_of_le_of_ne (le_top : u₂.1 ≤ u₃.1) fun h ↦ by
    have hmem : (true, true) ∈ u₃.1.carrier := trivial
    have hEq := congrArg (fun v : PresentedSuplattice nonMeetStableSupRels ↦ v.1.carrier) h
    rw [← hEq] at hmem
    exact Bool.false_ne_true (le_antisymm (Bool.false_le true) hmem.1)
  have hx01 : e.symm u₀ < e.symm u₁ := e.symm.strictMono h01
  have hx12 : e.symm u₁ < e.symm u₂ := e.symm.strictMono h12
  have hx23 : e.symm u₂ < e.symm u₃ := e.symm.strictMono h23
  rcases eq_bot_or_gen_or_top_nonMeetStable (e.symm u₁) with h₁ | h₁ | h₁
  · exact not_lt_bot (h₁ ▸ hx01)
  · rcases eq_bot_or_gen_or_top_nonMeetStable (e.symm u₂) with h₂ | h₂ | h₂
    · exact not_lt_bot (h₂ ▸ hx12)
    · exact hx12.ne (h₁.trans h₂.symm)
    · exact not_top_lt (h₂ ▸ hx23)
  · exact not_top_lt (h₁ ▸ hx12)

/-- `nonMeetStableSupRels` also fails `IsSupCongruenceStable`. -/
theorem not_isSupCongruenceStable_nonMeetStableSupRels :
    ¬ IsSupCongruenceStable nonMeetStableSupRels :=
  fun h ↦ isEmpty_presentedFrame_orderIso_presentedSuplattice_nonMeetStableSupRels.false
    (supCoverageOrderIsoOfStable h)

/-- `PresentedFrame` for `nonMeetStableSupRels` is `[Nontrivial]`. -/
instance instNontrivialPresentedFrameNonMeetStableSupRels :
    Nontrivial (PresentedFrame
      (infTopFrameRels (Bool × Bool) ∪ SupRel.toFrameRels nonMeetStableSupRels)) := by
  have hf : FrameRel.AllHold (fun p : Bool × Bool ↦ p.1)
      (infTopFrameRels (Bool × Bool) ∪ SupRel.toFrameRels nonMeetStableSupRels) := by
    rw [FrameRel.allHold_union, FrameRel.allHold_infTopFrameRels_iff,
      FrameRel.allHold_toFrameRels_iff, nonMeetStableSupRels, SupRel.allHold_singleton,
      SupRel.holds_iff]
    exact ⟨⟨rfl, fun _ _ ↦ rfl⟩, by simp⟩
  let φ := PresentedFrame.lift (fun p : Bool × Bool ↦ p.1) hf
  refine ⟨⟨⊥, ⊤, fun h ↦ Bool.false_ne_true ?_⟩⟩
  calc false
    _ = φ ⊥ := (map_bot φ).symm
    _ = φ ⊤ := congrArg φ h
    _ = true := map_top φ

/-- `PresentedSuplattice nonMeetStableSupRels` is `[Nontrivial]`. -/
instance instNontrivialPresentedSuplatticeNonMeetStableSupRels :
    Nontrivial (PresentedSuplattice nonMeetStableSupRels) :=
  ⟨⟨⟨⊥, by rintro _ rfl h; exact False.elim (h (Set.mem_singleton _))⟩,
    ⟨⊤, by rintro _ rfl _ _ _; trivial⟩,
    fun h ↦ by
      have hmem : (true, true) ∈ (⟨⊤, by rintro _ rfl _ _ _; trivial⟩ :
        PresentedSuplattice nonMeetStableSupRels).1.carrier := trivial
      have hEq := congrArg (fun v : PresentedSuplattice nonMeetStableSupRels ↦ v.1.carrier) h
      rw [← hEq] at hmem; exact hmem⟩⟩

end Counterexample

end Order
