/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.AcyclicOrientation
public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import TauCeti.Combinatorics.Graph.Orientation.StronglyConnected
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph

import TauCeti.Combinatorics.Graph.Orientation.Walk

/-!
# Totally Cyclic and Strongly Connected Orientations and `T_{M(G)}(0, 2)`

Develops signed orientations, totally cyclic orientations, bidirectional contraction
correspondences (`BidirHom`, `IsTotallyCyclicWithBidir`), and Tutte polynomial evaluations
`T_{M(G)}(0, 2)` for finite multigraphs `G : Graph V E` (with loops and parallel edges allowed)
under standard Lean axioms, together with Stanley's evaluation for strongly connected orientations
on connected loopless multigraphs and explicit bouquet / `K₃` witnesses.

## Main declarations

- `Graph.Orientation.IsTotallyCyclic`, `Graph.SignedOrientation`,
  `Graph.SignedOrientation.looplessEquiv`, `Graph.SignedOrientation.IsTotallyCyclic`.
- `Graph.Connected.isTotallyCyclic_iff_isStronglyConnected`.
- `Graph.BidirHom`, `Graph.Orientation.IsTotallyCyclicWithBidir`,
  `Graph.Orientation.IsStronglyConnectedWithBidir`,
  `Graph.SignedOrientation.IsTotallyCyclicWithBidir`,
  `Graph.SignedOrientation.IsStronglyConnectedWithBidir`,
  `Graph.Connected.isTotallyCyclicWithBidir_iff_isStronglyConnectedWithBidir`,
  `Graph.Connected.signed_isTotallyCyclicWithBidir_iff_isStronglyConnectedWithBidir`.
- `Graph.contractSignedEquiv`, `Graph.isTotallyCyclicWithBidir_iff_contractSignedEquiv`,
  `Graph.ncard_totallyCyclicWithBidir_eq_contractEdges`,
  `Graph.ncard_orientation_totallyCyclicWithBidir_eq_contractEdges`.
- `Graph.totallyCyclicSignedCount`, `Graph.totallyCyclicOrientationCount`,
  `Graph.stronglyConnectedOrientationCount`, `Graph.totallyCyclicSignedCount_eq_eval_zero_two`,
  `Graph.totallyCyclicOrientationCount_eq_eval_zero_two`,
  `Graph.Connected.stronglyConnectedOrientationCount_eq_eval_zero_two`,
  `Graph.ncard_totallyCyclicWithBidir_eq_eval_zero_two`,
  `Graph.ncard_orientation_totallyCyclicWithBidir_eq_eval_zero_two`.
- Witnesses: `Graph.exists_bouquet_acyclic_zero_totallyCyclic_two`,
  `Graph.exists_cycle3_acyclic_six_totallyCyclic_two`.
-/

public section

open Set Matroid TauCeti
open scoped Graph Matroid Set.Notation

universe u v

namespace Graph

section PrivateHelpers

private def homCast {V : Type*} {Q : V → V → Type*} {u₁ u₂ v₁ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (a : Q u₁ v₁) : Q u₂ v₂ := by
  cases hu; cases hv; exact a

private def walkCast {V : Type*} {Q : V → V → Type*} {u₁ u₂ v₁ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (w : ArrowWalk Q u₁ v₁) : ArrowWalk Q u₂ v₂ := by
  cases hu; cases hv; exact w

private def mapArrowWalk {V₁ V₂ : Type*} {Q₁ : V₁ → V₁ → Type*} {Q₂ : V₂ → V₂ → Type*}
    (f : V₁ → V₂) (hf : ∀ ⦃x y⦄, Q₁ x y → Q₂ (f x) (f y)) {u v : V₁}
    (p : ArrowWalk Q₁ u v) : ArrowWalk Q₂ (f u) (f v) :=
  @Quiver.Path.rec V₁ ⟨Q₁⟩ u (fun w _ ↦ ArrowWalk Q₂ (f u) (f w)) (ArrowWalk.nil (f u))
    (fun _ a ih ↦ ArrowWalk.cons ih (hf a)) v p

private theorem finite_edgeSet_deleteEdges {V : Type u} {E : Type v} (G : Graph V E)
    (F : Set E) [Finite E(G)] : Finite E(G.deleteEdges F) :=
  Finite.of_injective (fun e ↦ (⟨e.1, e.2.1⟩ : E(G)))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : E(G) → E) h)

private theorem finite_edgeSet_contractEdges {V : Type u} {E : Type v} (G : Graph V E)
    (C : Set E) [Finite E(G)] : Finite E(G.contractEdges C) :=
  Finite.of_injective (fun e ↦ (⟨e.1, ((G.edgeSet_contractEdges C).subset e.2).1⟩ : E(G)))
    fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : E(G) → E) h)

private theorem ncard_prod_bool_eq {X : Type*} [Finite X] (P : X → Bool → Prop) :
    Set.ncard {p : X × Bool | P p.1 p.2} =
      Set.ncard {x : X | P x true ∨ P x false} + Set.ncard {x : X | P x true ∧ P x false} := by
  classical
  let φ : {p : X × Bool | P p.1 p.2} ≃
      {x : X | P x true ∨ P x false} ⊕ {x : X | P x true ∧ P x false} :=
    { toFun := fun ⟨(x, b), hp⟩ ↦ if hb : b = true then Sum.inl ⟨x, Or.inl (hb ▸ hp)⟩
        else if h : P x true then Sum.inr ⟨x, h, Bool.eq_false_iff.mpr hb ▸ hp⟩
        else Sum.inl ⟨x, Or.inr (Bool.eq_false_iff.mpr hb ▸ hp)⟩
      invFun := Sum.elim
        (fun ⟨x, hx⟩ ↦ if ht : P x true then ⟨(x, true), ht⟩
            else ⟨(x, false), hx.resolve_left ht⟩)
        (fun ⟨x, hx⟩ ↦ ⟨(x, false), hx.2⟩)
      left_inv := by
        rintro ⟨⟨x, _ | _⟩, hp⟩
        · by_cases ht : P x true <;> simp [ht]
        · simp [show P x true from hp]
      right_inv := by
        rintro (⟨x, hx⟩ | ⟨x, h1, h2⟩)
        · by_cases ht : P x true <;> simp [ht]
        · simp [h1] }
  have hcard := Nat.card_congr φ
  rwa [Nat.card_coe_set_eq, Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq] at hcard

private theorem arrowWalk_of_reachable {V : Type u} {E : Type v} {H : Graph V E}
    {Q : V(H) → V(H) → Type*}
    (hQ : ∀ {u v : V(H)} {e : E}, H.IsLink e u.1 v.1 →
      Nonempty (ArrowWalk Q u v) ∧ Nonempty (ArrowWalk Q v u))
    {a b : V} (p : H.Walk a b) (ha : a ∈ V(H)) (hb : b ∈ V(H)) :
    Nonempty (ArrowWalk Q ⟨a, ha⟩ ⟨b, hb⟩) := by
  induction p with
  | nil => exact ⟨ArrowWalk.nil _⟩
  | @cons u m _ e he _ ih =>
    obtain ⟨w₁⟩ := (hQ (u := ⟨u, ha⟩) (v := ⟨m, he.right_mem⟩) he).1
    obtain ⟨w₂⟩ := ih he.right_mem hb
    exact ⟨w₁.comp w₂⟩

private def mapWalkOfRestrict {V : Type u} {E : Type v} {G H : Graph V E}
    {oH : H.Orientation} {oG : G.Orientation} (hHG : H ≤ G) (ho : oG.restrict hHG = oH)
    {u v : V(H)} (p : ArrowWalk oH.Hom u v) :
    ArrowWalk oG.Hom (Set.inclusion hHG.vertexSet_mono u) (Set.inclusion hHG.vertexSet_mono v) :=
  mapArrowWalk (Set.inclusion hHG.vertexSet_mono)
    (fun _ _ a ↦ ⟨Set.inclusion hHG.edgeSet_mono a.edge,
      Subtype.ext ((oG.coe_restrict_tail hHG a.edge).symm.trans
        (by rw [ho]; exact congrArg Subtype.val a.tail_eq)),
      Subtype.ext ((oG.coe_restrict_head hHG a.edge).symm.trans
        (by rw [ho]; exact congrArg Subtype.val a.head_eq))⟩) p

private abbrev contractVertex {V : Type u} {E : Type v} (G : Graph V E) (A : Set E) (v : V(G)) :
    V(G.contractEdges A) :=
  ⟨G.contractProj A v.1, by rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ v.2⟩

private abbrev toContractEdge {V : Type u} {E : Type v} (G : Graph V E) (A : Set E)
    (e : E(G.deleteEdges A)) : E(G.contractEdges A) :=
  ⟨e.1, by rw [edgeSet_contractEdges]; exact e.2⟩

private abbrev ofContractEdge {V : Type u} {E : Type v} (G : Graph V E) (A : Set E)
    (e : E(G.contractEdges A)) : E(G.deleteEdges A) :=
  ⟨e.1, (G.edgeSet_contractEdges A).subset e.2⟩

private def pushContractOrientation {V : Type u} {E : Type v} {G : Graph V E} (A : Set E)
    (o' : (G.deleteEdges A).Orientation) : (G.contractEdges A).Orientation where
  tail e := contractVertex G A (o'.tail (ofContractEdge G A e))
  head e := contractVertex G A (o'.head (ofContractEdge G A e))
  isLink e := by
    rw [contractEdges_isLink]
    have hl := o'.isLink (ofContractEdge G A e); rw [deleteEdges_isLink] at hl
    exact ⟨_, _, hl.1, hl.2, rfl, rfl⟩

private noncomputable def extendEdge {V : Type u} {E : Type v} {G : Graph V E} {e : E} {x y : V}
    (o' : (G.deleteEdges {e}).Orientation) (hlink : G.IsLink e x y) (dir : Bool) :
    G.Orientation := by
  classical
  exact
    { tail := fun f ↦ if hf : f.1 = e then
        if dir then ⟨x, hlink.left_mem⟩ else ⟨y, hlink.right_mem⟩
      else ⟨(o'.tail ⟨f.1, f.2, hf⟩).1, deleteEdges_le.vertexSet_mono (o'.tail _).2⟩
      head := fun f ↦ if hf : f.1 = e then
        if dir then ⟨y, hlink.right_mem⟩ else ⟨x, hlink.left_mem⟩
      else ⟨(o'.head ⟨f.1, f.2, hf⟩).1, deleteEdges_le.vertexSet_mono (o'.head _).2⟩
      isLink := fun f ↦ by
        by_cases hf : f.1 = e
        · cases dir
          · simp only [hf, Bool.false_eq_true, ↓reduceDIte, ↓reduceIte]; exact hlink.symm
          · simp only [hf, ↓reduceDIte, ↓reduceIte]; exact hlink
        · simp [hf, deleteEdges_le.isLink_mono (o'.isLink ⟨f.1, f.2, hf⟩)] }

private theorem extendEdge_restrict {V : Type u} {E : Type v} {G : Graph V E} {e : E} {x y : V}
    (o' : (G.deleteEdges {e}).Orientation) (hlink : G.IsLink e x y) (dir : Bool) :
    (extendEdge o' hlink dir).restrict deleteEdges_le = o' := by
  ext f; rw [Orientation.coe_restrict_tail]
  have hf : f.1 ≠ e := f.2.2; simp [extendEdge, hf]

private theorem eq_extendEdge {V : Type u} {E : Type v} {G : Graph V E} {e : E} {x y : V}
    (o : G.Orientation) (hlink : G.IsLink e x y) :
    let _inst := Classical.decEq V
    o = extendEdge (o.restrict deleteEdges_le) hlink
      (decide ((o.tail ⟨e, hlink.edge_mem⟩ : V) = x)) := by
  classical
  refine Orientation.ext fun f ↦ Subtype.ext ?_
  by_cases hf : f.1 = e
  · have hpair := (o.isLink f).eq_and_eq_or_eq_and_eq (hf ▸ hlink)
    have hval : (o.tail f : V) = (o.tail ⟨e, hlink.edge_mem⟩ : V) := by
      congr 2; exact Subtype.ext hf
    simp only [extendEdge, hf, ↓reduceDIte]; split_ifs with hdir
    · rw [hval]; exact decide_eq_true_eq.mp hdir
    · exact (hpair.resolve_left fun h ↦ hdir (decide_eq_true_eq.mpr (hval.symm.trans h.1))).1
  · have hne : f.1 ∉ ({e} : Set E) := hf
    simp only [extendEdge, hf, ↓reduceDIte]
    exact (o.coe_restrict_tail deleteEdges_le ⟨f.1, f.2, hne⟩).symm

private theorem exists_restrict_walk_of_notMem {V : Type u} {E : Type v} {G : Graph V E} {e : E}
    {o : G.Orientation} {o' : (G.deleteEdges {e}).Orientation} (ho : o.restrict deleteEdges_le = o')
    {u v : V(G)} (p : ArrowWalk o.Hom u v) (hp : ∀ a ∈ p.arrows, a.2.2.edge.1 ≠ e) :
    ∃ q : ArrowWalk o'.Hom ⟨u.1, by simp⟩ ⟨v.1, by simp⟩, q.length = p.length := by
  induction p with
  | nil => exact ⟨ArrowWalk.nil _, rfl⟩
  | @cons w z p a ih =>
    obtain ⟨q, hq⟩ := ih fun b hb ↦ hp b (by simp [hb])
    let e' : E(G.deleteEdges {e}) := ⟨a.edge.1, a.edge.2, hp ⟨_, _, a⟩ (by simp)⟩
    have ht := (o.coe_restrict_tail deleteEdges_le e').trans (congrArg Subtype.val a.tail_eq)
    have hh := (o.coe_restrict_head deleteEdges_le e').trans (congrArg Subtype.val a.head_eq)
    rw [ho] at ht hh
    exact ⟨q.cons ⟨e', Subtype.ext ht, Subtype.ext hh⟩, by simp [hq]⟩

end PrivateHelpers

section SignedAndBidir

variable {V : Type u} {E : Type v} {G : Graph V E}

/-- An orientation is totally cyclic if every actual edge's head can reach its tail. -/
def Orientation.IsTotallyCyclic (o : G.Orientation) : Prop :=
  ∀ e : E(G), Nonempty (ArrowWalk o.Hom (o.head e) (o.tail e))

/-- Definitional unfolding of `Graph.Orientation.IsTotallyCyclic`. -/
theorem Orientation.isTotallyCyclic_def (o : G.Orientation) :
    o.IsTotallyCyclic ↔ ∀ e : E(G), Nonempty (ArrowWalk o.Hom (o.head e) (o.tail e)) :=
  Iff.rfl

/-- A signed orientation of `G` records an orientation plus a Boolean sign for each loop edge. -/
@[ext]
structure SignedOrientation (G : Graph V E) where
  /-- The underlying multigraph orientation. -/
  toOrientation : G.Orientation
  /-- An explicit Boolean direction chosen on each loop edge. -/
  loopDir : {e : E(G) // ∃ x, G.IsLoopAt e.1 x} → Bool

private noncomputable def signedEquivBool (o₀ : G.Orientation) :
    G.SignedOrientation ≃ (E(G) → Bool) := by
  classical
  exact
    { toFun := fun s e ↦ if h : ∃ x, G.IsLoopAt e.1 x then s.loopDir ⟨e, h⟩
        else decide (s.toOrientation.tail e = o₀.tail e)
      invFun := fun f ↦
        { toOrientation :=
            { tail := fun e ↦ if f e then o₀.tail e else o₀.head e
              head := fun e ↦ if f e then o₀.head e else o₀.tail e
              isLink := fun e ↦ by
                by_cases hfe : f e <;> simp [hfe, o₀.isLink e, (o₀.isLink e).symm] }
          loopDir := fun ⟨e, _⟩ ↦ f e }
      left_inv := fun s ↦ by
        ext e
        · dsimp only; by_cases h1 : ∃ x, G.IsLoopAt e.1 x
          · have ⟨x, hx⟩ := h1
            have hth : o₀.tail e = o₀.head e := (o₀.tail_eq_head_iff_isLoopAt e).mpr <| by
              have h0 := (o₀.isLink e).eq_and_eq_or_eq_and_eq (isLink_self_iff.mpr hx)
              rw [h0.elim And.left And.left]; exact hx
            have hst := s.toOrientation.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₀ e
            simp only [h1, ↓reduceDIte]
            by_cases hdir : s.loopDir ⟨e, h1⟩ = true
            · simp only [hdir, ↓reduceIte]
              exact hst.elim (fun h ↦ congrArg Subtype.val h.1.symm)
                (fun h ↦ (congrArg Subtype.val hth).trans (congrArg Subtype.val h.1.symm))
            · simp only [hdir, Bool.false_eq_true, ↓reduceIte]
              exact hst.elim (fun h ↦ (congrArg Subtype.val hth.symm).trans
                (congrArg Subtype.val h.1.symm)) (fun h ↦ congrArg Subtype.val h.1.symm)
          · simp only [h1, ↓reduceDIte]
            by_cases ht : s.toOrientation.tail e = o₀.tail e
            · simp [ht]
            · simp [ht, congrArg Subtype.val
                ((s.toOrientation.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₀ e).resolve_left
                  fun h ↦ ht h.1).1]
        · simp [e.2]
      right_inv := fun f ↦ funext fun e ↦ by
        dsimp only; by_cases h1 : ∃ x, G.IsLoopAt e.1 x
        · simp [h1]
        · simp only [h1, ↓reduceDIte]
          have hne : o₀.tail e ≠ o₀.head e := fun h ↦
            h1 ⟨(o₀.tail e).1, (o₀.tail_eq_head_iff_isLoopAt e).mp h⟩
          by_cases hfe : f e = true <;> simp [hfe, hne.symm] }

namespace SignedOrientation

/-- Every multigraph with finitely many edges has finitely many signed orientations. -/
theorem finite (G : Graph V E) [Finite E(G)] : Finite G.SignedOrientation :=
  Finite.of_equiv (E(G) → Bool) (signedEquivBool (Orientation.ofEdgeEnds G)).symm

local instance instFiniteSignedOrientation [Finite E(G)] : Finite G.SignedOrientation := finite G

/-- On a loopless multigraph, signed orientations are canonically equivalent to orientations. -/
def looplessEquiv (G : Graph V E) [G.Loopless] : G.SignedOrientation ≃ G.Orientation where
  toFun := toOrientation
  invFun o := ⟨o, fun e ↦ False.elim (let ⟨x, hx⟩ := e.2; G.not_isLoopAt e.1.1 x hx)⟩
  left_inv _ := SignedOrientation.ext (Orientation.ext fun _ ↦ rfl)
    (funext fun e ↦ False.elim (let ⟨x, hx⟩ := e.2; G.not_isLoopAt e.1.1 x hx))
  right_inv _ := rfl

/-- Forward evaluation of `Graph.SignedOrientation.looplessEquiv`. -/
@[simp]
theorem looplessEquiv_apply (G : Graph V E) [G.Loopless] (s : G.SignedOrientation) :
    looplessEquiv G s = s.toOrientation := by
  rw [looplessEquiv]; rfl

/-- Underlying orientation of the inverse of `Graph.SignedOrientation.looplessEquiv`. -/
@[simp]
theorem looplessEquiv_symm_toOrientation (G : Graph V E) [G.Loopless] (o : G.Orientation) :
    ((looplessEquiv G).symm o).toOrientation = o := by
  rw [looplessEquiv]; rfl

/-- A signed orientation is totally cyclic. -/
def IsTotallyCyclic (o : G.SignedOrientation) : Prop :=
  o.toOrientation.IsTotallyCyclic

/-- Definitional unfolding of `Graph.SignedOrientation.IsTotallyCyclic`. -/
theorem isTotallyCyclic_def (o : G.SignedOrientation) :
    o.IsTotallyCyclic ↔ ∀ e : E(G),
      Nonempty (ArrowWalk o.toOrientation.Hom (o.toOrientation.head e)
        (o.toOrientation.tail e)) := by
  rw [IsTotallyCyclic, Orientation.isTotallyCyclic_def]

/-- Total cyclicity of a signed orientation reduces to its underlying orientation. -/
@[simp]
theorem isTotallyCyclic_iff_toOrientation (o : G.SignedOrientation) :
    o.IsTotallyCyclic ↔ o.toOrientation.IsTotallyCyclic := by
  rw [IsTotallyCyclic]

end SignedOrientation

private theorem arrowWalk_pair_of_isTotallyCyclic {H : Graph V E} {o : H.Orientation}
    (ho : o.IsTotallyCyclic) {u v : V(H)} {e : E} (he : H.IsLink e u.1 v.1) :
    Nonempty (ArrowWalk o.Hom u v) ∧ Nonempty (ArrowWalk o.Hom v u) := by
  obtain ⟨w⟩ := ho ⟨e, he.edge_mem⟩
  rcases (o.isLink ⟨e, he.edge_mem⟩).eq_and_eq_or_eq_and_eq he with ⟨ht, hh⟩ | ⟨ht, hh⟩
  · exact ⟨⟨(ArrowWalk.nil _).cons ⟨⟨e, he.edge_mem⟩, Subtype.ext ht, Subtype.ext hh⟩⟩,
      ⟨walkCast (Subtype.ext hh) (Subtype.ext ht) w⟩⟩
  · exact ⟨⟨walkCast (Subtype.ext hh) (Subtype.ext ht) w⟩,
      ⟨(ArrowWalk.nil _).cons ⟨⟨e, he.edge_mem⟩, Subtype.ext ht, Subtype.ext hh⟩⟩⟩

/-- On a connected multigraph, an orientation is totally cyclic iff it is strongly connected. -/
theorem Connected.isTotallyCyclic_iff_isStronglyConnected (hG : G.Connected) (o : G.Orientation) :
    o.IsTotallyCyclic ↔ @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩ := by
  refine ⟨fun ho x y ↦ ?_, fun hsc e ↦ @Quiver.IsStronglyConnected.nonempty_path _ ⟨o.Hom⟩ hsc _ _⟩
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.reachable x.2 y.2)
  exact arrowWalk_of_reachable (fun he ↦ arrowWalk_pair_of_isTotallyCyclic ho he) p x.2 y.2

/-- Mixed arrow family on `V(G)` relative to `A` and `o' : (G \ A).Orientation`: edges outside `A`
traverse forward along `o'`, while edges in `A` may traverse in either direction. -/
inductive BidirHom {G : Graph V E} (A : Set E) (o' : (G.deleteEdges A).Orientation)
    (u v : V(G)) : Type v
  | orient (e : E(G.deleteEdges A)) (ht : (o'.tail e).1 = u.1) (hh : (o'.head e).1 = v.1) :
      BidirHom A o' u v
  | bidir (e : E) (he : e ∈ A) (hlink : G.IsLink e u.1 v.1) : BidirHom A o' u v

private def BidirHom.orientEdge {A : Set E} (o' : (G.deleteEdges A).Orientation)
    (e : E(G.deleteEdges A)) :
    BidirHom A o' ⟨(o'.tail e).1, deleteEdges_le.vertexSet_mono (o'.tail e).2⟩
      ⟨(o'.head e).1, deleteEdges_le.vertexSet_mono (o'.head e).2⟩ :=
  BidirHom.orient e rfl rfl

/-- An orientation of `G \ A` is totally cyclic with bidirectional `A` if every edge outside `A`
has a mixed return walk from its head to its tail. -/
def Orientation.IsTotallyCyclicWithBidir (A : Set E) (o' : (G.deleteEdges A).Orientation) : Prop :=
  ∀ e : E(G.deleteEdges A),
    Nonempty (ArrowWalk (BidirHom A o')
      ⟨(o'.head e).1, deleteEdges_le.vertexSet_mono (o'.head e).2⟩
      ⟨(o'.tail e).1, deleteEdges_le.vertexSet_mono (o'.tail e).2⟩)

/-- Definitional unfolding of `Graph.Orientation.IsTotallyCyclicWithBidir`. -/
theorem Orientation.isTotallyCyclicWithBidir_def (A : Set E) (o' : (G.deleteEdges A).Orientation) :
    o'.IsTotallyCyclicWithBidir A ↔ ∀ e : E(G.deleteEdges A),
      Nonempty (ArrowWalk (BidirHom A o')
        ⟨(o'.head e).1, deleteEdges_le.vertexSet_mono (o'.head e).2⟩
        ⟨(o'.tail e).1, deleteEdges_le.vertexSet_mono (o'.tail e).2⟩) := by
  rw [Orientation.IsTotallyCyclicWithBidir]

/-- An orientation of `G \ A` is strongly connected with bidirectional `A` if `BidirHom A o'` is
strongly connected on `V(G)`. -/
def Orientation.IsStronglyConnectedWithBidir (A : Set E)
    (o' : (G.deleteEdges A).Orientation) : Prop :=
  @Quiver.IsStronglyConnected V(G) ⟨BidirHom A o'⟩

/-- Definitional unfolding of `Graph.Orientation.IsStronglyConnectedWithBidir`. -/
theorem Orientation.isStronglyConnectedWithBidir_def (A : Set E)
    (o' : (G.deleteEdges A).Orientation) :
    o'.IsStronglyConnectedWithBidir A ↔ @Quiver.IsStronglyConnected V(G) ⟨BidirHom A o'⟩ := by
  rw [Orientation.IsStronglyConnectedWithBidir]

/-- Signed version of `Graph.Orientation.IsTotallyCyclicWithBidir`. -/
def SignedOrientation.IsTotallyCyclicWithBidir (A : Set E)
    (o' : (G.deleteEdges A).SignedOrientation) : Prop :=
  o'.toOrientation.IsTotallyCyclicWithBidir A

/-- Definitional unfolding of `Graph.SignedOrientation.IsTotallyCyclicWithBidir`. -/
theorem SignedOrientation.isTotallyCyclicWithBidir_def (A : Set E)
    (o' : (G.deleteEdges A).SignedOrientation) :
    o'.IsTotallyCyclicWithBidir A ↔ o'.toOrientation.IsTotallyCyclicWithBidir A := by
  rw [SignedOrientation.IsTotallyCyclicWithBidir]

/-- Signed version of `Graph.Orientation.IsStronglyConnectedWithBidir`. -/
def SignedOrientation.IsStronglyConnectedWithBidir (A : Set E)
    (o' : (G.deleteEdges A).SignedOrientation) : Prop :=
  o'.toOrientation.IsStronglyConnectedWithBidir A

/-- Definitional unfolding of `Graph.SignedOrientation.IsStronglyConnectedWithBidir`. -/
theorem SignedOrientation.isStronglyConnectedWithBidir_def (A : Set E)
    (o' : (G.deleteEdges A).SignedOrientation) :
    o'.IsStronglyConnectedWithBidir A ↔ o'.toOrientation.IsStronglyConnectedWithBidir A := by
  rw [SignedOrientation.IsStronglyConnectedWithBidir]

/-- On a connected multigraph, `IsTotallyCyclicWithBidir` and `IsStronglyConnectedWithBidir`
coincide for orientations of `G \ A`. -/
theorem Connected.isTotallyCyclicWithBidir_iff_isStronglyConnectedWithBidir (hG : G.Connected)
    (A : Set E) (o' : (G.deleteEdges A).Orientation) :
    o'.IsTotallyCyclicWithBidir A ↔ o'.IsStronglyConnectedWithBidir A := by
  classical
  rw [Orientation.isStronglyConnectedWithBidir_def]
  refine ⟨fun ho' x y ↦ ?_,
    fun hsc e ↦ @Quiver.IsStronglyConnected.nonempty_path _ ⟨BidirHom A o'⟩ hsc _ _⟩
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp (hG.reachable x.2 y.2)
  exact arrowWalk_of_reachable (fun {u v e} he ↦ by
    by_cases heA : e ∈ A
    · exact ⟨⟨(ArrowWalk.nil _).cons (BidirHom.bidir e heA he)⟩,
        ⟨(ArrowWalk.nil _).cons (BidirHom.bidir e heA he.symm)⟩⟩
    · let e' : E(G.deleteEdges A) := ⟨e, he.edge_mem, heA⟩
      obtain ⟨w⟩ := ho' e'
      have hdl : (G.deleteEdges A).IsLink e u.1 v.1 := by rw [deleteEdges_isLink]; exact ⟨he, heA⟩
      rcases (o'.isLink e').eq_and_eq_or_eq_and_eq hdl with ⟨ht, hh⟩ | ⟨ht, hh⟩
      · exact ⟨⟨(ArrowWalk.nil _).cons (BidirHom.orient e' ht hh)⟩,
          ⟨walkCast (Subtype.ext hh) (Subtype.ext ht) w⟩⟩
      · exact ⟨⟨walkCast (Subtype.ext hh) (Subtype.ext ht) w⟩,
          ⟨(ArrowWalk.nil _).cons (BidirHom.orient e' ht hh)⟩⟩) p x.2 y.2

/-- Signed version of `Connected.isTotallyCyclicWithBidir_iff_isStronglyConnectedWithBidir`. -/
theorem Connected.signed_isTotallyCyclicWithBidir_iff_isStronglyConnectedWithBidir
    (hG : G.Connected) (A : Set E) (o' : (G.deleteEdges A).SignedOrientation) :
    o'.IsTotallyCyclicWithBidir A ↔ o'.IsStronglyConnectedWithBidir A :=
  hG.isTotallyCyclicWithBidir_iff_isStronglyConnectedWithBidir A o'.toOrientation

private theorem restrictWalkToBidir {A : Set E} (o' : (G.deleteEdges A).Orientation)
    {x y : V(G)} (hreach : (G.restrict A).Reachable x.1 y.1) :
    Nonempty (ArrowWalk (BidirHom A o') x y) := by
  obtain ⟨-, ⟨q⟩⟩ := reachable_def.mp hreach
  exact arrowWalk_of_reachable (fun {u v e} he ↦ by
    rw [restrict_isLink] at he
    exact ⟨⟨(ArrowWalk.nil _).cons (BidirHom.bidir e he.1 he.2)⟩,
      ⟨(ArrowWalk.nil _).cons (BidirHom.bidir e he.1 he.2.symm)⟩⟩) q x.2 y.2

private theorem isTotallyCyclicWithBidir_iff_pushContract {A : Set E}
    (o' : (G.deleteEdges A).Orientation) :
    o'.IsTotallyCyclicWithBidir A ↔ (pushContractOrientation A o').IsTotallyCyclic := by
  let oc := pushContractOrientation A o'
  constructor
  · intro ho' eC; obtain ⟨w⟩ := ho' (ofContractEdge G A eC)
    have hmap : ∀ {u v : V(G)}, ArrowWalk (BidirHom A o') u v →
        Nonempty (ArrowWalk oc.Hom (contractVertex G A u) (contractVertex G A v)) := fun w ↦ by
      induction w with
      | nil => exact ⟨ArrowWalk.nil _⟩
      | cons _ a ih =>
        obtain ⟨w'⟩ := ih; cases a with
        | orient f ht hh =>
          exact ⟨w'.cons ⟨toContractEdge G A f,
            Subtype.ext (congrArg (G.contractProj A) ht),
            Subtype.ext (congrArg (G.contractProj A) hh)⟩⟩
        | bidir e he hlink =>
          have huv : contractVertex G A _ = contractVertex G A _ := Subtype.ext <|
            (G.contractProj_eq_iff_reachable_restrict hlink.left_mem).mpr
              (IsLink.reachable (e := e) (by rw [restrict_isLink]; exact ⟨he, hlink⟩))
          exact ⟨walkCast rfl huv w'⟩
    exact hmap w
  · intro hoc e'; obtain ⟨q⟩ := hoc (toContractEdge G A e')
    have hlift : ∀ {u v : V(G.contractEdges A)} (r : ArrowWalk oc.Hom u v) (x y : V(G)),
        G.contractProj A x.1 = u.1 → G.contractProj A y.1 = v.1 →
        Nonempty (ArrowWalk (BidirHom A o') x y) := by
      intro u v r; induction r with
      | nil =>
        exact fun x y hx hy ↦ restrictWalkToBidir o'
          ((G.contractProj_eq_iff_reachable_restrict x.2).mp (hx.trans hy.symm))
      | @cons u₁ v₁ r' b ih =>
        intro x y hx hy
        let e_b := ofContractEdge G A b.edge
        let t_b : V(G) := ⟨(o'.tail e_b).1, deleteEdges_le.vertexSet_mono (o'.tail e_b).2⟩
        let h_b : V(G) := ⟨(o'.head e_b).1, deleteEdges_le.vertexSet_mono (o'.head e_b).2⟩
        have ht_b : G.contractProj A t_b.1 = u₁.1 := by
          simpa [oc, pushContractOrientation, e_b] using congrArg Subtype.val b.tail_eq
        have hh_b : G.contractProj A h_b.1 = v₁.1 := by
          simpa [oc, pushContractOrientation, e_b] using congrArg Subtype.val b.head_eq
        obtain ⟨w₁⟩ := ih x t_b hx ht_b
        obtain ⟨w₂⟩ := restrictWalkToBidir o'
          ((G.contractProj_eq_iff_reachable_restrict h_b.2).mp (hh_b.trans hy.symm))
        exact ⟨(w₁.cons (BidirHom.orientEdge o' e_b)).comp w₂⟩
    exact hlift q ⟨(o'.head e').1, deleteEdges_le.vertexSet_mono (o'.head e').2⟩
      ⟨(o'.tail e').1, deleteEdges_le.vertexSet_mono (o'.tail e').2⟩ rfl rfl

/-- Canonical bijection between signed orientations of `G \ A` and `G / A`. -/
noncomputable def contractSignedEquiv (G : Graph V E) (A : Set E) :
    (G.deleteEdges A).SignedOrientation ≃ (G.contractEdges A).SignedOrientation :=
  let o₀_del := Orientation.ofEdgeEnds (G.deleteEdges A)
  let eEdge : E(G.deleteEdges A) ≃ E(G.contractEdges A) :=
    { toFun := toContractEdge G A, invFun := ofContractEdge G A
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl }
  (signedEquivBool o₀_del).trans <|
    (Equiv.arrowCongr eEdge (Equiv.refl Bool)).trans
      (signedEquivBool (pushContractOrientation A o₀_del)).symm

private theorem contractSignedEquiv_toOrientation (A : Set E)
    (s : (G.deleteEdges A).SignedOrientation) :
    (contractSignedEquiv G A s).toOrientation = pushContractOrientation A s.toOrientation := by
  classical
  ext eC
  let o₀_del := Orientation.ofEdgeEnds (G.deleteEdges A)
  let e' := ofContractEdge G A eC
  simp only [contractSignedEquiv, Equiv.trans_apply, Equiv.arrowCongr_apply, signedEquivBool,
    Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  change (if _ then (pushContractOrientation A o₀_del).tail eC else
      (pushContractOrientation A o₀_del).head eC).1 = _
  by_cases hC : ∃ x, (G.contractEdges A).IsLoopAt eC.1 x
  · obtain ⟨x, hx⟩ := hC
    have h1 := ((pushContractOrientation A o₀_del).isLink eC).eq_and_eq_or_eq_and_eq
      (isLink_self_iff.mpr hx)
    have h2 := ((pushContractOrientation A s.toOrientation).isLink eC).eq_and_eq_or_eq_and_eq
      (isLink_self_iff.mpr hx)
    have ht1 : G.contractProj A (o₀_del.tail e').1 = x := by
      simpa [pushContractOrientation, e'] using h1.elim And.left And.left
    have hh1 : G.contractProj A (o₀_del.head e').1 = x := by
      simpa [pushContractOrientation, e'] using h1.elim And.right And.right
    have ht2 : G.contractProj A (s.toOrientation.tail e').1 = x := by
      simpa [pushContractOrientation, e'] using h2.elim And.left And.left
    split_ifs
    · exact ht1.trans ht2.symm
    · exact hh1.trans ht2.symm
  · have hndel : ¬ ∃ x, (G.deleteEdges A).IsLoopAt e'.1 x := fun ⟨x, hx⟩ ↦
      hC ⟨G.contractProj A x, isLink_self_iff.mp (by
        rw [contractEdges_isLink]
        exact ⟨x, x, deleteEdges_le.isLink_mono hx, e'.2.2, rfl, rfl⟩)⟩
    split_ifs with hb
    · dsimp only [Function.comp_apply, Equiv.refl_apply] at hb
      split_ifs at hb with hloop
      · exact absurd hloop hndel
      · rw [decide_eq_true_eq] at hb
        simp only [pushContractOrientation, o₀_del]
        exact congrArg (fun x : V(G.deleteEdges A) ↦ G.contractProj A x.1) hb.symm
    · dsimp only [Function.comp_apply, Equiv.refl_apply] at hb
      split_ifs at hb with hloop
      · exact absurd hloop hndel
      · rw [decide_eq_true_eq] at hb
        have heq :=
          (s.toOrientation.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₀_del e').resolve_left
            (fun h ↦ hb h.1)
        simp only [pushContractOrientation]
        exact congrArg (fun x : V(G.deleteEdges A) ↦ G.contractProj A x.1) heq.1.symm

/-- Endpoint tail projection of `Graph.contractSignedEquiv`. -/
@[simp]
theorem contractSignedEquiv_tail_val (A : Set E) (s : (G.deleteEdges A).SignedOrientation)
    (e : E(G.contractEdges A)) :
    ((contractSignedEquiv G A s).toOrientation.tail e).1 =
      G.contractProj A (s.toOrientation.tail ⟨e.1, (G.edgeSet_contractEdges A).subset e.2⟩).1 := by
  rw [contractSignedEquiv_toOrientation]; rfl

/-- Endpoint head projection of `Graph.contractSignedEquiv`. -/
@[simp]
theorem contractSignedEquiv_head_val (A : Set E) (s : (G.deleteEdges A).SignedOrientation)
    (e : E(G.contractEdges A)) :
    ((contractSignedEquiv G A s).toOrientation.head e).1 =
      G.contractProj A (s.toOrientation.head ⟨e.1, (G.edgeSet_contractEdges A).subset e.2⟩).1 := by
  rw [contractSignedEquiv_toOrientation]; rfl

/-- `Graph.contractSignedEquiv` matches bidirectional total cyclicity on `G \ A` with ordinary
total cyclicity on `G / A`. -/
theorem isTotallyCyclicWithBidir_iff_contractSignedEquiv (A : Set E)
    (s : (G.deleteEdges A).SignedOrientation) :
    s.IsTotallyCyclicWithBidir A ↔ (contractSignedEquiv G A s).IsTotallyCyclic := by
  rw [SignedOrientation.isTotallyCyclicWithBidir_def, SignedOrientation.IsTotallyCyclic,
    contractSignedEquiv_toOrientation, isTotallyCyclicWithBidir_iff_pushContract]

/-- Cardinality of totally cyclic signed orientations of `G \ A` with bidirectional `A` equals
the totally cyclic signed orientation count of `G / A`. -/
theorem ncard_totallyCyclicWithBidir_eq_contractEdges (A : Set E) :
    Set.ncard {o' : (G.deleteEdges A).SignedOrientation | o'.IsTotallyCyclicWithBidir A} =
      Set.ncard {oc : (G.contractEdges A).SignedOrientation | oc.IsTotallyCyclic} :=
  Set.ncard_congr'
    { toFun := fun ⟨s, hs⟩ ↦
        ⟨contractSignedEquiv G A s, (isTotallyCyclicWithBidir_iff_contractSignedEquiv A s).1 hs⟩
      invFun := fun ⟨sc, hsc⟩ ↦
        ⟨(contractSignedEquiv G A).symm sc,
          (isTotallyCyclicWithBidir_iff_contractSignedEquiv A _).2 (by simpa using hsc)⟩
      left_inv := fun ⟨s, _⟩ ↦ Subtype.ext ((contractSignedEquiv G A).left_inv s)
      right_inv := fun ⟨sc, _⟩ ↦ Subtype.ext ((contractSignedEquiv G A).right_inv sc) }

private theorem loopless_deleteEdges [G.Loopless] (A : Set E) : (G.deleteEdges A).Loopless :=
  ⟨fun e x h ↦ G.not_isLoopAt e x (deleteEdges_le.isLink_mono h)⟩

/-- On a loopless graph, totally cyclic orientations of `G \ A` with bidirectional `A` match
totally cyclic signed orientations of `G / A` in cardinality. -/
theorem ncard_orientation_totallyCyclicWithBidir_eq_contractEdges [G.Loopless] (A : Set E) :
    Set.ncard {o' : (G.deleteEdges A).Orientation | o'.IsTotallyCyclicWithBidir A} =
      Set.ncard {oc : (G.contractEdges A).SignedOrientation | oc.IsTotallyCyclic} := by
  have := loopless_deleteEdges (G := G) A
  rw [← ncard_totallyCyclicWithBidir_eq_contractEdges (G := G) A]
  let e := SignedOrientation.looplessEquiv (G.deleteEdges A)
  exact Set.ncard_congr'
    { toFun := fun ⟨o, ho⟩ ↦ ⟨e.symm o, ho⟩, invFun := fun ⟨s, hs⟩ ↦ ⟨e s, hs⟩
      left_inv := fun ⟨o, _⟩ ↦ Subtype.ext (e.apply_symm_apply o)
      right_inv := fun ⟨s, _⟩ ↦ Subtype.ext (e.symm_apply_apply s) }

end SignedAndBidir

section TotallyCyclicOrientations

variable {V : Type u} {E : Type v} {G : Graph V E}

local instance instFiniteOrientationTC [Finite E(G)] : Finite G.Orientation := Orientation.finite G

local instance instFiniteSignedTC [Finite E(G)] : Finite G.SignedOrientation :=
  SignedOrientation.finite G

/-- Number of totally cyclic signed orientations of a multigraph `G`. -/
noncomputable def totallyCyclicSignedCount (G : Graph V E) : ℕ :=
  Set.ncard {o : G.SignedOrientation | o.IsTotallyCyclic}

/-- Definitional unfolding of `Graph.totallyCyclicSignedCount`. -/
theorem totallyCyclicSignedCount_def (G : Graph V E) :
    G.totallyCyclicSignedCount = Set.ncard {o : G.SignedOrientation | o.IsTotallyCyclic} := by
  rw [totallyCyclicSignedCount]

/-- Number of totally cyclic (unsigned) orientations of a multigraph `G`. -/
noncomputable def totallyCyclicOrientationCount (G : Graph V E) : ℕ :=
  Set.ncard {o : G.Orientation | o.IsTotallyCyclic}

/-- Definitional unfolding of `Graph.totallyCyclicOrientationCount`. -/
theorem totallyCyclicOrientationCount_def (G : Graph V E) :
    G.totallyCyclicOrientationCount = Set.ncard {o : G.Orientation | o.IsTotallyCyclic} := by
  rw [totallyCyclicOrientationCount]

/-- Number of strongly connected orientations of a multigraph `G`. -/
noncomputable def stronglyConnectedOrientationCount (G : Graph V E) : ℕ :=
  Set.ncard {o : G.Orientation | @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩}

/-- Definitional unfolding of `Graph.stronglyConnectedOrientationCount`. -/
theorem stronglyConnectedOrientationCount_def (G : Graph V E) :
    G.stronglyConnectedOrientationCount =
      Set.ncard {o : G.Orientation | @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩} := by
  rw [stronglyConnectedOrientationCount]

/-- On a loopless multigraph, `totallyCyclicSignedCount` equals `totallyCyclicOrientationCount`. -/
theorem totallyCyclicSignedCount_eq_totallyCyclicOrientationCount [G.Loopless] :
    G.totallyCyclicSignedCount = G.totallyCyclicOrientationCount := by
  let e := SignedOrientation.looplessEquiv G
  exact Set.ncard_congr'
    { toFun := fun ⟨s, hs⟩ ↦ ⟨e s, hs⟩, invFun := fun ⟨o, ho⟩ ↦ ⟨e.symm o, ho⟩
      left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (e.symm_apply_apply s)
      right_inv := fun ⟨o, _⟩ ↦ Subtype.ext (e.apply_symm_apply o) }

/-- On a connected multigraph, `totallyCyclicOrientationCount` equals
`stronglyConnectedOrientationCount`. -/
theorem Connected.totallyCyclicOrientationCount_eq_stronglyConnectedOrientationCount
    (hG : G.Connected) :
    G.totallyCyclicOrientationCount = G.stronglyConnectedOrientationCount := by
  have heq : {o : G.Orientation | o.IsTotallyCyclic} =
      {o : G.Orientation | @Quiver.IsStronglyConnected V(G) ⟨o.Hom⟩} :=
    Set.ext fun o ↦ hG.isTotallyCyclic_iff_isStronglyConnected o
  rw [totallyCyclicOrientationCount, stronglyConnectedOrientationCount, heq]

/-- A multigraph with no actual edges has a unique (vacuously totally cyclic) signed orientation. -/
theorem totallyCyclicSignedCount_eq_one_of_edgeSet_eq_empty (hE : E(G) = ∅) :
    G.totallyCyclicSignedCount = 1 := by
  have hemp : IsEmpty E(G) := ⟨fun e ↦ by simpa [hE] using e.2⟩
  have hsub : Subsingleton G.SignedOrientation :=
    (signedEquivBool (Orientation.ofEdgeEnds G)).subsingleton
  have huniv : {o : G.SignedOrientation | o.IsTotallyCyclic} = Set.univ := by
    ext o; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact fun e ↦ hemp.elim e
  rw [totallyCyclicSignedCount, huniv, Set.ncard_univ, Nat.card_eq_one_iff_unique]
  exact ⟨hsub, ⟨(signedEquivBool (Orientation.ofEdgeEnds G)).symm fun e ↦ hemp.elim e⟩⟩

private theorem exists_restrict_walk_dropLoop {e : E} (o : G.Orientation)
    (hl : ∃ x, G.IsLoopAt e x) {u v : V(G)} (p : ArrowWalk o.Hom u v) :
    Nonempty (ArrowWalk (o.restrict (deleteEdges_le (F := {e}))).Hom u v) := by
  classical
  induction p with
  | nil => exact ⟨ArrowWalk.nil _⟩
  | @cons _ _ _ a ih =>
    obtain ⟨q⟩ := ih
    by_cases ha : a.edge.1 = e
    · have hth : o.tail a.edge = o.head a.edge := (o.tail_eq_head_iff_isLoopAt a.edge).mpr <| by
        obtain ⟨x, hx⟩ := hl
        have h1 := (o.isLink a.edge).eq_and_eq_or_eq_and_eq (isLink_self_iff.mpr (ha ▸ hx))
        rw [h1.elim And.left And.left]; exact ha ▸ hx
      exact ⟨walkCast rfl (a.tail_eq.symm.trans (hth.trans a.head_eq)) q⟩
    · let e' : E(G.deleteEdges {e}) := ⟨a.edge.1, a.edge.2, ha⟩
      exact ⟨q.cons ⟨e',
        Subtype.ext ((o.coe_restrict_tail _ e').trans (congrArg Subtype.val a.tail_eq)),
        Subtype.ext ((o.coe_restrict_head _ e').trans (congrArg Subtype.val a.head_eq))⟩⟩

/-- Loop deletion-contraction (doubling) rule for totally cyclic signed orientations. -/
theorem IsLoopAt.totallyCyclicSignedCount_eq [Finite E(G)] {e : E} {x : V}
    (h : G.IsLoopAt e x) :
    G.totallyCyclicSignedCount = 2 * (G.deleteEdges {e}).totallyCyclicSignedCount := by
  classical
  let eG : E(G) := ⟨e, h.edge_mem⟩
  let restrictSigned (s : G.SignedOrientation) : (G.deleteEdges {e}).SignedOrientation :=
    { toOrientation := s.toOrientation.restrict deleteEdges_le
      loopDir := fun f ↦ s.loopDir ⟨⟨f.1.1, f.1.2.1⟩,
        let ⟨z, hz⟩ := f.2; ⟨z, deleteEdges_le.isLink_mono hz⟩⟩ }
  let extendLoopSigned (s' : (G.deleteEdges {e}).SignedOrientation) (b : Bool) :
      G.SignedOrientation :=
    { toOrientation := extendEdge s'.toOrientation (isLink_self_iff.mpr h) true
      loopDir := fun f ↦ if hf : f.1.1 = e then b
        else s'.loopDir ⟨⟨f.1.1, f.1.2, hf⟩,
          let ⟨z, hz⟩ := f.2; ⟨z, deleteEdges_isLoopAt.mpr ⟨hz, hf⟩⟩⟩ }
  have htc : ∀ s : G.SignedOrientation,
      s.IsTotallyCyclic ↔ (restrictSigned s).IsTotallyCyclic := fun s ↦ by
    refine ⟨fun hs f ↦ ?_, fun hs f ↦ ?_⟩
    · obtain ⟨w⟩ := hs ⟨f.1, f.2.1⟩
      have ht := s.toOrientation.coe_restrict_tail (deleteEdges_le (F := {e})) f
      have hh := s.toOrientation.coe_restrict_head (deleteEdges_le (F := {e})) f
      exact (exists_restrict_walk_dropLoop s.toOrientation ⟨x, h⟩ w).map fun q ↦
        walkCast (Subtype.ext hh).symm (Subtype.ext ht).symm q
    · by_cases hf : f.1 = e
      · have hth : s.toOrientation.head f = s.toOrientation.tail f :=
          ((s.toOrientation.tail_eq_head_iff_isLoopAt f).mpr <| by
            have h1 := (s.toOrientation.isLink f).eq_and_eq_or_eq_and_eq
              (isLink_self_iff.mpr (hf ▸ h))
            rw [h1.elim And.left And.left]; exact hf ▸ h).symm
        exact ⟨walkCast rfl hth (ArrowWalk.nil (s.toOrientation.head f))⟩
      · obtain ⟨w⟩ := hs ⟨f.1, f.2, hf⟩
        have ht := s.toOrientation.coe_restrict_tail (deleteEdges_le (F := {e})) ⟨f.1, f.2, hf⟩
        have hh := s.toOrientation.coe_restrict_head (deleteEdges_le (F := {e})) ⟨f.1, f.2, hf⟩
        exact ⟨walkCast (Subtype.ext hh) (Subtype.ext ht)
          (mapWalkOfRestrict deleteEdges_le rfl w)⟩
  have hres_ext : ∀ s' b, restrictSigned (extendLoopSigned s' b) = s' := fun s' b ↦ by
    ext f
    · exact congrArg (fun o : (G.deleteEdges {e}).Orientation ↦ (o.tail f).1)
        (extendEdge_restrict s'.toOrientation (isLink_self_iff.mpr h) true)
    · have hne : f.1.1 ≠ e := by simpa using f.1.2.2
      simp [restrictSigned, extendLoopSigned, hne]
  let φ : {o : G.SignedOrientation | o.IsTotallyCyclic} ≃
      {o' : (G.deleteEdges {e}).SignedOrientation | o'.IsTotallyCyclic} × Bool :=
    { toFun := fun ⟨s, hs⟩ ↦ ⟨⟨restrictSigned s, (htc s).1 hs⟩, s.loopDir ⟨eG, x, h⟩⟩
      invFun := fun ⟨⟨s', hs'⟩, b⟩ ↦ ⟨extendLoopSigned s' b, (htc _).2 (by rwa [hres_ext])⟩
      left_inv := fun ⟨s, _⟩ ↦ Subtype.ext <| by
        ext f
        · by_cases hf : f.1 = e
          · have h1 := (s.toOrientation.isLink f).eq_and_eq_or_eq_and_eq
              (isLink_self_iff.mpr (hf ▸ h))
            simp only [extendLoopSigned, extendEdge, hf, ↓reduceDIte, ↓reduceIte]
            exact (h1.elim And.left And.left).symm
          · have hne : f.1 ∉ ({e} : Set E) := hf
            simp only [restrictSigned, extendLoopSigned, extendEdge, hf, ↓reduceDIte]
            exact s.toOrientation.coe_restrict_tail deleteEdges_le ⟨f.1, f.2, hne⟩
        · simp only [restrictSigned, extendLoopSigned]; split_ifs with hf
          · congr 2; exact Subtype.ext hf.symm
          · rfl
      right_inv := fun ⟨⟨s', _⟩, b⟩ ↦
        Prod.ext (Subtype.ext (hres_ext s' b))
          (by dsimp only [extendLoopSigned]; split_ifs with h'
              · rfl
              · exact False.elim (h' rfl)) }
  have := finite_edgeSet_deleteEdges G {e}; have := SignedOrientation.finite (G.deleteEdges {e})
  have hcard := Nat.card_congr φ
  simp only [Nat.card_coe_set_eq, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool]
    at hcard
  rw [totallyCyclicSignedCount, totallyCyclicSignedCount, hcard, mul_comm]

/-- A multigraph with a bridge has no totally cyclic signed orientations. -/
theorem IsBridge.totallyCyclicSignedCount_eq_zero {e : E} (he : G.IsBridge e) :
    G.totallyCyclicSignedCount = 0 := by
  have hemp : {o : G.SignedOrientation | o.IsTotallyCyclic} = ∅ := by
    ext o; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ho ↦ o.toOrientation.not_isBridge_of_nonempty_returnWalk ⟨e, he.mem_edgeSet⟩
      (ho ⟨e, he.mem_edgeSet⟩) he
  rw [totallyCyclicSignedCount, hemp, Set.ncard_empty]

private noncomputable def extendSignedEdge {e : E} {x y : V}
    (s' : (G.deleteEdges {e}).SignedOrientation) (hlink : G.IsLink e x y) (dir : Bool) :
    G.SignedOrientation := by
  classical
  exact
    { toOrientation := extendEdge s'.toOrientation hlink dir
      loopDir := fun f ↦ if hf : f.1.1 = e then false
        else s'.loopDir ⟨⟨f.1.1, f.1.2, hf⟩,
          let ⟨z, hz⟩ := f.2; ⟨z, deleteEdges_isLoopAt.mpr ⟨hz, hf⟩⟩⟩ }

private theorem arrowWalk_of_bidir_both {e : E} {x y : V} {o' : (G.deleteEdges {e}).Orientation}
    (hlink : G.IsLink e x y)
    (wxy : ArrowWalk o'.Hom ⟨x, hlink.left_mem⟩ ⟨y, hlink.right_mem⟩)
    (wyx : ArrowWalk o'.Hom ⟨y, hlink.right_mem⟩ ⟨x, hlink.left_mem⟩)
    {u v : V(G)} (w : ArrowWalk (BidirHom {e} o') u v) :
    Nonempty (ArrowWalk o'.Hom ⟨u.1, by simp⟩ ⟨v.1, by simp⟩) := by
  induction w with
  | nil => exact ⟨ArrowWalk.nil _⟩
  | cons _ a ih =>
    obtain ⟨w'⟩ := ih; cases a with
    | orient g ht hh => exact ⟨w'.cons (homCast (Subtype.ext ht) (Subtype.ext hh) (o'.arrow g))⟩
    | bidir g hg hgl =>
      rw [mem_singleton_iff] at hg; subst hg
      rcases hlink.eq_and_eq_or_eq_and_eq hgl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨w'.comp wxy⟩
      · exact ⟨w'.comp wyx⟩

private theorem isTotallyCyclic_extendEdge_true_iff {e : E} {x y : V}
    (o' : (G.deleteEdges {e}).Orientation) (hlink : G.IsLink e x y) :
    (extendEdge o' hlink true).IsTotallyCyclic ↔
      o'.IsTotallyCyclicWithBidir {e} ∧
        Nonempty (ArrowWalk o'.Hom ⟨y, hlink.right_mem⟩ ⟨x, hlink.left_mem⟩) := by
  let o := extendEdge o' hlink true
  have ho_res : o.restrict deleteEdges_le = o' := extendEdge_restrict o' hlink true
  have hlift_bidir : ∀ {u v : V(G)}, ArrowWalk o.Hom u v →
      Nonempty (ArrowWalk (BidirHom {e} o') u v) := fun w ↦ by
    classical
    induction w with
    | nil => exact ⟨ArrowWalk.nil _⟩
    | cons _ a ih =>
      obtain ⟨w'⟩ := ih; by_cases ha : a.edge.1 = e
      · exact ⟨w'.cons (BidirHom.bidir e (mem_singleton e) (ha ▸ a.isLink))⟩
      · let e' : E(G.deleteEdges {e}) := ⟨a.edge.1, a.edge.2, ha⟩
        have ht := (o.coe_restrict_tail (deleteEdges_le (F := {e})) e').trans
          (congrArg Subtype.val a.tail_eq)
        have hh := (o.coe_restrict_head (deleteEdges_le (F := {e})) e').trans
          (congrArg Subtype.val a.head_eq)
        rw [ho_res] at ht hh; exact ⟨w'.cons (BidirHom.orient e' ht hh)⟩
  constructor
  · intro ho; refine ⟨fun f ↦ ?_, ?_⟩
    · obtain ⟨w⟩ := ho ⟨f.1, f.2.1⟩
      have ht := o.coe_restrict_tail (deleteEdges_le (F := {e})) f
      have hh := o.coe_restrict_head (deleteEdges_le (F := {e})) f
      rw [ho_res] at ht hh
      exact (hlift_bidir w).map fun w' ↦ walkCast (Subtype.ext hh).symm (Subtype.ext ht).symm w'
    · obtain ⟨w⟩ := ho ⟨e, hlink.edge_mem⟩
      have ht : o.tail ⟨e, hlink.edge_mem⟩ = ⟨x, hlink.left_mem⟩ :=
        Subtype.ext (by simp [o, extendEdge])
      have hh : o.head ⟨e, hlink.edge_mem⟩ = ⟨y, hlink.right_mem⟩ :=
        Subtype.ext (by simp [o, extendEdge])
      rw [ht, hh] at w
      obtain ⟨q, hq, -⟩ := w.exists_isPath_arrows_subset
      have hne : ∀ a ∈ q.arrows, a.2.2.edge.1 ≠ e := fun a ha hba ↦ by
        have hsrc : a.1 = ⟨x, hlink.left_mem⟩ := Subtype.ext <| by
          have : a.2.2.edge = ⟨e, hlink.edge_mem⟩ := Subtype.ext hba
          exact (congrArg Subtype.val a.2.2.tail_eq).symm.trans (by rw [this]; simp [extendEdge])
        exact hq.fst_ne_of_mem_arrows ha hsrc
      exact ⟨(exists_restrict_walk_of_notMem ho_res q hne).choose⟩
  · rintro ⟨ho', ⟨wyx⟩⟩ f
    have wyx_o := mapWalkOfRestrict deleteEdges_le ho_res wyx
    by_cases hf : f.1 = e
    · have ht : o.tail f = ⟨x, hlink.left_mem⟩ := Subtype.ext (by simp [o, extendEdge, hf])
      have hh : o.head f = ⟨y, hlink.right_mem⟩ := Subtype.ext (by simp [o, extendEdge, hf])
      exact ⟨walkCast hh.symm ht.symm wyx_o⟩
    · let f' : E(G.deleteEdges {e}) := ⟨f.1, f.2, hf⟩
      obtain ⟨w⟩ := ho' f'
      have hxy_o : ArrowWalk o.Hom ⟨x, hlink.left_mem⟩ ⟨y, hlink.right_mem⟩ :=
        (ArrowWalk.nil _).cons ⟨⟨e, hlink.edge_mem⟩,
          Subtype.ext (by simp [o, extendEdge]), Subtype.ext (by simp [o, extendEdge])⟩
      have hconv : ∀ {u v : V(G)}, ArrowWalk (BidirHom {e} o') u v →
          Nonempty (ArrowWalk o.Hom u v) := fun {u v} w ↦ by
        induction w with
        | nil => exact ⟨ArrowWalk.nil _⟩
        | cons _ a ih =>
          obtain ⟨w'⟩ := ih; cases a with
          | orient g ht hh =>
            exact ⟨w'.comp (walkCast (Subtype.ext ht) (Subtype.ext hh)
              (mapWalkOfRestrict deleteEdges_le ho_res
                ((ArrowWalk.nil _).cons (o'.arrow g))))⟩
          | bidir g hg hgl =>
            rw [mem_singleton_iff] at hg; subst hg
            rcases hlink.eq_and_eq_or_eq_and_eq hgl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨w'.comp hxy_o⟩
            · exact ⟨w'.comp wyx_o⟩
      have ht := o.coe_restrict_tail (deleteEdges_le (F := {e})) f'
      have hh := o.coe_restrict_head (deleteEdges_le (F := {e})) f'
      rw [ho_res] at ht hh
      exact (hconv w).map fun w' ↦ walkCast (Subtype.ext hh) (Subtype.ext ht) w'

private theorem isTotallyCyclic_extendEdge_false_iff {e : E} {x y : V}
    (o' : (G.deleteEdges {e}).Orientation) (hlink : G.IsLink e x y) :
    (extendEdge o' hlink false).IsTotallyCyclic ↔
      o'.IsTotallyCyclicWithBidir {e} ∧
        Nonempty (ArrowWalk o'.Hom ⟨x, hlink.left_mem⟩ ⟨y, hlink.right_mem⟩) := by
  have heq : extendEdge o' hlink false = extendEdge o' hlink.symm true := by
    ext f; simp only [extendEdge]; by_cases hf : f.1 = e <;> simp [hf]
  rw [heq]; exact isTotallyCyclic_extendEdge_true_iff o' hlink.symm

private theorem bidir_return_dichotomy {e : E} {x y : V} (hlink : G.IsLink e x y)
    (hb : ¬ G.IsBridge e) (o' : (G.deleteEdges {e}).Orientation)
    (ho' : o'.IsTotallyCyclicWithBidir {e}) :
    Nonempty (ArrowWalk o'.Hom ⟨y, hlink.right_mem⟩ ⟨x, hlink.left_mem⟩) ∨
      Nonempty (ArrowWalk o'.Hom ⟨x, hlink.left_mem⟩ ⟨y, hlink.right_mem⟩) := by
  by_contra hnone; simp only [not_or] at hnone
  let xV : V(G) := ⟨x, hlink.left_mem⟩; let yV : V(G) := ⟨y, hlink.right_mem⟩
  let P₁ : Set V(G) := {v | Nonempty (ArrowWalk o'.Hom xV v)}
  let U : Set V(G) := {v | Nonempty (ArrowWalk o'.Hom yV v)}
  have hyP : yV ∉ P₁ := hnone.2
  have hP_closed : ∀ {u v : V(G)}, o'.Hom u v → u ∈ P₁ → v ∈ P₁ := fun a ⟨w⟩ ↦ ⟨w.cons a⟩
  have hU_closed : ∀ {u v : V(G)}, o'.Hom u v → u ∈ U → v ∈ U := fun a ⟨w⟩ ↦ ⟨w.cons a⟩
  have hexit : ∀ {a b : V(G)} (w : ArrowWalk (BidirHom {e} o') a b), a ∈ P₁ →
      Nonempty (ArrowWalk o'.Hom a xV) ∨ (b ∈ P₁ ∧ Nonempty (ArrowWalk o'.Hom a b)) := by
    intro a b w ha; induction w with
    | nil => exact Or.inr ⟨ha, ⟨ArrowWalk.nil a⟩⟩
    | @cons m _ _ c ih =>
      rcases ih with hxw | ⟨hm, ⟨w₀⟩⟩
      · exact Or.inl hxw
      · cases c with
        | orient f ht hh =>
          have a' := homCast (Subtype.ext ht) (Subtype.ext hh) (o'.arrow f)
          exact Or.inr ⟨hP_closed a' hm, ⟨w₀.cons a'⟩⟩
        | bidir g hg hgl =>
          rw [mem_singleton_iff] at hg; subst hg
          rcases hlink.eq_and_eq_or_eq_and_eq hgl with ⟨hm_eq, _⟩ | ⟨_, hm_eq⟩
          · exact Or.inl ⟨walkCast rfl (show m = xV from Subtype.ext hm_eq.symm) w₀⟩
          · exact absurd ((show m = yV from Subtype.ext hm_eq.symm) ▸ hm) hyP
  have hleaveU : ∀ {a b : V(G)} (w : ArrowWalk (BidirHom {e} o') a b),
      a ∈ P₁ → b ∉ P₁ → b ∈ U := by
    intro a b w ha hbP; induction w with
    | nil => exact absurd ha hbP
    | @cons m b' _ c ih =>
      by_cases hmP : m ∈ P₁
      · cases c with
        | orient f ht hh =>
          exact absurd (hP_closed (homCast (Subtype.ext ht) (Subtype.ext hh) (o'.arrow f)) hmP) hbP
        | bidir g hg hgl =>
          rw [mem_singleton_iff] at hg; subst hg
          rcases hlink.eq_and_eq_or_eq_and_eq hgl with ⟨_, hby⟩ | ⟨hbx, _⟩
          · exact (show yV = b' from Subtype.ext hby) ▸ ⟨ArrowWalk.nil yV⟩
          · exact absurd ((show xV = b' from Subtype.ext hbx) ▸ ⟨ArrowWalk.nil xV⟩) hbP
      · have hmU := ih hmP; cases c with
        | orient f ht hh =>
          exact hU_closed (homCast (Subtype.ext ht) (Subtype.ext hh) (o'.arrow f)) hmU
        | bidir g hg hgl =>
          rw [mem_singleton_iff] at hg; subst hg
          rcases hlink.eq_and_eq_or_eq_and_eq hgl with ⟨_, hby⟩ | ⟨hbx, _⟩
          · exact (show yV = b' from Subtype.ext hby) ▸ ⟨ArrowWalk.nil yV⟩
          · exact absurd ((show xV = b' from Subtype.ext hbx) ▸ ⟨ArrowWalk.nil xV⟩) hbP
  obtain ⟨-, ⟨p⟩⟩ := reachable_def.mp
    (not_not.mp ((hlink.isBridge_iff_not_reachable_deleteEdges).not.mp hb))
  have hcross : ∀ {u v : V} (q : (G.deleteEdges {e}).Walk u v) (hu : u ∈ V(G)) (hv : v ∈ V(G)),
      (⟨u, hu⟩ : V(G)) ∈ P₁ → (⟨v, hv⟩ : V(G)) ∉ P₁ →
      ∃ f : E(G.deleteEdges {e}),
        (⟨(o'.tail f).1, (o'.tail f).2⟩ : V(G)) ∉ P₁ ∧
        (⟨(o'.head f).1, (o'.head f).2⟩ : V(G)) ∈ P₁ := by
    intro u v q; induction q with
    | nil => exact fun hu hv h1 h2 ↦ absurd h1 h2
    | @cons u m _ g hg _ ih =>
      intro hu hv huP hvP
      have hmV : m ∈ V(G) := deleteEdges_le.vertexSet_mono hg.right_mem
      by_cases hmP : (⟨m, hmV⟩ : V(G)) ∈ P₁
      · exact ih hmV hv hmP hvP
      · let g' : E(G.deleteEdges {e}) := ⟨g, hg.edge_mem⟩
        rcases (o'.isLink g').eq_and_eq_or_eq_and_eq hg with ⟨ht, hh⟩ | ⟨ht, hh⟩
        · have htail : (⟨(o'.tail g').1, (o'.tail g').2⟩ : V(G)) ∈ P₁ :=
            (show (⟨u, hu⟩ : V(G)) = ⟨(o'.tail g').1, (o'.tail g').2⟩ from Subtype.ext ht.symm)
              ▸ huP
          have hm1 : (⟨m, hmV⟩ : V(G)) ∈ P₁ :=
            (show (⟨(o'.head g').1, (o'.head g').2⟩ : V(G)) = ⟨m, hmV⟩ from Subtype.ext hh)
              ▸ hP_closed (o'.arrow g') htail
          exact absurd hm1 hmP
        · have hhead : (⟨(o'.head g').1, (o'.head g').2⟩ : V(G)) ∈ P₁ :=
            (show (⟨u, hu⟩ : V(G)) = ⟨(o'.head g').1, (o'.head g').2⟩ from Subtype.ext hh.symm)
              ▸ huP
          have htail : (⟨(o'.tail g').1, (o'.tail g').2⟩ : V(G)) ∉ P₁ := fun hmem ↦
            hmP ((show (⟨(o'.tail g').1, (o'.tail g').2⟩ : V(G)) = ⟨m, hmV⟩ from Subtype.ext ht)
              ▸ hmem)
          exact ⟨g', htail, hhead⟩
  obtain ⟨f, hfnotP, hfP⟩ := hcross p hlink.left_mem hlink.right_mem ⟨ArrowWalk.nil xV⟩ hyP
  obtain ⟨w_ret⟩ := ho' f
  obtain ⟨w_yv⟩ := hleaveU w_ret hfP hfnotP
  rcases hexit w_ret hfP with hw_ux | ⟨h_inP, -⟩
  · obtain ⟨w_ux⟩ := hw_ux
    exact hnone.1 ⟨(w_yv.cons (o'.arrow f)).comp w_ux⟩
  · exact hfnotP h_inP

/-- Single-edge deletion-contraction recurrence for totally cyclic signed orientations at an edge
`e ∈ E(G)` that is neither a loop nor a bridge. -/
theorem totallyCyclicSignedCount_eq_add_of_not_isLoop_of_not_isBridge [Finite E(G)] {e : E}
    (he : e ∈ E(G)) (hl : ¬ G.cycleMatroid.IsLoop e) (hb : ¬ G.IsBridge e) :
    G.totallyCyclicSignedCount =
      (G.deleteEdges {e}).totallyCyclicSignedCount +
      (G.contractEdges {e}).totallyCyclicSignedCount := by
  classical
  obtain ⟨x, y, hlink⟩ := G.exists_isLink_of_mem_edgeSet he
  have hxy : x ≠ y := fun h ↦ hl (cycleMatroid_isLoop_iff_exists_isLoopAt.mpr
    ⟨x, isLink_self_iff.mp (h ▸ hlink)⟩)
  have hnl : ∀ z, ¬ G.IsLoopAt e z :=
    fun z hz ↦ hl (cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨z, hz⟩)
  let φ : G.SignedOrientation ≃ (G.deleteEdges {e}).SignedOrientation × Bool :=
    { toFun := fun s ↦
        ({ toOrientation := s.toOrientation.restrict deleteEdges_le
           loopDir := fun f ↦ s.loopDir ⟨⟨f.1.1, f.1.2.1⟩,
             let ⟨z, hz⟩ := f.2; ⟨z, deleteEdges_le.isLink_mono hz⟩⟩ },
          decide ((s.toOrientation.tail ⟨e, hlink.edge_mem⟩ : V) = x))
      invFun := fun p ↦ extendSignedEdge p.1 hlink p.2
      left_inv := fun s ↦ by
        ext f
        · exact congrArg (fun o : G.Orientation ↦ (o.tail f).1)
            (eq_extendEdge s.toOrientation hlink) |>.symm
        · have hf : f.1.1 ≠ e := fun h ↦ let ⟨z, hz⟩ := f.2; hnl z (h ▸ hz)
          simp [extendSignedEdge, hf]
      right_inv := fun ⟨s', dir⟩ ↦ Prod.ext (by
        ext f
        · exact congrArg (fun o : (G.deleteEdges {e}).Orientation ↦ (o.tail f).1)
            (extendEdge_restrict s'.toOrientation hlink dir)
        · have hf : f.1.1 ≠ e := by simpa using f.1.2.2
          simp [extendSignedEdge, hf])
        (by cases dir <;> simp [extendSignedEdge, extendEdge, hxy.symm]) }
  have := finite_edgeSet_deleteEdges G {e}; have := SignedOrientation.finite (G.deleteEdges {e})
  have hsplit := ncard_prod_bool_eq (fun s' dir ↦ (extendSignedEdge s' hlink dir).IsTotallyCyclic)
  have hLHS : G.totallyCyclicSignedCount =
      Set.ncard {p : (G.deleteEdges {e}).SignedOrientation × Bool |
        (extendSignedEdge p.1 hlink p.2).IsTotallyCyclic} :=
    Set.ncard_congr'
      { toFun := fun ⟨s, hs⟩ ↦ ⟨φ s, by
          simpa [φ, extendSignedEdge, SignedOrientation.IsTotallyCyclic,
            ← eq_extendEdge s.toOrientation hlink] using hs⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨φ.symm p, hp⟩
        left_inv := fun ⟨s, _⟩ ↦ Subtype.ext (φ.left_inv s)
        right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (φ.right_inv p) }
  have hOr : {s' : (G.deleteEdges {e}).SignedOrientation |
      (extendSignedEdge s' hlink true).IsTotallyCyclic ∨
      (extendSignedEdge s' hlink false).IsTotallyCyclic} =
      {s' | s'.IsTotallyCyclicWithBidir {e}} := by
    ext s'; simp only [Set.mem_ofPred_eq, SignedOrientation.IsTotallyCyclic, extendSignedEdge,
      isTotallyCyclic_extendEdge_true_iff, isTotallyCyclic_extendEdge_false_iff,
      SignedOrientation.isTotallyCyclicWithBidir_def]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hs' ↦
      (bidir_return_dichotomy hlink hb s'.toOrientation hs').imp
        (fun r ↦ ⟨hs', r⟩) (fun r ↦ ⟨hs', r⟩)⟩
  have hAnd : {s' : (G.deleteEdges {e}).SignedOrientation |
      (extendSignedEdge s' hlink true).IsTotallyCyclic ∧
      (extendSignedEdge s' hlink false).IsTotallyCyclic} = {s' | s'.IsTotallyCyclic} := by
    ext s'; simp only [Set.mem_ofPred_eq, SignedOrientation.IsTotallyCyclic, extendSignedEdge,
      isTotallyCyclic_extendEdge_true_iff, isTotallyCyclic_extendEdge_false_iff]
    refine ⟨fun ⟨⟨hs', ⟨wyx⟩⟩, ⟨_, ⟨wxy⟩⟩⟩ f ↦ ?_, fun hs' ↦ ?_⟩
    · obtain ⟨w⟩ := hs' f; exact arrowWalk_of_bidir_both hlink wxy wyx w
    · have hbid : s'.toOrientation.IsTotallyCyclicWithBidir {e} := fun f ↦
        (hs' f).map fun w ↦ mapArrowWalk (fun z ↦ ⟨z.1, deleteEdges_le.vertexSet_mono z.2⟩)
          (fun _ _ a ↦ BidirHom.orient a.edge (congrArg Subtype.val a.tail_eq)
            (congrArg Subtype.val a.head_eq)) w
      obtain ⟨-, ⟨pxy⟩⟩ := reachable_def.mp
        (not_not.mp ((hlink.isBridge_iff_not_reachable_deleteEdges).not.mp hb))
      exact ⟨⟨hbid, arrowWalk_of_reachable (fun hg ↦ arrowWalk_pair_of_isTotallyCyclic hs' hg)
          pxy.reverse hlink.right_mem hlink.left_mem⟩,
        ⟨hbid, arrowWalk_of_reachable (fun hg ↦ arrowWalk_pair_of_isTotallyCyclic hs' hg)
          pxy hlink.left_mem hlink.right_mem⟩⟩
  rw [hLHS, hsplit, hOr, hAnd, ncard_totallyCyclicWithBidir_eq_contractEdges, add_comm]
  rfl

/-- Tutte evaluation theorem: `totallyCyclicSignedCount G = T_{M(G)}(0, 2)`. -/
theorem totallyCyclicSignedCount_eq_eval_zero_two [Finite V(G)] [Finite E(G)] :
    (G.totallyCyclicSignedCount : ℤ) = MvPolynomial.eval ![0, 2] G.cycleMatroid.tuttePoly :=
  tuttePoly_cycleMatroid_eval_eq 0 2 (fun H ↦ H.totallyCyclicSignedCount)
    (fun _ hE ↦ totallyCyclicSignedCount_eq_one_of_edgeSet_eq_empty hE)
    (fun _ _ _ _ hz ↦ by simp [hz.totallyCyclicSignedCount_eq])
    (fun _ _ _ hb ↦ by simp [hb.totallyCyclicSignedCount_eq_zero])
    (fun _ _ _ he hnl hbrid ↦ totallyCyclicSignedCount_eq_add_of_not_isLoop_of_not_isBridge he
      (fun hl ↦ let ⟨z, hz⟩ := cycleMatroid_isLoop_iff_exists_isLoopAt.mp hl; hnl z hz) hbrid) G

/-- On a loopless finite multigraph, `totallyCyclicOrientationCount G = T_{M(G)}(0, 2)`. -/
theorem totallyCyclicOrientationCount_eq_eval_zero_two [Finite V(G)] [Finite E(G)] [G.Loopless] :
    (G.totallyCyclicOrientationCount : ℤ) = MvPolynomial.eval ![0, 2] G.cycleMatroid.tuttePoly := by
  rw [← totallyCyclicSignedCount_eq_totallyCyclicOrientationCount]
  exact totallyCyclicSignedCount_eq_eval_zero_two

/-- Stanley's Tutte evaluation theorem: `stronglyConnectedOrientationCount G = T_{M(G)}(0, 2)` on
connected loopless finite multigraphs. -/
theorem Connected.stronglyConnectedOrientationCount_eq_eval_zero_two
    [Finite V(G)] [Finite E(G)] [G.Loopless] (hG : G.Connected) :
    (G.stronglyConnectedOrientationCount : ℤ) =
      MvPolynomial.eval ![0, 2] G.cycleMatroid.tuttePoly := by
  rw [← hG.totallyCyclicOrientationCount_eq_stronglyConnectedOrientationCount]
  exact totallyCyclicOrientationCount_eq_eval_zero_two

/-- Tutte evaluation at `(0, 2)` of `M(G) ／ A` for bidirectional totally cyclic signed
orientations on `G \ A`. -/
theorem ncard_totallyCyclicWithBidir_eq_eval_zero_two [Finite V(G)] [Finite E(G)] (A : Set E) :
    (Set.ncard {o' : (G.deleteEdges A).SignedOrientation | o'.IsTotallyCyclicWithBidir A} : ℤ) =
      MvPolynomial.eval ![0, 2] (G.cycleMatroid ／ A).tuttePoly := by
  have : Finite V(G.contractEdges A) := by
    rw [vertexSet_contractEdges]; exact Set.Finite.image _ (Set.toFinite V(G))
  have := finite_edgeSet_contractEdges G A
  rw [ncard_totallyCyclicWithBidir_eq_contractEdges]
  change ((G.contractEdges A).totallyCyclicSignedCount : ℤ) = _
  rw [totallyCyclicSignedCount_eq_eval_zero_two, cycleMatroid_contractEdges]

/-- On a loopless finite multigraph, Tutte evaluation at `(0, 2)` of `M(G) ／ A` for
bidirectional totally cyclic ordinary orientations on `G \ A`. -/
theorem ncard_orientation_totallyCyclicWithBidir_eq_eval_zero_two
    [Finite V(G)] [Finite E(G)] [G.Loopless] (A : Set E) :
    (Set.ncard {o' : (G.deleteEdges A).Orientation | o'.IsTotallyCyclicWithBidir A} : ℤ) =
      MvPolynomial.eval ![0, 2] (G.cycleMatroid ／ A).tuttePoly := by
  have : Finite V(G.contractEdges A) := by
    rw [vertexSet_contractEdges]; exact Set.Finite.image _ (Set.toFinite V(G))
  have := finite_edgeSet_contractEdges G A
  rw [ncard_orientation_totallyCyclicWithBidir_eq_contractEdges]
  change ((G.contractEdges A).totallyCyclicSignedCount : ℤ) = _
  rw [totallyCyclicSignedCount_eq_eval_zero_two, cycleMatroid_contractEdges]

end TotallyCyclicOrientations

section Witnesses

/-- Concrete witness on a single-loop bouquet: `0` acyclic orientations (`T(2, 0) = 0`) and `2`
totally cyclic signed orientations (`T(0, 2) = 2`). -/
theorem exists_bouquet_acyclic_zero_totallyCyclic_two :
    ∃ G : Graph Unit Unit,
      G.acyclicOrientationCount = 0 ∧ G.totallyCyclicSignedCount = 2 ∧
        MvPolynomial.eval ![2, 0] G.cycleMatroid.tuttePoly = 0 ∧
        MvPolynomial.eval ![0, 2] G.cycleMatroid.tuttePoly = 2 := by
  let L : Graph Unit Unit := Graph.bouquet () ({()} : Set Unit)
  have hl : L.IsLoopAt () () := by simp [L]
  have ha0 : L.acyclicOrientationCount = 0 := hl.acyclicOrientationCount_eq_zero
  have hE : E(L.deleteEdges {()}) = ∅ := by ext x; simp [L]
  have htc2 : L.totallyCyclicSignedCount = 2 := by
    rw [hl.totallyCyclicSignedCount_eq, totallyCyclicSignedCount_eq_one_of_edgeSet_eq_empty hE]
  exact ⟨L, ha0, htc2, by simpa [ha0] using L.acyclicOrientationCount_eq_eval_two_zero.symm,
    by simpa [htc2] using L.totallyCyclicSignedCount_eq_eval_zero_two.symm⟩

/-- Concrete witness on `K₃`: `6` acyclic orientations (`T(2, 0) = 6`), `2` totally cyclic
orientations, and `2` strongly connected orientations (`T(0, 2) = 2`). -/
theorem exists_cycle3_acyclic_six_totallyCyclic_two :
    ∃ G : Graph (Fin 3) (Fin 3),
      G.Loopless ∧ G.Connected ∧
        G.acyclicOrientationCount = 6 ∧ G.totallyCyclicOrientationCount = 2 ∧
        G.stronglyConnectedOrientationCount = 2 ∧
        MvPolynomial.eval ![2, 0] G.cycleMatroid.tuttePoly = 6 ∧
        MvPolynomial.eval ![0, 2] G.cycleMatroid.tuttePoly = 2 := by
  let ends : Fin 3 → Sym2 (Fin 3) := fun | 0 => s(0, 1) | 1 => s(1, 2) | 2 => s(2, 0)
  let K : Graph (Fin 3) (Fin 3) :=
    { vertexSet := Set.univ, edgeSet := Set.univ, IsLink e x y := s(x, y) = ends e
      isLink_symm _ _ := { symm _ _ h := by rwa [Sym2.eq_swap] }
      eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 :=
        (Sym2.eq_iff.mp (h1.trans h2.symm)).elim (.inl ∘ And.left) (.inr ∘ And.left)
      edge_mem_iff_exists_isLink e := ⟨fun _ ↦ by fin_cases e <;> [exact ⟨0, 1, rfl⟩;
        exact ⟨1, 2, rfl⟩; exact ⟨2, 0, rfl⟩], fun _ ↦ trivial⟩
      left_mem_of_isLink _ _ _ _ := trivial }
  have hloop : K.Loopless := ⟨fun e x hx ↦ by
    change s(x, x) = ends e at hx; fin_cases e <;> fin_cases x <;> simp_all [ends]⟩
  have hconn : K.Connected := by
    rw [connected_iff_forall_reachable]; refine ⟨⟨0, trivial⟩, fun x y hx hy ↦ ?_⟩
    have hr01 : K.Reachable 0 1 := IsLink.reachable (e := (0 : Fin 3)) rfl
    have hr12 : K.Reachable 1 2 := IsLink.reachable (e := (1 : Fin 3)) rfl
    fin_cases x <;> fin_cases y
    · exact Reachable.refl hx
    · exact hr01
    · exact hr01.trans hr12
    · exact hr01.symm
    · exact Reachable.refl hx
    · exact hr12
    · exact (hr01.trans hr12).symm
    · exact hr12.symm
    · exact Reachable.refl hx
  let mkO (b : Bool × Bool × Bool) : K.Orientation :=
    { tail := fun e ↦ if e.1 = 0 then (if b.1 then ⟨0, trivial⟩ else ⟨1, trivial⟩)
        else if e.1 = 1 then (if b.2.1 then ⟨1, trivial⟩ else ⟨2, trivial⟩)
        else (if b.2.2 then ⟨2, trivial⟩ else ⟨0, trivial⟩)
      head := fun e ↦ if e.1 = 0 then (if b.1 then ⟨1, trivial⟩ else ⟨0, trivial⟩)
        else if e.1 = 1 then (if b.2.1 then ⟨2, trivial⟩ else ⟨1, trivial⟩)
        else (if b.2.2 then ⟨0, trivial⟩ else ⟨2, trivial⟩)
      isLink := fun ⟨e, _⟩ ↦ by
        rcases b with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;> fin_cases e <;> simp [K, ends, Sym2.eq_swap] }
  let φ : K.Orientation ≃ Bool × Bool × Bool :=
    { toFun := fun o ↦ (decide ((o.tail ⟨0, trivial⟩).1 = 0),
        decide ((o.tail ⟨1, trivial⟩).1 = 1), decide ((o.tail ⟨2, trivial⟩).1 = 2))
      invFun := mkO
      left_inv := fun o ↦ Orientation.ext fun ⟨e, _⟩ ↦ by
        fin_cases e
        · rcases (o.isLink ⟨0, trivial⟩).eq_and_eq_or_eq_and_eq (rfl : K.IsLink 0 0 1) with
            ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Subtype.ext (by simp [mkO, h1])
        · rcases (o.isLink ⟨1, trivial⟩).eq_and_eq_or_eq_and_eq (rfl : K.IsLink 1 1 2) with
            ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Subtype.ext (by simp [mkO, h1])
        · rcases (o.isLink ⟨2, trivial⟩).eq_and_eq_or_eq_and_eq (rfl : K.IsLink 2 2 0) with
            ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact Subtype.ext (by simp [mkO, h1])
      right_inv := fun b ↦ by rcases b with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;> rfl }
  have of_rank : ∀ (o : K.Orientation) (rk : Fin 3 → ℕ),
      (∀ e : E(K), rk (o.tail e).1 < rk (o.head e).1) →
      o.IsAcyclic ∧ ¬ o.IsTotallyCyclic := fun o rk hrk ↦ by
    have hmon : ∀ {u v : V(K)} (p : ArrowWalk o.Hom u v), rk u.1 + p.length ≤ rk v.1 := by
      intro u v p; induction p with
      | nil => simp
      | @cons b c p a ih =>
        have := hrk a.edge; rw [a.tail_eq, a.head_eq] at this
        change rk u.1 + (ArrowWalk.length p + 1) ≤ rk c.1; omega
    refine ⟨(Orientation.isAcyclic_def o).mpr fun x p ↦ by have := hmon p; omega, fun htc ↦ ?_⟩
    obtain ⟨w⟩ := htc ⟨0, trivial⟩; have := hmon w; have := hrk ⟨0, trivial⟩; omega
  have hmkO_lt : ∀ (b : Bool × Bool × Bool) (rk : Fin 3 → ℕ),
      (∀ i : Fin 3, rk (if i = 0 then (if b.1 then 0 else 1)
        else if i = 1 then (if b.2.1 then 1 else 2) else (if b.2.2 then 2 else 0)) <
        rk (if i = 0 then (if b.1 then 1 else 0)
        else if i = 1 then (if b.2.1 then 2 else 1) else (if b.2.2 then 0 else 2))) →
      ∀ e : E(K), rk (mkO b |>.tail e).1 < rk (mkO b |>.head e).1 := by
    intro b rk h ⟨i, _⟩; rcases b with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ <;> fin_cases i
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 0
    · exact h 1
    · exact h 2
    · exact h 0
    · exact h 1
    · exact h 2
  have hclass : ∀ b : Bool × Bool × Bool,
      ((mkO b).IsAcyclic ↔ ¬ (b.1 = b.2.1 ∧ b.2.1 = b.2.2)) ∧
      ((mkO b).IsTotallyCyclic ↔ (b.1 = b.2.1 ∧ b.2.1 = b.2.2)) := by
    intro b; rcases b with ⟨⟨⟩, ⟨⟩, ⟨⟩⟩
    · refine ⟨iff_of_false (fun h ↦ by
        rw [Orientation.isAcyclic_def] at h
        have h0 := h ⟨0, trivial⟩ (((ArrowWalk.nil _).cons (mkO (false, false, false) |>.arrow
          ⟨2, trivial⟩)).cons (mkO (false, false, false) |>.arrow ⟨1, trivial⟩) |>.cons
          (mkO (false, false, false) |>.arrow ⟨0, trivial⟩))
        change (3 : ℕ) = 0 at h0; omega) (by decide),
        iff_of_true (fun ⟨e, _⟩ ↦ by
          fin_cases e
          · exact ⟨((ArrowWalk.nil _).cons (mkO (false, false, false) |>.arrow ⟨2, trivial⟩)).cons
              (mkO (false, false, false) |>.arrow ⟨1, trivial⟩)⟩
          · exact ⟨((ArrowWalk.nil _).cons (mkO (false, false, false) |>.arrow ⟨0, trivial⟩)).cons
              (mkO (false, false, false) |>.arrow ⟨2, trivial⟩)⟩
          · exact ⟨((ArrowWalk.nil _).cons (mkO (false, false, false) |>.arrow ⟨1, trivial⟩)).cons
              (mkO (false, false, false) |>.arrow ⟨0, trivial⟩)⟩) (by decide)⟩
    · have h := of_rank (mkO (false, false, true)) ![2, 1, 0] (hmkO_lt _ _ (by decide))
      exact ⟨iff_of_true h.1 (by decide), iff_of_false h.2 (by decide)⟩
    · have h := of_rank (mkO (false, true, false)) ![1, 0, 2] (hmkO_lt _ _ (by decide))
      exact ⟨iff_of_true h.1 (by decide), iff_of_false h.2 (by decide)⟩
    · have h := of_rank (mkO (false, true, true)) ![2, 0, 1] (hmkO_lt _ _ (by decide))
      exact ⟨iff_of_true h.1 (by decide), iff_of_false h.2 (by decide)⟩
    · have h := of_rank (mkO (true, false, false)) ![0, 2, 1] (hmkO_lt _ _ (by decide))
      exact ⟨iff_of_true h.1 (by decide), iff_of_false h.2 (by decide)⟩
    · have h := of_rank (mkO (true, false, true)) ![1, 2, 0] (hmkO_lt _ _ (by decide))
      exact ⟨iff_of_true h.1 (by decide), iff_of_false h.2 (by decide)⟩
    · have h := of_rank (mkO (true, true, false)) ![0, 1, 2] (hmkO_lt _ _ (by decide))
      exact ⟨iff_of_true h.1 (by decide), iff_of_false h.2 (by decide)⟩
    · refine ⟨iff_of_false (fun h ↦ by
        rw [Orientation.isAcyclic_def] at h
        have h0 := h ⟨0, trivial⟩ (((ArrowWalk.nil _).cons (mkO (true, true, true) |>.arrow
          ⟨0, trivial⟩)).cons (mkO (true, true, true) |>.arrow ⟨1, trivial⟩) |>.cons
          (mkO (true, true, true) |>.arrow ⟨2, trivial⟩))
        change (3 : ℕ) = 0 at h0; omega) (by decide),
        iff_of_true (fun ⟨e, _⟩ ↦ by
          fin_cases e
          · exact ⟨((ArrowWalk.nil _).cons (mkO (true, true, true) |>.arrow ⟨1, trivial⟩)).cons
              (mkO (true, true, true) |>.arrow ⟨2, trivial⟩)⟩
          · exact ⟨((ArrowWalk.nil _).cons (mkO (true, true, true) |>.arrow ⟨2, trivial⟩)).cons
              (mkO (true, true, true) |>.arrow ⟨0, trivial⟩)⟩
          · exact ⟨((ArrowWalk.nil _).cons (mkO (true, true, true) |>.arrow ⟨0, trivial⟩)).cons
              (mkO (true, true, true) |>.arrow ⟨1, trivial⟩)⟩) (by decide)⟩
  have haK : K.acyclicOrientationCount = 6 := by
    have hcard := Nat.card_congr
      (show {o : K.Orientation | o.IsAcyclic} ≃
          {b : Bool × Bool × Bool // ¬ (b.1 = b.2.1 ∧ b.2.1 = b.2.2)} from
        { toFun := fun ⟨o, ho⟩ ↦
            ⟨φ o, ((hclass (φ o)).1).1 ((show mkO (φ o) = o from φ.left_inv o).symm ▸ ho)⟩
          invFun := fun ⟨b, hb⟩ ↦ ⟨mkO b, ((hclass b).1).2 hb⟩
          left_inv := fun ⟨o, _⟩ ↦ Subtype.ext (φ.left_inv o)
          right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (φ.right_inv b) })
    rw [acyclicOrientationCount_def, ← Nat.card_coe_set_eq, hcard, Nat.card_eq_fintype_card]
    decide
  have htcK : K.totallyCyclicOrientationCount = 2 := by
    have hcard := Nat.card_congr
      (show {o : K.Orientation | o.IsTotallyCyclic} ≃
          {b : Bool × Bool × Bool // b.1 = b.2.1 ∧ b.2.1 = b.2.2} from
        { toFun := fun ⟨o, ho⟩ ↦
            ⟨φ o, ((hclass (φ o)).2).1 ((show mkO (φ o) = o from φ.left_inv o).symm ▸ ho)⟩
          invFun := fun ⟨b, hb⟩ ↦ ⟨mkO b, ((hclass b).2).2 hb⟩
          left_inv := fun ⟨o, _⟩ ↦ Subtype.ext (φ.left_inv o)
          right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (φ.right_inv b) })
    rw [totallyCyclicOrientationCount, ← Nat.card_coe_set_eq, hcard, Nat.card_eq_fintype_card]
    decide
  exact ⟨K, hloop, hconn, haK, htcK,
    by rw [← hconn.totallyCyclicOrientationCount_eq_stronglyConnectedOrientationCount, htcK],
    by simpa [haK] using K.acyclicOrientationCount_eq_eval_two_zero.symm,
    by simpa [htcK] using K.totallyCyclicOrientationCount_eq_eval_zero_two.symm⟩

end Witnesses

end Graph
