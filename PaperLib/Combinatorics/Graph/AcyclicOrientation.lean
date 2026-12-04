/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Graph.CycleMatroid
public import PaperLib.Combinatorics.Matroid.TuttePolynomial
public import TauCeti.Combinatorics.Graph.Orientation.Subgraph

import TauCeti.Combinatorics.Graph.Orientation.Walk

/-!
# Acyclic Orientations of Multigraphs and the Tutte Polynomial

Develops acyclic orientations of finite multigraphs `G : Graph V E` (with loops and parallel edges
allowed) over standard Lean axioms: a general multigraph Tutte-evaluation principle
(`Graph.tuttePoly_cycleMatroid_eval_eq`), contraction equivalence for acyclic-preserving
orientations, deletion-contraction recurrences, and Stanley's theorem
`Graph.acyclicOrientationCount G = T_{M(G)}(2, 0)`.

## Main declarations

- `Graph.tuttePoly_cycleMatroid_eval_eq`: universal Tutte evaluation schema for multigraphs.
- `Graph.Orientation.finite`, `Graph.Orientation.IsAcyclic`, `Graph.Orientation.glueDeleteRestrict`.
- `Graph.contractAcyclicEquiv`: bijection between acyclic-preserving orientations of `G \ A` and
  acyclic orientations of `G / A` for independent `A`.
- `Graph.acyclicOrientationCount`, `Graph.acyclicOrientationCount_eq_eval_two_zero`,
  `Graph.ncard_acyclicExtension_eq_contractEdges`, `Graph.ncard_glueAcyclic_eq_contractEdges`,
  `Graph.ncard_acyclicExtension_eq_eval_two_zero`.
-/

public section

open Set Matroid TauCeti
open scoped Graph Matroid Set.Notation

universe u v

namespace Graph

section SharedHelpers

private def walkCast {V : Type*} {Q : V → V → Type*} {u₁ u₂ v₁ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (w : ArrowWalk Q u₁ v₁) : ArrowWalk Q u₂ v₂ := by
  cases hu; cases hv; exact w

private theorem length_walkCast {V : Type*} {Q : V → V → Type*} {u₁ u₂ v₁ v₂ : V}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (w : ArrowWalk Q u₁ v₁) :
    (walkCast hu hv w).length = w.length := by
  cases hu; cases hv; rfl

private def mapArrowWalk {V₁ V₂ : Type*} {Q₁ : V₁ → V₁ → Type*} {Q₂ : V₂ → V₂ → Type*}
    (f : V₁ → V₂) (hf : ∀ ⦃x y⦄, Q₁ x y → Q₂ (f x) (f y)) {u v : V₁}
    (p : ArrowWalk Q₁ u v) : ArrowWalk Q₂ (f u) (f v) :=
  @Quiver.Path.rec V₁ ⟨Q₁⟩ u (fun w _ ↦ ArrowWalk Q₂ (f u) (f w)) (ArrowWalk.nil (f u))
    (fun _ a ih ↦ ArrowWalk.cons ih (hf a)) v p

private theorem length_mapArrowWalk {V₁ V₂ : Type*} {Q₁ : V₁ → V₁ → Type*} {Q₂ : V₂ → V₂ → Type*}
    (f : V₁ → V₂) (hf : ∀ ⦃x y⦄, Q₁ x y → Q₂ (f x) (f y)) {u v : V₁} (p : ArrowWalk Q₁ u v) :
    (mapArrowWalk f hf p).length = p.length := by
  let : Quiver V₁ := ⟨Q₁⟩
  induction p with
  | nil => rfl
  | cons p' a ih =>
    change ArrowWalk.length (ArrowWalk.cons (mapArrowWalk f hf p') (hf a)) =
      ArrowWalk.length p' + 1
    rw [← ih]; rfl

private theorem notMem_dropLast_of_isPath {V : Type*} {Q : V → V → Type*} {s t : V}
    {q : ArrowWalk Q s t} (hq : ArrowWalk.IsPath q) : t ∉ q.vertices.dropLast := by
  have hlast : q.vertices = q.vertices.dropLast ++ [t] :=
    (@Quiver.Path.dropLast_append_end_eq _ ⟨Q⟩ _ _ q).symm
  have hnd := List.nodup_append.mp (hlast ▸ (ArrowWalk.isPath_def q).1 hq)
  exact fun hm ↦ hnd.2.2 t hm t (by simp) rfl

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

/-- Universal Tutte evaluation schema for multigraphs: any `ℕ`-valued multigraph invariant sending
edgeless graphs to `1` and satisfying the loop, bridge, and ordinary deletion-contraction rules
at `(x, y)` equals `MvPolynomial.eval ![x, y] G.cycleMatroid.tuttePoly`. -/
theorem tuttePoly_cycleMatroid_eval_eq (x y : ℤ)
    (c : ∀ {V' : Type u} {E' : Type v}, Graph V' E' → ℕ)
    (h0 : ∀ {V' : Type u} {E' : Type v} (H : Graph V' E'), E(H) = ∅ → c H = 1)
    (hlp : ∀ {V' : Type u} {E' : Type v} (H : Graph V' E') [Finite E(H)] {e : E'} {z : V'},
      H.IsLoopAt e z → (c H : ℤ) = y * c (H.deleteEdges {e}))
    (hbr : ∀ {V' : Type u} {E' : Type v} (H : Graph V' E') [Finite E(H)] {e : E'},
      H.IsBridge e → (c H : ℤ) = x * c (H.deleteEdges {e}))
    (hgen : ∀ {V' : Type u} {E' : Type v} (H : Graph V' E') [Finite E(H)] {e : E'},
      e ∈ E(H) → (∀ z, ¬ H.IsLoopAt e z) → ¬ H.IsBridge e →
      c H = c (H.deleteEdges {e}) + c (H.contractEdges {e}))
    {V' : Type u} {E' : Type v} (G : Graph V' E') [Finite V(G)] [Finite E(G)] :
    (c G : ℤ) = MvPolynomial.eval ![x, y] G.cycleMatroid.tuttePoly := by
  suffices h : ∀ (n : ℕ) {V'' : Type u} {E'' : Type v} (H : Graph V'' E'')
      [Finite V(H)] [Finite E(H)], E(H).ncard = n →
      (c H : ℤ) = MvPolynomial.eval ![x, y] H.cycleMatroid.tuttePoly from h E(G).ncard G rfl
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V'' E'' H _ _ hn
    by_cases hE : E(H) = ∅
    · rw [h0 H hE]
      have hm : H.cycleMatroid = Matroid.emptyOn E'' := by
        rcases Matroid.eq_emptyOn_or_nonempty H.cycleMatroid with h | hne
        · exact h
        · exfalso; obtain ⟨e, he⟩ := hne.ground_nonempty
          rw [cycleMatroid_ground, hE] at he; exact he
      rw [hm, emptyOn_tuttePoly, map_one, Nat.cast_one]
    · obtain ⟨e, he⟩ := Set.nonempty_iff_ne_empty.mpr hE
      have hd : E(H.deleteEdges {e}).ncard < n :=
        hn ▸ Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite E(H))
      have hc : E(H.contractEdges {e}).ncard < n := by
        rw [← hn, edgeSet_contractEdges]
        exact Set.ncard_sdiff_singleton_lt_of_mem he (Set.toFinite E(H))
      have : Finite V(H.deleteEdges {e}) := by simpa [vertexSet_deleteEdges] using ‹Finite V(H)›
      have : Finite E(H.deleteEdges {e}) := finite_edgeSet_deleteEdges H {e}
      have : Finite V(H.contractEdges {e}) := by
        rw [vertexSet_contractEdges]; exact Set.Finite.image _ (Set.toFinite V(H))
      have : Finite E(H.contractEdges {e}) := finite_edgeSet_contractEdges H {e}
      by_cases hloop : H.cycleMatroid.IsLoop e
      · obtain ⟨z, hz⟩ := cycleMatroid_isLoop_iff_exists_isLoopAt.mp hloop
        rw [hlp H hz, ih _ hd (H.deleteEdges {e}) rfl, hloop.tuttePoly_eq, map_mul,
          MvPolynomial.eval_X, cycleMatroid_deleteEdges]; simp
      · by_cases hbrid : H.IsBridge e
        · have hcol := cycleMatroid_isColoop_iff.mpr hbrid
          rw [hbr H hbrid, ih _ hd (H.deleteEdges {e}) rfl, hcol.tuttePoly_eq_deleteElem, map_mul,
            MvPolynomial.eval_X, cycleMatroid_deleteEdges]; simp
        · rw [hgen H he (fun z hz ↦ hloop (cycleMatroid_isLoop_iff_exists_isLoopAt.mpr ⟨z, hz⟩))
              hbrid, Nat.cast_add, ih _ hd _ rfl, ih _ hc _ rfl,
            tuttePoly_eq_add_of_not_isLoop_of_not_isColoop (by simpa using he) hloop
              (fun hcol ↦ hbrid (cycleMatroid_isColoop_iff.mp hcol)),
            map_add, cycleMatroid_deleteEdges, cycleMatroid_contractEdges]

end SharedHelpers

namespace Orientation

variable {V : Type u} {E : Type v} {G : Graph V E}

/-- Every multigraph with finitely many actual edges has finitely many orientations. -/
theorem finite (G : Graph V E) [Finite E(G)] : Finite G.Orientation := by
  classical
  let o₀ := ofEdgeEnds G
  refine Finite.of_injective (fun (o : G.Orientation) (e : E(G)) ↦ decide (o.tail e = o₀.tail e))
    fun o₁ o₂ h ↦ ext fun e ↦ ?_
  have he := congrFun h e
  by_cases h₁ : o₁.tail e = o₀.tail e
  · have h₂ : o₂.tail e = o₀.tail e := by by_contra h₂; simp [h₁, h₂] at he
    exact h₁.trans h₂.symm
  · have h₂ : o₂.tail e ≠ o₀.tail e := fun h₂ ↦ by simp [h₁, h₂] at he
    exact ((o₁.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₀ e).resolve_left fun h' ↦
        h₁ h'.1).1.trans
      ((o₂.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₀ e).resolve_left fun h' ↦
        h₂ h'.1).1.symm

local instance instFiniteOrientation [Finite E(G)] : Finite G.Orientation := finite G

/-- An orientation `o` is acyclic if every closed directed walk along `o.Hom` has length `0`. -/
def IsAcyclic (o : G.Orientation) : Prop :=
  ∀ (x : V(G)) (p : ArrowWalk o.Hom x x), p.length = 0

/-- Definitional unfolding of `Graph.Orientation.IsAcyclic`. -/
theorem isAcyclic_def (o : G.Orientation) :
    o.IsAcyclic ↔ ∀ (x : V(G)) (p : ArrowWalk o.Hom x x), p.length = 0 :=
  Iff.rfl

/-- An orientation is acyclic iff every closed directed walk is `ArrowWalk.nil`. -/
theorem isAcyclic_iff_forall_eq_nil (o : G.Orientation) :
    o.IsAcyclic ↔ ∀ (x : V(G)) (p : ArrowWalk o.Hom x x), p = ArrowWalk.nil x := by
  refine ⟨fun ho x p ↦ ?_, fun h x p ↦ by rw [h x p]; rfl⟩
  cases p with
  | nil => rfl
  | cons p a => exact absurd (ho x (@Quiver.Path.cons _ ⟨o.Hom⟩ _ _ _ p a)) (by simp)

/-- An orientation is acyclic iff it admits no directed cycle. -/
theorem isAcyclic_iff_not_isCycle (o : G.Orientation) :
    o.IsAcyclic ↔ ∀ (x : V(G)) (c : ArrowWalk o.Hom x x), ¬ ArrowWalk.IsCycle c := by
  refine ⟨fun ho x c hc ↦ ?_, fun h x p ↦ ?_⟩
  · have := (ArrowWalk.isCycle_def c).1 hc |>.1; have := ho x c; omega
  · by_contra hne
    obtain ⟨c, hc, -⟩ := ArrowWalk.exists_isCycle_arrows_subset p (Nat.pos_of_ne_zero hne)
    exact h x c hc

/-- An acyclic orientation cannot exist on a multigraph with a loop. -/
theorem IsAcyclic.not_isLoopAt {o : G.Orientation} (ho : o.IsAcyclic) (e : E) (x : V) :
    ¬ G.IsLoopAt e x := fun h ↦ by
  have hp := (o.isLink ⟨e, h.edge_mem⟩).eq_and_eq_or_eq_and_eq (isLink_self_iff.mpr h)
  let a : o.Hom ⟨x, h.vertex_mem⟩ ⟨x, h.vertex_mem⟩ :=
    ⟨⟨e, h.edge_mem⟩, Subtype.ext (hp.elim And.left And.left),
      Subtype.ext (hp.elim And.right And.right)⟩
  have h0 := ho ⟨x, h.vertex_mem⟩ (ArrowWalk.cons (Q := o.Hom) (ArrowWalk.nil _) a)
  change (ArrowWalk.cons (Q := o.Hom) (ArrowWalk.nil _) a).length = 0 at h0; simp at h0

private def mapWalkOfRestrict {H : Graph V E} {oH : H.Orientation} {oG : G.Orientation}
    (hHG : H ≤ G) (ho : oG.restrict hHG = oH) {u v : V(H)} (p : ArrowWalk oH.Hom u v) :
    ArrowWalk oG.Hom (Set.inclusion hHG.vertexSet_mono u) (Set.inclusion hHG.vertexSet_mono v) :=
  mapArrowWalk (Set.inclusion hHG.vertexSet_mono)
    (fun _ _ a ↦ ⟨Set.inclusion hHG.edgeSet_mono a.edge,
      Subtype.ext ((oG.coe_restrict_tail hHG a.edge).symm.trans
        (by rw [ho]; exact congrArg Subtype.val a.tail_eq)),
      Subtype.ext ((oG.coe_restrict_head hHG a.edge).symm.trans
        (by rw [ho]; exact congrArg Subtype.val a.head_eq))⟩) p

/-- Restricting an acyclic orientation to a subgraph yields an acyclic orientation. -/
theorem IsAcyclic.restrict {H : Graph V E} {o : G.Orientation} (ho : o.IsAcyclic)
    (hHG : H ≤ G) : (o.restrict hHG).IsAcyclic := fun x p ↦ by
  have hlen := ho ⟨x.1, hHG.vertexSet_mono x.2⟩ (mapWalkOfRestrict hHG rfl p)
  simpa [mapWalkOfRestrict, length_mapArrowWalk] using hlen

/-- Glue an orientation of `G.deleteEdges A` and an orientation of `G.restrict A` into `G`. -/
noncomputable def glueDeleteRestrict {A : Set E} (o' : (G.deleteEdges A).Orientation)
    (oA : (G.restrict A).Orientation) : G.Orientation := by
  classical
  exact
    { tail := fun e ↦ if he : e.1 ∈ A then
        ⟨(oA.tail ⟨e.1, e.2, he⟩).1, restrict_le.vertexSet_mono (oA.tail _).2⟩
      else ⟨(o'.tail ⟨e.1, e.2, he⟩).1, deleteEdges_le.vertexSet_mono (o'.tail _).2⟩
      head := fun e ↦ if he : e.1 ∈ A then
        ⟨(oA.head ⟨e.1, e.2, he⟩).1, restrict_le.vertexSet_mono (oA.head _).2⟩
      else ⟨(o'.head ⟨e.1, e.2, he⟩).1, deleteEdges_le.vertexSet_mono (o'.head _).2⟩
      isLink := fun e ↦ by
        by_cases he : e.1 ∈ A
        · simpa [he] using restrict_le.isLink_mono (oA.isLink ⟨e.1, e.2, he⟩)
        · simpa [he] using deleteEdges_le.isLink_mono (o'.isLink ⟨e.1, e.2, he⟩) }

@[simp]
theorem glueDeleteRestrict_restrict_deleteEdges {A : Set E}
    (o' : (G.deleteEdges A).Orientation) (oA : (G.restrict A).Orientation) :
    (glueDeleteRestrict o' oA).restrict deleteEdges_le = o' := by
  ext e; rw [coe_restrict_tail]; simp [glueDeleteRestrict, e.2.2]

@[simp]
theorem glueDeleteRestrict_restrict_restrict {A : Set E}
    (o' : (G.deleteEdges A).Orientation) (oA : (G.restrict A).Orientation) :
    (glueDeleteRestrict o' oA).restrict restrict_le = oA := by
  ext e; rw [coe_restrict_tail]; simp [glueDeleteRestrict, e.2.2]

@[simp]
theorem glueDeleteRestrict_self {A : Set E} (o : G.Orientation) :
    glueDeleteRestrict (o.restrict (deleteEdges_le (F := A)))
      (o.restrict (restrict_le (E₀ := A))) = o := by
  ext e; simp only [glueDeleteRestrict]; by_cases he : e.1 ∈ A <;> simp [he]

end Orientation

section AcyclicOrientations

variable {V : Type u} {E : Type v} {G : Graph V E}

local instance instFiniteOrientationAcyclic [Finite E(G)] : Finite G.Orientation :=
  Orientation.finite G

private noncomputable def orientStep {H : Graph V E} (o : H.Orientation) {e : E} {x y : V}
    (h : H.IsLink e x y) : H.Orientation := by
  classical
  exact
    { tail := fun f ↦ if f.1 = e then ⟨x, h.left_mem⟩ else o.tail f
      head := fun f ↦ if f.1 = e then ⟨y, h.right_mem⟩ else o.head f
      isLink := fun f ↦ by
        by_cases hf : f.1 = e
        · simp only [hf, ↓reduceIte]; exact h
        · simp only [hf, ↓reduceIte]; exact o.isLink f }

private noncomputable def orientTrail {H : Graph V E} (o₀ : H.Orientation) :
    {a b : V} → H.Walk a b → H.Orientation
  | _, _, .nil => o₀
  | _, _, .cons _ h p => orientStep (orientTrail o₀ p) h

private theorem orientTrail_head_of_notMem {H : Graph V E} (o₀ : H.Orientation) {a b : V}
    (q : H.Walk a b) {f : E(H)} (hf : f.1 ∉ q.edges) :
    (orientTrail o₀ q).head f = o₀.head f := by
  induction q with
  | nil => rfl
  | cons e h p ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hf
    simp [orientTrail, orientStep, hf.1, ih hf.2]

private theorem followsOrientation_orientTrail {H : Graph V E} (o₀ : H.Orientation) {a b : V}
    (q : H.Walk a b) (hq : q.IsTrail) : q.FollowsOrientation (orientTrail o₀ q) := by
  induction q with
  | nil => simp
  | cons e h p ih =>
    rw [Walk.isTrail_cons] at hq; rw [Walk.followsOrientation_cons]
    refine ⟨by simp [orientTrail, orientStep], by simp [orientTrail, orientStep],
      (Walk.followsOrientation_congr fun f hf ↦ ?_).mp (ih hq.1)⟩
    have hne : f.1 ≠ e := fun h' ↦ hq.2 (h' ▸ hf)
    simp [orientTrail, orientStep, hne]

private abbrev contractVertex (G : Graph V E) (A : Set E) (v : V(G)) : V(G.contractEdges A) :=
  ⟨G.contractProj A v.1, by rw [vertexSet_contractEdges]; exact Set.mem_image_of_mem _ v.2⟩

private abbrev toContractEdge (G : Graph V E) (A : Set E) (e : E(G.deleteEdges A)) :
    E(G.contractEdges A) := ⟨e.1, by rw [edgeSet_contractEdges]; exact e.2⟩

private abbrev ofContractEdge (G : Graph V E) (A : Set E) (e : E(G.contractEdges A)) :
    E(G.deleteEdges A) := ⟨e.1, (G.edgeSet_contractEdges A).subset e.2⟩

private theorem followsOrientation_mapLe_restrict {A : Set E} (o : G.Orientation) {a b : V}
    {q : (G.restrict A).Walk a b} (hq : q.FollowsOrientation (o.restrict restrict_le)) :
    (q.mapLe restrict_le).FollowsOrientation o := by
  induction q with
  | nil => simp
  | cons f hf p ih =>
    rw [Walk.followsOrientation_cons] at hq; rw [Walk.mapLe_cons, Walk.followsOrientation_cons]
    exact ⟨(o.coe_restrict_tail restrict_le ⟨f, hf.edge_mem⟩).symm.trans hq.1,
      (o.coe_restrict_head restrict_le ⟨f, hf.edge_mem⟩).symm.trans hq.2.1, ih hq.2.2⟩

private theorem no_contract_loop_of_acyclicExtension {A : Set E}
    {o' : (G.deleteEdges A).Orientation}
    (hExt : ∀ o : G.Orientation, o.restrict deleteEdges_le = o' → o.IsAcyclic)
    (e' : E(G.deleteEdges A)) :
    G.contractProj A (o'.tail e').1 ≠ G.contractProj A (o'.head e').1 := by
  intro hproj
  obtain ⟨q, hq⟩ := ((G.contractProj_eq_iff_reachable_restrict
    (deleteEdges_le.vertexSet_mono (o'.head e').2)).mp hproj.symm).exists_isPath
  let oA := orientTrail (Orientation.ofEdgeEnds (G.restrict A)) q
  let o := o'.glueDeleteRestrict oA
  have ho := hExt o (Orientation.glueDeleteRestrict_restrict_deleteEdges o' oA)
  have heG : G.IsLink e'.1 (o'.tail e').1 (o'.head e').1 :=
    deleteEdges_le.isLink_mono (o'.isLink e')
  have hfe : heG.toWalk.FollowsOrientation o := by
    rw [IsLink.followsOrientation_toWalk_iff]
    have ht := o.coe_restrict_tail (deleteEdges_le (F := A)) e'
    have hh := o.coe_restrict_head (deleteEdges_le (F := A)) e'
    rw [Orientation.glueDeleteRestrict_restrict_deleteEdges] at ht hh; exact ⟨ht.symm, hh.symm⟩
  have hfq := followsOrientation_mapLe_restrict o (q := q) <| by
    rw [Orientation.glueDeleteRestrict_restrict_restrict]
    exact followsOrientation_orientTrail _ q hq.isTrail
  have hx : (o'.tail e').1 ∈ V(G) := deleteEdges_le.vertexSet_mono (o'.tail e').2
  have h0 := ho ⟨(o'.tail e').1, hx⟩ ((heG.toWalk.append (q.mapLe restrict_le)).toOriented
    ((Walk.followsOrientation_append _ _).2 ⟨hfe, hfq⟩) hx)
  rw [Walk.length_toOriented] at h0; simp at h0

private def pushContractOrientation (A : Set E) (o' : (G.deleteEdges A).Orientation) :
    (G.contractEdges A).Orientation where
  tail e := contractVertex G A (o'.tail (ofContractEdge G A e))
  head e := contractVertex G A (o'.head (ofContractEdge G A e))
  isLink e := by
    rw [contractEdges_isLink]
    have hl := o'.isLink (ofContractEdge G A e); rw [deleteEdges_isLink] at hl
    exact ⟨_, _, hl.1, hl.2, rfl, rfl⟩

private noncomputable def pullDeleteOrientation (A : Set E) (oc : (G.contractEdges A).Orientation) :
    (G.deleteEdges A).Orientation := by
  classical
  exact
    { tail := fun e ↦ if (oc.tail (toContractEdge G A e)).1 =
          G.contractProj A ((Orientation.ofEdgeEnds (G.deleteEdges A)).tail e).1
        then (Orientation.ofEdgeEnds (G.deleteEdges A)).tail e
        else (Orientation.ofEdgeEnds (G.deleteEdges A)).head e
      head := fun e ↦ if (oc.tail (toContractEdge G A e)).1 =
          G.contractProj A ((Orientation.ofEdgeEnds (G.deleteEdges A)).tail e).1
        then (Orientation.ofEdgeEnds (G.deleteEdges A)).head e
        else (Orientation.ofEdgeEnds (G.deleteEdges A)).tail e
      isLink := fun e ↦ by
        split_ifs
        · exact (Orientation.ofEdgeEnds (G.deleteEdges A)).isLink e
        · exact ((Orientation.ofEdgeEnds (G.deleteEdges A)).isLink e).symm }

private theorem push_pull_eq {A : Set E} (oc : (G.contractEdges A).Orientation) :
    pushContractOrientation A (pullDeleteOrientation A oc) = oc := by
  classical
  refine Orientation.ext fun e ↦ ?_
  let e' := ofContractEdge G A e
  let o₀ := Orientation.ofEdgeEnds (G.deleteEdges A)
  have he' : toContractEdge G A e' = e := Subtype.ext rfl
  have hlink : (G.contractEdges A).IsLink e.1
      (G.contractProj A (o₀.tail e').1) (G.contractProj A (o₀.head e').1) := by
    rw [contractEdges_isLink]; have hl := o₀.isLink e'; rw [deleteEdges_isLink] at hl
    exact ⟨_, _, hl.1, hl.2, rfl, rfl⟩
  have hpair := (oc.isLink e).eq_and_eq_or_eq_and_eq hlink
  dsimp only [pushContractOrientation, pullDeleteOrientation]
  change contractVertex G A (if (oc.tail (toContractEdge G A e')).1 =
      G.contractProj A (o₀.tail e').1 then o₀.tail e' else o₀.head e') = oc.tail e
  rw [he']
  by_cases ht : (oc.tail e).1 = G.contractProj A (o₀.tail e').1
  · simp only [ht, ↓reduceIte, contractVertex]; exact Subtype.ext ht.symm
  · simp only [ht, ↓reduceIte, contractVertex]
    exact Subtype.ext (hpair.resolve_left fun h ↦ ht h.1).1.symm

private theorem pull_push_eq {A : Set E} (o' : (G.deleteEdges A).Orientation)
    (hnl : ∀ e' : E(G.deleteEdges A),
      G.contractProj A (o'.tail e').1 ≠ G.contractProj A (o'.head e').1) :
    pullDeleteOrientation A (pushContractOrientation A o') = o' := by
  classical
  refine Orientation.ext fun e ↦ ?_
  let o₀ := Orientation.ofEdgeEnds (G.deleteEdges A)
  have hpair := o'.tail_eq_and_head_eq_or_tail_eq_and_head_eq o₀ e
  dsimp only [pullDeleteOrientation, pushContractOrientation]
  change (if G.contractProj A (o'.tail (ofContractEdge G A (toContractEdge G A e))).1 =
      G.contractProj A (o₀.tail e).1 then o₀.tail e else o₀.head e) = o'.tail e
  have heq : ofContractEdge G A (toContractEdge G A e) = e := Subtype.ext rfl
  rw [heq]
  by_cases h : G.contractProj A (o'.tail e).1 = G.contractProj A (o₀.tail e).1
  · simp only [h, ↓reduceIte]
    rcases hpair with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact h1.symm
    · exfalso; exact hnl e (h.trans (congrArg (G.contractProj A ∘ Subtype.val) h2.symm))
  · simp only [h, ↓reduceIte]
    rcases hpair with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact absurd (congrArg (G.contractProj A ∘ Subtype.val) h1) h
    · exact h1.symm

private theorem exists_contract_walk_pos {A : Set E} (o : G.Orientation)
    (oc : (G.contractEdges A).Orientation)
    (hoc : ∀ e : E(G.deleteEdges A),
      (oc.tail (toContractEdge G A e)).1 = G.contractProj A (o.tail ⟨e.1, e.2.1⟩).1 ∧
      (oc.head (toContractEdge G A e)).1 = G.contractProj A (o.head ⟨e.1, e.2.1⟩).1)
    {u v : V(G)} (p : ArrowWalk o.Hom u v) :
    ∃ q : ArrowWalk oc.Hom (contractVertex G A u) (contractVertex G A v),
      (∃ a ∈ p.arrows, a.2.2.edge.1 ∉ A) → 0 < q.length := by
  classical
  induction p with
  | nil => exact ⟨ArrowWalk.nil _, by simp⟩
  | @cons m w p a ih =>
    obtain ⟨q, hq⟩ := ih
    by_cases ha : a.edge.1 ∈ A
    · have hmw : contractVertex G A m = contractVertex G A w := Subtype.ext <|
        (G.contractProj_eq_iff_reachable_restrict m.2).mpr
          (IsLink.reachable (e := a.edge.1) (by rw [restrict_isLink]; exact ⟨ha, a.isLink⟩))
      refine ⟨walkCast rfl hmw q, fun hp ↦ ?_⟩
      rw [ArrowWalk.arrows_cons] at hp
      obtain ⟨b, hb, hnb⟩ := hp
      rw [List.mem_append, List.mem_singleton] at hb
      rcases hb with h1 | rfl
      · rw [length_walkCast]; exact hq ⟨b, h1, hnb⟩
      · exact absurd ha hnb
    · let e' : E(G.deleteEdges A) := ⟨a.edge.1, a.edge.2, ha⟩
      refine ⟨q.cons ⟨toContractEdge G A e',
        Subtype.ext ((hoc e').1.trans (congrArg (G.contractProj A ∘ Subtype.val) a.tail_eq)),
        Subtype.ext ((hoc e').2.trans (congrArg (G.contractProj A ∘ Subtype.val) a.head_eq))⟩,
        fun _ ↦ by simp⟩

private theorem extendLiftStep {A : Set E} (o' : (G.deleteEdges A).Orientation)
    (S : Set V(G.contractEdges A)) {x₀ u₀ : V(G)} {u₁ u₂ : V(G.contractEdges A)}
    (oA₁ : (G.restrict A).Orientation) (w₁ : G.Walk x₀.1 u₀.1)
    (b : (pushContractOrientation A o').Hom u₁ u₂) (hu₀ : G.contractProj A u₀.1 = u₁.1)
    (hw₁ : w₁.FollowsOrientation (o'.glueDeleteRestrict oA₁))
    (hw₁e : ∀ f ∈ w₁.edges, f ∈ A →
      ∃ v ∈ S, ∀ pt, (G.restrict A).Inc f pt → G.contractProj A pt = v.1)
    (hu₁S : u₁ ∉ S) :
    ∃ (oA₂ : (G.restrict A).Orientation) (v₀ : V(G)) (w₂ : G.Walk x₀.1 v₀.1),
      v₀.1 = (o'.head (ofContractEdge G A b.edge)).1 ∧ 0 < w₂.length ∧
      G.contractProj A v₀.1 = u₂.1 ∧ w₂.FollowsOrientation (o'.glueDeleteRestrict oA₂) ∧
      ∀ f ∈ w₂.edges, f ∈ A →
        ∃ v ∈ insert u₁ S, ∀ pt, (G.restrict A).Inc f pt → G.contractProj A pt = v.1 := by
  classical
  let e_b := ofContractEdge G A b.edge
  let t_b : V(G) := ⟨(o'.tail e_b).1, deleteEdges_le.vertexSet_mono (o'.tail e_b).2⟩
  let h_b : V(G) := ⟨(o'.head e_b).1, deleteEdges_le.vertexSet_mono (o'.head e_b).2⟩
  have ht_b : G.contractProj A t_b.1 = u₁.1 := by
    simpa [pushContractOrientation, e_b] using congrArg Subtype.val b.tail_eq
  have hh_b : G.contractProj A h_b.1 = u₂.1 := by
    simpa [pushContractOrientation, e_b] using congrArg Subtype.val b.head_eq
  obtain ⟨r, hr⟩ := ((G.contractProj_eq_iff_reachable_restrict u₀.2).mp
    (hu₀.trans ht_b.symm)).exists_isPath
  let oA₂ := orientTrail oA₁ r
  have hproj_r : ∀ f ∈ r.edges, ∀ pt, (G.restrict A).Inc f pt → G.contractProj A pt = u₁.1 :=
    fun f hf pt ⟨_, hw⟩ ↦ ((G.contractProj_eq_iff_reachable_restrict u₀.2).mpr
      ((r.takeUntil pt (r.mem_support_of_isLink_of_mem_edges hw hf)).reachable
        (by simp))).symm.trans hu₀
  have hw₁' : w₁.FollowsOrientation (o'.glueDeleteRestrict oA₂) := by
    refine (Walk.followsOrientation_congr fun f hf ↦ ?_).mp hw₁
    apply Subtype.ext; by_cases hfA : f.1 ∈ A
    · have hfr : f.1 ∉ r.edges := fun hfr ↦ by
        obtain ⟨v, hvS, hv⟩ := hw₁e f.1 hf hfA
        obtain ⟨pt, _, hpt⟩ :=
          (G.restrict A).exists_isLink_of_mem_edgeSet (r.edges_subset_edgeSet hfr)
        exact hu₁S (Subtype.ext ((hv pt hpt.inc_left).symm.trans
          (hproj_r f.1 hfr pt hpt.inc_left)) ▸ hvS)
      simp only [Orientation.glueDeleteRestrict, hfA, ↓reduceDIte]
      exact congrArg Subtype.val
        (orientTrail_head_of_notMem oA₁ r (f := ⟨f.1, f.2, hfA⟩) hfr).symm
    · simp [Orientation.glueDeleteRestrict, hfA]
  have hr_fol : (r.mapLe restrict_le).FollowsOrientation (o'.glueDeleteRestrict oA₂) :=
    followsOrientation_mapLe_restrict _ <| by
      rw [Orientation.glueDeleteRestrict_restrict_restrict]
      exact followsOrientation_orientTrail oA₁ r hr.isTrail
  have hbG : G.IsLink e_b.1 t_b.1 h_b.1 := deleteEdges_le.isLink_mono (o'.isLink e_b)
  have hfb : hbG.toWalk.FollowsOrientation (o'.glueDeleteRestrict oA₂) := by
    rw [IsLink.followsOrientation_toWalk_iff]
    have ht := (o'.glueDeleteRestrict oA₂).coe_restrict_tail (deleteEdges_le (F := A)) e_b
    have hh := (o'.glueDeleteRestrict oA₂).coe_restrict_head (deleteEdges_le (F := A)) e_b
    rw [Orientation.glueDeleteRestrict_restrict_deleteEdges] at ht hh; exact ⟨ht.symm, hh.symm⟩
  let w₂ := w₁.append ((r.mapLe restrict_le).append hbG.toWalk)
  refine ⟨oA₂, h_b, w₂, rfl, by simp [w₂], hh_b,
    (Walk.followsOrientation_append _ _).2
      ⟨hw₁', (Walk.followsOrientation_append _ _).2 ⟨hr_fol, hfb⟩⟩,
    fun f hf hfA ↦ ?_⟩
  simp only [w₂, Walk.edges_append, List.mem_append] at hf
  rcases hf with hf | hf | hf
  · obtain ⟨v, hvS, hv⟩ := hw₁e f hf hfA; exact ⟨v, mem_insert_of_mem u₁ hvS, hv⟩
  · rw [Walk.edges_mapLe_eq_edges] at hf
    exact ⟨u₁, mem_insert _ S, hproj_r f hf⟩
  · rw [IsLink.edges_toWalk, List.mem_singleton] at hf; subst hf; exact absurd hfA e_b.2.2

private theorem liftPathToContractCycle {A : Set E} {o' : (G.deleteEdges A).Orientation}
    (hExt : ∀ o : G.Orientation, o.restrict deleteEdges_le = o' → o.IsAcyclic) :
    (pushContractOrientation A o').IsAcyclic := by
  let oc := pushContractOrientation A o'
  rw [Orientation.isAcyclic_iff_not_isCycle]
  intro z c hc
  have hlen : 0 < c.length := (ArrowWalk.isCycle_def c).1 hc |>.1
  cases c with
  | nil => simp at hlen
  | @cons y _ p a =>
    have hp : ArrowWalk.IsPath p := by
      rw [ArrowWalk.isPath_def]
      have hv : ArrowWalk.vertices p = z :: (ArrowWalk.vertices p).tail := by
        rw [← ArrowWalk.map_target_arrows p]
        exact ArrowWalk.vertices_eq_cons_map_target_arrows p
      have htail : ((ArrowWalk.vertices p).tail ++ [z]).Nodup := by
        have h1 := (ArrowWalk.isCycle_def (ArrowWalk.cons (Q := oc.Hom) p a)).1 hc |>.2
        rw [ArrowWalk.vertices_cons, List.concat_eq_append,
          List.tail_append_of_ne_nil (by
            rw [ArrowWalk.vertices_eq_cons_map_target_arrows]
            exact List.cons_ne_nil _ _)] at h1
        exact h1
      have hnd := List.nodup_append.mp htail
      rw [hv, List.nodup_cons]; exact ⟨fun hz ↦ hnd.2.2 z hz z (by simp) rfl, hnd.1⟩
    let eₐ := ofContractEdge G A a.edge
    let x₀ : V(G) := ⟨(o'.head eₐ).1, deleteEdges_le.vertexSet_mono (o'.head eₐ).2⟩
    have hx₀ : G.contractProj A x₀.1 = z.1 := by
      simpa [oc, pushContractOrientation, eₐ] using congrArg Subtype.val a.head_eq
    have hlifting : ∀ {u : V(G.contractEdges A)} (q : ArrowWalk oc.Hom z u),
        ArrowWalk.IsPath q →
        ∃ (u₀ : V(G)) (oA : (G.restrict A).Orientation) (w : G.Walk x₀.1 u₀.1),
          G.contractProj A u₀.1 = u.1 ∧ w.FollowsOrientation (o'.glueDeleteRestrict oA) ∧
          (∀ f ∈ w.edges, f ∈ A →
            ∃ v ∈ (ArrowWalk.vertices (Q := oc.Hom) q).dropLast,
              ∀ pt, (G.restrict A).Inc f pt → G.contractProj A pt = v.1) := by
      intro u q hq; induction q with
      | nil =>
        exact ⟨x₀, Orientation.ofEdgeEnds _, .nil, hx₀, Walk.followsOrientation_nil _, by simp⟩
      | @cons u₁ u₂ q' b ih =>
        have hq' := hq.of_cons
        obtain ⟨u₀, oA₁, w₁, hu₀, hw₁, hw₁e⟩ := ih hq'
        obtain ⟨oA₂, v₀, w₂, -, -, hv₀, hw₂, hw₂e⟩ := extendLiftStep o'
          {v | v ∈ (ArrowWalk.vertices (Q := oc.Hom) q').dropLast}
          oA₁ w₁ b hu₀ hw₁ hw₁e (notMem_dropLast_of_isPath hq')
        refine ⟨v₀, oA₂, w₂, hv₀, hw₂, fun f hf hfA ↦ ?_⟩
        obtain ⟨v, hv, hpt⟩ := hw₂e f hf hfA
        rw [ArrowWalk.vertices_cons, List.concat_eq_append,
          List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _),
          List.dropLast_singleton, List.append_nil]
        rcases hv with rfl | hv'
        · exact ⟨v, List.mem_of_getLast? (ArrowWalk.vertices_getLast? q'), hpt⟩
        · exact ⟨v, List.dropLast_subset _ hv', hpt⟩
    obtain ⟨y₀, oA₁, w₁, hy₀, hw₁, hw₁e⟩ := hlifting p hp
    obtain ⟨oA₂, v₀, w₂, hv₀, hpos, -, hw₂, -⟩ := extendLiftStep o'
      {v | v ∈ (ArrowWalk.vertices (Q := oc.Hom) p).dropLast}
      oA₁ w₁ a hy₀ hw₁ hw₁e (notMem_dropLast_of_isPath hp)
    have hvx : v₀ = x₀ := Subtype.ext hv₀
    cases hvx
    have h0 := hExt _ (Orientation.glueDeleteRestrict_restrict_deleteEdges o' oA₂) x₀
      (w₂.toOriented hw₂ x₀.2)
    rw [Walk.length_toOriented] at h0; omega

/-- For an independent edge set `A` of `G.cycleMatroid`, orientations of `G \ A` whose every
extension to `G` is acyclic correspond bijectively to acyclic orientations of `G / A`. -/
noncomputable def contractAcyclicEquiv {A : Set E} (hA : G.cycleMatroid.Indep A) :
    {o' : (G.deleteEdges A).Orientation |
      ∀ o : G.Orientation, o.restrict deleteEdges_le = o' → o.IsAcyclic} ≃
    {oc : (G.contractEdges A).Orientation | oc.IsAcyclic} :=
  let hAF : (G.restrict A).IsForest := (G.cycleMatroid_indep_iff.mp hA).2
  { toFun := fun ⟨o', ho'⟩ ↦ ⟨pushContractOrientation A o', liftPathToContractCycle ho'⟩
    invFun := fun ⟨oc, hoc⟩ ↦ ⟨pullDeleteOrientation A oc, fun o ho ↦ by
      rw [Orientation.isAcyclic_iff_not_isCycle]
      intro x c hc
      have hnotA : ∃ a ∈ c.arrows, a.2.2.edge.1 ∉ A := by
        by_contra hall; push Not at hall
        have hsub : ∀ f ∈ (o.forgetWalk c).edges, f ∈ E(G.restrict A) := fun f hf ↦ by
          rw [o.edges_forgetWalk, List.mem_map] at hf
          obtain ⟨a, ha, rfl⟩ := hf; exact ⟨a.2.2.edge.2, hall a ha⟩
        exact isForest_def.mp hAF _ (((o.forgetWalk c).isCycle_transfer restrict_le hsub).2
          ((o.isCycle_forgetWalk_iff c).2 hc))
      have hoc_eq : ∀ e : E(G.deleteEdges A),
          (oc.tail (toContractEdge G A e)).1 = G.contractProj A (o.tail ⟨e.1, e.2.1⟩).1 ∧
          (oc.head (toContractEdge G A e)).1 =
            G.contractProj A (o.head ⟨e.1, e.2.1⟩).1 := fun e ↦ by
        have ht := o.coe_restrict_tail (deleteEdges_le (F := A)) e
        have hh := o.coe_restrict_head (deleteEdges_le (F := A)) e
        have hpush := push_pull_eq (A := A) oc
        have hpt := congrArg (fun z : (G.contractEdges A).Orientation ↦
          (z.tail (toContractEdge G A e)).1) hpush
        have hph := congrArg (fun z : (G.contractEdges A).Orientation ↦
          (z.head (toContractEdge G A e)).1) hpush
        simp only [pushContractOrientation, ofContractEdge] at hpt hph
        rw [ho] at ht hh
        exact ⟨hpt.symm.trans (congrArg (G.contractProj A) ht),
          hph.symm.trans (congrArg (G.contractProj A) hh)⟩
      obtain ⟨q, hpos⟩ := exists_contract_walk_pos o oc hoc_eq c
      have h0 := hoc (contractVertex G A x) q
      have := hpos hnotA; omega⟩
    left_inv := fun ⟨o', ho'⟩ ↦ Subtype.ext <|
      pull_push_eq o' (no_contract_loop_of_acyclicExtension ho')
    right_inv := fun ⟨oc, _⟩ ↦ Subtype.ext <| push_pull_eq oc }

private noncomputable def extendEdge {e : E} {x y : V}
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

private theorem extendEdge_restrict {e : E} {x y : V}
    (o' : (G.deleteEdges {e}).Orientation) (hlink : G.IsLink e x y) (dir : Bool) :
    (extendEdge o' hlink dir).restrict deleteEdges_le = o' := by
  ext f; rw [Orientation.coe_restrict_tail]
  have hf : f.1 ≠ e := f.2.2; simp [extendEdge, hf]

private theorem eq_extendEdge {e : E} {x y : V} (o : G.Orientation) (hlink : G.IsLink e x y) :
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

private theorem exists_restrict_walk_of_notMem {e : E} {o : G.Orientation}
    {o' : (G.deleteEdges {e}).Orientation} (ho : o.restrict deleteEdges_le = o')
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

private theorem isAcyclic_extendEdge_true_iff {e : E} {x y : V}
    (o' : (G.deleteEdges {e}).Orientation) (hlink : G.IsLink e x y) :
    (extendEdge o' hlink true).IsAcyclic ↔
      o'.IsAcyclic ∧ IsEmpty (ArrowWalk o'.Hom ⟨y, hlink.right_mem⟩ ⟨x, hlink.left_mem⟩) := by
  let o := extendEdge o' hlink true
  have ho_res : o.restrict deleteEdges_le = o' := extendEdge_restrict o' hlink true
  constructor
  · intro ho; refine ⟨ho_res ▸ ho.restrict deleteEdges_le, ⟨fun q ↦ ?_⟩⟩
    have q' := Orientation.mapWalkOfRestrict deleteEdges_le ho_res q
    let a : o.Hom ⟨x, hlink.left_mem⟩ ⟨y, hlink.right_mem⟩ :=
      ⟨⟨e, hlink.edge_mem⟩, by simp [o, extendEdge], by simp [o, extendEdge]⟩
    have h0 := ho ⟨y, hlink.right_mem⟩ (q'.cons a)
    change (q'.cons a).length = 0 at h0; simp at h0
  · rintro ⟨ho', hemp⟩; rw [Orientation.isAcyclic_iff_not_isCycle]; intro z c hc
    by_cases he : ∃ a ∈ c.arrows, a.2.2.edge.1 = e
    · obtain ⟨⟨u, v, a⟩, ha, hea⟩ := he
      obtain ⟨c₁, c₂, hc_eq⟩ := ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
      have hnd := hc.nodup_arrows
      rw [hc_eq, ArrowWalk.arrows_comp, ArrowWalk.arrows_comp, ArrowWalk.arrows_cons,
        ArrowWalk.arrows_nil, List.nil_append] at hnd
      have ha_eq : ∀ b ∈ (c₂.comp c₁).arrows, b.2.2.edge.1 ≠ e := fun b hb hbe ↦ by
        have hmem : b ∈ c₁.arrows ∨ b ∈ c₂.arrows := by
          rw [ArrowWalk.arrows_comp, List.mem_append] at hb; exact hb.symm
        have hb_eq : b = ⟨u, v, a⟩ := o.totalHom_edge_val_injective (hbe.trans hea.symm)
        rcases hmem with h1 | h2
        · exact (List.nodup_append.mp hnd).2.2 ⟨u, v, a⟩ (hb_eq ▸ h1) ⟨u, v, a⟩ (by simp) rfl
        · exact (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1 (hb_eq ▸ h2)
      have hu : u = ⟨x, hlink.left_mem⟩ := Subtype.ext <| by
        have h1 : (o.tail a.edge : V) = x := by
          have : a.edge = ⟨e, hlink.edge_mem⟩ := Subtype.ext hea
          rw [this]; simp [o, extendEdge]
        exact (congrArg Subtype.val a.tail_eq).symm.trans h1
      have hv : v = ⟨y, hlink.right_mem⟩ := Subtype.ext <| by
        have h1 : (o.head a.edge : V) = y := by
          have : a.edge = ⟨e, hlink.edge_mem⟩ := Subtype.ext hea
          rw [this]; simp [o, extendEdge]
        exact (congrArg Subtype.val a.head_eq).symm.trans h1
      let w := walkCast hv hu (c₂.comp c₁)
      have hw : ∀ b ∈ w.arrows, b.2.2.edge.1 ≠ e := by cases hv; cases hu; exact ha_eq
      exact hemp.false (exists_restrict_walk_of_notMem ho_res w hw).choose
    · push Not at he
      obtain ⟨q, hq⟩ := exists_restrict_walk_of_notMem ho_res c he
      have h0 := ho' _ q; have hpos := (ArrowWalk.isCycle_def c).1 hc |>.1; omega

private theorem isAcyclic_extendEdge_false_iff {e : E} {x y : V}
    (o' : (G.deleteEdges {e}).Orientation) (hlink : G.IsLink e x y) :
    (extendEdge o' hlink false).IsAcyclic ↔
      o'.IsAcyclic ∧ IsEmpty (ArrowWalk o'.Hom ⟨x, hlink.left_mem⟩ ⟨y, hlink.right_mem⟩) := by
  have heq : extendEdge o' hlink false = extendEdge o' hlink.symm true := by
    ext f; simp only [extendEdge]; by_cases hf : f.1 = e <;> simp [hf]
  rw [heq]; exact isAcyclic_extendEdge_true_iff o' hlink.symm

/-- Number of acyclic orientations of a multigraph `G`. -/
noncomputable def acyclicOrientationCount (G : Graph V E) : ℕ :=
  Set.ncard {o : G.Orientation | o.IsAcyclic}

/-- Definitional unfolding of `Graph.acyclicOrientationCount`. -/
theorem acyclicOrientationCount_def (G : Graph V E) :
    G.acyclicOrientationCount = Set.ncard {o : G.Orientation | o.IsAcyclic} := by
  rw [acyclicOrientationCount]

/-- A multigraph with no actual edges has a unique (acyclic) orientation. -/
theorem acyclicOrientationCount_eq_one_of_edgeSet_eq_empty (hE : E(G) = ∅) :
    G.acyclicOrientationCount = 1 := by
  have hemp : IsEmpty E(G) := ⟨fun e ↦ by simpa [hE] using e.2⟩
  have hsub : Subsingleton G.Orientation := ⟨fun _ _ ↦ Orientation.ext fun e ↦ hemp.elim e⟩
  have huniv : {o : G.Orientation | o.IsAcyclic} = Set.univ := by
    ext o; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    intro x p; cases p with | nil => rfl | cons _ a => exact hemp.elim a.edge
  rw [acyclicOrientationCount, huniv, Set.ncard_univ, Nat.card_eq_one_iff_unique]
  exact ⟨hsub, ⟨Orientation.ofEdgeEnds G⟩⟩

/-- A multigraph with a loop has no acyclic orientations. -/
theorem IsLoopAt.acyclicOrientationCount_eq_zero {e : E} {x : V} (h : G.IsLoopAt e x) :
    G.acyclicOrientationCount = 0 := by
  have hemp : {o : G.Orientation | o.IsAcyclic} = ∅ := by
    ext o; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact fun ho ↦ ho.not_isLoopAt e x h
  rw [acyclicOrientationCount, hemp, Set.ncard_empty]

private noncomputable def orientationSplitEquiv {e : E} {x y : V} (hlink : G.IsLink e x y)
    (hxy : x ≠ y) : G.Orientation ≃ (G.deleteEdges {e}).Orientation × Bool := by
  classical
  exact
    { toFun := fun o ↦ (o.restrict deleteEdges_le, decide ((o.tail ⟨e, hlink.edge_mem⟩ : V) = x))
      invFun := fun p ↦ extendEdge p.1 hlink p.2
      left_inv := fun o ↦ (eq_extendEdge o hlink).symm
      right_inv := fun ⟨o', dir⟩ ↦ Prod.ext (extendEdge_restrict o' hlink dir)
        (by cases dir <;> simp [extendEdge, hxy.symm]) }

/-- Single-edge deletion-contraction recurrence for acyclic orientations at a non-loop edge. -/
theorem acyclicOrientationCount_eq_add_of_not_isLoopAt [Finite E(G)] {e : E}
    (he : e ∈ E(G)) (hnl : ∀ x, ¬ G.IsLoopAt e x) :
    G.acyclicOrientationCount =
      (G.deleteEdges {e}).acyclicOrientationCount +
        (G.contractEdges {e}).acyclicOrientationCount := by
  classical
  obtain ⟨x, y, hlink⟩ := G.exists_isLink_of_mem_edgeSet he
  have hxy : x ≠ y := fun h ↦ hnl x (isLink_self_iff.mp (h ▸ hlink))
  have hind : G.cycleMatroid.Indep {e} := indep_singleton.mpr <|
    isNonloop_of_not_isLoop (by simpa using he) fun hl ↦ by
      obtain ⟨z, hz⟩ := cycleMatroid_isLoop_iff_exists_isLoopAt.mp hl; exact hnl z hz
  let φ := orientationSplitEquiv hlink hxy
  have := finite_edgeSet_deleteEdges G {e}; have : Finite (G.deleteEdges {e}).Orientation :=
    Orientation.finite _
  have hsplit := ncard_prod_bool_eq (fun o' dir ↦ (extendEdge o' hlink dir).IsAcyclic)
  have hLHS : G.acyclicOrientationCount =
      Set.ncard {p : (G.deleteEdges {e}).Orientation × Bool |
        (extendEdge p.1 hlink p.2).IsAcyclic} :=
    Set.ncard_congr'
      { toFun := fun ⟨o, ho⟩ ↦ ⟨φ o, by
          simpa [φ, orientationSplitEquiv, ← eq_extendEdge o hlink] using ho⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨φ.symm p, hp⟩
        left_inv := fun ⟨o, _⟩ ↦ Subtype.ext (φ.left_inv o)
        right_inv := fun ⟨p, _⟩ ↦ Subtype.ext (φ.right_inv p) }
  have hOr : {o' : (G.deleteEdges {e}).Orientation |
      (extendEdge o' hlink true).IsAcyclic ∨ (extendEdge o' hlink false).IsAcyclic} =
      {o' | o'.IsAcyclic} := by
    ext o'; simp only [Set.mem_ofPred_eq, isAcyclic_extendEdge_true_iff,
      isAcyclic_extendEdge_false_iff]
    refine ⟨fun h ↦ h.elim And.left And.left, fun ho' ↦ ?_⟩
    by_contra hboth; simp only [not_or, not_and, ho', true_implies, not_isEmpty_iff] at hboth
    obtain ⟨q₁⟩ := hboth.1; obtain ⟨q₂⟩ := hboth.2
    have h0 := ho' ⟨y, hlink.right_mem⟩ (q₁.comp q₂)
    have hlen : 0 < q₁.length := by
      cases q₁ with | nil => exact absurd rfl hxy.symm | cons _ _ => simp
    rw [← ArrowWalk.length_arrows, ArrowWalk.arrows_comp, List.length_append,
      ArrowWalk.length_arrows, ArrowWalk.length_arrows] at h0
    omega
  have hAnd : {o' : (G.deleteEdges {e}).Orientation |
      (extendEdge o' hlink true).IsAcyclic ∧ (extendEdge o' hlink false).IsAcyclic} =
      {o' | ∀ o : G.Orientation, o.restrict deleteEdges_le = o' → o.IsAcyclic} := by
    ext o'; simp only [Set.mem_ofPred_eq]
    refine ⟨fun ⟨ht, hf⟩ o ho ↦ ?_, fun h ↦ ⟨h _ (extendEdge_restrict _ _ _),
        h _ (extendEdge_restrict _ _ _)⟩⟩
    rw [eq_extendEdge o hlink, ho]
    cases decide ((o.tail ⟨e, hlink.edge_mem⟩ : V) = x) <;> assumption
  rw [hLHS, hsplit, hOr, hAnd, Set.ncard_congr' (contractAcyclicEquiv hind),
    acyclicOrientationCount, acyclicOrientationCount]

/-- Bridge deletion-contraction (doubling) rule for acyclic orientations. -/
theorem IsBridge.acyclicOrientationCount_eq [Finite E(G)] {e : E} (he : G.IsBridge e) :
    G.acyclicOrientationCount = 2 * (G.deleteEdges {e}).acyclicOrientationCount := by
  classical
  obtain ⟨x, y, hlink⟩ := G.exists_isLink_of_mem_edgeSet he.mem_edgeSet
  have hnl : ∀ z, ¬ G.IsLoopAt e z := fun z h ↦ h.not_isBridge he
  have hnotr : ¬ (G.deleteEdges {e}).Reachable x y := he.not_reachable_deleteEdges hlink
  have hind : G.cycleMatroid.Indep {e} := indep_singleton.mpr <|
    isNonloop_of_not_isLoop (by simpa using he.mem_edgeSet) fun hl ↦ by
      obtain ⟨z, hz⟩ := cycleMatroid_isLoop_iff_exists_isLoopAt.mp hl; exact hnl z hz
  have hcon : (G.contractEdges {e}).acyclicOrientationCount =
      (G.deleteEdges {e}).acyclicOrientationCount := by
    rw [acyclicOrientationCount, ← Set.ncard_congr' (contractAcyclicEquiv hind),
      acyclicOrientationCount]
    congr 1; ext o'; simp only [Set.mem_ofPred_eq]
    refine ⟨fun h ↦ extendEdge_restrict o' hlink true ▸
        (h _ (extendEdge_restrict o' hlink true)).restrict deleteEdges_le,
      fun ho' o ho ↦ ?_⟩
    rw [eq_extendEdge o hlink, ho]
    have hemp1 : IsEmpty (ArrowWalk o'.Hom ⟨x, hlink.left_mem⟩ ⟨y, hlink.right_mem⟩) := ⟨fun q ↦
      hnotr ((o'.forgetWalk q).reachable (by simp [hlink.left_mem]))⟩
    have hemp2 : IsEmpty (ArrowWalk o'.Hom ⟨y, hlink.right_mem⟩ ⟨x, hlink.left_mem⟩) := ⟨fun q ↦
      hnotr ((o'.forgetWalk q).reachable (by simp [hlink.right_mem])).symm⟩
    cases decide ((o.tail ⟨e, hlink.edge_mem⟩ : V) = x)
    · exact (isAcyclic_extendEdge_false_iff o' hlink).2 ⟨ho', hemp1⟩
    · exact (isAcyclic_extendEdge_true_iff o' hlink).2 ⟨ho', hemp2⟩
  rw [acyclicOrientationCount_eq_add_of_not_isLoopAt he.mem_edgeSet hnl, hcon, two_mul]

/-- Stanley's Tutte evaluation theorem: `acyclicOrientationCount G = T_{M(G)}(2, 0)`. -/
theorem acyclicOrientationCount_eq_eval_two_zero [Finite V(G)] [Finite E(G)] :
    (G.acyclicOrientationCount : ℤ) = MvPolynomial.eval ![2, 0] G.cycleMatroid.tuttePoly :=
  tuttePoly_cycleMatroid_eval_eq 2 0 (fun H ↦ H.acyclicOrientationCount)
    (fun _ hE ↦ acyclicOrientationCount_eq_one_of_edgeSet_eq_empty hE)
    (fun _ _ _ _ hz ↦ by simp [hz.acyclicOrientationCount_eq_zero])
    (fun _ _ _ hb ↦ by simp [hb.acyclicOrientationCount_eq])
    (fun _ _ _ he hnl _ ↦ acyclicOrientationCount_eq_add_of_not_isLoopAt he hnl) G

/-- Cardinality of acyclic-preserving orientations of `G \ A` via restriction equality. -/
theorem ncard_acyclicExtension_eq_contractEdges {A : Set E} (hA : G.cycleMatroid.Indep A) :
    Set.ncard {o' : (G.deleteEdges A).Orientation |
      ∀ o : G.Orientation, o.restrict deleteEdges_le = o' → o.IsAcyclic} =
      (G.contractEdges A).acyclicOrientationCount :=
  Set.ncard_congr' (contractAcyclicEquiv hA)

/-- Cardinality of acyclic-preserving orientations of `G \ A` via explicit gluing. -/
theorem ncard_glueAcyclic_eq_contractEdges {A : Set E} (hA : G.cycleMatroid.Indep A) :
    Set.ncard {o' : (G.deleteEdges A).Orientation |
      ∀ oA : (G.restrict A).Orientation, (o'.glueDeleteRestrict oA).IsAcyclic} =
      (G.contractEdges A).acyclicOrientationCount := by
  have heq : {o' : (G.deleteEdges A).Orientation |
      ∀ oA : (G.restrict A).Orientation, (o'.glueDeleteRestrict oA).IsAcyclic} =
      {o' : (G.deleteEdges A).Orientation |
        ∀ o : G.Orientation, o.restrict deleteEdges_le = o' → o.IsAcyclic} := by
    ext o'; simp only [Set.mem_ofPred_eq]
    refine ⟨fun h o ho ↦ ?_,
      fun h oA ↦ h _ (Orientation.glueDeleteRestrict_restrict_deleteEdges o' oA)⟩
    rw [← Orientation.glueDeleteRestrict_self (A := A) o, ho]; exact h (o.restrict restrict_le)
  rw [heq]; exact ncard_acyclicExtension_eq_contractEdges hA

/-- Tutte evaluation at `(2, 0)` of `M(G) ／ A` for an independent edge set `A`. -/
theorem ncard_acyclicExtension_eq_eval_two_zero [Finite V(G)] [Finite E(G)] {A : Set E}
    (hA : G.cycleMatroid.Indep A) :
    (Set.ncard {o' : (G.deleteEdges A).Orientation |
      ∀ o : G.Orientation, o.restrict deleteEdges_le = o' → o.IsAcyclic} : ℤ) =
      MvPolynomial.eval ![2, 0] (G.cycleMatroid ／ A).tuttePoly := by
  have : Finite V(G.contractEdges A) := by
    rw [vertexSet_contractEdges]; exact Set.Finite.image _ (Set.toFinite V(G))
  have := finite_edgeSet_contractEdges G A
  rw [ncard_acyclicExtension_eq_contractEdges hA, acyclicOrientationCount_eq_eval_two_zero,
    cycleMatroid_contractEdges]

end AcyclicOrientations

end Graph
