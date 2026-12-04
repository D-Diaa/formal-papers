module

public import PaperLib.Combinatorics.Graph.StallingsCore
public import TauCeti.Combinatorics.Graph.Orientation.Basic

import Mathlib.Tactic.Group

/-!
# Regular Group Covering Multigraphs, Deck Actions, and Tree Lifts

Given an oriented multigraph `(G, orient)` and an edge-holonomy (voltage) assignment `hol : E → Γ`
with values in a group `Γ`, we construct for every graph `H : Graph V E` its concrete regular
covering multigraph `liftGraphAux G orient hol H` on vertex type `Γ × V` and edge type `Γ × E`.

We establish:
1. **Left deck action `smulLiftAux` and intrinsic component stabilizer `compStabAux`**:
   monotone action preserving `IsClosedSubgraph` and `IsConnectedComponentOf`, conjugation law
   `compStabAux (smulLiftAux γ C) = (compStabAux C).map (MulAut.conj γ).toMonoidHom`, and fiber
   characterization `fiber_mem_compStabAux`.
2. **Walk projection `projWalkAux` and walk lifting `exists_liftWalkAux`**:
   lifting walks from `H ≤ G` to `liftGraphAux G orient hol H` and projecting lifted walks back to
   `H` preserving length, projection of support, and edge identities.
3. **Connected-component elevation API**:
   existence (`liftCompAux_exists`), deck transitivity (`liftCompAux_transitive`), disjointness or
   equality (`liftCompAux_disjoint_or_eq`), subgraph component containment with stabilizer
   monotonicity (`liftCompAux_subset_exists`), and `π₁`-surjectivity (`compStabAux_liftGraph_self`,
   `eq_liftGraph_self_of_isConnectedComponentOf`).
4. **Tree lift structure (`tree_liftCompAux_props`)**:
   every connected component of `liftGraphAux G orient hol H` above a tree `H ≤ G` has trivial
   deck stabilizer (`compStabAux C = ⊥`), injects on `V(C)` under `Prod.snd`, and is itself a tree
   whose vertex pairs are joined by paths with `Prod.snd`-nodup edge lists in `E(H)`.

## Main declarations

* `TauCeti.liftTailAux`, `TauCeti.liftHeadAux`, `TauCeti.orientedStartAux`,
  `TauCeti.orientedEndAux`, `TauCeti.liftGraphAux`
* `TauCeti.smulLiftAux`, `TauCeti.compStabAux`
* `TauCeti.projLinkAux`, `TauCeti.projWalkAux`, `TauCeti.exists_liftWalkAux`,
  `TauCeti.exists_lift_reachable`
* `TauCeti.liftCompAux_exists`, `TauCeti.liftCompAux_transitive`,
  `TauCeti.liftCompAux_disjoint_or_eq`, `TauCeti.liftCompAux_subset_exists`,
  `TauCeti.compStabAux_liftGraph_self`, `TauCeti.eq_liftGraph_self_of_isConnectedComponentOf`
* `TauCeti.tree_liftCompAux_props`
-/

@[expose] public section

open Set
open scoped Graph

namespace TauCeti

section CoveringGraph

variable {Γ V E : Type*}

/-- Tail vertex `(γ, tail(e))` of a lifted edge `(γ, e)` in the voltage covering graph. -/
def liftTailAux {G : Graph V E} (orient : G.Orientation) (γ : Γ) (e : E) (he : e ∈ E(G)) :
    Γ × V :=
  (γ, (orient.tail ⟨e, he⟩).1)

@[simp] theorem liftTailAux_apply {G : Graph V E} (orient : G.Orientation) (γ : Γ) (e : E)
    (he : e ∈ E(G)) :
    liftTailAux orient γ e he = (γ, (orient.tail ⟨e, he⟩).1) := rfl

variable [Group Γ]

/-- Head vertex `(γ * hol(e), head(e))` of a lifted edge `(γ, e)` in the voltage covering graph. -/
def liftHeadAux {G : Graph V E} (orient : G.Orientation) (hol : E → Γ) (γ : Γ) (e : E)
    (he : e ∈ E(G)) : Γ × V :=
  (γ * hol e, (orient.head ⟨e, he⟩).1)

@[simp] theorem liftHeadAux_apply {G : Graph V E} (orient : G.Orientation) (hol : E → Γ) (γ : Γ)
    (e : E) (he : e ∈ E(G)) :
    liftHeadAux orient hol γ e he = (γ * hol e, (orient.head ⟨e, he⟩).1) := rfl

/-- Starting endpoint of `(γ, e)` traversed forward (`rev = false`) or backward (`rev = true`). -/
def orientedStartAux {G : Graph V E} (orient : G.Orientation) (hol : E → Γ) (ge : Γ × E)
    (he : ge.2 ∈ E(G)) (rev : Bool) : Γ × V :=
  if rev then liftHeadAux orient hol ge.1 ge.2 he else liftTailAux orient ge.1 ge.2 he

@[simp] theorem orientedStartAux_false {G : Graph V E} (orient : G.Orientation) (hol : E → Γ)
    (ge : Γ × E) (he : ge.2 ∈ E(G)) :
    orientedStartAux orient hol ge he false = liftTailAux orient ge.1 ge.2 he := rfl

@[simp] theorem orientedStartAux_true {G : Graph V E} (orient : G.Orientation) (hol : E → Γ)
    (ge : Γ × E) (he : ge.2 ∈ E(G)) :
    orientedStartAux orient hol ge he true = liftHeadAux orient hol ge.1 ge.2 he := rfl

/-- Ending endpoint of `(γ, e)` traversed forward (`rev = false`) or backward (`rev = true`). -/
def orientedEndAux {G : Graph V E} (orient : G.Orientation) (hol : E → Γ) (ge : Γ × E)
    (he : ge.2 ∈ E(G)) (rev : Bool) : Γ × V :=
  if rev then liftTailAux orient ge.1 ge.2 he else liftHeadAux orient hol ge.1 ge.2 he

@[simp] theorem orientedEndAux_false {G : Graph V E} (orient : G.Orientation) (hol : E → Γ)
    (ge : Γ × E) (he : ge.2 ∈ E(G)) :
    orientedEndAux orient hol ge he false = liftHeadAux orient hol ge.1 ge.2 he := rfl

@[simp] theorem orientedEndAux_true {G : Graph V E} (orient : G.Orientation) (hol : E → Γ)
    (ge : Γ × E) (he : ge.2 ∈ E(G)) :
    orientedEndAux orient hol ge he true = liftTailAux orient ge.1 ge.2 he := rfl

/-- Regular `Γ`-covering multigraph of `H` inside `(G, orient, hol)`. -/
def liftGraphAux (G : Graph V E) (orient : G.Orientation) (hol : E → Γ)
    (H : Graph V E) : Graph (Γ × V) (Γ × E) where
  vertexSet := {p : Γ × V | p.2 ∈ V(H)}
  edgeSet := {ge : Γ × E | ∃ heG : ge.2 ∈ E(G),
    H.IsLink ge.2 (orient.tail ⟨ge.2, heG⟩).1 (orient.head ⟨ge.2, heG⟩).1}
  IsLink ge p q := ∃ heG : ge.2 ∈ E(G),
    H.IsLink ge.2 (orient.tail ⟨ge.2, heG⟩).1 (orient.head ⟨ge.2, heG⟩).1 ∧
    ((p = liftTailAux orient ge.1 ge.2 heG ∧ q = liftHeadAux orient hol ge.1 ge.2 heG) ∨
     (p = liftHeadAux orient hol ge.1 ge.2 heG ∧ q = liftTailAux orient ge.1 ge.2 heG))
  isLink_symm _ _ := ⟨fun _ _ ⟨heG, hH, hpq⟩ ↦
    ⟨heG, hH, hpq.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩) (fun h ↦ Or.inl ⟨h.2, h.1⟩)⟩⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    obtain ⟨heG, _, hpq⟩ := h1
    obtain ⟨_, _, hrs⟩ := h2
    rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> rcases hrs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  edge_mem_iff_exists_isLink ge :=
    ⟨fun ⟨heG, hH⟩ ↦ ⟨liftTailAux orient ge.1 ge.2 heG, liftHeadAux orient hol ge.1 ge.2 heG,
        heG, hH, Or.inl ⟨rfl, rfl⟩⟩,
     fun ⟨_, _, heG, hH, _⟩ ↦ ⟨heG, hH⟩⟩
  left_mem_of_isLink _ _ _ := by
    rintro ⟨_, hH, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact hH.left_mem
    · exact hH.right_mem

@[simp] theorem vertexSet_liftGraphAux (G : Graph V E) (orient : G.Orientation) (hol : E → Γ)
    (H : Graph V E) :
    V(liftGraphAux G orient hol H) = {p : Γ × V | p.2 ∈ V(H)} := rfl

@[simp] theorem mem_vertexSet_liftGraphAux {G : Graph V E} {orient : G.Orientation}
    {hol : E → Γ} {H : Graph V E} {p : Γ × V} :
    p ∈ V(liftGraphAux G orient hol H) ↔ p.2 ∈ V(H) := Iff.rfl

omit [Group Γ] in
/-- For `H ≤ G` and `e ∈ E(H)`, the ambient orientation link lies in `H`. -/
theorem isLink_orient_of_le {G H : Graph V E} (orient : G.Orientation) (hHG : H ≤ G)
    {e : E} (heH : e ∈ E(H)) :
    H.IsLink e (orient.tail ⟨e, hHG.edgeSet_mono heH⟩).1
      (orient.head ⟨e, hHG.edgeSet_mono heH⟩).1 :=
  (hHG.isLink_iff heH).mpr (orient.isLink ⟨e, hHG.edgeSet_mono heH⟩)

/-- For `H ≤ G`, the edges of `liftGraphAux G orient hol H` are precisely `Γ × E(H)`. -/
theorem mem_edgeSet_liftGraphAux_of_le {G H : Graph V E} {orient : G.Orientation}
    {hol : E → Γ} (hHG : H ≤ G) {ge : Γ × E} :
    ge ∈ E(liftGraphAux G orient hol H) ↔ ge.2 ∈ E(H) :=
  ⟨fun ⟨_, hH⟩ ↦ hH.edge_mem,
   fun heH ↦ ⟨hHG.edgeSet_mono heH, isLink_orient_of_le orient hHG heH⟩⟩

/-- Canonical link from `liftTailAux` to `liftHeadAux` in `liftGraphAux`. -/
theorem liftGraphAux_isLink_tail_head {G H : Graph V E} (orient : G.Orientation) (hol : E → Γ)
    (hHG : H ≤ G) (γ : Γ) {e : E} (heH : e ∈ E(H)) :
    (liftGraphAux G orient hol H).IsLink (γ, e)
      (liftTailAux orient γ e (hHG.edgeSet_mono heH))
      (liftHeadAux orient hol γ e (hHG.edgeSet_mono heH)) :=
  ⟨hHG.edgeSet_mono heH, isLink_orient_of_le orient hHG heH, Or.inl ⟨rfl, rfl⟩⟩

/-- Oriented link from `orientedStartAux` to `orientedEndAux` in `liftGraphAux`. -/
theorem liftGraphAux_isLink_oriented {G H : Graph V E} (orient : G.Orientation) (hol : E → Γ)
    (hHG : H ≤ G) (ge : Γ × E) (heH : ge.2 ∈ E(H)) (rev : Bool) :
    (liftGraphAux G orient hol H).IsLink ge
      (orientedStartAux orient hol ge (hHG.edgeSet_mono heH) rev)
      (orientedEndAux orient hol ge (hHG.edgeSet_mono heH) rev) := by
  cases rev
  · exact ⟨hHG.edgeSet_mono heH, isLink_orient_of_le orient hHG heH, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨hHG.edgeSet_mono heH, isLink_orient_of_le orient hHG heH, Or.inr ⟨rfl, rfl⟩⟩

/-- Monotonicity of `liftGraphAux` with respect to subgraph inclusion. -/
theorem liftGraphAux_mono {G H₁ H₂ : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    (h : H₁ ≤ H₂) :
    liftGraphAux G orient hol H₁ ≤ liftGraphAux G orient hol H₂ where
  vertexSet_mono _ hp := h.vertexSet_mono hp
  isLink_mono _ _ _ := fun ⟨heG, hH₁, hpq⟩ ↦ ⟨heG, hH₁.mono h, hpq⟩

/-- Monotonicity of `liftGraphAux` with respect to spanning subgraphs. -/
theorem liftGraphAux_spanning_mono {G H₁ H₂ : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    (h : H₁ ≤s H₂) :
    liftGraphAux G orient hol H₁ ≤s liftGraphAux G orient hol H₂ where
  le := liftGraphAux_mono h.le
  vertexSet_eq := by ext p; simp [h.vertexSet_eq]

/-- Unique step-lifting lemma for links in `H ≤ G`. -/
theorem exists_step_liftGraphAux {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    (hHG : H ≤ G) {e : E} {u v : V} (hlink : H.IsLink e u v) (γ : Γ) :
    ∃ (δ γ' : Γ) (rev : Bool),
      orientedStartAux orient hol (δ, e) (hHG.edgeSet_mono hlink.edge_mem) rev = (γ, u) ∧
      orientedEndAux orient hol (δ, e) (hHG.edgeSet_mono hlink.edge_mem) rev = (γ', v) ∧
      (liftGraphAux G orient hol H).IsLink (δ, e) (γ, u) (γ', v) := by
  have heG : e ∈ E(G) := hHG.edgeSet_mono hlink.edge_mem
  have horient : G.IsLink e (orient.tail ⟨e, heG⟩).1 (orient.head ⟨e, heG⟩).1 :=
    orient.isLink ⟨e, heG⟩
  rcases (hlink.mono hHG).eq_and_eq_or_eq_and_eq horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨γ, γ * hol e, false, rfl, rfl, ?_⟩
    exact liftGraphAux_isLink_tail_head orient hol hHG γ hlink.edge_mem
  · refine ⟨γ * (hol e)⁻¹, γ * (hol e)⁻¹, true, ?_, rfl, ?_⟩
    · simp [orientedStartAux, liftHeadAux]
    · have h1 := liftGraphAux_isLink_oriented orient hol hHG (γ * (hol e)⁻¹, e)
        hlink.edge_mem true
      simpa [orientedStartAux, orientedEndAux, liftHeadAux, liftTailAux] using h1

/-! ### Left Deck Action and Intrinsic Component Stabilizer -/

/-- Left deck action of `γ : Γ` on multigraphs with vertex type `Γ × V` and edge type `Γ × E`. -/
def smulLiftAux (γ : Γ) (C : Graph (Γ × V) (Γ × E)) : Graph (Γ × V) (Γ × E) where
  vertexSet := {p | (γ⁻¹ * p.1, p.2) ∈ V(C)}
  edgeSet := {ge | (γ⁻¹ * ge.1, ge.2) ∈ E(C)}
  IsLink ge p q := C.IsLink (γ⁻¹ * ge.1, ge.2) (γ⁻¹ * p.1, p.2) (γ⁻¹ * q.1, q.2)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h1 h2 := by
    rcases h1.left_eq_or_eq h2 with h | h
    · exact Or.inl (Prod.ext (mul_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2)
    · exact Or.inr (Prod.ext (mul_left_cancel (Prod.mk.inj h).1) (Prod.mk.inj h).2)
  edge_mem_iff_exists_isLink ge := by
    refine ⟨fun h ↦ ?_, fun ⟨_, _, h⟩ ↦ h.edge_mem⟩
    obtain ⟨p, q, hpq⟩ := Graph.exists_isLink_of_mem_edgeSet h
    exact ⟨(γ * p.1, p.2), (γ * q.1, q.2), by simpa⟩
  left_mem_of_isLink _ _ _ h := h.left_mem

@[simp] theorem mem_vertexSet_smulLiftAux {γ : Γ} {C : Graph (Γ × V) (Γ × E)} {p : Γ × V} :
    p ∈ V(smulLiftAux γ C) ↔ (γ⁻¹ * p.1, p.2) ∈ V(C) := Iff.rfl

@[simp] theorem mem_edgeSet_smulLiftAux {γ : Γ} {C : Graph (Γ × V) (Γ × E)} {ge : Γ × E} :
    ge ∈ E(smulLiftAux γ C) ↔ (γ⁻¹ * ge.1, ge.2) ∈ E(C) := Iff.rfl

@[simp] theorem smulLiftAux_isLink {γ : Γ} {C : Graph (Γ × V) (Γ × E)} {ge : Γ × E}
    {p q : Γ × V} :
    (smulLiftAux γ C).IsLink ge p q ↔
      C.IsLink (γ⁻¹ * ge.1, ge.2) (γ⁻¹ * p.1, p.2) (γ⁻¹ * q.1, q.2) := Iff.rfl

@[simp] theorem smulLiftAux_one (C : Graph (Γ × V) (Γ × E)) : smulLiftAux (1 : Γ) C = C := by
  refine Graph.ext (by ext ⟨a, b⟩; simp) fun ⟨a, b⟩ ⟨c, d⟩ ⟨x, y⟩ ↦ by simp

theorem smulLiftAux_mul (γ₁ γ₂ : Γ) (C : Graph (Γ × V) (Γ × E)) :
    smulLiftAux (γ₁ * γ₂) C = smulLiftAux γ₁ (smulLiftAux γ₂ C) := by
  refine Graph.ext (by ext ⟨a, b⟩; simp [mul_assoc])
    fun ⟨a, b⟩ ⟨c, d⟩ ⟨x, y⟩ ↦ by simp [mul_assoc]

theorem smulLiftAux_mono (γ : Γ) {C₁ C₂ : Graph (Γ × V) (Γ × E)} (h : C₁ ≤ C₂) :
    smulLiftAux γ C₁ ≤ smulLiftAux γ C₂ where
  vertexSet_mono _ hp := h.vertexSet_mono hp
  isLink_mono _ _ _ hlink := h.isLink_mono hlink

@[simp] theorem smulLiftAux_le_iff {γ : Γ} {C₁ C₂ : Graph (Γ × V) (Γ × E)} :
    smulLiftAux γ C₁ ≤ smulLiftAux γ C₂ ↔ C₁ ≤ C₂ :=
  ⟨fun h ↦ by
    have h' := smulLiftAux_mono γ⁻¹ h
    rwa [← smulLiftAux_mul, ← smulLiftAux_mul, inv_mul_cancel, smulLiftAux_one,
      smulLiftAux_one] at h',
   smulLiftAux_mono γ⟩

/-- `liftGraphAux` is invariant under the left deck action `smulLiftAux`. -/
@[simp] theorem smulLiftAux_liftGraphAux (γ : Γ) (G : Graph V E) (orient : G.Orientation)
    (hol : E → Γ) (H : Graph V E) :
    smulLiftAux γ (liftGraphAux G orient hol H) = liftGraphAux G orient hol H := by
  refine Graph.ext (by ext p; rfl) fun ge p q ↦ ?_
  change (∃ heG : ge.2 ∈ E(G),
      H.IsLink ge.2 (orient.tail ⟨ge.2, heG⟩).1 (orient.head ⟨ge.2, heG⟩).1 ∧
      (((γ⁻¹ * p.1, p.2) = liftTailAux orient (γ⁻¹ * ge.1) ge.2 heG ∧
        (γ⁻¹ * q.1, q.2) = liftHeadAux orient hol (γ⁻¹ * ge.1) ge.2 heG) ∨
       ((γ⁻¹ * p.1, p.2) = liftHeadAux orient hol (γ⁻¹ * ge.1) ge.2 heG ∧
        (γ⁻¹ * q.1, q.2) = liftTailAux orient (γ⁻¹ * ge.1) ge.2 heG))) ↔
    (∃ heG : ge.2 ∈ E(G),
      H.IsLink ge.2 (orient.tail ⟨ge.2, heG⟩).1 (orient.head ⟨ge.2, heG⟩).1 ∧
      ((p = liftTailAux orient ge.1 ge.2 heG ∧ q = liftHeadAux orient hol ge.1 ge.2 heG) ∨
       (p = liftHeadAux orient hol ge.1 ge.2 heG ∧ q = liftTailAux orient ge.1 ge.2 heG)))
  refine exists_congr fun heG ↦ and_congr_right fun _ ↦ ?_
  have h1 : ((γ⁻¹ * p.1, p.2) = liftTailAux orient (γ⁻¹ * ge.1) ge.2 heG ↔
      p = liftTailAux orient ge.1 ge.2 heG) := by
    cases p; cases ge; simp [liftTailAux]
  have h2 : ((γ⁻¹ * q.1, q.2) = liftHeadAux orient hol (γ⁻¹ * ge.1) ge.2 heG ↔
      q = liftHeadAux orient hol ge.1 ge.2 heG) := by
    cases q; cases ge; simp [liftHeadAux, mul_assoc]
  have h3 : ((γ⁻¹ * p.1, p.2) = liftHeadAux orient hol (γ⁻¹ * ge.1) ge.2 heG ↔
      p = liftHeadAux orient hol ge.1 ge.2 heG) := by
    cases p; cases ge; simp [liftHeadAux, mul_assoc]
  have h4 : ((γ⁻¹ * q.1, q.2) = liftTailAux orient (γ⁻¹ * ge.1) ge.2 heG ↔
      q = liftTailAux orient ge.1 ge.2 heG) := by
    cases q; cases ge; simp [liftTailAux]
  rw [h1, h2, h3, h4]

/-- `smulLiftAux` preserves closed subgraphs. -/
theorem smulLiftAux_isClosedSubgraph (γ : Γ) {C L : Graph (Γ × V) (Γ × E)} (h : C ≤c L) :
    smulLiftAux γ C ≤c smulLiftAux γ L :=
  Graph.IsClosedSubgraph.mk' (smulLiftAux_mono γ h.le) fun _ _ ⟨q, hlink⟩ hp ↦
    h.closed ⟨(γ⁻¹ * q.1, q.2), hlink⟩ hp

/-- `smulLiftAux` permutes connected components of `liftGraphAux G orient hol H`. -/
theorem isConnectedComponentOf_smulLiftAux {G H : Graph V E} {orient : G.Orientation}
    {hol : E → Γ} (γ : Γ) {C : Graph (Γ × V) (Γ × E)}
    (hC : C.IsConnectedComponentOf (liftGraphAux G orient hol H)) :
    (smulLiftAux γ C).IsConnectedComponentOf (liftGraphAux G orient hol H) := by
  rw [Graph.isConnectedComponentOf_iff] at hC ⊢
  obtain ⟨hCcl, ⟨p₀, hp₀⟩, hCmin⟩ := hC
  have hcl : smulLiftAux γ C ≤c liftGraphAux G orient hol H := by
    simpa only [smulLiftAux_liftGraphAux] using smulLiftAux_isClosedSubgraph γ hCcl
  refine ⟨hcl, ⟨(γ * p₀.1, p₀.2), by simpa using hp₀⟩, fun K hKcl ⟨q₀, hq₀⟩ hK_le ↦ ?_⟩
  have hK'cl : smulLiftAux γ⁻¹ K ≤c liftGraphAux G orient hol H := by
    simpa only [smulLiftAux_liftGraphAux] using smulLiftAux_isClosedSubgraph γ⁻¹ hKcl
  have hK'le : smulLiftAux γ⁻¹ K ≤ C := by
    have h1 := smulLiftAux_mono γ⁻¹ hK_le
    rwa [← smulLiftAux_mul, inv_mul_cancel, smulLiftAux_one] at h1
  have hEq := hCmin hK'cl ⟨(γ⁻¹ * q₀.1, q₀.2), by simpa using hq₀⟩ hK'le
  have hEq' := congrArg (smulLiftAux γ) hEq
  rwa [← smulLiftAux_mul, mul_inv_cancel, smulLiftAux_one] at hEq'

/-- Intrinsic deck stabilizer in `Γ` of a subgraph `C` of the covering graph (defined on its
vertex set). -/
def compStabAux (C : Graph (Γ × V) (Γ × E)) : Subgroup Γ where
  carrier := {g : Γ | ∀ p : Γ × V, p ∈ V(C) ↔ (g * p.1, p.2) ∈ V(C)}
  one_mem' p := by simp
  mul_mem' {a b} ha hb p := by
    rw [hb p, ha (b * p.1, p.2)]
    simp [mul_assoc]
  inv_mem' {a} ha p := by
    have h1 := ha (a⁻¹ * p.1, p.2)
    simpa [mul_assoc] using h1.symm

@[simp] theorem mem_compStabAux {C : Graph (Γ × V) (Γ × E)} {g : Γ} :
    g ∈ compStabAux C ↔ ∀ p : Γ × V, p ∈ V(C) ↔ (g * p.1, p.2) ∈ V(C) := Iff.rfl

/-- For an induced subgraph `C ≤i liftGraphAux G orient hol H`, `g ∈ compStabAux C` if and only
if `smulLiftAux g C = C`. -/
theorem mem_compStabAux_iff_smulLiftAux_eq {G H : Graph V E} {orient : G.Orientation}
    {hol : E → Γ} {C : Graph (Γ × V) (Γ × E)}
    (hCi : C ≤i liftGraphAux G orient hol H) {g : Γ} :
    g ∈ compStabAux C ↔ smulLiftAux g C = C := by
  refine ⟨fun hg ↦ ?_, fun hEq p ↦ ?_⟩
  · have hV : V(smulLiftAux g C) = V(C) := by
      ext p
      rw [mem_vertexSet_smulLiftAux]
      exact (hg (g⁻¹ * p.1, p.2)).trans (by simp)
    have hsmul_i : smulLiftAux g C ≤i liftGraphAux G orient hol H := by
      refine ⟨by rw [← smulLiftAux_liftGraphAux g]; exact smulLiftAux_mono g hCi.le,
        fun ge p q hlink hp hq ↦ ?_⟩
      rw [← smulLiftAux_liftGraphAux g] at hlink
      exact hCi.isLink_of_mem_mem hlink hp hq
    have hcomp := Graph.Compatible.of_le_le hsmul_i.le hCi.le
    refine hcomp.ext hV ?_
    ext ge
    refine ⟨fun hge ↦ ?_, fun hge ↦ ?_⟩
    · obtain ⟨p, q, hpq⟩ := Graph.exists_isLink_of_mem_edgeSet hge
      exact (hCi.isLink_of_mem_mem (hpq.mono hsmul_i.le) (hV ▸ hpq.left_mem)
        (hV ▸ hpq.right_mem)).edge_mem
    · obtain ⟨p, q, hpq⟩ := Graph.exists_isLink_of_mem_edgeSet hge
      exact (hsmul_i.isLink_of_mem_mem (hpq.mono hCi.le) (hV.symm ▸ hpq.left_mem)
        (hV.symm ▸ hpq.right_mem)).edge_mem
  · have h1 : (g * p.1, p.2) ∈ V(smulLiftAux g C) ↔ (g * p.1, p.2) ∈ V(C) := by rw [hEq]
    simpa [mul_assoc] using h1

/-- Conjugation law for `compStabAux` under `smulLiftAux`. -/
theorem compStabAux_smulLiftAux (γ : Γ) (C : Graph (Γ × V) (Γ × E)) :
    compStabAux (smulLiftAux γ C) = (compStabAux C).map (MulAut.conj γ).toMonoidHom := by
  ext g
  simp only [mem_compStabAux, mem_vertexSet_smulLiftAux, Subgroup.mem_map,
    MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  refine ⟨fun hg ↦ ⟨γ⁻¹ * g * γ, fun p ↦ ?_, by group⟩,
    fun ⟨h, hh, hgh⟩ p ↦ ?_⟩
  · have h1 := hg (γ * p.1, p.2)
    simpa [mul_assoc] using h1
  · subst hgh
    have h1 := hh (γ⁻¹ * p.1, p.2)
    simpa [mul_assoc] using h1

/-- Fiber characterization of `compStabAux` on a connected component of `liftGraphAux`:
if `(γ₁, v) ∈ V(C)`, then `(γ₂, v) ∈ V(C)` iff `γ₂ * γ₁⁻¹ ∈ compStabAux C`. -/
theorem fiber_mem_compStabAux {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    {C : Graph (Γ × V) (Γ × E)} (hC : C.IsConnectedComponentOf (liftGraphAux G orient hol H))
    {γ₁ γ₂ : Γ} {v : V} (hv₁ : (γ₁, v) ∈ V(C)) :
    (γ₂, v) ∈ V(C) ↔ γ₂ * γ₁⁻¹ ∈ compStabAux C := by
  rw [mem_compStabAux_iff_smulLiftAux_eq hC.isInducedSubgraph]
  refine ⟨fun hv₂ ↦ ?_, fun hEq ↦ ?_⟩
  · refine (isConnectedComponentOf_smulLiftAux (γ₂ * γ₁⁻¹) hC).eq_of_mem_of_mem hC ?_ hv₂
    simpa [mul_assoc] using hv₁
  · rw [← hEq, mem_vertexSet_smulLiftAux]
    simpa [mul_assoc] using hv₁

/-! ### Walk Projection and Walk Lifting -/

/-- Project a link in `liftGraphAux G orient hol H` down to a link in `H`. -/
theorem projLinkAux {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    {ge : Γ × E} {p q : Γ × V} (hlink : (liftGraphAux G orient hol H).IsLink ge p q) :
    H.IsLink ge.2 p.2 q.2 := by
  obtain ⟨_, hH, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hlink
  · exact hH
  · exact hH.symm

/-- Project a walk in `liftGraphAux G orient hol H` down to a walk in `H`. -/
def projWalkAux {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ} :
    {p q : Γ × V} → (liftGraphAux G orient hol H).Walk p q → H.Walk p.2 q.2
  | _, _, .nil => .nil
  | _, _, .cons ge hlink w => .cons ge.2 (projLinkAux hlink) (projWalkAux w)

@[simp] theorem projWalkAux_nil {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    (p : Γ × V) :
    projWalkAux (.nil : (liftGraphAux G orient hol H).Walk p p) = .nil := rfl

@[simp] theorem projWalkAux_cons {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    {p q r : Γ × V} (ge : Γ × E) (hlink : (liftGraphAux G orient hol H).IsLink ge p q)
    (w : (liftGraphAux G orient hol H).Walk q r) :
    projWalkAux (.cons ge hlink w) = .cons ge.2 (projLinkAux hlink) (projWalkAux w) := rfl

@[simp] theorem support_projWalkAux {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    {p q : Γ × V} (w : (liftGraphAux G orient hol H).Walk p q) :
    (projWalkAux w).support = w.support.map Prod.snd := by
  induction w with
  | nil => simp
  | cons _ _ _ ih => simp [ih]

@[simp] theorem edges_projWalkAux {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    {p q : Γ × V} (w : (liftGraphAux G orient hol H).Walk p q) :
    (projWalkAux w).edges = w.edges.map Prod.snd := by
  induction w with
  | nil => simp
  | cons _ _ _ ih => simp [ih]

/-- Walk lifting from `H ≤ G` to `liftGraphAux G orient hol H` starting at any sheet `γ : Γ`. -/
theorem exists_liftWalkAux {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    (hHG : H ≤ G) {u v : V} (w : H.Walk u v) (γ : Γ) :
    ∃ (γ' : Γ) (wL : (liftGraphAux G orient hol H).Walk (γ, u) (γ', v)),
      projWalkAux wL = w := by
  induction w generalizing γ with
  | nil => exact ⟨γ, .nil, rfl⟩
  | cons e hlink w ih =>
    obtain ⟨δ, γ₁, _, _, _, hlinkL⟩ := exists_step_liftGraphAux hHG hlink γ
    obtain ⟨γ', wL, hwL⟩ := ih γ₁
    exact ⟨γ', .cons (δ, e) hlinkL wL, by simp [hwL]⟩

/-- Reachability lifting from `H ≤ G` to `liftGraphAux G orient hol H`. -/
theorem exists_lift_reachable {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    (hHG : H ≤ G) {u v : V} (hreach : H.Reachable u v) (γ : Γ) :
    ∃ γ' : Γ, (liftGraphAux G orient hol H).Reachable (γ, u) (γ', v) := by
  refine hreach.elim fun w ↦ ?_
  obtain ⟨γ', wL, _⟩ := exists_liftWalkAux hHG w γ
  exact ⟨γ', wL.reachable hreach.left_mem⟩

/-! ### Connected-Component Elevations and Transitivity -/

/-- Every connected subgraph `H ≤ G` admits a connected-component elevation in
`liftGraphAux G orient hol H`. -/
theorem liftCompAux_exists (G : Graph V E) (orient : G.Orientation) (hol : E → Γ)
    {H : Graph V E} (hconn : H.Connected) :
    ∃ C : Graph (Γ × V) (Γ × E), C.IsConnectedComponentOf (liftGraphAux G orient hol H) := by
  obtain ⟨u, hu⟩ := hconn.nonempty
  have huL : ((1 : Γ), u) ∈ V(liftGraphAux G orient hol H) := hu
  exact ⟨((liftGraphAux G orient hol H).connectedComponentOf (1, u) huL).1,
    ((liftGraphAux G orient hol H).connectedComponentOf (1, u) huL).2⟩

/-- Every connected-component elevation `C` of a connected subgraph `H ≤ G` projects onto `V(H)`. -/
theorem surjective_snd_liftCompAux {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    (hHG : H ≤ G) (hconn : H.Connected) {C : Graph (Γ × V) (Γ × E)}
    (hC : C.IsConnectedComponentOf (liftGraphAux G orient hol H)) {v : V} (hv : v ∈ V(H)) :
    ∃ γ : Γ, (γ, v) ∈ V(C) := by
  obtain ⟨⟨γ₀, u⟩, hp₀⟩ := hC.nonempty
  have huH : u ∈ V(H) := hC.le.vertexSet_mono hp₀
  obtain ⟨γ, hreach⟩ := exists_lift_reachable hHG (hconn.reachable huH hv) γ₀
  exact ⟨γ, hC.isClosedSubgraph.mem_vertexSet_of_reachable hp₀ hreach⟩

/-- The left deck action of `Γ` is transitive on connected components of
`liftGraphAux G orient hol H` whenever `H ≤ G` is connected. -/
theorem liftCompAux_transitive {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    (hHG : H ≤ G) (hconn : H.Connected) {C₁ C₂ : Graph (Γ × V) (Γ × E)}
    (hC₁ : C₁.IsConnectedComponentOf (liftGraphAux G orient hol H))
    (hC₂ : C₂.IsConnectedComponentOf (liftGraphAux G orient hol H)) :
    ∃ γ : Γ, smulLiftAux γ C₁ = C₂ := by
  obtain ⟨u, hu⟩ := hconn.nonempty
  obtain ⟨γ₁, h₁⟩ := surjective_snd_liftCompAux hHG hconn hC₁ hu
  obtain ⟨γ₂, h₂⟩ := surjective_snd_liftCompAux hHG hconn hC₂ hu
  refine ⟨γ₂ * γ₁⁻¹, (isConnectedComponentOf_smulLiftAux (γ₂ * γ₁⁻¹) hC₁).eq_of_mem_of_mem hC₂ ?_
    h₂⟩
  simpa [mul_assoc] using h₁

/-- Two deck translates of a connected component of `liftGraphAux` sharing a vertex are equal. -/
theorem liftCompAux_disjoint_or_eq {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    {C : Graph (Γ × V) (Γ × E)} (hC : C.IsConnectedComponentOf (liftGraphAux G orient hol H))
    (γ : Γ) (hinter : (V(smulLiftAux γ C) ∩ V(C)).Nonempty) :
    smulLiftAux γ C = C := by
  obtain ⟨p, hp1, hp2⟩ := hinter
  exact (isConnectedComponentOf_smulLiftAux γ hC).eq_of_mem_of_mem hC hp1 hp2

/-- Unique connected component of `liftGraphAux H₁` inside a connected component `C₂` of
`liftGraphAux H₂` containing a given vertex `p ∈ V(C₂)` with `p.2 ∈ V(H₁)`, together with
stabilizer inclusion. -/
theorem liftCompAux_subset_of_mem {G H₁ H₂ : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    (h12 : H₁ ≤ H₂) {C₂ : Graph (Γ × V) (Γ × E)}
    (hC₂ : C₂.IsConnectedComponentOf (liftGraphAux G orient hol H₂))
    {p : Γ × V} (hpC₂ : p ∈ V(C₂)) (hpH₁ : p.2 ∈ V(H₁)) :
    let hpL₁ : p ∈ V(liftGraphAux G orient hol H₁) := hpH₁
    let C₁ := ((liftGraphAux G orient hol H₁).connectedComponentOf p hpL₁).1
    C₁.IsConnectedComponentOf (liftGraphAux G orient hol H₁) ∧
      C₁ ≤ C₂ ∧ compStabAux C₁ ≤ compStabAux C₂ := by
  have hpL₁ : p ∈ V(liftGraphAux G orient hol H₁) := hpH₁
  let C₁ := ((liftGraphAux G orient hol H₁).connectedComponentOf p hpL₁).1
  have hC₁ : C₁.IsConnectedComponentOf (liftGraphAux G orient hol H₁) :=
    ((liftGraphAux G orient hol H₁).connectedComponentOf p hpL₁).2
  have hpC₁ : p ∈ V(C₁) :=
    Graph.mem_vertexSet_connectedComponentOf_self (G := liftGraphAux G orient hol H₁) hpL₁
  have hC₁_le_L₂ : C₁ ≤ liftGraphAux G orient hol H₂ := hC₁.le.trans (liftGraphAux_mono h12)
  have hV_sub : V(C₁) ⊆ V(C₂) := fun q hq ↦ by
    have hreach₁ : (liftGraphAux G orient hol H₁).Reachable p q :=
      (Graph.mem_vertexSet_connectedComponentOf_iff (G := liftGraphAux G orient hol H₁)
        hpL₁).mp hq
    exact hC₂.isClosedSubgraph.mem_vertexSet_of_reachable hpC₂
      (hreach₁.mono (liftGraphAux_mono h12))
  have hC₁_le_C₂ : C₁ ≤ C₂ := hC₂.isInducedSubgraph.le_of_le_subset hC₁_le_L₂ hV_sub
  refine ⟨hC₁, hC₁_le_C₂, fun g hg ↦ ?_⟩
  rw [mem_compStabAux_iff_smulLiftAux_eq hC₂.isInducedSubgraph]
  have hp_smul₁ : p ∈ V(smulLiftAux g C₁) := by
    rw [mem_vertexSet_smulLiftAux]
    exact (mem_compStabAux.mp (compStabAux C₁ |>.inv_mem hg) p).mp hpC₁
  have hp_smul : p ∈ V(smulLiftAux g C₂) :=
    (smulLiftAux_mono g hC₁_le_C₂).vertexSet_mono hp_smul₁
  exact liftCompAux_disjoint_or_eq hC₂ g ⟨p, hp_smul, hpC₂⟩

/-- Existence of a connected-component elevation of `H₁` inside any connected-component elevation
of `H₂` (`H₁ ≤ H₂ ≤ G`, `H₁` connected), with stabilizer inclusion. -/
theorem liftCompAux_subset_exists {G H₁ H₂ : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    (h12 : H₁ ≤ H₂) (h2G : H₂ ≤ G) (h2conn : H₂.Connected) (h1conn : H₁.Connected)
    {C₂ : Graph (Γ × V) (Γ × E)} (hC₂ : C₂.IsConnectedComponentOf (liftGraphAux G orient hol H₂)) :
    ∃ C₁, C₁.IsConnectedComponentOf (liftGraphAux G orient hol H₁) ∧
      C₁ ≤ C₂ ∧ compStabAux C₁ ≤ compStabAux C₂ := by
  obtain ⟨u, hu₁⟩ := h1conn.nonempty
  obtain ⟨γ, hγC₂⟩ := surjective_snd_liftCompAux h2G h2conn hC₂ (h12.vertexSet_mono hu₁)
  obtain ⟨hC₁, hle, hstab⟩ := liftCompAux_subset_of_mem h12 hC₂ hγC₂ hu₁
  exact ⟨_, hC₁, hle, hstab⟩

/-- `π₁`-surjectivity: the full covering graph `liftGraphAux G orient hol G` has stabilizer `⊤`. -/
@[simp] theorem compStabAux_liftGraph_self (G : Graph V E) (orient : G.Orientation) (hol : E → Γ) :
    compStabAux (liftGraphAux G orient hol G) = ⊤ := by
  ext g; simp

/-- When `liftGraphAux G orient hol G` is connected, its unique connected component is itself. -/
theorem eq_liftGraph_self_of_isConnectedComponentOf {G : Graph V E} {orient : G.Orientation}
    {hol : E → Γ} (hLconn : (liftGraphAux G orient hol G).Connected)
    {C : Graph (Γ × V) (Γ × E)} (hC : C.IsConnectedComponentOf (liftGraphAux G orient hol G)) :
    C = liftGraphAux G orient hol G :=
  hLconn.ext_of_isClosedSubgraph hC.isClosedSubgraph hC.nonempty

/-! ### Tree Lift Structure -/

/-- No non-loop edge of `H` can lift to two distinct links sharing the same underlying edge `e`
at the same lifted vertex `p`. -/
theorem eq_of_inc_liftGraphAux_of_not_isLoopAt {G H : Graph V E} {orient : G.Orientation}
    {hol : E → Γ} {p q₁ q₂ : Γ × V} {γ₁ γ₂ : Γ} {e : E}
    (h1 : (liftGraphAux G orient hol H).IsLink (γ₁, e) p q₁)
    (h2 : (liftGraphAux G orient hol H).IsLink (γ₂, e) p q₂)
    (hnloop : ¬ H.IsLoopAt e p.2) :
    γ₁ = γ₂ ∧ q₁ = q₂ := by
  obtain ⟨heG, hH, hp1⟩ := h1
  obtain ⟨_, _, hp2⟩ := h2
  have hneq : (orient.tail ⟨e, heG⟩).1 ≠ (orient.head ⟨e, heG⟩).1 := fun hEq ↦ by
    have hloop : H.IsLoopAt e (orient.tail ⟨e, heG⟩).1 := by
      change H.IsLink e _ _
      rwa [← hEq] at hH
    rcases hp1 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hnloop hloop
    · exact hnloop (by change H.IsLoopAt e (orient.head ⟨e, heG⟩).1; rwa [← hEq])
  rcases hp1 with ⟨hp1a, hq1⟩ | ⟨hp1a, hq1⟩ <;> rcases hp2 with ⟨hp2a, hq2⟩ | ⟨hp2a, hq2⟩
  · have hγ : γ₁ = γ₂ := (congrArg Prod.fst hp1a).symm.trans (congrArg Prod.fst hp2a)
    subst hγ; exact ⟨rfl, hq1.trans hq2.symm⟩
  · exfalso; exact hneq ((congrArg Prod.snd hp1a).symm.trans (congrArg Prod.snd hp2a))
  · exfalso; exact hneq ((congrArg Prod.snd hp2a).symm.trans (congrArg Prod.snd hp1a))
  · have hmul : γ₁ * hol e = γ₂ * hol e :=
      (congrArg Prod.fst hp1a).symm.trans (congrArg Prod.fst hp2a)
    have hγ : γ₁ = γ₂ := mul_right_cancel hmul
    subst hγ; exact ⟨rfl, hq1.trans hq2.symm⟩

/-- Every connected component `C` of `liftGraphAux G orient hol H` above a tree `H` has trivial
deck stabilizer (`compStabAux C = ⊥`), is injective on `V(C)` under `Prod.snd`, is itself a tree,
and joins any two vertices of `V(C)` by a path whose projected edge list is nodup in `E(H)`. -/
theorem tree_liftCompAux_props {G H : Graph V E} {orient : G.Orientation} {hol : E → Γ}
    (htree : H.IsTree) {C : Graph (Γ × V) (Γ × E)}
    (hC : C.IsConnectedComponentOf (liftGraphAux G orient hol H)) :
    compStabAux C = ⊥ ∧
      Set.InjOn Prod.snd V(C) ∧
      C.IsTree ∧
      ∀ p ∈ V(C), ∀ q ∈ V(C), ∃ w : C.Walk p q,
        w.IsPath ∧ (w.edges.map Prod.snd).Nodup ∧
          ∀ e ∈ w.edges.map Prod.snd, e ∈ E(H) := by
  have hproj_isPath : ∀ {p q : Γ × V}
      (w : (liftGraphAux G orient hol H).Walk p q),
      w.IsPath → (projWalkAux w).IsPath := by
    intro p q w hw
    induction w with
    | nil => simp
    | @cons p r q ge hlink w' ih =>
      obtain ⟨hw'path, hp_not_mem⟩ := (Graph.Walk.isPath_cons ge hlink w').mp hw
      have ih' : (projWalkAux w').IsPath := ih hw'path
      rw [projWalkAux_cons, htree.isForest.isPath_iff_isTrail, Graph.Walk.isTrail_cons]
      refine ⟨ih'.isTrail, fun hge_mem ↦ ?_⟩
      cases w' with
      | nil => simp at hge_mem
      | @cons _ sL _ ge' hlink' w'' =>
        simp only [projWalkAux_cons, Graph.Walk.edges_cons, List.mem_cons] at hge_mem
        rcases hge_mem with hge_eq | hge_rest
        · cases ge with | mk γ₁ e =>
          cases ge' with | mk γ₂ e' =>
          dsimp only at hge_eq; subst hge_eq
          have hnloop : ¬ H.IsLoopAt e r.2 := htree.loopless.not_isLoopAt e r.2
          obtain ⟨rfl, rfl⟩ :=
            eq_of_inc_liftGraphAux_of_not_isLoopAt hlink.symm hlink' hnloop
          exact hp_not_mem (by simp [w''.start_mem_support])
        · have hr_mem : r.2 ∈ (projWalkAux w'').support :=
            (projWalkAux w'').mem_support_of_isLink_of_mem_edges (projLinkAux hlink).symm hge_rest
          have hr_not : r.2 ∉ (projWalkAux w'').support :=
            ((Graph.Walk.isPath_cons ge'.2 (projLinkAux hlink') (projWalkAux w'')).mp ih').2
          exact hr_not hr_mem
  have hinj : Set.InjOn Prod.snd V(C) := fun p hp q hq hpq ↦ by
    obtain ⟨w, hw⟩ := (hC.connected.reachable hp hq).exists_isPath
    cases w with
    | nil => rfl
    | @cons p r q ge hlink w' =>
      exfalso
      have hproj : (projWalkAux ((Graph.Walk.cons ge hlink w').mapLe hC.le)).IsPath :=
        hproj_isPath _ (hw.mapLe hC.le)
      rw [Graph.Walk.mapLe_cons, projWalkAux_cons, Graph.Walk.isPath_cons] at hproj
      have hmem : p.2 ∈ (projWalkAux (w'.mapLe hC.le)).support := by
        rw [hpq]; exact (projWalkAux (w'.mapLe hC.le)).end_mem_support
      exact hproj.2 hmem
  have hstab : compStabAux C = ⊥ := by
    ext g
    simp only [mem_compStabAux, Subgroup.mem_bot]
    refine ⟨fun hg ↦ ?_, fun h1 ↦ by subst h1; simp⟩
    obtain ⟨p, hp⟩ := hC.nonempty
    have hgp : (g * p.1, p.2) ∈ V(C) := (hg p).mp hp
    have heq : (g * p.1, p.2) = p := hinj hgp hp rfl
    have hmul : g * p.1 = p.1 := congrArg Prod.fst heq
    exact mul_right_cancel (hmul.trans (one_mul p.1).symm)
  have hC_tree : C.IsTree := by
    refine (Graph.isTree_def C).mpr ⟨hC.connected, Graph.isForest_def.mpr fun p c hc ↦ ?_⟩
    cases c with
    | nil => exact hc.ne_nil rfl
    | @cons p r _ ge hlink w =>
      obtain ⟨hw_path, hge_not⟩ := (Graph.Walk.cons_isCycle_iff ge hlink w).mp hc
      let wL := w.mapLe hC.le
      have hproj_w : (projWalkAux wL).IsPath := hproj_isPath wL (hw_path.mapLe hC.le)
      have hlinkL : (liftGraphAux G orient hol H).IsLink ge p r := hlink.mono hC.le
      by_cases hge2 : ge.2 ∈ (projWalkAux wL).edges
      · have hstep_path : (Graph.Walk.cons ge.2 (projLinkAux hlinkL).symm .nil).IsPath := by
          rw [Graph.Walk.isPath_def, Graph.Walk.support_cons, Graph.Walk.support_nil,
            List.nodup_cons]
          exact ⟨by simp only [List.mem_singleton]; intro hEq; exact
              htree.loopless.not_isLoopAt ge.2 r.2 (hEq ▸ (projLinkAux hlinkL).symm),
            List.nodup_singleton _⟩
        have heq1 : projWalkAux wL = Graph.Walk.cons ge.2 (projLinkAux hlinkL).symm .nil :=
          htree.isForest.eq_of_isPath hproj_w hstep_path
        cases w with
        | nil => simp [wL] at heq1
        | @cons _ s _ ge' hlink' w' =>
          cases w' with
          | cons _ _ _ =>
            have hlen := congrArg Graph.Walk.length heq1
            simp [wL] at hlen
          | nil =>
            have hed := congrArg Graph.Walk.edges heq1
            simp only [wL, Graph.Walk.mapLe_cons, Graph.Walk.mapLe_nil, projWalkAux_cons,
              projWalkAux_nil, Graph.Walk.edges_cons, Graph.Walk.edges_nil,
              List.cons.injEq, and_true] at hed
            cases ge with | mk γ₁ e =>
            cases ge' with | mk γ₂ e' =>
            dsimp only at hed; subst hed
            have hnloop : ¬ H.IsLoopAt e' r.2 := htree.loopless.not_isLoopAt e' r.2
            obtain ⟨rfl, _⟩ :=
              eq_of_inc_liftGraphAux_of_not_isLoopAt hlinkL.symm (hlink'.mono hC.le) hnloop
            exact hge_not (by simp)
      · have hcycH : (Graph.Walk.cons ge.2 (projLinkAux hlinkL) (projWalkAux wL)).IsCycle :=
          (Graph.Walk.cons_isCycle_iff ge.2 (projLinkAux hlinkL) (projWalkAux wL)).mpr
            ⟨hproj_w, hge2⟩
        exact Graph.isForest_def.mp htree.isForest _ hcycH
  refine ⟨hstab, hinj, hC_tree, fun p hp q hq ↦ ?_⟩
  obtain ⟨w, hw⟩ := (hC.connected.reachable hp hq).exists_isPath
  let wL := w.mapLe hC.le
  have hproj : (projWalkAux wL).IsPath := hproj_isPath wL (hw.mapLe hC.le)
  have hnodup : (w.edges.map Prod.snd).Nodup := by
    have h1 := Graph.Walk.isTrail_def _ |>.mp hproj.isTrail
    simpa [wL] using h1
  refine ⟨w, hw, hnodup, fun e he ↦ ?_⟩
  have he' : e ∈ (projWalkAux wL).edges := by simpa [wL] using he
  exact (projWalkAux wL).edges_subset_edgeSet he'

end CoveringGraph

end TauCeti
