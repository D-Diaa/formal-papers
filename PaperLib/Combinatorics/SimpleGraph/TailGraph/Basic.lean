module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import TauCeti.Combinatorics.Graph.Serre.Basic
import Mathlib.Tactic.Ring

/-!
# Half-Edge Tail Graphs and Ribbon Tail Graphs

A *half-edge tail graph* (`PaperLib.TailGraph V H`) has vertices `V`, half-edges `H`, an incidence
map `src : H → V`, and an involution `inv : Equiv.Perm H` whose fixed points are boundary tails
(`PaperLib.TailGraph.IsTail`) and whose `2`-cycles are internal edges
(`PaperLib.TailGraph.IsInternalEdge`). Restricting to internal half-edges yields a
`TauCeti.SerreGraph` (`PaperLib.TailGraph.toInternalSerreGraph`). A *ribbon tail graph*
(`PaperLib.RibbonTailGraph V H`) equips a `PaperLib.TailGraph V H` with a cyclic rotation
`rot : Equiv.Perm H` preserving `src` whose cycles are the fibers of `src`.

## Main definitions

* `PaperLib.TailGraph`, `PaperLib.TailGraph.Edge`, `PaperLib.TailGraph.toEdge`,
  `PaperLib.TailGraph.IsTail`, `PaperLib.TailGraph.IsInternalHalfEdge`,
  `PaperLib.TailGraph.IsInternalEdge`, `PaperLib.TailGraph.toInternalSerreGraph`: half-edge graphs
  with boundary tails and internal `TauCeti.SerreGraph` bridge.
* `PaperLib.TailGraph.incidentHalfEdges`, `PaperLib.TailGraph.degree`,
  `PaperLib.TailGraph.IsTrivalent`, `PaperLib.TailGraph.IsConnected`,
  `PaperLib.TailGraph.vertexIndicator`, `PaperLib.TailGraph.coboundary`,
  `PaperLib.TailGraph.subsurfaceBoundaryEdges`, `PaperLib.TailGraph.subsurfaceInnerEdges`,
  `PaperLib.TailGraph.subsurfaceDisjointEdges`, `PaperLib.TailGraph.IsBoundingEdge`: incidence,
  connectedness, $\mathbb{Z}/2\mathbb{Z}$-coboundary, subsurface edge sets, and separating edges.
* `PaperLib.TailGraph.Aut`, `PaperLib.TailGraph.Aut.mapEdge`,
  `PaperLib.TailGraph.contractBivalent`: automorphisms and bivalent vertex smoothing.
* `PaperLib.RibbonTailGraph`, `PaperLib.RibbonTailGraph.IsTrivalentRibbon`,
  `PaperLib.RibbonTailGraph.patchCyclicOrder`, `PaperLib.RibbonTailGraph.Aut`,
  `PaperLib.RibbonTailGraph.toTailGraphAut`, `PaperLib.RibbonTailGraph.threeTailStar`,
  `PaperLib.RibbonTailGraph.oneHoledTorusRibbon`,
  `PaperLib.RibbonTailGraph.fourHoledSphereRibbon`, `PaperLib.RibbonTailGraph.dumbbellRibbon`:
  ribbon tail graphs, automorphisms, and concrete surface models.

## Main results

* `PaperLib.TailGraph.coboundary_eq_zero_of_isConnected`,
  `PaperLib.TailGraph.subsurface_edge_trichotomy`,
  `PaperLib.TailGraph.not_isBoundingEdge_of_loop`: $\mathbb{Z}/2\mathbb{Z}$-coboundary vanishing
  and subsurface edge trichotomy.
* `PaperLib.TailGraph.three_mul_card_vert_eq_card_halfEdges`,
  `PaperLib.TailGraph.card_tail_add_two_mul_card_internalEdge_eq_card_halfEdges`,
  `PaperLib.TailGraph.card_edge_eq_of_isTrivalent`,
  `PaperLib.TailGraph.degree_contractBivalent`: trivalent Euler counting and degree preservation
  under bivalent smoothing.
* `PaperLib.RibbonTailGraph.eq_or_rot_or_rot_rot`,
  `PaperLib.RibbonTailGraph.isTrivalent_of_isTrivalentRibbon`,
  `PaperLib.RibbonTailGraph.patchCyclicOrder_ne_of_ne`,
  `PaperLib.RibbonTailGraph.isBoundingEdge_dumbbellRibbon_waist`,
  `PaperLib.RibbonTailGraph.not_isBoundingEdge_dumbbellRibbon_handle`: trivalent ribbon geometry,
  orientation-signed cyclic orders, and concrete surface witnesses.

## References

* Sergei K. Lando and Alexander K. Zvonkin, *Graphs on Surfaces and Their Applications*,
  Springer (2004), doi:`10.1007/978-3-540-38361-1`.
* Joanna A. Ellis-Monaghan and Iain Moffatt, *Graphs on Surfaces*,
  Springer (2013), doi:`10.1007/978-1-4614-6971-1`.
* C. Paul Bonnington and Charles H. C. Little, *The Foundations of Topological Graph Theory*,
  Springer (1995), doi:`10.1007/978-1-4612-2540-9`.
* Sergei Chmutov, *Generalized duality for graphs on surfaces and the signed Bollobás–Riordan
  polynomial*, Journal of Combinatorial Theory, Series B **99** (2009), 617–638,
  doi:`10.1016/j.jctb.2008.09.007`.
* Walter D. van Suijlekom, *The Hopf Algebra of Feynman Graphs in Quantum Electrodynamics*,
  Letters in Mathematical Physics **77** (2006), 265–281, doi:`10.1007/s11005-006-0092-4`.
-/

public section

namespace PaperLib

/-! ### Half-edge tail graphs -/

/-- A half-edge graph with boundary tails: vertices `V`, half-edges `H`, incidence `src : H → V`,
and an involutive pairing `inv : Equiv.Perm H` whose fixed points are boundary tails and whose
`2`-cycles are internal edges. -/
@[ext]
structure TailGraph (V H : Type*) where
  /-- The vertex incident to each half-edge. -/
  src : H → V
  /-- The involutive pairing on half-edges; fixed points are boundary tails. -/
  inv : Equiv.Perm H
  /-- Pairing twice returns the original half-edge. -/
  inv_inv : ∀ h, inv (inv h) = h

namespace TailGraph

section Basic
variable {V H : Type*} (G : TailGraph V H)

attribute [simp, grind =] TailGraph.inv_inv

/-- Squaring the half-edge pairing involution yields the identity permutation. -/
theorem inv_mul_self : G.inv * G.inv = 1 := Equiv.ext G.inv_inv

/-- The inverse equivalence of `G.inv` is `G.inv` itself. -/
@[simp, grind =] theorem inv_symm_eq : G.inv.symm = G.inv :=
  Equiv.ext fun _ ↦ G.inv.injective (by simp)

@[simp, grind =] theorem inv_inv_eq : G.inv⁻¹ = G.inv := G.inv_symm_eq

theorem inv_eq_iff {h₁ h₂ : H} : G.inv h₁ = h₂ ↔ h₁ = G.inv h₂ :=
  ⟨fun h ↦ by rw [← h, G.inv_inv], fun h ↦ by rw [h, G.inv_inv]⟩

/-- The type of unoriented edges (internal edges and boundary tails) of `G`. -/
@[expose] def Edge : Type _ := Quot (fun h₁ h₂ : H ↦ G.inv h₁ = h₂)

/-- The canonical quotient projection sending a half-edge to its underlying edge. -/
@[expose] def toEdge (h : H) : G.Edge := Quot.mk _ h

theorem toEdge_def (h : H) : G.toEdge h = Quot.mk (fun h₁ h₂ : H ↦ G.inv h₁ = h₂) h := rfl

/-- Paired half-edges represent the same edge. -/
@[simp, grind =] theorem toEdge_inv (h : H) : G.toEdge (G.inv h) = G.toEdge h :=
  Quot.sound (G.inv_inv h)

/-- Every edge is represented by at least one half-edge. -/
theorem toEdge_surjective : Function.Surjective G.toEdge := Quot.mk_surjective

/-- Two half-edges map to the same edge iff they are equal or paired by `G.inv`. -/
theorem toEdge_eq_iff {h₁ h₂ : H} : G.toEdge h₁ = G.toEdge h₂ ↔ h₁ = h₂ ∨ G.inv h₁ = h₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦ h ▸ rfl) (fun h ↦ h ▸ (G.toEdge_inv h₁).symm)⟩
  have heqv : Equivalence (fun a b : H ↦ a = b ∨ G.inv a = b) :=
    { refl := fun _ ↦ Or.inl rfl
      symm := by rintro a b (rfl | rfl); exacts [Or.inl rfl, Or.inr (G.inv_inv a)]
      trans := by
        rintro a b c (rfl | rfl) (rfl | rfl)
        exacts [Or.inl rfl, Or.inr rfl, Or.inr rfl, Or.inl (G.inv_inv a).symm] }
  exact heqv.eqvGen_iff.mp ((Quot.eqvGen_exact h).mono fun _ _ hab ↦ Or.inr hab)

/-- Descends a pairing-invariant map on half-edges to the edge quotient `G.Edge`. -/
def liftEdge {β : Sort*} (f : H → β) (hf : ∀ h, f (G.inv h) = f h) : G.Edge → β :=
  Quot.lift f (fun h₁ h₂ (h : G.inv h₁ = h₂) ↦ h ▸ (hf h₁).symm)

theorem liftEdge_def {β : Sort*} (f : H → β) (hf : ∀ h, f (G.inv h) = f h) :
    G.liftEdge f hf = Quot.lift f (fun h₁ h₂ (h : G.inv h₁ = h₂) ↦ h ▸ (hf h₁).symm) := by rfl

@[simp, grind =] theorem liftEdge_toEdge {β : Sort*} (f : H → β)
    (hf : ∀ h, f (G.inv h) = f h) (h : H) : G.liftEdge f hf (G.toEdge h) = f h := by rfl

/-- Decidable equality on `G.Edge` inherited from decidable equality on `H`. -/
instance instDecidableEqEdge [DecidableEq H] : DecidableEq G.Edge :=
  fun e₁ e₂ ↦ Quot.recOnSubsingleton₂ e₁ e₂ fun h₁ h₂ ↦
    decidable_of_iff (h₁ = h₂ ∨ G.inv h₁ = h₂) G.toEdge_eq_iff.symm

/-- Finiteness of `G.Edge` when `H` is finite with decidable equality. -/
instance instFintypeEdge [Fintype H] [DecidableEq H] : Fintype G.Edge where
  elems := Finset.univ.image G.toEdge
  complete e := by
    rcases G.toEdge_surjective e with ⟨h, rfl⟩
    exact Finset.mem_image_of_mem G.toEdge (Finset.mem_univ h)

/-- A half-edge is a *boundary tail* if it is fixed by `G.inv`. -/
@[expose] def IsTail (h : H) : Prop := G.inv h = h

@[simp, grind =] theorem isTail_iff (h : H) : G.IsTail h ↔ G.inv h = h := Iff.rfl

/-- Decidability of `G.IsTail`. -/
instance instDecidablePredIsTail [DecidableEq H] : DecidablePred G.IsTail :=
  fun h ↦ inferInstanceAs (Decidable (G.inv h = h))

/-- A half-edge is *internal* if it is moved by `G.inv`. -/
@[expose] def IsInternalHalfEdge (h : H) : Prop := G.inv h ≠ h

@[simp, grind =] theorem isInternalHalfEdge_iff (h : H) :
    G.IsInternalHalfEdge h ↔ G.inv h ≠ h := Iff.rfl

@[grind =] theorem not_isTail_iff (h : H) : ¬ G.IsTail h ↔ G.IsInternalHalfEdge h := Iff.rfl

@[grind =] theorem isInternalHalfEdge_inv_iff (h : H) :
    G.IsInternalHalfEdge (G.inv h) ↔ G.IsInternalHalfEdge h := by
  simp only [IsInternalHalfEdge, G.inv_inv, ne_comm]

/-- Decidability of `G.IsInternalHalfEdge`. -/
instance instDecidablePredIsInternalHalfEdge [DecidableEq H] :
    DecidablePred G.IsInternalHalfEdge := fun h ↦ inferInstanceAs (Decidable (G.inv h ≠ h))

/-- An edge of `G` is *internal* if it is represented by an internal half-edge. -/
@[expose] def IsInternalEdge (e : G.Edge) : Prop := ∃ h, G.toEdge h = e ∧ G.inv h ≠ h

/-- The edge of a half-edge `h` is internal iff `h` is moved by `G.inv`. -/
@[simp, grind =] theorem isInternalEdge_toEdge_iff (h : H) :
    G.IsInternalEdge (G.toEdge h) ↔ G.inv h ≠ h := by
  refine ⟨?_, fun hne ↦ ⟨h, rfl, hne⟩⟩
  rintro ⟨h', heq, hne⟩
  rcases G.toEdge_eq_iff.mp heq with rfl | rfl
  · exact hne
  · simpa only [G.inv_inv, ne_comm] using hne

/-- Decidability of `G.IsInternalEdge`. -/
instance instDecidablePredIsInternalEdge [DecidableEq H] : DecidablePred G.IsInternalEdge :=
  fun e ↦ Quot.recOnSubsingleton e fun h ↦
    decidable_of_iff (G.inv h ≠ h) (G.isInternalEdge_toEdge_iff h).symm

/-- The underlying `TauCeti.SerreGraph` on the internal half-edges of `G`. -/
@[expose] def toInternalSerreGraph : TauCeti.SerreGraph where
  V := V
  E := {h : H // G.inv h ≠ h}
  src h := G.src h.1
  rev h := ⟨G.inv h.1, (G.isInternalHalfEdge_inv_iff h.1).mpr h.2⟩
  rev_rev h := Subtype.ext (G.inv_inv h.1)
  rev_ne h heq := h.2 (congrArg Subtype.val heq)

theorem toInternalSerreGraph_def :
    G.toInternalSerreGraph.src = fun h : {h : H // G.inv h ≠ h} ↦ G.src h.1 := rfl

@[simp, grind =] theorem toInternalSerreGraph_src (h : G.toInternalSerreGraph.E) :
    G.toInternalSerreGraph.src h = G.src h.1 := rfl

@[simp, grind =] theorem toInternalSerreGraph_rev_val (h : G.toInternalSerreGraph.E) :
    (G.toInternalSerreGraph.rev h).1 = G.inv h.1 := rfl

/-- The finite set of half-edges incident to a vertex `v`. -/
def incidentHalfEdges [DecidableEq V] [Fintype H] (v : V) : Finset H :=
  Finset.univ.filter (fun h ↦ G.src h = v)

theorem incidentHalfEdges_def [DecidableEq V] [Fintype H] (v : V) :
    G.incidentHalfEdges v = Finset.univ.filter (fun h ↦ G.src h = v) := by rfl

@[simp, grind =] theorem mem_incidentHalfEdges [DecidableEq V] [Fintype H] {v : V} {h : H} :
    h ∈ G.incidentHalfEdges v ↔ G.src h = v := by simp [incidentHalfEdges]

/-- The degree (valency) of `v`, counting both internal half-edges and boundary tails. -/
def degree [DecidableEq V] [Fintype H] (v : V) : ℕ := (G.incidentHalfEdges v).card

theorem degree_def [DecidableEq V] [Fintype H] (v : V) :
    G.degree v = (G.incidentHalfEdges v).card := by rfl

/-- A half-edge tail graph is *trivalent* if every vertex has degree `3`. -/
def IsTrivalent [DecidableEq V] [Fintype H] : Prop := ∀ v, G.degree v = 3

theorem isTrivalent_iff [DecidableEq V] [Fintype H] : G.IsTrivalent ↔ ∀ v, G.degree v = 3 := by rfl

/-- A half-edge tail graph is *connected* if `V` is nonempty and any two vertices are linked by a
chain of internal half-edges. -/
def IsConnected : Prop :=
  Nonempty V ∧ ∀ u v : V,
    Relation.ReflTransGen (fun a b ↦ ∃ h, G.inv h ≠ h ∧ G.src h = a ∧ G.src (G.inv h) = b) u v

theorem isConnected_iff :
    G.IsConnected ↔ Nonempty V ∧ ∀ u v : V,
      Relation.ReflTransGen
        (fun a b ↦ ∃ h, G.inv h ≠ h ∧ G.src h = a ∧ G.src (G.inv h) = b) u v := by rfl

end Basic

/-! ### $\mathbb{Z}/2\mathbb{Z}$-coboundary and subsurface edge trichotomy -/

section Coboundary
variable {V H : Type*} (G : TailGraph V H)

/-- The $\mathbb{Z}/2\mathbb{Z}$-valued indicator function of a finite vertex subset `F`. -/
def vertexIndicator [DecidableEq V] (F : Finset V) (v : V) : ZMod 2 := if v ∈ F then 1 else 0

theorem vertexIndicator_def [DecidableEq V] (F : Finset V) (v : V) :
    vertexIndicator F v = if v ∈ F then 1 else 0 := by rfl

@[simp, grind =] theorem vertexIndicator_of_mem [DecidableEq V] {F : Finset V} {v : V}
    (hv : v ∈ F) : vertexIndicator F v = 1 := by simp [vertexIndicator, hv]

@[simp, grind =] theorem vertexIndicator_of_notMem [DecidableEq V] {F : Finset V} {v : V}
    (hv : v ∉ F) : vertexIndicator F v = 0 := by simp [vertexIndicator, hv]

@[grind =] theorem vertexIndicator_empty [DecidableEq V] (v : V) :
    vertexIndicator (∅ : Finset V) v = 0 := by simp [vertexIndicator]

/-- The $\mathbb{Z}/2\mathbb{Z}$-coboundary of a vertex $0$-cochain `f : V → ZMod 2`, evaluating
to `f (G.src h)` on a tail and `f (G.src h) + f (G.src (G.inv h))` on an internal edge. -/
noncomputable def coboundary (f : V → ZMod 2) : G.Edge → ZMod 2 :=
  G.liftEdge
    (fun h ↦ by
      classical
      exact if G.inv h = h then f (G.src h) else f (G.src h) + f (G.src (G.inv h)))
    (fun h ↦ by
      classical
      by_cases ht : G.inv h = h
      · simp [ht]
      · have ht' : ¬ h = G.inv h := fun heq ↦ ht heq.symm
        simp [ht, ht', G.inv_inv, add_comm])

/-- Evaluation of `G.coboundary f` on the edge represented by a half-edge `h`. -/
theorem coboundary_toEdge [DecidableEq H] (f : V → ZMod 2) (h : H) :
    G.coboundary f (G.toEdge h) =
      if G.inv h = h then f (G.src h) else f (G.src h) + f (G.src (G.inv h)) := by
  by_cases ht : G.inv h = h <;> simp [coboundary, ht]

/-- Evaluation of `G.coboundary f` on a boundary tail. -/
theorem coboundary_toEdge_of_isTail (f : V → ZMod 2) {h : H} (ht : G.IsTail h) :
    G.coboundary f (G.toEdge h) = f (G.src h) := by
  classical
  have h1 : G.inv h = h := ht; simp [G.coboundary_toEdge, h1]

/-- Evaluation of `G.coboundary f` on an internal edge. -/
theorem coboundary_toEdge_of_isInternal (f : V → ZMod 2) {h : H} (hi : G.IsInternalHalfEdge h) :
    G.coboundary f (G.toEdge h) = f (G.src h) + f (G.src (G.inv h)) := by
  classical
  have h1 : G.inv h ≠ h := hi; simp [G.coboundary_toEdge, h1]

/-- Additivity of the $\mathbb{Z}/2\mathbb{Z}$-coboundary map. -/
@[simp, grind =] theorem coboundary_add (f g : V → ZMod 2) :
    G.coboundary (f + g) = G.coboundary f + G.coboundary g := by
  classical
  funext e; rcases G.toEdge_surjective e with ⟨h, rfl⟩
  simp only [Pi.add_apply, G.coboundary_toEdge]; split_ifs <;> ring

/-- The coboundary of the zero $0$-cochain vanishes identically. -/
@[simp, grind =] theorem coboundary_zero : G.coboundary 0 = 0 := by
  classical
  funext e; rcases G.toEdge_surjective e with ⟨h, rfl⟩; simp [G.coboundary_toEdge]

private theorem zmod2_eq_of_add_eq_zero {x y : ZMod 2} (h : x + y = 0) : x = y :=
  (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) x y h

/-- On a connected tail graph, every $0$-cochain with vanishing coboundary is constant on `V`. -/
theorem coboundary_eq_zero_of_isConnected (hconn : G.IsConnected) {f : V → ZMod 2}
    (hf : G.coboundary f = 0) (u v : V) : f u = f v := by
  induction hconn.2 u v with
  | refl => rfl
  | tail _ hstep ih =>
    rcases hstep with ⟨h, hi, hsrc, htgt⟩
    have h0 : f (G.src h) + f (G.src (G.inv h)) = 0 := by
      simpa only [G.coboundary_toEdge_of_isInternal f hi, Pi.zero_apply] using
        congrFun hf (G.toEdge h)
    exact ih.trans (zmod2_eq_of_add_eq_zero (by rwa [hsrc, htgt] at h0))

/-- On a connected tail graph admitting a boundary tail, `G.coboundary f = 0` forces `f = 0`. -/
theorem eq_zero_of_coboundary_eq_zero_of_isTail (hconn : G.IsConnected)
    (htail : ∃ h, G.IsTail h) {f : V → ZMod 2} (hf : G.coboundary f = 0) : f = 0 := by
  rcases htail with ⟨h₀, hh₀⟩
  have hval : f (G.src h₀) = 0 := by
    simpa only [G.coboundary_toEdge_of_isTail f hh₀, Pi.zero_apply] using congrFun hf (G.toEdge h₀)
  funext v; exact (G.coboundary_eq_zero_of_isConnected hconn hf v (G.src h₀)).trans hval

/-- Edges on the $\mathbb{Z}/2\mathbb{Z}$-boundary of a finite vertex set `F`. -/
def subsurfaceBoundaryEdges [DecidableEq V] (F : Finset V) : Set G.Edge :=
  {e | G.coboundary (vertexIndicator F) e = 1}

theorem subsurfaceBoundaryEdges_def [DecidableEq V] (F : Finset V) :
    G.subsurfaceBoundaryEdges F = {e | G.coboundary (vertexIndicator F) e = 1} := by rfl

@[simp, grind =] theorem mem_subsurfaceBoundaryEdges [DecidableEq V] {F : Finset V} {e : G.Edge} :
    e ∈ G.subsurfaceBoundaryEdges F ↔ G.coboundary (vertexIndicator F) e = 1 := by rfl

/-- Internal edges whose two incident half-edges both lie in `F`. -/
def subsurfaceInnerEdges (F : Finset V) : Set G.Edge :=
  {e | ∃ h, G.toEdge h = e ∧ G.IsInternalHalfEdge h ∧ G.src h ∈ F ∧ G.src (G.inv h) ∈ F}

theorem subsurfaceInnerEdges_def (F : Finset V) :
    G.subsurfaceInnerEdges F =
      {e | ∃ h, G.toEdge h = e ∧ G.IsInternalHalfEdge h ∧ G.src h ∈ F ∧ G.src (G.inv h) ∈ F} := by
  rfl

/-- Edges having no incident half-edge in `F`. -/
def subsurfaceDisjointEdges (F : Finset V) : Set G.Edge :=
  {e | ∀ h, G.toEdge h = e → G.src h ∉ F}

theorem subsurfaceDisjointEdges_def (F : Finset V) :
    G.subsurfaceDisjointEdges F = {e | ∀ h, G.toEdge h = e → G.src h ∉ F} := by rfl

theorem mem_subsurfaceInnerEdges_toEdge_iff {F : Finset V} {h : H} :
    G.toEdge h ∈ G.subsurfaceInnerEdges F ↔
      G.IsInternalHalfEdge h ∧ G.src h ∈ F ∧ G.src (G.inv h) ∈ F := by
  refine ⟨?_, fun ⟨hi, h1, h2⟩ ↦ ⟨h, rfl, hi, h1, h2⟩⟩
  rintro ⟨h', heq, hi, h1, h2⟩
  rcases G.toEdge_eq_iff.mp heq with rfl | rfl
  · exact ⟨hi, h1, h2⟩
  · exact ⟨(G.isInternalHalfEdge_inv_iff h').mpr hi, h2, by simpa only [G.inv_inv] using h1⟩

theorem mem_subsurfaceDisjointEdges_toEdge_iff {F : Finset V} {h : H} :
    G.toEdge h ∈ G.subsurfaceDisjointEdges F ↔ G.src h ∉ F ∧ G.src (G.inv h) ∉ F := by
  refine ⟨fun hd ↦ ⟨hd h rfl, hd (G.inv h) (G.toEdge_inv h)⟩, fun ⟨h1, h2⟩ h' heq ↦ ?_⟩
  rcases G.toEdge_eq_iff.mp heq with rfl | rfl
  · exact h1
  · simpa only [G.inv_inv] using h2

private theorem zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- Boundary and interior edges of `F` are disjoint. -/
theorem disjoint_subsurfaceBoundaryEdges_inner [DecidableEq V] (F : Finset V) :
    Disjoint (G.subsurfaceBoundaryEdges F) (G.subsurfaceInnerEdges F) := by
  rw [Set.disjoint_left]; rintro _ hb ⟨h, rfl, hint, h1, h2⟩
  rw [mem_subsurfaceBoundaryEdges, G.coboundary_toEdge_of_isInternal _ hint,
    vertexIndicator_of_mem h1, vertexIndicator_of_mem h2, zmod2_one_add_one] at hb
  exact zero_ne_one hb

/-- Boundary and disjoint edges of `F` are disjoint. -/
theorem disjoint_subsurfaceBoundaryEdges_disjoint [DecidableEq V] (F : Finset V) :
    Disjoint (G.subsurfaceBoundaryEdges F) (G.subsurfaceDisjointEdges F) := by
  rw [Set.disjoint_left]; intro e hb hd
  rcases G.toEdge_surjective e with ⟨h, rfl⟩
  rcases G.mem_subsurfaceDisjointEdges_toEdge_iff.mp hd with ⟨h1, h2⟩
  by_cases ht : G.IsTail h
  · rw [mem_subsurfaceBoundaryEdges, G.coboundary_toEdge_of_isTail _ ht,
      vertexIndicator_of_notMem h1] at hb; exact zero_ne_one hb
  · rw [mem_subsurfaceBoundaryEdges, G.coboundary_toEdge_of_isInternal _ ht,
      vertexIndicator_of_notMem h1, vertexIndicator_of_notMem h2, zero_add] at hb
    exact zero_ne_one hb

/-- Interior and disjoint edges of `F` are disjoint. -/
theorem disjoint_subsurfaceInnerEdges_disjoint (F : Finset V) :
    Disjoint (G.subsurfaceInnerEdges F) (G.subsurfaceDisjointEdges F) := by
  rw [Set.disjoint_left]; rintro _ ⟨h, rfl, _, h1, _⟩ hd
  exact (G.mem_subsurfaceDisjointEdges_toEdge_iff.mp hd).1 h1

/-- Exact subsurface edge trichotomy: every edge lies in the boundary, interior, or complement of
any finite vertex subset `F`. -/
theorem subsurface_edge_trichotomy [DecidableEq V] (F : Finset V) (e : G.Edge) :
    e ∈ G.subsurfaceBoundaryEdges F ∨ e ∈ G.subsurfaceInnerEdges F ∨
      e ∈ G.subsurfaceDisjointEdges F := by
  rcases G.toEdge_surjective e with ⟨h, rfl⟩
  by_cases ht : G.IsTail h
  · by_cases h1 : G.src h ∈ F
    · exact Or.inl (by rw [mem_subsurfaceBoundaryEdges, G.coboundary_toEdge_of_isTail _ ht,
        vertexIndicator_of_mem h1])
    · exact Or.inr (Or.inr (G.mem_subsurfaceDisjointEdges_toEdge_iff.mpr ⟨h1, by rwa [ht]⟩))
  · by_cases h1 : G.src h ∈ F <;> by_cases h2 : G.src (G.inv h) ∈ F
    · exact Or.inr (Or.inl (G.mem_subsurfaceInnerEdges_toEdge_iff.mpr ⟨ht, h1, h2⟩))
    · exact Or.inl (by rw [mem_subsurfaceBoundaryEdges, G.coboundary_toEdge_of_isInternal _ ht,
        vertexIndicator_of_mem h1, vertexIndicator_of_notMem h2, add_zero])
    · exact Or.inl (by rw [mem_subsurfaceBoundaryEdges, G.coboundary_toEdge_of_isInternal _ ht,
        vertexIndicator_of_notMem h1, vertexIndicator_of_mem h2, zero_add])
    · exact Or.inr (Or.inr (G.mem_subsurfaceDisjointEdges_toEdge_iff.mpr ⟨h1, h2⟩))

/-- The boundary, interior, and disjoint edge sets of `F` cover all of `G.Edge`. -/
theorem subsurface_edge_union [DecidableEq V] (F : Finset V) :
    G.subsurfaceBoundaryEdges F ∪ G.subsurfaceInnerEdges F ∪ G.subsurfaceDisjointEdges F =
      Set.univ := by
  ext e; simp only [Set.mem_union, Set.mem_univ, iff_true]
  rcases G.subsurface_edge_trichotomy F e with h | h | h
  exacts [Or.inl (Or.inl h), Or.inl (Or.inr h), Or.inr h]

/-- An edge `e` is a *bounding* (separating) edge if it is the unique boundary edge of some finite
vertex subset `F`. -/
def IsBoundingEdge [DecidableEq V] (e : G.Edge) : Prop :=
  ∃ F : Finset V, G.subsurfaceBoundaryEdges F = {e}

theorem isBoundingEdge_iff [DecidableEq V] (e : G.Edge) :
    G.IsBoundingEdge e ↔ ∃ F : Finset V, G.subsurfaceBoundaryEdges F = {e} := by rfl

/-- An internal self-loop can never be a bounding edge. -/
theorem not_isBoundingEdge_of_loop [DecidableEq V] {h : H}
    (hi : G.IsInternalHalfEdge h) (hloop : G.src (G.inv h) = G.src h) :
    ¬ G.IsBoundingEdge (G.toEdge h) := by
  rintro ⟨F, hF⟩
  have hmem : G.toEdge h ∈ G.subsurfaceBoundaryEdges F := by rw [hF]; exact Set.mem_singleton _
  rw [mem_subsurfaceBoundaryEdges, G.coboundary_toEdge_of_isInternal _ hi, hloop] at hmem
  by_cases hv : G.src h ∈ F
  · rw [vertexIndicator_of_mem hv, zmod2_one_add_one] at hmem; exact zero_ne_one hmem
  · rw [vertexIndicator_of_notMem hv, add_zero] at hmem; exact zero_ne_one hmem

end Coboundary

/-! ### Euler and trivalent counting -/

section DegreeCounting
variable {V H : Type*} [Fintype V] [Fintype H] [DecidableEq V] (G : TailGraph V H)

/-- The sum of vertex degrees equals the total number of half-edges. -/
theorem sum_degree_eq_card_halfEdges : ∑ v : V, G.degree v = Fintype.card H := by
  have h := Finset.card_eq_sum_card_fiberwise
    (f := G.src) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simpa only [degree, incidentHalfEdges, Finset.card_univ] using h.symm

/-- In a trivalent tail graph, the number of half-edges is three times the number of vertices. -/
theorem three_mul_card_vert_eq_card_halfEdges (htriv : G.IsTrivalent) :
    3 * Fintype.card V = Fintype.card H := by
  simp only [IsTrivalent] at htriv
  have hsum := G.sum_degree_eq_card_halfEdges
  have hconst : ∑ v : V, G.degree v = Fintype.card V * 3 := by simp [htriv]
  omega

end DegreeCounting

section EdgeCounting
variable {V H : Type*} [Fintype H] [DecidableEq H] (G : TailGraph V H)

/-- Boundary tails contribute one half-edge each and internal edges contribute two half-edges each,
giving `|Tails| + 2 |InternalEdges| = |H|`. -/
theorem card_tail_add_two_mul_card_internalEdge_eq_card_halfEdges :
    Fintype.card {h : H // G.IsTail h} + 2 * Fintype.card {e : G.Edge // G.IsInternalEdge e} =
      Fintype.card H := by
  have hle := Fintype.card_subtype_le (fun h : H ↦ G.IsTail h)
  have hcompl := Fintype.card_subtype_compl (fun h : H ↦ G.IsTail h)
  have hsplit : Fintype.card {h : H // G.IsTail h} +
      Fintype.card {h : H // G.IsInternalHalfEdge h} = Fintype.card H := by
    change Fintype.card {h : H // G.IsTail h} + Fintype.card {h : H // ¬ G.IsTail h} = _; omega
  let proj : {h : H // G.IsInternalHalfEdge h} → {e : G.Edge // G.IsInternalEdge e} :=
    fun h ↦ ⟨G.toEdge h.1, (G.isInternalEdge_toEdge_iff h.1).mpr h.2⟩
  have hfib : ∀ e : {e : G.Edge // G.IsInternalEdge e},
      (Finset.univ.filter fun h : {h : H // G.IsInternalHalfEdge h} ↦ proj h = e).card = 2 := by
    rintro ⟨e, h, rfl, hi⟩
    have hi' : G.IsInternalHalfEdge (G.inv h) := (G.isInternalHalfEdge_inv_iff h).mpr hi
    have hset : (Finset.univ.filter fun x : {x : H // G.IsInternalHalfEdge x} ↦
        proj x = ⟨G.toEdge h, (G.isInternalEdge_toEdge_iff h).mpr hi⟩) =
        {⟨h, hi⟩, ⟨G.inv h, hi'⟩} := by
      ext ⟨x, hx⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Subtype.ext_iff, proj, G.toEdge_eq_iff]
      exact ⟨fun h' ↦ h'.imp id fun hinv ↦ G.inv_eq_iff.mp hinv,
        fun h' ↦ h'.imp id fun heq ↦ by rw [heq, G.inv_inv]⟩
    rw [hset, Finset.card_pair]; exact fun heq ↦ hi (congrArg Subtype.val heq).symm
  have h := Finset.card_eq_sum_card_fiberwise
    (f := proj) (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  simp only [hfib, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h
  omega

/-- The total edge count equals the tail count plus the internal edge count. -/
theorem card_edge_eq_card_tail_add_card_internalEdge :
    Fintype.card G.Edge =
      Fintype.card {h : H // G.IsTail h} + Fintype.card {e : G.Edge // G.IsInternalEdge e} := by
  have hle := Fintype.card_subtype_le (fun e : G.Edge ↦ G.IsInternalEdge e)
  have hcompl := Fintype.card_subtype_compl (fun e : G.Edge ↦ G.IsInternalEdge e)
  let f : {h : H // G.IsTail h} → {e : G.Edge // ¬ G.IsInternalEdge e} :=
    fun h ↦ ⟨G.toEdge h.1, by rw [G.isInternalEdge_toEdge_iff]; exact not_not.mpr h.2⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨h₁, ht₁⟩ ⟨h₂, _⟩ heq; apply Subtype.ext
      rcases G.toEdge_eq_iff.mp (congrArg Subtype.val heq) with rfl | hinv
      · rfl
      · rw [ht₁] at hinv; exact hinv
    · rintro ⟨e, he⟩; rcases G.toEdge_surjective e with ⟨h, rfl⟩
      exact ⟨⟨h, by rwa [G.isInternalEdge_toEdge_iff, not_not] at he⟩, rfl⟩
  have htail := Fintype.card_of_bijective hbij
  omega

/-- Trivalent Euler counting formula: for `2 * g + r ≥ 3`, a trivalent tail graph with
`2 * g + r - 2` vertices and `r` tails has `3 * g + 2 * r - 3` edges and `3 * g + r - 3` internal
edges. -/
theorem card_edge_eq_of_isTrivalent [Fintype V] [DecidableEq V] {g r : ℕ} (hgr : 3 ≤ 2 * g + r)
    (htriv : G.IsTrivalent) (hV : Fintype.card V = 2 * g + r - 2)
    (hT : Fintype.card {h : H // G.IsTail h} = r) :
    Fintype.card G.Edge = 3 * g + 2 * r - 3 ∧
      Fintype.card {e : G.Edge // G.IsInternalEdge e} = 3 * g + r - 3 := by
  have h1 := G.three_mul_card_vert_eq_card_halfEdges htriv
  have h2 := G.card_tail_add_two_mul_card_internalEdge_eq_card_halfEdges
  have h3 := G.card_edge_eq_card_tail_add_card_internalEdge
  omega

end EdgeCounting

/-! ### Automorphisms of half-edge tail graphs -/

section Aut
variable {V H : Type*} (G : TailGraph V H)

/-- An automorphism of a half-edge tail graph preserving incidence `src` and pairing `inv`. -/
@[ext]
structure Aut where
  /-- The permutation on vertices. -/
  equivV : V ≃ V
  /-- The permutation on half-edges. -/
  equivH : H ≃ H
  /-- Preservation of vertex incidence. -/
  map_src : ∀ h, G.src (equivH h) = equivV (G.src h)
  /-- Preservation of the pairing involution. -/
  map_inv : ∀ h, equivH (G.inv h) = G.inv (equivH h)

namespace Aut
variable {G}

/-- Group structure on `G.Aut` under composition of permutations. -/
instance instGroup : Group G.Aut where
  one :=
    { equivV := Equiv.refl V, equivH := Equiv.refl H
      map_src := fun _ ↦ rfl, map_inv := fun _ ↦ rfl }
  mul φ ψ :=
    { equivV := ψ.equivV.trans φ.equivV, equivH := ψ.equivH.trans φ.equivH
      map_src := fun h ↦ by simp [φ.map_src, ψ.map_src]
      map_inv := fun h ↦ by simp [φ.map_inv, ψ.map_inv] }
  inv φ :=
    { equivV := φ.equivV.symm, equivH := φ.equivH.symm
      map_src := fun h ↦ φ.equivV.injective (by
        rw [Equiv.apply_symm_apply, ← φ.map_src, Equiv.apply_symm_apply])
      map_inv := fun h ↦ φ.equivH.injective (by
        rw [Equiv.apply_symm_apply, φ.map_inv, Equiv.apply_symm_apply]) }
  mul_assoc _ _ _ := by ext <;> rfl
  one_mul _ := by ext <;> rfl
  mul_one _ := by ext <;> rfl
  inv_mul_cancel φ := by ext x; exacts [φ.equivV.symm_apply_apply x, φ.equivH.symm_apply_apply x]

@[simp, grind =] theorem one_equivV : (1 : G.Aut).equivV = Equiv.refl V := rfl

@[simp, grind =] theorem one_equivH : (1 : G.Aut).equivH = Equiv.refl H := rfl

@[simp, grind =] theorem mul_equivV (φ ψ : G.Aut) : (φ * ψ).equivV = ψ.equivV.trans φ.equivV := rfl

@[simp, grind =] theorem mul_equivH (φ ψ : G.Aut) : (φ * ψ).equivH = ψ.equivH.trans φ.equivH := rfl

@[simp, grind =] theorem inv_equivV (φ : G.Aut) : φ⁻¹.equivV = φ.equivV.symm := rfl

@[simp, grind =] theorem inv_equivH (φ : G.Aut) : φ⁻¹.equivH = φ.equivH.symm := rfl

/-- Finiteness of `G.Aut` whenever `V` and `H` are finite. -/
instance instFinite [Finite V] [Finite H] : Finite G.Aut :=
  Finite.of_injective (fun φ : G.Aut ↦ (φ.equivV, φ.equivH)) fun _ _ h ↦
    Aut.ext (Prod.mk.inj h).1 (Prod.mk.inj h).2

/-- The induced permutation on `G.Edge` of a tail-graph automorphism. -/
def mapEdge (φ : G.Aut) : G.Edge ≃ G.Edge where
  toFun := G.liftEdge (fun h ↦ G.toEdge (φ.equivH h)) fun h ↦ by rw [φ.map_inv, G.toEdge_inv]
  invFun := G.liftEdge (fun h ↦ G.toEdge (φ.equivH.symm h)) fun h ↦ by
    rw [← inv_equivH φ, φ⁻¹.map_inv, G.toEdge_inv]
  left_inv e := by rcases G.toEdge_surjective e with ⟨h, rfl⟩; simp
  right_inv e := by rcases G.toEdge_surjective e with ⟨h, rfl⟩; simp

@[simp, grind =] theorem mapEdge_toEdge (φ : G.Aut) (h : H) :
    φ.mapEdge (G.toEdge h) = G.toEdge (φ.equivH h) := by rfl

@[simp, grind =] theorem mapEdge_symm_toEdge (φ : G.Aut) (h : H) :
    φ.mapEdge.symm (G.toEdge h) = G.toEdge (φ.equivH.symm h) := by rfl

@[simp, grind =] theorem mapEdge_one : (1 : G.Aut).mapEdge = Equiv.refl G.Edge := by
  ext e; rcases G.toEdge_surjective e with ⟨h, rfl⟩; rfl

@[simp, grind =] theorem mapEdge_mul (φ ψ : G.Aut) :
    (φ * ψ).mapEdge = ψ.mapEdge.trans φ.mapEdge := by
  ext e; rcases G.toEdge_surjective e with ⟨h, rfl⟩; rfl

/-- Left multiplicative action of `G.Aut` on vertices `V`. -/
@[instance_reducible] def mulActionV : MulAction G.Aut V where
  smul φ v := φ.equivV v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Left multiplicative action of `G.Aut` on half-edges `H`. -/
@[instance_reducible] def mulActionH : MulAction G.Aut H where
  smul φ h := φ.equivH h
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Left multiplicative action of `G.Aut` on edges `G.Edge`. -/
instance instMulActionEdge : MulAction G.Aut G.Edge where
  smul φ e := φ.mapEdge e
  one_smul e := by rcases G.toEdge_surjective e with ⟨h, rfl⟩; rfl
  mul_smul _ _ e := by rcases G.toEdge_surjective e with ⟨h, rfl⟩; rfl

@[simp, grind =] theorem smul_toEdge (φ : G.Aut) (h : H) :
    φ • G.toEdge h = G.toEdge (φ.equivH h) := by rfl

end Aut
end Aut

/-! ### Bivalent vertex smoothing -/

section ContractBivalent
variable {V H : Type*} (G : TailGraph V H)

/-- Half-edge pairing map obtained by splicing out two distinct non-loop half-edges `h₁, h₂`. -/
noncomputable def smoothInv (h₁ h₂ : H) (h : H) : H := by
  classical
  exact if G.inv h = h₁ then (if G.inv h₂ = h₂ then h else G.inv h₂)
    else if G.inv h = h₂ then (if G.inv h₁ = h₁ then h else G.inv h₁) else G.inv h

/-- `smoothInv` preserves the complement of `{h₁, h₂}` when `h₁` and `h₂` are not paired. -/
theorem smoothInv_ne {h₁ h₂ : H} (hnoloop : G.inv h₁ ≠ h₂) {h : H} (hh : h ≠ h₁ ∧ h ≠ h₂) :
    G.smoothInv h₁ h₂ h ≠ h₁ ∧ G.smoothInv h₁ h₂ h ≠ h₂ := by
  classical
  have hnoloop' : G.inv h₂ ≠ h₁ := fun heq ↦ hnoloop (G.inv_eq_iff.mp heq).symm
  simp only [smoothInv]; split_ifs with c1 c2 c3 c4
  exacts [hh, ⟨hnoloop', c2⟩, hh, ⟨c4, hnoloop⟩, ⟨c1, c3⟩]

/-- `smoothInv` is involutive on the complement of `{h₁, h₂}` whenever `h₁ ≠ h₂`. -/
theorem smoothInv_involutive {h₁ h₂ : H} (hne : h₁ ≠ h₂) {h : H} (hh : h ≠ h₁ ∧ h ≠ h₂) :
    G.smoothInv h₁ h₂ (G.smoothInv h₁ h₂ h) = h := by
  classical
  by_cases c1 : G.inv h = h₁
  · by_cases c2 : G.inv h₂ = h₂
    · have hs : G.smoothInv h₁ h₂ h = h := by simp [smoothInv, c1, c2]
      rw [hs, hs]
    · have hs : G.smoothInv h₁ h₂ h = G.inv h₂ := by simp [smoothInv, c1, c2]
      have heq : G.inv h₁ = h := (G.inv_eq_iff.mp c1).symm
      rw [hs]; simp [smoothInv, G.inv_inv, hne.symm, heq, hh.1]
  · by_cases c3 : G.inv h = h₂
    · by_cases c4 : G.inv h₁ = h₁
      · have hs : G.smoothInv h₁ h₂ h = h := by simp [smoothInv, c3, c4, hne.symm]
        rw [hs, hs]
      · have hs : G.smoothInv h₁ h₂ h = G.inv h₁ := by simp [smoothInv, c3, c4, hne.symm]
        have heq : G.inv h₂ = h := (G.inv_eq_iff.mp c3).symm
        rw [hs]; simp [smoothInv, G.inv_inv, heq, hh.2]
    · have hs : G.smoothInv h₁ h₂ h = G.inv h := by simp [smoothInv, c1, c3]
      rw [hs]; simp [smoothInv, G.inv_inv, hh.1, hh.2]

/-- Smooths out a bivalent vertex `v₀` with distinct non-loop incident half-edges `h₁ ≠ h₂`. -/
noncomputable def contractBivalent (v₀ : V) (h₁ h₂ : H)
    (hne : h₁ ≠ h₂) (hinc : ∀ h, G.src h = v₀ ↔ h = h₁ ∨ h = h₂) (hnoloop : G.inv h₁ ≠ h₂) :
    TailGraph {v : V // v ≠ v₀} {h : H // h ≠ h₁ ∧ h ≠ h₂} where
  src h := ⟨G.src h.1, fun hv ↦ (hinc h.1).mp hv |>.elim h.2.1 h.2.2⟩
  inv :=
    { toFun := fun h ↦ ⟨G.smoothInv h₁ h₂ h.1, G.smoothInv_ne hnoloop h.2⟩
      invFun := fun h ↦ ⟨G.smoothInv h₁ h₂ h.1, G.smoothInv_ne hnoloop h.2⟩
      left_inv := fun h ↦ Subtype.ext (G.smoothInv_involutive hne h.2)
      right_inv := fun h ↦ Subtype.ext (G.smoothInv_involutive hne h.2) }
  inv_inv h := Subtype.ext (G.smoothInv_involutive hne h.2)

@[simp, grind =] theorem contractBivalent_src_val (v₀ : V) (h₁ h₂ : H)
    (hne : h₁ ≠ h₂) (hinc : ∀ h, G.src h = v₀ ↔ h = h₁ ∨ h = h₂) (hnoloop : G.inv h₁ ≠ h₂)
    (h : {h : H // h ≠ h₁ ∧ h ≠ h₂}) :
    ((G.contractBivalent v₀ h₁ h₂ hne hinc hnoloop).src h).1 = G.src h.1 := by rfl

@[simp, grind =] theorem contractBivalent_inv_val (v₀ : V) (h₁ h₂ : H)
    (hne : h₁ ≠ h₂) (hinc : ∀ h, G.src h = v₀ ↔ h = h₁ ∨ h = h₂) (hnoloop : G.inv h₁ ≠ h₂)
    (h : {h : H // h ≠ h₁ ∧ h ≠ h₂}) :
    ((G.contractBivalent v₀ h₁ h₂ hne hinc hnoloop).inv h).1 = G.smoothInv h₁ h₂ h.1 := by rfl

/-- Smoothing a bivalent vertex `v₀` preserves the degree of every other vertex `v ≠ v₀`. -/
theorem degree_contractBivalent [DecidableEq V] [Fintype H] [DecidableEq H]
    (v₀ : V) (h₁ h₂ : H) (hne : h₁ ≠ h₂)
    (hinc : ∀ h, G.src h = v₀ ↔ h = h₁ ∨ h = h₂) (hnoloop : G.inv h₁ ≠ h₂)
    (v : {v : V // v ≠ v₀}) :
    (G.contractBivalent v₀ h₁ h₂ hne hinc hnoloop).degree v = G.degree v.1 := by
  simp only [degree]
  refine Finset.card_bij (fun h _ ↦ h.1) ?_ (fun _ _ _ _ hab ↦ Subtype.ext hab) ?_
  · intro h hh; rw [mem_incidentHalfEdges] at hh ⊢; exact congrArg Subtype.val hh
  · intro h hh
    rw [mem_incidentHalfEdges] at hh
    have hnot : h ≠ h₁ ∧ h ≠ h₂ :=
      ⟨fun heq ↦ v.2 (by rw [← hh, heq]; exact (hinc h₁).mpr (Or.inl rfl)),
       fun heq ↦ v.2 (by rw [← hh, heq]; exact (hinc h₂).mpr (Or.inr rfl))⟩
    exact ⟨⟨h, hnot⟩, by rw [mem_incidentHalfEdges]; exact Subtype.ext hh, rfl⟩

end ContractBivalent
end TailGraph

/-! ### Ribbon tail graphs -/

/-- A ribbon (fatgraph) structure on a half-edge tail graph: a cyclic rotation `rot : Equiv.Perm H`
preserving vertex incidence whose cycles are the fibers of `src`. -/
@[ext]
structure RibbonTailGraph (V H : Type*) extends TailGraph V H where
  /-- Cyclic permutation of half-edges around their incident vertices. -/
  rot : Equiv.Perm H
  /-- Rotation preserves the incident vertex of every half-edge. -/
  src_rot : ∀ h, src (rot h) = src h
  /-- Any two half-edges incident to the same vertex lie in the same cycle of `rot`. -/
  sameCycle_of_src_eq : ∀ {h₁ h₂}, src h₁ = src h₂ → ∃ k : ℤ, (rot ^ k) h₁ = h₂

namespace RibbonTailGraph

section Basic
variable {V H : Type*} (R : RibbonTailGraph V H)

attribute [simp, grind =] RibbonTailGraph.src_rot

@[simp, grind =] theorem src_rot_symm (h : H) : R.src (R.rot.symm h) = R.src h := by
  simpa only [Equiv.apply_symm_apply] using (R.src_rot (R.rot.symm h)).symm

@[simp, grind =] theorem src_zpow_rot (k : ℤ) (h : H) : R.src ((R.rot ^ k) h) = R.src h := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show (n : ℤ) + 1 = 1 + n from add_comm _ _, zpow_add, zpow_one, Equiv.Perm.mul_apply,
      R.src_rot, ih]
  | pred n ih =>
    rw [show -(n : ℤ) - 1 = (-1) + -(n : ℤ) by ring, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply,
      Equiv.Perm.inv_def, R.src_rot_symm, ih]

theorem sameCycle_iff_src_eq {h₁ h₂ : H} : R.rot.SameCycle h₁ h₂ ↔ R.src h₁ = R.src h₂ :=
  ⟨fun ⟨k, hk⟩ ↦ hk ▸ (R.src_zpow_rot k h₁).symm, R.sameCycle_of_src_eq⟩

/-- A ribbon tail graph is *trivalent* if `rot` has no fixed points and satisfies `rot³ = 1`. -/
def IsTrivalentRibbon : Prop := (∀ h, R.rot h ≠ h) ∧ (∀ h, R.rot (R.rot (R.rot h)) = h)

theorem isTrivalentRibbon_iff :
    R.IsTrivalentRibbon ↔ (∀ h, R.rot h ≠ h) ∧ (∀ h, R.rot (R.rot (R.rot h)) = h) := by rfl

private theorem zpow_three_eq_one_of_isTrivalentRibbon (ht : R.IsTrivalentRibbon) :
    R.rot ^ (3 : ℤ) = 1 := by
  ext h; simpa only [show (3 : ℤ) = 1 + 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply,
    Equiv.Perm.one_apply] using ht.2 h

/-- Around any vertex of a trivalent ribbon tail graph, every incident half-edge `h₂` is one of
the three cuffs `h₁`, `R.rot h₁`, or `R.rot (R.rot h₁)`. -/
theorem eq_or_rot_or_rot_rot (ht : R.IsTrivalentRibbon) {h₁ h₂ : H}
    (hsrc : R.src h₁ = R.src h₂) : h₂ = h₁ ∨ h₂ = R.rot h₁ ∨ h₂ = R.rot (R.rot h₁) := by
  rcases R.sameCycle_of_src_eq hsrc with ⟨k, rfl⟩
  have hred : R.rot ^ k = R.rot ^ (k % 3) := by
    conv_lhs =>
      rw [(Int.mul_ediv_add_emod k 3).symm, zpow_add, zpow_mul,
        R.zpow_three_eq_one_of_isTrivalentRibbon ht, one_zpow, one_mul]
  rw [hred]
  have hcases : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · exact Or.inl (by simp [h0])
  · exact Or.inr (Or.inl (by simp [h1]))
  · exact Or.inr (Or.inr (by
      rw [h2, show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]))

/-- In a trivalent ribbon tail graph, the half-edges incident to `R.src h` are precisely
`{h, R.rot h, R.rot (R.rot h)}`. -/
theorem incidentHalfEdges_eq_of_isTrivalentRibbon [DecidableEq V] [Fintype H] [DecidableEq H]
    (ht : R.IsTrivalentRibbon) (h : H) :
    R.toTailGraph.incidentHalfEdges (R.src h) = {h, R.rot h, R.rot (R.rot h)} := by
  ext h'
  simp only [TailGraph.mem_incidentHalfEdges, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨fun hsrc ↦ R.eq_or_rot_or_rot_rot ht hsrc.symm, ?_⟩
  rintro (rfl | rfl | rfl); exacts [rfl, R.src_rot h, by rw [R.src_rot, R.src_rot]]

/-- Every trivalent ribbon tail graph with surjective `src` is a trivalent tail graph. -/
theorem isTrivalent_of_isTrivalentRibbon [DecidableEq V] [Fintype H]
    (ht : R.IsTrivalentRibbon) (hsurj : Function.Surjective R.src) :
    R.toTailGraph.IsTrivalent := by
  classical
  intro v; rcases hsurj v with ⟨h, rfl⟩
  rw [TailGraph.degree_def, R.incidentHalfEdges_eq_of_isTrivalentRibbon ht h]
  have hne1 : h ≠ R.rot h := (ht.1 h).symm
  have hne2 : h ≠ R.rot (R.rot h) := fun heq ↦ ht.1 h (by simpa [ht.2 h] using congrArg R.rot heq)
  have hne3 : R.rot h ≠ R.rot (R.rot h) := (ht.1 (R.rot h)).symm
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hne3]
  · simp [hne1, hne2]

/-- Orientation-signed cyclic order around vertices: `R.rot` at `0`, `R.rot.symm` at `1`. -/
def patchCyclicOrder (s : ZMod 2) : Equiv.Perm H := if s = 0 then R.rot else R.rot.symm

theorem patchCyclicOrder_def (s : ZMod 2) :
    R.patchCyclicOrder s = if s = 0 then R.rot else R.rot.symm := by rfl

@[simp, grind =] theorem patchCyclicOrder_zero : R.patchCyclicOrder 0 = R.rot := by
  simp [patchCyclicOrder]

@[simp, grind =] theorem patchCyclicOrder_one : R.patchCyclicOrder 1 = R.rot.symm := by
  simp [patchCyclicOrder]

/-- On a trivalent ribbon tail graph, distinct orientation signs disagree at every half-edge `h`. -/
theorem patchCyclicOrder_apply_ne_of_ne (ht : R.IsTrivalentRibbon) (h : H)
    {s₁ s₂ : ZMod 2} (hne : s₁ ≠ s₂) : R.patchCyclicOrder s₁ h ≠ R.patchCyclicOrder s₂ h := by
  have hrot : R.rot h ≠ R.rot.symm h := fun heq ↦ by
    have h1 := congrArg R.rot heq; rw [Equiv.apply_symm_apply] at h1
    have h2 := congrArg R.rot h1; rw [ht.2 h] at h2; exact ht.1 h h2.symm
  have hs : ∀ s : ZMod 2, s = 0 ∨ s = 1 := by decide
  rcases hs s₁ with rfl | rfl <;> rcases hs s₂ with rfl | rfl
  · exact absurd rfl hne
  · simpa only [patchCyclicOrder_zero, patchCyclicOrder_one] using hrot
  · simpa only [patchCyclicOrder_zero, patchCyclicOrder_one] using hrot.symm
  · exact absurd rfl hne

/-- On a trivalent ribbon tail graph with nonempty half-edges, distinct signs yield distinct
cyclic-order permutations. -/
theorem patchCyclicOrder_ne_of_ne [Nonempty H] (ht : R.IsTrivalentRibbon)
    {s₁ s₂ : ZMod 2} (hne : s₁ ≠ s₂) : R.patchCyclicOrder s₁ ≠ R.patchCyclicOrder s₂ := by
  obtain ⟨h⟩ := ‹Nonempty H›
  exact fun heq ↦
    R.patchCyclicOrder_apply_ne_of_ne ht h hne (congrFun (congrArg DFunLike.coe heq) h)

end Basic

/-! ### Automorphisms of ribbon tail graphs -/

section Aut
variable {V H : Type*} (R : RibbonTailGraph V H)

/-- An automorphism of a ribbon tail graph preserving `src`, `inv`, and `rot`. -/
@[ext]
structure Aut extends R.toTailGraph.Aut where
  /-- Preservation of the cyclic rotation `R.rot`. -/
  map_rot : ∀ h, equivH (R.rot h) = R.rot (equivH h)

namespace Aut
variable {R}

/-- Group structure on `R.Aut` inherited from `R.toTailGraph.Aut`. -/
instance instGroup : Group R.Aut where
  one := { toAut := 1, map_rot := fun _ ↦ rfl }
  mul φ ψ := { toAut := φ.toAut * ψ.toAut, map_rot := fun h ↦ by simp [φ.map_rot, ψ.map_rot] }
  inv φ :=
    { toAut := φ.toAut⁻¹
      map_rot := fun h ↦ φ.equivH.injective (by
        change φ.equivH (φ.equivH.symm (R.rot h)) = φ.equivH (R.rot (φ.equivH.symm h))
        rw [Equiv.apply_symm_apply, φ.map_rot, Equiv.apply_symm_apply]) }
  mul_assoc _ _ _ := by ext <;> rfl
  one_mul _ := by ext <;> rfl
  mul_one _ := by ext <;> rfl
  inv_mul_cancel φ := by ext x; exacts [φ.equivV.symm_apply_apply x, φ.equivH.symm_apply_apply x]

@[simp, grind =] theorem one_toAut : (1 : R.Aut).toAut = 1 := rfl

@[simp, grind =] theorem mul_toAut (φ ψ : R.Aut) : (φ * ψ).toAut = φ.toAut * ψ.toAut := rfl

@[simp, grind =] theorem inv_toAut (φ : R.Aut) : φ⁻¹.toAut = φ.toAut⁻¹ := rfl

end Aut

/-- Forgetful homomorphism from ribbon automorphisms to underlying tail-graph automorphisms. -/
def toTailGraphAut : R.Aut →* R.toTailGraph.Aut where
  toFun φ := φ.toAut
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =] theorem toTailGraphAut_apply (φ : R.Aut) : R.toTailGraphAut φ = φ.toAut := by rfl

/-- The forgetful homomorphism `R.toTailGraphAut` is injective. -/
theorem toTailGraphAut_injective : Function.Injective R.toTailGraphAut := fun _ _ h ↦
  Aut.ext (congrArg TailGraph.Aut.equivV h) (congrArg TailGraph.Aut.equivH h)

/-- Finiteness of `R.Aut` whenever `V` and `H` are finite. -/
instance Aut.instFinite [Finite V] [Finite H] : Finite R.Aut :=
  Finite.of_injective R.toTailGraphAut R.toTailGraphAut_injective

end Aut

/-! ### Concrete surface witnesses and non-vacuity examples -/

section Witnesses

/-- Shared cyclic rotation `(0 1 2)(3 4 5)` on `Fin 6` for two-vertex trivalent models. -/
@[expose] def fin6PairRot : Equiv.Perm (Fin 6) :=
  (Equiv.swap (0 : Fin 6) 1 * Equiv.swap 1 2) * (Equiv.swap 3 4 * Equiv.swap 4 5)

/-- Half-edges in the same `Fin 2`-fiber lie in the same cycle of `fin6PairRot`. -/
theorem fin6PairRot_sameCycle {h₁ h₂ : Fin 6}
    (hsrc : (if h₁.1 < 3 then (0 : Fin 2) else 1) = if h₂.1 < 3 then 0 else 1) :
    ∃ k : ℤ, (fin6PairRot ^ k) h₁ = h₂ := by
  have hrot : ∀ a b : Fin 6, (if a.1 < 3 then (0 : Fin 2) else 1) =
      (if b.1 < 3 then 0 else 1) →
      b = a ∨ b = fin6PairRot a ∨ b = fin6PairRot (fin6PairRot a) := by decide
  rcases hrot h₁ h₂ hsrc with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  · exact ⟨2, by rw [show (2 : ℤ) = 1 + 1 from rfl, zpow_add, zpow_one, Equiv.Perm.mul_apply]⟩

/-- Three-tail star graph modeling a pair of pants $\Sigma_{0,3}$: `1` vertex, `3` tails. -/
@[expose] def threeTailStar : RibbonTailGraph (Fin 1) (Fin 3) where
  src _ := 0
  inv := Equiv.refl (Fin 3)
  inv_inv _ := rfl
  rot := Equiv.addRight (1 : Fin 3)
  src_rot _ := rfl
  sameCycle_of_src_eq {h₁ h₂} _ := by
    refine ⟨((h₂ - h₁ : Fin 3) : ℤ), ?_⟩; fin_cases h₁ <;> fin_cases h₂ <;> decide

/-- One-holed torus ribbon tail graph ($\Sigma_{1,1}$): `1` vertex, loop `(0,1)`, tail `2`. -/
@[expose] def oneHoledTorusRibbon : RibbonTailGraph (Fin 1) (Fin 3) where
  src _ := 0
  inv := Equiv.swap (0 : Fin 3) 1
  inv_inv h := Equiv.swap_apply_self 0 1 h
  rot := Equiv.addRight (1 : Fin 3)
  src_rot _ := rfl
  sameCycle_of_src_eq {h₁ h₂} _ := by
    refine ⟨((h₂ - h₁ : Fin 3) : ℤ), ?_⟩; fin_cases h₁ <;> fin_cases h₂ <;> decide

/-- Four-holed sphere ribbon tail graph modeling $\Sigma_{0,4}$: `2` vertices, edge `(2,3)`,
`4` tails `0, 1, 4, 5`. -/
@[expose] def fourHoledSphereRibbon : RibbonTailGraph (Fin 2) (Fin 6) where
  src h := if h.1 < 3 then 0 else 1
  inv := Equiv.swap (2 : Fin 6) 3
  inv_inv h := Equiv.swap_apply_self 2 3 h
  rot := fin6PairRot
  src_rot := by decide
  sameCycle_of_src_eq := fin6PairRot_sameCycle

/-- Genus-$2$ dumbbell ribbon tail graph modeling $\Sigma_{2,0}$: `2` vertices joined by waist
`(2,3)` with handle loops `(0,1)` and `(4,5)`. -/
@[expose] def dumbbellRibbon : RibbonTailGraph (Fin 2) (Fin 6) where
  src h := if h.1 < 3 then 0 else 1
  inv := Equiv.swap (0 : Fin 6) 1 * Equiv.swap 2 3 * Equiv.swap 4 5
  inv_inv := by decide
  rot := fin6PairRot
  src_rot := by decide
  sameCycle_of_src_eq := fin6PairRot_sameCycle

/-- `threeTailStar` is a trivalent ribbon tail graph. -/
theorem isTrivalentRibbon_threeTailStar : threeTailStar.IsTrivalentRibbon := by
  constructor <;> decide

/-- `oneHoledTorusRibbon` is a trivalent ribbon tail graph. -/
theorem isTrivalentRibbon_oneHoledTorusRibbon : oneHoledTorusRibbon.IsTrivalentRibbon := by
  constructor <;> decide

/-- `fourHoledSphereRibbon` is a trivalent ribbon tail graph. -/
theorem isTrivalentRibbon_fourHoledSphereRibbon : fourHoledSphereRibbon.IsTrivalentRibbon := by
  constructor <;> decide

/-- `dumbbellRibbon` is a trivalent ribbon tail graph. -/
theorem isTrivalentRibbon_dumbbellRibbon : dumbbellRibbon.IsTrivalentRibbon := by
  constructor <;> decide

private theorem isConnected_fin2_of_edge {G : TailGraph (Fin 2) (Fin 6)}
    (h2 : G.inv 2 ≠ 2 ∧ G.src 2 = 0 ∧ G.src (G.inv 2) = 1)
    (h3 : G.inv 3 ≠ 3 ∧ G.src 3 = 1 ∧ G.src (G.inv 3) = 0) : G.IsConnected := by
  refine ⟨⟨0⟩, fun u v ↦ ?_⟩; fin_cases u <;> fin_cases v
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨2, h2⟩
  · exact Relation.ReflTransGen.single ⟨3, h3⟩
  · exact Relation.ReflTransGen.refl

/-- `fourHoledSphereRibbon` is connected on the nontrivial vertex type `Fin 2`. -/
theorem isConnected_fourHoledSphereRibbon : fourHoledSphereRibbon.toTailGraph.IsConnected :=
  isConnected_fin2_of_edge ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩

/-- `dumbbellRibbon` is connected on the nontrivial vertex type `Fin 2`. -/
theorem isConnected_dumbbellRibbon : dumbbellRibbon.toTailGraph.IsConnected :=
  isConnected_fin2_of_edge ⟨by decide, by decide, by decide⟩ ⟨by decide, by decide, by decide⟩

/-- Positive bounding-edge witness on `dumbbellRibbon`: the separating waist `toEdge 2` is the
unique boundary edge of `F = {0}`. -/
theorem isBoundingEdge_dumbbellRibbon_waist :
    dumbbellRibbon.toTailGraph.IsBoundingEdge (dumbbellRibbon.toTailGraph.toEdge 2) := by
  refine ⟨{0}, ?_⟩; ext e; rcases dumbbellRibbon.toTailGraph.toEdge_surjective e with ⟨h, rfl⟩
  simp only [TailGraph.mem_subsurfaceBoundaryEdges, Set.mem_singleton_iff,
    dumbbellRibbon.toTailGraph.coboundary_toEdge, dumbbellRibbon.toTailGraph.toEdge_eq_iff]
  fin_cases h <;> decide

/-- Negative bounding-edge witness on `dumbbellRibbon`: the handle loop `toEdge 0` is not a
bounding edge. -/
theorem not_isBoundingEdge_dumbbellRibbon_handle :
    ¬ dumbbellRibbon.toTailGraph.IsBoundingEdge (dumbbellRibbon.toTailGraph.toEdge 0) :=
  dumbbellRibbon.toTailGraph.not_isBoundingEdge_of_loop (h := 0) (by decide) (by decide)

/-- Non-connected, non-trivalent witness on `Fin 2`: two isolated vertices with one tail each. -/
@[expose] def twoIsolatedTails : TailGraph (Fin 2) (Fin 2) where
  src := id
  inv := Equiv.refl (Fin 2)
  inv_inv _ := rfl

/-- `twoIsolatedTails` is not connected. -/
theorem not_isConnected_twoIsolatedTails : ¬ twoIsolatedTails.IsConnected := by
  rintro ⟨_, hconn⟩
  have hstep : ∀ u v : Fin 2, Relation.ReflTransGen
      (fun a b ↦ ∃ h, twoIsolatedTails.inv h ≠ h ∧
        twoIsolatedTails.src h = a ∧ twoIsolatedTails.src (twoIsolatedTails.inv h) = b) u v →
      u = v := fun _ _ huv ↦ by
    induction huv with
    | refl => rfl
    | tail _ h _ => rcases h with ⟨_, hi, _⟩; exact absurd rfl hi
  exact absurd (hstep 0 1 (hconn 0 1)) (by decide)

/-- `twoIsolatedTails` is not trivalent. -/
theorem not_isTrivalent_twoIsolatedTails : ¬ twoIsolatedTails.IsTrivalent := by
  intro htriv
  have h0 : twoIsolatedTails.degree 0 = 3 := htriv 0
  have h1 : twoIsolatedTails.degree 0 = 1 := by decide
  omega

end Witnesses
end RibbonTailGraph

end PaperLib
