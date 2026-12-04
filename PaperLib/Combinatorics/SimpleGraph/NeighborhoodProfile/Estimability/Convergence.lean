module

public import PaperLib.Combinatorics.SimpleGraph.NeighborhoodProfile.RootedBall
public import PaperLib.Combinatorics.LocalGraphTopology.Completeness
public import Mathlib.MeasureTheory.Measure.DiracProba

/-!
# Benjamini–Schramm Convergence and Connected-Component Limit Distributions

Zero-radius neighborhood distributions, graph parameters, uniform boundedness, Benjamini–Schramm
(local-weak) convergence of bounded-degree finite graph sequences, the connected-component bridge
`RootedGraphClass.toCountable` into `LocallyFiniteRootedClass`, and distributional /
deterministic Benjamini–Schramm limit measures `BSConvergesTo` and `BSConvergesToDet`.

## Main declarations

- `PaperLib.SimpleGraph.rootFiniteBallClass`,
  `PaperLib.SimpleGraph.RootedGraph.isIso_of_subsingleton`,
  `PaperLib.SimpleGraph.FiniteGraph.rootedBallClass_eq_rootFiniteBallClass_of_subsingleton`,
  `PaperLib.SimpleGraph.FiniteGraph.rootedBallClass_zero`,
  `PaperLib.SimpleGraph.FiniteGraph.neighborhoodDist_zero_eq_one`,
  `PaperLib.SimpleGraph.FiniteGraph.neighborhoodDist_zero_eq_zero`,
  `PaperLib.SimpleGraph.FiniteGraph.neighborhoodDist_zero_eq_ite`.
- `PaperLib.SimpleGraph.FiniteGraph.IsGraphParameter`,
  `PaperLib.SimpleGraph.FiniteGraph.IsBoundedOn`,
  `PaperLib.SimpleGraph.FiniteGraph.IsBSConvergent`,
  `PaperLib.SimpleGraph.FiniteGraph.isBSConvergent_iff_pos_radius`.
- `PaperLib.SimpleGraph.instMeasurableSpaceLocallyFiniteRootedClass`,
  `PaperLib.SimpleGraph.instBorelSpaceLocallyFiniteRootedClass`,
  `PaperLib.SimpleGraph.RootedGraph.connected_reachComponent`,
  `PaperLib.SimpleGraph.RootedGraph.toCountableGraph`,
  `PaperLib.SimpleGraph.RootedGraph.toCountable`,
  `PaperLib.SimpleGraph.RootedGraphClass.toCountable`,
  `PaperLib.SimpleGraph.FiniteGraph.BSConvergesTo`,
  `PaperLib.SimpleGraph.FiniteGraph.BSConvergesTo.isBSConvergent`,
  `PaperLib.SimpleGraph.FiniteGraph.BSConvergesToDet`,
  `PaperLib.SimpleGraph.FiniteGraph.BSConvergesToDet.isBSConvergent`,
  `PaperLib.SimpleGraph.FiniteGraph.bsConvergesToDet_iff`,
  `PaperLib.SimpleGraph.FiniteGraph.bsConvergesToDet_iff_tendsto_one`.
-/

public section

namespace PaperLib.SimpleGraph
open _root_.SimpleGraph

/-! ### Zero-Radius Rooted Balls and Graph-Sequence Convergence -/

/-- The unique rooted isomorphism class of the one-vertex finite simple graph. -/
@[expose] noncomputable def rootFiniteBallClass : RootedGraphClass :=
  RootedGraphClass.mk ⟨⟨Unit, ⊥⟩, ()⟩

theorem rootFiniteBallClass_def :
    rootFiniteBallClass = RootedGraphClass.mk ⟨⟨Unit, ⊥⟩, ()⟩ := rfl

private def subsingletonRootedIso (H₁ H₂ : RootedGraph)
    [Subsingleton H₁.base.V] [Subsingleton H₂.base.V] : RootedIso H₁ H₂ where
  toIso :=
    { toEquiv := ⟨fun _ ↦ H₂.root, fun _ ↦ H₁.root,
        fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
      map_rel_iff' := by intro a b; simp [Subsingleton.elim a b] }
  map_root' := rfl

/-- Any two rooted finite graphs with subsingleton vertex types are rooted-isomorphic. -/
theorem RootedGraph.isIso_of_subsingleton (H₁ H₂ : RootedGraph)
    [Subsingleton H₁.base.V] [Subsingleton H₂.base.V] : H₁.IsIso H₂ :=
  RootedGraph.isIso_iff.mpr ⟨subsingletonRootedIso H₁ H₂⟩

private instance instSubsingleton_rootedBall_zero (G : FiniteGraph) (x : G.V) :
    Subsingleton (G.rootedBall 0 x).base.V := by
  refine ⟨fun u v ↦ Subtype.ext ?_⟩
  have hu : u.1 = x := by simpa [mem_closedBallFinset] using u.2
  have hv : v.1 = x := by simpa [mem_closedBallFinset] using v.2
  exact hu.trans hv.symm

namespace FiniteGraph

/-- Any rooted ball whose underlying vertex type is a subsingleton has class
`rootFiniteBallClass`. -/
theorem rootedBallClass_eq_rootFiniteBallClass_of_subsingleton (G : FiniteGraph) (r : ℕ)
    (x : G.V) [Subsingleton (G.rootedBall r x).base.V] :
    G.rootedBallClass r x = rootFiniteBallClass := by
  rw [rootedBallClass_def, rootFiniteBallClass_def, RootedGraphClass.mk_eq_iff]
  have _ : Subsingleton (⟨Unit, ⊥⟩ : FiniteGraph).V := inferInstanceAs (Subsingleton Unit)
  exact RootedGraph.isIso_of_subsingleton _ _

/-- Every rooted closed `0`-ball class equals `rootFiniteBallClass`. -/
@[simp, grind =] theorem rootedBallClass_zero (G : FiniteGraph) (x : G.V) :
    G.rootedBallClass 0 x = rootFiniteBallClass :=
  G.rootedBallClass_eq_rootFiniteBallClass_of_subsingleton 0 x

/-- For any nonempty finite graph `G`, `G.neighborhoodDist 0 rootFiniteBallClass = 1`. -/
@[simp] theorem neighborhoodDist_zero_eq_one (G : FiniteGraph) [Nonempty G.V] :
    G.neighborhoodDist 0 rootFiniteBallClass = 1 := by
  classical
  rw [neighborhoodDist_def]
  have hfilt :
      (Finset.univ.filter fun x : G.V ↦ G.rootedBallClass 0 x = rootFiniteBallClass) =
        Finset.univ := by ext x; simp
  rw [hfilt, Finset.card_univ, ← card_def]
  exact div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- For any finite graph `G` and `H ≠ rootFiniteBallClass`, `G.neighborhoodDist 0 H = 0`. -/
theorem neighborhoodDist_zero_eq_zero (G : FiniteGraph) {H : RootedGraphClass}
    (hH : H ≠ rootFiniteBallClass) : G.neighborhoodDist 0 H = 0 :=
  G.neighborhoodDist_eq_zero_of_forall_ne 0 fun x ↦ by
    rw [G.rootedBallClass_zero x]; exact Ne.symm hH

/-- Explicit indicator formula for `G.neighborhoodDist 0 H` on any nonempty `G : FiniteGraph`. -/
theorem neighborhoodDist_zero_eq_ite (G : FiniteGraph) [Nonempty G.V] (H : RootedGraphClass)
    [Decidable (H = rootFiniteBallClass)] :
    G.neighborhoodDist 0 H = if H = rootFiniteBallClass then 1 else 0 := by
  split_ifs with hH
  · exact hH ▸ G.neighborhoodDist_zero_eq_one
  · exact G.neighborhoodDist_zero_eq_zero hH

/-- Explicit indicator formula for `G.neighborhoodDist 0 H` relative to an arbitrary vertex. -/
theorem neighborhoodDist_zero_eq_ite_arbitrary (G : FiniteGraph) [Nonempty G.V]
    (H : RootedGraphClass)
    [Decidable (H = G.rootedBallClass 0 (Classical.arbitrary G.V))] :
    G.neighborhoodDist 0 H =
      if H = G.rootedBallClass 0 (Classical.arbitrary G.V) then 1 else 0 := by
  split_ifs with h
  · rw [h, G.rootedBallClass_zero, neighborhoodDist_zero_eq_one]
  · refine G.neighborhoodDist_zero_eq_zero ?_
    rwa [← G.rootedBallClass_zero (Classical.arbitrary G.V)]

/-- A real-valued function `f : FiniteGraph → ℝ` is a *graph parameter* if it is invariant under
finite graph isomorphism. -/
@[expose] def IsGraphParameter (f : FiniteGraph → ℝ) : Prop :=
  ∀ G₁ G₂ : FiniteGraph, G₁.IsIso G₂ → f G₁ = f G₂

theorem isGraphParameter_def (f : FiniteGraph → ℝ) :
    IsGraphParameter f = (∀ G₁ G₂ : FiniteGraph, G₁.IsIso G₂ → f G₁ = f G₂) := rfl

@[grind =] theorem isGraphParameter_iff {f : FiniteGraph → ℝ} :
    IsGraphParameter f ↔ ∀ G₁ G₂ : FiniteGraph, G₁.IsIso G₂ → f G₁ = f G₂ := Iff.rfl

/-- Isomorphic finite graphs have equal values under any `IsGraphParameter`. -/
theorem IsGraphParameter.eq_of_isIso {f : FiniteGraph → ℝ} (hf : IsGraphParameter f)
    {G₁ G₂ : FiniteGraph} (h : G₁.IsIso G₂) : f G₁ = f G₂ := hf G₁ G₂ h

/-- A real-valued function `f : FiniteGraph → ℝ` is uniformly bounded on `ℱ` if there exists
`B : ℝ` such that `|f G| ≤ B` for every `G ∈ ℱ`. -/
@[expose] def IsBoundedOn (ℱ : Set FiniteGraph) (f : FiniteGraph → ℝ) : Prop :=
  ∃ B : ℝ, ∀ G ∈ ℱ, |f G| ≤ B

theorem isBoundedOn_def (ℱ : Set FiniteGraph) (f : FiniteGraph → ℝ) :
    IsBoundedOn ℱ f = ∃ B : ℝ, ∀ G ∈ ℱ, |f G| ≤ B := rfl

@[grind =] theorem isBoundedOn_iff {ℱ : Set FiniteGraph} {f : FiniteGraph → ℝ} :
    IsBoundedOn ℱ f ↔ ∃ B : ℝ, ∀ G ∈ ℱ, |f G| ≤ B := Iff.rfl

/-- Uniform boundedness is downward closed under inclusion of graph families. -/
theorem IsBoundedOn.mono {ℱ₁ ℱ₂ : Set FiniteGraph} {f : FiniteGraph → ℝ}
    (hf : IsBoundedOn ℱ₂ f) (h : ℱ₁ ⊆ ℱ₂) : IsBoundedOn ℱ₁ f :=
  let ⟨B, hB⟩ := hf; ⟨B, fun G hG ↦ hB G (h hG)⟩

/-- A sequence `G : ℕ → FiniteGraph` is *Benjamini–Schramm convergent* if it has uniformly
bounded vertex degree and for every radius `r` and every rooted class `H`, the empirical
neighborhood distribution `(G n).neighborhoodDist r H` converges in `ℝ`. -/
@[expose] def IsBSConvergent (G : ℕ → FiniteGraph) : Prop :=
  (∃ Δ : ℕ, ∀ n : ℕ, (G n).IsBoundedDegree Δ) ∧
    ∀ (r : ℕ) (H : RootedGraphClass),
      ∃ p : ℝ, Filter.Tendsto (fun n ↦ (G n).neighborhoodDist r H) Filter.atTop (nhds p)

theorem isBSConvergent_def (G : ℕ → FiniteGraph) :
    IsBSConvergent G =
      ((∃ Δ : ℕ, ∀ n : ℕ, (G n).IsBoundedDegree Δ) ∧
        ∀ (r : ℕ) (H : RootedGraphClass),
          ∃ p : ℝ, Filter.Tendsto (fun n ↦ (G n).neighborhoodDist r H) Filter.atTop (nhds p)) :=
  rfl

@[grind =] theorem isBSConvergent_iff {G : ℕ → FiniteGraph} :
    IsBSConvergent G ↔
      (∃ Δ : ℕ, ∀ n : ℕ, (G n).IsBoundedDegree Δ) ∧
        ∀ (r : ℕ) (H : RootedGraphClass),
          ∃ p : ℝ, Filter.Tendsto (fun n ↦ (G n).neighborhoodDist r H) Filter.atTop (nhds p) :=
  Iff.rfl

/-- Since all `0`-balls of nonempty graphs coincide with `rootFiniteBallClass`, Benjamini–Schramm
convergence is equivalent to convergence at all positive radii `r ≥ 1`. -/
theorem isBSConvergent_iff_pos_radius (G : ℕ → FiniteGraph) :
    IsBSConvergent G ↔
      (∃ Δ : ℕ, ∀ n : ℕ, (G n).IsBoundedDegree Δ) ∧
        ∀ (r : ℕ), 1 ≤ r → ∀ H : RootedGraphClass,
          ∃ p : ℝ, Filter.Tendsto (fun n ↦ (G n).neighborhoodDist r H) Filter.atTop (nhds p) := by
  refine ⟨fun ⟨hΔ, h⟩ ↦ ⟨hΔ, fun r _ H ↦ h r H⟩, fun ⟨⟨Δ, hΔ⟩, hpos⟩ ↦ ⟨⟨Δ, hΔ⟩, fun r H ↦ ?_⟩⟩
  cases r with
  | zero =>
    classical
    refine ⟨if H = rootFiniteBallClass then 1 else 0, ?_⟩
    have hconst : ∀ n : ℕ, (G n).neighborhoodDist 0 H = if H = rootFiniteBallClass then 1 else 0 :=
      fun n ↦ let _ := (hΔ n).nonempty; (G n).neighborhoodDist_zero_eq_ite H
    simp_rw [hconst]; exact tendsto_const_nhds
  | succ r => exact hpos (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) H

end FiniteGraph

/-! ### Bridge to `LocallyFiniteRootedClass` and Random Rooted Limit Distributions -/

/-- The Borel measurable space structure on `LocallyFiniteRootedClass`. -/
noncomputable instance instMeasurableSpaceLocallyFiniteRootedClass :
    MeasurableSpace LocallyFiniteRootedClass :=
  borel LocallyFiniteRootedClass

/-- `LocallyFiniteRootedClass` is a Borel space. -/
instance instBorelSpaceLocallyFiniteRootedClass : BorelSpace LocallyFiniteRootedClass := ⟨rfl⟩

/-- Every radius-`r` ball cylinder set `{c : LocallyFiniteRootedClass | c.1.ballClass r = b}` is
open in `LocallyFiniteRootedClass`. -/
theorem isOpen_locallyFinite_eq_ballClass (b : RootedCountableClass) (r : ℕ) :
    IsOpen {c : LocallyFiniteRootedClass | c.1.ballClass r = b} :=
  (isOpen_eq_ballClass b r).preimage continuous_subtype_val

/-- Every radius-`r` ball cylinder set `{c : LocallyFiniteRootedClass | c.1.ballClass r = b}` is
Borel measurable in `LocallyFiniteRootedClass`. -/
theorem measurableSet_locallyFinite_eq_ballClass (b : RootedCountableClass) (r : ℕ) :
    MeasurableSet {c : LocallyFiniteRootedClass | c.1.ballClass r = b} :=
  (isOpen_locallyFinite_eq_ballClass b r).measurableSet

private def liftWalkReach {V : Type*} {G : SimpleGraph V} {r : V} :
    ∀ {a b : V} (ha : G.Reachable r a) (p : G.Walk a b),
      (G.induce {v : V | G.Reachable r v}).Walk ⟨a, ha⟩ ⟨b, ha.trans ⟨p⟩⟩
  | _, _, _, .nil => .nil
  | _, _, ha, .cons hadj q =>
    .cons (induce_adj.mpr hadj) (liftWalkReach (ha.trans hadj.reachable) q)

namespace RootedGraph

/-- The induced subgraph on the connected component of `H.root` is connected. -/
theorem connected_reachComponent (H : RootedGraph) :
    (H.base.graph.induce {v : H.base.V | H.base.graph.Reachable H.root v}).Connected := by
  have hreach : ∀ u : {v : H.base.V | H.base.graph.Reachable H.root v},
      (H.base.graph.induce {v : H.base.V | H.base.graph.Reachable H.root v}).Reachable
        ⟨H.root, Reachable.refl H.root⟩ u := fun u ↦
    let ⟨p⟩ := u.2; ⟨liftWalkReach (Reachable.refl H.root) p⟩
  exact { preconnected := fun a b ↦ (hreach a).symm.trans (hreach b)
          nonempty := ⟨⟨H.root, Reachable.refl H.root⟩⟩ }

/-- Realize the connected component of `H.root` in `H : RootedGraph` as a
`RootedCountableGraph`. -/
@[expose] noncomputable def toCountableGraph (H : RootedGraph) : RootedCountableGraph :=
  RootedCountableGraph.ofCountable
    (H.base.graph.induce {v : H.base.V | H.base.graph.Reachable H.root v})
    (connected_reachComponent H) ⟨H.root, Reachable.refl H.root⟩

/-- Map a bundled finite rooted graph `H : RootedGraph` to the `RootedCountableClass` of the
connected component of its root. -/
@[expose] noncomputable def toCountable (H : RootedGraph) : RootedCountableClass :=
  RootedCountableClass.mk H.toCountableGraph

theorem toCountable_def (H : RootedGraph) :
    H.toCountable = RootedCountableClass.mk H.toCountableGraph := rfl

/-- Rooted isomorphisms induce equality on `RootedGraph.toCountable`. -/
theorem IsIso.toCountable_eq {H₁ H₂ : RootedGraph} (h : H₁.IsIso H₂) :
    H₁.toCountable = H₂.toCountable := by
  obtain ⟨e⟩ := h
  rw [toCountable_def, toCountable_def, RootedCountableClass.mk_eq_iff,
    RootedCountableGraph.isIso_iff]
  let φ : PointedIso
      (H₁.base.graph.induce {v : H₁.base.V | H₁.base.graph.Reachable H₁.root v})
      ⟨H₁.root, Reachable.refl H₁.root⟩
      (H₂.base.graph.induce {v : H₂.base.V | H₂.base.graph.Reachable H₂.root v})
      ⟨H₂.root, Reachable.refl H₂.root⟩ :=
    { toIso :=
        { toFun := fun u ↦ ⟨e u.1, by rw [← e.map_root]; exact u.2.map e.toIso.toHom⟩
          invFun := fun v ↦
            ⟨e.symm v.1, by rw [← e.symm_map_root]; exact v.2.map e.symm.toIso.toHom⟩
          left_inv := fun u ↦ Subtype.ext (e.symm_apply_apply u.1)
          right_inv := fun v ↦ Subtype.ext (e.apply_symm_apply v.1)
          map_rel_iff' := by intro _ _; simp [e.map_adj_iff] }
      map_root' := Subtype.ext e.map_root }
  have e₁ := RootedCountableGraph.ofCountablePointedIso _ (connected_reachComponent H₁)
    ⟨H₁.root, Reachable.refl H₁.root⟩
  have e₂ := RootedCountableGraph.ofCountablePointedIso _ (connected_reachComponent H₂)
    ⟨H₂.root, Reachable.refl H₂.root⟩
  exact ⟨e₁.symm.trans (φ.trans e₂)⟩

end RootedGraph

namespace RootedGraphClass

/-- Descend `RootedGraph.toCountable` to `RootedGraphClass → RootedCountableClass` via the
connected component of the root. -/
@[expose] noncomputable def toCountable : RootedGraphClass → RootedCountableClass :=
  lift RootedGraph.toCountable fun _ _ h ↦ h.toCountable_eq

@[simp, grind =] theorem toCountable_mk (H : RootedGraph) :
    (mk H).toCountable = H.toCountable := rfl

end RootedGraphClass

private def rootedBallToClosedBallIso (G : FiniteGraph) (r : ℕ) (x : G.V) :
    PointedIso (G.rootedBall r x).base.graph (G.rootedBall r x).root
      (G.graph.closedBallGraph x r) (G.graph.closedBallRoot x r) where
  toIso :=
    { toFun := fun u ↦ ⟨u.1, mem_closedBallSet.mpr (mem_closedBallFinset.mp u.2)⟩
      invFun := fun v ↦ ⟨v.1, Finset.mem_coe.mpr (mem_closedBallFinset.mpr
        (mem_closedBallSet.mp v.2))⟩
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl
      map_rel_iff' := by intro _ _; rfl }
  map_root' := Subtype.ext rfl

private lemma toCountable_eq_of_connected {H : RootedGraph} (hconn : H.base.graph.Connected) :
    H.toCountable = RootedCountableClass.mk
      (RootedCountableGraph.ofCountable H.base.graph hconn H.root) := by
  rw [RootedGraph.toCountable_def, RootedGraph.toCountableGraph, RootedCountableClass.mk_eq_iff,
    RootedCountableGraph.isIso_iff]
  let φ : PointedIso
      (H.base.graph.induce {v : H.base.V | H.base.graph.Reachable H.root v})
      ⟨H.root, Reachable.refl H.root⟩ H.base.graph H.root :=
    { toIso :=
        { toFun := fun u ↦ u.1, invFun := fun v ↦ ⟨v, hconn H.root v⟩
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl
          map_rel_iff' := by intro _ _; rfl }
      map_root' := rfl }
  have e₁ := RootedCountableGraph.ofCountablePointedIso _
    (RootedGraph.connected_reachComponent H) ⟨H.root, Reachable.refl H.root⟩
  have e₂ := RootedCountableGraph.ofCountablePointedIso H.base.graph hconn H.root
  exact ⟨e₁.symm.trans (φ.trans e₂)⟩

namespace FiniteGraph

/-- Every rooted closed `r`-ball of a finite graph is connected. -/
theorem connected_rootedBall (G : FiniteGraph) (r : ℕ) (x : G.V) :
    (G.rootedBall r x).base.graph.Connected := by
  let e := (rootedBallToClosedBallIso G r x).toIso
  have hconn := G.graph.connected_closedBallGraph x r
  exact { preconnected := fun a b ↦ (hconn (e a) (e b)).map e.symm.toHom
          nonempty := ⟨(G.rootedBall r x).root⟩ }

/-- Under `RootedGraphClass.toCountable`, `G.rootedBallClass r x` corresponds to
`(G.graph.closedBallGraph x r, G.graph.closedBallRoot x r)`. -/
theorem rootedBallClass_toCountable (G : FiniteGraph) (r : ℕ) (x : G.V) :
    (G.rootedBallClass r x).toCountable =
      RootedCountableClass.mk
        (RootedCountableGraph.ofCountable (G.graph.closedBallGraph x r)
          (G.graph.connected_closedBallGraph x r) (G.graph.closedBallRoot x r)) := by
  rw [rootedBallClass_def, RootedGraphClass.toCountable_mk,
    toCountable_eq_of_connected (G.connected_rootedBall r x),
    RootedCountableClass.mk_eq_iff, RootedCountableGraph.isIso_iff]
  have e₁ := RootedCountableGraph.ofCountablePointedIso _
    (G.connected_rootedBall r x) (G.rootedBall r x).root
  have e₂ := RootedCountableGraph.ofCountablePointedIso (G.graph.closedBallGraph x r)
    (G.graph.connected_closedBallGraph x r) (G.graph.closedBallRoot x r)
  exact ⟨e₁.symm.trans ((rootedBallToClosedBallIso G r x).trans e₂)⟩

/-- For any `G : FiniteGraph`, `r : ℕ`, and `x : G.V`, `(G.rootedBallClass r x).toCountable`
is fixed by taking its closed `r`-ball. -/
@[simp] theorem rootedBallClass_toCountable_ballClass (G : FiniteGraph) (r : ℕ) (x : G.V) :
    (G.rootedBallClass r x).toCountable.ballClass r = (G.rootedBallClass r x).toCountable := by
  rw [rootedBallClass_toCountable, RootedCountableClass.ballClass_mk,
    RootedCountableClass.mk_eq_iff, RootedCountableGraph.isIso_iff]
  let y := RootedCountableGraph.ofCountable (G.graph.closedBallGraph x r)
    (G.graph.connected_closedBallGraph x r) (G.graph.closedBallRoot x r)
  have ey := RootedCountableGraph.ofCountablePointedIso (G.graph.closedBallGraph x r)
    (G.graph.connected_closedBallGraph x r) (G.graph.closedBallRoot x r)
  have hmem : ∀ u : G.graph.closedBallSet x r,
      u ∈ (G.graph.closedBallGraph x r).closedBallSet (G.graph.closedBallRoot x r) r := fun u ↦ by
    rw [mem_closedBallSet, edist_closedBallGraph_root]; exact u.2
  let φ : PointedIso
      ((G.graph.closedBallGraph x r).closedBallGraph (G.graph.closedBallRoot x r) r)
      ((G.graph.closedBallGraph x r).closedBallRoot (G.graph.closedBallRoot x r) r)
      (G.graph.closedBallGraph x r) (G.graph.closedBallRoot x r) :=
    { toIso :=
        { toFun := fun u ↦ u.1, invFun := fun u ↦ ⟨u, hmem u⟩
          left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl
          map_rel_iff' := by intro _ _; rfl }
      map_root' := rfl }
  exact ⟨(y.closedBallPointedIso r).trans ((ey.symm.restrictClosedBall r).trans (φ.trans ey))⟩

/-- `rootFiniteBallClass.toCountable` coincides with `RootedCountableClass.rootBallClass`. -/
@[simp] theorem toCountable_rootFiniteBallClass :
    rootFiniteBallClass.toCountable = RootedCountableClass.rootBallClass := by
  let G₀ : FiniteGraph := ⟨Unit, ⊥⟩
  rw [← G₀.rootedBallClass_zero (), ← G₀.rootedBallClass_toCountable_ballClass 0 (),
    RootedCountableClass.ballClass_zero]

/-- `RootedGraphClass.toCountable` is injective on rooted `r`-ball classes. -/
theorem rootedBallClass_toCountable_inj {G₁ G₂ : FiniteGraph} {r₁ r₂ : ℕ} {x₁ : G₁.V}
    {x₂ : G₂.V} :
    (G₁.rootedBallClass r₁ x₁).toCountable = (G₂.rootedBallClass r₂ x₂).toCountable ↔
      G₁.rootedBallClass r₁ x₁ = G₂.rootedBallClass r₂ x₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  rw [rootedBallClass_def, rootedBallClass_def, RootedGraphClass.toCountable_mk,
    RootedGraphClass.toCountable_mk, toCountable_eq_of_connected (G₁.connected_rootedBall r₁ x₁),
    toCountable_eq_of_connected (G₂.connected_rootedBall r₂ x₂),
    RootedCountableClass.mk_eq_iff, RootedCountableGraph.isIso_iff] at h
  obtain ⟨e⟩ := h
  have e₁ := RootedCountableGraph.ofCountablePointedIso _
    (G₁.connected_rootedBall r₁ x₁) (G₁.rootedBall r₁ x₁).root
  have e₂ := RootedCountableGraph.ofCountablePointedIso _
    (G₂.connected_rootedBall r₂ x₂) (G₂.rootedBall r₂ x₂).root
  let φ := e₁.trans (e.trans e₂.symm)
  rw [rootedBallClass_eq_iff, RootedGraph.isIso_iff]
  exact ⟨{ toIso := φ.toIso, map_root' := φ.map_root' }⟩

/-- Every closed `r`-ball of a locally finite class `c : LocallyFiniteRootedClass` arises as
`(G₀.rootedBallClass r x₀).toCountable` for some finite graph `G₀` and vertex `x₀ : G₀.V`. -/
theorem exists_rootedBallClass_toCountable_eq (c : LocallyFiniteRootedClass) (r : ℕ) :
    ∃ G₀ : FiniteGraph, ∃ x₀ : G₀.V, (G₀.rootedBallClass r x₀).toCountable = c.1.ballClass r := by
  obtain ⟨y, hy, hyfin⟩ := RootedCountableClass.ballClass_finite_rep c.2 r
  classical
  let _ : Fintype y.verts := hyfin.fintype
  let G₀ : FiniteGraph := ⟨y.verts, y.graph⟩
  refine ⟨G₀, y.root, ?_⟩
  rw [rootedBallClass_toCountable, ← RootedCountableClass.ballClass_ballClass c.1 le_rfl, ← hy,
    RootedCountableClass.ballClass_mk, RootedCountableClass.mk_eq_iff,
    RootedCountableGraph.isIso_iff]
  have e₁ := RootedCountableGraph.ofCountablePointedIso (G₀.graph.closedBallGraph y.root r)
    (G₀.graph.connected_closedBallGraph y.root r) (G₀.graph.closedBallRoot y.root r)
  exact ⟨e₁.symm.trans (y.closedBallPointedIso r).symm⟩

/-- Convergence of a bounded-degree graph sequence `G` to a Borel probability measure
`L : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass`. -/
@[expose] def BSConvergesTo (G : ℕ → FiniteGraph)
    (L : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass) : Prop :=
  (∃ Δ : ℕ, ∀ n : ℕ, (G n).IsBoundedDegree Δ) ∧
    ∀ (r : ℕ) (α : RootedGraphClass),
      (∃ G₀ : FiniteGraph, ∃ x : G₀.V, G₀.rootedBallClass r x = α) →
        Filter.Tendsto (fun n ↦ (G n).neighborhoodDist r α) Filter.atTop
          (nhds ((L : MeasureTheory.Measure LocallyFiniteRootedClass).real
            {c : LocallyFiniteRootedClass | c.1.ballClass r = α.toCountable}))

theorem bsConvergesTo_def (G : ℕ → FiniteGraph)
    (L : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass) :
    BSConvergesTo G L =
      ((∃ Δ : ℕ, ∀ n : ℕ, (G n).IsBoundedDegree Δ) ∧
        ∀ (r : ℕ) (α : RootedGraphClass),
          (∃ G₀ : FiniteGraph, ∃ x : G₀.V, G₀.rootedBallClass r x = α) →
            Filter.Tendsto (fun n ↦ (G n).neighborhoodDist r α) Filter.atTop
              (nhds ((L : MeasureTheory.Measure LocallyFiniteRootedClass).real
                {c : LocallyFiniteRootedClass | c.1.ballClass r = α.toCountable}))) := rfl

@[grind =] theorem bsConvergesTo_iff {G : ℕ → FiniteGraph}
    {L : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass} :
    BSConvergesTo G L ↔
      (∃ Δ : ℕ, ∀ n : ℕ, (G n).IsBoundedDegree Δ) ∧
        ∀ (r : ℕ) (α : RootedGraphClass),
          (∃ G₀ : FiniteGraph, ∃ x : G₀.V, G₀.rootedBallClass r x = α) →
            Filter.Tendsto (fun n ↦ (G n).neighborhoodDist r α) Filter.atTop
              (nhds ((L : MeasureTheory.Measure LocallyFiniteRootedClass).real
                {c : LocallyFiniteRootedClass | c.1.ballClass r = α.toCountable})) := Iff.rfl

/-- Convergence in Benjamini–Schramm distribution to a probability measure `L` implies
Benjamini–Schramm convergence `IsBSConvergent`. -/
theorem BSConvergesTo.isBSConvergent {G : ℕ → FiniteGraph}
    {L : MeasureTheory.ProbabilityMeasure LocallyFiniteRootedClass} (h : BSConvergesTo G L) :
    IsBSConvergent G := by
  refine ⟨h.1, fun r α ↦ ?_⟩
  by_cases hα : ∃ G₀ : FiniteGraph, ∃ x : G₀.V, G₀.rootedBallClass r x = α
  · exact ⟨_, h.2 r α hα⟩
  · refine ⟨0, ?_⟩
    have hz : ∀ n : ℕ, (G n).neighborhoodDist r α = 0 := fun n ↦
      (G n).neighborhoodDist_eq_zero_of_forall_ne r fun x hx ↦ hα ⟨G n, x, hx⟩
    simp_rw [hz]; exact tendsto_const_nhds

/-- Deterministic Benjamini–Schramm convergence of `G` to a single locally finite rooted
isomorphism class `c : LocallyFiniteRootedClass`, defined via the Dirac probability measure. -/
@[expose] def BSConvergesToDet (G : ℕ → FiniteGraph) (c : LocallyFiniteRootedClass) : Prop :=
  BSConvergesTo G (MeasureTheory.diracProba c)

theorem bsConvergesToDet_def (G : ℕ → FiniteGraph) (c : LocallyFiniteRootedClass) :
    BSConvergesToDet G c = BSConvergesTo G (MeasureTheory.diracProba c) := rfl

/-- Deterministic Benjamini–Schramm convergence to `c` implies `IsBSConvergent`. -/
theorem BSConvergesToDet.isBSConvergent {G : ℕ → FiniteGraph} {c : LocallyFiniteRootedClass}
    (h : BSConvergesToDet G c) : IsBSConvergent G :=
  (bsConvergesToDet_def G c ▸ h).isBSConvergent

private lemma diracProba_real_ballClass_eq (c : LocallyFiniteRootedClass) (r : ℕ)
    (b : RootedCountableClass) [Decidable (c.1.ballClass r = b)] :
    ((MeasureTheory.diracProba c : MeasureTheory.Measure LocallyFiniteRootedClass).real
      {d : LocallyFiniteRootedClass | d.1.ballClass r = b}) =
      if c.1.ballClass r = b then 1 else 0 := by
  change ((MeasureTheory.Measure.dirac c)
    {d : LocallyFiniteRootedClass | d.1.ballClass r = b}).toReal = _
  rw [MeasureTheory.Measure.dirac_apply' c (measurableSet_locallyFinite_eq_ballClass b r)]
  by_cases h : c.1.ballClass r = b <;> simp [Set.indicator, h]

/-- Characterization of deterministic Benjamini–Schramm convergence to `c` via `0`/`1` limits. -/
theorem bsConvergesToDet_iff {G : ℕ → FiniteGraph} {c : LocallyFiniteRootedClass} :
    BSConvergesToDet G c ↔
      (∃ Δ : ℕ, ∀ n : ℕ, (G n).IsBoundedDegree Δ) ∧
        ∀ (r : ℕ) (α : RootedGraphClass),
          (∃ G₀ : FiniteGraph, ∃ x : G₀.V, G₀.rootedBallClass r x = α) →
            (c.1.ballClass r = α.toCountable →
              Filter.Tendsto (fun n ↦ (G n).neighborhoodDist r α) Filter.atTop (nhds 1)) ∧
            (c.1.ballClass r ≠ α.toCountable →
              Filter.Tendsto (fun n ↦ (G n).neighborhoodDist r α) Filter.atTop (nhds 0)) := by
  classical
  rw [bsConvergesToDet_def, bsConvergesTo_iff]
  refine and_congr Iff.rfl (forall₂_congr fun r α ↦ imp_congr_right fun _ ↦ ?_)
  rw [diracProba_real_ballClass_eq c r α.toCountable]
  split_ifs with h
  · exact ⟨fun ht ↦ ⟨fun _ ↦ ht, fun hne ↦ absurd h hne⟩, fun ⟨ht, _⟩ ↦ ht h⟩
  · exact ⟨fun ht ↦ ⟨fun heq ↦ absurd heq h, fun _ ↦ ht⟩, fun ⟨_, ht⟩ ↦ ht h⟩

/-- Deterministic Benjamini–Schramm convergence `BSConvergesToDet G c` holds if and only if
`G` has uniformly bounded degree and for every radius `r`, the frequency of the `r`-ball matching
`c.1.ballClass r` converges to `1`. -/
theorem bsConvergesToDet_iff_tendsto_one {G : ℕ → FiniteGraph} {c : LocallyFiniteRootedClass} :
    BSConvergesToDet G c ↔
      (∃ Δ : ℕ, ∀ n : ℕ, (G n).IsBoundedDegree Δ) ∧
        ∀ r : ℕ, ∃ G₀ : FiniteGraph, ∃ x : G₀.V,
          (G₀.rootedBallClass r x).toCountable = c.1.ballClass r ∧
          Filter.Tendsto (fun n ↦ (G n).neighborhoodDist r (G₀.rootedBallClass r x))
            Filter.atTop (nhds 1) := by
  refine ⟨fun h ↦ ?_, fun ⟨⟨Δ, hΔ⟩, h⟩ ↦ ?_⟩
  · have hb := bsConvergesToDet_iff.mp h
    refine ⟨hb.1, fun r ↦ ?_⟩
    obtain ⟨G₀, x₀, hx₀⟩ := exists_rootedBallClass_toCountable_eq c r
    exact ⟨G₀, x₀, hx₀, (hb.2 r (G₀.rootedBallClass r x₀) ⟨G₀, x₀, rfl⟩).1 hx₀.symm⟩
  · refine bsConvergesToDet_iff.mpr ⟨⟨Δ, hΔ⟩, fun r α ⟨G₁, x₁, hα⟩ ↦ ?_⟩
    obtain ⟨G₀, x₀, hx₀, ht₁⟩ := h r
    refine ⟨fun heq ↦ ?_, fun hne ↦ ?_⟩
    · have ha : α = G₀.rootedBallClass r x₀ := by
        rw [← hα]; exact rootedBallClass_toCountable_inj.mp (by rw [hα, ← heq, hx₀])
      simpa [ha] using ht₁
    · have hne' : α ≠ G₀.rootedBallClass r x₀ := fun ha ↦ hne (by rw [ha, hx₀])
      have h1 : ∀ n : ℕ, (G n).neighborhoodDist r α ≤
          1 - (G n).neighborhoodDist r (G₀.rootedBallClass r x₀) := fun n ↦ by
        classical
        let S' : Finset RootedGraphClass := insert α (insert (G₀.rootedBallClass r x₀)
          (Finset.image (fun x : (G n).V ↦ (G n).rootedBallClass r x) Finset.univ))
        have hS' : ∀ x : (G n).V, (G n).rootedBallClass r x ∈ S' := fun x ↦
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩))
        have _ : Nonempty (G n).V := (hΔ n).nonempty
        have hsum : ∑ β ∈ S', (G n).neighborhoodDist r β = 1 :=
          (G n).sum_neighborhoodDist_eq_one r S' hS'
        have hpair : ∑ β ∈ ({α, G₀.rootedBallClass r x₀} : Finset RootedGraphClass),
            (G n).neighborhoodDist r β ≤ ∑ β ∈ S', (G n).neighborhoodDist r β :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
            (fun β _ _ ↦ (G n).neighborhoodDist_nonneg r β)
        rw [Finset.sum_pair hne', hsum] at hpair; linarith
      have ht0 : Filter.Tendsto (fun n ↦ 1 - (G n).neighborhoodDist r (G₀.rootedBallClass r x₀))
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ht₁
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht0
        (fun n ↦ (G n).neighborhoodDist_nonneg r α) h1

end FiniteGraph

end PaperLib.SimpleGraph
