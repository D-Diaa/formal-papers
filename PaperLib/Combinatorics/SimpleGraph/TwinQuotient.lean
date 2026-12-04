module

public import PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric
public import PaperLib.Combinatorics.GraphMinor.Contraction
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Twin Quotients and Twin-Free Simple Graphs

This module develops the twin quotient graph and the twin-free predicate on a simple graph,
building on the twin relations (`SimpleGraph.IsFalseTwin`, `SimpleGraph.IsTrueTwin`,
`SimpleGraph.IsTwin`, `SimpleGraph.twinSetoid`) from
`PaperLib.Combinatorics.SimpleGraph.FaultTolerantMetric` and the partition quotient graph
(`SimpleGraph.quotientGraph`) from `PaperLib.Combinatorics.GraphMinor.Contraction`:

1. **Neighborhood-difference characterization and invariances**: `G.IsTwin u v` holds iff `u ≠ v`
   and `G.neighborSet u \ {v} = G.neighborSet v \ {u}`, and `G.twinSetoid.r u v` holds iff
   `G.neighborSet u \ {v} = G.neighborSet v \ {u}`. Both relations are invariant under graph
   complementation (`Gᶜ`) and under graph isomorphisms (`G ≃g H`).
2. **Twin quotient graph (`SimpleGraph.twinQuotient`)**: the quotient simple graph
   `G.quotientGraph G.twinSetoid` on the set of twin equivalence classes. Because twin classes
   form homogeneous vertex sets, two twin classes `[u]` and `[v]` are adjacent in `G.twinQuotient`
   iff `G.Adj u v` and `¬ G.twinSetoid.r u v`. Twin quotients commute with complementation
   (`SimpleGraph.twinQuotientIsoCompl`) and are functorial under graph isomorphisms
   (`SimpleGraph.Iso.twinQuotientIso`).
3. **Twin-free graphs (`SimpleGraph.HasNoTwins`)**: graphs containing no pair of twin vertices
   (neither false twins nor true twins). A graph is twin-free iff its set of twin vertices is
   empty, equivalently iff its twin equivalence relation is equality. The property is invariant
   under complementation and isomorphism, and every twin-free graph is canonically isomorphic to
   its twin quotient (`SimpleGraph.HasNoTwins.twinQuotientIso`).
4. **Non-degenerate witnesses**: `pathGraph 4` is twin-free, whereas `cycleGraph 4` has twins `0`
   and `2` (and is therefore not twin-free), with a nontrivial edge in its twin quotient.

## Main declarations

* `SimpleGraph.isTwin_iff_sdiff_neighborSet_eq`,
  `SimpleGraph.twinSetoid_r_iff_sdiff_neighborSet_eq`,
  `SimpleGraph.isTwin_compl_iff`, `SimpleGraph.twinSetoid_r_compl_iff`,
  `SimpleGraph.twinSetoid_compl`, `SimpleGraph.Iso.twinSetoid_r_iff`.
* `SimpleGraph.twinQuotient`, `SimpleGraph.twinQuotient_def`,
  `SimpleGraph.twinQuotient_adj_iff`, `SimpleGraph.twinQuotient_adj_mk_iff`,
  `SimpleGraph.twinQuotientIsoCompl`, `SimpleGraph.twinQuotientIsoCompl_apply`,
  `SimpleGraph.twinQuotientIsoCompl_symm_apply`, `SimpleGraph.Iso.twinQuotientIso`,
  `SimpleGraph.Iso.twinQuotientIso_apply`, `SimpleGraph.Iso.twinQuotientIso_symm_apply`.
* `SimpleGraph.HasNoTwins`, `SimpleGraph.hasNoTwins_def`, `SimpleGraph.hasNoTwins_iff`,
  `SimpleGraph.hasNoTwins_iff_twinSetoid_r_eq`,
  `SimpleGraph.hasNoTwins_iff_twinVertices_eq_empty`, `SimpleGraph.hasNoTwins_compl_iff`,
  `SimpleGraph.Iso.hasNoTwins_iff`, `SimpleGraph.HasNoTwins.twinQuotientIso`,
  `SimpleGraph.HasNoTwins.twinQuotientIso_apply`,
  `SimpleGraph.HasNoTwins.twinQuotientIso_symm_apply`.
* `SimpleGraph.hasNoTwins_pathGraph_four`, `SimpleGraph.isTwin_cycleGraph_four_zero_two`,
  `SimpleGraph.not_hasNoTwins_cycleGraph_four`,
  `SimpleGraph.twinQuotient_cycleGraph_four_adj_zero_one`.
-/

public section

namespace SimpleGraph

section TwinCharacterization

variable {V W : Type*}

/-- Two vertices `u` and `v` are twins in `G` iff they are distinct and have the same open
neighborhood outside `{u, v}`, i.e. `G.neighborSet u \ {v} = G.neighborSet v \ {u}`. -/
theorem isTwin_iff_sdiff_neighborSet_eq (G : SimpleGraph V) (u v : V) :
    G.IsTwin u v ↔ u ≠ v ∧ G.neighborSet u \ {v} = G.neighborSet v \ {u} := by
  rw [isTwin_iff_forall_adj_of_ne]
  refine and_congr Iff.rfl ⟨fun hall ↦ ?_, fun h w hwu hwv ↦ ?_⟩
  · ext w
    simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff]
    by_cases hwu : w = u
    · subst hwu; simp
    · by_cases hwv : w = v
      · subst hwv; simp
      · simp [hwu, hwv, hall w hwu hwv]
  · simpa [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff, hwu, hwv] using
      Set.ext_iff.mp h w

/-- Two vertices `u` and `v` belong to the same twin equivalence class of `G` iff
`G.neighborSet u \ {v} = G.neighborSet v \ {u}`. -/
theorem twinSetoid_r_iff_sdiff_neighborSet_eq (G : SimpleGraph V) (u v : V) :
    G.twinSetoid.r u v ↔ G.neighborSet u \ {v} = G.neighborSet v \ {u} := by
  rw [twinSetoid_iff, isTwin_iff_sdiff_neighborSet_eq]
  constructor
  · rintro (rfl | ⟨-, h⟩)
    · rfl
    · exact h
  · intro h
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr ⟨huv, h⟩

/-- Two vertices are twins in the complement graph `Gᶜ` iff they are twins in `G`. -/
@[simp] theorem isTwin_compl_iff (G : SimpleGraph V) (u v : V) :
    Gᶜ.IsTwin u v ↔ G.IsTwin u v := by
  rw [isTwin_iff_forall_adj_of_ne, isTwin_iff_forall_adj_of_ne]
  refine and_congr Iff.rfl (forall_congr' fun w ↦ forall_congr' fun hwu ↦
    forall_congr' fun hwv ↦ ?_)
  simp [compl_adj, hwu.symm, hwv.symm, not_iff_not]

/-- Two vertices are twin-equivalent in `Gᶜ` iff they are twin-equivalent in `G`. -/
@[simp] theorem twinSetoid_r_compl_iff (G : SimpleGraph V) (u v : V) :
    Gᶜ.twinSetoid.r u v ↔ G.twinSetoid.r u v := by
  simp only [twinSetoid_iff, isTwin_compl_iff]

/-- The twin equivalence relation of `Gᶜ` coincides with that of `G`. -/
theorem twinSetoid_compl (G : SimpleGraph V) : Gᶜ.twinSetoid = G.twinSetoid :=
  Setoid.ext (twinSetoid_r_compl_iff G)

/-- A graph isomorphism `e : G ≃g H` preserves and reflects the twin equivalence relation. -/
theorem Iso.twinSetoid_r_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (u v : V) :
    H.twinSetoid.r (e u) (e v) ↔ G.twinSetoid.r u v := by
  simp only [twinSetoid_iff, e.injective.eq_iff, e.isTwin_iff]

end TwinCharacterization

section TwinQuotient

variable {V W : Type*}

/-- The *twin quotient graph* of `G`, obtained by identifying vertices that lie in the same
`G.twinSetoid`-equivalence class. -/
def twinQuotient (G : SimpleGraph V) : SimpleGraph (Quotient G.twinSetoid) :=
  G.quotientGraph G.twinSetoid

/-- Definitional unfolding of `SimpleGraph.twinQuotient`. -/
theorem twinQuotient_def (G : SimpleGraph V) :
    G.twinQuotient = G.quotientGraph G.twinSetoid := by rfl

/-- Adjacency characterization of `G.twinQuotient` in terms of class representatives. -/
theorem twinQuotient_adj_iff (G : SimpleGraph V) (c₁ c₂ : Quotient G.twinSetoid) :
    G.twinQuotient.Adj c₁ c₂ ↔
      c₁ ≠ c₂ ∧ ∃ x y : V, G.Adj x y ∧
        Quotient.mk G.twinSetoid x = c₁ ∧ Quotient.mk G.twinSetoid y = c₂ := by
  rw [twinQuotient_def, quotientGraph_adj_iff]

private lemma adj_left_of_twinSetoid_r {G : SimpleGraph V} {u u' v : V}
    (hu : G.twinSetoid.r u u') (hne : ¬ G.twinSetoid.r u v) (huv : G.Adj u v) :
    G.Adj u' v := by
  rcases (twinSetoid_iff G u u').mp hu with rfl | ht
  · exact huv
  · have hvu : v ≠ u := huv.ne.symm
    have hvu' : v ≠ u' := fun h ↦ hne (h ▸ hu)
    exact (((isTwin_iff_forall_adj_of_ne G u u').mp ht).2 v hvu hvu').mp huv

private lemma adj_of_twinSetoid_r {G : SimpleGraph V} {u u' v v' : V}
    (hu : G.twinSetoid.r u u') (hv : G.twinSetoid.r v v')
    (hne : ¬ G.twinSetoid.r u v) (huv : G.Adj u v) : G.Adj u' v' := by
  have hu'v : G.Adj u' v := adj_left_of_twinSetoid_r hu hne huv
  have hne' : ¬ G.twinSetoid.r v u' := fun h ↦
    hne (G.twinSetoid.trans hu (G.twinSetoid.symm h))
  exact (adj_left_of_twinSetoid_r hv hne' hu'v.symm).symm

/-- Two twin equivalence classes `[u]` and `[v]` are adjacent in `G.twinQuotient` iff `u` and `v`
are adjacent in `G` and belong to distinct twin classes. -/
@[simp] theorem twinQuotient_adj_mk_iff (G : SimpleGraph V) (u v : V) :
    G.twinQuotient.Adj (Quotient.mk G.twinSetoid u) (Quotient.mk G.twinSetoid v) ↔
      G.Adj u v ∧ ¬ G.twinSetoid.r u v := by
  rw [twinQuotient_adj_iff, ne_eq, Quotient.eq]
  constructor
  · rintro ⟨hne, x, y, hxy, hx, hy⟩
    have hxu : G.twinSetoid.r x u := Quotient.exact hx
    have hyv : G.twinSetoid.r y v := Quotient.exact hy
    have hnxy : ¬ G.twinSetoid.r x y := fun h ↦
      hne (G.twinSetoid.trans (G.twinSetoid.symm hxu) (G.twinSetoid.trans h hyv))
    exact ⟨adj_of_twinSetoid_r hxu hyv hnxy hxy, hne⟩
  · rintro ⟨huv, hne⟩
    exact ⟨hne, u, v, huv, rfl, rfl⟩

/-- The canonical graph isomorphism `(Gᶜ).twinQuotient ≃g (G.twinQuotient)ᶜ`, reflecting that the
twin quotient commutes with graph complementation. -/
def twinQuotientIsoCompl (G : SimpleGraph V) : Gᶜ.twinQuotient ≃g G.twinQuotientᶜ where
  toEquiv := Quotient.congrRight (twinSetoid_r_compl_iff G)
  map_rel_iff' := by
    intro c₁ c₂
    refine Quotient.inductionOn₂ c₁ c₂ fun u v ↦ ?_
    change G.twinQuotientᶜ.Adj (Quotient.mk G.twinSetoid u) (Quotient.mk G.twinSetoid v) ↔
      Gᶜ.twinQuotient.Adj (Quotient.mk Gᶜ.twinSetoid u) (Quotient.mk Gᶜ.twinSetoid v)
    simp only [compl_adj, twinQuotient_adj_mk_iff, twinSetoid_r_compl_iff, ne_eq, Quotient.eq]
    constructor
    · rintro ⟨hne, hnot⟩
      refine ⟨⟨fun huv ↦ hne (huv ▸ G.twinSetoid.refl u), fun hadj ↦ hnot ⟨hadj, hne⟩⟩, hne⟩
    · rintro ⟨⟨-, hnadj⟩, hne⟩
      exact ⟨hne, fun ⟨hadj, _⟩ ↦ hnadj hadj⟩

/-- Application formula for `SimpleGraph.twinQuotientIsoCompl`. -/
@[simp] theorem twinQuotientIsoCompl_apply (G : SimpleGraph V) (u : V) :
    G.twinQuotientIsoCompl (Quotient.mk Gᶜ.twinSetoid u) = Quotient.mk G.twinSetoid u := by rfl

/-- Inverse application formula for `SimpleGraph.twinQuotientIsoCompl`. -/
@[simp] theorem twinQuotientIsoCompl_symm_apply (G : SimpleGraph V) (u : V) :
    G.twinQuotientIsoCompl.symm (Quotient.mk G.twinSetoid u) =
      Quotient.mk Gᶜ.twinSetoid u := by rfl

/-- A graph isomorphism `e : G ≃g H` induces a canonical isomorphism between twin quotients
`G.twinQuotient ≃g H.twinQuotient`. -/
def Iso.twinQuotientIso {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.twinQuotient ≃g H.twinQuotient where
  toEquiv := Quotient.congr e.toEquiv fun a b ↦ (e.twinSetoid_r_iff a b).symm
  map_rel_iff' := by
    intro c₁ c₂
    refine Quotient.inductionOn₂ c₁ c₂ fun u v ↦ ?_
    change H.twinQuotient.Adj (Quotient.mk H.twinSetoid (e u)) (Quotient.mk H.twinSetoid (e v)) ↔
      G.twinQuotient.Adj (Quotient.mk G.twinSetoid u) (Quotient.mk G.twinSetoid v)
    simp only [twinQuotient_adj_mk_iff, e.map_adj_iff, e.twinSetoid_r_iff]

/-- Application formula for `SimpleGraph.Iso.twinQuotientIso`. -/
@[simp] theorem Iso.twinQuotientIso_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u : V) :
    e.twinQuotientIso (Quotient.mk G.twinSetoid u) = Quotient.mk H.twinSetoid (e u) := by rfl

/-- Inverse application formula for `SimpleGraph.Iso.twinQuotientIso`. -/
@[simp] theorem Iso.twinQuotientIso_symm_apply {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (w : W) :
    e.twinQuotientIso.symm (Quotient.mk H.twinSetoid w) =
      Quotient.mk G.twinSetoid (e.symm w) := by rfl

end TwinQuotient

section HasNoTwins

variable {V W : Type*}

/-- A simple graph `G` *has no twins* (is twin-free) if no pair of vertices are twins in `G`
(neither false twins nor true twins). -/
def HasNoTwins (G : SimpleGraph V) : Prop := ∀ u v : V, ¬ G.IsTwin u v

/-- Definitional unfolding of `SimpleGraph.HasNoTwins`. -/
theorem hasNoTwins_def (G : SimpleGraph V) : G.HasNoTwins ↔ ∀ u v : V, ¬ G.IsTwin u v := Iff.rfl

/-- Characterization of `SimpleGraph.HasNoTwins`. -/
@[grind =] theorem hasNoTwins_iff (G : SimpleGraph V) :
    G.HasNoTwins ↔ ∀ u v : V, ¬ G.IsTwin u v := Iff.rfl

/-- A graph has no twins iff its twin equivalence relation is equality. -/
theorem hasNoTwins_iff_twinSetoid_r_eq (G : SimpleGraph V) :
    G.HasNoTwins ↔ ∀ u v : V, G.twinSetoid.r u v ↔ u = v := by
  simp only [hasNoTwins_iff, twinSetoid_iff]
  constructor
  · intro h u v
    exact ⟨fun hr ↦ hr.resolve_right (h u v), Or.inl⟩
  · intro h u v huv
    exact huv.ne ((h u v).mp (Or.inr huv))

/-- A graph has no twins iff its set of twin vertices is empty. -/
theorem hasNoTwins_iff_twinVertices_eq_empty (G : SimpleGraph V) :
    G.HasNoTwins ↔ G.twinVertices = ∅ := by
  simp only [hasNoTwins_iff, Set.eq_empty_iff_forall_notMem, mem_twinVertices, isTwinVertex_iff,
    not_exists]

/-- A graph has no twins iff its complement `Gᶜ` has no twins. -/
@[simp] theorem hasNoTwins_compl_iff (G : SimpleGraph V) : Gᶜ.HasNoTwins ↔ G.HasNoTwins := by
  simp only [hasNoTwins_iff, isTwin_compl_iff]

/-- Having no twins is invariant under graph isomorphism. -/
theorem Iso.hasNoTwins_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    H.HasNoTwins ↔ G.HasNoTwins := by
  simp only [hasNoTwins_def]
  constructor
  · intro hH u v huv
    exact hH (e u) (e v) ((e.isTwin_iff u v).mpr huv)
  · intro hG x y hxy
    refine hG (e.symm x) (e.symm y) ((e.isTwin_iff (e.symm x) (e.symm y)).mp ?_)
    simpa only [e.apply_symm_apply] using hxy

/-- A twin-free graph is canonically isomorphic to its twin quotient graph. -/
def HasNoTwins.twinQuotientIso {G : SimpleGraph V} (h : G.HasNoTwins) : G.twinQuotient ≃g G where
  toFun := Quotient.lift id fun u v huv ↦ ((hasNoTwins_iff_twinSetoid_r_eq G).mp h u v).mp huv
  invFun := Quotient.mk G.twinSetoid
  left_inv := Quotient.ind fun _ ↦ rfl
  right_inv _ := rfl
  map_rel_iff' := by
    intro c₁ c₂
    refine Quotient.inductionOn₂ c₁ c₂ fun u v ↦ ?_
    change G.Adj u v ↔
      G.twinQuotient.Adj (Quotient.mk G.twinSetoid u) (Quotient.mk G.twinSetoid v)
    rw [twinQuotient_adj_mk_iff, (hasNoTwins_iff_twinSetoid_r_eq G).mp h u v]
    exact ⟨fun huv ↦ ⟨huv, huv.ne⟩, And.left⟩

/-- Application formula for `SimpleGraph.HasNoTwins.twinQuotientIso`. -/
@[simp] theorem HasNoTwins.twinQuotientIso_apply {G : SimpleGraph V} (h : G.HasNoTwins) (u : V) :
    h.twinQuotientIso (Quotient.mk G.twinSetoid u) = u := by rfl

/-- Inverse application formula for `SimpleGraph.HasNoTwins.twinQuotientIso`. -/
@[simp] theorem HasNoTwins.twinQuotientIso_symm_apply {G : SimpleGraph V}
    (h : G.HasNoTwins) (u : V) :
    h.twinQuotientIso.symm u = Quotient.mk G.twinSetoid u := by rfl

end HasNoTwins

section Witnesses

/-- The path graph `P₄` has no twin vertices. -/
theorem hasNoTwins_pathGraph_four : (pathGraph 4).HasNoTwins := by
  rw [hasNoTwins_iff]
  simp only [isTwin_iff_forall_adj_of_ne, pathGraph_adj]
  decide

/-- Vertices `0` and `2` of the 4-cycle `C₄` are twins (specifically, false twins). -/
theorem isTwin_cycleGraph_four_zero_two : (cycleGraph 4).IsTwin 0 2 := by
  rw [isTwin_iff_forall_adj_of_ne]
  simp only [cycleGraph_adj]
  decide

/-- The 4-cycle `C₄` is not twin-free. -/
theorem not_hasNoTwins_cycleGraph_four : ¬ (cycleGraph 4).HasNoTwins :=
  fun h ↦ h 0 2 isTwin_cycleGraph_four_zero_two

/-- The twin classes of `0` and `1` are adjacent in the twin quotient of `C₄`. -/
theorem twinQuotient_cycleGraph_four_adj_zero_one :
    (cycleGraph 4).twinQuotient.Adj
      (Quotient.mk (cycleGraph 4).twinSetoid 0)
      (Quotient.mk (cycleGraph 4).twinSetoid 1) := by
  rw [twinQuotient_adj_mk_iff, twinSetoid_iff, isTwin_iff_forall_adj_of_ne]
  simp only [cycleGraph_adj]
  decide

end Witnesses

end SimpleGraph
