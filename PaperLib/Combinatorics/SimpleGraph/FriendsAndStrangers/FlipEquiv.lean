module

public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation

/-!
# Acyclic Orientation Flips, Linear Extensions, and the Pretzel–Propp Theorem

This module develops source-to-sink inflips, sink-to-source outflips, flip and double-flip
equivalence classes on `SimpleGraph.AcyclicOrientation`, linear extensions of the induced poset,
and the Pretzel–Propp theorem.

## Main declarations

- `PaperLib.SimpleGraph.AcyclicOrientation.inFlip`,
  `PaperLib.SimpleGraph.AcyclicOrientation.InFlipStep`,
  `PaperLib.SimpleGraph.AcyclicOrientation.outFlip`,
  `PaperLib.SimpleGraph.AcyclicOrientation.OutFlipStep`,
  `PaperLib.SimpleGraph.AcyclicOrientation.FlipStep`,
  `PaperLib.SimpleGraph.AcyclicOrientation.FlipEquiv`,
  `PaperLib.SimpleGraph.AcyclicOrientation.doubleFlip`,
  `PaperLib.SimpleGraph.AcyclicOrientation.DoubleFlipStep`,
  `PaperLib.SimpleGraph.AcyclicOrientation.DoubleFlipEquiv`
- `PaperLib.SimpleGraph.AcyclicOrientation.InFlipReachable`,
  `PaperLib.SimpleGraph.AcyclicOrientation.InFlipReachableLe`,
  `PaperLib.SimpleGraph.AcyclicOrientation.InFlipReachableExact`,
  `PaperLib.SimpleGraph.AcyclicOrientation.OutFlipReachable`,
  `PaperLib.SimpleGraph.AcyclicOrientation.OutFlipReachableLe`,
  `PaperLib.SimpleGraph.AcyclicOrientation.OutFlipReachableExact`
- `PaperLib.SimpleGraph.AcyclicOrientation.IsLinearExtensionOf`,
  `PaperLib.SimpleGraph.AcyclicOrientation.linearExtensionSet`,
  `PaperLib.SimpleGraph.AcyclicOrientation.doubleFlipLinearExtensionSet`,
  `PaperLib.SimpleGraph.AcyclicOrientation.ofEquivFin_symm_isLinearExtensionOf`,
  `PaperLib.SimpleGraph.AcyclicOrientation.unique_ofLinearExtension`,
  `PaperLib.SimpleGraph.AcyclicOrientation.exists_isLinearExtensionOf`,
  `PaperLib.SimpleGraph.AcyclicOrientation.isLinearExtensionOf_inFlip_rotateLeft`,
  `PaperLib.SimpleGraph.AcyclicOrientation.isLinearExtensionOf_doubleFlip_swap`
- `PaperLib.SimpleGraph.AcyclicOrientation.walkForwardCount`
- `PaperLib.SimpleGraph.AcyclicOrientation.InFlipStep.walkForwardCount_closed_eq`
- `PaperLib.SimpleGraph.AcyclicOrientation.inFlipReachableLe_of_forall_isCycle_walkForwardCount_eq`
- `PaperLib.SimpleGraph.AcyclicOrientation.outFlipReachableLe_of_forall_isCycle_walkForwardCount_eq`
- `PaperLib.SimpleGraph.AcyclicOrientation.tfae_flipEquiv`
- `PaperLib.SimpleGraph.AcyclicOrientation.inFlipReachableExact_card_self`
- `PaperLib.SimpleGraph.AcyclicOrientation.outFlipReachableExact_card_self`
-/

public section

namespace PaperLib.SimpleGraph.AcyclicOrientation

open Function Relation _root_.SimpleGraph.AcyclicOrientation
open _root_.SimpleGraph hiding reverse_toDigraph

section Flips

variable {V : Type*} {G : SimpleGraph V}

/-- Perform a source-to-sink *inflip* on `ρ` at a source `s`, reversing all arcs out of `s`
into `s`. -/
def inFlip (ρ : G.AcyclicOrientation) (s : V) (hs : ρ.toDigraph.IsSource s) :
    G.AcyclicOrientation where
  toDigraph := ⟨fun u v ↦ (v = s ∧ ρ.toDigraph.Adj s u) ∨
    (u ≠ s ∧ v ≠ s ∧ ρ.toDigraph.Adj u v)⟩
  isOrientationOf := by
    rw [Digraph.isOrientationOf_iff_inf_reverse_and_sup_reverse]
    refine ⟨?_, ?_⟩
    · ext u v
      simp only [Digraph.inf_adj, Digraph.reverse_adj, Digraph.bot_adj, iff_false, not_and]
      rintro (⟨hvs, hsu⟩ | ⟨hus, _, huv⟩) (⟨hus', hsv⟩ | ⟨hvs', _, hvu⟩)
      · subst hvs; exact ρ.ne_of_adj hsu hus'.symm
      · exact hvs' hvs
      · exact hus hus'
      · exact ρ.not_adj_symm huv hvu
    · ext u v
      simp only [Digraph.sup_adj, Digraph.reverse_adj, toDigraph_adj]
      constructor
      · rintro ((⟨rfl, hsu⟩ | ⟨_, _, huv⟩) | (⟨rfl, hsv⟩ | ⟨_, _, hvu⟩))
        · exact (ρ.adj_of_toDigraph_adj hsu).symm
        · exact ρ.adj_of_toDigraph_adj huv
        · exact ρ.adj_of_toDigraph_adj hsv
        · exact (ρ.adj_of_toDigraph_adj hvu).symm
      · intro huv
        by_cases hus : u = s
        · subst hus; exact Or.inr (Or.inl ⟨rfl, (ρ.adj_iff_or_rev.mp huv).resolve_right (hs v)⟩)
        · by_cases hvs : v = s
          · subst hvs; exact Or.inl (Or.inl ⟨rfl, (ρ.adj_iff_or_rev.mp huv).resolve_left (hs u)⟩)
          · rcases ρ.adj_iff_or_rev.mp huv with h | h
            · exact Or.inl (Or.inr ⟨hus, hvs, h⟩)
            · exact Or.inr (Or.inr ⟨hvs, hus, h⟩)
  isAcyclic := by
    let D : Digraph V := ⟨fun u v ↦ (v = s ∧ ρ.toDigraph.Adj s u) ∨
      (u ≠ s ∧ v ≠ s ∧ ρ.toDigraph.Adj u v)⟩
    have hlift : ∀ {a b : V}, TransGen D.Adj a b → b ≠ s → TransGen ρ.toDigraph.Adj a b := by
      intro a b hab hb
      induction hab with
      | @single x hax =>
        rcases hax with ⟨rfl, -⟩ | ⟨_, _, hax⟩ <;> [exact (hb rfl).elim; exact .single hax]
      | @tail x y _ hxy ih =>
        rcases hxy with ⟨rfl, -⟩ | ⟨hx, _, hxy⟩ <;> [exact (hb rfl).elim; exact (ih hx).tail hxy]
    intro v hv
    by_cases hvs : v = s
    · subst hvs
      obtain ⟨w, hvw, -⟩ := TransGen.head'_iff.mp hv
      rcases hvw with ⟨rfl, hss⟩ | ⟨hss, -⟩ <;> [exact ρ.ne_of_adj hss rfl; exact hss rfl]
    · exact ρ.isAcyclic v (hlift hv hvs)

@[simp, grind =]
lemma inFlip_toDigraph_adj (ρ : G.AcyclicOrientation) (s : V) (hs : ρ.toDigraph.IsSource s)
    (u v : V) :
    (inFlip ρ s hs).toDigraph.Adj u v ↔
      (v = s ∧ ρ.toDigraph.Adj s u) ∨ (u ≠ s ∧ v ≠ s ∧ ρ.toDigraph.Adj u v) := Iff.rfl

@[simp]
lemma isSink_inFlip (ρ : G.AcyclicOrientation) (s : V) (hs : ρ.toDigraph.IsSource s) :
    (inFlip ρ s hs).toDigraph.IsSink s := by
  rw [Digraph.isSink_iff]; intro w hw
  rcases (inFlip_toDigraph_adj ρ s hs s w).mp hw with ⟨hws, hss⟩ | ⟨hss, -⟩
  · subst hws; exact ρ.ne_of_adj hss rfl
  · exact hss rfl

lemma isSink_inFlip_of_isSink (ρ : G.AcyclicOrientation) (s : V) (hs : ρ.toDigraph.IsSource s)
    {t : V} (hadj : ¬ G.Adj s t) (ht : ρ.toDigraph.IsSink t) :
    (inFlip ρ s hs).toDigraph.IsSink t := by
  rw [Digraph.isSink_iff]; intro w hw
  rcases (inFlip_toDigraph_adj ρ s hs t w).mp hw with ⟨rfl, hwt⟩ | ⟨-, -, htw⟩
  · exact hadj (ρ.adj_of_toDigraph_adj hwt)
  · exact ht w htw

/-- One-step source-to-sink inflip relation `InFlipStep ρ₁ ρ₂`. -/
def InFlipStep (ρ₁ ρ₂ : G.AcyclicOrientation) : Prop :=
  ∃ s : V, ρ₁.toDigraph.IsSource s ∧ ∀ u v : V, ρ₂.toDigraph.Adj u v ↔
    ((v = s ∧ ρ₁.toDigraph.Adj s u) ∨ (u ≠ s ∧ v ≠ s ∧ ρ₁.toDigraph.Adj u v))

lemma inFlipStep_def (ρ₁ ρ₂ : G.AcyclicOrientation) :
    InFlipStep ρ₁ ρ₂ = (∃ s : V, ρ₁.toDigraph.IsSource s ∧ ∀ u v : V, ρ₂.toDigraph.Adj u v ↔
      ((v = s ∧ ρ₁.toDigraph.Adj s u) ∨ (u ≠ s ∧ v ≠ s ∧ ρ₁.toDigraph.Adj u v))) := by
  rw [InFlipStep]

lemma inFlipStep_inFlip (ρ : G.AcyclicOrientation) (s : V) (hs : ρ.toDigraph.IsSource s) :
    InFlipStep ρ (inFlip ρ s hs) := ⟨s, hs, fun u v ↦ inFlip_toDigraph_adj ρ s hs u v⟩

/-- `InFlipStep ρ₁ ρ₂` holds iff `ρ₂ = inFlip ρ₁ s hs` for some source `s` of `ρ₁`. -/
theorem inFlipStep_iff_exists_inFlip {ρ₁ ρ₂ : G.AcyclicOrientation} :
    InFlipStep ρ₁ ρ₂ ↔ ∃ (s : V) (hs : ρ₁.toDigraph.IsSource s), ρ₂ = inFlip ρ₁ s hs := by
  refine ⟨fun ⟨s, hs, hadj⟩ ↦ ⟨s, hs, ?_⟩, fun ⟨s, hs, h⟩ ↦ h ▸ inFlipStep_inFlip ρ₁ s hs⟩
  ext u v; exact (hadj u v).trans (inFlip_toDigraph_adj ρ₁ s hs u v).symm

/-- Perform a sink-to-source *outflip* on `ρ` at a sink `t`, reversing all arcs into `t`. -/
def outFlip (ρ : G.AcyclicOrientation) (t : V) (ht : ρ.toDigraph.IsSink t) :
    G.AcyclicOrientation :=
  (inFlip ρ.reverse t (by simpa only [reverse_toDigraph, Digraph.isSource_reverse_iff])).reverse

lemma outFlip_def (ρ : G.AcyclicOrientation) (t : V) (ht : ρ.toDigraph.IsSink t) :
    outFlip ρ t ht =
      (inFlip ρ.reverse t
        (by simpa only [reverse_toDigraph, Digraph.isSource_reverse_iff])).reverse := by
  rw [outFlip]

@[simp, grind =]
lemma outFlip_toDigraph_adj (ρ : G.AcyclicOrientation) (t : V) (ht : ρ.toDigraph.IsSink t)
    (u v : V) :
    (outFlip ρ t ht).toDigraph.Adj u v ↔
      (u = t ∧ ρ.toDigraph.Adj v t) ∨ (u ≠ t ∧ v ≠ t ∧ ρ.toDigraph.Adj u v) := by
  rw [outFlip_def]; simp only [reverse_toDigraph, Digraph.reverse_adj, inFlip_toDigraph_adj]; tauto

@[simp]
lemma isSource_outFlip (ρ : G.AcyclicOrientation) (t : V) (ht : ρ.toDigraph.IsSink t) :
    (outFlip ρ t ht).toDigraph.IsSource t := by
  rw [Digraph.isSource_iff]; intro u hu
  rcases (outFlip_toDigraph_adj ρ t ht u t).mp hu with ⟨hut, htt⟩ | ⟨-, hnt, -⟩
  · subst hut; exact ρ.ne_of_adj htt rfl
  · exact hnt rfl

lemma isSink_outFlip_of_isSink (ρ : G.AcyclicOrientation) (t : V) (ht : ρ.toDigraph.IsSink t)
    {s : V} (hne : s ≠ t) (hs : ρ.toDigraph.IsSink s) :
    (outFlip ρ t ht).toDigraph.IsSink s := by
  rw [Digraph.isSink_iff]; intro w hw
  rcases (outFlip_toDigraph_adj ρ t ht s w).mp hw with ⟨hst, -⟩ | ⟨-, -, hsw⟩
  · exact hne hst
  · exact hs w hsw

lemma reverse_inFlip (ρ : G.AcyclicOrientation) (s : V) (hs : ρ.toDigraph.IsSource s) :
    (inFlip ρ s hs).reverse =
      outFlip ρ.reverse s (by simpa only [reverse_toDigraph, Digraph.isSink_reverse_iff]) := by
  ext u v
  simp only [reverse_toDigraph, Digraph.reverse_adj, outFlip_toDigraph_adj, inFlip_toDigraph_adj]
  tauto

lemma reverse_outFlip (ρ : G.AcyclicOrientation) (t : V) (ht : ρ.toDigraph.IsSink t) :
    (outFlip ρ t ht).reverse =
      inFlip ρ.reverse t (by simpa only [reverse_toDigraph, Digraph.isSource_reverse_iff]) := by
  rw [outFlip_def, reverse_reverse]

@[simp]
lemma inFlip_outFlip (ρ : G.AcyclicOrientation) (t : V) (ht : ρ.toDigraph.IsSink t) :
    inFlip (outFlip ρ t ht) t (isSource_outFlip ρ t ht) = ρ := by
  ext u v; rw [inFlip_toDigraph_adj, outFlip_toDigraph_adj]
  constructor
  · rintro (⟨rfl, htu⟩ | ⟨hut, hvt, huv⟩)
    · rcases htu with ⟨_, hvt⟩ | ⟨htt, -⟩ <;> [exact hvt; exact (htt rfl).elim]
    · rcases huv with ⟨rfl, _⟩ | ⟨_, _, huv⟩ <;> [exact (hut rfl).elim; exact huv]
  · intro huv
    by_cases hvt : v = t
    · subst hvt; simp [huv]
    · by_cases hut : u = t
      · subst hut; exact (ht _ huv).elim
      · simp [hvt, hut, huv]

@[simp]
lemma outFlip_inFlip (ρ : G.AcyclicOrientation) (s : V) (hs : ρ.toDigraph.IsSource s) :
    outFlip (inFlip ρ s hs) s (isSink_inFlip ρ s hs) = ρ := by
  ext u v; rw [outFlip_toDigraph_adj, inFlip_toDigraph_adj]
  constructor
  · rintro (⟨rfl, hsv⟩ | ⟨hus, hvs, huv⟩)
    · rcases hsv with ⟨_, hsu⟩ | ⟨_, huu, _⟩ <;> [exact hsu; exact (huu rfl).elim]
    · rcases huv with ⟨rfl, _⟩ | ⟨_, _, huv⟩ <;> [exact (hvs rfl).elim; exact huv]
  · intro huv
    by_cases hus : u = s
    · subst hus; simp [huv]
    · by_cases hvs : v = s
      · subst hvs; exact (hs _ huv).elim
      · simp [hus, hvs, huv]

/-- One-step sink-to-source outflip relation `OutFlipStep ρ₁ ρ₂`, defined as `InFlipStep ρ₂ ρ₁`.
-/
@[expose] def OutFlipStep (ρ₁ ρ₂ : G.AcyclicOrientation) : Prop := InFlipStep ρ₂ ρ₁

lemma outFlipStep_def (ρ₁ ρ₂ : G.AcyclicOrientation) : OutFlipStep ρ₁ ρ₂ = InFlipStep ρ₂ ρ₁ := rfl

lemma outFlipStep_outFlip (ρ : G.AcyclicOrientation) (t : V) (ht : ρ.toDigraph.IsSink t) :
    OutFlipStep ρ (outFlip ρ t ht) :=
  inFlipStep_iff_exists_inFlip.mpr ⟨t, isSource_outFlip ρ t ht, (inFlip_outFlip ρ t ht).symm⟩

/-- `OutFlipStep ρ₁ ρ₂` holds iff `ρ₂ = outFlip ρ₁ t ht` for some sink `t` of `ρ₁`. -/
theorem outFlipStep_iff_exists_outFlip {ρ₁ ρ₂ : G.AcyclicOrientation} :
    OutFlipStep ρ₁ ρ₂ ↔ ∃ (t : V) (ht : ρ₁.toDigraph.IsSink t), ρ₂ = outFlip ρ₁ t ht := by
  constructor
  · intro h; obtain ⟨t, ht, h1⟩ := inFlipStep_iff_exists_inFlip.mp h
    refine ⟨t, h1 ▸ isSink_inFlip ρ₂ t ht, ?_⟩; subst h1; exact (outFlip_inFlip ρ₂ t ht).symm
  · rintro ⟨t, ht, rfl⟩; exact outFlipStep_outFlip ρ₁ t ht

/-- Adjacency characterization of `OutFlipStep`. -/
theorem outFlipStep_iff_adj {ρ₁ ρ₂ : G.AcyclicOrientation} :
    OutFlipStep ρ₁ ρ₂ ↔ ∃ t : V, ρ₁.toDigraph.IsSink t ∧ ∀ u v : V, ρ₂.toDigraph.Adj u v ↔
      ((u = t ∧ ρ₁.toDigraph.Adj v t) ∨ (u ≠ t ∧ v ≠ t ∧ ρ₁.toDigraph.Adj u v)) := by
  rw [outFlipStep_iff_exists_outFlip]; constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, ht, fun u v ↦ outFlip_toDigraph_adj ρ₁ t ht u v⟩
  · rintro ⟨t, ht, hadj⟩; refine ⟨t, ht, ?_⟩; ext u v
    exact (hadj u v).trans (outFlip_toDigraph_adj ρ₁ t ht u v).symm

@[simp]
lemma inFlipStep_reverse_iff {ρ₁ ρ₂ : G.AcyclicOrientation} :
    InFlipStep ρ₁.reverse ρ₂.reverse ↔ OutFlipStep ρ₁ ρ₂ := by
  rw [inFlipStep_iff_exists_inFlip, outFlipStep_iff_exists_outFlip]; constructor
  · rintro ⟨s, hs, hrev⟩
    refine ⟨s, by simpa only [reverse_toDigraph, Digraph.isSource_reverse_iff] using hs, ?_⟩
    simpa only [reverse_reverse, reverse_inFlip] using congrArg reverse hrev
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, by simpa only [reverse_toDigraph, Digraph.isSource_reverse_iff],
      reverse_outFlip ρ₁ t ht⟩

@[simp]
lemma outFlipStep_reverse_iff {ρ₁ ρ₂ : G.AcyclicOrientation} :
    OutFlipStep ρ₁.reverse ρ₂.reverse ↔ InFlipStep ρ₁ ρ₂ := by
  simpa only [reverse_reverse] using
    (inFlipStep_reverse_iff (ρ₁ := ρ₁.reverse) (ρ₂ := ρ₂.reverse)).symm

/-- One-step flip relation: either an inflip at a source or an outflip at a sink. -/
def FlipStep (ρ₁ ρ₂ : G.AcyclicOrientation) : Prop := InFlipStep ρ₁ ρ₂ ∨ OutFlipStep ρ₁ ρ₂

lemma flipStep_def (ρ₁ ρ₂ : G.AcyclicOrientation) :
    FlipStep ρ₁ ρ₂ = (InFlipStep ρ₁ ρ₂ ∨ OutFlipStep ρ₁ ρ₂) := by rw [FlipStep]

@[simp, grind =] lemma flipStep_iff {ρ₁ ρ₂ : G.AcyclicOrientation} :
    FlipStep ρ₁ ρ₂ ↔ InFlipStep ρ₁ ρ₂ ∨ OutFlipStep ρ₁ ρ₂ := Iff.rfl

lemma FlipStep.symm {ρ₁ ρ₂ : G.AcyclicOrientation} (h : FlipStep ρ₁ ρ₂) : FlipStep ρ₂ ρ₁ :=
  h.elim Or.inr Or.inl

lemma flipStep_reverse_iff {ρ₁ ρ₂ : G.AcyclicOrientation} :
    FlipStep ρ₁.reverse ρ₂.reverse ↔ FlipStep ρ₁ ρ₂ := by
  simp only [flipStep_iff, inFlipStep_reverse_iff, outFlipStep_reverse_iff, or_comm]

/-- Flip equivalence on `G.AcyclicOrientation`: the reflexive-transitive closure of `FlipStep`. -/
@[expose] def FlipEquiv (ρ₁ ρ₂ : G.AcyclicOrientation) : Prop :=
  Relation.ReflTransGen FlipStep ρ₁ ρ₂

lemma flipEquiv_def (ρ₁ ρ₂ : G.AcyclicOrientation) :
    FlipEquiv ρ₁ ρ₂ = Relation.ReflTransGen FlipStep ρ₁ ρ₂ := rfl

@[refl] lemma FlipEquiv.refl (ρ : G.AcyclicOrientation) : FlipEquiv ρ ρ := ReflTransGen.refl

lemma FlipEquiv.single {ρ₁ ρ₂ : G.AcyclicOrientation} (h : FlipStep ρ₁ ρ₂) : FlipEquiv ρ₁ ρ₂ :=
  ReflTransGen.single h

lemma FlipEquiv.of_inFlipStep {ρ₁ ρ₂ : G.AcyclicOrientation} (h : InFlipStep ρ₁ ρ₂) :
    FlipEquiv ρ₁ ρ₂ := .single (.inl h)

lemma FlipEquiv.of_outFlipStep {ρ₁ ρ₂ : G.AcyclicOrientation} (h : OutFlipStep ρ₁ ρ₂) :
    FlipEquiv ρ₁ ρ₂ := .single (.inr h)

@[trans] lemma FlipEquiv.trans {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation}
    (h₁ : FlipEquiv ρ₁ ρ₂) (h₂ : FlipEquiv ρ₂ ρ₃) : FlipEquiv ρ₁ ρ₃ :=
  ReflTransGen.trans h₁ h₂

@[symm] lemma FlipEquiv.symm {ρ₁ ρ₂ : G.AcyclicOrientation} (h : FlipEquiv ρ₁ ρ₂) :
    FlipEquiv ρ₂ ρ₁ := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact (FlipEquiv.single hstep.symm).trans ih

/-- `FlipEquiv` is an equivalence relation on `G.AcyclicOrientation`. -/
theorem equivalence_flipEquiv : Equivalence (FlipEquiv (G := G)) :=
  ⟨FlipEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

@[simp] lemma flipEquiv_reverse_iff {ρ₁ ρ₂ : G.AcyclicOrientation} :
    FlipEquiv ρ₁.reverse ρ₂.reverse ↔ FlipEquiv ρ₁ ρ₂ := by
  have hfwd : ∀ {α β : G.AcyclicOrientation}, FlipEquiv α β → FlipEquiv α.reverse β.reverse :=
    fun h ↦ by
      induction h with
      | refl => exact .refl _
      | tail _ hstep ih => exact ih.trans (.single (flipStep_reverse_iff.mpr hstep))
  exact ⟨fun h ↦ by simpa only [reverse_reverse] using hfwd h, hfwd⟩

/-- Reachability by a finite sequence of inflips. -/
@[expose] def InFlipReachable (ρ₁ ρ₂ : G.AcyclicOrientation) : Prop :=
  Relation.ReflTransGen InFlipStep ρ₁ ρ₂

/-- Reachability by a finite sequence of outflips. -/
@[expose] def OutFlipReachable (ρ₁ ρ₂ : G.AcyclicOrientation) : Prop :=
  Relation.ReflTransGen OutFlipStep ρ₁ ρ₂

lemma InFlipReachable.refl (ρ : G.AcyclicOrientation) : InFlipReachable ρ ρ := ReflTransGen.refl

lemma InFlipReachable.single {ρ₁ ρ₂ : G.AcyclicOrientation} (h : InFlipStep ρ₁ ρ₂) :
    InFlipReachable ρ₁ ρ₂ := ReflTransGen.single h

lemma InFlipReachable.trans {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation}
    (h₁ : InFlipReachable ρ₁ ρ₂) (h₂ : InFlipReachable ρ₂ ρ₃) : InFlipReachable ρ₁ ρ₃ :=
  ReflTransGen.trans h₁ h₂

lemma InFlipReachable.flipEquiv {ρ₁ ρ₂ : G.AcyclicOrientation} (h : InFlipReachable ρ₁ ρ₂) :
    FlipEquiv ρ₁ ρ₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans (.of_inFlipStep hstep)

lemma OutFlipReachable.refl (ρ : G.AcyclicOrientation) : OutFlipReachable ρ ρ := ReflTransGen.refl

lemma OutFlipReachable.single {ρ₁ ρ₂ : G.AcyclicOrientation} (h : OutFlipStep ρ₁ ρ₂) :
    OutFlipReachable ρ₁ ρ₂ := ReflTransGen.single h

lemma OutFlipReachable.trans {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation}
    (h₁ : OutFlipReachable ρ₁ ρ₂) (h₂ : OutFlipReachable ρ₂ ρ₃) : OutFlipReachable ρ₁ ρ₃ :=
  ReflTransGen.trans h₁ h₂

lemma OutFlipReachable.flipEquiv {ρ₁ ρ₂ : G.AcyclicOrientation} (h : OutFlipReachable ρ₁ ρ₂) :
    FlipEquiv ρ₁ ρ₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans (.of_outFlipStep hstep)

@[simp] lemma inFlipReachable_reverse_iff {ρ₁ ρ₂ : G.AcyclicOrientation} :
    InFlipReachable ρ₁.reverse ρ₂.reverse ↔ OutFlipReachable ρ₁ ρ₂ := by
  have hfwd : ∀ {α β : G.AcyclicOrientation},
      OutFlipReachable α β → InFlipReachable α.reverse β.reverse := fun h ↦ by
    induction h with
    | refl => exact .refl _
    | tail _ hstep ih => exact ih.trans (.single (inFlipStep_reverse_iff.mpr hstep))
  have hbwd : ∀ {α β : G.AcyclicOrientation},
      InFlipReachable α β → OutFlipReachable α.reverse β.reverse := fun h ↦ by
    induction h with
    | refl => exact .refl _
    | tail _ hstep ih => exact ih.trans (.single (outFlipStep_reverse_iff.mpr hstep))
  exact ⟨fun h ↦ by simpa only [reverse_reverse] using hbwd h, hfwd⟩

@[simp] lemma outFlipReachable_reverse_iff {ρ₁ ρ₂ : G.AcyclicOrientation} :
    OutFlipReachable ρ₁.reverse ρ₂.reverse ↔ InFlipReachable ρ₁ ρ₂ := by
  simpa only [reverse_reverse] using
    (inFlipReachable_reverse_iff (ρ₁ := ρ₁.reverse) (ρ₂ := ρ₂.reverse)).symm

/-- Reachability from `ρ₁` to `ρ₂` in at most `k` inflips. -/
inductive InFlipReachableLe : ℕ → G.AcyclicOrientation → G.AcyclicOrientation → Prop
  | refl (k : ℕ) (ρ : G.AcyclicOrientation) : InFlipReachableLe k ρ ρ
  | step {k : ℕ} {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation} :
      InFlipStep ρ₁ ρ₂ → InFlipReachableLe k ρ₂ ρ₃ → InFlipReachableLe (k + 1) ρ₁ ρ₃

/-- Reachability from `ρ₁` to `ρ₂` in at most `k` outflips. -/
@[expose] def OutFlipReachableLe (k : ℕ) (ρ₁ ρ₂ : G.AcyclicOrientation) : Prop :=
  InFlipReachableLe k ρ₁.reverse ρ₂.reverse

lemma InFlipReachableLe.mono {k m : ℕ} (hkm : k ≤ m) {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : InFlipReachableLe k ρ₁ ρ₂) : InFlipReachableLe m ρ₁ ρ₂ := by
  induction h generalizing m with
  | refl => exact .refl m _
  | step hab _ ih => cases m with | zero => omega | succ m' => exact .step hab (ih (by omega))

lemma InFlipReachableLe.inFlipReachable {k : ℕ} {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : InFlipReachableLe k ρ₁ ρ₂) : InFlipReachable ρ₁ ρ₂ := by
  induction h with
  | refl => exact .refl _
  | step h12 _ ih => exact (InFlipReachable.single h12).trans ih

lemma OutFlipReachableLe.refl (k : ℕ) (ρ : G.AcyclicOrientation) : OutFlipReachableLe k ρ ρ :=
  InFlipReachableLe.refl k ρ.reverse

lemma OutFlipReachableLe.step {k : ℕ} {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation}
    (h12 : OutFlipStep ρ₁ ρ₂) (h23 : OutFlipReachableLe k ρ₂ ρ₃) :
    OutFlipReachableLe (k + 1) ρ₁ ρ₃ := InFlipReachableLe.step (inFlipStep_reverse_iff.mpr h12) h23

lemma OutFlipReachableLe.mono {k m : ℕ} (hkm : k ≤ m) {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : OutFlipReachableLe k ρ₁ ρ₂) : OutFlipReachableLe m ρ₁ ρ₂ := InFlipReachableLe.mono hkm h

lemma OutFlipReachableLe.outFlipReachable {k : ℕ} {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : OutFlipReachableLe k ρ₁ ρ₂) : OutFlipReachable ρ₁ ρ₂ :=
  inFlipReachable_reverse_iff.mp (InFlipReachableLe.inFlipReachable h)

@[simp] lemma inFlipReachableLe_reverse_iff {k : ℕ} {ρ₁ ρ₂ : G.AcyclicOrientation} :
    InFlipReachableLe k ρ₁.reverse ρ₂.reverse ↔ OutFlipReachableLe k ρ₁ ρ₂ := Iff.rfl

/-- Reachability from `ρ₁` to `ρ₂` in exactly `k` inflips. -/
inductive InFlipReachableExact : ℕ → G.AcyclicOrientation → G.AcyclicOrientation → Prop
  | zero (ρ : G.AcyclicOrientation) : InFlipReachableExact 0 ρ ρ
  | step {k : ℕ} {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation} :
      InFlipStep ρ₁ ρ₂ → InFlipReachableExact k ρ₂ ρ₃ → InFlipReachableExact (k + 1) ρ₁ ρ₃

/-- Reachability from `ρ₁` to `ρ₂` in exactly `k` outflips. -/
@[expose] def OutFlipReachableExact (k : ℕ) (ρ₁ ρ₂ : G.AcyclicOrientation) : Prop :=
  InFlipReachableExact k ρ₁.reverse ρ₂.reverse

lemma InFlipReachableExact.le {k : ℕ} {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : InFlipReachableExact k ρ₁ ρ₂) : InFlipReachableLe k ρ₁ ρ₂ := by
  induction h with | zero => exact .refl 0 _ | step h12 _ ih => exact .step h12 ih

lemma InFlipReachableExact.add {m n : ℕ} {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation}
    (h₁ : InFlipReachableExact m ρ₁ ρ₂) (h₂ : InFlipReachableExact n ρ₂ ρ₃) :
    InFlipReachableExact (m + n) ρ₁ ρ₃ := by
  induction h₁ with
  | zero => simpa using h₂
  | step hstep _ ih => rw [Nat.add_right_comm]; exact .step hstep (ih h₂)

lemma InFlipReachableExact.concat {k : ℕ} {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation}
    (h₁ : InFlipReachableExact k ρ₁ ρ₂) (h₂ : InFlipStep ρ₂ ρ₃) :
    InFlipReachableExact (k + 1) ρ₁ ρ₃ := h₁.add (.step h₂ (.zero ρ₃))

lemma OutFlipReachableExact.zero (ρ : G.AcyclicOrientation) : OutFlipReachableExact 0 ρ ρ :=
  InFlipReachableExact.zero ρ.reverse

lemma OutFlipReachableExact.step {k : ℕ} {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation}
    (h12 : OutFlipStep ρ₁ ρ₂) (h23 : OutFlipReachableExact k ρ₂ ρ₃) :
    OutFlipReachableExact (k + 1) ρ₁ ρ₃ :=
  InFlipReachableExact.step (inFlipStep_reverse_iff.mpr h12) h23

lemma OutFlipReachableExact.le {k : ℕ} {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : OutFlipReachableExact k ρ₁ ρ₂) : OutFlipReachableLe k ρ₁ ρ₂ := InFlipReachableExact.le h

lemma OutFlipReachableExact.add {m n : ℕ} {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation}
    (h₁ : OutFlipReachableExact m ρ₁ ρ₂) (h₂ : OutFlipReachableExact n ρ₂ ρ₃) :
    OutFlipReachableExact (m + n) ρ₁ ρ₃ := InFlipReachableExact.add h₁ h₂

lemma OutFlipReachableExact.concat {k : ℕ} {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation}
    (h₁ : OutFlipReachableExact k ρ₁ ρ₂) (h₂ : OutFlipStep ρ₂ ρ₃) :
    OutFlipReachableExact (k + 1) ρ₁ ρ₃ :=
  InFlipReachableExact.concat h₁ (inFlipStep_reverse_iff.mpr h₂)

@[simp] lemma inFlipReachableExact_reverse_iff {k : ℕ} {ρ₁ ρ₂ : G.AcyclicOrientation} :
    InFlipReachableExact k ρ₁.reverse ρ₂.reverse ↔ OutFlipReachableExact k ρ₁ ρ₂ := Iff.rfl

/-- Extract an explicit `(k + 1)`-element chain realizing `InFlipReachableExact k ρ₁ ρ₂`. -/
theorem InFlipReachableExact.exists_seq {k : ℕ} {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : InFlipReachableExact k ρ₁ ρ₂) :
    ∃ ρs : Fin (k + 1) → G.AcyclicOrientation,
      ρs 0 = ρ₁ ∧ ρs (Fin.last k) = ρ₂ ∧ ∀ i : Fin k, InFlipStep (ρs i.castSucc) (ρs i.succ) := by
  induction h with
  | zero ρ => exact ⟨fun _ ↦ ρ, rfl, rfl, fun i ↦ i.elim0⟩
  | @step m α β γ hab _ ih =>
    obtain ⟨ρs, h0, hlast, hsteps⟩ := ih
    refine ⟨Fin.cons α ρs, Fin.cons_zero _ _, ?_, fun i ↦ ?_⟩
    · rw [← Fin.succ_last, Fin.cons_succ, hlast]
    · cases i using Fin.cases with
      | zero => simpa [h0] using hab
      | succ j => simpa using hsteps j

/-- Extract an explicit `(k + 1)`-element chain realizing `OutFlipReachableExact k ρ₁ ρ₂`. -/
theorem OutFlipReachableExact.exists_seq {k : ℕ} {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : OutFlipReachableExact k ρ₁ ρ₂) :
    ∃ ρs : Fin (k + 1) → G.AcyclicOrientation,
      ρs 0 = ρ₁ ∧ ρs (Fin.last k) = ρ₂ ∧ ∀ i : Fin k, OutFlipStep (ρs i.castSucc) (ρs i.succ) := by
  obtain ⟨ρs, h0, hlast, hsteps⟩ := (inFlipReachableExact_reverse_iff.mpr h).exists_seq
  refine ⟨fun i ↦ (ρs i).reverse, by simp [h0], by simp [hlast], fun i ↦ ?_⟩
  exact inFlipStep_reverse_iff.mp (by simpa only [reverse_reverse] using hsteps i)

/-- Perform a *double-flip* on `ρ` at a nonadjacent source `s` and sink `t`. -/
def doubleFlip (ρ : G.AcyclicOrientation) (s t : V) (hs : ρ.toDigraph.IsSource s)
    (ht : ρ.toDigraph.IsSink t) (hadj : ¬ G.Adj s t) : G.AcyclicOrientation :=
  outFlip (inFlip ρ s hs) t (isSink_inFlip_of_isSink ρ s hs hadj ht)

lemma doubleFlip_def (ρ : G.AcyclicOrientation) (s t : V) (hs : ρ.toDigraph.IsSource s)
    (ht : ρ.toDigraph.IsSink t) (hadj : ¬ G.Adj s t) :
    doubleFlip ρ s t hs ht hadj =
      outFlip (inFlip ρ s hs) t (isSink_inFlip_of_isSink ρ s hs hadj ht) := by
  rw [doubleFlip]

@[simp, grind =]
lemma doubleFlip_toDigraph_adj (ρ : G.AcyclicOrientation) (s t : V) (hs : ρ.toDigraph.IsSource s)
    (ht : ρ.toDigraph.IsSink t) (hadj : ¬ G.Adj s t) (hne : s ≠ t) (u v : V) :
    (doubleFlip ρ s t hs ht hadj).toDigraph.Adj u v ↔
      (v = s ∧ ρ.toDigraph.Adj s u) ∨ (u = t ∧ ρ.toDigraph.Adj v t) ∨
        (u ≠ s ∧ v ≠ s ∧ u ≠ t ∧ v ≠ t ∧ ρ.toDigraph.Adj u v) := by
  rw [doubleFlip_def, outFlip_toDigraph_adj, inFlip_toDigraph_adj, inFlip_toDigraph_adj]
  constructor
  · rintro (⟨rfl, (⟨hst, -⟩ | ⟨_, _, hvt⟩)⟩ | ⟨hut, hvt, (⟨rfl, hsu⟩ | ⟨hus, hvs, huv⟩)⟩)
    · exact (hne hst.symm).elim
    · exact Or.inr (Or.inl ⟨rfl, hvt⟩)
    · exact Or.inl ⟨rfl, hsu⟩
    · exact Or.inr (Or.inr ⟨hus, hvs, hut, hvt, huv⟩)
  · rintro (⟨rfl, hsu⟩ | ⟨rfl, hvt⟩ | ⟨hus, hvs, hut, hvt, huv⟩)
    · exact Or.inr ⟨fun heq ↦ hadj (heq ▸ ρ.adj_of_toDigraph_adj hsu), hne, Or.inl ⟨rfl, hsu⟩⟩
    · exact Or.inl ⟨rfl, Or.inr ⟨fun heq ↦ hadj (heq ▸ ρ.adj_of_toDigraph_adj hvt),
        hne.symm, hvt⟩⟩
    · exact Or.inr ⟨hut, hvt, Or.inr ⟨hus, hvs, huv⟩⟩

lemma isSink_doubleFlip (ρ : G.AcyclicOrientation) (s t : V) (hs : ρ.toDigraph.IsSource s)
    (ht : ρ.toDigraph.IsSink t) (hadj : ¬ G.Adj s t) (hne : s ≠ t) :
    (doubleFlip ρ s t hs ht hadj).toDigraph.IsSink s :=
  isSink_outFlip_of_isSink _ t _ hne (isSink_inFlip ρ s hs)

lemma isSource_doubleFlip (ρ : G.AcyclicOrientation) (s t : V) (hs : ρ.toDigraph.IsSource s)
    (ht : ρ.toDigraph.IsSink t) (hadj : ¬ G.Adj s t) :
    (doubleFlip ρ s t hs ht hadj).toDigraph.IsSource t := isSource_outFlip _ t _

/-- One-step double-flip relation: flipping a nonadjacent source `s` and sink `t`. -/
@[expose] def DoubleFlipStep (ρ₁ ρ₂ : G.AcyclicOrientation) : Prop :=
  ∃ s t : V, ρ₁.toDigraph.IsSource s ∧ ρ₁.toDigraph.IsSink t ∧ ¬ G.Adj s t ∧ s ≠ t ∧
    ∃ ρ_mid, InFlipStep ρ₁ ρ_mid ∧ OutFlipStep ρ_mid ρ₂

lemma doubleFlipStep_def (ρ₁ ρ₂ : G.AcyclicOrientation) :
    DoubleFlipStep ρ₁ ρ₂ = (∃ s t : V, ρ₁.toDigraph.IsSource s ∧ ρ₁.toDigraph.IsSink t ∧
      ¬ G.Adj s t ∧ s ≠ t ∧ ∃ ρ_mid, InFlipStep ρ₁ ρ_mid ∧ OutFlipStep ρ_mid ρ₂) := rfl

lemma doubleFlipStep_of_doubleFlip (ρ : G.AcyclicOrientation) (s t : V)
    (hs : ρ.toDigraph.IsSource s) (ht : ρ.toDigraph.IsSink t) (hadj : ¬ G.Adj s t)
    (hne : s ≠ t) : DoubleFlipStep ρ (doubleFlip ρ s t hs ht hadj) :=
  ⟨s, t, hs, ht, hadj, hne, inFlip ρ s hs, inFlipStep_inFlip ρ s hs, outFlipStep_outFlip _ t _⟩

/-- Every `DoubleFlipStep ρ₁ ρ₂` satisfies `ρ₁ = ρ₂` or equals `doubleFlip ρ₁ s' t' ...`. -/
theorem DoubleFlipStep.eq_or_exists_doubleFlip {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : DoubleFlipStep ρ₁ ρ₂) :
    ρ₁ = ρ₂ ∨ ∃ (s' t' : V) (hs' : ρ₁.toDigraph.IsSource s') (ht' : ρ₁.toDigraph.IsSink t')
      (hadj' : ¬ G.Adj s' t') (_ : s' ≠ t'), ρ₂ = doubleFlip ρ₁ s' t' hs' ht' hadj' := by
  obtain ⟨-, -, -, -, -, -, ρ_mid, h1, h2⟩ := h
  obtain ⟨s', hs', rfl⟩ := inFlipStep_iff_exists_inFlip.mp h1
  obtain ⟨t', ht', rfl⟩ := outFlipStep_iff_exists_outFlip.mp h2
  by_cases hst : s' = t'
  · subst hst; exact Or.inl (outFlip_inFlip ρ₁ s' hs').symm
  · have hadj : ¬ G.Adj s' t' := fun hadjG ↦
      ht' s' ((inFlip_toDigraph_adj ρ₁ s' hs' t' s').mpr
        (Or.inl ⟨rfl, (ρ₁.adj_iff_or_rev.mp hadjG).resolve_right (hs' t')⟩))
    have hsink : ρ₁.toDigraph.IsSink t' := fun w hw ↦
      ht' w ((inFlip_toDigraph_adj ρ₁ s' hs' t' w).mpr
        (Or.inr ⟨Ne.symm hst, fun hweq ↦ hs' t' (hweq ▸ hw), hw⟩))
    exact Or.inr ⟨s', t', hs', hsink, hadj, hst, rfl⟩

lemma DoubleFlipStep.symm {ρ₁ ρ₂ : G.AcyclicOrientation} (h : DoubleFlipStep ρ₁ ρ₂) :
    DoubleFlipStep ρ₂ ρ₁ := by
  rcases h.eq_or_exists_doubleFlip with rfl | ⟨s', t', hs', ht', hadj', hne', rfl⟩
  · exact h
  · exact ⟨t', s', isSource_doubleFlip ρ₁ s' t' hs' ht' hadj',
      isSink_doubleFlip ρ₁ s' t' hs' ht' hadj' hne', fun hadjts ↦ hadj' hadjts.symm, hne'.symm,
      inFlip ρ₁ s' hs',
      outFlipStep_outFlip (inFlip ρ₁ s' hs') t' (isSink_inFlip_of_isSink ρ₁ s' hs' hadj' ht'),
      inFlipStep_inFlip ρ₁ s' hs'⟩

lemma DoubleFlipStep.flipEquiv {ρ₁ ρ₂ : G.AcyclicOrientation} (h : DoubleFlipStep ρ₁ ρ₂) :
    FlipEquiv ρ₁ ρ₂ := by
  obtain ⟨-, -, -, -, -, -, ρ_mid, h1, h2⟩ := h
  exact (FlipEquiv.of_inFlipStep h1).trans (.of_outFlipStep h2)

/-- Double-flip equivalence: the reflexive-transitive closure of `DoubleFlipStep`. -/
@[expose] def DoubleFlipEquiv (ρ₁ ρ₂ : G.AcyclicOrientation) : Prop :=
  Relation.ReflTransGen DoubleFlipStep ρ₁ ρ₂

lemma doubleFlipEquiv_def (ρ₁ ρ₂ : G.AcyclicOrientation) :
    DoubleFlipEquiv ρ₁ ρ₂ = Relation.ReflTransGen DoubleFlipStep ρ₁ ρ₂ := rfl

@[refl] lemma DoubleFlipEquiv.refl (ρ : G.AcyclicOrientation) : DoubleFlipEquiv ρ ρ :=
  ReflTransGen.refl

lemma DoubleFlipEquiv.single {ρ₁ ρ₂ : G.AcyclicOrientation} (h : DoubleFlipStep ρ₁ ρ₂) :
    DoubleFlipEquiv ρ₁ ρ₂ := ReflTransGen.single h

@[trans] lemma DoubleFlipEquiv.trans {ρ₁ ρ₂ ρ₃ : G.AcyclicOrientation}
    (h₁ : DoubleFlipEquiv ρ₁ ρ₂) (h₂ : DoubleFlipEquiv ρ₂ ρ₃) : DoubleFlipEquiv ρ₁ ρ₃ :=
  ReflTransGen.trans h₁ h₂

@[symm] lemma DoubleFlipEquiv.symm {ρ₁ ρ₂ : G.AcyclicOrientation} (h : DoubleFlipEquiv ρ₁ ρ₂) :
    DoubleFlipEquiv ρ₂ ρ₁ := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact (DoubleFlipEquiv.single hstep.symm).trans ih

/-- `DoubleFlipEquiv` is an equivalence relation on `G.AcyclicOrientation`. -/
theorem equivalence_doubleFlipEquiv : Equivalence (DoubleFlipEquiv (G := G)) :=
  ⟨DoubleFlipEquiv.refl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- Every pair of double-flip equivalent orientations is flip equivalent. -/
theorem DoubleFlipEquiv.flipEquiv {ρ₁ ρ₂ : G.AcyclicOrientation} (h : DoubleFlipEquiv ρ₁ ρ₂) :
    FlipEquiv ρ₁ ρ₂ := by
  induction h with
  | refl => exact .refl _
  | tail _ hstep ih => exact ih.trans hstep.flipEquiv

end Flips

section LinearExtensions

variable {V : Type*} {G : SimpleGraph V}

/-- A bijection `σ : Fin n ≃ V` is a *linear extension* of `ρ` if it induces a linear
extension of `ρ.InducedPoset`. -/
def IsLinearExtensionOf {n : ℕ} (ρ : G.AcyclicOrientation) (σ : Fin n ≃ V) : Prop :=
  (σ.trans (InducedPoset.equivVertex ρ).symm).IsLinearExtension

lemma isLinearExtensionOf_def {n : ℕ} (ρ : G.AcyclicOrientation) (σ : Fin n ≃ V) :
    IsLinearExtensionOf ρ σ = (σ.trans (InducedPoset.equivVertex ρ).symm).IsLinearExtension := by
  rw [IsLinearExtensionOf]

@[simp, grind =]
lemma isLinearExtensionOf_iff_adj_lt {n : ℕ} {ρ : G.AcyclicOrientation} {σ : Fin n ≃ V} :
    IsLinearExtensionOf ρ σ ↔ ∀ ⦃u v : V⦄, ρ.toDigraph.Adj u v → σ.symm u < σ.symm v := by
  rw [isLinearExtensionOf_def, Equiv.isLinearExtension_iff_strictMono_symm]
  constructor
  · intro h u v huv; simpa [Equiv.symm_trans_apply] using h (InducedPoset.mk_lt_mk_of_adj huv)
  · intro h x y hxy
    have haux : ∀ {u v : V}, TransGen ρ.toDigraph.Adj u v → σ.symm u < σ.symm v := by
      intro u v htr
      induction htr with
      | single hadj => exact h hadj
      | tail _ hadj ih => exact ih.trans (h hadj)
    simpa [Equiv.symm_trans_apply] using haux (InducedPoset.lt_iff.mp hxy)

/-- The set of all linear extensions `σ : Fin n ≃ V` of `ρ`. -/
def linearExtensionSet {n : ℕ} (ρ : G.AcyclicOrientation) : Set (Fin n ≃ V) :=
  {σ | IsLinearExtensionOf ρ σ}

@[simp, grind =] lemma mem_linearExtensionSet_iff {n : ℕ} {ρ : G.AcyclicOrientation}
    {σ : Fin n ≃ V} : σ ∈ linearExtensionSet ρ ↔ IsLinearExtensionOf ρ σ := Iff.rfl

/-- The union of the linear extension sets over the double-flip equivalence class of `ρ`. -/
def doubleFlipLinearExtensionSet {n : ℕ} (ρ : G.AcyclicOrientation) : Set (Fin n ≃ V) :=
  ⋃ (ρ' : G.AcyclicOrientation) (_ : DoubleFlipEquiv ρ ρ'), linearExtensionSet ρ'

@[grind =] lemma mem_doubleFlipLinearExtensionSet_iff {n : ℕ} {ρ : G.AcyclicOrientation}
    {σ : Fin n ≃ V} :
    σ ∈ doubleFlipLinearExtensionSet ρ ↔
      ∃ ρ', DoubleFlipEquiv ρ ρ' ∧ IsLinearExtensionOf ρ' σ := by
  simp only [doubleFlipLinearExtensionSet, Set.mem_iUnion, mem_linearExtensionSet_iff, exists_prop]

/-- Every bijection `σ : Fin n ≃ V` is a linear extension of `ofEquivFin G σ.symm`. -/
theorem ofEquivFin_symm_isLinearExtensionOf {n : ℕ} (σ : Fin n ≃ V) :
    IsLinearExtensionOf (ofEquivFin G σ.symm) σ :=
  isLinearExtensionOf_iff_adj_lt.mpr fun u v huv ↦ ((ofEquivFin_adj_iff G σ.symm u v).mp huv).2

/-- Uniqueness of the acyclic orientation admitting a given linear extension `σ`. -/
theorem unique_ofLinearExtension {n : ℕ} {ρ : G.AcyclicOrientation} {σ : Fin n ≃ V}
    (h : IsLinearExtensionOf ρ σ) : ρ = ofEquivFin G σ.symm := by
  rw [isLinearExtensionOf_iff_adj_lt] at h; ext u v; rw [ofEquivFin_adj_iff]
  refine ⟨fun huv ↦ ⟨ρ.adj_of_toDigraph_adj huv, h huv⟩, fun ⟨hG, hlt⟩ ↦ ?_⟩
  rcases ρ.adj_iff_or_rev.mp hG with huv | hvu
  · exact huv
  · exact (lt_asymm hlt (h hvu)).elim

lemma linearExtensionSet_disjoint_of_ne {n : ℕ} {ρ₁ ρ₂ : G.AcyclicOrientation} (hne : ρ₁ ≠ ρ₂) :
    Disjoint (linearExtensionSet (n := n) ρ₁) (linearExtensionSet ρ₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦
    hne ((unique_ofLinearExtension h1).trans (unique_ofLinearExtension h2).symm)

lemma doubleFlipLinearExtensionSet_eq_of_doubleFlipEquiv {n : ℕ} {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : DoubleFlipEquiv ρ₁ ρ₂) :
    doubleFlipLinearExtensionSet (n := n) ρ₁ = doubleFlipLinearExtensionSet ρ₂ := by
  ext σ; simp only [mem_doubleFlipLinearExtensionSet_iff]
  exact ⟨fun ⟨ρ', h1, hs⟩ ↦ ⟨ρ', h.symm.trans h1, hs⟩,
    fun ⟨ρ', h2, hs⟩ ↦ ⟨ρ', h.trans h2, hs⟩⟩

/-- Every acyclic orientation on a finite graph admits a linear extension `Fin (card V) ≃ V`. -/
theorem exists_isLinearExtensionOf [Fintype V] (ρ : G.AcyclicOrientation) :
    ∃ σ : Fin (Fintype.card V) ≃ V, IsLinearExtensionOf ρ σ := by
  obtain ⟨e, he⟩ := Equiv.exists_isLinearExtension ρ.InducedPoset
  have hcard : Fintype.card V = Fintype.card ρ.InducedPoset :=
    Fintype.card_congr (InducedPoset.equivVertex ρ).symm
  refine ⟨(finCongr hcard).trans (e.trans (InducedPoset.equivVertex ρ)), ?_⟩
  rw [isLinearExtensionOf_iff_adj_lt]
  intro u v huv
  have hlt : e.symm ⟨u⟩ < e.symm ⟨v⟩ := he.symm_lt_of_lt (InducedPoset.mk_lt_mk_of_adj huv)
  rw [Equiv.symm_trans_apply, Equiv.symm_trans_apply, Equiv.symm_trans_apply,
    Equiv.symm_trans_apply]
  exact Fin.lt_def.mpr (Fin.lt_def.mp hlt)

/-- The initial element `σ ⟨0, hn⟩` of any linear extension `σ` of `ρ` is a source of `ρ`. -/
theorem isSource_apply_zero_of_isLinearExtensionOf {n : ℕ} {ρ : G.AcyclicOrientation}
    {σ : Fin n ≃ V} (h : IsLinearExtensionOf ρ σ) (hn : 0 < n) :
    ρ.toDigraph.IsSource (σ ⟨0, hn⟩) := by
  rw [Digraph.isSource_iff]; intro u hu
  have hlt := (isLinearExtensionOf_iff_adj_lt.mp h) hu
  simp only [Equiv.symm_apply_apply, Fin.lt_def] at hlt; omega

/-- The terminal element `σ ⟨n - 1, _⟩` of any linear extension `σ` of `ρ` is a sink of `ρ`. -/
theorem isSink_apply_last_of_isLinearExtensionOf {n : ℕ} {ρ : G.AcyclicOrientation}
    {σ : Fin n ≃ V} (h : IsLinearExtensionOf ρ σ) (hn : 0 < n) :
    ρ.toDigraph.IsSink (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) := by
  rw [Digraph.isSink_iff]; intro w hw
  have hlt := (isLinearExtensionOf_iff_adj_lt.mp h) hw
  simp only [Equiv.symm_apply_apply, Fin.lt_def] at hlt
  have : (σ.symm w).1 < n := (σ.symm w).isLt
  omega

/-- Left cyclic shift `k ↦ (k + 1) mod n` on `Fin n` for `0 < n`. -/
def finRotateLeft (n : ℕ) (hn : 0 < n) : Fin n ≃ Fin n where
  toFun k := ⟨(k.1 + 1) % n, Nat.mod_lt _ hn⟩
  invFun k := ⟨(k.1 + (n - 1)) % n, Nat.mod_lt _ hn⟩
  left_inv k := by
    ext; dsimp; rw [Nat.mod_add_mod]; have hk := k.isLt
    rw [show k.1 + 1 + (n - 1) = k.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  right_inv k := by
    ext; dsimp; rw [Nat.mod_add_mod]; have hk := k.isLt
    rw [show k.1 + (n - 1) + 1 = k.1 + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]

@[simp] lemma finRotateLeft_apply_val (n : ℕ) (hn : 0 < n) (k : Fin n) :
    (finRotateLeft n hn k).1 = (k.1 + 1) % n := by simp [finRotateLeft]

@[simp] lemma finRotateLeft_symm_apply_val (n : ℕ) (hn : 0 < n) (k : Fin n) :
    ((finRotateLeft n hn).symm k).1 = (k.1 + (n - 1)) % n := by simp [finRotateLeft]

lemma finRotateLeft_iterate_apply_val (n : ℕ) (hn : 0 < n) (m : ℕ) (k : Fin n) :
    ((finRotateLeft n hn)^[m] k).1 = (k.1 + m) % n := by
  induction m generalizing k with
  | zero => simp [Nat.mod_eq_of_lt k.isLt]
  | succ m ih =>
    rw [Function.iterate_succ_apply', finRotateLeft_apply_val, ih, Nat.mod_add_mod, add_assoc]

@[simp] lemma finRotateLeft_iterate_self (n : ℕ) (hn : 0 < n) (k : Fin n) :
    (finRotateLeft n hn)^[n] k = k := by
  ext; rw [finRotateLeft_iterate_apply_val, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

private lemma mod_add_sub_one_of_pos {k n : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    (k + (n - 1)) % n = k - 1 := by
  rw [show k + (n - 1) = (k - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

/-- Rotating a linear extension `σ` of `ρ` one step left yields a linear extension of
`inFlip ρ (σ ⟨0, hn⟩) hs`. -/
theorem isLinearExtensionOf_inFlip_rotateLeft {n : ℕ} {ρ : G.AcyclicOrientation}
    {σ : Fin n ≃ V} (h : IsLinearExtensionOf ρ σ) (hn : 0 < n) :
    IsLinearExtensionOf
      (inFlip ρ (σ ⟨0, hn⟩) (isSource_apply_zero_of_isLinearExtensionOf h hn))
      ((finRotateLeft n hn).trans σ) := by
  let s := σ ⟨0, hn⟩
  let hs := isSource_apply_zero_of_isLinearExtensionOf h hn
  have hpos_of_ne : ∀ {x : V}, x ≠ s → 0 < (σ.symm x).1 := fun hxs ↦ by
    by_contra hz
    exact hxs (σ.symm.injective (by
      dsimp [s]; rw [Equiv.symm_apply_apply]; exact Fin.ext (by simp; omega)))
  rw [isLinearExtensionOf_iff_adj_lt] at h ⊢
  intro u v huv
  simp only [Equiv.symm_trans_apply, Fin.lt_def, finRotateLeft_symm_apply_val]
  rcases (inFlip_toDigraph_adj ρ s hs u v).mp huv with ⟨rfl, hsu⟩ | ⟨hus, hvs, huv'⟩
  · have hpos : 0 < (σ.symm u).1 := hpos_of_ne (ρ.ne_of_adj hsu).symm
    have h2 : (σ.symm s).1 = 0 := by dsimp [s]; rw [Equiv.symm_apply_apply]
    rw [mod_add_sub_one_of_pos hpos (σ.symm u).isLt, h2, zero_add,
      Nat.mod_eq_of_lt (Nat.sub_lt hn zero_lt_one)]
    omega
  · have hposu := hpos_of_ne hus
    have hposv := hpos_of_ne hvs
    have hlt : (σ.symm u).1 < (σ.symm v).1 := Fin.lt_def.mp (h huv')
    rw [mod_add_sub_one_of_pos hposu (σ.symm u).isLt,
      mod_add_sub_one_of_pos hposv (σ.symm v).isLt]
    omega

/-- Swapping the first and last positions of a linear extension `σ` of `ρ` yields a linear
extension of `doubleFlip ρ (σ ⟨0, hn⟩) (σ ⟨n - 1, _⟩)`. -/
theorem isLinearExtensionOf_doubleFlip_swap {n : ℕ} {ρ : G.AcyclicOrientation}
    {σ : Fin n ≃ V} (h : IsLinearExtensionOf ρ σ) (hn : 0 < n)
    (hadj : ¬ G.Adj (σ ⟨0, hn⟩) (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩))
    (hne : σ ⟨0, hn⟩ ≠ σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩) :
    IsLinearExtensionOf
      (doubleFlip ρ (σ ⟨0, hn⟩) (σ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩)
        (isSource_apply_zero_of_isLinearExtensionOf h hn)
        (isSink_apply_last_of_isLinearExtensionOf h hn) hadj)
      ((Equiv.swap ⟨0, hn⟩ ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩).trans σ) := by
  let i0 : Fin n := ⟨0, hn⟩
  let i1 : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
  let s := σ i0; let t := σ i1
  let hs := isSource_apply_zero_of_isLinearExtensionOf h hn
  let ht := isSink_apply_last_of_isLinearExtensionOf h hn
  rw [isLinearExtensionOf_iff_adj_lt] at h ⊢
  intro u v huv
  rw [doubleFlip_toDigraph_adj ρ s t hs ht hadj hne u v] at huv
  simp only [Equiv.symm_trans_apply, Equiv.symm_swap, Fin.lt_def]
  have hnot0 : ∀ {x : V}, x ≠ s → σ.symm x ≠ i0 := fun hx heq ↦
    hx (σ.symm.injective (by dsimp [s]; rw [heq, Equiv.symm_apply_apply]))
  have hnot1 : ∀ {x : V}, x ≠ t → σ.symm x ≠ i1 := fun hx heq ↦
    hx (σ.symm.injective (by dsimp [t]; rw [heq, Equiv.symm_apply_apply]))
  rcases huv with ⟨rfl, hsu⟩ | ⟨rfl, hvt⟩ | ⟨hus, hvs, hut, hvt, huv'⟩
  · have hus' : u ≠ s := (ρ.ne_of_adj hsu).symm
    have hut' : u ≠ t := fun heq ↦ by
      dsimp [s, t] at hadj heq; subst heq; exact hadj (ρ.adj_of_toDigraph_adj hsu)
    rw [Equiv.swap_apply_of_ne_of_ne (hnot0 hus') (hnot1 hut'),
      show Equiv.swap i0 i1 (σ.symm s) = i1 by
        dsimp [s]; rw [Equiv.symm_apply_apply, Equiv.swap_apply_left]]
    exact lt_of_le_of_ne (Nat.le_sub_one_of_lt (σ.symm u).isLt)
      (fun heq ↦ hnot1 hut' (Fin.ext heq))
  · have hvt' : v ≠ t := ρ.ne_of_adj hvt
    have hvs' : v ≠ s := fun heq ↦ by
      dsimp [s, t] at hadj heq; subst heq; exact hadj (ρ.adj_of_toDigraph_adj hvt)
    rw [Equiv.swap_apply_of_ne_of_ne (hnot0 hvs') (hnot1 hvt'),
      show Equiv.swap i0 i1 (σ.symm t) = i0 by
        dsimp [t]; rw [Equiv.symm_apply_apply, Equiv.swap_apply_right]]
    have hne0 : (σ.symm v).1 ≠ 0 := fun heq ↦ hnot0 hvs' (Fin.ext heq)
    dsimp [i0]; omega
  · rw [Equiv.swap_apply_of_ne_of_ne (hnot0 hus) (hnot1 hut),
      Equiv.swap_apply_of_ne_of_ne (hnot0 hvs) (hnot1 hvt)]
    exact Fin.lt_def.mp (h huv')

end LinearExtensions

section PretzelPropp

variable {V : Type*} {G : SimpleGraph V}

/-- The number of forward-oriented arcs along a walk `p : G.Walk u v` under `ρ`. -/
noncomputable def walkForwardCount (ρ : G.AcyclicOrientation) :
    ∀ {u v : V}, G.Walk u v → ℕ
  | _, _, .nil => 0
  | x, _, .cons (v := y) _ q => by
      classical exact (if ρ.toDigraph.Adj x y then 1 else 0) + walkForwardCount ρ q

@[simp] lemma walkForwardCount_nil (ρ : G.AcyclicOrientation) (u : V) :
    walkForwardCount ρ (.nil : G.Walk u u) = 0 := by simp [walkForwardCount]

lemma walkForwardCount_cons_of_adj (ρ : G.AcyclicOrientation) {u v w : V} (h : G.Adj u v)
    (q : G.Walk v w) (hρ : ρ.toDigraph.Adj u v) :
    walkForwardCount ρ (.cons h q) = 1 + walkForwardCount ρ q := by
  classical change (if ρ.toDigraph.Adj u v then 1 else 0) + walkForwardCount ρ q = _; simp [hρ]

lemma walkForwardCount_cons_of_not_adj (ρ : G.AcyclicOrientation) {u v w : V} (h : G.Adj u v)
    (q : G.Walk v w) (hρ : ¬ ρ.toDigraph.Adj u v) :
    walkForwardCount ρ (.cons h q) = walkForwardCount ρ q := by
  classical change (if ρ.toDigraph.Adj u v then 1 else 0) + walkForwardCount ρ q = _; simp [hρ]

lemma walkForwardCount_cons (ρ : G.AcyclicOrientation) {u v w : V} (h : G.Adj u v)
    (q : G.Walk v w) [Decidable (ρ.toDigraph.Adj u v)] :
    walkForwardCount ρ (.cons h q) =
      (if ρ.toDigraph.Adj u v then 1 else 0) + walkForwardCount ρ q := by
  by_cases hρ : ρ.toDigraph.Adj u v
  · simp [walkForwardCount_cons_of_adj, hρ]
  · simp [walkForwardCount_cons_of_not_adj, hρ]

@[simp] lemma walkForwardCount_append (ρ : G.AcyclicOrientation) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) :
    walkForwardCount ρ (p.append q) = walkForwardCount ρ p + walkForwardCount ρ q := by
  classical
  induction p with
  | nil => simp
  | cons h _ ih => simp [Walk.cons_append, walkForwardCount_cons, ih, add_assoc]

@[simp] lemma walkForwardCount_copy (ρ : G.AcyclicOrientation) {u v u' v' : V} (p : G.Walk u v)
    (hu : u = u') (hv : v = v') : walkForwardCount ρ (p.copy hu hv) = walkForwardCount ρ p := by
  subst hu hv; rfl

lemma walkForwardCount_add_reverse (ρ : G.AcyclicOrientation) {u v : V} (p : G.Walk u v) :
    walkForwardCount ρ p + walkForwardCount ρ p.reverse = p.length := by
  induction p with
  | nil => simp
  | @cons x y _ h q ih =>
    rw [Walk.reverse_cons, walkForwardCount_append, Walk.length_cons]
    rcases ρ.adj_iff_or_rev.mp h with hxy | hyx
    · rw [walkForwardCount_cons_of_adj _ _ _ hxy, walkForwardCount_cons_of_not_adj _ _ _
        (ρ.not_adj_symm hxy), walkForwardCount_nil]; omega
    · rw [walkForwardCount_cons_of_not_adj _ _ _ (ρ.not_adj_symm hyx),
        walkForwardCount_cons_of_adj _ _ _ hyx, walkForwardCount_nil]; omega

@[simp] lemma walkForwardCount_reverse_orientation (ρ : G.AcyclicOrientation) {u v : V}
    (p : G.Walk u v) : walkForwardCount ρ.reverse p = walkForwardCount ρ p.reverse := by
  classical
  induction p with
  | nil => simp
  | @cons x y _ h q ih =>
    rw [Walk.reverse_cons, walkForwardCount_append, walkForwardCount_cons,
      walkForwardCount_cons, walkForwardCount_nil, add_zero, reverse_toDigraph,
      Digraph.reverse_adj, ih, add_comm]

/-- Telescoping law for `walkForwardCount` along any walk `q : G.Walk u v` under an inflip. -/
theorem inFlip_walkForwardCount_add_ite [DecidableEq V] (ρ : G.AcyclicOrientation) (s : V)
    (hs : ρ.toDigraph.IsSource s) {u v : V} (q : G.Walk u v) :
    walkForwardCount (inFlip ρ s hs) q + (if u = s then 1 else 0) =
      walkForwardCount ρ q + (if v = s then 1 else 0) := by
  induction q with
  | nil => rfl
  | @cons x y _ h q' ih =>
    by_cases hxs : x = s
    · subst hxs
      have hys : y ≠ x := h.ne.symm
      have hxy : ρ.toDigraph.Adj x y := (ρ.adj_iff_or_rev.mp h).resolve_right (hs y)
      have hnot : ¬ (inFlip ρ x hs).toDigraph.Adj x y := by
        rw [inFlip_toDigraph_adj]
        rintro (⟨rfl, -⟩ | ⟨hx, -⟩) <;> [exact hys rfl; exact hx rfl]
      rw [walkForwardCount_cons_of_not_adj _ _ _ hnot, walkForwardCount_cons_of_adj _ _ _ hxy]
      simp only [↓reduceIte, hys] at ih ⊢; omega
    · by_cases hys : y = s
      · subst hys
        have hxy_not : ¬ ρ.toDigraph.Adj x y := hs x
        have hyx : ρ.toDigraph.Adj y x := (ρ.adj_iff_or_rev.mp h).resolve_left hxy_not
        have hxy' : (inFlip ρ y hs).toDigraph.Adj x y :=
          (inFlip_toDigraph_adj ρ y hs x y).mpr (Or.inl ⟨rfl, hyx⟩)
        rw [walkForwardCount_cons_of_adj _ _ _ hxy',
          walkForwardCount_cons_of_not_adj _ _ _ hxy_not]
        simp only [hxs, ↓reduceIte] at ih ⊢; omega
      · have heq : (inFlip ρ s hs).toDigraph.Adj x y ↔ ρ.toDigraph.Adj x y := by
          rw [inFlip_toDigraph_adj]; simp [hxs, hys]
        by_cases hρ : ρ.toDigraph.Adj x y
        · rw [walkForwardCount_cons_of_adj _ _ _ (heq.mpr hρ),
            walkForwardCount_cons_of_adj _ _ _ hρ]
          simp only [hxs, hys, ↓reduceIte] at ih ⊢; omega
        · rw [walkForwardCount_cons_of_not_adj _ _ _ (mt heq.mp hρ),
            walkForwardCount_cons_of_not_adj _ _ _ hρ]
          simp only [hxs, hys, ↓reduceIte] at ih ⊢; omega

/-- Closed walks have identical `walkForwardCount` before and after an inflip step. -/
theorem InFlipStep.walkForwardCount_closed_eq {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : InFlipStep ρ₁ ρ₂) {u : V} (p : G.Walk u u) :
    walkForwardCount ρ₂ p = walkForwardCount ρ₁ p := by
  classical
  obtain ⟨s, hs, rfl⟩ := inFlipStep_iff_exists_inFlip.mp h
  have := inFlip_walkForwardCount_add_ite ρ₁ s hs p; omega

/-- Closed walks have identical `walkForwardCount` before and after an outflip step. -/
theorem OutFlipStep.walkForwardCount_closed_eq {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : OutFlipStep ρ₁ ρ₂) {u : V} (p : G.Walk u u) :
    walkForwardCount ρ₂ p = walkForwardCount ρ₁ p :=
  (InFlipStep.walkForwardCount_closed_eq h p).symm

/-- Closed walks have identical `walkForwardCount` before and after any flip step. -/
theorem FlipStep.walkForwardCount_closed_eq {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : FlipStep ρ₁ ρ₂) {u : V} (p : G.Walk u u) :
    walkForwardCount ρ₂ p = walkForwardCount ρ₁ p :=
  h.elim (fun hi ↦ hi.walkForwardCount_closed_eq p) (fun ho ↦ ho.walkForwardCount_closed_eq p)

/-- Flip-equivalent orientations agree in `walkForwardCount` on every closed walk. -/
theorem FlipEquiv.walkForwardCount_closed_eq {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : FlipEquiv ρ₁ ρ₂) {u : V} (p : G.Walk u u) :
    walkForwardCount ρ₂ p = walkForwardCount ρ₁ p := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact (hstep.walkForwardCount_closed_eq p).trans ih

/-- Double-flip-equivalent orientations agree in `walkForwardCount` on every closed walk. -/
theorem DoubleFlipEquiv.walkForwardCount_closed_eq {ρ₁ ρ₂ : G.AcyclicOrientation}
    (h : DoubleFlipEquiv ρ₁ ρ₂) {u : V} (p : G.Walk u u) :
    walkForwardCount ρ₂ p = walkForwardCount ρ₁ p := h.flipEquiv.walkForwardCount_closed_eq p

private lemma walkForwardCount_two_step (ρ : G.AcyclicOrientation) {u w : V}
    (h1 : G.Adj u w) (h2 : G.Adj w u) :
    walkForwardCount ρ (.cons h1 (.cons h2 .nil)) = 1 := by
  rcases ρ.adj_iff_or_rev.mp h1 with h1' | h2'
  · rw [walkForwardCount_cons_of_adj _ _ _ h1',
      walkForwardCount_cons_of_not_adj _ _ _ (ρ.not_adj_symm h1'), walkForwardCount_nil]
  · rw [walkForwardCount_cons_of_not_adj _ _ _ (ρ.not_adj_symm h2'),
      walkForwardCount_cons_of_adj _ _ _ h2', walkForwardCount_nil]

private lemma walkForwardCount_eq_of_forall_isCycle {ρ ρ' : G.AcyclicOrientation}
    (hcyc : ∀ (u : V) (p : G.Walk u u), p.IsCycle → walkForwardCount ρ p = walkForwardCount ρ' p) :
    ∀ (u : V) (p : G.Walk u u), walkForwardCount ρ p = walkForwardCount ρ' p := by
  intro u p
  induction hlen : p.length using Nat.strong_induction_on generalizing u p with
  | ind n ih =>
    by_cases hcp : p.IsCycle
    · exact hcyc u p hcp
    · cases p with
      | nil => rfl
      | @cons _ w _ h1 q =>
        cases q with
        | nil => exact (G.loopless.irrefl u h1).elim
        | @cons _ z _ h2 r =>
          cases r with
          | nil =>
            exact (walkForwardCount_two_step ρ h1 h2).trans
              (walkForwardCount_two_step ρ' h1 h2).symm
          | cons h3 s =>
            let p' := Walk.cons h1 (.cons h2 (.cons h3 s))
            have hlen_p' : p'.length = n := hlen
            have h3le : 3 ≤ p'.length := by simp [p']
            have hnp' : ¬ p'.Nil := Walk.not_nil_cons
            have hnot_path : ¬ p'.dropLast.IsPath := fun hp ↦
              hcp ((Walk.isCycle_iff_isPath_dropLast_and_le_length).mpr ⟨hp, h3le⟩)
            obtain ⟨v, sub, hsub_mem, hsub_nnil⟩ := by
              have := (Walk.isPath_iff_isSubwalk_imp_nil.not).mp hnot_path
              push Not at this; exact this
            obtain ⟨q1, q2, hqeq⟩ := hsub_mem
            have hp_eq : p'.dropLast.concat (p'.adj_penultimate hnp') = p' :=
              Walk.concat_dropLast (p'.adj_penultimate hnp')
            have hsplit : p' = (q1.append sub).append (q2.concat (p'.adj_penultimate hnp')) := by
              conv_lhs => rw [← hp_eq, hqeq, ← Walk.append_concat]
            let p_outer : G.Walk u u := q1.append (q2.concat (p'.adj_penultimate hnp'))
            have hsub_len_pos : 0 < sub.length := Walk.not_nil_iff_lt_length.mp hsub_nnil
            have htail_len_pos : 0 < (q2.concat (p'.adj_penultimate hnp')).length := by
              simp [Walk.length_concat]
            have hlen_split : p'.length =
                q1.length + sub.length + (q2.concat (p'.adj_penultimate hnp')).length := by
              have hlen_eq := congrArg Walk.length hsplit
              simpa [Walk.length_append, add_assoc] using hlen_eq
            have hlen_outer : p_outer.length < n := by
              have hlo : p_outer.length =
                  q1.length + (q2.concat (p'.adj_penultimate hnp')).length :=
                Walk.length_append _ _
              omega
            have hlen_sub : sub.length < n := by omega
            have heq_outer := ih p_outer.length hlen_outer u p_outer rfl
            have heq_sub := ih sub.length hlen_sub v sub rfl
            have hcount : ∀ α : G.AcyclicOrientation,
                walkForwardCount α p' = walkForwardCount α p_outer + walkForwardCount α sub := by
              intro α; conv_lhs => rw [hsplit]
              simp only [walkForwardCount_append, p_outer]; omega
            rw [hcount ρ, hcount ρ', heq_outer, heq_sub]

private noncomputable def arcIndInt (ρ : G.AcyclicOrientation) (u v : V) : ℤ := by
  classical exact if ρ.toDigraph.Adj u v then 1 else 0

private lemma arcIndInt_of_adj (ρ : G.AcyclicOrientation) {u v : V} (h : ρ.toDigraph.Adj u v) :
    arcIndInt ρ u v = 1 := by
  classical change (if ρ.toDigraph.Adj u v then (1 : ℤ) else 0) = 1; simp [h]

private lemma arcIndInt_of_not_adj (ρ : G.AcyclicOrientation) {u v : V}
    (h : ¬ ρ.toDigraph.Adj u v) : arcIndInt ρ u v = 0 := by
  classical change (if ρ.toDigraph.Adj u v then (1 : ℤ) else 0) = 0; simp [h]

private lemma arcIndInt_bounds (ρ : G.AcyclicOrientation) (u v : V) :
    0 ≤ arcIndInt ρ u v ∧ arcIndInt ρ u v ≤ 1 := by
  by_cases h : ρ.toDigraph.Adj u v
  · rw [arcIndInt_of_adj ρ h]; omega
  · rw [arcIndInt_of_not_adj ρ h]; omega

private lemma walkForwardCount_cons_nil_eq_arcIndInt (ρ : G.AcyclicOrientation) {u v : V}
    (h : G.Adj u v) : (walkForwardCount ρ (.cons h .nil) : ℤ) = arcIndInt ρ u v := by
  by_cases ha : ρ.toDigraph.Adj u v
  · rw [walkForwardCount_cons_of_adj _ _ _ ha, walkForwardCount_nil, arcIndInt_of_adj _ ha]; rfl
  · rw [walkForwardCount_cons_of_not_adj _ _ _ ha, walkForwardCount_nil,
      arcIndInt_of_not_adj _ ha]; rfl

private noncomputable def walkDiff (ρ ρ' : G.AcyclicOrientation) {u v : V}
    (p : G.Walk u v) : ℤ :=
  (walkForwardCount ρ p : ℤ) - (walkForwardCount ρ' p : ℤ)

private lemma walkDiff_eq_of_closed_eq {ρ ρ' : G.AcyclicOrientation}
    (hclosed : ∀ (w : V) (c : G.Walk w w), walkForwardCount ρ c = walkForwardCount ρ' c)
    {u v : V} (p₁ p₂ : G.Walk u v) :
    walkDiff ρ ρ' p₁ = walkDiff ρ ρ' p₂ := by
  have h1 := walkForwardCount_add_reverse ρ p₂
  have h2 := walkForwardCount_add_reverse ρ' p₂
  have hc := hclosed u (p₁.append p₂.reverse)
  simp only [walkForwardCount_append] at hc
  simp only [walkDiff]; omega

private lemma exists_mem_support_eq_of_walk {a b : V} (p : G.Walk a b) (ψ : V → ℕ)
    (hstep : ∀ ⦃x y : V⦄, G.Adj x y → ψ x ≤ ψ y + 1 ∧ ψ y ≤ ψ x + 1)
    {j : ℕ} (hbetween : (ψ a ≤ j ∧ j ≤ ψ b) ∨ (ψ b ≤ j ∧ j ≤ ψ a)) :
    ∃ z ∈ p.support, ψ z = j := by
  induction p with
  | nil => refine ⟨_, Walk.start_mem_support _, by omega⟩
  | @cons x y _ hadj q ih =>
    by_cases hxj : ψ x = j
    · exact ⟨x, Walk.start_mem_support _, hxj⟩
    · have hs := hstep hadj
      obtain ⟨z, hz, hzj⟩ := ih (by omega)
      exact ⟨z, List.mem_cons_of_mem _ hz, hzj⟩

private lemma sum_le_choose_two_of_cov (S : Finset V) (ψ : V → ℕ)
    (hcov : ∀ u ∈ S, ∀ j ≤ ψ u, ∃ z ∈ S, ψ z = j) :
    ∑ v ∈ S, ψ v ≤ S.card.choose 2 := by
  classical
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | ind n ih =>
    rcases S.eq_empty_or_nonempty with rfl | hne
    · simp
    · obtain ⟨w, hw, hwmax⟩ := S.exists_max_image ψ hne
      let S' := S.erase w
      have hcard' : S'.card + 1 = S.card := Finset.card_erase_add_one hw
      have hcov' : ∀ u ∈ S', ∀ j ≤ ψ u, ∃ z ∈ S', ψ z = j := by
        intro u hu j hj
        rcases eq_or_lt_of_le hj with rfl | hju
        · exact ⟨u, hu, rfl⟩
        · have hjw : j < ψ w := lt_of_lt_of_le hju (hwmax u (Finset.mem_of_mem_erase hu))
          obtain ⟨z, hz, hzj⟩ := hcov u (Finset.mem_of_mem_erase hu) j hj
          exact ⟨z, Finset.mem_erase.mpr
            ⟨fun heq ↦ hjw.ne (hzj.symm.trans (congrArg ψ heq)), hz⟩, hzj⟩
      have hw_le : ψ w ≤ S'.card := by
        have hsub : Finset.range (ψ w) ⊆ S'.image ψ := by
          intro j hj; rw [Finset.mem_range] at hj
          obtain ⟨z, hz, hzj⟩ := hcov w hw j hj.le
          exact Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr
            ⟨fun heq ↦ hj.ne (hzj.symm.trans (congrArg ψ heq)), hz⟩, hzj⟩
        calc
          ψ w = (Finset.range (ψ w)).card := (Finset.card_range _).symm
          _ ≤ (S'.image ψ).card := Finset.card_le_card hsub
          _ ≤ S'.card := Finset.card_image_le
      have ih_bound := ih S'.card (by omega) S' hcov' rfl
      have hsum : ∑ v ∈ S, ψ v = ψ w + ∑ v ∈ S', ψ v := (Finset.add_sum_erase S ψ hw).symm
      have hch : (S'.card + 1).choose 2 = S'.card.choose 2 + S'.card := by
        rw [Nat.choose_succ_succ', Nat.choose_one_right]; simp only [Nat.reduceAdd]; omega
      rw [← hn, ← hcard', hsum, hch]
      omega

private lemma choose_two_add_choose_two_le (a b : ℕ) :
    a.choose 2 + b.choose 2 ≤ (a + b).choose 2 := by
  have hch : ∀ m : ℕ, (m + 1).choose 2 = m.choose 2 + m := fun m ↦ by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; simp only [Nat.reduceAdd]; omega
  induction b with
  | zero => simp
  | succ b ih => rw [← Nat.add_assoc, hch (a + b), hch b]; omega

private lemma sum_choose_two_le_choose_two_sum {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i).choose 2 ≤ (∑ i ∈ s, f i).choose 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (Nat.add_le_add_left ih _).trans (choose_two_add_choose_two_le _ _)

private noncomputable def compWalkDiff (ρ ρ' : G.AcyclicOrientation) (v : V) : ℤ :=
  walkDiff ρ ρ' (ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))).some

private noncomputable def compSet (G : SimpleGraph V) [Fintype V] (c : G.ConnectedComponent) :
    Finset V := by
  classical exact Finset.univ.filter (fun v ↦ G.connectedComponentMk v = c)

private lemma mem_compSet_iff [Fintype V] {c : G.ConnectedComponent} {v : V} :
    v ∈ compSet G c ↔ G.connectedComponentMk v = c := by
  classical simp [compSet]

private lemma compSet_nonempty [Fintype V] (c : G.ConnectedComponent) :
    (compSet G c).Nonempty := ⟨Quot.out c, mem_compSet_iff.mpr (Quot.out_eq c)⟩

private noncomputable def compPot [Fintype V] (ρ ρ' : G.AcyclicOrientation) (v : V) : ℕ :=
  let c := G.connectedComponentMk v
  let M := ((compSet G c).image (compWalkDiff ρ ρ')).max' ((compSet_nonempty c).image _)
  (M - compWalkDiff ρ ρ' v).toNat

private lemma compPot_spec [Fintype V] (ρ ρ' : G.AcyclicOrientation) (v : V) :
    (compPot ρ ρ' v : ℤ) =
      ((compSet G (G.connectedComponentMk v)).image (compWalkDiff ρ ρ')).max'
        ((compSet_nonempty (G.connectedComponentMk v)).image _) - compWalkDiff ρ ρ' v :=
  Int.toNat_of_nonneg (sub_nonneg.mpr (Finset.le_max' _ _
    (Finset.mem_image_of_mem _ (mem_compSet_iff.mpr rfl))))

private lemma exists_potential_of_forall_isCycle [Fintype V] {ρ ρ' : G.AcyclicOrientation}
    (hcyc : ∀ (u : V) (p : G.Walk u u), p.IsCycle → walkForwardCount ρ p = walkForwardCount ρ' p) :
    ∃ ψ : V → ℕ,
      (∀ ⦃u v : V⦄, G.Adj u v →
        (ψ u : ℤ) - (ψ v : ℤ) = arcIndInt ρ u v - arcIndInt ρ' u v) ∧
      ∑ v : V, ψ v ≤ (Fintype.card V).choose 2 := by
  classical
  have hclosed := walkForwardCount_eq_of_forall_isCycle hcyc
  let ψ := compPot ρ ρ'
  have hpot : ∀ ⦃u v : V⦄, G.Adj u v →
      (ψ u : ℤ) - (ψ v : ℤ) = arcIndInt ρ u v - arcIndInt ρ' u v := by
    intro u v huv
    have hcomp_eq : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.connectedComponentMk_eq_of_adj huv
    have hu_spec := compPot_spec ρ ρ' u
    have hv_spec := compPot_spec ρ ρ' v
    dsimp only [ψ]; rw [hu_spec, hv_spec, hcomp_eq]
    let pu : G.Walk (Quot.out (G.connectedComponentMk v)) u :=
      (ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk u))).some.copy
        (by rw [hcomp_eq]) rfl
    have hdiff_eq := walkDiff_eq_of_closed_eq hclosed
      (ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))).some (pu.concat huv)
    have hpu_eq : walkDiff ρ ρ' pu = compWalkDiff ρ ρ' u := by simp [pu, compWalkDiff, walkDiff]
    have hconcat : walkDiff ρ ρ' (pu.concat huv) =
        walkDiff ρ ρ' pu + walkDiff ρ ρ' (.cons huv .nil) := by
      rw [Walk.concat_eq_append]; simp only [walkDiff, walkForwardCount_append, Nat.cast_add]; ring
    have hstep : walkDiff ρ ρ' (.cons huv .nil) = arcIndInt ρ u v - arcIndInt ρ' u v := by
      simp only [walkDiff, walkForwardCount_cons_nil_eq_arcIndInt]
    have hvv : walkDiff ρ ρ'
        (ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))).some =
        compWalkDiff ρ ρ' v := rfl
    omega
  have hstep_nat : ∀ ⦃x y : V⦄, G.Adj x y → ψ x ≤ ψ y + 1 ∧ ψ y ≤ ψ x + 1 := fun x y hxy ↦ by
    have hp := hpot hxy
    have b1 := arcIndInt_bounds ρ x y; have b2 := arcIndInt_bounds ρ' x y; omega
  have hcomp_bound : ∀ c : G.ConnectedComponent,
      ∑ v ∈ compSet G c, ψ v ≤ (compSet G c).card.choose 2 := by
    intro c
    obtain ⟨m, hm_img, hm_eq⟩ := Finset.mem_image.mp
      (((compSet G c).image (compWalkDiff ρ ρ')).max'_mem ((compSet_nonempty c).image _))
    have hm_c : G.connectedComponentMk m = c := mem_compSet_iff.mp hm_img
    have hψm : ψ m = 0 := by
      have hm_spec := compPot_spec ρ ρ' m
      dsimp only [ψ]; rw [hm_c, hm_eq, sub_self] at hm_spec; omega
    refine sum_le_choose_two_of_cov (compSet G c) ψ fun u hu j hj ↦ ?_
    obtain ⟨p⟩ := ConnectedComponent.exact (hm_c.trans (mem_compSet_iff.mp hu).symm)
    obtain ⟨z, hz_supp, hzj⟩ :=
      exists_mem_support_eq_of_walk p ψ hstep_nat (Or.inl ⟨hψm ▸ Nat.zero_le j, hj⟩)
    have hrmz : G.Reachable m z := Walk.reachable_of_mem_support p.start_mem_support hz_supp
    exact ⟨z, mem_compSet_iff.mpr ((ConnectedComponent.sound hrmz).symm.trans hm_c), hzj⟩
  have hpart : ∑ v : V, ψ v = ∑ c : G.ConnectedComponent, ∑ v ∈ compSet G c, ψ v := by
    rw [← Finset.sum_fiberwise Finset.univ G.connectedComponentMk ψ]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext v; simp [mem_compSet_iff]
  have hcard_sum : ∑ c : G.ConnectedComponent, (compSet G c).card = Fintype.card V := by
    have h1 : ∑ c : G.ConnectedComponent, (compSet G c).card =
        ∑ c : G.ConnectedComponent,
          (Finset.univ.filter (fun v ↦ G.connectedComponentMk v = c)).card :=
      Finset.sum_congr rfl fun c _ ↦ by congr 1
    rw [h1]
    simpa using Finset.sum_card_fiberwise_eq_card_filter
      (s := Finset.univ) (t := Finset.univ) (g := G.connectedComponentMk)
  refine ⟨ψ, hpot, ?_⟩
  calc
    ∑ v : V, ψ v = ∑ c : G.ConnectedComponent, ∑ v ∈ compSet G c, ψ v := hpart
    _ ≤ ∑ c : G.ConnectedComponent, (compSet G c).card.choose 2 :=
      Finset.sum_le_sum fun c _ ↦ hcomp_bound c
    _ ≤ (∑ c : G.ConnectedComponent, (compSet G c).card).choose 2 :=
      sum_choose_two_le_choose_two_sum _ _
    _ = (Fintype.card V).choose 2 := by rw [hcard_sum]

private lemma inFlipReachableLe_of_potential [Fintype V]
    (ρ ρ' : G.AcyclicOrientation) (ψ : V → ℕ)
    (hpot : ∀ ⦃u v : V⦄, G.Adj u v →
      (ψ u : ℤ) - (ψ v : ℤ) = arcIndInt ρ u v - arcIndInt ρ' u v) :
    InFlipReachableLe (∑ v : V, ψ v) ρ ρ' := by
  classical
  generalize hk : ∑ v : V, ψ v = k
  induction k using Nat.strong_induction_on generalizing ρ ψ with
  | ind k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hzero : ∀ v : V, ψ v = 0 := fun v ↦ by
        have hle : ψ v ≤ ∑ w ∈ Finset.univ, ψ w :=
          Finset.single_le_sum (f := ψ) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)
        omega
      have heq : ρ = ρ' := by
        ext u v; constructor <;> intro huv
        · have hp := hpot (ρ.adj_of_toDigraph_adj huv)
          rw [hzero u, hzero v, arcIndInt_of_adj _ huv] at hp
          by_contra hnot; rw [arcIndInt_of_not_adj _ hnot] at hp; omega
        · have hp := hpot (ρ'.adj_of_toDigraph_adj huv)
          rw [hzero u, hzero v, arcIndInt_of_adj _ huv] at hp
          by_contra hnot; rw [arcIndInt_of_not_adj _ hnot] at hp; omega
      subst heq; exact .refl 0 ρ
    · have hne : ({x : ρ.InducedPoset | 0 < ψ x.toVertex} : Set ρ.InducedPoset).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty, Set.eq_empty_iff_forall_notMem] at hempty
        have hzero : ∀ v : V, ψ v = 0 := fun v ↦ by
          have := hempty ⟨v⟩; simp only [Set.mem_ofPred_eq, not_lt, Nat.le_zero] at this; exact this
        have hsum0 : ∑ v : V, ψ v = 0 := Finset.sum_eq_zero fun v _ ↦ hzero v
        omega
      obtain ⟨sx, hsx_mem, hsx_min⟩ :=
        ({x : ρ.InducedPoset | 0 < ψ x.toVertex}).toFinite.exists_minimal hne
      let s := sx.toVertex
      have hs_pos : 0 < ψ s := hsx_mem
      have hs_src : ρ.toDigraph.IsSource s := by
        rw [Digraph.isSource_iff]; intro u hus
        have hp := hpot (ρ.adj_of_toDigraph_adj hus)
        rw [arcIndInt_of_adj _ hus] at hp
        have b2 := arcIndInt_bounds ρ' u s
        have hle : ψ s ≤ ψ u := by omega
        have hu_mem : (⟨u⟩ : ρ.InducedPoset) ∈ {x : ρ.InducedPoset | 0 < ψ x.toVertex} :=
          Nat.lt_of_lt_of_le hs_pos hle
        have hlt_pos : (⟨u⟩ : ρ.InducedPoset) < sx := InducedPoset.mk_lt_mk_of_adj hus
        exact (not_le_of_gt hlt_pos (hsx_min hu_mem hlt_pos.le)).elim
      let ρ₁ := inFlip ρ s hs_src
      let ψ₁ : V → ℕ := fun v ↦ if v = s then ψ s - 1 else ψ v
      have hψ₁_cast : ∀ v : V, (ψ₁ v : ℤ) = (ψ v : ℤ) - if v = s then 1 else 0 := fun v ↦ by
        dsimp [ψ₁]; split_ifs with hv <;> [subst hv; skip] <;> omega
      have hpot₁ : ∀ ⦃u v : V⦄, G.Adj u v →
          (ψ₁ u : ℤ) - (ψ₁ v : ℤ) = arcIndInt ρ₁ u v - arcIndInt ρ' u v := by
        intro u v huv
        have hedgeZ := congrArg (Nat.cast (R := ℤ))
          (inFlip_walkForwardCount_add_ite ρ s hs_src (.cons huv .nil))
        simp only [Nat.cast_add, walkForwardCount_cons_nil_eq_arcIndInt] at hedgeZ
        rw [hψ₁_cast u, hψ₁_cast v]
        have hp := hpot huv
        have h1 : ((if u = s then 1 else 0 : ℕ) : ℤ) = if u = s then 1 else 0 := by
          split_ifs <;> rfl
        have h2 : ((if v = s then 1 else 0 : ℕ) : ℤ) = if v = s then 1 else 0 := by
          split_ifs <;> rfl
        rw [h1, h2] at hedgeZ
        change arcIndInt ρ₁ u v + (if u = s then 1 else 0) =
          arcIndInt ρ u v + (if v = s then 1 else 0) at hedgeZ
        omega
      have hsum₁ : ∑ v : V, ψ₁ v + 1 = ∑ v : V, ψ v := by
        have hsp := (Finset.add_sum_erase Finset.univ ψ₁ (Finset.mem_univ s)).symm
        have hsp0 := (Finset.add_sum_erase Finset.univ ψ (Finset.mem_univ s)).symm
        have hcongr : ∑ v ∈ Finset.univ.erase s, ψ₁ v = ∑ v ∈ Finset.univ.erase s, ψ v :=
          Finset.sum_congr rfl fun v hv ↦ by dsimp [ψ₁]; simp [(Finset.mem_erase.mp hv).1]
        rw [hsp, hsp0, hcongr]; dsimp [ψ₁]; simp only [↓reduceIte]; omega
      have hstep : InFlipReachableLe ((k - 1) + 1) ρ ρ' :=
        .step (inFlipStep_inFlip ρ s hs_src) (ih (k - 1) (by omega) ρ₁ ψ₁ hpot₁ (by omega))
      rwa [Nat.sub_add_cancel hkpos] at hstep

/-- **Pretzel–Propp Theorem under standard Lean axioms (inflip form)**: equal `walkForwardCount`
on every simple cycle implies `ρ'` is reachable from `ρ` in at most `(Fintype.card V).choose 2`
inflips. -/
theorem inFlipReachableLe_of_forall_isCycle_walkForwardCount_eq [Fintype V]
    {ρ ρ' : G.AcyclicOrientation}
    (hcyc : ∀ (u : V) (p : G.Walk u u), p.IsCycle → walkForwardCount ρ p = walkForwardCount ρ' p) :
    InFlipReachableLe ((Fintype.card V).choose 2) ρ ρ' := by
  obtain ⟨ψ, hpot, hsum⟩ := exists_potential_of_forall_isCycle hcyc
  exact (inFlipReachableLe_of_potential ρ ρ' ψ hpot).mono hsum

/-- **Pretzel–Propp Theorem under standard Lean axioms (outflip form)**: equal `walkForwardCount`
on every simple cycle implies `ρ'` is reachable from `ρ` in at most `(Fintype.card V).choose 2`
outflips. -/
theorem outFlipReachableLe_of_forall_isCycle_walkForwardCount_eq [Fintype V]
    {ρ ρ' : G.AcyclicOrientation}
    (hcyc : ∀ (u : V) (p : G.Walk u u), p.IsCycle → walkForwardCount ρ p = walkForwardCount ρ' p) :
    OutFlipReachableLe ((Fintype.card V).choose 2) ρ ρ' := by
  rw [← inFlipReachableLe_reverse_iff]
  refine inFlipReachableLe_of_forall_isCycle_walkForwardCount_eq fun u p hp ↦ ?_
  rw [walkForwardCount_reverse_orientation, walkForwardCount_reverse_orientation]
  exact hcyc u p.reverse hp.reverse

/-- Flip equivalence coincides with inflip reachability on any finite graph. -/
theorem flipEquiv_iff_inFlipReachable [Finite V] {ρ ρ' : G.AcyclicOrientation} :
    FlipEquiv ρ ρ' ↔ InFlipReachable ρ ρ' := by
  cases nonempty_fintype V
  exact ⟨fun h ↦ (inFlipReachableLe_of_forall_isCycle_walkForwardCount_eq fun u p _ ↦
    (h.walkForwardCount_closed_eq p).symm).inFlipReachable, InFlipReachable.flipEquiv⟩

/-- Flip equivalence coincides with outflip reachability on any finite graph. -/
theorem flipEquiv_iff_outFlipReachable [Finite V] {ρ ρ' : G.AcyclicOrientation} :
    FlipEquiv ρ ρ' ↔ OutFlipReachable ρ ρ' := by
  cases nonempty_fintype V
  exact ⟨fun h ↦ (outFlipReachableLe_of_forall_isCycle_walkForwardCount_eq fun u p _ ↦
    (h.walkForwardCount_closed_eq p).symm).outFlipReachable, OutFlipReachable.flipEquiv⟩

/-- Inflip reachability coincides with outflip reachability on any finite graph. -/
theorem inFlipReachable_iff_outFlipReachable [Finite V] {ρ ρ' : G.AcyclicOrientation} :
    InFlipReachable ρ ρ' ↔ OutFlipReachable ρ ρ' :=
  flipEquiv_iff_inFlipReachable.symm.trans flipEquiv_iff_outFlipReachable

/-- Flip equivalence holds iff every simple cycle has equal forward-edge count. -/
theorem flipEquiv_iff_forall_isCycle_walkForwardCount_eq [Finite V]
    {ρ ρ' : G.AcyclicOrientation} :
    FlipEquiv ρ ρ' ↔
      ∀ (u : V) (p : G.Walk u u), p.IsCycle → walkForwardCount ρ p = walkForwardCount ρ' p := by
  cases nonempty_fintype V
  exact ⟨fun h u p _ ↦ (h.walkForwardCount_closed_eq p).symm,
    fun h ↦ (inFlipReachableLe_of_forall_isCycle_walkForwardCount_eq h).inFlipReachable.flipEquiv⟩

/-- Inflip reachability holds iff every simple cycle has equal forward-edge count. -/
theorem inFlipReachable_iff_forall_isCycle_walkForwardCount_eq [Finite V]
    {ρ ρ' : G.AcyclicOrientation} :
    InFlipReachable ρ ρ' ↔
      ∀ (u : V) (p : G.Walk u u), p.IsCycle → walkForwardCount ρ p = walkForwardCount ρ' p :=
  flipEquiv_iff_inFlipReachable.symm.trans flipEquiv_iff_forall_isCycle_walkForwardCount_eq

/-- Outflip reachability holds iff every simple cycle has equal forward-edge count. -/
theorem outFlipReachable_iff_forall_isCycle_walkForwardCount_eq [Finite V]
    {ρ ρ' : G.AcyclicOrientation} :
    OutFlipReachable ρ ρ' ↔
      ∀ (u : V) (p : G.Walk u u), p.IsCycle → walkForwardCount ρ p = walkForwardCount ρ' p :=
  flipEquiv_iff_outFlipReachable.symm.trans flipEquiv_iff_forall_isCycle_walkForwardCount_eq

/-- Four-way equivalence (`List.TFAE`) summarizing the Pretzel–Propp characterization of flip
equivalence on finite graphs. -/
theorem tfae_flipEquiv [Finite V] (ρ ρ' : G.AcyclicOrientation) :
    List.TFAE
      [FlipEquiv ρ ρ', InFlipReachable ρ ρ', OutFlipReachable ρ ρ',
       ∀ (u : V) (p : G.Walk u u), p.IsCycle → walkForwardCount ρ p = walkForwardCount ρ' p] := by
  tfae_have 1 ↔ 2 := flipEquiv_iff_inFlipReachable
  tfae_have 1 ↔ 3 := flipEquiv_iff_outFlipReachable
  tfae_have 1 ↔ 4 := flipEquiv_iff_forall_isCycle_walkForwardCount_eq
  tfae_finish

/-- Cyclic `|V|`-inflip return theorem: from any acyclic orientation `ρ` on a finite graph `G`,
there exists a sequence of `Fintype.card V` inflips returning `ρ` to `ρ`. -/
theorem inFlipReachableExact_card_self [Fintype V] (ρ : G.AcyclicOrientation) :
    InFlipReachableExact (Fintype.card V) ρ ρ := by
  rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | hn
  · rw [h0]; exact .zero ρ
  · obtain ⟨σ, hσ⟩ := exists_isLinearExtensionOf ρ
    let rot := finRotateLeft (Fintype.card V) hn
    let σm : ℕ → Fin (Fintype.card V) ≃ V := fun m ↦ Nat.rec σ (fun _ e ↦ rot.trans e) m
    have hσm_apply : ∀ (m : ℕ) (k : Fin (Fintype.card V)), σm m k = σ (rot^[m] k) := fun m ↦ by
      induction m with
      | zero => intro k; rfl
      | succ m ih =>
        intro k; change σm m (rot k) = σ (rot^[m + 1] k)
        rw [ih (rot k), Function.iterate_succ_apply]
    have hstep : ∀ m : ℕ, ∃ ρ' : G.AcyclicOrientation,
        InFlipReachableExact m ρ ρ' ∧ IsLinearExtensionOf ρ' (σm m) := fun m ↦ by
      induction m with
      | zero => exact ⟨ρ, .zero ρ, hσ⟩
      | succ m ih =>
        obtain ⟨ρm, hreach, hlin⟩ := ih
        let hs := isSource_apply_zero_of_isLinearExtensionOf hlin hn
        exact ⟨inFlip ρm (σm m ⟨0, hn⟩) hs,
          hreach.concat (inFlipStep_inFlip ρm _ hs),
          isLinearExtensionOf_inFlip_rotateLeft hlin hn⟩
    obtain ⟨ρ_end, hreach, hlin⟩ := hstep (Fintype.card V)
    have hσ_eq : σm (Fintype.card V) = σ := by
      ext k; rw [hσm_apply, finRotateLeft_iterate_self]
    rw [hσ_eq] at hlin
    exact ((unique_ofLinearExtension hlin).trans (unique_ofLinearExtension hσ).symm) ▸ hreach

/-- Cyclic `|V|`-outflip return theorem: from any acyclic orientation `ρ` on a finite graph `G`,
there exists a sequence of `Fintype.card V` outflips returning `ρ` to `ρ`. -/
theorem outFlipReachableExact_card_self [Fintype V] (ρ : G.AcyclicOrientation) :
    OutFlipReachableExact (Fintype.card V) ρ ρ :=
  inFlipReachableExact_reverse_iff.mp (inFlipReachableExact_card_self ρ.reverse)

end PretzelPropp

section Witnesses

/-- Positive witness on `cycleGraph 4`: there exist two distinct acyclic orientations of
`cycleGraph 4` that are flip equivalent (related by a single inflip). -/
theorem exists_ne_flipEquiv_cycleGraph_four :
    ∃ ρ₁ ρ₂ : (cycleGraph 4).AcyclicOrientation, ρ₁ ≠ ρ₂ ∧ FlipEquiv ρ₁ ρ₂ := by
  let ρ₁ := ofLinearOrder (cycleGraph 4)
  have hs0 : ρ₁.toDigraph.IsSource 0 := by
    rw [Digraph.isSource_iff]; intro u hu; rw [ofLinearOrder_adj_iff] at hu
    exact Nat.not_lt_zero _ (Fin.lt_def.mp hu.2)
  let ρ₂ := inFlip ρ₁ 0 hs0
  refine ⟨ρ₁, ρ₂, fun heq ↦ ?_, .of_inFlipStep (inFlipStep_inFlip ρ₁ 0 hs0)⟩
  have h01 : ρ₁.toDigraph.Adj 0 1 :=
    (ofLinearOrder_adj_iff (cycleGraph 4) 0 1).mpr ⟨by decide, by decide⟩
  have h01' : ρ₂.toDigraph.Adj 0 1 := heq ▸ h01
  rcases (inFlip_toDigraph_adj ρ₁ 0 hs0 0 1).mp h01' with ⟨h1, -⟩ | ⟨h0, -⟩
  · exact absurd h1 (by decide)
  · exact h0 rfl

/-- Negative witness on `cycleGraph 4`: there exist two acyclic orientations of `cycleGraph 4`
that are not flip equivalent, separated by `walkForwardCount` along the 4-cycle. -/
theorem exists_not_flipEquiv_cycleGraph_four :
    ∃ ρ₁ ρ₃ : (cycleGraph 4).AcyclicOrientation, ¬ FlipEquiv ρ₁ ρ₃ := by
  let ρ₁ := ofLinearOrder (cycleGraph 4)
  let ρ₃ := ofEquivFin (cycleGraph 4) (Equiv.swap (1 : Fin 4) 2)
  refine ⟨ρ₁, ρ₃, fun hfe ↦ ?_⟩
  let c : (cycleGraph 4).Walk 0 0 :=
    Walk.cons (by decide : (cycleGraph 4).Adj 0 3)
      (Walk.cons (by decide : (cycleGraph 4).Adj 3 2)
        (Walk.cons (by decide : (cycleGraph 4).Adj 2 1)
          (Walk.cons (by decide : (cycleGraph 4).Adj 1 0) .nil)))
  have hc1 : walkForwardCount ρ₁ c = 1 := by
    dsimp [c]
    rw [walkForwardCount_cons_of_adj _ _ _ (by rw [ofLinearOrder_adj_iff]; decide),
      walkForwardCount_cons_of_not_adj _ _ _ (by rw [ofLinearOrder_adj_iff]; decide),
      walkForwardCount_cons_of_not_adj _ _ _ (by rw [ofLinearOrder_adj_iff]; decide),
      walkForwardCount_cons_of_not_adj _ _ _ (by rw [ofLinearOrder_adj_iff]; decide),
      walkForwardCount_nil]
  have hc3 : walkForwardCount ρ₃ c = 2 := by
    dsimp [c]
    rw [walkForwardCount_cons_of_adj _ _ _ (by rw [ofEquivFin_adj_iff]; decide),
      walkForwardCount_cons_of_not_adj _ _ _ (by rw [ofEquivFin_adj_iff]; decide),
      walkForwardCount_cons_of_adj _ _ _ (by rw [ofEquivFin_adj_iff]; decide),
      walkForwardCount_cons_of_not_adj _ _ _ (by rw [ofEquivFin_adj_iff]; decide),
      walkForwardCount_nil]
  have heq := hfe.walkForwardCount_closed_eq c
  omega

/-- Positive double-flip witness on `cycleGraph 4`: orientation directed out from `0` and into `2`
admits a genuine nonadjacent `DoubleFlipStep` yielding `ρ₁ ≠ ρ₂`. -/
theorem exists_doubleFlipStep_cycleGraph_four :
    ∃ ρ₁ ρ₂ : (cycleGraph 4).AcyclicOrientation, ρ₁ ≠ ρ₂ ∧ DoubleFlipStep ρ₁ ρ₂ := by
  let hfn : Fin 4 → Fin 4 := ![0, 1, 2, 1]
  have hsep : ∀ ⦃u v : Fin 4⦄, (cycleGraph 4).Adj u v → hfn u < hfn v ∨ hfn v < hfn u := by
    intro u v; fin_cases u <;> fin_cases v <;> decide
  let ρ₁ := ofHeight (cycleGraph 4) hfn hsep
  have hs0 : ρ₁.toDigraph.IsSource 0 := by
    rw [Digraph.isSource_iff]; intro u hu; rw [ofHeight_adj_iff] at hu
    fin_cases u <;> simp_all [hfn]
  have ht2 : ρ₁.toDigraph.IsSink 2 := by
    rw [Digraph.isSink_iff]; intro w hw; rw [ofHeight_adj_iff] at hw
    fin_cases w <;> simp_all [hfn]
  have hadj02 : ¬ (cycleGraph 4).Adj 0 2 := by decide
  let ρ₂ := doubleFlip ρ₁ 0 2 hs0 ht2 hadj02
  refine ⟨ρ₁, ρ₂, fun heq ↦ ?_, doubleFlipStep_of_doubleFlip ρ₁ 0 2 hs0 ht2 hadj02 (by decide)⟩
  have h01 : ρ₁.toDigraph.Adj 0 1 := (ofHeight_adj_iff _ _ _ 0 1).mpr ⟨by decide, by decide⟩
  have h01' : ρ₂.toDigraph.Adj 0 1 := heq ▸ h01
  rw [doubleFlip_toDigraph_adj ρ₁ 0 2 hs0 ht2 hadj02 (by decide) 0 1] at h01'
  rcases h01' with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact h rfl

end Witnesses

end PaperLib.SimpleGraph.AcyclicOrientation
