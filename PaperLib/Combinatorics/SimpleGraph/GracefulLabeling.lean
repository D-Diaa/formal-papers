/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Graceful Labellings, Rosa's $\alpha$-Labellings, and Parity Obstructions

Foundational theory of graceful, near-graceful, strict near-graceful, $\alpha$-, and
$\hat{\alpha}$-labellings of simple graphs (Rosa, 1967), proved under standard Lean axioms on
universe-polymorphic `SimpleGraph` carriers without typeclass finiteness or decidability
assumptions on vertex types:

1. **Edge-difference labels**: `SimpleGraph.edgeDiffLabel` and `SimpleGraph.intEdgeDiffLabel`
   assigning $|f(u) - f(v)|$ to unordered pairs in `Sym2 V`, with affine and pullback invariance.
2. **Graceful and near-graceful labellings**: `SimpleGraph.IsGracefulLabeling`,
   `SimpleGraph.IsGraceful`, `SimpleGraph.IsNearGracefulLabeling`, `SimpleGraph.IsNearGraceful`,
   `SimpleGraph.IsStrictNearGracefulLabeling`, and `SimpleGraph.IsStrictNearGraceful`, with
   deduced vertex/edge finiteness, isomorphism invariance, and complementary labellings.
3. **Rosa's $\alpha$-labellings, $\hat{\alpha}$-labellings, and $\alpha$-duality**:
   `SimpleGraph.IsAlphaLabeling`, `SimpleGraph.IsAlphaGraph`, `SimpleGraph.IsAlphaHatLabeling`,
   `SimpleGraph.IsAlphaHatGraph`, threshold bipartitions, complements, and Rosa's bipartite
   $\alpha$-dual `SimpleGraph.alphaDualLabeling`.
4. **Eulerian parity obstruction and cycle graphs**: Rosa's modulo-$4$ edge-count obstruction for
   graceful graphs with even vertex degrees
   (`SimpleGraph.IsGraceful.edgeSet_ncard_mod_four_eq_zero_or_three_of_even_ncard_neighborSet`,
   `SimpleGraph.IsGraceful.edgeSet_ncard_mod_four_eq_zero_or_three_of_even_degree`), exact cycle
   edge count `SimpleGraph.edgeSet_ncard_cycleGraph`, Rosa's explicit $\alpha$-labelling
   `SimpleGraph.rosaCycleFourLabeling` on $C_{4n}$, cycle parity obstruction
   `SimpleGraph.IsGraceful.mod_four_eq_zero_or_three_of_cycleGraph`, gracefulness and
   non-$\alpha$-character of $C_3$, and non-gracefulness of $C_5$ and $C_6$.
-/

public section

namespace SimpleGraph

/-! ### 1. Edge-Difference Labels (`ℕ` and `ℤ`) -/

/-- Induced absolute-difference label $|f(u) - f(v)| \in \mathbb{N}$ on unordered pairs in
`Sym2 V` from a natural-number vertex labelling `f : V → ℕ`. -/
def edgeDiffLabel {V : Type*} (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v ↦ ((f u : ℤ) - (f v : ℤ)).natAbs,
    fun u v ↦ by dsimp; rw [← Int.natAbs_neg, neg_sub]⟩

theorem edgeDiffLabel_def {V : Type*} (f : V → ℕ) :
    edgeDiffLabel f = Sym2.lift ⟨fun u v ↦ ((f u : ℤ) - (f v : ℤ)).natAbs,
      fun u v ↦ by dsimp; rw [← Int.natAbs_neg, neg_sub]⟩ := by rfl

@[simp, grind =] theorem edgeDiffLabel_mk {V : Type*} (f : V → ℕ) (u v : V) :
    edgeDiffLabel f s(u, v) = ((f u : ℤ) - (f v : ℤ)).natAbs := by rfl

/-- Induced absolute-difference label $|f(u) - f(v)| \in \mathbb{N}$ on unordered pairs in
`Sym2 V` from an integer-valued vertex labelling `f : V → ℤ`. -/
def intEdgeDiffLabel {V : Type*} (f : V → ℤ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v ↦ (f u - f v).natAbs,
    fun u v ↦ by dsimp; rw [← Int.natAbs_neg, neg_sub]⟩

theorem intEdgeDiffLabel_def {V : Type*} (f : V → ℤ) :
    intEdgeDiffLabel f = Sym2.lift ⟨fun u v ↦ (f u - f v).natAbs,
      fun u v ↦ by dsimp; rw [← Int.natAbs_neg, neg_sub]⟩ := by rfl

@[simp, grind =] theorem intEdgeDiffLabel_mk {V : Type*} (f : V → ℤ) (u v : V) :
    intEdgeDiffLabel f s(u, v) = (f u - f v).natAbs := by rfl

@[simp] theorem intEdgeDiffLabel_natCast {V : Type*} (f : V → ℕ) :
    intEdgeDiffLabel (fun v ↦ (f v : ℤ)) = edgeDiffLabel f := by
  funext e; induction e using Sym2.ind; simp

@[simp] theorem intEdgeDiffLabel_add_const {V : Type*} (f : V → ℤ) (c : ℤ) :
    intEdgeDiffLabel (fun v ↦ f v + c) = intEdgeDiffLabel f := by
  funext e; induction e using Sym2.ind with | _ u v => simp [add_sub_add_right_eq_sub]

@[simp] theorem intEdgeDiffLabel_const_sub {V : Type*} (f : V → ℤ) (c : ℤ) :
    intEdgeDiffLabel (fun v ↦ c - f v) = intEdgeDiffLabel f := by
  funext e; induction e using Sym2.ind with
  | _ u v =>
    simp only [intEdgeDiffLabel_mk]
    rw [sub_sub_sub_cancel_left, ← Int.natAbs_neg, neg_sub]

@[simp] theorem edgeDiffLabel_add_const {V : Type*} (f : V → ℕ) (c : ℕ) :
    edgeDiffLabel (fun v ↦ f v + c) = edgeDiffLabel f := by
  funext e; induction e using Sym2.ind with
  | _ u v => simp [Nat.cast_add, add_sub_add_right_eq_sub]

/-- Reflecting a bounded natural-valued vertex labelling within `[0, c]` preserves all induced
edge-difference labels. -/
theorem edgeDiffLabel_const_sub {V : Type*} {f : V → ℕ} {c : ℕ} (hf : ∀ v, f v ≤ c) :
    edgeDiffLabel (fun v ↦ c - f v) = edgeDiffLabel f := by
  funext e; induction e using Sym2.ind with
  | _ u v =>
    simp only [edgeDiffLabel_mk, Nat.cast_sub (hf _)]
    rw [sub_sub_sub_cancel_left, ← Int.natAbs_neg, neg_sub]

@[simp] theorem edgeDiffLabel_map {V W : Type*} (f : W → ℕ) (g : V → W) (e : Sym2 V) :
    edgeDiffLabel f (Sym2.map g e) = edgeDiffLabel (f ∘ g) e := by
  induction e using Sym2.ind; simp

@[simp] theorem intEdgeDiffLabel_map {V W : Type*} (f : W → ℤ) (g : V → W) (e : Sym2 V) :
    intEdgeDiffLabel f (Sym2.map g e) = intEdgeDiffLabel (f ∘ g) e := by
  induction e using Sym2.ind; simp

/-- When `f v ≤ f u`, the unordered edge-difference label on `s(u, v)` equals `f u - f v`. -/
theorem edgeDiffLabel_mk_of_le {V : Type*} {f : V → ℕ} {u v : V} (h : f v ≤ f u) :
    edgeDiffLabel f s(u, v) = f u - f v := by
  simp only [edgeDiffLabel_mk]; omega

/-! ### 2. Graceful, Near-Graceful, and Strict Near-Graceful Labellings -/

section GracefulDefs

variable {V W : Type*}

/-- A graceful labelling of `G` is an injective map `f : V → ℕ` taking values in
`[0, |E(G)|]` whose induced edge-difference labels biject `G.edgeSet` onto `[1, |E(G)|]`. -/
def IsGracefulLabeling (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ G.edgeSet.ncard) ∧
    Set.BijOn (edgeDiffLabel f) G.edgeSet (Set.Icc 1 G.edgeSet.ncard)

theorem isGracefulLabeling_def (G : SimpleGraph V) (f : V → ℕ) :
    G.IsGracefulLabeling f =
      (Function.Injective f ∧ (∀ v, f v ≤ G.edgeSet.ncard) ∧
        Set.BijOn (edgeDiffLabel f) G.edgeSet (Set.Icc 1 G.edgeSet.ncard)) := by rfl

@[simp, grind =] theorem isGracefulLabeling_iff {G : SimpleGraph V} {f : V → ℕ} :
    G.IsGracefulLabeling f ↔
      Function.Injective f ∧ (∀ v, f v ≤ G.edgeSet.ncard) ∧
        Set.BijOn (edgeDiffLabel f) G.edgeSet (Set.Icc 1 G.edgeSet.ncard) := by rfl

/-- A simple graph `G` is graceful if it admits a graceful vertex labelling. -/
def IsGraceful (G : SimpleGraph V) : Prop := ∃ f, G.IsGracefulLabeling f

theorem isGraceful_def (G : SimpleGraph V) :
    G.IsGraceful = ∃ f, G.IsGracefulLabeling f := by rfl

@[simp, grind =] theorem isGraceful_iff {G : SimpleGraph V} :
    G.IsGraceful ↔ ∃ f, G.IsGracefulLabeling f := by rfl

/-- A near-graceful labelling of `G` is an injective map `f : V → ℕ` taking values in
`[0, |E(G)| + 1]` whose induced edge-difference labels biject `G.edgeSet` onto either
`[1, |E(G)|]` or `[1, |E(G)| + 1] \ {|E(G)|}`. -/
def IsNearGracefulLabeling (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ G.edgeSet.ncard + 1) ∧
    (Set.BijOn (edgeDiffLabel f) G.edgeSet (Set.Icc 1 G.edgeSet.ncard) ∨
      Set.BijOn (edgeDiffLabel f) G.edgeSet
        (Set.Icc 1 (G.edgeSet.ncard + 1) \ {G.edgeSet.ncard}))

theorem isNearGracefulLabeling_def (G : SimpleGraph V) (f : V → ℕ) :
    G.IsNearGracefulLabeling f =
      (Function.Injective f ∧ (∀ v, f v ≤ G.edgeSet.ncard + 1) ∧
        (Set.BijOn (edgeDiffLabel f) G.edgeSet (Set.Icc 1 G.edgeSet.ncard) ∨
          Set.BijOn (edgeDiffLabel f) G.edgeSet
            (Set.Icc 1 (G.edgeSet.ncard + 1) \ {G.edgeSet.ncard}))) := by rfl

@[simp, grind =] theorem isNearGracefulLabeling_iff {G : SimpleGraph V} {f : V → ℕ} :
    G.IsNearGracefulLabeling f ↔
      Function.Injective f ∧ (∀ v, f v ≤ G.edgeSet.ncard + 1) ∧
        (Set.BijOn (edgeDiffLabel f) G.edgeSet (Set.Icc 1 G.edgeSet.ncard) ∨
          Set.BijOn (edgeDiffLabel f) G.edgeSet
            (Set.Icc 1 (G.edgeSet.ncard + 1) \ {G.edgeSet.ncard})) := by rfl

/-- A simple graph `G` is near-graceful if it admits a near-graceful vertex labelling. -/
def IsNearGraceful (G : SimpleGraph V) : Prop := ∃ f, G.IsNearGracefulLabeling f

theorem isNearGraceful_def (G : SimpleGraph V) :
    G.IsNearGraceful = ∃ f, G.IsNearGracefulLabeling f := by rfl

@[simp, grind =] theorem isNearGraceful_iff {G : SimpleGraph V} :
    G.IsNearGraceful ↔ ∃ f, G.IsNearGracefulLabeling f := by rfl

/-- A strict near-graceful labelling of `G` is an injective map `f : V → ℕ` into
`[0, |E(G)| + 1] \ {|E(G)|}` whose induced edge-difference labels biject `G.edgeSet` onto
`[1, |E(G)| + 1] \ {|E(G)|}`. -/
def IsStrictNearGracefulLabeling (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ G.edgeSet.ncard + 1 ∧ f v ≠ G.edgeSet.ncard) ∧
    Set.BijOn (edgeDiffLabel f) G.edgeSet
      (Set.Icc 1 (G.edgeSet.ncard + 1) \ {G.edgeSet.ncard})

theorem isStrictNearGracefulLabeling_def (G : SimpleGraph V) (f : V → ℕ) :
    G.IsStrictNearGracefulLabeling f =
      (Function.Injective f ∧ (∀ v, f v ≤ G.edgeSet.ncard + 1 ∧ f v ≠ G.edgeSet.ncard) ∧
        Set.BijOn (edgeDiffLabel f) G.edgeSet
          (Set.Icc 1 (G.edgeSet.ncard + 1) \ {G.edgeSet.ncard})) := by rfl

@[simp, grind =] theorem isStrictNearGracefulLabeling_iff {G : SimpleGraph V} {f : V → ℕ} :
    G.IsStrictNearGracefulLabeling f ↔
      Function.Injective f ∧ (∀ v, f v ≤ G.edgeSet.ncard + 1 ∧ f v ≠ G.edgeSet.ncard) ∧
        Set.BijOn (edgeDiffLabel f) G.edgeSet
          (Set.Icc 1 (G.edgeSet.ncard + 1) \ {G.edgeSet.ncard}) := by rfl

/-- A simple graph `G` is strictly near-graceful if it admits a strict near-graceful vertex
labelling. -/
def IsStrictNearGraceful (G : SimpleGraph V) : Prop := ∃ f, G.IsStrictNearGracefulLabeling f

theorem isStrictNearGraceful_def (G : SimpleGraph V) :
    G.IsStrictNearGraceful = ∃ f, G.IsStrictNearGracefulLabeling f := by rfl

@[simp, grind =] theorem isStrictNearGraceful_iff {G : SimpleGraph V} :
    G.IsStrictNearGraceful ↔ ∃ f, G.IsStrictNearGracefulLabeling f := by rfl

private lemma finite_of_injective_le {f : V → ℕ} {m : ℕ} (hinj : Function.Injective f)
    (hle : ∀ v, f v ≤ m) : Finite V := by
  rw [← Set.finite_univ_iff]
  exact ((Set.finite_Iic m).preimage hinj.injOn).subset fun v _ ↦ hle v

theorem IsGracefulLabeling.injective {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsGracefulLabeling f) : Function.Injective f := hf.1

theorem IsGracefulLabeling.le_edgeSet_ncard {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsGracefulLabeling f) (v : V) : f v ≤ G.edgeSet.ncard := hf.2.1 v

theorem IsGracefulLabeling.bijOn {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsGracefulLabeling f) :
    Set.BijOn (edgeDiffLabel f) G.edgeSet (Set.Icc 1 G.edgeSet.ncard) := hf.2.2

/-- Any graph admitting a graceful labelling has finitely many vertices. -/
theorem IsGracefulLabeling.finite_verts {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsGracefulLabeling f) : Finite V :=
  finite_of_injective_le hf.injective hf.le_edgeSet_ncard

/-- Any graph admitting a graceful labelling has a finite edge set. -/
theorem IsGracefulLabeling.finite_edgeSet {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsGracefulLabeling f) : G.edgeSet.Finite := by
  have := hf.finite_verts; exact Set.toFinite G.edgeSet

theorem IsGraceful.finite_verts {G : SimpleGraph V} (h : G.IsGraceful) : Finite V :=
  let ⟨_, hf⟩ := h; hf.finite_verts

theorem IsGraceful.finite_edgeSet {G : SimpleGraph V} (h : G.IsGraceful) : G.edgeSet.Finite :=
  let ⟨_, hf⟩ := h; hf.finite_edgeSet

theorem IsNearGracefulLabeling.injective {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsNearGracefulLabeling f) : Function.Injective f := hf.1

theorem IsNearGracefulLabeling.le_edgeSet_ncard_add_one {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsNearGracefulLabeling f) (v : V) : f v ≤ G.edgeSet.ncard + 1 := hf.2.1 v

theorem IsNearGracefulLabeling.bijOn {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsNearGracefulLabeling f) :
    Set.BijOn (edgeDiffLabel f) G.edgeSet (Set.Icc 1 G.edgeSet.ncard) ∨
      Set.BijOn (edgeDiffLabel f) G.edgeSet
        (Set.Icc 1 (G.edgeSet.ncard + 1) \ {G.edgeSet.ncard}) := hf.2.2

theorem IsNearGracefulLabeling.finite_verts {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsNearGracefulLabeling f) : Finite V :=
  finite_of_injective_le hf.injective hf.le_edgeSet_ncard_add_one

theorem IsNearGracefulLabeling.finite_edgeSet {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsNearGracefulLabeling f) : G.edgeSet.Finite := by
  have := hf.finite_verts; exact Set.toFinite G.edgeSet

theorem IsNearGraceful.finite_verts {G : SimpleGraph V} (h : G.IsNearGraceful) : Finite V :=
  let ⟨_, hf⟩ := h; hf.finite_verts

theorem IsNearGraceful.finite_edgeSet {G : SimpleGraph V} (h : G.IsNearGraceful) :
    G.edgeSet.Finite := let ⟨_, hf⟩ := h; hf.finite_edgeSet

theorem IsStrictNearGracefulLabeling.injective {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsStrictNearGracefulLabeling f) : Function.Injective f := hf.1

theorem IsStrictNearGracefulLabeling.le_edgeSet_ncard_add_one {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsStrictNearGracefulLabeling f) (v : V) : f v ≤ G.edgeSet.ncard + 1 := (hf.2.1 v).1

theorem IsStrictNearGracefulLabeling.ne_edgeSet_ncard {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsStrictNearGracefulLabeling f) (v : V) : f v ≠ G.edgeSet.ncard := (hf.2.1 v).2

theorem IsStrictNearGracefulLabeling.bijOn {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsStrictNearGracefulLabeling f) :
    Set.BijOn (edgeDiffLabel f) G.edgeSet
      (Set.Icc 1 (G.edgeSet.ncard + 1) \ {G.edgeSet.ncard}) := hf.2.2

theorem IsStrictNearGracefulLabeling.finite_verts {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsStrictNearGracefulLabeling f) : Finite V :=
  finite_of_injective_le hf.injective hf.le_edgeSet_ncard_add_one

theorem IsStrictNearGracefulLabeling.finite_edgeSet {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsStrictNearGracefulLabeling f) : G.edgeSet.Finite := by
  have := hf.finite_verts; exact Set.toFinite G.edgeSet

theorem IsStrictNearGraceful.finite_verts {G : SimpleGraph V}
    (h : G.IsStrictNearGraceful) : Finite V := let ⟨_, hf⟩ := h; hf.finite_verts

theorem IsStrictNearGraceful.finite_edgeSet {G : SimpleGraph V}
    (h : G.IsStrictNearGraceful) : G.edgeSet.Finite := let ⟨_, hf⟩ := h; hf.finite_edgeSet

/-- Every graceful labelling is a near-graceful labelling. -/
theorem IsGracefulLabeling.isNearGracefulLabeling {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsGracefulLabeling f) : G.IsNearGracefulLabeling f :=
  ⟨hf.injective, fun v ↦ Nat.le_succ_of_le (hf.le_edgeSet_ncard v), Or.inl hf.bijOn⟩

theorem IsGraceful.isNearGraceful {G : SimpleGraph V} (h : G.IsGraceful) : G.IsNearGraceful :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isNearGracefulLabeling⟩

/-- Every strict near-graceful labelling is a near-graceful labelling. -/
theorem IsStrictNearGracefulLabeling.isNearGracefulLabeling {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsStrictNearGracefulLabeling f) : G.IsNearGracefulLabeling f :=
  ⟨hf.injective, hf.le_edgeSet_ncard_add_one, Or.inr hf.bijOn⟩

theorem IsStrictNearGraceful.isNearGraceful {G : SimpleGraph V} (h : G.IsStrictNearGraceful) :
    G.IsNearGraceful := let ⟨f, hf⟩ := h; ⟨f, hf.isNearGracefulLabeling⟩

/-- Graph isomorphisms preserve `edgeSet.ncard` unconditionally. -/
theorem Iso.edgeSet_ncard_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.edgeSet.ncard = H.edgeSet.ncard := by
  have hencard : G.edgeSet.encard = H.edgeSet.encard := by
    rw [← ENat.card_coe_set_eq, ← ENat.card_coe_set_eq]
    exact ENat.card_congr e.mapEdgeSet
  simp only [Set.ncard, hencard]

private lemma Iso.bijOn_Sym2_map {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    Set.BijOn (Sym2.map e) G.edgeSet H.edgeSet := by
  refine ⟨fun x hx ↦ ?_, fun x₁ _ x₂ _ h ↦ ?_, fun y hy ↦ ?_⟩
  · induction x using Sym2.ind with | _ u v => exact e.map_rel_iff.mpr hx
  · induction x₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction x₂ using Sym2.ind with
      | _ u₂ v₂ =>
        change s(e u₁, e v₁) = s(e u₂, e v₂) at h
        simp only [Sym2.eq_iff, e.injective.eq_iff] at h ⊢
        exact h
  · induction y using Sym2.ind with
    | _ u v => exact ⟨s(e.symm u, e.symm v), e.symm.map_rel_iff.mpr hy, by simp⟩

private lemma Iso.bijOn_edgeDiffLabel_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {f : W → ℕ} {T : Set ℕ} :
    Set.BijOn (edgeDiffLabel (f ∘ e)) G.edgeSet T ↔
      Set.BijOn (edgeDiffLabel f) H.edgeSet T := by
  constructor
  · intro h
    refine (h.comp e.symm.bijOn_Sym2_map).congr fun y _ ↦ ?_
    dsimp only [Function.comp_apply]
    rw [edgeDiffLabel_map]
    induction y using Sym2.ind with | _ u v => simp
  · intro h
    exact (h.comp e.bijOn_Sym2_map).congr fun x _ ↦ edgeDiffLabel_map f e x

/-- Precomposing by a graph isomorphism preserves graceful labellings. -/
theorem Iso.isGracefulLabeling_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {f : W → ℕ} : G.IsGracefulLabeling (f ∘ e) ↔ H.IsGracefulLabeling f := by
  simp only [isGracefulLabeling_iff, e.edgeSet_ncard_eq, e.bijOn_edgeDiffLabel_comp_iff]
  refine and_congr (e.toEquiv.injective_comp f) ?_
  refine and_congr ⟨fun h w ↦ ?_, fun h v ↦ h (e v)⟩ Iff.rfl
  simpa using h (e.symm w)

/-- Graph isomorphisms preserve gracefulness. -/
theorem Iso.isGraceful_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsGraceful ↔ H.IsGraceful :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, e.symm.isGracefulLabeling_comp_iff.mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f ∘ e, e.isGracefulLabeling_comp_iff.mpr hf⟩⟩

/-- Precomposing by a graph isomorphism preserves near-graceful labellings. -/
theorem Iso.isNearGracefulLabeling_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {f : W → ℕ} :
    G.IsNearGracefulLabeling (f ∘ e) ↔ H.IsNearGracefulLabeling f := by
  simp only [isNearGracefulLabeling_iff, e.edgeSet_ncard_eq, e.bijOn_edgeDiffLabel_comp_iff]
  refine and_congr (e.toEquiv.injective_comp f) ?_
  refine and_congr ⟨fun h w ↦ ?_, fun h v ↦ h (e v)⟩ Iff.rfl
  simpa using h (e.symm w)

theorem Iso.isNearGraceful_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsNearGraceful ↔ H.IsNearGraceful :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, e.symm.isNearGracefulLabeling_comp_iff.mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f ∘ e, e.isNearGracefulLabeling_comp_iff.mpr hf⟩⟩

/-- Precomposing by a graph isomorphism preserves strict near-graceful labellings. -/
theorem Iso.isStrictNearGracefulLabeling_comp_iff {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {f : W → ℕ} :
    G.IsStrictNearGracefulLabeling (f ∘ e) ↔ H.IsStrictNearGracefulLabeling f := by
  simp only [isStrictNearGracefulLabeling_iff, e.edgeSet_ncard_eq,
    e.bijOn_edgeDiffLabel_comp_iff]
  refine and_congr (e.toEquiv.injective_comp f) ?_
  refine and_congr ⟨fun h w ↦ ?_, fun h v ↦ h (e v)⟩ Iff.rfl
  simpa using h (e.symm w)

theorem Iso.isStrictNearGraceful_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsStrictNearGraceful ↔ H.IsStrictNearGraceful :=
  ⟨fun ⟨f, hf⟩ ↦ ⟨f ∘ e.symm, e.symm.isStrictNearGracefulLabeling_comp_iff.mpr hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨f ∘ e, e.isStrictNearGracefulLabeling_comp_iff.mpr hf⟩⟩

/-- The complementary labelling `v ↦ |E(G)| - f(v)` of a graceful labelling `f` is graceful. -/
theorem IsGracefulLabeling.complement {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsGracefulLabeling f) :
    G.IsGracefulLabeling (fun v ↦ G.edgeSet.ncard - f v) := by
  refine ⟨fun u v huv ↦ ?_, fun v ↦ Nat.sub_le _ _, ?_⟩
  · have hu := hf.le_edgeSet_ncard u
    have hv := hf.le_edgeSet_ncard v
    dsimp only at huv; exact hf.injective (by omega)
  · rw [edgeDiffLabel_const_sub hf.le_edgeSet_ncard]; exact hf.bijOn

/-- The complementary labelling `v ↦ |E(G)| + 1 - f(v)` of a near-graceful labelling `f` is
near-graceful. -/
theorem IsNearGracefulLabeling.complement {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsNearGracefulLabeling f) :
    G.IsNearGracefulLabeling (fun v ↦ G.edgeSet.ncard + 1 - f v) := by
  refine ⟨fun u v huv ↦ ?_, fun v ↦ Nat.sub_le _ _, ?_⟩
  · have hu := hf.le_edgeSet_ncard_add_one u
    have hv := hf.le_edgeSet_ncard_add_one v
    dsimp only at huv; exact hf.injective (by omega)
  · rw [edgeDiffLabel_const_sub hf.le_edgeSet_ncard_add_one]; exact hf.bijOn

/-- If a strict near-graceful labelling `f` avoids vertex label `1`, its complement
`v ↦ |E(G)| + 1 - f(v)` is again a strict near-graceful labelling and also avoids `1`. -/
theorem IsStrictNearGracefulLabeling.complement_of_ne_one {G : SimpleGraph V} {f : V → ℕ}
    (hf : G.IsStrictNearGracefulLabeling f) (h1 : ∀ v, f v ≠ 1) :
    G.IsStrictNearGracefulLabeling (fun v ↦ G.edgeSet.ncard + 1 - f v) ∧
      ∀ v, G.edgeSet.ncard + 1 - f v ≠ 1 := by
  refine ⟨⟨fun u v huv ↦ ?_, fun v ↦ ⟨Nat.sub_le _ _, ?_⟩, ?_⟩, fun v ↦ ?_⟩
  · have hu := hf.le_edgeSet_ncard_add_one u
    have hv := hf.le_edgeSet_ncard_add_one v
    dsimp only at huv; exact hf.injective (by omega)
  · have hv₁ := hf.le_edgeSet_ncard_add_one v
    have hv₂ := hf.ne_edgeSet_ncard v
    have hv₃ := h1 v
    dsimp only; omega
  · rw [edgeDiffLabel_const_sub hf.le_edgeSet_ncard_add_one]; exact hf.bijOn
  · have hv := hf.ne_edgeSet_ncard v; omega

end GracefulDefs

/-! ### 3. Rosa's $\alpha$-Labellings, $\hat{\alpha}$-Labellings, Bipartiteness, and Duality -/

section AlphaDefs

variable {V W : Type*}

/-- Rosa's $\alpha$-labelling with threshold `w : ℕ`: a graceful labelling `f` such that every
edge connects a vertex with label `≤ w` to a vertex with label `> w`. -/
def IsAlphaLabeling (G : SimpleGraph V) (f : V → ℕ) (w : ℕ) : Prop :=
  G.IsGracefulLabeling f ∧
    ∀ ⦃u v : V⦄, G.Adj u v → (f u ≤ w ∧ w < f v) ∨ (f v ≤ w ∧ w < f u)

theorem isAlphaLabeling_def (G : SimpleGraph V) (f : V → ℕ) (w : ℕ) :
    G.IsAlphaLabeling f w =
      (G.IsGracefulLabeling f ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (f u ≤ w ∧ w < f v) ∨ (f v ≤ w ∧ w < f u)) := by rfl

@[simp, grind =] theorem isAlphaLabeling_iff {G : SimpleGraph V} {f : V → ℕ} {w : ℕ} :
    G.IsAlphaLabeling f w ↔
      G.IsGracefulLabeling f ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (f u ≤ w ∧ w < f v) ∨ (f v ≤ w ∧ w < f u) := by rfl

/-- A simple graph `G` is an $\alpha$-graph if it admits an $\alpha$-labelling for some
threshold `w`. -/
def IsAlphaGraph (G : SimpleGraph V) : Prop := ∃ f w, G.IsAlphaLabeling f w

theorem isAlphaGraph_def (G : SimpleGraph V) :
    G.IsAlphaGraph = ∃ f w, G.IsAlphaLabeling f w := by rfl

@[simp, grind =] theorem isAlphaGraph_iff {G : SimpleGraph V} :
    G.IsAlphaGraph ↔ ∃ f w, G.IsAlphaLabeling f w := by rfl

/-- An $\hat{\alpha}$-labelling with threshold `w : ℕ`: a near-graceful labelling `f` such that
every edge connects a vertex with label `≤ w` to a vertex with label `> w`. -/
def IsAlphaHatLabeling (G : SimpleGraph V) (f : V → ℕ) (w : ℕ) : Prop :=
  G.IsNearGracefulLabeling f ∧
    ∀ ⦃u v : V⦄, G.Adj u v → (f u ≤ w ∧ w < f v) ∨ (f v ≤ w ∧ w < f u)

theorem isAlphaHatLabeling_def (G : SimpleGraph V) (f : V → ℕ) (w : ℕ) :
    G.IsAlphaHatLabeling f w =
      (G.IsNearGracefulLabeling f ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (f u ≤ w ∧ w < f v) ∨ (f v ≤ w ∧ w < f u)) := by rfl

@[simp, grind =] theorem isAlphaHatLabeling_iff {G : SimpleGraph V} {f : V → ℕ} {w : ℕ} :
    G.IsAlphaHatLabeling f w ↔
      G.IsNearGracefulLabeling f ∧
        ∀ ⦃u v : V⦄, G.Adj u v → (f u ≤ w ∧ w < f v) ∨ (f v ≤ w ∧ w < f u) := by rfl

/-- A simple graph `G` is an $\hat{\alpha}$-graph if it admits an $\hat{\alpha}$-labelling for
some threshold `w`. -/
def IsAlphaHatGraph (G : SimpleGraph V) : Prop := ∃ f w, G.IsAlphaHatLabeling f w

theorem isAlphaHatGraph_def (G : SimpleGraph V) :
    G.IsAlphaHatGraph = ∃ f w, G.IsAlphaHatLabeling f w := by rfl

@[simp, grind =] theorem isAlphaHatGraph_iff {G : SimpleGraph V} :
    G.IsAlphaHatGraph ↔ ∃ f w, G.IsAlphaHatLabeling f w := by rfl

theorem IsAlphaLabeling.isGracefulLabeling {G : SimpleGraph V} {f : V → ℕ} {w : ℕ}
    (hf : G.IsAlphaLabeling f w) : G.IsGracefulLabeling f := hf.1

theorem IsAlphaGraph.isGraceful {G : SimpleGraph V} (h : G.IsAlphaGraph) : G.IsGraceful :=
  let ⟨f, _, hf⟩ := h; ⟨f, hf.isGracefulLabeling⟩

theorem IsAlphaLabeling.isAlphaHatLabeling {G : SimpleGraph V} {f : V → ℕ} {w : ℕ}
    (hf : G.IsAlphaLabeling f w) : G.IsAlphaHatLabeling f w :=
  ⟨hf.1.isNearGracefulLabeling, hf.2⟩

theorem IsAlphaGraph.isAlphaHatGraph {G : SimpleGraph V} (h : G.IsAlphaGraph) :
    G.IsAlphaHatGraph := let ⟨f, w, hf⟩ := h; ⟨f, w, hf.isAlphaHatLabeling⟩

theorem IsAlphaHatLabeling.isNearGracefulLabeling {G : SimpleGraph V} {f : V → ℕ} {w : ℕ}
    (hf : G.IsAlphaHatLabeling f w) : G.IsNearGracefulLabeling f := hf.1

theorem IsAlphaHatGraph.isNearGraceful {G : SimpleGraph V} (h : G.IsAlphaHatGraph) :
    G.IsNearGraceful := let ⟨f, _, hf⟩ := h; ⟨f, hf.isNearGracefulLabeling⟩

/-- An $\alpha$-labelling with threshold `w` exhibits an explicit bipartition of `G` into
`{v | f v ≤ w}` and `{v | w < f v}`. -/
theorem IsAlphaLabeling.isBipartiteWith {G : SimpleGraph V} {f : V → ℕ} {w : ℕ}
    (hf : G.IsAlphaLabeling f w) :
    G.IsBipartiteWith {v : V | f v ≤ w} {v : V | w < f v} :=
  ⟨Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Nat.not_lt.mpr h₁ h₂,
    fun _ _ huv ↦ (hf.2 huv).imp id And.symm⟩

theorem IsAlphaLabeling.isBipartite {G : SimpleGraph V} {f : V → ℕ} {w : ℕ}
    (hf : G.IsAlphaLabeling f w) : G.IsBipartite := hf.isBipartiteWith.isBipartite

theorem IsAlphaGraph.isBipartite {G : SimpleGraph V} (h : G.IsAlphaGraph) : G.IsBipartite :=
  let ⟨_, _, hf⟩ := h; hf.isBipartite

/-- An $\hat{\alpha}$-labelling with threshold `w` exhibits an explicit bipartition of `G` into
`{v | f v ≤ w}` and `{v | w < f v}`. -/
theorem IsAlphaHatLabeling.isBipartiteWith {G : SimpleGraph V} {f : V → ℕ} {w : ℕ}
    (hf : G.IsAlphaHatLabeling f w) :
    G.IsBipartiteWith {v : V | f v ≤ w} {v : V | w < f v} :=
  ⟨Set.disjoint_left.mpr fun _ h₁ h₂ ↦ Nat.not_lt.mpr h₁ h₂,
    fun _ _ huv ↦ (hf.2 huv).imp id And.symm⟩

theorem IsAlphaHatLabeling.isBipartite {G : SimpleGraph V} {f : V → ℕ} {w : ℕ}
    (hf : G.IsAlphaHatLabeling f w) : G.IsBipartite := hf.isBipartiteWith.isBipartite

theorem IsAlphaHatGraph.isBipartite {G : SimpleGraph V} (h : G.IsAlphaHatGraph) :
    G.IsBipartite := let ⟨_, _, hf⟩ := h; hf.isBipartite

/-- Precomposing by a graph isomorphism preserves $\alpha$-labellings. -/
theorem Iso.isAlphaLabeling_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {f : W → ℕ} {w : ℕ} : G.IsAlphaLabeling (f ∘ e) w ↔ H.IsAlphaLabeling f w := by
  simp only [isAlphaLabeling_iff, e.isGracefulLabeling_comp_iff, Function.comp_apply]
  refine and_congr_right' ⟨fun h x y hxy ↦ ?_, fun h u v huv ↦ h (e.map_rel_iff.mpr huv)⟩
  simpa using h (e.symm.map_rel_iff.mpr hxy)

theorem Iso.isAlphaGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsAlphaGraph ↔ H.IsAlphaGraph :=
  ⟨fun ⟨f, w, hf⟩ ↦ ⟨f ∘ e.symm, w, e.symm.isAlphaLabeling_comp_iff.mpr hf⟩,
    fun ⟨f, w, hf⟩ ↦ ⟨f ∘ e, w, e.isAlphaLabeling_comp_iff.mpr hf⟩⟩

/-- Precomposing by a graph isomorphism preserves $\hat{\alpha}$-labellings. -/
theorem Iso.isAlphaHatLabeling_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {f : W → ℕ} {w : ℕ} : G.IsAlphaHatLabeling (f ∘ e) w ↔ H.IsAlphaHatLabeling f w := by
  simp only [isAlphaHatLabeling_iff, e.isNearGracefulLabeling_comp_iff, Function.comp_apply]
  refine and_congr_right' ⟨fun h x y hxy ↦ ?_, fun h u v huv ↦ h (e.map_rel_iff.mpr huv)⟩
  simpa using h (e.symm.map_rel_iff.mpr hxy)

theorem Iso.isAlphaHatGraph_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsAlphaHatGraph ↔ H.IsAlphaHatGraph :=
  ⟨fun ⟨f, w, hf⟩ ↦ ⟨f ∘ e.symm, w, e.symm.isAlphaHatLabeling_comp_iff.mpr hf⟩,
    fun ⟨f, w, hf⟩ ↦ ⟨f ∘ e, w, e.isAlphaHatLabeling_comp_iff.mpr hf⟩⟩

/-- When `w < |E(G)|`, the complementary graceful labelling `v ↦ |E(G)| - f(v)` of an
$\alpha$-labelling with threshold `w` is an $\alpha$-labelling with threshold
`|E(G)| - 1 - w`. -/
theorem IsAlphaLabeling.complement {G : SimpleGraph V} {f : V → ℕ} {w : ℕ}
    (hf : G.IsAlphaLabeling f w) (hw : w < G.edgeSet.ncard) :
    G.IsAlphaLabeling (fun v ↦ G.edgeSet.ncard - f v) (G.edgeSet.ncard - 1 - w) := by
  refine ⟨hf.isGracefulLabeling.complement, fun u v huv ↦ ?_⟩
  have hu := hf.isGracefulLabeling.le_edgeSet_ncard u
  have hv := hf.isGracefulLabeling.le_edgeSet_ncard v
  dsimp only
  rcases hf.2 huv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inr ⟨by omega, by omega⟩
  · exact Or.inl ⟨by omega, by omega⟩

/-- Rosa's bipartite $\alpha$-dual of a vertex labelling `f : V → ℕ` at threshold `w`,
reflecting `[0, w]` via `x ↦ w - x` and `[w + 1, |E(G)|]` via `x ↦ |E(G)| + w + 1 - x`. -/
noncomputable def alphaDualLabeling (G : SimpleGraph V) (f : V → ℕ) (w : ℕ) (v : V) : ℕ :=
  if f v ≤ w then w - f v else G.edgeSet.ncard + w + 1 - f v

theorem alphaDualLabeling_def (G : SimpleGraph V) (f : V → ℕ) (w : ℕ) :
    G.alphaDualLabeling f w =
      fun v ↦ if f v ≤ w then w - f v else G.edgeSet.ncard + w + 1 - f v := by rfl

@[simp, grind =] theorem alphaDualLabeling_apply (G : SimpleGraph V) (f : V → ℕ) (w : ℕ) (v : V) :
    G.alphaDualLabeling f w v =
      if f v ≤ w then w - f v else G.edgeSet.ncard + w + 1 - f v := by rfl

/-- Rosa's $\alpha$-dual maps any vertex labelled `0` to the threshold `w`. -/
theorem alphaDualLabeling_eq_of_eq_zero {G : SimpleGraph V} {f : V → ℕ} {w : ℕ} {v₀ : V}
    (hv₀ : f v₀ = 0) : G.alphaDualLabeling f w v₀ = w := by simp [hv₀]

/-- Rosa's $\alpha$-duality theorem: for any $\alpha$-labelling `f` with threshold
`w ≤ |E(G)|`, the bipartite $\alpha$-dual `G.alphaDualLabeling f w` is again an
$\alpha$-labelling with the same threshold `w`. -/
theorem IsAlphaLabeling.alphaDualLabeling {G : SimpleGraph V} {f : V → ℕ} {w : ℕ}
    (hf : G.IsAlphaLabeling f w) (hw : w ≤ G.edgeSet.ncard) :
    G.IsAlphaLabeling (G.alphaDualLabeling f w) w := by
  set m := G.edgeSet.ncard
  have hle : ∀ v, G.alphaDualLabeling f w v ≤ m := fun v ↦ by
    have hv := hf.1.le_edgeSet_ncard v
    simp only [alphaDualLabeling_apply]; split_ifs <;> omega
  have hinj : Function.Injective (G.alphaDualLabeling f w) := fun u v huv ↦ by
    have hu := hf.1.le_edgeSet_ncard u
    have hv := hf.1.le_edgeSet_ncard v
    simp only [alphaDualLabeling_apply] at huv
    exact hf.1.injective (by split_ifs at huv <;> omega)
  have hrev : Set.BijOn (fun k ↦ m + 1 - k) (Set.Icc 1 m) (Set.Icc 1 m) := by
    refine ⟨fun k hk ↦ ?_, fun a ha b hb hab ↦ ?_, fun k hk ↦ ⟨m + 1 - k, ?_, ?_⟩⟩
    · simp only [Set.mem_Icc] at hk ⊢; omega
    · simp only [Set.mem_Icc] at ha hb; dsimp only at hab; omega
    · simp only [Set.mem_Icc] at hk ⊢; omega
    · simp only [Set.mem_Icc] at hk; dsimp only; omega
  have hbij : Set.BijOn (edgeDiffLabel (G.alphaDualLabeling f w)) G.edgeSet (Set.Icc 1 m) := by
    refine (hrev.comp hf.1.bijOn).congr fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have hu := hf.1.le_edgeSet_ncard u
      have hv := hf.1.le_edgeSet_ncard v
      have hadj : G.Adj u v := he
      dsimp only [Function.comp_apply]
      rcases hf.2 hadj with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have hdu : G.alphaDualLabeling f w u = w - f u := by simp [alphaDualLabeling_apply, h₁]
        have hdv : G.alphaDualLabeling f w v = m + w + 1 - f v := by
          simp [alphaDualLabeling_apply, Nat.not_le.mpr h₂, m]
        have he₁ : edgeDiffLabel (G.alphaDualLabeling f w) s(u, v) =
            (m + w + 1 - f v) - (w - f u) := by
          rw [Sym2.eq_swap, edgeDiffLabel_mk_of_le (by rw [hdu, hdv]; omega), hdu, hdv]
        have he₂ : edgeDiffLabel f s(u, v) = f v - f u := by
          rw [Sym2.eq_swap, edgeDiffLabel_mk_of_le (by omega)]
        rw [he₁, he₂]; omega
      · have hdu : G.alphaDualLabeling f w u = m + w + 1 - f u := by
          simp [alphaDualLabeling_apply, Nat.not_le.mpr h₂, m]
        have hdv : G.alphaDualLabeling f w v = w - f v := by simp [alphaDualLabeling_apply, h₁]
        have he₁ : edgeDiffLabel (G.alphaDualLabeling f w) s(u, v) =
            (m + w + 1 - f u) - (w - f v) := by
          rw [edgeDiffLabel_mk_of_le (by rw [hdu, hdv]; omega), hdu, hdv]
        have he₂ : edgeDiffLabel f s(u, v) = f u - f v := edgeDiffLabel_mk_of_le (by omega)
        rw [he₁, he₂]; omega
  refine ⟨⟨hinj, hle, hbij⟩, fun u v huv ↦ ?_⟩
  have hu := hf.1.le_edgeSet_ncard u
  have hv := hf.1.le_edgeSet_ncard v
  simp only [alphaDualLabeling_apply]
  rcases hf.2 huv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨by split_ifs; omega, by split_ifs <;> omega⟩
  · exact Or.inr ⟨by split_ifs; omega, by split_ifs <;> omega⟩

end AlphaDefs

/-! ### 4. Eulerian Parity Obstruction and Cycle Graphs -/

private lemma two_mul_sum_Icc_one : ∀ m : ℕ, 2 * ∑ x ∈ Finset.Icc 1 m, x = m * (m + 1)
  | 0 => by simp
  | m + 1 => by
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), mul_add, two_mul_sum_Icc_one m]; ring

/-- Rosa's Eulerian parity obstruction (typeclass-free form): if `G` is graceful and every
vertex of `G` has an even number of neighbours (`∀ v, Even (G.neighborSet v).ncard`), then
`|E(G)| ≡ 0` or `|E(G)| ≡ 3` modulo `4`. -/
theorem IsGraceful.edgeSet_ncard_mod_four_eq_zero_or_three_of_even_ncard_neighborSet
    {V : Type*} {G : SimpleGraph V} (h : G.IsGraceful)
    (heven : ∀ v : V, Even (G.neighborSet v).ncard) :
    G.edgeSet.ncard % 4 = 0 ∨ G.edgeSet.ncard % 4 = 3 := by
  obtain ⟨f, hf⟩ := h
  have : Finite V := hf.finite_verts
  classical
  cases nonempty_fintype V
  set m := G.edgeSet.ncard
  let edgeSum : Sym2 V → ℕ := Sym2.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm _ _⟩
  let edgeMin : Sym2 V → ℕ := Sym2.lift ⟨fun u v ↦ min (f u) (f v), fun u v ↦ min_comm _ _⟩
  have hedgeSum : ∀ e : Sym2 V, edgeSum e = edgeDiffLabel f e + 2 * edgeMin e := fun e ↦ by
    induction e using Sym2.ind with
    | _ u v => dsimp only [edgeSum, edgeMin, Sym2.lift_mk]; simp only [edgeDiffLabel_mk]; omega
  have hdart_vert : ∑ d : G.Dart, f d.fst = ∑ v : V, G.degree v * f v := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcongr : ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), f d.fst =
        ∑ _d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = v), f v :=
      Finset.sum_congr rfl fun d hd ↦ by rw [(Finset.mem_filter.mp hd).2]
    rw [hcongr, Finset.sum_const, G.dart_fst_fiber_card_eq_degree v, smul_eq_mul]
  have hdart_edge : ∑ d : G.Dart, f d.fst = ∑ e ∈ G.edgeFinset, edgeSum e := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := Dart.edge) (t := G.edgeFinset)
      (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem)]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have he' : e ∈ G.edgeSet := G.mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | _ u v =>
      let d₀ : G.Dart := ⟨(u, v), he'⟩
      have hfib : Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) = {d₀, d₀.symm} :=
        d₀.edge_fiber
      rw [hfib, Finset.sum_pair d₀.symm_ne.symm]; rfl
  have hdvd_vert : 2 ∣ ∑ v : V, G.degree v * f v := Finset.dvd_sum fun v _ ↦ by
    obtain ⟨k, hk⟩ := G.ncard_neighborSet v ▸ heven v
    exact ⟨k * f v, by rw [hk]; ring⟩
  have hsum_split : ∑ e ∈ G.edgeFinset, edgeSum e =
      (∑ e ∈ G.edgeFinset, edgeDiffLabel f e) + 2 * ∑ e ∈ G.edgeFinset, edgeMin e := by
    simp only [hedgeSum, Finset.sum_add_distrib, Finset.mul_sum]
  rw [← hdart_vert, hdart_edge, hsum_split] at hdvd_vert
  have hdvd_diff : 2 ∣ ∑ e ∈ G.edgeFinset, edgeDiffLabel f e :=
    (Nat.dvd_add_left (dvd_mul_right 2 _)).mp hdvd_vert
  have hsum_bij : ∑ e ∈ G.edgeFinset, edgeDiffLabel f e = ∑ x ∈ Finset.Icc 1 m, x :=
    Finset.sum_bij (fun e _ ↦ edgeDiffLabel f e)
      (fun e he ↦ Finset.mem_Icc.mpr (hf.bijOn.mapsTo (G.mem_edgeFinset.mp he)))
      (fun _ he₁ _ he₂ heq ↦
        hf.bijOn.injOn (G.mem_edgeFinset.mp he₁) (G.mem_edgeFinset.mp he₂) heq)
      (fun x hx ↦ by
        obtain ⟨e, he, rfl⟩ := hf.bijOn.surjOn (Finset.mem_Icc.mp hx)
        exact ⟨e, G.mem_edgeFinset.mpr he, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsum_bij] at hdvd_diff
  obtain ⟨k, hk⟩ := hdvd_diff
  have hgauss := two_mul_sum_Icc_one m
  rw [hk] at hgauss
  have hmod : (m / 4 * 4 + m % 4) * (m / 4 * 4 + m % 4 + 1) = 2 * (2 * k) := by
    have : m / 4 * 4 + m % 4 = m := Nat.div_add_mod' m 4
    rw [this, ← hgauss]
  rcases (by omega : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3) with h0 | h1 | h2 | h3
  · exact Or.inl h0
  · exfalso; rw [h1] at hmod
    have : (m / 4 * 4 + 1) * (m / 4 * 4 + 1 + 1) % 4 = 2 := by ring_nf; omega
    omega
  · exfalso; rw [h2] at hmod
    have : (m / 4 * 4 + 2) * (m / 4 * 4 + 2 + 1) % 4 = 2 := by ring_nf; omega
    omega
  · exact Or.inr h3

/-- Rosa's Eulerian parity obstruction: if a locally finite simple graph `G` is graceful and
every vertex has even degree (`∀ v, Even (G.degree v)`), then `|E(G)| ≡ 0` or `|E(G)| ≡ 3`
modulo `4`. -/
theorem IsGraceful.edgeSet_ncard_mod_four_eq_zero_or_three_of_even_degree
    {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (h : G.IsGraceful)
    (heven : ∀ v : V, Even (G.degree v)) :
    G.edgeSet.ncard % 4 = 0 ∨ G.edgeSet.ncard % 4 = 3 :=
  h.edgeSet_ncard_mod_four_eq_zero_or_three_of_even_ncard_neighborSet <| by
    simpa only [ncard_neighborSet] using heven

private lemma fin_add_one_val {m : ℕ} [NeZero m] (i : Fin m) :
    (i + 1).val = if i.val + 1 < m then i.val + 1 else 0 := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [Fin.val_add, Fin.val_one']
  by_cases h1 : m = 1
  · subst h1; simp
  · rw [Nat.mod_eq_of_lt (by omega : 1 < m)]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have heq : i.val + 1 = m := by omega
      simp [heq]

private noncomputable def cycleEdgeEquiv {m : ℕ} (hm : 3 ≤ m) :
    Fin m ≃ (cycleGraph m).edgeSet := by
  have : NeZero m := ⟨by omega⟩
  refine Equiv.ofBijective
    (fun i ↦ ⟨s(i, i + 1), TauCeti.cycleGraph_adj_add_one hm i⟩) ⟨?_, ?_⟩
  · intro i j hij
    have hs : (s(i, i + 1) : Sym2 (Fin m)) = s(j, j + 1) := congrArg Subtype.val hij
    rw [Sym2.eq_iff] at hs
    rcases hs with ⟨h₁, _⟩ | ⟨rfl, h₂⟩
    · exact h₁
    · exfalso
      have hj1 := fin_add_one_val j
      have hj2 := fin_add_one_val (j + 1)
      have hval : ((j + 1 + 1 : Fin m)).val = j.val := congrArg Fin.val h₂
      split_ifs at hj1 hj2 <;> omega
  · rintro ⟨x, hx⟩
    induction x using Sym2.ind with
    | _ u v =>
      have hadj : (cycleGraph m).Adj u v := hx
      rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj hadj with h | h
      · exact ⟨u, Subtype.ext (by dsimp only; rw [h])⟩
      · exact ⟨v, Subtype.ext (by dsimp only; rw [h, Sym2.eq_swap])⟩

private lemma exists_succ_eq_of_mem_cycleGraph_edgeSet {m : ℕ} (hm : 3 ≤ m) [NeZero m]
    {e : Sym2 (Fin m)} (he : e ∈ (cycleGraph m).edgeSet) :
    ∃ j : Fin m, e = s(j, j + 1) := by
  obtain ⟨j, hj⟩ := (cycleEdgeEquiv hm).surjective ⟨e, he⟩
  exact ⟨j, (congrArg Subtype.val hj).symm⟩

/-- For `m ≥ 3`, the cycle graph `cycleGraph m` has exactly `m` edges. -/
theorem edgeSet_ncard_cycleGraph {m : ℕ} (hm : 3 ≤ m) :
    (cycleGraph m).edgeSet.ncard = m := by
  have hencard : (cycleGraph m).edgeSet.encard = m := by
    rw [← ENat.card_coe_set_eq, ← ENat.card_congr (cycleEdgeEquiv hm),
      ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  simp [Set.ncard, hencard]

/-- Rosa's explicit vertex labelling of `cycleGraph (4 * n)` with threshold `2 * n - 1`:
even indices `2k` receive `k`, odd indices `2k + 1 < 2n` receive `4n - k`, and odd indices
`2k + 1 ≥ 2n` receive `4n - 1 - k` (omitting `3n`). -/
def rosaCycleFourLabeling (n : ℕ) (j : Fin (4 * n)) : ℕ :=
  if j.val % 2 = 0 then j.val / 2
  else if j.val < 2 * n then 4 * n - j.val / 2
  else 4 * n - 1 - j.val / 2

theorem rosaCycleFourLabeling_def (n : ℕ) :
    rosaCycleFourLabeling n = fun j : Fin (4 * n) ↦
      if j.val % 2 = 0 then j.val / 2
      else if j.val < 2 * n then 4 * n - j.val / 2
      else 4 * n - 1 - j.val / 2 := by rfl

@[simp, grind =] theorem rosaCycleFourLabeling_apply (n : ℕ) (j : Fin (4 * n)) :
    rosaCycleFourLabeling n j =
      if j.val % 2 = 0 then j.val / 2
      else if j.val < 2 * n then 4 * n - j.val / 2
      else 4 * n - 1 - j.val / 2 := by rfl

/-- Vertex `0` receives label `0` under Rosa's $C_{4n}$ labelling. -/
theorem rosaCycleFourLabeling_zero {n : ℕ} (hn : 1 ≤ n) :
    rosaCycleFourLabeling n ⟨0, by omega⟩ = 0 := by simp

private lemma edgeDiffLabel_rosaCycleFourLabeling_succ {n : ℕ} (hn : 1 ≤ n)
    [NeZero (4 * n)] (j : Fin (4 * n)) :
    edgeDiffLabel (rosaCycleFourLabeling n) s(j, j + 1) =
      if j.val < 2 * n then 4 * n - j.val
      else if j.val < 4 * n - 1 then 4 * n - 1 - j.val
      else 2 * n := by
  have hj1 := fin_add_one_val j
  simp only [edgeDiffLabel_mk, rosaCycleFourLabeling_apply]
  split_ifs at hj1 ⊢ <;> omega

/-- Rosa's theorem for $C_{4n}$: for every `n ≥ 1`, `rosaCycleFourLabeling n` is an
$\alpha$-labelling of `cycleGraph (4 * n)` with threshold `2 * n - 1`. -/
theorem isAlphaLabeling_rosaCycleFourLabeling {n : ℕ} (hn : 1 ≤ n) :
    (cycleGraph (4 * n)).IsAlphaLabeling (rosaCycleFourLabeling n) (2 * n - 1) := by
  have hm : 3 ≤ 4 * n := by omega
  have : NeZero (4 * n) := ⟨by omega⟩
  have hncard : (cycleGraph (4 * n)).edgeSet.ncard = 4 * n := edgeSet_ncard_cycleGraph hm
  have hinj : Function.Injective (rosaCycleFourLabeling n) := fun i j hij ↦ by
    ext; simp only [rosaCycleFourLabeling_apply] at hij; split_ifs at hij <;> omega
  have hle :
      ∀ j : Fin (4 * n), rosaCycleFourLabeling n j ≤ (cycleGraph (4 * n)).edgeSet.ncard :=
    fun j ↦ by rw [hncard]; simp only [rosaCycleFourLabeling_apply]; split_ifs <;> omega
  have hbij : Set.BijOn (edgeDiffLabel (rosaCycleFourLabeling n))
      (cycleGraph (4 * n)).edgeSet (Set.Icc 1 (cycleGraph (4 * n)).edgeSet.ncard) := by
    rw [hncard]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_, fun d hd ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := exists_succ_eq_of_mem_cycleGraph_edgeSet hm he
      rw [edgeDiffLabel_rosaCycleFourLabeling_succ hn j, Set.mem_Icc]
      split_ifs <;> omega
    · obtain ⟨j₁, rfl⟩ := exists_succ_eq_of_mem_cycleGraph_edgeSet hm he₁
      obtain ⟨j₂, rfl⟩ := exists_succ_eq_of_mem_cycleGraph_edgeSet hm he₂
      rw [edgeDiffLabel_rosaCycleFourLabeling_succ hn j₁,
        edgeDiffLabel_rosaCycleFourLabeling_succ hn j₂] at heq
      have hj : j₁ = j₂ := by ext; split_ifs at heq <;> omega
      rw [hj]
    · simp only [Set.mem_Icc] at hd
      by_cases hd₁ : 2 * n + 1 ≤ d
      · let j : Fin (4 * n) := ⟨4 * n - d, by omega⟩
        refine ⟨s(j, j + 1), TauCeti.cycleGraph_adj_add_one hm j, ?_⟩
        rw [edgeDiffLabel_rosaCycleFourLabeling_succ hn j]; simp only [j]; split_ifs <;> omega
      · by_cases hd₂ : d = 2 * n
        · let j : Fin (4 * n) := ⟨4 * n - 1, by omega⟩
          refine ⟨s(j, j + 1), TauCeti.cycleGraph_adj_add_one hm j, ?_⟩
          rw [edgeDiffLabel_rosaCycleFourLabeling_succ hn j]; simp only [j]; split_ifs <;> omega
        · let j : Fin (4 * n) := ⟨4 * n - 1 - d, by omega⟩
          refine ⟨s(j, j + 1), TauCeti.cycleGraph_adj_add_one hm j, ?_⟩
          rw [edgeDiffLabel_rosaCycleFourLabeling_succ hn j]; simp only [j]; split_ifs <;> omega
  refine ⟨⟨hinj, hle, hbij⟩, fun u v huv ↦ ?_⟩
  rcases TauCeti.eq_add_one_or_eq_add_one_of_cycleGraph_adj huv with rfl | rfl
  · have hu1 := fin_add_one_val u
    simp only [rosaCycleFourLabeling_apply]
    by_cases hpar : u.val % 2 = 0
    · exact Or.inl ⟨by split_ifs; omega, by split_ifs at hu1 ⊢ <;> omega⟩
    · exact Or.inr ⟨by split_ifs at hu1 ⊢ <;> omega, by split_ifs <;> omega⟩
  · have hv1 := fin_add_one_val v
    simp only [rosaCycleFourLabeling_apply]
    by_cases hpar : v.val % 2 = 0
    · exact Or.inr ⟨by split_ifs; omega, by split_ifs at hv1 ⊢ <;> omega⟩
    · exact Or.inl ⟨by split_ifs at hv1 ⊢ <;> omega, by split_ifs <;> omega⟩

/-- For every `n ≥ 1`, `rosaCycleFourLabeling n` is a graceful labelling of
`cycleGraph (4 * n)`. -/
theorem isGracefulLabeling_rosaCycleFourLabeling {n : ℕ} (hn : 1 ≤ n) :
    (cycleGraph (4 * n)).IsGracefulLabeling (rosaCycleFourLabeling n) :=
  (isAlphaLabeling_rosaCycleFourLabeling hn).isGracefulLabeling

/-- Every cycle of length divisible by `4` is graceful. -/
theorem isGraceful_cycleGraph_four_mul {n : ℕ} (hn : 1 ≤ n) :
    (cycleGraph (4 * n)).IsGraceful :=
  IsAlphaGraph.isGraceful ⟨rosaCycleFourLabeling n, 2 * n - 1,
    isAlphaLabeling_rosaCycleFourLabeling hn⟩

/-- The triangle `cycleGraph 3` is graceful (realized by vertex labels `0, 1, 3`). -/
theorem isGraceful_cycleGraph_three : (cycleGraph 3).IsGraceful := by
  let f : Fin 3 → ℕ := fun i ↦ if i.val = 0 then 0 else if i.val = 1 then 1 else 3
  refine ⟨f, fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
  · ext; simp only [f] at hij; split_ifs at hij <;> omega
  · rw [edgeSet_ncard_cycleGraph (by omega)]; simp only [f]; split_ifs <;> omega
  · rw [edgeSet_ncard_cycleGraph (by omega)]
    refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ heq ↦ ?_, fun d hd ↦ ?_⟩
    · obtain ⟨j, rfl⟩ := exists_succ_eq_of_mem_cycleGraph_edgeSet (by omega) he
      have hj1 := fin_add_one_val j
      rw [Set.mem_Icc]; simp only [edgeDiffLabel_mk, f]; split_ifs at hj1 ⊢ <;> omega
    · obtain ⟨j₁, rfl⟩ := exists_succ_eq_of_mem_cycleGraph_edgeSet (by omega) he₁
      obtain ⟨j₂, rfl⟩ := exists_succ_eq_of_mem_cycleGraph_edgeSet (by omega) he₂
      have h1 := fin_add_one_val j₁
      have h2 := fin_add_one_val j₂
      simp only [edgeDiffLabel_mk, f] at heq
      have hj : j₁ = j₂ := by ext; split_ifs at h1 h2 heq <;> omega
      rw [hj]
    · simp only [Set.mem_Icc] at hd
      rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3) with rfl | rfl | rfl
      · exact ⟨s(0, 1), by decide, by simp [f]⟩
      · exact ⟨s(1, 2), by decide, by simp [f]⟩
      · exact ⟨s(2, 0), by decide, by simp [f]⟩

/-- The triangle `cycleGraph 3` is not an $\alpha$-graph because it contains an odd cycle and
is therefore not bipartite. -/
theorem not_isAlphaGraph_cycleGraph_three : ¬(cycleGraph 3).IsAlphaGraph := by
  intro h
  obtain ⟨s, t, hst⟩ := h.isBipartite.exists_isBipartiteWith
  have h01 : (cycleGraph 3).Adj 0 1 := by decide
  have h12 : (cycleGraph 3).Adj 1 2 := by decide
  have h20 : (cycleGraph 3).Adj 2 0 := by decide
  rcases hst.mem_of_adj h01 with ⟨h0s, h1t⟩ | ⟨h0t, h1s⟩
  · rcases hst.mem_of_adj h12 with ⟨h1s, _⟩ | ⟨_, h2s⟩
    · exact Set.disjoint_left.mp hst.disjoint h1s h1t
    · rcases hst.mem_of_adj h20 with ⟨_, h0t⟩ | ⟨h2t, _⟩
      · exact Set.disjoint_left.mp hst.disjoint h0s h0t
      · exact Set.disjoint_left.mp hst.disjoint h2s h2t
  · rcases hst.mem_of_adj h12 with ⟨_, h2t⟩ | ⟨h1t, _⟩
    · rcases hst.mem_of_adj h20 with ⟨h2s, _⟩ | ⟨_, h0s⟩
      · exact Set.disjoint_left.mp hst.disjoint h2s h2t
      · exact Set.disjoint_left.mp hst.disjoint h0s h0t
    · exact Set.disjoint_left.mp hst.disjoint h1s h1t

/-- Rosa's parity obstruction for graceful cycles: if `cycleGraph m` (`m ≥ 3`) is graceful,
then `m ≡ 0` or `m ≡ 3` modulo `4`. -/
theorem IsGraceful.mod_four_eq_zero_or_three_of_cycleGraph {m : ℕ} (hm : 3 ≤ m)
    (h : (cycleGraph m).IsGraceful) : m % 4 = 0 ∨ m % 4 = 3 := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 3 := ⟨m - 3, by omega⟩
  have hmod := h.edgeSet_ncard_mod_four_eq_zero_or_three_of_even_degree fun v ↦ by
    rw [cycleGraph_degree_three_le]; exact ⟨1, rfl⟩
  rwa [edgeSet_ncard_cycleGraph hm] at hmod

/-- The pentagon `cycleGraph 5` is not graceful (`5 % 4 = 1`). -/
theorem not_isGraceful_cycleGraph_five : ¬(cycleGraph 5).IsGraceful := fun h ↦ by
  have := h.mod_four_eq_zero_or_three_of_cycleGraph (by omega); omega

/-- The hexagon `cycleGraph 6` is not graceful (`6 % 4 = 2`). -/
theorem not_isGraceful_cycleGraph_six : ¬(cycleGraph 6).IsGraceful := fun h ↦ by
  have := h.mod_four_eq_zero_or_three_of_cycleGraph (by omega); omega

end SimpleGraph
