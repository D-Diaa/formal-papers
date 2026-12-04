module

public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.OneEndedStructure
public import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.InfiniteMenger

/-!
# Crossings, Separations, and Seymour–Thomassen Structural Reductions

Pure graph-theoretic infrastructure for planar/non-crossing cycle decompositions of finite simple
graphs (Seymour–Robertson–Thomassen two-disjoint-paths reduction machinery):

* Definitions and cyclic-rotation invariance of `SimpleGraph.HasCycle`, `SimpleGraph.NoCrossCycle`,
  `SimpleGraph.WeakFourConn`, and `SimpleGraph.InternalFourConn`.
* `SimpleGraph.reduce_to_connected_fourCycle`: adding the outer 4-cycle and restricting to the
  connected component of `w₁`, preserving Wagner planarity backwards.
* `SimpleGraph.internalFourConn_of_weakFourConn`: upgrading weak 4-connectivity when every
  internal vertex has degree `≥ 4`.
* `SimpleGraph.degLeThree_reduction`: replacing an internal vertex `v ∉ C` of degree `≤ 3` by a
  clique on its neighbors preserves `Connected`, `HasCycle`, `NoCrossCycle`, and `WeakFourConn`.
* `SimpleGraph.chord_split`: splitting along a chord of `C` into two induced graphs with shorter
  outer cycles.
* `SimpleGraph.contractBoundaryEdge_preserves`: contracting a boundary-incident edge `x–v`
  (`x ∈ C`, `v ∉ C`) when no nontrivial 4-separation exists.
* `SimpleGraph.menger_three_to_cycle`: 3-path-or-3-separator dichotomy to a cycle avoiding `x ∈ C`.

(The 4-separation wheel decomposition `SimpleGraph.fourSep_wheel_decomp` lives in the companion
module `PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.FourSepWheel`.)

## Main declarations

* `SimpleGraph.HasCycle`, `SimpleGraph.NoCrossCycle`, `SimpleGraph.WeakFourConn`,
  `SimpleGraph.InternalFourConn`
* `SimpleGraph.HasCycle.rotate`, `SimpleGraph.NoCrossCycle.rotate`,
  `SimpleGraph.WeakFourConn.rotate`, `SimpleGraph.InternalFourConn.rotate`
* `SimpleGraph.reduce_to_connected_fourCycle`, `SimpleGraph.internalFourConn_of_weakFourConn`,
  `SimpleGraph.degLeThree_reduction`, `SimpleGraph.chord_split`,
  `SimpleGraph.contractBoundaryEdge_preserves`, `SimpleGraph.menger_three_to_cycle`

## Source correspondence

Under standard Lean axioms, graph-separation and crossing-cycle reduction machinery supporting the
planar/Wagner
minor structure theorems in `PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive`.
-/

@[expose] public section

namespace SimpleGraph

universe u

/-! ### 1. Cycle, Non-Crossing, and Connectivity Predicates -/

section CycleDefs

variable {U : Type u}

/-- A simple cycle in `G` given by a list `C` of length `≥ 3` without duplicates and with
consecutive vertices (cyclically) adjacent in `G`. -/
def HasCycle (G : SimpleGraph U) (C : List U) : Prop :=
  3 ≤ C.length ∧ C.Nodup ∧
  ∀ i : Fin C.length, G.Adj (C.get i)
    (C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)

lemma hasCycle_def (G : SimpleGraph U) (C : List U) :
    G.HasCycle C = (3 ≤ C.length ∧ C.Nodup ∧
      ∀ i : Fin C.length, G.Adj (C.get i)
        (C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩)) := rfl

@[simp]
lemma hasCycle_iff {G : SimpleGraph U} {C : List U} :
    G.HasCycle C ↔ 3 ≤ C.length ∧ C.Nodup ∧
      ∀ i : Fin C.length, G.Adj (C.get i)
        (C.get ⟨(i.1 + 1) % C.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.2)⟩) := Iff.rfl

/-- `G` has no pair of vertex-disjoint crossing paths between alternating quadruples on `C`. -/
def NoCrossCycle (G : SimpleGraph U) (C : List U) : Prop :=
  ∀ (i₁ i₂ i₃ i₄ : Fin C.length), i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
    ¬ ∃ (p₁ : G.Walk (C.get i₁) (C.get i₃)) (p₂ : G.Walk (C.get i₂) (C.get i₄)),
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support

lemma noCrossCycle_def (G : SimpleGraph U) (C : List U) :
    G.NoCrossCycle C = (∀ (i₁ i₂ i₃ i₄ : Fin C.length), i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
      ¬ ∃ (p₁ : G.Walk (C.get i₁) (C.get i₃)) (p₂ : G.Walk (C.get i₂) (C.get i₄)),
        p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support) := rfl

@[simp]
lemma noCrossCycle_iff {G : SimpleGraph U} {C : List U} :
    G.NoCrossCycle C ↔ ∀ (i₁ i₂ i₃ i₄ : Fin C.length), i₁ < i₂ → i₂ < i₃ → i₃ < i₄ →
      ¬ ∃ (p₁ : G.Walk (C.get i₁) (C.get i₃)) (p₂ : G.Walk (C.get i₂) (C.get i₄)),
        p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support := Iff.rfl

/-- Every separation `(A, B)` of order `≤ 3` with `C ⊆ A` has at most one vertex in `B \ A`. -/
def WeakFourConn (G : SimpleGraph U) (C : List U) : Prop :=
  ∀ A B : Set U, G.IsSeparation A B → (∀ x ∈ C, x ∈ A) →
    (A ∩ B).encard ≤ 3 → (B \ A).Subsingleton

lemma weakFourConn_def (G : SimpleGraph U) (C : List U) :
    G.WeakFourConn C = (∀ A B : Set U, G.IsSeparation A B → (∀ x ∈ C, x ∈ A) →
      (A ∩ B).encard ≤ 3 → (B \ A).Subsingleton) := rfl

@[simp]
lemma weakFourConn_iff {G : SimpleGraph U} {C : List U} :
    G.WeakFourConn C ↔ ∀ A B : Set U, G.IsSeparation A B → (∀ x ∈ C, x ∈ A) →
      (A ∩ B).encard ≤ 3 → (B \ A).Subsingleton := Iff.rfl

/-- Every separation `(A, B)` of order `≤ 3` with `C ⊆ A` has `B \ A = ∅`. -/
def InternalFourConn (G : SimpleGraph U) (C : List U) : Prop :=
  ∀ A B : Set U, G.IsSeparation A B → (∀ x ∈ C, x ∈ A) →
    (A ∩ B).encard ≤ 3 → B \ A = ∅

lemma internalFourConn_def (G : SimpleGraph U) (C : List U) :
    G.InternalFourConn C = (∀ A B : Set U, G.IsSeparation A B → (∀ x ∈ C, x ∈ A) →
      (A ∩ B).encard ≤ 3 → B \ A = ∅) := rfl

@[simp]
lemma internalFourConn_iff {G : SimpleGraph U} {C : List U} :
    G.InternalFourConn C ↔ ∀ A B : Set U, G.IsSeparation A B → (∀ x ∈ C, x ∈ A) →
      (A ∩ B).encard ≤ 3 → B \ A = ∅ := Iff.rfl

lemma InternalFourConn.weakFourConn {G : SimpleGraph U} {C : List U}
    (h : G.InternalFourConn C) : G.WeakFourConn C := fun A B hs hC h3 ↦ by
  rw [h A B hs hC h3]; exact Set.subsingleton_empty

private lemma list_get_rotate {α : Type*} (C : List α) (r : ℕ) (i : Fin (C.rotate r).length) :
    (C.rotate r).get i = C.get ⟨(i.1 + r) % C.length, by
      have hlen : (C.rotate r).length = C.length := List.length_rotate C r
      exact Nat.mod_lt _ (by have := i.2; omega)⟩ := by
  simp [List.getElem_rotate]

/-- Rotation invariance of `HasCycle`. -/
theorem HasCycle.rotate {G : SimpleGraph U} {C : List U} (h : G.HasCycle C) (r : ℕ) :
    G.HasCycle (C.rotate r) := by
  have hlen : (C.rotate r).length = C.length := List.length_rotate C r
  refine ⟨by rw [hlen]; exact h.1, List.nodup_rotate.mpr h.2.1, fun i ↦ ?_⟩
  have hpos : 0 < C.length := by have := h.1; omega
  rw [list_get_rotate, list_get_rotate]
  have hmod : (((i.1 + 1) % (C.rotate r).length) + r) % C.length =
      (((i.1 + r) % C.length) + 1) % C.length := by
    simp only [hlen]
    conv_lhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    conv_rhs => rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    congr 1; omega
  convert h.2.2 ⟨(i.1 + r) % C.length, Nat.mod_lt _ hpos⟩ using 2
  exact Fin.ext hmod

/-- Cyclic-order preservation of crossing quadruples under list rotation. -/
theorem NoCrossCycle.rotate {G : SimpleGraph U} {C : List U} (h : G.NoCrossCycle C) (r : ℕ) :
    G.NoCrossCycle (C.rotate r) := by
  intro i₁ i₂ i₃ i₄ h12 h23 h34 ⟨p₁, p₂, hp₁, hp₂, hdisj⟩
  have hlen : (C.rotate r).length = C.length := List.length_rotate C r
  have hpos : 0 < C.length := by have := i₁.2; omega
  let r' := r % C.length
  let f : Fin (C.rotate r).length → Fin C.length := fun i ↦
    ⟨(i.1 + r) % C.length, Nat.mod_lt _ hpos⟩
  let q₁ := p₁.copy (list_get_rotate C r i₁) (list_get_rotate C r i₃)
  let q₂ := p₂.copy (list_get_rotate C r i₂) (list_get_rotate C r i₄)
  have hq₁ : q₁.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hp₁.support_nodup
  have hq₂ : q₂.IsPath := by rw [Walk.isPath_def, Walk.support_copy]; exact hp₂.support_nodup
  have hqd : q₁.support.Disjoint q₂.support := by
    simpa only [q₁, q₂, Walk.support_copy] using hdisj
  have hf_val : ∀ i : Fin (C.rotate r).length,
      (f i).1 = if i.1 + r' < C.length then i.1 + r' else i.1 + r' - C.length := fun i ↦ by
    have hi : i.1 < C.length := hlen ▸ i.2
    have hr' : r' < C.length := Nat.mod_lt _ hpos
    change (i.1 + r) % C.length = _
    rw [Nat.add_mod, show i.1 % C.length = i.1 from Nat.mod_eq_of_lt hi]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]; exact Nat.mod_eq_of_lt (by omega)
  have h12' : i₁.1 < i₂.1 := h12; have h23' : i₂.1 < i₃.1 := h23
  have h34' : i₃.1 < i₄.1 := h34; have hi4 : i₄.1 < C.length := hlen ▸ i₄.2
  have hdisj_rev : ∀ {a b c d : U} {w₁ : G.Walk a b} {w₂ : G.Walk c d},
      w₁.support.Disjoint w₂.support → w₁.reverse.support.Disjoint w₂.support :=
    fun hd x hx1 hx2 ↦ hd (by rwa [Walk.support_reverse, List.mem_reverse] at hx1) hx2
  have hfi1 := hf_val i₁; have hfi2 := hf_val i₂
  have hfi3 := hf_val i₃; have hfi4 := hf_val i₄
  by_cases c4 : i₄.1 + r' < C.length
  · have c1 : i₁.1 + r' < C.length := by omega
    have c2 : i₂.1 + r' < C.length := by omega
    have c3 : i₃.1 + r' < C.length := by omega
    simp only [c1, c2, c3, c4, ↓reduceIte] at hfi1 hfi2 hfi3 hfi4
    exact h (f i₁) (f i₂) (f i₃) (f i₄) (Fin.lt_def.mpr (by omega))
      (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) ⟨q₁, q₂, hq₁, hq₂, hqd⟩
  · by_cases c3 : i₃.1 + r' < C.length
    · have c1 : i₁.1 + r' < C.length := by omega
      have c2 : i₂.1 + r' < C.length := by omega
      simp only [c1, c2, c3, c4, ↓reduceIte] at hfi1 hfi2 hfi3 hfi4
      exact h (f i₄) (f i₁) (f i₂) (f i₃) (Fin.lt_def.mpr (by omega))
        (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
        ⟨q₂.reverse, q₁, hq₂.reverse, hq₁, hdisj_rev hqd.symm⟩
    · by_cases c2 : i₂.1 + r' < C.length
      · have c1 : i₁.1 + r' < C.length := by omega
        simp only [c1, c2, c3, c4, ↓reduceIte] at hfi1 hfi2 hfi3 hfi4
        exact h (f i₃) (f i₄) (f i₁) (f i₂) (Fin.lt_def.mpr (by omega))
          (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
          ⟨q₁.reverse, q₂.reverse, hq₁.reverse, hq₂.reverse,
            (hdisj_rev (hdisj_rev hqd).symm).symm⟩
      · by_cases c1 : i₁.1 + r' < C.length
        · simp only [c1, c2, c3, c4, ↓reduceIte] at hfi1 hfi2 hfi3 hfi4
          exact h (f i₂) (f i₃) (f i₄) (f i₁) (Fin.lt_def.mpr (by omega))
            (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
            ⟨q₂, q₁.reverse, hq₂, hq₁.reverse, (hdisj_rev hqd).symm⟩
        · simp only [c1, c2, c3, c4, ↓reduceIte] at hfi1 hfi2 hfi3 hfi4
          exact h (f i₁) (f i₂) (f i₃) (f i₄) (Fin.lt_def.mpr (by omega))
            (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega)) ⟨q₁, q₂, hq₁, hq₂, hqd⟩

/-- Rotation invariance of `WeakFourConn`. -/
theorem WeakFourConn.rotate {G : SimpleGraph U} {C : List U} (h : G.WeakFourConn C) (r : ℕ) :
    G.WeakFourConn (C.rotate r) := fun A B hs hC h3 ↦
  h A B hs (fun x hx ↦ hC x (List.mem_rotate.mpr hx)) h3

/-- Rotation invariance of `InternalFourConn`. -/
theorem InternalFourConn.rotate {G : SimpleGraph U} {C : List U}
    (h : G.InternalFourConn C) (r : ℕ) : G.InternalFourConn (C.rotate r) := fun A B hs hC h3 ↦
  h A B hs (fun x hx ↦ hC x (List.mem_rotate.mpr hx)) h3

end CycleDefs

/-! ### 2. Shared Helpers for Separations, Subtypes, and Walk Lifting -/

section SharedHelpers

variable {U : Type u}

/-- Convert a set separator `S` between `A` and `B` into a graph separation `(X, Y)` with
`A ⊆ X`, `B ⊆ Y`, and `X ∩ Y = S`. -/
lemma isSeparation_of_isSetSeparator {H : SimpleGraph U} {A B S : Set U}
    (hsep : H.IsSetSeparator A B S) :
    ∃ X Y : Set U, H.IsSeparation X Y ∧ A ⊆ X ∧ B ⊆ Y ∧ X ∩ Y = S := by
  let R : Set U := H.leftReach B S
  have hRS : Disjoint R S := Set.disjoint_left.mpr fun v ⟨_, _, p, hp⟩ ↦ hp v p.end_mem_support
  refine ⟨Rᶜ, R ∪ S, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · ext v; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
  · intro u hu v hv hadj
    have hvR : v ∈ R := hv.1.resolve_right (fun h ↦ hv.2 (Set.disjoint_right.mp hRS h))
    obtain ⟨b, hbB, p, hp⟩ := hvR
    exact hu.1 ⟨b, hbB, p.concat hadj.symm, fun x hx ↦ by
      simp only [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      exact hx.elim (hp x) (fun h ↦ h ▸ fun hs ↦ hu.2 (.inr hs))⟩
  · intro a haA ⟨b, hbB, p, hp⟩
    obtain ⟨v, hv, hvS⟩ := hsep a haA b hbB p.reverse
    exact hp v (by rwa [Walk.support_reverse, List.mem_reverse] at hv) hvS
  · intro b hbB
    by_cases hbS : b ∈ S
    · exact .inr hbS
    · exact .inl ⟨b, hbB, .nil, fun x hx ↦ by
        rw [Walk.support_nil, List.mem_singleton] at hx; exact hx ▸ hbS⟩
  · ext v; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ h2.resolve_left h1, fun h ↦ ⟨Set.disjoint_right.mp hRS h, .inr h⟩⟩

/-- Lift a separation `(A', B')` on a subtype `S : Set U` into `U` by placing `Sᶜ` on the left. -/
lemma sep_lift_left {G : SimpleGraph U} {S : Set U} {G' : SimpleGraph S}
    {A' B' : Set S} (hsep' : G'.IsSeparation A' B')
    (hsub : ∀ a b : S, G.Adj a.1 b.1 → G'.Adj a b)
    (hno : ∀ u ∉ S, ∀ b : S, b ∈ B' \ A' → ¬ G.Adj u b.1) :
    G.IsSeparation (Subtype.val '' A' ∪ Sᶜ) (Subtype.val '' B') ∧
    (Subtype.val '' A' ∪ Sᶜ) ∩ (Subtype.val '' B') = Subtype.val '' (A' ∩ B') ∧
    (Subtype.val '' B') \ (Subtype.val '' A' ∪ Sᶜ) = Subtype.val '' (B' \ A') := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · ext u; simp only [Set.mem_union, Set.mem_image, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hu : u ∈ S
    · exact (hsep'.1.symm ▸ Set.mem_univ (⟨u, hu⟩ : S)).elim
        (fun h ↦ .inl (.inl ⟨⟨u, hu⟩, h, rfl⟩)) (fun h ↦ .inr ⟨⟨u, hu⟩, h, rfl⟩)
    · exact .inl (.inr hu)
  · intro u hu w hw hadj
    obtain ⟨w', hw'B, rfl⟩ := hw.1
    have hw'A : w' ∉ A' := fun h ↦ hw.2 (.inl ⟨w', h, rfl⟩)
    rcases hu.1 with ⟨u', hu'A, rfl⟩ | huS
    · exact hsep'.2 ⟨hu'A, fun h ↦ hu.2 ⟨u', h, rfl⟩⟩ ⟨hw'B, hw'A⟩ (hsub u' w' hadj)
    · exact hno u huS w' ⟨hw'B, hw'A⟩ hadj
  · ext u; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨a, haA, rfl⟩ | huS, b, hbB, hba⟩
      · exact ⟨a, ⟨haA, Subtype.ext hba ▸ hbB⟩, rfl⟩
      · exact (huS (hba ▸ b.2)).elim
    · rintro ⟨a, ⟨haA, haB⟩, rfl⟩
      exact ⟨.inl ⟨a, haA, rfl⟩, ⟨a, haB, rfl⟩⟩
  · ext u; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨b, hbB, rfl⟩, hnot⟩
      exact ⟨b, ⟨hbB, fun hA ↦ hnot (.inl ⟨b, hA, rfl⟩)⟩, rfl⟩
    · rintro ⟨b, ⟨hbB, hbA⟩, rfl⟩
      refine ⟨⟨b, hbB, rfl⟩, fun h ↦ h.elim (fun ⟨a, haA, hab⟩ ↦ hbA (Subtype.ext hab ▸ haA))
        (fun hn ↦ hn b.2)⟩

/-- Lift a separation `(A', B')` on `S : Set U` into `U` by placing `Sᶜ` on both sides. -/
lemma sep_lift_both {G : SimpleGraph U} {S : Set U} {G' : SimpleGraph S}
    {A' B' : Set S} (hsep' : G'.IsSeparation A' B')
    (hsub : ∀ a b : S, G.Adj a.1 b.1 → G'.Adj a b) :
    G.IsSeparation (Subtype.val '' A' ∪ Sᶜ) (Subtype.val '' B' ∪ Sᶜ) ∧
    (Subtype.val '' A' ∪ Sᶜ) ∩ (Subtype.val '' B' ∪ Sᶜ) = Subtype.val '' (A' ∩ B') ∪ Sᶜ ∧
    (Subtype.val '' B' ∪ Sᶜ) \ (Subtype.val '' A' ∪ Sᶜ) = Subtype.val '' (B' \ A') := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · ext u; simp only [Set.mem_union, Set.mem_image, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hu : u ∈ S
    · exact (hsep'.1.symm ▸ Set.mem_univ (⟨u, hu⟩ : S)).elim
        (fun h ↦ .inl (.inl ⟨⟨u, hu⟩, h, rfl⟩)) (fun h ↦ .inr (.inl ⟨⟨u, hu⟩, h, rfl⟩))
    · exact .inl (.inr hu)
  · intro u hu w hw hadj
    have huS : u ∈ S := by by_contra hn; exact hu.2 (.inr hn)
    have hwS : w ∈ S := by by_contra hn; exact hw.2 (.inr hn)
    have huA : (⟨u, huS⟩ : S) ∈ A' \ B' :=
      ⟨hu.1.elim (fun ⟨a, haA, hau⟩ ↦ (Subtype.ext hau : a = ⟨u, huS⟩) ▸ haA)
        (fun hn ↦ (hn huS).elim), fun hB ↦ hu.2 (.inl ⟨⟨u, huS⟩, hB, rfl⟩)⟩
    have hwB : (⟨w, hwS⟩ : S) ∈ B' \ A' :=
      ⟨hw.1.elim (fun ⟨b, hbB, hbw⟩ ↦ (Subtype.ext hbw : b = ⟨w, hwS⟩) ▸ hbB)
        (fun hn ↦ (hn hwS).elim), fun hA ↦ hw.2 (.inl ⟨⟨w, hwS⟩, hA, rfl⟩)⟩
    exact hsep'.2 huA hwB (hsub ⟨u, huS⟩ ⟨w, hwS⟩ hadj)
  · ext u; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨a, haA, rfl⟩ | huS, ⟨b, hbB, hba⟩ | huS2⟩
      · exact .inl ⟨a, ⟨haA, Subtype.ext hba ▸ hbB⟩, rfl⟩
      · exact (huS2 a.2).elim
      · exact (huS (hba ▸ b.2)).elim
      · exact .inr huS
    · rintro (⟨a, ⟨haA, haB⟩, rfl⟩ | huS)
      · exact ⟨.inl ⟨a, haA, rfl⟩, .inl ⟨a, haB, rfl⟩⟩
      · exact ⟨.inr huS, .inr huS⟩
  · ext u; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_image, Set.mem_compl_iff]
    constructor
    · rintro ⟨⟨b, hbB, rfl⟩ | huS, hnot⟩
      · exact ⟨b, ⟨hbB, fun hA ↦ hnot (.inl ⟨b, hA, rfl⟩)⟩, rfl⟩
      · exact (hnot (.inr huS)).elim
    · rintro ⟨b, ⟨hbB, hbA⟩, rfl⟩
      refine ⟨.inl ⟨b, hbB, rfl⟩, fun h ↦ h.elim
        (fun ⟨a, haA, hab⟩ ↦ hbA (Subtype.ext hab ▸ haA)) (fun hn ↦ hn b.2)⟩

/-- Lift a cycle `C` to a subtype graph `G'` preserving edges of `G`. -/
lemma hasCycle_pmap {G : SimpleGraph U} {C : List U} (hC : G.HasCycle C)
    {P : U → Prop} {G' : SimpleGraph {u : U // P u}}
    (hmem : ∀ u ∈ C, P u) (hsub : ∀ a b : {u : U // P u}, G.Adj a.1 b.1 → G'.Adj a b) :
    G'.HasCycle (C.pmap (fun u hu ↦ ⟨u, hu⟩) hmem) := by
  let C' : List {u : U // P u} := C.pmap (fun u hu ↦ ⟨u, hu⟩) hmem
  have hlen : C'.length = C.length := List.length_pmap
  have hget : ∀ i : Fin C'.length, (C'.get i).1 = C.get ⟨i.1, hlen ▸ i.2⟩ := fun i ↦ by
    dsimp only [C']; simp only [List.get_eq_getElem, List.getElem_pmap]
  refine ⟨by rw [hlen]; exact hC.1, ?_, fun i ↦ ?_⟩
  · have hmap : C'.map Subtype.val = C := by simp [C', List.map_pmap]
    exact List.Nodup.of_map Subtype.val (by rw [hmap]; exact hC.2.1)
  · apply hsub; rw [hget, hget]
    convert hC.2.2 ⟨i.1, hlen ▸ i.2⟩ using 2
    exact Fin.ext (by simp)

/-- Derive a contradiction from `G.NoCrossCycle C` given vertex-disjoint crossing walks. -/
lemma noCross_contra_of_disjoint_walks {G : SimpleGraph U} {C : List U}
    (hnc : G.NoCrossCycle C) {j₁ j₂ j₃ j₄ : Fin C.length}
    (h12 : j₁ < j₂) (h23 : j₂ < j₃) (h34 : j₃ < j₄)
    {a₁ a₂ a₃ a₄ : U} (e1 : a₁ = C.get j₁) (e2 : a₂ = C.get j₂)
    (e3 : a₃ = C.get j₃) (e4 : a₄ = C.get j₄)
    (q₁ : G.Walk a₁ a₃) (q₂ : G.Walk a₂ a₄) (hd : q₁.support.Disjoint q₂.support) : False := by
  classical
  let p₁ := (q₁.copy e1 e3).toPath
  let p₂ := (q₂.copy e2 e4).toPath
  refine hnc j₁ j₂ j₃ j₄ h12 h23 h34 ⟨p₁.1, p₂.1, p₁.2, p₂.2, fun u hu1 hu2 ↦ ?_⟩
  have h1 := Walk.support_toPath_subset_support (q₁.copy e1 e3) hu1
  have h2 := Walk.support_toPath_subset_support (q₂.copy e2 e4) hu2
  rw [Walk.support_copy] at h1 h2; exact hd h1 h2

/-- Lift a walk along a map `f` when every edge of the walk maps to an edge of `G`. -/
lemma walk_lift_edges {W : Type*} {G : SimpleGraph U} {G' : SimpleGraph W}
    (f : W → U) {a b : W} (p : G'.Walk a b)
    (he : ∀ x y : W, s(x, y) ∈ p.edges → G.Adj (f x) (f y)) :
    ∃ q : G.Walk (f a) (f b), q.support = p.support.map f := by
  induction p with
  | nil => exact ⟨.nil, rfl⟩
  | @cons x y z _ r ih =>
    obtain ⟨q, hq⟩ := ih fun s t hst ↦ he s t (by simp [hst])
    exact ⟨.cons (he x y (by simp)) q, by simp [hq]⟩

private lemma walk_lift_via_vert {v : U} {G : SimpleGraph U} {G' : SimpleGraph {u : U // u ≠ v}}
    (hstep : ∀ s t : {u : U // u ≠ v}, G'.Adj s t →
      G.Adj s.1 t.1 ∨ (G.Adj s.1 v ∧ G.Adj v t.1))
    {a b : {u : U // u ≠ v}} (p : G'.Walk a b) :
    ∃ q : G.Walk a.1 b.1, ∀ u ∈ q.support, u = v ∨ ∃ s ∈ p.support, s.1 = u := by
  induction p with
  | nil => exact ⟨.nil, fun u hu ↦ by
      rw [Walk.support_nil, List.mem_singleton] at hu; exact .inr ⟨_, by simp, hu.symm⟩⟩
  | @cons s t w hst r ih =>
    obtain ⟨q, hq⟩ := ih
    rcases hstep s t hst with hG | ⟨hsv, hvt⟩
    · refine ⟨.cons hG q, fun u hu ↦ (List.mem_cons.mp hu).elim
        (fun h ↦ .inr ⟨s, by simp, h.symm⟩)
        (fun huq ↦ (hq u huq).imp id fun ⟨z, hz, hzu⟩ ↦ ⟨z, List.mem_cons_of_mem _ hz, hzu⟩)⟩
    · refine ⟨.cons hsv (.cons hvt q), fun u hu ↦ (List.mem_cons.mp hu).elim
        (fun h ↦ .inr ⟨s, by simp, h.symm⟩) fun hu1 ↦ (List.mem_cons.mp hu1).elim
        (fun h ↦ .inl h)
        (fun huq ↦ (hq u huq).imp id fun ⟨z, hz, hzu⟩ ↦ ⟨z, List.mem_cons_of_mem _ hz, hzu⟩)⟩

private lemma connected_bypass_vert {v : U} {G : SimpleGraph U}
    (hconn : G.Connected) {G' : SimpleGraph {u : U // u ≠ v}}
    (hne : Nonempty {u : U // u ≠ v})
    (hsub : ∀ a b : {u : U // u ≠ v}, G.Adj a.1 b.1 → G'.Adj a b)
    (hbypass : ∀ a b : {u : U // u ≠ v}, G.Adj v a.1 → G.Adj v b.1 → G'.Reachable a b) :
    G'.Connected := by
  have hwalk : ∀ (n : ℕ) {a b : U} (p : G.Walk a b), p.length ≤ n →
      ∀ (ha : a ≠ v) (hb : b ≠ v), G'.Reachable ⟨a, ha⟩ ⟨b, hb⟩ := by
    intro n
    induction n with
    | zero =>
      intro a b p hlen ha hb
      cases p with
      | nil => exact .refl _
      | cons => simp at hlen
    | succ n ih =>
      intro a b p hlen ha hb
      cases p with
      | nil => exact .refl _
      | @cons _ w _ haw r =>
        by_cases hwv : w = v
        · subst w
          cases r with
          | nil => exact (hb rfl).elim
          | @cons _ z _ hvz r' =>
            have hzv : z ≠ v := (G.ne_of_adj hvz).symm
            exact (hbypass ⟨a, ha⟩ ⟨z, hzv⟩ haw.symm hvz).trans
              (ih r' (by simp at hlen; omega) hzv hb)
        · exact (hsub ⟨a, ha⟩ ⟨w, hwv⟩ haw).reachable.trans
            (ih r (by simp at hlen; omega) hwv hb)
  exact (connected_iff G').mpr ⟨fun a b ↦ by
    obtain ⟨p⟩ := hconn.preconnected a.1 b.1; exact hwalk p.length p le_rfl a.2 b.2, hne⟩

end SharedHelpers

/-! ### 3. Theorems 7, 2, 1, and 3 -/

section BasicReductions

variable {U : Type u}

/-- **Theorem 7 (`menger_three_to_cycle`)**: in `G - x`, either there are 3 pairwise vertex-disjoint
paths from `a, b, c` to `C \ {x}` whose non-terminal vertices avoid `C`, or there is a separation
`(A, B)` of `G` with `C ⊆ A`, `x ∈ A ∩ B`, `{a, b, c} ⊆ B`, and `(A ∩ B).encard ≤ 3`. -/
theorem menger_three_to_cycle {U : Type u} [Finite U] (G : SimpleGraph U)
    {C : List U} (x a b c : U)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hax : a ≠ x) (hbx : b ≠ x) (hcx : c ≠ x) :
    (∃ (ta tb tc : {u : U // u ≠ x})
        (Pa : (G.induce {u : U | u ≠ x}).Walk ⟨a, hax⟩ ta)
        (Pb : (G.induce {u : U | u ≠ x}).Walk ⟨b, hbx⟩ tb)
        (Pc : (G.induce {u : U | u ≠ x}).Walk ⟨c, hcx⟩ tc),
      ta.1 ∈ C ∧ tb.1 ∈ C ∧ tc.1 ∈ C ∧
      Pa.IsPath ∧ Pb.IsPath ∧ Pc.IsPath ∧
      (∀ v ∈ Pa.support, v ≠ ta → v.1 ∉ C) ∧
      (∀ v ∈ Pb.support, v ≠ tb → v.1 ∉ C) ∧
      (∀ v ∈ Pc.support, v ≠ tc → v.1 ∉ C) ∧
      Pa.support.Disjoint Pb.support ∧
      Pa.support.Disjoint Pc.support ∧
      Pb.support.Disjoint Pc.support) ∨
    (∃ A B : Set U, G.IsSeparation A B ∧ (∀ u ∈ C, u ∈ A) ∧ x ∈ A ∩ B ∧
      a ∈ B ∧ b ∈ B ∧ c ∈ B ∧ (A ∩ B).encard ≤ 3) := by
  classical
  let Ux := {u : U // u ≠ x}
  let Gx := G.induce {u : U | u ≠ x}
  let Ax : Set Ux := {⟨a, hax⟩, ⟨b, hbx⟩, ⟨c, hcx⟩}
  let Bx : Set Ux := {u : Ux | u.1 ∈ C}
  obtain ⟨k, Sx, hpaths, hSx_fin, hSx_card, hSx_sep⟩ :=
    exists_disjointPaths_and_setSeparator_of_finite (H := Gx)
      (Set.toFinite Ax) (Set.toFinite Bx)
  by_cases hk : 3 ≤ k
  · left
    obtain ⟨s₀, t₀, P₀, hs₀, ht₀, hP₀, hint₀, hdisj₀⟩ := hpaths
    let emb : Fin 3 → Fin k := fun i ↦ ⟨i.1, by omega⟩
    have hemb : Function.Injective emb := fun _ _ h ↦ Fin.ext (by
      simpa [emb] using congrArg Fin.val h)
    let s : Fin 3 → Ux := fun i ↦ s₀ (emb i)
    have hs_inj : Function.Injective s := fun i j h ↦ by
      by_contra hne
      have h1 : s i ∈ (P₀ (emb i)).support := (P₀ (emb i)).start_mem_support
      have h2 : s i ∈ (P₀ (emb j)).support := h ▸ (P₀ (emb j)).start_mem_support
      exact hdisj₀ (fun he ↦ hne (hemb he)) h1 h2
    have hsurj : ∀ u : Ux, (u = ⟨a, hax⟩ ∨ u = ⟨b, hbx⟩ ∨ u = ⟨c, hcx⟩) → ∃ i : Fin 3, s i = u := by
      intro u hu
      let T : Finset Ux := {⟨a, hax⟩, ⟨b, hbx⟩, ⟨c, hcx⟩}
      have hsub : Finset.image s Finset.univ ⊆ T := by
        intro v hv; obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
        have hsi : s i ∈ Ax := hs₀ (emb i); simpa [Ax, T] using hsi
      have hcard_t : T.card = 3 := by
        have h1 : (⟨b, hbx⟩ : Ux) ≠ ⟨c, hcx⟩ := fun h ↦ hbc (congrArg Subtype.val h)
        have h2 : (⟨a, hax⟩ : Ux) ≠ ⟨b, hbx⟩ := fun h ↦ hab (congrArg Subtype.val h)
        have h3 : (⟨a, hax⟩ : Ux) ≠ ⟨c, hcx⟩ := fun h ↦ hac (congrArg Subtype.val h)
        simp [T, h1, h2, h3]
      have heq := Finset.eq_of_subset_of_card_le hsub (by
        rw [Finset.card_image_of_injective _ hs_inj, Finset.card_univ, Fintype.card_fin, hcard_t])
      have hu_mem : u ∈ Finset.image s Finset.univ := by
        rw [heq]; rcases hu with rfl | rfl | rfl <;> simp [T]
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hu_mem; exact ⟨i, hi⟩
    have htrim : ∀ i : Fin 3, ∃ (t : Ux) (P : Gx.Walk (s i) t), t.1 ∈ C ∧ P.IsPath ∧
        (∀ v ∈ P.support, v ∈ (P₀ (emb i)).support) ∧ (∀ v ∈ P.support, v ≠ t → v.1 ∉ C) := by
      intro i
      by_cases hsC : (s i).1 ∈ C
      · exact ⟨s i, .nil, hsC, Walk.IsPath.nil,
          fun v hv ↦ by
            rw [Walk.support_nil, List.mem_singleton] at hv
            exact hv ▸ (P₀ (emb i)).start_mem_support,
          fun v hv hne ↦ by rw [Walk.support_nil, List.mem_singleton] at hv; exact (hne hv).elim⟩
      · refine ⟨t₀ (emb i), P₀ (emb i), ht₀ (emb i), hP₀ (emb i), fun _ h ↦ h, fun v hv hne ↦ ?_⟩
        by_cases hvs : v = s i
        · exact hvs ▸ hsC
        · exact (hint₀ (emb i) v hv hvs hne).2
    obtain ⟨ia, hia⟩ := hsurj ⟨a, hax⟩ (.inl rfl)
    obtain ⟨ib, hib⟩ := hsurj ⟨b, hbx⟩ (.inr (.inl rfl))
    obtain ⟨ic, hic⟩ := hsurj ⟨c, hcx⟩ (.inr (.inr rfl))
    have hiab : ia ≠ ib := fun h ↦ hab (congrArg Subtype.val (hia.symm.trans (h ▸ hib)))
    have hiac : ia ≠ ic := fun h ↦ hac (congrArg Subtype.val (hia.symm.trans (h ▸ hic)))
    have hibc : ib ≠ ic := fun h ↦ hbc (congrArg Subtype.val (hib.symm.trans (h ▸ hic)))
    obtain ⟨ta, Pa, hta, hPa, hPa_sub, hPa_int⟩ := htrim ia
    obtain ⟨tb, Pb, htb, hPb, hPb_sub, hPb_int⟩ := htrim ib
    obtain ⟨tc, Pc, htc, hPc, hPc_sub, hPc_int⟩ := htrim ic
    refine ⟨ta, tb, tc, Pa.copy hia rfl, Pb.copy hib rfl, Pc.copy hic rfl, hta, htb, htc,
      by rw [Walk.isPath_def, Walk.support_copy]; exact hPa.support_nodup,
      by rw [Walk.isPath_def, Walk.support_copy]; exact hPb.support_nodup,
      by rw [Walk.isPath_def, Walk.support_copy]; exact hPc.support_nodup,
      fun v hv ↦ hPa_int v (by simpa [Walk.support_copy] using hv),
      fun v hv ↦ hPb_int v (by simpa [Walk.support_copy] using hv),
      fun v hv ↦ hPc_int v (by simpa [Walk.support_copy] using hv),
      fun v h1 h2 ↦ hdisj₀ (fun h ↦ hiab (hemb h))
        (hPa_sub v (by simpa [Walk.support_copy] using h1))
        (hPb_sub v (by simpa [Walk.support_copy] using h2)),
      fun v h1 h2 ↦ hdisj₀ (fun h ↦ hiac (hemb h))
        (hPa_sub v (by simpa [Walk.support_copy] using h1))
        (hPc_sub v (by simpa [Walk.support_copy] using h2)),
      fun v h1 h2 ↦ hdisj₀ (fun h ↦ hibc (hemb h))
        (hPb_sub v (by simpa [Walk.support_copy] using h1))
        (hPc_sub v (by simpa [Walk.support_copy] using h2))⟩
  · right
    have hsep_symm : Gx.IsSetSeparator Bx Ax Sx := fun u hu v hv p ↦ by
      obtain ⟨w, hw, hwS⟩ := hSx_sep v hv u hu p.reverse
      exact ⟨w, by rwa [Walk.support_reverse, List.mem_reverse] at hw, hwS⟩
    obtain ⟨X', Y', hsep', hBX', hAY', hXY'⟩ := isSeparation_of_isSetSeparator hsep_symm
    obtain ⟨hsep, hAB_inter, -⟩ := sep_lift_both (G := G) (S := {u : U | u ≠ x}) hsep'
      (fun _ _ h ↦ h)
    have hcompl : ({u : U | u ≠ x})ᶜ = {x} := by ext u; simp
    rw [hcompl] at hsep hAB_inter
    rw [hXY'] at hAB_inter
    refine ⟨Subtype.val '' X' ∪ {x}, Subtype.val '' Y' ∪ {x}, hsep, fun u huC ↦ ?_,
      ⟨.inr rfl, .inr rfl⟩,
      .inl ⟨⟨a, hax⟩, hAY' (by simp [Ax]), rfl⟩,
      .inl ⟨⟨b, hbx⟩, hAY' (by simp [Ax]), rfl⟩,
      .inl ⟨⟨c, hcx⟩, hAY' (by simp [Ax]), rfl⟩, ?_⟩
    · by_cases hux : u = x
      · exact .inr hux
      · exact .inl ⟨⟨u, hux⟩, hBX' huC, rfl⟩
    · exact hAB_inter ▸ calc (Subtype.val '' Sx ∪ {x}).encard
          ≤ (Subtype.val '' Sx).encard + ({x} : Set U).encard := Set.encard_union_le _ _
        _ ≤ Sx.encard + 1 := add_le_add (Set.encard_image_le _ _) (by simp)
        _ = (k : ℕ∞) + 1 := by rw [← hSx_fin.cast_ncard_eq, hSx_card]
        _ ≤ 3 := by exact_mod_cast (show k + 1 ≤ 3 by omega)

/-- **Theorem 2 (`internalFourConn_of_weakFourConn`)**: if `G` is weakly 4-connected relative to
`C` and every vertex outside `C` has degree `≥ 4`, then `G` is internally 4-connected relative
to `C`. -/
theorem internalFourConn_of_weakFourConn {U : Type u} {G : SimpleGraph U} {C : List U}
    (hw : G.WeakFourConn C)
    (hdeg : ∀ v : U, v ∉ C → 4 ≤ (G.neighborSet v).encard) :
    G.InternalFourConn C := by
  intro A B hsep hC h3
  have hsub := hw A B hsep hC h3
  by_contra hne
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr hne
  have hN_sub : G.neighborSet v ⊆ A ∩ B := fun w hvw ↦ by
    have hwA : w ∈ A := by
      by_contra hwA'
      have heq := hsub ⟨(hsep.1.symm ▸ Set.mem_univ w).resolve_left hwA', hwA'⟩ hv
      exact G.ne_of_adj hvw heq.symm
    exact ⟨hwA, by by_contra hwB'; exact hsep.2 ⟨hwA, hwB'⟩ hv hvw.symm⟩
  exact absurd ((hdeg v (fun h ↦ hv.2 (hC v h))).trans
    ((Set.encard_le_encard hN_sub).trans h3)) (by decide)

private lemma isMinor_induce_of_isolated_compl {V F_V : Type*} {F : SimpleGraph F_V}
    {H : SimpleGraph V} {W : Set V}
    (hF_deg : ∀ x : F_V, ∃ y : F_V, F.Adj x y)
    (hiso : ∀ u ∉ W, ∀ v, ¬ H.Adj u v)
    (hm : IsMinor F H) : IsMinor F (H.induce W) := by
  obtain ⟨B, hB_ne, hB_conn, hB_disj, hB_adj⟩ := hm
  have hB_sub : ∀ x : F_V, B x ⊆ W := fun x u hu ↦ by
    obtain ⟨y, hxy⟩ := hF_deg x; obtain ⟨a, ha, b, -, hab⟩ := hB_adj hxy
    by_contra huW
    obtain ⟨p⟩ := (hB_conn x).preconnected ⟨u, hu⟩ ⟨a, ha⟩
    cases p with
    | nil => exact hiso u huW b hab
    | @cons _ w _ huw _ => exact hiso u huW w.1 huw
  refine ⟨fun x ↦ {w : W | w.1 ∈ B x},
    fun x ↦ let ⟨a, ha⟩ := hB_ne x; ⟨⟨a, hB_sub x ha⟩, ha⟩, fun x ↦ ?_,
    fun x y hxy ↦ Set.disjoint_left.mpr fun w h1 h2 ↦ Set.disjoint_left.mp (hB_disj hxy) h1 h2,
    fun x y hxy ↦ let ⟨a, ha, b, hb, hab⟩ := hB_adj hxy
      ⟨⟨a, hB_sub x ha⟩, ha, ⟨b, hB_sub y hb⟩, hb, hab⟩⟩
  let e : (H.induce (B x)) ≃g ((H.induce W).induce {w : W | w.1 ∈ B x}) :=
    { toFun := fun a ↦ ⟨⟨a.1, hB_sub x a.2⟩, a.2⟩, invFun := fun a ↦ ⟨a.1.1, a.2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  exact e.connected_iff.mp (hB_conn x)

/-- **Theorem 1 (`reduce_to_connected_fourCycle`)**: adding the outer 4-cycle `w₁-w₂-w₃-w₄-w₁` to
`H` and restricting to the component of `w₁` produces a connected graph `G` with outer 4-cycle `C`
satisfying `HasCycle`, `NoCrossCycle`, `WeakFourConn`, and backwards Wagner planarity. -/
theorem reduce_to_connected_fourCycle {U : Type u} (H : SimpleGraph U)
    (w₁ w₂ w₃ w₄ : U) (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h14 : w₁ ≠ w₄)
    (h23 : w₂ ≠ w₃) (h24 : w₂ ≠ w₄) (h34 : w₃ ≠ w₄)
    (hnocross : ¬ ∃ (p₁ : H.Walk w₁ w₃) (p₂ : H.Walk w₂ w₄),
      p₁.IsPath ∧ p₂.IsPath ∧ p₁.support.Disjoint p₂.support)
    (hno3 : ∀ A B : Set U, H.IsSeparation A B →
      w₁ ∈ A → w₂ ∈ A → w₃ ∈ A → w₄ ∈ A → (A ∩ B).encard ≤ 3 → (B \ A).Subsingleton) :
    ∃ (W : Set U) (G : SimpleGraph W) (C : List W),
      G.Connected ∧ G.HasCycle C ∧ G.NoCrossCycle C ∧ G.WeakFourConn C ∧
      (G.IsWagnerPlanar → H.IsWagnerPlanar) := by
  classical
  let Hplus : SimpleGraph U := SimpleGraph.fromRel fun a b ↦
    H.Adj a b ∨ (a = w₁ ∧ b = w₂) ∨ (a = w₂ ∧ b = w₃) ∨ (a = w₃ ∧ b = w₄) ∨ (a = w₄ ∧ b = w₁)
  have hH_le : H ≤ Hplus := fun a b hab ↦ ⟨H.ne_of_adj hab, .inl (.inl hab)⟩
  have hadj12 : Hplus.Adj w₁ w₂ := ⟨h12, .inl (.inr (.inl ⟨rfl, rfl⟩))⟩
  have hadj23 : Hplus.Adj w₂ w₃ := ⟨h23, .inl (.inr (.inr (.inl ⟨rfl, rfl⟩)))⟩
  have hadj34 : Hplus.Adj w₃ w₄ := ⟨h34, .inl (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))⟩
  have hadj41 : Hplus.Adj w₄ w₁ := ⟨h14.symm, .inl (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))⟩
  let W : Set U := {u : U | Hplus.Reachable w₁ u}
  have hw₁W : w₁ ∈ W := .refl w₁
  have hw₂W : w₂ ∈ W := hadj12.reachable
  have hw₃W : w₃ ∈ W := hw₂W.trans hadj23.reachable
  have hw₄W : w₄ ∈ W := hadj41.symm.reachable
  let G : SimpleGraph W := Hplus.induce W
  let C : List W := [⟨w₁, hw₁W⟩, ⟨w₂, hw₂W⟩, ⟨w₃, hw₃W⟩, ⟨w₄, hw₄W⟩]
  have hG_conn : G.Connected := by
    have hreach : ∀ u : W, G.Reachable ⟨w₁, hw₁W⟩ u := fun ⟨_, ⟨p⟩⟩ ↦
      ⟨p.induce W fun z hz ↦ ⟨p.takeUntil z hz⟩⟩
    exact (connected_iff G).mpr ⟨fun x y ↦ (hreach x).symm.trans (hreach y), ⟨⟨w₁, hw₁W⟩⟩⟩
  have hG_cyc : G.HasCycle C := by
    refine ⟨by simp [C], by simp [C, Subtype.ext_iff, h12, h13, h14, h23, h24, h34], fun i ↦ ?_⟩
    rcases i with ⟨i, hi⟩
    have hi4 : i < 4 := by simpa [C] using hi
    interval_cases i
    · exact hadj12
    · exact hadj23
    · exact hadj34
    · change Hplus.Adj (C.get ⟨3, hi⟩).1 (C.get ⟨(3 + 1) % C.length, _⟩).1
      simpa [C] using hadj41
  have hG_nc : G.NoCrossCycle C := by
    intro i₁ i₂ i₃ i₄ h12' h23' h34' ⟨p₁, p₂, hp₁, hp₂, hdisj⟩
    have hlenC : C.length = 4 := rfl
    have hi_eq : i₁ = ⟨0, by simp [C]⟩ ∧ i₂ = ⟨1, by simp [C]⟩ ∧
        i₃ = ⟨2, by simp [C]⟩ ∧ i₄ = ⟨3, by simp [C]⟩ := by
      have h4 : i₄.1 < 4 := i₄.2
      have hi12 : i₁.1 < i₂.1 := h12'; have hi23 : i₂.1 < i₃.1 := h23'
      have hi34 : i₃.1 < i₄.1 := h34'
      refine ⟨Fin.ext ?_, Fin.ext ?_, Fin.ext ?_, Fin.ext ?_⟩
      · change i₁.1 = 0; omega
      · change i₂.1 = 1; omega
      · change i₃.1 = 2; omega
      · change i₄.1 = 3; omega
    rcases hi_eq with ⟨rfl, rfl, rfl, rfl⟩
    have hno_outer : ∀ (a b : U), Hplus.Adj a b → ¬ H.Adj a b →
        ((a = w₁ ∨ a = w₃) ∧ (b = w₂ ∨ b = w₄)) ∨ ((b = w₁ ∨ b = w₃) ∧ (a = w₂ ∨ a = w₄)) := by
      intro a b hab hnot
      rcases hab.2 with (h | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) |
          (h | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact (hnot h).elim
      · exact .inl ⟨.inl rfl, .inl rfl⟩
      · exact .inr ⟨.inr rfl, .inl rfl⟩
      · exact .inl ⟨.inr rfl, .inr rfl⟩
      · exact .inr ⟨.inl rfl, .inr rfl⟩
      · exact (hnot h.symm).elim
      · exact .inr ⟨.inl rfl, .inl rfl⟩
      · exact .inl ⟨.inr rfl, .inl rfl⟩
      · exact .inr ⟨.inr rfl, .inr rfl⟩
      · exact .inl ⟨.inl rfl, .inr rfl⟩
    have h1_old : ∀ x y : W, s(x, y) ∈ p₁.edges → H.Adj x.1 y.1 := fun x y hxy ↦ by
      by_contra hnot
      have hxm : x ∈ p₁.support := p₁.fst_mem_support_of_mem_edges hxy
      have hym : y ∈ p₁.support := p₁.snd_mem_support_of_mem_edges hxy
      have hp2s : (⟨w₂, hw₂W⟩ : W) ∈ p₂.support := p₂.start_mem_support
      have hp2e : (⟨w₄, hw₄W⟩ : W) ∈ p₂.support := p₂.end_mem_support
      rcases hno_outer x.1 y.1 (p₁.adj_of_mem_edges hxy) hnot with ⟨-, h24'⟩ | ⟨-, h24'⟩
      · rcases h24' with h2 | h4
        · exact hdisj ((Subtype.ext h2 : y = ⟨w₂, hw₂W⟩) ▸ hym) hp2s
        · exact hdisj ((Subtype.ext h4 : y = ⟨w₄, hw₄W⟩) ▸ hym) hp2e
      · rcases h24' with h2 | h4
        · exact hdisj ((Subtype.ext h2 : x = ⟨w₂, hw₂W⟩) ▸ hxm) hp2s
        · exact hdisj ((Subtype.ext h4 : x = ⟨w₄, hw₄W⟩) ▸ hxm) hp2e
    have h2_old : ∀ x y : W, s(x, y) ∈ p₂.edges → H.Adj x.1 y.1 := fun x y hxy ↦ by
      by_contra hnot
      have hxm : x ∈ p₂.support := p₂.fst_mem_support_of_mem_edges hxy
      have hym : y ∈ p₂.support := p₂.snd_mem_support_of_mem_edges hxy
      have hp1s : (⟨w₁, hw₁W⟩ : W) ∈ p₁.support := p₁.start_mem_support
      have hp1e : (⟨w₃, hw₃W⟩ : W) ∈ p₁.support := p₁.end_mem_support
      rcases hno_outer x.1 y.1 (p₂.adj_of_mem_edges hxy) hnot with ⟨h13', -⟩ | ⟨h13', -⟩
      · rcases h13' with h1 | h3
        · exact hdisj hp1s ((Subtype.ext h1 : x = ⟨w₁, hw₁W⟩) ▸ hxm)
        · exact hdisj hp1e ((Subtype.ext h3 : x = ⟨w₃, hw₃W⟩) ▸ hxm)
      · rcases h13' with h1 | h3
        · exact hdisj hp1s ((Subtype.ext h1 : y = ⟨w₁, hw₁W⟩) ▸ hym)
        · exact hdisj hp1e ((Subtype.ext h3 : y = ⟨w₃, hw₃W⟩) ▸ hym)
    obtain ⟨q₁, hq₁⟩ := walk_lift_edges Subtype.val p₁ h1_old
    obtain ⟨q₂, hq₂⟩ := walk_lift_edges Subtype.val p₂ h2_old
    refine hnocross ⟨q₁, q₂,
      by rw [Walk.isPath_def, hq₁]; exact hp₁.support_nodup.map Subtype.val_injective,
      by rw [Walk.isPath_def, hq₂]; exact hp₂.support_nodup.map Subtype.val_injective,
      fun u hu1 hu2 ↦ by
        rw [hq₁] at hu1; rw [hq₂] at hu2
        obtain ⟨x, hx1, rfl⟩ := List.mem_map.mp hu1; obtain ⟨y, hy2, hxy⟩ := List.mem_map.mp hu2
        exact hdisj hx1 (Subtype.ext hxy ▸ hy2)⟩
  have hG_w4 : G.WeakFourConn C := by
    intro A B hsep hC h3
    obtain ⟨hsep', hAB', hBA'⟩ := sep_lift_left (G := H) hsep (fun _ _ h ↦ hH_le h)
      (fun u huW b _ hadj ↦ huW (b.2.trans (hH_le hadj.symm).reachable))
    have hsub' := hno3 _ _ hsep'
      (.inl ⟨⟨w₁, hw₁W⟩, hC _ (by simp [C]), rfl⟩) (.inl ⟨⟨w₂, hw₂W⟩, hC _ (by simp [C]), rfl⟩)
      (.inl ⟨⟨w₃, hw₃W⟩, hC _ (by simp [C]), rfl⟩) (.inl ⟨⟨w₄, hw₄W⟩, hC _ (by simp [C]), rfl⟩)
      (by rw [hAB']; exact (Set.encard_image_le _ _).trans h3)
    intro x hx y hy
    exact Subtype.ext (hsub' (hBA' ▸ ⟨x, hx, rfl⟩) (hBA' ▸ ⟨y, hy, rfl⟩))
  have hplanar : G.IsWagnerPlanar → H.IsWagnerPlanar := by
    intro hG_pl
    have hiso : ∀ u ∉ W, ∀ v, ¬ H.Adj u v := fun u huW v huv ↦ by
      let K : Set U := {z : U | Hplus.Reachable u z}
      have hK_disj : Disjoint K W := Set.disjoint_left.mpr fun z hzK hzW ↦ huW (hzW.trans hzK.symm)
      have hsepK : H.IsSeparation Kᶜ K :=
        ⟨Set.compl_union_self K, fun _ ha _ hb hab ↦ ha.1 (hb.1.trans (hH_le hab.symm).reachable)⟩
      have hK_sub := hno3 Kᶜ K hsepK
        (Set.disjoint_right.mp hK_disj hw₁W) (Set.disjoint_right.mp hK_disj hw₂W)
        (Set.disjoint_right.mp hK_disj hw₃W) (Set.disjoint_right.mp hK_disj hw₄W)
        (by rw [Set.compl_inter_self]; simp)
      exact H.ne_of_adj huv (hK_sub ⟨.refl u, fun h ↦ h (.refl u)⟩
        ⟨(hH_le huv).reachable, fun h ↦ h (hH_le huv).reachable⟩)
    have hHW_minor_G : IsMinor (H.induce W) G :=
      IsMinor.of_injective_of_adj Function.injective_id fun _ _ h ↦ hH_le h
    refine ⟨fun h5 ↦ hG_pl.1 ((isMinor_induce_of_isolated_compl ?_ hiso h5).trans hHW_minor_G),
      fun h33 ↦ hG_pl.2 ((isMinor_induce_of_isolated_compl ?_ hiso h33).trans hHW_minor_G)⟩
    · intro x
      by_cases hx : x = 0
      · exact ⟨1, by simp [hx]⟩
      · exact ⟨0, by simp [hx]⟩
    · rintro (x | x)
      · exact ⟨.inr 0, by simp⟩
      · exact ⟨.inl 0, by simp⟩
  exact ⟨W, G, C, hG_conn, hG_cyc, hG_nc, hG_w4, hplanar⟩

/-- **Theorem 3 (`degLeThree_reduction`)**: eliminating an internal vertex `v ∉ C` of degree `≤ 3`
and adding a clique on its neighbors preserves `Connected`, `HasCycle`, `NoCrossCycle`, and
`WeakFourConn`. -/
theorem degLeThree_reduction {U : Type u} {G : SimpleGraph U} {C : List U}
    (hconn : G.Connected) (hC : G.HasCycle C) (hnc : G.NoCrossCycle C)
    (hw : G.WeakFourConn C) {v : U} (hv : v ∉ C) (hdeg : (G.neighborSet v).encard ≤ 3) :
    let U' := {u : U // u ≠ v}
    let G' : SimpleGraph U' := SimpleGraph.fromRel fun a b ↦
      G.Adj a.1 b.1 ∨ (G.Adj v a.1 ∧ G.Adj v b.1)
    let C' : List U' := C.pmap (fun u hu ↦ ⟨u, hu⟩) (fun _ hu h ↦ hv (h ▸ hu))
    G'.Connected ∧ G'.HasCycle C' ∧ G'.NoCrossCycle C' ∧ G'.WeakFourConn C' := by
  classical
  intro U' G' C'
  have hG_to_G' : ∀ a b : U', G.Adj a.1 b.1 → G'.Adj a b := fun a b hab ↦
    ⟨fun h ↦ G.ne_of_adj hab (congrArg Subtype.val h), .inl (.inl hab)⟩
  have hN_adj : ∀ a b : U', a ≠ b → G.Adj v a.1 → G.Adj v b.1 → G'.Adj a b := fun a b hne ha hb ↦
    ⟨hne, .inl (.inr ⟨ha, hb⟩)⟩
  have hG'_adj_cases : ∀ a b : U', G'.Adj a b →
      G.Adj a.1 b.1 ∨ (G.Adj v a.1 ∧ G.Adj v b.1) := fun a b hab ↦ by
    rcases hab.2 with (h | ⟨ha, hb⟩) | (h | ⟨hb, ha⟩)
    · exact .inl h
    · exact .inr ⟨ha, hb⟩
    · exact .inl h.symm
    · exact .inr ⟨ha, hb⟩
  have hG'_conn : G'.Connected := by
    have hlen : 0 < C.length := by have := hC.1; omega
    exact connected_bypass_vert hconn
      ⟨⟨C.get ⟨0, hlen⟩, fun h ↦ hv (h ▸ List.get_mem C ⟨0, hlen⟩)⟩⟩ hG_to_G'
      fun a b ha hb ↦ by
        by_cases h : a = b
        · exact h ▸ .refl _
        · exact (hN_adj a b h ha hb).reachable
  have hG'_cyc : G'.HasCycle C' := hasCycle_pmap hC _ hG_to_G'
  have hC'_len : C'.length = C.length := List.length_pmap
  have hC'_get : ∀ i : Fin C'.length, (C'.get i).1 = C.get ⟨i.1, hC'_len ▸ i.2⟩ := fun i ↦ by
    simp only [C', List.get_eq_getElem, List.getElem_pmap]
  have hG'_nc : G'.NoCrossCycle C' := by
    intro i₁ i₂ i₃ i₄ h12 h23 h34 ⟨p₁, p₂, _, _, hdisj⟩
    let usesNew {a b : U'} (p : G'.Walk a b) : Prop :=
      ∃ x y : U', s(x, y) ∈ p.edges ∧ ¬ G.Adj x.1 y.1
    have htwo_N : ∀ {a b : U'} (p : G'.Walk a b), usesNew p →
        (2 : ℕ∞) ≤ (G.neighborSet v ∩ (Subtype.val '' {u : U' | u ∈ p.support})).encard := by
      intro a b p ⟨x, y, hxy, hnot⟩
      obtain ⟨hvx, hvy⟩ := (hG'_adj_cases x y (p.adj_of_mem_edges hxy)).resolve_left hnot
      have hne : x.1 ≠ y.1 := fun h ↦ G'.ne_of_adj (p.adj_of_mem_edges hxy) (Subtype.ext h)
      have hsub : ({x.1, y.1} : Set U) ⊆
          G.neighborSet v ∩ (Subtype.val '' {u : U' | u ∈ p.support}) := by
        rintro z (rfl | rfl)
        · exact ⟨hvx, ⟨x, p.fst_mem_support_of_mem_edges hxy, rfl⟩⟩
        · exact ⟨hvy, ⟨y, p.snd_mem_support_of_mem_edges hxy, rfl⟩⟩
      calc (2 : ℕ∞) = ({x.1, y.1} : Set U).encard := by rw [Set.encard_pair hne]
        _ ≤ _ := Set.encard_le_encard hsub
    have hnot_both : ¬ (usesNew p₁ ∧ usesNew p₂) := by
      rintro ⟨h1, h2⟩
      let S₁ := G.neighborSet v ∩ (Subtype.val '' {u : U' | u ∈ p₁.support})
      let S₂ := G.neighborSet v ∩ (Subtype.val '' {u : U' | u ∈ p₂.support})
      have hdisjS : Disjoint S₁ S₂ := Set.disjoint_left.mpr fun _ ⟨_, x, hx, hx0⟩ ⟨_, y, hy, hy0⟩ ↦
        hdisj hx (Subtype.ext (hy0.trans hx0.symm) ▸ hy)
      have h4 : (4 : ℕ∞) ≤ (S₁ ∪ S₂).encard := by
        rw [Set.encard_union_eq hdisjS]
        have hsum : (2 : ℕ∞) + 2 ≤ S₁.encard + S₂.encard := add_le_add (htwo_N p₁ h1) (htwo_N p₂ h2)
        have h22 : (4 : ℕ∞) = 2 + 2 := by norm_num
        exact h22 ▸ hsum
      have hle : (S₁ ∪ S₂).encard ≤ 3 :=
        (Set.encard_le_encard (Set.union_subset Set.inter_subset_left Set.inter_subset_left)).trans
          hdeg
      exact absurd (h4.trans hle) (by decide)
    have hstep : ∀ s t : U', G'.Adj s t → G.Adj s.1 t.1 ∨ (G.Adj s.1 v ∧ G.Adj v t.1) :=
      fun s t h ↦ (hG'_adj_cases s t h).imp id fun ⟨hs, ht⟩ ↦ ⟨hs.symm, ht⟩
    by_cases h1 : usesNew p₁
    · obtain ⟨q₁, hq₁⟩ := walk_lift_via_vert hstep p₁
      obtain ⟨q₂, hq₂⟩ := walk_lift_edges Subtype.val p₂ fun x y hxy ↦ by
        by_contra hnot; exact hnot_both ⟨h1, ⟨x, y, hxy, hnot⟩⟩
      refine noCross_contra_of_disjoint_walks hnc
        (j₁ := ⟨i₁.1, hC'_len ▸ i₁.2⟩) (j₂ := ⟨i₂.1, hC'_len ▸ i₂.2⟩)
        (j₃ := ⟨i₃.1, hC'_len ▸ i₃.2⟩) (j₄ := ⟨i₄.1, hC'_len ▸ i₄.2⟩) h12 h23 h34
        (hC'_get i₁) (hC'_get i₂) (hC'_get i₃) (hC'_get i₄) q₁ q₂ fun u hu1 hu2 ↦ ?_
      rw [hq₂] at hu2; obtain ⟨y, hy2, rfl⟩ := List.mem_map.mp hu2
      exact (hq₁ y.1 hu1).elim y.2 fun ⟨x, hx1, hxy⟩ ↦ hdisj hx1 (Subtype.ext hxy ▸ hy2)
    · obtain ⟨q₁, hq₁⟩ := walk_lift_edges Subtype.val p₁ fun x y hxy ↦ by
        by_contra hnot; exact h1 ⟨x, y, hxy, hnot⟩
      obtain ⟨q₂, hq₂⟩ := walk_lift_via_vert hstep p₂
      refine noCross_contra_of_disjoint_walks hnc
        (j₁ := ⟨i₁.1, hC'_len ▸ i₁.2⟩) (j₂ := ⟨i₂.1, hC'_len ▸ i₂.2⟩)
        (j₃ := ⟨i₃.1, hC'_len ▸ i₃.2⟩) (j₄ := ⟨i₄.1, hC'_len ▸ i₄.2⟩) h12 h23 h34
        (hC'_get i₁) (hC'_get i₂) (hC'_get i₃) (hC'_get i₄) q₁ q₂ fun u hu1 hu2 ↦ ?_
      rw [hq₁] at hu1; obtain ⟨x, hx1, rfl⟩ := List.mem_map.mp hu1
      exact (hq₂ x.1 hu2).elim x.2 fun ⟨y, hy2, hyx⟩ ↦ hdisj hx1 (Subtype.ext hyx.symm ▸ hy2)
  have hG'_w4 : G'.WeakFourConn C' := by
    intro A' B' hsep' hC' h3'
    have hcompl : ({u : U | u ≠ v})ᶜ = {v} := by ext u; simp
    have hclique : (∀ u : U', G.Adj v u.1 → u ∈ A') ∨ (∀ u : U', G.Adj v u.1 → u ∈ B') := by
      by_contra hnot; push Not at hnot
      obtain ⟨⟨a, hva, haA⟩, ⟨b, hvb, hbB⟩⟩ := hnot
      have haB : a ∈ B' := (hsep'.1.symm ▸ Set.mem_univ a).resolve_left haA
      have hbA : b ∈ A' := (hsep'.1.symm ▸ Set.mem_univ b).resolve_right hbB
      exact hsep'.2 ⟨hbA, hbB⟩ ⟨haB, haA⟩ (hN_adj b a (fun h ↦ hbB (h ▸ haB)) hvb hva)
    rcases hclique with hNA | hNB
    · obtain ⟨hsep, hAB, hBA⟩ := sep_lift_left (G := G) (S := {u : U | u ≠ v}) hsep' hG_to_G'
        (fun u hu b hb hadj ↦ hb.2 (hNA b (by
          have huv : u = v := not_ne_iff.mp hu; exact huv ▸ hadj)))
      have hsub := hw _ _ hsep (fun u huC ↦
        .inl ⟨⟨u, fun h ↦ hv (h ▸ huC)⟩, hC' _ (List.mem_pmap.mpr ⟨u, huC, rfl⟩), rfl⟩)
        (by rw [hAB]; exact (Set.encard_image_le _ _).trans h3')
      exact fun x hx y hy ↦ Subtype.ext (hsub (hBA ▸ ⟨x, hx, rfl⟩) (hBA ▸ ⟨y, hy, rfl⟩))
    · obtain ⟨hsep, hAB, -⟩ := sep_lift_left (G := G) (S := {u : U | u ≠ v}) hsep'.symm
        (fun a b h ↦ hG_to_G' a b h)
        (fun u hu a ha hadj ↦ ha.2 (hNB a (by
          have huv : u = v := not_ne_iff.mp hu; exact huv ▸ hadj)))
      rw [hcompl] at hsep hAB
      have hsub := hw _ _ hsep.symm (fun u huC ↦
        ⟨⟨u, fun h ↦ hv (h ▸ huC)⟩, hC' _ (List.mem_pmap.mpr ⟨u, huC, rfl⟩), rfl⟩)
        (by rw [Set.inter_comm, hAB, Set.inter_comm]; exact (Set.encard_image_le _ _).trans h3')
      have hv_BA : v ∈ (Subtype.val '' B' ∪ {v}) \ (Subtype.val '' A') :=
        ⟨.inr rfl, fun ⟨x, _, hxv⟩ ↦ x.2 hxv⟩
      exact fun x hx _ _ ↦ (x.2 (hsub ⟨.inl ⟨x, hx.1, rfl⟩,
        fun ⟨_, hzA, hzx⟩ ↦ hx.2 (Subtype.ext hzx ▸ hzA)⟩ hv_BA)).elim
  exact ⟨hG'_conn, hG'_cyc, hG'_nc, hG'_w4⟩

end BasicReductions

/-! ### 4. Chord Splitting (`chord_split`) and Boundary-Edge Contraction -/

section ChordAndContract

variable {U : Type u}

private lemma chord_side_ok {G : SimpleGraph U} {C A B : List U} {x y : U} {V₁ V₂ : Set U}
    (hC : G.HasCycle C) (hnc : G.NoCrossCycle C) (h4 : G.InternalFourConn C)
    (hCeq : C = x :: B ++ y :: A) (hA : 1 ≤ A.length) (hB : 1 ≤ B.length)
    (hxy : G.Adj x y) (hsep : G.IsSeparation V₁ V₂) (hinter : V₁ ∩ V₂ = {x, y})
    (h1 : ∀ u ∈ x :: y :: A, u ∈ V₁) (hB2 : ∀ u ∈ B, u ∈ V₂)
    (hreachA : ∀ u : V₁, u.1 ≠ x → u.1 ≠ y → ∃ a ∈ A, ∃ ha : a ∈ V₁,
      (G.induce V₁).Reachable ⟨a, ha⟩ u) :
    let C₁ : List V₁ := (x :: y :: A).pmap (fun u hu ↦ ⟨u, hu⟩) h1
    (G.induce V₁).Connected ∧ (G.induce V₁).HasCycle C₁ ∧
    (G.induce V₁).NoCrossCycle C₁ ∧ (G.induce V₁).WeakFourConn C₁ := by
  classical
  intro C₁
  let L₁ : List U := x :: y :: A
  have hlenC : C.length = B.length + A.length + 2 := by rw [hCeq]; simp; omega
  have hlenL₁ : L₁.length = A.length + 2 := by simp [L₁]
  have hlenC₁ : C₁.length = L₁.length := List.length_pmap
  have hC₁_get : ∀ t : Fin C₁.length, (C₁.get t).1 = L₁.get ⟨t.1, hlenC₁ ▸ t.2⟩ := fun t ↦ by
    simp only [C₁, L₁, List.get_eq_getElem, List.getElem_pmap]
  let φ : Fin L₁.length → Fin C.length := fun t ↦
    if t.1 = 0 then ⟨0, by omega⟩ else ⟨B.length + t.1, by have := t.2; omega⟩
  have hφ_strict : ∀ t₁ t₂ : Fin L₁.length, t₁ < t₂ → φ t₁ < φ t₂ := fun t₁ t₂ hlt ↦ by
    have hlt' : t₁.1 < t₂.1 := hlt
    dsimp only [φ]; split_ifs <;> exact Fin.lt_def.mpr (by dsimp; omega)
  have hφ_get : ∀ t : Fin L₁.length, C.get (φ t) = L₁.get t := fun t ↦ by
    dsimp only [φ]; split_ifs with ht0
    · simp only [List.get_eq_getElem, hCeq, List.cons_append, List.getElem_cons_zero, L₁, ht0]
    · rcases eq_or_lt_of_le (show 1 ≤ t.1 by omega) with h1eq | h2le
      · simp only [List.get_eq_getElem, hCeq, List.cons_append, L₁, ← h1eq,
          List.getElem_cons_succ, List.getElem_append_right (le_refl B.length),
          Nat.sub_self, List.getElem_cons_zero]
      · obtain ⟨k, hk⟩ : ∃ k, t.1 = k + 2 := ⟨t.1 - 2, by omega⟩
        simp only [List.get_eq_getElem, hCeq, List.cons_append, L₁, hk]
        have heq1 : B.length + (k + 2) = (B.length + (k + 1)) + 1 := by omega
        simp only [heq1, List.getElem_cons_succ]
        rw [List.getElem_append_right (Nat.le_add_right _ _)]
        simp
  have hC₁_nodup : C₁.Nodup := by
    have hnd_L₁ : L₁.Nodup := (hCeq ▸ hC.2.1).sublist
      (List.Sublist.cons_cons x (List.sublist_append_right B (y :: A)))
    exact List.Nodup.of_map Subtype.val (by simp [C₁, L₁, List.map_pmap, hnd_L₁])
  have hcyc : (G.induce V₁).HasCycle C₁ := by
    refine ⟨by rw [hlenC₁, hlenL₁]; omega, hC₁_nodup, fun i ↦ ?_⟩
    change G.Adj (C₁.get i).1 (C₁.get ⟨(i.1 + 1) % C₁.length, _⟩).1
    rw [hC₁_get, hC₁_get]
    let iL : Fin L₁.length := ⟨i.1, hlenC₁ ▸ i.2⟩
    let jL : Fin L₁.length :=
      ⟨(i.1 + 1) % C₁.length, by rw [← hlenC₁]; exact Nat.mod_lt _ (by omega)⟩
    rw [← hφ_get iL, ← hφ_get jL]
    by_cases hi0 : i.1 = 0
    · have hj1 : jL.1 = 1 := by
        dsimp only [jL]; rw [hi0, hlenC₁, hlenL₁]; exact Nat.mod_eq_of_lt (by omega)
      have h1' : C.get (φ iL) = x := by rw [hφ_get]; simp [L₁, iL, hi0]
      have h2' : C.get (φ jL) = y := by
        rw [hφ_get]; simp only [List.get_eq_getElem, L₁, hj1, List.getElem_cons_succ,
          List.getElem_cons_zero]
      rw [h1', h2']; exact hxy
    · convert hC.2.2 (φ iL) using 2
      apply Fin.ext; dsimp only [φ, iL, jL]; rw [ite_eq_right hi0]
      by_cases hilast : i.1 + 1 = C₁.length
      · rw [ite_eq_left (by rw [hilast, Nat.mod_self])]
        change 0 = (B.length + i.1 + 1) % C.length
        rw [show B.length + i.1 + 1 = C.length by omega, Nat.mod_self]
      · have hjmod : (i.1 + 1) % C₁.length = i.1 + 1 := Nat.mod_eq_of_lt (by have := i.2; omega)
        rw [ite_eq_right (by omega)]
        change B.length + (i.1 + 1) % C₁.length = (B.length + i.1 + 1) % C.length
        rw [hjmod, Nat.mod_eq_of_lt (by omega)]; omega
  have hcyc_reach : ∀ k : ℕ, (hk : k < C₁.length) →
      (G.induce V₁).Reachable (C₁.get ⟨0, by omega⟩) (C₁.get ⟨k, hk⟩) := by
    intro k; induction k with
    | zero => intro _; exact .refl _
    | succ k ih =>
      intro hk
      have hstep := (hcyc.2.2 ⟨k, by omega⟩).reachable
      have hidx : (⟨(k + 1) % C₁.length, Nat.mod_lt _ (by omega)⟩ : Fin C₁.length) = ⟨k + 1, hk⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hk)
      exact (ih (by omega)).trans (hidx ▸ hstep)
  have hconn : (G.induce V₁).Connected := by
    let c0 : V₁ := C₁.get ⟨0, by omega⟩
    have hreach : ∀ u : V₁, (G.induce V₁).Reachable c0 u := fun u ↦ by
      by_cases hux : u.1 = x
      · have hc0x : c0.1 = x := by rw [show c0 = C₁.get ⟨0, by omega⟩ from rfl, hC₁_get]; rfl
        exact (Subtype.ext (hc0x.trans hux.symm)) ▸ .refl c0
      · by_cases huy : u.1 = y
        · have hc1y : (C₁.get ⟨1, by omega⟩).1 = y := by rw [hC₁_get]; rfl
          exact (Subtype.ext (hc1y.trans huy.symm)) ▸ hcyc_reach 1 (by omega)
        · obtain ⟨a, haA, haV₁, hra⟩ := hreachA u hux huy
          obtain ⟨idx, hidx⟩ := List.mem_iff_get.mp
            (show (⟨a, haV₁⟩ : V₁) ∈ C₁ from List.mem_pmap.mpr ⟨a, by simp [haA], rfl⟩)
          exact (hidx ▸ hcyc_reach idx.1 idx.2).trans hra
    exact (connected_iff _).mpr ⟨fun a b ↦ (hreach a).symm.trans (hreach b), ⟨c0⟩⟩
  have hnc₁ : (G.induce V₁).NoCrossCycle C₁ := by
    intro i₁ i₂ i₃ i₄ h12 h23 h34 ⟨p₁, p₂, _, _, hdisj⟩
    let j₁ : Fin L₁.length := ⟨i₁.1, hlenC₁ ▸ i₁.2⟩
    let j₂ : Fin L₁.length := ⟨i₂.1, hlenC₁ ▸ i₂.2⟩
    let j₃ : Fin L₁.length := ⟨i₃.1, hlenC₁ ▸ i₃.2⟩
    let j₄ : Fin L₁.length := ⟨i₄.1, hlenC₁ ▸ i₄.2⟩
    refine noCross_contra_of_disjoint_walks hnc
      (hφ_strict j₁ j₂ h12) (hφ_strict j₂ j₃ h23) (hφ_strict j₃ j₄ h34)
      ((hC₁_get i₁).trans (hφ_get j₁).symm) ((hC₁_get i₂).trans (hφ_get j₂).symm)
      ((hC₁_get i₃).trans (hφ_get j₃).symm) ((hC₁_get i₄).trans (hφ_get j₄).symm)
      (p₁.map (Embedding.induce V₁).toHom) (p₂.map (Embedding.induce V₁).toHom) fun u hu1 hu2 ↦ ?_
    have hm1 : u ∈ p₁.support.map (Embedding.induce V₁).toHom :=
      Walk.support_map (Embedding.induce V₁).toHom p₁ ▸ hu1
    have hm2 : u ∈ p₂.support.map (Embedding.induce V₁).toHom :=
      Walk.support_map (Embedding.induce V₁).toHom p₂ ▸ hu2
    obtain ⟨a, ha1, rfl⟩ := List.mem_map.mp hm1
    obtain ⟨b, hb2, hab⟩ := List.mem_map.mp hm2
    exact hdisj ha1 (Subtype.ext hab ▸ hb2)
  have hw₁ : (G.induce V₁).WeakFourConn C₁ := by
    intro X₁ Y₁ hsep₁ hC₁X h3₁
    obtain ⟨hsepG, hXY_inter, hYX_diff⟩ := sep_lift_left (G := G) (S := V₁) hsep₁ (fun _ _ h ↦ h)
      (fun u huV₁ w hw hadj ↦ by
        have huV₂ : u ∈ V₂ := (hsep.1.symm ▸ Set.mem_univ u).resolve_left huV₁
        have hwV₂ : w.1 ∉ V₂ := fun hw2 ↦ by
          have hw_in : w.1 ∈ V₁ ∩ V₂ := ⟨w.2, hw2⟩
          rw [hinter] at hw_in
          rcases hw_in with hwx | hwy
          · exact hw.2 ((Subtype.ext hwx : w = ⟨x, h1 x (by simp)⟩) ▸
              hC₁X _ (List.mem_pmap.mpr ⟨x, by simp, rfl⟩))
          · exact hw.2 ((Subtype.ext hwy : w = ⟨y, h1 y (by simp)⟩) ▸
              hC₁X _ (List.mem_pmap.mpr ⟨y, by simp, rfl⟩))
        exact hsep.2 ⟨w.2, hwV₂⟩ ⟨huV₂, huV₁⟩ hadj.symm)
    have hCX : ∀ u ∈ C, u ∈ Subtype.val '' X₁ ∪ V₁ᶜ := fun u huC ↦ by
      rw [hCeq] at huC
      simp only [List.cons_append, List.mem_cons, List.mem_append] at huC
      rcases huC with hux | huB | huy | huA
      · exact .inl ⟨⟨u, h1 u (by simp [hux])⟩,
          hC₁X _ (List.mem_pmap.mpr ⟨u, by simp [hux], rfl⟩), rfl⟩
      · by_cases huV₁ : u ∈ V₁
        · have hu_in : u = x ∨ u = y := by
            have := hinter ▸ (show u ∈ V₁ ∩ V₂ from ⟨huV₁, hB2 u huB⟩)
            simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using this
          rcases hu_in with hux | huy
          · exact .inl ⟨⟨u, huV₁⟩, hC₁X _ (List.mem_pmap.mpr ⟨u, by simp [hux], rfl⟩), rfl⟩
          · exact .inl ⟨⟨u, huV₁⟩, hC₁X _ (List.mem_pmap.mpr ⟨u, by simp [huy], rfl⟩), rfl⟩
        · exact .inr huV₁
      · exact .inl ⟨⟨u, h1 u (by simp [huy])⟩,
          hC₁X _ (List.mem_pmap.mpr ⟨u, by simp [huy], rfl⟩), rfl⟩
      · exact .inl ⟨⟨u, h1 u (by simp [huA])⟩,
          hC₁X _ (List.mem_pmap.mpr ⟨u, by simp [huA], rfl⟩), rfl⟩
    have hemp := h4 _ _ hsepG hCX (by rw [hXY_inter]; exact (Set.encard_image_le _ _).trans h3₁)
    intro a ha _ _
    have ha' : a.1 ∈ Subtype.val '' Y₁ \ (Subtype.val '' X₁ ∪ V₁ᶜ) := hYX_diff ▸ ⟨a, ha, rfl⟩
    rw [hemp] at ha'; exact ha'.elim
  exact ⟨hconn, hcyc, hnc₁, hw₁⟩

/-- **Theorem 4 (`chord_split`)**: a chord `C[i]–C[j]` of an internally 4-connected non-crossing
cycle splits `G` along `{x, y}` into two induced subgraphs with shorter outer cycles, both
satisfying `Connected`, `HasCycle`, `NoCrossCycle`, and `WeakFourConn`. -/
theorem chord_split {U : Type u} {G : SimpleGraph U} {C : List U}
    (hconn : G.Connected) (hC : G.HasCycle C) (hnc : G.NoCrossCycle C)
    (h4 : G.InternalFourConn C)
    (i j : Fin C.length) (hadj : G.Adj (C.get i) (C.get j))
    (hnonconsec : (i.1 + 1) % C.length ≠ j.1 ∧ (j.1 + 1) % C.length ≠ i.1) :
    ∃ (r : ℕ) (x y : U) (A B : List U) (V₁ V₂ : Set U)
      (h1 : ∀ u ∈ x :: y :: A, u ∈ V₁) (h2 : ∀ u ∈ y :: x :: B, u ∈ V₂),
      C.rotate r = x :: B ++ y :: A ∧
      1 ≤ A.length ∧ 1 ≤ B.length ∧
      V₁ ∪ V₂ = Set.univ ∧ V₁ ∩ V₂ = {x, y} ∧
      G.IsSeparation V₁ V₂ ∧ G.Adj x y ∧
      (let C₁ : List V₁ := (x :: y :: A).pmap (fun u hu ↦ ⟨u, hu⟩) h1
       (G.induce V₁).Connected ∧ (G.induce V₁).HasCycle C₁ ∧
       (G.induce V₁).NoCrossCycle C₁ ∧ (G.induce V₁).WeakFourConn C₁) ∧
      (let C₂ : List V₂ := (y :: x :: B).pmap (fun u hu ↦ ⟨u, hu⟩) h2
       (G.induce V₂).Connected ∧ (G.induce V₂).HasCycle C₂ ∧
       (G.induce V₂).NoCrossCycle C₂ ∧ (G.induce V₂).WeakFourConn C₂) := by
  classical
  let _ := hconn
  let r := i.1
  let Cr := C.rotate r
  have hCr_len : Cr.length = C.length := List.length_rotate C r
  have hpos : 0 < C.length := by have := hC.1; omega
  have hCr_cyc : G.HasCycle Cr := hC.rotate r
  have hCr_nc : G.NoCrossCycle Cr := hnc.rotate r
  have hCr_4 : G.InternalFourConn Cr := h4.rotate r
  let k : ℕ := (j.1 + C.length - i.1) % C.length
  have hk_lt : k < Cr.length := by rw [hCr_len]; exact Nat.mod_lt _ hpos
  have hk_bounds : 2 ≤ k ∧ k + 2 ≤ Cr.length := by
    have hi : i.1 < C.length := i.2; have hj : j.1 < C.length := j.2
    have hne : i.1 ≠ j.1 := fun h ↦ G.ne_of_adj hadj (congrArg C.get (Fin.ext h))
    have hk_eq : k = if i.1 ≤ j.1 then j.1 - i.1 else j.1 + C.length - i.1 := by
      dsimp only [k]; split_ifs with hle
      · rw [show j.1 + C.length - i.1 = (j.1 - i.1) + C.length by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · exact Nat.mod_eq_of_lt (by omega)
    rw [hk_eq, hCr_len]; split_ifs with hle
    · refine ⟨by by_contra hlt; exact hnonconsec.1 (by
        rw [show i.1 + 1 = j.1 by omega, Nat.mod_eq_of_lt hj]),
        by by_contra hgt; exact hnonconsec.2 (by
          rw [show j.1 + 1 = C.length by omega, Nat.mod_self]; omega)⟩
    · refine ⟨by by_contra hlt; exact hnonconsec.1 (by
        rw [show i.1 + 1 = C.length by omega, Nat.mod_self]; omega),
        by by_contra hgt; exact hnonconsec.2 (by
          rw [show j.1 + 1 = i.1 by omega, Nat.mod_eq_of_lt hi])⟩
  let x : U := Cr.get ⟨0, by omega⟩
  let y : U := Cr.get ⟨k, hk_lt⟩
  have hx_eq : x = C.get i := by
    dsimp only [x, Cr]; rw [list_get_rotate]; congr 1; exact Fin.ext (by
      simp [r, Nat.mod_eq_of_lt i.2])
  have hy_eq : y = C.get j := by
    dsimp only [y, Cr]; rw [list_get_rotate]; congr 1; apply Fin.ext
    change (k + i.1) % C.length = j.1; dsimp only [k]
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
      show j.1 + C.length - i.1 + i.1 = j.1 + C.length by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
  have hxy : G.Adj x y := hx_eq ▸ hy_eq ▸ hadj
  have hxy_ne : x ≠ y := G.ne_of_adj hxy
  let B : List U := (Cr.drop 1).take (k - 1)
  let A : List U := Cr.drop (k + 1)
  have hB_len : B.length = k - 1 := by simp [B]; omega
  have hA_len : A.length = Cr.length - (k + 1) := by simp [A]
  have hCr_eq : Cr = x :: B ++ y :: A := by
    have h1 : Cr.take 1 = [x] := by
      cases h : Cr with
      | nil => simp [h] at hk_lt
      | cons a l => simp [x, h]
    have h2 : (Cr.drop k).take 1 = [y] := by
      have hdk : Cr.drop k = y :: A := by
        rw [← List.cons_getElem_drop_succ (h := hk_lt)]; rfl
      rw [hdk]; rfl
    have hsplit1 : Cr = Cr.take 1 ++ Cr.drop 1 := (List.take_append_drop 1 Cr).symm
    have hsplit2 : Cr.drop 1 = B ++ Cr.drop k := by
      rw [show Cr.drop k = (Cr.drop 1).drop (k - 1) by rw [List.drop_drop]; congr 1; omega]
      exact (List.take_append_drop (k - 1) (Cr.drop 1)).symm
    have hsplit3 : Cr.drop k = y :: A := by
      rw [← List.cons_getElem_drop_succ (h := hk_lt)]; rfl
    rw [hsplit1, h1, hsplit2, hsplit3]; simp
  let Gxy := G.induce {u : U | u ≠ x ∧ u ≠ y}
  have hA_ne : ∀ a ∈ A, a ≠ x ∧ a ≠ y := fun a ha ↦ by
    have hnd := hCr_cyc.2.1; rw [hCr_eq] at hnd
    have h1 := (List.nodup_cons.mp hnd).1
    have h2 : y ∉ A := (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.1).1
    exact ⟨fun h ↦ h1 (by simp [h ▸ ha]), fun h ↦ h2 (h ▸ ha)⟩
  have hB_ne : ∀ b ∈ B, b ≠ x ∧ b ≠ y := fun b hb ↦ by
    have hnd := hCr_cyc.2.1; rw [hCr_eq] at hnd
    have h1 := (List.nodup_cons.mp hnd).1
    have h2 := (List.nodup_append.mp (List.nodup_cons.mp hnd).2).2.2
    exact ⟨fun h ↦ h1 (by simp [h ▸ hb]), fun h ↦ h2 b hb y (by simp) h⟩
  let SA : Set U := {u : U | ∃ (hu : u ≠ x ∧ u ≠ y) (a : U) (ha : a ∈ A),
    Gxy.Reachable ⟨a, hA_ne a ha⟩ ⟨u, hu⟩}
  let SB : Set U := {u : U | ∃ (hu : u ≠ x ∧ u ≠ y) (b : U) (hb : b ∈ B),
    Gxy.Reachable ⟨b, hB_ne b hb⟩ ⟨u, hu⟩}
  have hdisj_AB : Disjoint SA SB := by
    rw [Set.disjoint_left]
    rintro u ⟨hu, a, haA, hpa⟩ ⟨_, b, hbB, hpb⟩
    obtain ⟨p⟩ := hpb.trans hpa.symm
    obtain ⟨ib, hib⟩ := List.mem_iff_get.mp hbB
    obtain ⟨ia, hia⟩ := List.mem_iff_get.mp haA
    let i0 : Fin Cr.length := ⟨0, by omega⟩
    let jb : Fin Cr.length := ⟨ib.1 + 1, by have := ib.2; omega⟩
    let ik : Fin Cr.length := ⟨k, hk_lt⟩
    let ja : Fin Cr.length := ⟨k + 1 + ia.1, by have := ia.2; omega⟩
    have hjb : Cr.get jb = b := by
      rw [← hib]; simp only [List.get_eq_getElem, hCr_eq, List.cons_append]
      exact List.getElem_append_left ib.2
    have hja : Cr.get ja = a := by
      rw [← hia]; simp only [List.get_eq_getElem, ja]
      have h1' : Cr[k + 1 + ia.1]'(by have := ia.2; omega) =
          (x :: B ++ y :: A)[k + 1 + ia.1]'(by rw [← hCr_eq]; have := ia.2; omega) := by
        congr 1
      rw [h1']
      have heq : k + 1 + ia.1 = (k + ia.1) + 1 := by omega
      simp only [List.cons_append, heq, List.getElem_cons_succ]
      rw [List.getElem_append_right (by rw [hB_len]; omega)]
      have heq2 : k + ia.1 - B.length = ia.1 + 1 := by omega
      simp only [heq2, List.getElem_cons_succ]
    refine noCross_contra_of_disjoint_walks hCr_nc
      (j₁ := i0) (j₂ := jb) (j₃ := ik) (j₄ := ja)
      (Fin.lt_def.mpr (by dsimp [i0, jb]; omega))
      (Fin.lt_def.mpr (by dsimp [jb, ik]; have := ib.2; omega))
      (Fin.lt_def.mpr (by dsimp [ik, ja]; omega))
      rfl hjb.symm rfl hja.symm (.cons hxy .nil)
      (p.map (Embedding.induce {u : U | u ≠ x ∧ u ≠ y}).toHom) fun z hz1 hz2 ↦ ?_
    have hm2 : z ∈ p.support.map (Embedding.induce {u : U | u ≠ x ∧ u ≠ y}).toHom :=
      Walk.support_map (Embedding.induce {u : U | u ≠ x ∧ u ≠ y}).toHom p ▸ hz2
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hm2
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz1
    exact hz1.elim w.2.1 w.2.2
  have hcover : ∀ u : U, u ≠ x → u ≠ y → u ∈ SA ∨ u ∈ SB := by
    intro u hux huy
    by_contra hnot; push Not at hnot
    let R : Set U := {z : U | z ≠ x ∧ z ≠ y ∧ z ∉ SA ∧ z ∉ SB}
    have hsepR : G.IsSeparation Rᶜ (R ∪ {x, y}) := by
      refine ⟨by ext z; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto,
        fun a ha b hb hadj ↦ ?_⟩
      have hbR : b ∈ R := hb.1.resolve_right fun h ↦ hb.2 fun hR ↦ by
        rcases h with rfl | rfl
        · exact hR.1 rfl
        · exact hR.2.1 rfl
      have ha_notxy : a ≠ x ∧ a ≠ y := ⟨fun h ↦ ha.2 (.inr (.inl h)), fun h ↦ ha.2 (.inr (.inr h))⟩
      have haSAB : a ∈ SA ∨ a ∈ SB := by
        by_contra hn; push Not at hn; exact ha.1 ⟨ha_notxy.1, ha_notxy.2, hn.1, hn.2⟩
      have hedge : Gxy.Adj ⟨a, ha_notxy⟩ ⟨b, hbR.1, hbR.2.1⟩ := hadj
      rcases haSAB with ⟨_, a0, ha0, hra⟩ | ⟨_, b0, hb0, hrb⟩
      · exact hbR.2.2.1 ⟨⟨hbR.1, hbR.2.1⟩, a0, ha0, hra.trans hedge.reachable⟩
      · exact hbR.2.2.2 ⟨⟨hbR.1, hbR.2.1⟩, b0, hb0, hrb.trans hedge.reachable⟩
    have hCR : ∀ z ∈ Cr, z ∈ Rᶜ := fun z hz hR ↦ by
      rw [hCr_eq] at hz
      simp only [List.cons_append, List.mem_cons, List.mem_append] at hz
      rcases hz with rfl | hzB | rfl | hzA
      · exact hR.1 rfl
      · exact hR.2.2.2 ⟨⟨hR.1, hR.2.1⟩, z, hzB, .refl _⟩
      · exact hR.2.1 rfl
      · exact hR.2.2.1 ⟨⟨hR.1, hR.2.1⟩, z, hzA, .refl _⟩
    have hsubR : Rᶜ ∩ (R ∪ {x, y}) ⊆ {x, y} := fun _ ⟨h1, h2⟩ ↦ h2.resolve_left h1
    have h3R : (Rᶜ ∩ (R ∪ {x, y})).encard ≤ 3 :=
      (Set.encard_le_encard hsubR).trans ((Set.encard_pair hxy_ne).le.trans (by decide))
    have hemp := hCr_4 Rᶜ (R ∪ {x, y}) hsepR hCR h3R
    have hu_mem : u ∈ (R ∪ {x, y}) \ Rᶜ :=
      ⟨.inl ⟨hux, huy, hnot.1, hnot.2⟩, fun h ↦ h ⟨hux, huy, hnot.1, hnot.2⟩⟩
    rw [hemp] at hu_mem; exact hu_mem.elim
  let V₁ : Set U := SA ∪ {x, y}
  let V₂ : Set U := SB ∪ {x, y}
  have hV_union : V₁ ∪ V₂ = Set.univ := by
    ext u; simp only [V₁, V₂, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_univ, iff_true]
    by_cases hux : u = x
    · exact .inl (.inr (.inl hux))
    · by_cases huy : u = y
      · exact .inl (.inr (.inr huy))
      · exact (hcover u hux huy).elim (fun h ↦ .inl (.inl h)) (fun h ↦ .inr (.inl h))
  have hV_inter : V₁ ∩ V₂ = {x, y} := by
    ext u; simp only [V₁, V₂, Set.mem_inter_iff, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun hA ↦ h2.elim
      (fun hB ↦ (Set.disjoint_left.mp hdisj_AB hA hB).elim) id) id,
      fun h ↦ ⟨.inr h, .inr h⟩⟩
  have hV_sep : G.IsSeparation V₁ V₂ := by
    refine ⟨hV_union, fun a ha b hb hadj ↦ ?_⟩
    have haA : a ∈ SA := ha.1.resolve_right fun h ↦ ha.2 (.inr h)
    have hbB : b ∈ SB := hb.1.resolve_right fun h ↦ hb.2 (.inr h)
    obtain ⟨ha_ne, a0, ha0, hra⟩ := haA
    rcases hbB with ⟨hb_ne, b0, hb0, hrb⟩
    exact Set.disjoint_left.mp hdisj_AB ⟨hb_ne, a0, ha0,
      hra.trans (show Gxy.Adj ⟨a, ha_ne⟩ ⟨b, hb_ne⟩ from hadj).reachable⟩ ⟨hb_ne, b0, hb0, hrb⟩
  have h1 : ∀ u ∈ x :: y :: A, u ∈ V₁ := fun u hu ↦ by
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | huA
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    · exact .inl ⟨hA_ne u huA, u, huA, .refl _⟩
  have h2 : ∀ u ∈ y :: x :: B, u ∈ V₂ := fun u hu ↦ by
    simp only [List.mem_cons] at hu
    rcases hu with rfl | rfl | huB
    · exact .inr (.inr rfl)
    · exact .inr (.inl rfl)
    · exact .inl ⟨hB_ne u huB, u, huB, .refl _⟩
  have hlift_Gxy : ∀ (V' : Set U) {s t : {u : U // u ≠ x ∧ u ≠ y}} (p : Gxy.Walk s t)
      (hmem : ∀ z ∈ p.support, z.1 ∈ V'),
      (G.induce V').Reachable ⟨s.1, hmem s p.start_mem_support⟩
        ⟨t.1, hmem t p.end_mem_support⟩ := by
    intro V' s t p
    induction p with
    | nil => intro _; exact .refl _
    | @cons a b c hab r ih =>
      intro hmem
      have ha : a.1 ∈ V' := hmem a (by simp)
      have hb : b.1 ∈ V' := hmem b (by simp)
      exact (show (G.induce V').Adj ⟨a.1, ha⟩ ⟨b.1, hb⟩ from hab).reachable.trans
        (ih fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz))
  have hside₁ := chord_side_ok hCr_cyc hCr_nc hCr_4 hCr_eq
    (by omega) (by omega) hxy hV_sep hV_inter h1 (fun b hb ↦ h2 b (by simp [hb]))
    (fun u hux huy ↦ by
      have huA : u.1 ∈ SA := u.2.resolve_right fun h ↦ h.elim hux huy
      obtain ⟨_, a, haA, ⟨p⟩⟩ := huA
      exact ⟨a, haA, h1 a (by simp [haA]),
        hlift_Gxy V₁ p fun z hz ↦ .inl ⟨z.2, a, haA, ⟨p.takeUntil z hz⟩⟩⟩)
  let Cr2 := Cr.rotate (B.length + 1)
  have hCr2_eq : Cr2 = y :: A ++ x :: B := by
    dsimp only [Cr2]
    rw [hCr_eq, show x :: B ++ y :: A = (x :: B) ++ (y :: A) from rfl,
      show B.length + 1 = (x :: B).length by simp, List.rotate_append_length_eq]
  have hside₂ := chord_side_ok (hCr_cyc.rotate (B.length + 1)) (hCr_nc.rotate (B.length + 1))
    (hCr_4.rotate (B.length + 1)) hCr2_eq (by omega) (by omega) hxy.symm hV_sep.symm
    (by rw [Set.inter_comm, hV_inter, Set.pair_comm]) h2 (fun a ha ↦ h1 a (by simp [ha]))
    (fun u huy hux ↦ by
      have huB : u.1 ∈ SB := u.2.resolve_right fun h ↦ h.elim hux huy
      obtain ⟨_, b, hbB, ⟨p⟩⟩ := huB
      exact ⟨b, hbB, h2 b (by simp [hbB]),
        hlift_Gxy V₂ p fun z hz ↦ .inl ⟨z.2, b, hbB, ⟨p.takeUntil z hz⟩⟩⟩)
  exact ⟨r, x, y, A, B, V₁, V₂, h1, h2, hCr_eq, by omega, by omega,
    hV_union, hV_inter, hV_sep, hxy, hside₁, hside₂⟩

/-- **Theorem 6 (`contractBoundaryEdge_preserves`)**: contracting an edge `x–v` (`x ∈ C`, `v ∉ C`)
in an internally 4-connected non-crossing graph with no nontrivial 4-separation preserves
`Connected`, `HasCycle`, `NoCrossCycle`, and `WeakFourConn`. -/
theorem contractBoundaryEdge_preserves {U : Type u} {G : SimpleGraph U} {C : List U}
    (hconn : G.Connected) (hC : G.HasCycle C) (h4C : 4 ≤ C.length) (hnc : G.NoCrossCycle C)
    (h4 : G.InternalFourConn C)
    (hno4 : ∀ A B : Set U, G.IsSeparation A B → (∀ u ∈ C, u ∈ A) → (A \ B).Nonempty →
      (A ∩ B).encard ≤ 4 → (B \ A).encard ≤ 1)
    {x v : U} (hx : x ∈ C) (hv : v ∉ C) (hxv : G.Adj x v) :
    let U' := {u : U // u ≠ v}
    let G' : SimpleGraph U' := SimpleGraph.fromRel fun a b ↦
      G.Adj a.1 b.1 ∨ (a.1 = x ∧ G.Adj v b.1) ∨ (b.1 = x ∧ G.Adj v a.1)
    let C' : List U' := C.pmap (fun u hu ↦ ⟨u, hu⟩) (fun _ hu h ↦ hv (h ▸ hu))
    G'.Connected ∧ G'.HasCycle C' ∧ G'.NoCrossCycle C' ∧ G'.WeakFourConn C' := by
  classical
  intro U' G' C'
  let x' : U' := ⟨x, G.ne_of_adj hxv⟩
  have hG_to_G' : ∀ a b : U', G.Adj a.1 b.1 → G'.Adj a b := fun a b hab ↦
    ⟨fun h ↦ G.ne_of_adj hab (congrArg Subtype.val h), .inl (.inl hab)⟩
  have hxv_adj : ∀ b : U', b ≠ x' → G.Adj v b.1 → G'.Adj x' b := fun b hne hvb ↦
    ⟨hne.symm, .inl (.inr (.inl ⟨rfl, hvb⟩))⟩
  have hG'_adj_cases : ∀ a b : U', G'.Adj a b →
      G.Adj a.1 b.1 ∨ (a = x' ∧ G.Adj v b.1) ∨ (b = x' ∧ G.Adj v a.1) := fun a b hab ↦ by
    rcases hab.2 with (h | ⟨ha, hvb⟩ | ⟨hb, hva⟩) | (h | ⟨hb, hva⟩ | ⟨ha, hvb⟩)
    · exact .inl h
    · exact .inr (.inl ⟨Subtype.ext ha, hvb⟩)
    · exact .inr (.inr ⟨Subtype.ext hb, hva⟩)
    · exact .inl h.symm
    · exact .inr (.inr ⟨Subtype.ext hb, hva⟩)
    · exact .inr (.inl ⟨Subtype.ext ha, hvb⟩)
  have hG'_conn : G'.Connected := connected_bypass_vert hconn ⟨x'⟩ hG_to_G' fun a b ha hb ↦ by
    have h1 : G'.Reachable a x' := by
      by_cases h : a = x'
      · exact h ▸ .refl _
      · exact (hxv_adj a h ha).symm.reachable
    have h2 : G'.Reachable x' b := by
      by_cases h : b = x'
      · exact h ▸ .refl _
      · exact (hxv_adj b h hb).reachable
    exact h1.trans h2
  have hG'_cyc : G'.HasCycle C' := hasCycle_pmap hC _ hG_to_G'
  have hC'_len : C'.length = C.length := List.length_pmap
  have hC'_get : ∀ i : Fin C'.length, (C'.get i).1 = C.get ⟨i.1, hC'_len ▸ i.2⟩ := fun i ↦ by
    simp only [C', List.get_eq_getElem, List.getElem_pmap]
  have hG'_nc : G'.NoCrossCycle C' := by
    intro i₁ i₂ i₃ i₄ h12 h23 h34 ⟨p₁, p₂, _, _, hdisj⟩
    have hstep : ∀ s t : U', G'.Adj s t → G.Adj s.1 t.1 ∨ (G.Adj s.1 v ∧ G.Adj v t.1) :=
      fun s t h ↦ by
        rcases hG'_adj_cases s t h with hG | ⟨rfl, hvt⟩ | ⟨rfl, hvs⟩
        · exact .inl hG
        · exact .inr ⟨hxv, hvt⟩
        · exact .inr ⟨hvs.symm, hxv.symm⟩
    have hedge_no_x : ∀ {a b : U'} (p : G'.Walk a b), x' ∉ p.support →
        ∀ s t : U', s(s, t) ∈ p.edges → G.Adj s.1 t.1 := fun p hxnot s t hst ↦ by
      rcases hG'_adj_cases s t (p.adj_of_mem_edges hst) with hG | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hG
      · exact (hxnot (p.fst_mem_support_of_mem_edges hst)).elim
      · exact (hxnot (p.snd_mem_support_of_mem_edges hst)).elim
    by_cases hx1 : x' ∈ p₁.support
    · obtain ⟨q₁, hq₁⟩ := walk_lift_via_vert hstep p₁
      obtain ⟨q₂, hq₂⟩ := walk_lift_edges Subtype.val p₂ (hedge_no_x p₂ (fun h ↦ hdisj hx1 h))
      refine noCross_contra_of_disjoint_walks hnc
        (j₁ := ⟨i₁.1, hC'_len ▸ i₁.2⟩) (j₂ := ⟨i₂.1, hC'_len ▸ i₂.2⟩)
        (j₃ := ⟨i₃.1, hC'_len ▸ i₃.2⟩) (j₄ := ⟨i₄.1, hC'_len ▸ i₄.2⟩) h12 h23 h34
        (hC'_get i₁) (hC'_get i₂) (hC'_get i₃) (hC'_get i₄) q₁ q₂ fun u hu1 hu2 ↦ ?_
      rw [hq₂] at hu2; obtain ⟨y, hy2, rfl⟩ := List.mem_map.mp hu2
      exact (hq₁ y.1 hu1).elim y.2 fun ⟨s, hs1, hsy⟩ ↦ hdisj hs1 (Subtype.ext hsy ▸ hy2)
    · obtain ⟨q₁, hq₁⟩ := walk_lift_edges Subtype.val p₁ (hedge_no_x p₁ hx1)
      obtain ⟨q₂, hq₂⟩ := walk_lift_via_vert hstep p₂
      refine noCross_contra_of_disjoint_walks hnc
        (j₁ := ⟨i₁.1, hC'_len ▸ i₁.2⟩) (j₂ := ⟨i₂.1, hC'_len ▸ i₂.2⟩)
        (j₃ := ⟨i₃.1, hC'_len ▸ i₃.2⟩) (j₄ := ⟨i₄.1, hC'_len ▸ i₄.2⟩) h12 h23 h34
        (hC'_get i₁) (hC'_get i₂) (hC'_get i₃) (hC'_get i₄) q₁ q₂ fun u hu1 hu2 ↦ ?_
      rw [hq₁] at hu1; obtain ⟨s, hs1, rfl⟩ := List.mem_map.mp hu1
      exact (hq₂ s.1 hu2).elim s.2 fun ⟨y, hy2, hys⟩ ↦ hdisj hs1 (Subtype.ext hys.symm ▸ hy2)
  have hG'_w4 : G'.WeakFourConn C' := by
    intro A' B' hsep' hC' h3'
    have hx'A : x' ∈ A' := hC' x' (List.mem_pmap.mpr ⟨x, hx, rfl⟩)
    have hcompl : ({u : U | u ≠ v})ᶜ = {v} := by ext u; simp
    by_cases hx'B : x' ∈ B'
    · obtain ⟨hsep, hAB, hBA⟩ := sep_lift_both (G := G) (S := {u : U | u ≠ v}) hsep' hG_to_G'
      rw [hcompl] at hsep hAB hBA
      have hCA : ∀ u ∈ C, u ∈ Subtype.val '' A' ∪ {v} := fun u huC ↦
        .inl ⟨⟨u, fun h ↦ hv (h ▸ huC)⟩, hC' _ (List.mem_pmap.mpr ⟨u, huC, rfl⟩), rfl⟩
      have h4_card : ((Subtype.val '' A' ∪ {v}) ∩ (Subtype.val '' B' ∪ {v})).encard ≤ 4 := by
        have henc : ((Subtype.val '' A' ∪ {v}) ∩ (Subtype.val '' B' ∪ {v})).encard =
            (Subtype.val '' (A' ∩ B') ∪ {v}).encard := congrArg Set.encard hAB
        rw [henc]
        calc (Subtype.val '' (A' ∩ B') ∪ {v}).encard
            ≤ (Subtype.val '' (A' ∩ B')).encard + ({v} : Set U).encard := Set.encard_union_le _ _
          _ ≤ (A' ∩ B').encard + 1 := add_le_add (Set.encard_image_le _ _) (by simp)
          _ ≤ 3 + 1 := add_le_add h3' le_rfl
          _ = 4 := by norm_num
      have hAB_ne : ((Subtype.val '' A' ∪ {v}) \ (Subtype.val '' B' ∪ {v})).Nonempty := by
        by_contra hemp
        have hsub : {u : U | u ∈ C} ⊆ Subtype.val '' (A' ∩ B') := fun u huC ↦ by
          have huA := hCA u huC
          have huB : u ∈ Subtype.val '' B' ∪ {v} := by
            by_contra huB'; exact hemp ⟨u, huA, huB'⟩
          have huAB : u ∈ Subtype.val '' (A' ∩ B') ∪ {v} := hAB ▸ ⟨huA, huB⟩
          exact huAB.resolve_right fun h ↦ hv (h ▸ huC)
        have hC_card : (4 : ℕ∞) ≤ ({u : U | u ∈ C}).encard := by
          have hfin : ({u : U | u ∈ C}).Finite := C.finite_toSet
          rw [← hfin.cast_ncard_eq, Set.ncard_eq_toFinset_card _ hfin,
            show hfin.toFinset = C.toFinset by ext z; simp,
            List.toFinset_card_of_nodup hC.2.1]
          exact_mod_cast h4C
        exact absurd (hC_card.trans ((Set.encard_le_encard hsub).trans
          ((Set.encard_image_le _ _).trans h3'))) (by decide)
      have hsub := Set.encard_le_one_iff_subsingleton.mp (hno4 _ _ hsep hCA hAB_ne h4_card)
      exact fun s hs t ht ↦ Subtype.ext (hsub (hBA ▸ ⟨s, hs, rfl⟩) (hBA ▸ ⟨t, ht, rfl⟩))
    · obtain ⟨hsep, hAB, hBA⟩ := sep_lift_left (G := G) (S := {u : U | u ≠ v}) hsep' hG_to_G'
        (fun u hu b hb hadj ↦ by
          have huv : u = v := not_ne_iff.mp hu
          exact hsep'.2 ⟨hx'A, hx'B⟩ hb (hxv_adj b (fun h ↦ hb.2 (h ▸ hx'A)) (huv ▸ hadj)))
      have hemp := h4 _ _ hsep
        (fun u huC ↦ .inl ⟨⟨u, fun h ↦ hv (h ▸ huC)⟩, hC' _ (List.mem_pmap.mpr ⟨u, huC, rfl⟩), rfl⟩)
        (by rw [hAB]; exact (Set.encard_image_le _ _).trans h3')
      exact fun s hs _ _ ↦ by
        have hs' : s.1 ∈ (∅ : Set U) := hemp ▸ hBA ▸ ⟨s, hs, rfl⟩
        exact hs'.elim
  exact ⟨hG'_conn, hG'_cyc, hG'_nc, hG'_w4⟩

end ChordAndContract

end SimpleGraph
