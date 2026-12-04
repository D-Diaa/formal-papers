module

public import PaperLib.Combinatorics.GraphMinor.BlockTreeDecomposition
public import PaperLib.Combinatorics.GraphMinor.SurfaceRendition

import Mathlib.Tactic.FinCases

/-!
# Graph Societies, Cyclic Orderings, Transactions, and Renditions

This module develops the foundational theory of graph societies, crosses, segments, transactions,
and cylindrical renditions on canonical `SimpleGraph` and `SigmaRendition` carriers:

1. **Cyclic orderings and segments (`SimpleGraph.CyclicOrder`)**: finite cyclic orderings on a
   vertex subset $V(\Omega) \subseteq V$, modular cyclic distance, 4-point and $m$-point cyclic
   orderings, segments, 4-segment partitions, and oriented segment traversals.
2. **Societies, crosses, transactions, and depth (`SimpleGraph.Society`)**: crosses,
   transactions, minimal end segments, monotone/planar/crosscap/handle transactions, exposed and
   unexposed transactions relative to a $\Sigma$-rendition, and society depth.
3. **Society renditions and cylindrical renditions (`SimpleGraph.SocietyRendition`,
   `SimpleGraph.CylindricalRendition`)**: society renditions along a boundary circle and
   cylindrical renditions on `Surface.unitClosedDisk` with breadth `1`.
4. **Concrete witnesses**: `SimpleGraph.finCyclicOrder` on `Fin n` and $K_4$ with cyclic order
   `(0, 1, 2, 3)` (`SimpleGraph.completeGraph4Society`), which has a cross, a transaction of order
   `2`, and exact depth `2`.

All results are proved under standard Lean axioms.
-/

public section

namespace SimpleGraph

/-! ### Part A: Cyclic Orderings and Segments -/

section CyclicOrder

variable {V : Type*}

/-- A finite cyclic ordering $\Omega$ on an embedded subset of vertices in `V`. -/
structure CyclicOrder (V : Type*) where
  /-- The number of vertices in the cyclic ordering. -/
  len : ℕ
  /-- The injective enumeration of the vertices in cyclic order. -/
  vertex : Fin len ↪ V

namespace CyclicOrder

/-- The vertex set $V(\Omega) \subseteq V$ of a cyclic ordering. -/
@[expose] def vertexSet (Ω : CyclicOrder V) : Set V := Set.range Ω.vertex

/-- Unfolding lemma for `CyclicOrder.vertexSet`. -/
theorem vertexSet_def (Ω : CyclicOrder V) : Ω.vertexSet = Set.range Ω.vertex := rfl

/-- Membership characterization for `CyclicOrder.vertexSet`. -/
@[simp] theorem mem_vertexSet_iff {Ω : CyclicOrder V} {v : V} :
    v ∈ Ω.vertexSet ↔ ∃ i : Fin Ω.len, Ω.vertex i = v := Iff.rfl

/-- Forward cyclic distance from `a` to `b` in `Fin Ω.len`. -/
@[expose] def cdist (Ω : CyclicOrder V) (a b : Fin Ω.len) : ℕ :=
  (b.1 + Ω.len - a.1) % Ω.len

/-- Unfolding lemma for `CyclicOrder.cdist`. -/
theorem cdist_def (Ω : CyclicOrder V) (a b : Fin Ω.len) :
    Ω.cdist a b = (b.1 + Ω.len - a.1) % Ω.len := rfl

/-- Forward cyclic distance is strictly less than `Ω.len`. -/
theorem cdist_lt (Ω : CyclicOrder V) (a b : Fin Ω.len) : Ω.cdist a b < Ω.len :=
  Nat.mod_lt _ (Nat.zero_lt_of_lt a.2)

/-- Forward cyclic distance from `a` to itself is `0`. -/
@[simp] theorem cdist_self (Ω : CyclicOrder V) (a : Fin Ω.len) : Ω.cdist a a = 0 := by
  dsimp only [cdist]; rw [show a.1 + Ω.len - a.1 = Ω.len by omega, Nat.mod_self]

/-- Forward cyclic distance when `a.1 ≤ b.1`. -/
theorem cdist_of_le (Ω : CyclicOrder V) {a b : Fin Ω.len} (h : a.1 ≤ b.1) :
    Ω.cdist a b = b.1 - a.1 := by
  dsimp only [cdist]
  rw [show b.1 + Ω.len - a.1 = (b.1 - a.1) + Ω.len by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

/-- Forward cyclic distance when `b.1 < a.1`. -/
theorem cdist_of_lt (Ω : CyclicOrder V) {a b : Fin Ω.len} (h : b.1 < a.1) :
    Ω.cdist a b = b.1 + Ω.len - a.1 := by
  dsimp only [cdist]; exact Nat.mod_eq_of_lt (by omega)

/-- Forward cyclic distance vanishes if and only if the indices coincide. -/
theorem cdist_eq_zero_iff (Ω : CyclicOrder V) {a b : Fin Ω.len} :
    Ω.cdist a b = 0 ↔ a = b := by
  constructor
  · intro h
    by_cases hle : a.1 ≤ b.1
    · rw [Ω.cdist_of_le hle] at h; exact Fin.ext (by omega)
    · rw [Ω.cdist_of_lt (by omega)] at h; omega
  · rintro rfl; exact Ω.cdist_self a

/-- Positive cyclic distance characterizes distinct indices. -/
theorem cdist_pos_iff (Ω : CyclicOrder V) {a b : Fin Ω.len} : 0 < Ω.cdist a b ↔ a ≠ b := by
  rw [Nat.pos_iff_ne_zero, ne_eq, Ω.cdist_eq_zero_iff]

/-- Opposite cyclic distances between distinct indices sum to `Ω.len`. -/
theorem cdist_add_symm (Ω : CyclicOrder V) {a b : Fin Ω.len} (h : a ≠ b) :
    Ω.cdist a b + Ω.cdist b a = Ω.len := by
  have hne : a.1 ≠ b.1 := fun heq ↦ h (Fin.ext heq)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [Ω.cdist_of_le (le_of_lt hlt), Ω.cdist_of_lt hlt]; omega
  · rw [Ω.cdist_of_lt hgt, Ω.cdist_of_le (le_of_lt hgt)]; omega

/-- Monotone difference formula for cyclic distance. -/
theorem cdist_sub_of_le (Ω : CyclicOrder V) {x y z : Fin Ω.len}
    (h : Ω.cdist x y ≤ Ω.cdist x z) : Ω.cdist y z = Ω.cdist x z - Ω.cdist x y := by
  have hx := x.2; have hy := y.2; have hz := z.2
  by_cases hxy : x.1 ≤ y.1 <;> by_cases hxz : x.1 ≤ z.1
  · have h1 := Ω.cdist_of_le hxy; have h2 := Ω.cdist_of_le hxz
    rw [h1, h2] at h; have h3 := Ω.cdist_of_le (show y.1 ≤ z.1 by omega); omega
  · have h1 := Ω.cdist_of_le hxy; have h2 := Ω.cdist_of_lt (show z.1 < x.1 by omega)
    have h3 := Ω.cdist_of_lt (show z.1 < y.1 by omega); omega
  · have h1 := Ω.cdist_of_lt (show y.1 < x.1 by omega); have h2 := Ω.cdist_of_le hxz
    omega
  · have h1 := Ω.cdist_of_lt (show y.1 < x.1 by omega)
    have h2 := Ω.cdist_of_lt (show z.1 < x.1 by omega)
    rw [h1, h2] at h; have h3 := Ω.cdist_of_le (show y.1 ≤ z.1 by omega); omega

/-- Reversing indices swaps arguments in cyclic distance. -/
theorem cdist_rev (Ω : CyclicOrder V) (a b : Fin Ω.len) :
    Ω.cdist a.rev b.rev = Ω.cdist b a := by
  dsimp only [cdist]; rw [Fin.val_rev, Fin.val_rev]; congr 1; omega

/-- Four indices `i₁, i₂, i₃, i₄` occur in strict forward cyclic order around `Ω`. -/
@[expose] def OccursInOrder (Ω : CyclicOrder V) (i₁ i₂ i₃ i₄ : Fin Ω.len) : Prop :=
  0 < Ω.cdist i₁ i₂ ∧ Ω.cdist i₁ i₂ < Ω.cdist i₁ i₃ ∧ Ω.cdist i₁ i₃ < Ω.cdist i₁ i₄

/-- Equivalence characterization for `CyclicOrder.OccursInOrder`. -/
@[simp] theorem occursInOrder_iff {Ω : CyclicOrder V} {i₁ i₂ i₃ i₄ : Fin Ω.len} :
    Ω.OccursInOrder i₁ i₂ i₃ i₄ ↔
      0 < Ω.cdist i₁ i₂ ∧ Ω.cdist i₁ i₂ < Ω.cdist i₁ i₃ ∧ Ω.cdist i₁ i₃ < Ω.cdist i₁ i₄ := Iff.rfl

/-- `OccursInOrder` implies at least `4` vertices in the cyclic order. -/
theorem OccursInOrder.four_le {Ω : CyclicOrder V} {i₁ i₂ i₃ i₄ : Fin Ω.len}
    (h : Ω.OccursInOrder i₁ i₂ i₃ i₄) : 4 ≤ Ω.len := by
  rcases h with ⟨h1, h2, h3⟩; have := Ω.cdist_lt i₁ i₄; omega

/-- Cyclic rotation of `OccursInOrder`. -/
theorem OccursInOrder.rotate {Ω : CyclicOrder V} {i₁ i₂ i₃ i₄ : Fin Ω.len}
    (h : Ω.OccursInOrder i₁ i₂ i₃ i₄) : Ω.OccursInOrder i₂ i₃ i₄ i₁ := by
  have h23 := Ω.cdist_sub_of_le (le_of_lt h.2.1)
  have h24 := Ω.cdist_sub_of_le (le_of_lt (lt_trans h.2.1 h.2.2))
  have h21 := Ω.cdist_add_symm ((Ω.cdist_pos_iff).mp h.1)
  have hlt := Ω.cdist_lt i₁ i₄
  rcases h with ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega⟩

/-- A finite sequence of indices `f : Fin m → Fin Ω.len` appears in strict forward cyclic order
around `Ω`. -/
@[expose] def AppearsInOrder (Ω : CyclicOrder V) {m : ℕ} (f : Fin m → Fin Ω.len) : Prop :=
  ∀ (hm : 0 < m), StrictMono (fun i : Fin m ↦ Ω.cdist (f ⟨0, hm⟩) (f i))

/-- Equivalence characterization for `CyclicOrder.AppearsInOrder`. -/
@[simp] theorem appearsInOrder_iff {Ω : CyclicOrder V} {m : ℕ} {f : Fin m → Fin Ω.len} :
    Ω.AppearsInOrder f ↔
      ∀ (hm : 0 < m), StrictMono (fun i : Fin m ↦ Ω.cdist (f ⟨0, hm⟩) (f i)) := Iff.rfl

/-- A subset `S ⊆ V` is a *segment* of `Ω` if `S ⊆ V(Ω)` and `S` is empty, all of `V(Ω)`, or a
contiguous cyclic interval `[a, a + k)` of length `k ≤ Ω.len` (at most two endpoints). -/
@[expose] def IsSegment (Ω : CyclicOrder V) (S : Set V) : Prop :=
  S ⊆ Ω.vertexSet ∧
    (S = ∅ ∨ S = Ω.vertexSet ∨
      ∃ (a : Fin Ω.len) (k : ℕ), k ≤ Ω.len ∧
        ∀ j : Fin Ω.len, Ω.vertex j ∈ S ↔ Ω.cdist a j < k)

/-- Equivalence characterization for `CyclicOrder.IsSegment`. -/
@[simp] theorem isSegment_iff {Ω : CyclicOrder V} {S : Set V} :
    Ω.IsSegment S ↔
      S ⊆ Ω.vertexSet ∧
        (S = ∅ ∨ S = Ω.vertexSet ∨
          ∃ (a : Fin Ω.len) (k : ℕ), k ≤ Ω.len ∧
            ∀ j : Fin Ω.len, Ω.vertex j ∈ S ↔ Ω.cdist a j < k) := Iff.rfl

/-- The empty set is a segment of `Ω`. -/
theorem isSegment_empty (Ω : CyclicOrder V) : Ω.IsSegment ∅ := ⟨Set.empty_subset _, Or.inl rfl⟩

/-- The full vertex set `V(Ω)` is a segment of `Ω`. -/
theorem isSegment_vertexSet (Ω : CyclicOrder V) : Ω.IsSegment Ω.vertexSet :=
  ⟨Set.Subset.rfl, Or.inr (Or.inl rfl)⟩

/-- The segment `a Ω b` from `Ω.vertex a` forward along `Ω` to `Ω.vertex b`. -/
@[expose] def segment (Ω : CyclicOrder V) (a b : Fin Ω.len) : Set V :=
  {v : V | ∃ j : Fin Ω.len, Ω.vertex j = v ∧ Ω.cdist a j ≤ Ω.cdist a b}

/-- Unfolding lemma for `CyclicOrder.segment`. -/
theorem segment_def (Ω : CyclicOrder V) (a b : Fin Ω.len) :
    Ω.segment a b = {v : V | ∃ j : Fin Ω.len, Ω.vertex j = v ∧ Ω.cdist a j ≤ Ω.cdist a b} := rfl

/-- Membership characterization for `CyclicOrder.segment`. -/
@[simp] theorem mem_segment_iff {Ω : CyclicOrder V} {a b : Fin Ω.len} {v : V} :
    v ∈ Ω.segment a b ↔ ∃ j : Fin Ω.len, Ω.vertex j = v ∧ Ω.cdist a j ≤ Ω.cdist a b := Iff.rfl

/-- Membership of `Ω.vertex j` in `Ω.segment a b` reduces to `Ω.cdist a j ≤ Ω.cdist a b`. -/
theorem vertex_mem_segment_iff {Ω : CyclicOrder V} {a b j : Fin Ω.len} :
    Ω.vertex j ∈ Ω.segment a b ↔ Ω.cdist a j ≤ Ω.cdist a b :=
  ⟨fun ⟨_, hj', h⟩ ↦ Ω.vertex.injective hj' ▸ h, fun h ↦ ⟨j, rfl, h⟩⟩

/-- `Ω.segment a b` is always a segment of `Ω`. -/
theorem isSegment_segment (Ω : CyclicOrder V) (a b : Fin Ω.len) :
    Ω.IsSegment (Ω.segment a b) := by
  refine ⟨fun _ ⟨j, hj, _⟩ ↦ ⟨j, hj⟩, Or.inr (Or.inr ⟨a, Ω.cdist a b + 1, ?_, fun j ↦ ?_⟩)⟩
  · have := Ω.cdist_lt a b; omega
  · rw [vertex_mem_segment_iff, Nat.lt_succ_iff]

/-- Four subsets `S₁, S₂, S₃, S₄ ⊆ V(Ω)` partition `V(Ω)` as consecutive cyclic intervals in
order around `Ω`. -/
@[expose] def IsFourPart (Ω : CyclicOrder V) (S₁ S₂ S₃ S₄ : Set V) : Prop :=
  ∃ (s : Fin Ω.len) (l₁ l₂ l₃ l₄ : ℕ),
    l₁ + l₂ + l₃ + l₄ = Ω.len ∧
    S₁ ⊆ Ω.vertexSet ∧ S₂ ⊆ Ω.vertexSet ∧ S₃ ⊆ Ω.vertexSet ∧ S₄ ⊆ Ω.vertexSet ∧
    (∀ j : Fin Ω.len, Ω.vertex j ∈ S₁ ↔ Ω.cdist s j < l₁) ∧
    (∀ j : Fin Ω.len, Ω.vertex j ∈ S₂ ↔ l₁ ≤ Ω.cdist s j ∧ Ω.cdist s j < l₁ + l₂) ∧
    (∀ j : Fin Ω.len, Ω.vertex j ∈ S₃ ↔ l₁ + l₂ ≤ Ω.cdist s j ∧ Ω.cdist s j < l₁ + l₂ + l₃) ∧
    (∀ j : Fin Ω.len, Ω.vertex j ∈ S₄ ↔ l₁ + l₂ + l₃ ≤ Ω.cdist s j)

/-- Equivalence characterization for `CyclicOrder.IsFourPart`. -/
@[simp] theorem isFourPart_iff {Ω : CyclicOrder V} {S₁ S₂ S₃ S₄ : Set V} :
    Ω.IsFourPart S₁ S₂ S₃ S₄ ↔
      ∃ (s : Fin Ω.len) (l₁ l₂ l₃ l₄ : ℕ),
        l₁ + l₂ + l₃ + l₄ = Ω.len ∧
        S₁ ⊆ Ω.vertexSet ∧ S₂ ⊆ Ω.vertexSet ∧ S₃ ⊆ Ω.vertexSet ∧ S₄ ⊆ Ω.vertexSet ∧
        (∀ j : Fin Ω.len, Ω.vertex j ∈ S₁ ↔ Ω.cdist s j < l₁) ∧
        (∀ j : Fin Ω.len, Ω.vertex j ∈ S₂ ↔ l₁ ≤ Ω.cdist s j ∧ Ω.cdist s j < l₁ + l₂) ∧
        (∀ j : Fin Ω.len, Ω.vertex j ∈ S₃ ↔
          l₁ + l₂ ≤ Ω.cdist s j ∧ Ω.cdist s j < l₁ + l₂ + l₃) ∧
        (∀ j : Fin Ω.len, Ω.vertex j ∈ S₄ ↔ l₁ + l₂ + l₃ ≤ Ω.cdist s j) := Iff.rfl

/-- A sequence `x : Fin k → V` appears in segment `X` of `Ω` in the linear order induced by `Ω`. -/
@[expose] def InSegmentOrder (Ω : CyclicOrder V) (X : Set V)
    {k : ℕ} (x : Fin k → V) : Prop :=
  Ω.IsSegment X ∧ (∀ i, x i ∈ X) ∧
    (k = 0 ∨ ∃ (a : Fin Ω.len) (m : ℕ) (idx : Fin k → Fin Ω.len),
      m ≤ Ω.len ∧ (∀ j : Fin Ω.len, Ω.vertex j ∈ X ↔ Ω.cdist a j < m) ∧
      (∀ i, Ω.vertex (idx i) = x i) ∧ StrictMono (fun i ↦ Ω.cdist a (idx i)))

/-- Equivalence characterization for `CyclicOrder.InSegmentOrder`. -/
@[simp] theorem inSegmentOrder_iff {Ω : CyclicOrder V} {X : Set V}
    {k : ℕ} {x : Fin k → V} :
    Ω.InSegmentOrder X x ↔
      Ω.IsSegment X ∧ (∀ i, x i ∈ X) ∧
        (k = 0 ∨ ∃ (a : Fin Ω.len) (m : ℕ) (idx : Fin k → Fin Ω.len),
          m ≤ Ω.len ∧ (∀ j : Fin Ω.len, Ω.vertex j ∈ X ↔ Ω.cdist a j < m) ∧
          (∀ i, Ω.vertex (idx i) = x i) ∧ StrictMono (fun i ↦ Ω.cdist a (idx i))) := Iff.rfl

/-- A sequence `seq : Fin m → V` traverses the segment `X` of `Ω` (forward or backward along `Ω`),
respecting the listed order of `x : Fin k → V`. -/
@[expose] def TraversesSegment (Ω : CyclicOrder V) (X : Set V) {k : ℕ} (x : Fin k → V)
    (m : ℕ) (seq : Fin m → V) : Prop :=
  Ω.IsSegment X ∧ Set.range seq = X ∧ m ≤ Ω.len ∧
    ∃ (ori : Bool) (a : Fin Ω.len) (hm : m ≤ Ω.len),
      (∀ i : Fin m, ∃ _ : 0 < Ω.len,
        seq i = Ω.vertex (if ori then a + ⟨i.1, lt_of_lt_of_le i.2 hm⟩
          else a - ⟨i.1, lt_of_lt_of_le i.2 hm⟩)) ∧
      (∃ idx : Fin k → Fin m, StrictMono idx ∧ ∀ i, x i = seq (idx i))

/-- Equivalence characterization for `CyclicOrder.TraversesSegment`. -/
@[simp] theorem traversesSegment_iff {Ω : CyclicOrder V} {X : Set V} {k : ℕ}
    {x : Fin k → V} {m : ℕ} {seq : Fin m → V} :
    Ω.TraversesSegment X x m seq ↔
      Ω.IsSegment X ∧ Set.range seq = X ∧ m ≤ Ω.len ∧
        ∃ (ori : Bool) (a : Fin Ω.len) (hm : m ≤ Ω.len),
          (∀ i : Fin m, ∃ _ : 0 < Ω.len,
            seq i = Ω.vertex (if ori then a + ⟨i.1, lt_of_lt_of_le i.2 hm⟩
              else a - ⟨i.1, lt_of_lt_of_le i.2 hm⟩)) ∧
          (∃ idx : Fin k → Fin m, StrictMono idx ∧ ∀ i, x i = seq (idx i)) := Iff.rfl

end CyclicOrder

end CyclicOrder

/-! ### Part B: Societies, Crosses, Transactions, and Depth -/

section Society

variable {V : Type*}

/-- A *society* $(G, \Omega)$ consists of a simple graph `G` together with a finite cyclic ordering
$\Omega$ on a subset of its vertices. -/
structure Society (G : SimpleGraph V) where
  /-- The underlying cyclic ordering $\Omega$ with $V(\Omega) \subseteq V$. -/
  order : CyclicOrder V

namespace Society

variable {G : SimpleGraph V}

/-- The vertex set $V(\Omega)$ of the society `S`. -/
@[expose] def vertexSet (S : G.Society) : Set V := S.order.vertexSet

/-- Unfolding lemma for `Society.vertexSet`. -/
theorem vertexSet_def (S : G.Society) : S.vertexSet = S.order.vertexSet := rfl

/-- Membership characterization for `Society.vertexSet`. -/
@[simp] theorem mem_vertexSet_iff {S : G.Society} {v : V} :
    v ∈ S.vertexSet ↔ ∃ i : Fin S.order.len, S.order.vertex i = v := Iff.rfl

/-- A society `S` *has a cross* if there exist four indices `i₁, i₂, j₁, j₂` in cyclic order
along `S.order` and two vertex-disjoint paths in `G` between `(i₁, j₁)` and `(i₂, j₂)` that are
internally disjoint from `V(Ω)`. -/
@[expose] def HasCross (S : G.Society) : Prop :=
  ∃ (i₁ i₂ j₁ j₂ : Fin S.order.len)
    (P₁ : G.Walk (S.order.vertex i₁) (S.order.vertex j₁))
    (P₂ : G.Walk (S.order.vertex i₂) (S.order.vertex j₂)),
    S.order.OccursInOrder i₁ i₂ j₁ j₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧
      List.Disjoint P₁.support P₂.support ∧
      (∀ v ∈ P₁.support, v ∈ S.order.vertexSet →
        v = S.order.vertex i₁ ∨ v = S.order.vertex j₁) ∧
      (∀ v ∈ P₂.support, v ∈ S.order.vertexSet →
        v = S.order.vertex i₂ ∨ v = S.order.vertex j₂)

/-- Equivalence characterization for `Society.HasCross`. -/
@[simp] theorem hasCross_iff {S : G.Society} :
    S.HasCross ↔
      ∃ (i₁ i₂ j₁ j₂ : Fin S.order.len)
        (P₁ : G.Walk (S.order.vertex i₁) (S.order.vertex j₁))
        (P₂ : G.Walk (S.order.vertex i₂) (S.order.vertex j₂)),
        S.order.OccursInOrder i₁ i₂ j₁ j₂ ∧ P₁.IsPath ∧ P₂.IsPath ∧
          List.Disjoint P₁.support P₂.support ∧
          (∀ v ∈ P₁.support, v ∈ S.order.vertexSet →
            v = S.order.vertex i₁ ∨ v = S.order.vertex j₁) ∧
          (∀ v ∈ P₂.support, v ∈ S.order.vertexSet →
            v = S.order.vertex i₂ ∨ v = S.order.vertex j₂) := Iff.rfl

/-- A society `S` *has a transaction of order `k`* if there exist two disjoint segments `A, B` of
`S.order` and an `A`-`B`-linkage of size `k` in `G`. -/
@[expose] def HasTransaction (S : G.Society) (k : ℕ) : Prop :=
  ∃ A B : Set V, S.order.IsSegment A ∧ S.order.IsSegment B ∧
    Disjoint A B ∧ G.HasXYLinkage A B k

/-- Equivalence characterization for `Society.HasTransaction`. -/
@[simp] theorem hasTransaction_iff {S : G.Society} {k : ℕ} :
    S.HasTransaction k ↔
      ∃ A B : Set V, S.order.IsSegment A ∧ S.order.IsSegment B ∧
        Disjoint A B ∧ G.HasXYLinkage A B k := Iff.rfl

/-- Every society admits a trivial transaction of order `0`. -/
theorem HasTransaction.zero (S : G.Society) : S.HasTransaction 0 :=
  ⟨∅, ∅, S.order.isSegment_empty, S.order.isSegment_empty,
    Set.disjoint_left.mpr (by simp), HasXYLinkage.zero G ∅ ∅⟩

/-- Downward monotonicity of `Society.HasTransaction` in the order `k`. -/
theorem HasTransaction.mono {S : G.Society} {k m : ℕ} (hkm : k ≤ m)
    (h : S.HasTransaction m) : S.HasTransaction k := by
  rcases h with ⟨A, B, hA, hB, hdisj, hlink⟩
  exact ⟨A, B, hA, hB, hdisj, hlink.mono hkm⟩

/-- An explicit family `(a, b, P)` is a *transaction between `A` and `B`* in `S` if `A, B` are
disjoint segments of `S.order` and `P` is an `A`-`B`-linkage in `G`. -/
@[expose] def IsTransactionOf (S : G.Society) {k : ℕ} (A B : Set V)
    (a b : Fin k → V) (P : ∀ i, G.Walk (a i) (b i)) : Prop :=
  S.order.IsSegment A ∧ S.order.IsSegment B ∧ Disjoint A B ∧
    (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
    (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
    Pairwise fun i j ↦ (P i).support.Disjoint (P j).support

/-- Equivalence characterization for `Society.IsTransactionOf`. -/
@[simp] theorem isTransactionOf_iff {S : G.Society} {k : ℕ} {A B : Set V}
    {a b : Fin k → V} {P : ∀ i, G.Walk (a i) (b i)} :
    S.IsTransactionOf A B a b P ↔
      S.order.IsSegment A ∧ S.order.IsSegment B ∧ Disjoint A B ∧
        (∀ i, a i ∈ A) ∧ (∀ i, b i ∈ B) ∧ (∀ i, (P i).IsPath) ∧
        (∀ i, ∀ v ∈ (P i).support, v ≠ a i → v ≠ b i → v ∉ A ∧ v ∉ B) ∧
        Pairwise fun i j ↦ (P i).support.Disjoint (P j).support := Iff.rfl

/-- Extracting `HasXYLinkage` from an explicit transaction. -/
theorem IsTransactionOf.hasXYLinkage {S : G.Society} {k : ℕ} {A B : Set V}
    {a b : Fin k → V} {P : ∀ i, G.Walk (a i) (b i)}
    (h : S.IsTransactionOf A B a b P) : G.HasXYLinkage A B k :=
  ⟨a, b, P, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- Extracting `HasTransaction` from an explicit transaction. -/
theorem IsTransactionOf.hasTransaction {S : G.Society} {k : ℕ} {A B : Set V}
    {a b : Fin k → V} {P : ∀ i, G.Walk (a i) (b i)}
    (h : S.IsTransactionOf A B a b P) : S.HasTransaction k :=
  ⟨A, B, h.1, h.2.1, h.2.2.1, h.hasXYLinkage⟩

/-- `X` is an inclusion-wise minimal segment containing `Set.range a`. -/
@[expose] def IsMinimalEndSegment (S : G.Society) {k : ℕ} (X : Set V) (a : Fin k → V) : Prop :=
  S.order.IsSegment X ∧ Set.range a ⊆ X ∧
    ∀ X' : Set V, S.order.IsSegment X' → Set.range a ⊆ X' → X' ⊆ X → X' = X

/-- Equivalence characterization for `Society.IsMinimalEndSegment`. -/
@[simp] theorem isMinimalEndSegment_iff {S : G.Society} {k : ℕ} {X : Set V} {a : Fin k → V} :
    S.IsMinimalEndSegment X a ↔
      S.order.IsSegment X ∧ Set.range a ⊆ X ∧
        ∀ X' : Set V, S.order.IsSegment X' → Set.range a ⊆ X' → X' ⊆ X → X' = X := Iff.rfl

/-- A transaction `(x, y, P)` between `X` and `Y` is *monotone* if `x_0, ..., x_{k-1}` appear
along `X` in the listed order (or its reverse) and `y_0, ..., y_{k-1}` appear along `Y` in the
listed order (or its reverse). -/
@[expose] def IsMonotoneTransaction (S : G.Society) {k : ℕ} (X Y : Set V)
    (x y : Fin k → V) (P : ∀ i, G.Walk (x i) (y i)) : Prop :=
  S.IsTransactionOf X Y x y P ∧
    (S.order.InSegmentOrder X x ∨ S.order.InSegmentOrder X (fun i ↦ x i.rev)) ∧
    (S.order.InSegmentOrder Y y ∨ S.order.InSegmentOrder Y (fun i ↦ y i.rev))

/-- Equivalence characterization for `Society.IsMonotoneTransaction`. -/
@[simp] theorem isMonotoneTransaction_iff {S : G.Society} {k : ℕ} {X Y : Set V}
    {x y : Fin k → V} {P : ∀ i, G.Walk (x i) (y i)} :
    S.IsMonotoneTransaction X Y x y P ↔
      S.IsTransactionOf X Y x y P ∧
        (S.order.InSegmentOrder X x ∨ S.order.InSegmentOrder X (fun i ↦ x i.rev)) ∧
        (S.order.InSegmentOrder Y y ∨ S.order.InSegmentOrder Y (fun i ↦ y i.rev)) := Iff.rfl

/-- A transaction `(x, y, P)` between `X` and `Y` is *planar* if `(x_1, ..., x_k, y_k, ..., y_1)`
appears in `S.order` in the listed cyclic ordering or its reverse. -/
@[expose] def IsPlanarTransaction (S : G.Society) {k : ℕ} (X Y : Set V)
    (x y : Fin k → V) (P : ∀ i, G.Walk (x i) (y i)) : Prop :=
  S.IsTransactionOf X Y x y P ∧
    ∃ (ix iy : Fin k → Fin S.order.len),
      (∀ i, S.order.vertex (ix i) = x i) ∧ (∀ i, S.order.vertex (iy i) = y i) ∧
      (S.order.AppearsInOrder (Fin.addCases ix (fun i ↦ iy i.rev)) ∨
        S.order.AppearsInOrder (fun t ↦ Fin.addCases ix (fun i ↦ iy i.rev) t.rev))

/-- Equivalence characterization for `Society.IsPlanarTransaction`. -/
@[simp] theorem isPlanarTransaction_iff {S : G.Society} {k : ℕ} {X Y : Set V}
    {x y : Fin k → V} {P : ∀ i, G.Walk (x i) (y i)} :
    S.IsPlanarTransaction X Y x y P ↔
      S.IsTransactionOf X Y x y P ∧
        ∃ (ix iy : Fin k → Fin S.order.len),
          (∀ i, S.order.vertex (ix i) = x i) ∧ (∀ i, S.order.vertex (iy i) = y i) ∧
          (S.order.AppearsInOrder (Fin.addCases ix (fun i ↦ iy i.rev)) ∨
            S.order.AppearsInOrder (fun t ↦ Fin.addCases ix (fun i ↦ iy i.rev) t.rev)) := Iff.rfl

/-- A transaction `(x, y, P)` between `X` and `Y` is a *crosscap transaction* if
`(x_1, ..., x_k, y_1, ..., y_k)` appears in `S.order` in the listed cyclic ordering or its
reverse. -/
@[expose] def IsCrosscapTransaction (S : G.Society) {k : ℕ} (X Y : Set V)
    (x y : Fin k → V) (P : ∀ i, G.Walk (x i) (y i)) : Prop :=
  S.IsTransactionOf X Y x y P ∧
    ∃ (ix iy : Fin k → Fin S.order.len),
      (∀ i, S.order.vertex (ix i) = x i) ∧ (∀ i, S.order.vertex (iy i) = y i) ∧
      (S.order.AppearsInOrder (Fin.addCases ix iy) ∨
        S.order.AppearsInOrder (fun t ↦ Fin.addCases ix iy t.rev))

/-- Equivalence characterization for `Society.IsCrosscapTransaction`. -/
@[simp] theorem isCrosscapTransaction_iff {S : G.Society} {k : ℕ} {X Y : Set V}
    {x y : Fin k → V} {P : ∀ i, G.Walk (x i) (y i)} :
    S.IsCrosscapTransaction X Y x y P ↔
      S.IsTransactionOf X Y x y P ∧
        ∃ (ix iy : Fin k → Fin S.order.len),
          (∀ i, S.order.vertex (ix i) = x i) ∧ (∀ i, S.order.vertex (iy i) = y i) ∧
          (S.order.AppearsInOrder (Fin.addCases ix iy) ∨
            S.order.AppearsInOrder (fun t ↦ Fin.addCases ix iy t.rev)) := Iff.rfl

/-- A transaction of order `2n` (`0 < n`) is a *handle transaction* if it partitions into two
planar transactions `R, Q` of order `n` whose four end segments alternate as
`S_1^R, S_1^Q, S_2^R, S_2^Q` around `S.order`. -/
@[expose] def IsHandleTransaction (S : G.Society) {n : ℕ} (A B : Set V)
    (a b : Fin (n + n) → V) (P : ∀ i, G.Walk (a i) (b i)) : Prop :=
  0 < n ∧ S.IsTransactionOf A B a b P ∧
    ∃ (e : Fin n ⊕ Fin n ≃ Fin (n + n)) (SR₁ SQ₁ SR₂ SQ₂ : Set V),
      SR₁.Nonempty ∧ SQ₁.Nonempty ∧ SR₂.Nonempty ∧ SQ₂.Nonempty ∧
      S.order.IsFourPart SR₁ SQ₁ SR₂ SQ₂ ∧
      S.IsPlanarTransaction SR₁ SR₂ (fun i ↦ a (e (.inl i))) (fun i ↦ b (e (.inl i)))
        (fun i ↦ P (e (.inl i))) ∧
      S.IsPlanarTransaction SQ₁ SQ₂ (fun i ↦ a (e (.inr i))) (fun i ↦ b (e (.inr i)))
        (fun i ↦ P (e (.inr i)))

/-- Equivalence characterization for `Society.IsHandleTransaction`. -/
@[simp] theorem isHandleTransaction_iff {S : G.Society} {n : ℕ} {A B : Set V}
    {a b : Fin (n + n) → V} {P : ∀ i, G.Walk (a i) (b i)} :
    S.IsHandleTransaction A B a b P ↔
      0 < n ∧ S.IsTransactionOf A B a b P ∧
        ∃ (e : Fin n ⊕ Fin n ≃ Fin (n + n)) (SR₁ SQ₁ SR₂ SQ₂ : Set V),
          SR₁.Nonempty ∧ SQ₁.Nonempty ∧ SR₂.Nonempty ∧ SQ₂.Nonempty ∧
          S.order.IsFourPart SR₁ SQ₁ SR₂ SQ₂ ∧
          S.IsPlanarTransaction SR₁ SR₂ (fun i ↦ a (e (.inl i))) (fun i ↦ b (e (.inl i)))
            (fun i ↦ P (e (.inl i))) ∧
          S.IsPlanarTransaction SQ₁ SQ₂ (fun i ↦ a (e (.inr i))) (fun i ↦ b (e (.inr i)))
            (fun i ↦ P (e (.inr i))) := Iff.rfl

/-- A transaction `P` in `S` is *exposed* relative to a rendition `ρ` if every path in `P` uses
at least one edge of some vortex cell of `ρ`. -/
@[expose] def IsExposedTransaction (S : G.Society) {Surf : Type*} [TopologicalSpace Surf]
    (ρ : G.SigmaRendition Surf) {k : ℕ} (A B : Set V) (a b : Fin k → V)
    (P : ∀ i, G.Walk (a i) (b i)) : Prop :=
  S.IsTransactionOf A B a b P ∧
    ∀ i : Fin k, ∃ c ∈ ρ.vortices, ∃ e ∈ (P i).edges, e ∈ (ρ.cellGraph c).edgeSet

/-- Equivalence characterization for `Society.IsExposedTransaction`. -/
@[simp] theorem isExposedTransaction_iff {S : G.Society} {Surf : Type*} [TopologicalSpace Surf]
    {ρ : G.SigmaRendition Surf} {k : ℕ} {A B : Set V} {a b : Fin k → V}
    {P : ∀ i, G.Walk (a i) (b i)} :
    S.IsExposedTransaction ρ A B a b P ↔
      S.IsTransactionOf A B a b P ∧
        ∀ i : Fin k, ∃ c ∈ ρ.vortices, ∃ e ∈ (P i).edges, e ∈ (ρ.cellGraph c).edgeSet := Iff.rfl

/-- A transaction `P` in `S` is *unexposed* relative to a rendition `ρ` if no path in `P` uses
any edge of any vortex cell of `ρ`. -/
@[expose] def IsUnexposedTransaction (S : G.Society) {Surf : Type*} [TopologicalSpace Surf]
    (ρ : G.SigmaRendition Surf) {k : ℕ} (A B : Set V) (a b : Fin k → V)
    (P : ∀ i, G.Walk (a i) (b i)) : Prop :=
  S.IsTransactionOf A B a b P ∧
    ∀ i : Fin k, ∀ c ∈ ρ.vortices, ∀ e ∈ (P i).edges, e ∉ (ρ.cellGraph c).edgeSet

/-- Equivalence characterization for `Society.IsUnexposedTransaction`. -/
@[simp] theorem isUnexposedTransaction_iff {S : G.Society} {Surf : Type*} [TopologicalSpace Surf]
    {ρ : G.SigmaRendition Surf} {k : ℕ} {A B : Set V} {a b : Fin k → V}
    {P : ∀ i, G.Walk (a i) (b i)} :
    S.IsUnexposedTransaction ρ A B a b P ↔
      S.IsTransactionOf A B a b P ∧
        ∀ i : Fin k, ∀ c ∈ ρ.vortices, ∀ e ∈ (P i).edges, e ∉ (ρ.cellGraph c).edgeSet := Iff.rfl

/-- The *depth* of a finite society `S` is the maximum order of a transaction in `S`. -/
@[expose] noncomputable def depth [Finite V] (S : G.Society) : ℕ :=
  let _ := ‹Finite V›
  sSup {k : ℕ | S.HasTransaction k}

/-- Unfolding lemma for `Society.depth`. -/
theorem depth_def [Finite V] (S : G.Society) :
    S.depth = sSup {k : ℕ | S.HasTransaction k} := rfl

/-- On a finite vertex type, the set of transaction orders of `S` is bounded above. -/
theorem bddAbove_hasTransaction [Finite V] (S : G.Society) :
    BddAbove {k : ℕ | S.HasTransaction k} := by
  refine ⟨Nat.card V, fun k hk ↦ ?_⟩
  rcases hk with ⟨A, B, _, _, _, hlink⟩
  have hle := hlink.card_le_inter_ncard (G.isXYSeparation_univ_left A B) (Set.toFinite _)
  exact (hle.trans (Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _))).trans_eq
    (Set.ncard_univ V)

/-- Every finite society attains a transaction of order `S.depth`. -/
theorem hasTransaction_depth [Finite V] (S : G.Society) : S.HasTransaction S.depth :=
  Nat.sSup_mem ⟨0, HasTransaction.zero S⟩ S.bddAbove_hasTransaction

/-- Any transaction of order `k` witnesses `k ≤ S.depth`. -/
theorem le_depth [Finite V] {S : G.Society} {k : ℕ} (h : S.HasTransaction k) : k ≤ S.depth :=
  le_csSup S.bddAbove_hasTransaction h

/-- Upper bound criterion for `Society.depth`. -/
theorem depth_le [Finite V] {S : G.Society} {n : ℕ}
    (h : ∀ k, S.HasTransaction k → k ≤ n) : S.depth ≤ n :=
  csSup_le ⟨0, HasTransaction.zero S⟩ h

/-- Characterization of `k ≤ S.depth` via `HasTransaction`. -/
@[simp, grind =] theorem le_depth_iff [Finite V] (S : G.Society) (k : ℕ) :
    k ≤ S.depth ↔ S.HasTransaction k :=
  ⟨fun hk ↦ S.hasTransaction_depth.mono hk, fun h ↦ S.le_depth h⟩

end Society

end Society

/-! ### Part C: Society Renditions and Cylindrical Renditions -/

section Renditions

variable {V : Type*} {G : SimpleGraph V}

/-- A *society rendition* of `(G, Ω)` in a topological space `Surf` with a boundary circle
`boundary`: a `SigmaRendition` of `G` whose boundary nodes map bijectively onto $V(\Omega)$ in
cyclic order along `boundary`. -/
structure SocietyRendition (S : G.Society) (Surf : Type*) [TopologicalSpace Surf] where
  /-- The underlying `SigmaRendition` of `G`. -/
  rendition : G.SigmaRendition Surf
  /-- The distinguished boundary circle $B \subseteq \mathrm{Surf}$. -/
  boundary : Set Surf
  /-- A homeomorphism identifying the boundary circle with `Circle`. -/
  boundaryHomeo : Circle ≃ₜ boundary
  /-- The painting nodes on the boundary map onto $V(\Omega)$. -/
  boundary_node_image :
    rendition.nodeMap '' {x : rendition.painting.N | x.1 ∈ boundary} = S.order.vertexSet
  /-- The boundary points of $V(\Omega)$ lie in cyclic order (or reverse cyclic order) along
  `boundary` via `boundaryHomeo`. -/
  boundary_cyclic_order :
    ∃ (ori : Bool) (θ : Fin S.order.len → ℝ),
      StrictMono θ ∧ (∀ i, 0 ≤ θ i ∧ θ i < 1) ∧
      ∀ i : Fin S.order.len, ∃ x : rendition.painting.N,
        x.1 ∈ boundary ∧
        rendition.nodeMap x = S.order.vertex i ∧
        x.1 = (boundaryHomeo (Circle.exp
          ((if ori then 1 else -1) * (2 * Real.pi * θ i)))).1

/-- A *cylindrical rendition* of a society `S` around a unique vortex cell `vortexCell` in the
closed unit disk `Surface.unitClosedDisk`. -/
structure CylindricalRendition (S : G.Society) where
  /-- The underlying society rendition in `Surface.unitClosedDisk`. -/
  toSocietyRendition : SocietyRendition S Surface.unitClosedDisk
  /-- The boundary of the rendition is the unit circle boundary of `unitClosedDisk`. -/
  boundary_eq :
    toSocietyRendition.boundary =
      {x : Surface.unitClosedDisk | x.1 ∈ Surface.unitCircleBoundary}
  /-- The unique vortex cell of the cylindrical rendition. -/
  vortexCell : Set Surface.unitClosedDisk
  /-- `vortexCell` is the unique vortex cell of the rendition. -/
  vortices_eq : toSocietyRendition.rendition.vortices = {vortexCell}

/-- Every cylindrical rendition has breadth `1`. -/
theorem CylindricalRendition.breadth_eq_one {S : G.Society} (ρ : CylindricalRendition S) :
    ρ.toSocietyRendition.rendition.breadth = 1 := by
  rw [SigmaRendition.breadth_def, Surface.Painting.breadth_def, ← SigmaRendition.vortices_def,
    ρ.vortices_eq, Set.ncard_singleton]

end Renditions

/-! ### Part G: Concrete Cyclic Order and $K_4$ Witnesses -/

section Witnesses

/-- The canonical cyclic ordering `(0, 1, ..., n - 1)` on `Fin n`. -/
@[expose] def finCyclicOrder (n : ℕ) : CyclicOrder (Fin n) where
  len := n
  vertex := Function.Embedding.refl (Fin n)

/-- Length of `SimpleGraph.finCyclicOrder`. -/
@[simp] theorem finCyclicOrder_len (n : ℕ) : (finCyclicOrder n).len = n := rfl

/-- Vertex map of `SimpleGraph.finCyclicOrder`. -/
theorem finCyclicOrder_vertex (n : ℕ) (i : Fin n) : (finCyclicOrder n).vertex i = i := rfl

/-- The vertex set of `finCyclicOrder n` is `Set.univ`. -/
@[simp] theorem finCyclicOrder_vertexSet (n : ℕ) : (finCyclicOrder n).vertexSet = Set.univ := by
  ext i; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨i, rfl⟩⟩

/-- The society on $K_4$ with cyclic order `(0, 1, 2, 3)`. -/
@[expose] def completeGraph4Society : (completeGraph (Fin 4)).Society where
  order := finCyclicOrder 4

/-- Unfolding lemma for `SimpleGraph.completeGraph4Society`. -/
theorem completeGraph4Society_def :
    completeGraph4Society = ({ order := finCyclicOrder 4 } : (completeGraph (Fin 4)).Society) := rfl

/-- Positive witness: $K_4$ with cyclic order `(0, 1, 2, 3)` has a cross. -/
theorem completeGraph4Society_hasCross : completeGraph4Society.HasCross := by
  let P₁ : (completeGraph (Fin 4)).Walk (0 : Fin 4) 2 := Walk.cons (by decide) .nil
  let P₂ : (completeGraph (Fin 4)).Walk (1 : Fin 4) 3 := Walk.cons (by decide) .nil
  refine ⟨(0 : Fin 4), (1 : Fin 4), (2 : Fin 4), (3 : Fin 4), P₁, P₂,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [completeGraph4Society, finCyclicOrder, CyclicOrder.cdist]
  · exact Walk.IsPath.cons .nil (by decide)
  · exact Walk.IsPath.cons .nil (by decide)
  · intro x hx hy
    change x ∈ P₁.support at hx; change x ∈ P₂.support at hy
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with h | h <;> exact absurd h (by decide)
  · intro v hv _
    change v ∈ P₁.support at hv
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hv
    change v = 0 ∨ v = 2
    exact hv
  · intro v hv _
    change v ∈ P₂.support at hv
    rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hv
    change v = 1 ∨ v = 3
    exact hv

/-- Positive transaction witness: $K_4$ with cyclic order `(0, 1, 2, 3)` has a transaction of
order `2` between `{0, 1}` and `{2, 3}`. -/
theorem completeGraph4Society_hasTransaction_two :
    completeGraph4Society.HasTransaction 2 := by
  let A : Set (Fin 4) := (finCyclicOrder 4).segment (0 : Fin 4) (1 : Fin 4)
  let B : Set (Fin 4) := (finCyclicOrder 4).segment (2 : Fin 4) (3 : Fin 4)
  refine ⟨A, B, (finCyclicOrder 4).isSegment_segment (0 : Fin 4) (1 : Fin 4),
    (finCyclicOrder 4).isSegment_segment (2 : Fin 4) (3 : Fin 4), ?_, ?_⟩
  · rw [Set.disjoint_left]; intro x hxA hxB; dsimp only [A, B] at hxA hxB
    fin_cases x <;> simp_all [CyclicOrder.cdist, finCyclicOrder]
  · have h02 : (completeGraph (Fin 4)).Adj 0 2 := by decide
    have h13 : (completeGraph (Fin 4)).Adj 1 3 := by decide
    let a : Fin 2 → Fin 4 := ![0, 1]
    let b : Fin 2 → Fin 4 := ![2, 3]
    let P : ∀ i : Fin 2, (completeGraph (Fin 4)).Walk (a i) (b i)
      | 0 => Walk.cons h02 .nil | 1 => Walk.cons h13 .nil
    refine ⟨a, b, P, ?_, ?_, ?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [A, a, CyclicOrder.cdist, finCyclicOrder]
    · intro i; fin_cases i <;> simp [B, b, CyclicOrder.cdist, finCyclicOrder]
    · intro i; fin_cases i <;> exact Walk.IsPath.cons .nil (by decide)
    · intro i v hv hva hvb
      fin_cases i
      · change v ∈ (Walk.cons h02 .nil).support at hv
        rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hv
        rcases hv with rfl | rfl <;> contradiction
      · change v ∈ (Walk.cons h13 .nil).support at hv
        rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hv
        rcases hv with rfl | rfl <;> contradiction
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · intro x hx hy
        change x ∈ (Walk.cons h02 .nil).support at hx
        change x ∈ (Walk.cons h13 .nil).support at hy
        rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with h | h <;> exact absurd h (by decide)
      · intro x hx hy
        change x ∈ (Walk.cons h13 .nil).support at hx
        change x ∈ (Walk.cons h02 .nil).support at hy
        rw [Walk.support_cons, Walk.support_nil, List.mem_cons, List.mem_singleton] at hx hy
        rcases hx with rfl | rfl <;> rcases hy with h | h <;> exact absurd h (by decide)
      · exact absurd rfl hij

/-- Exact society depth of $K_4$ with cyclic order `(0, 1, 2, 3)`: `depth = 2`. -/
theorem completeGraph4Society_depth : completeGraph4Society.depth = 2 := by
  refine le_antisymm (completeGraph4Society.depth_le fun k hk ↦ ?_)
    (completeGraph4Society.le_depth completeGraph4Society_hasTransaction_two)
  rcases hk with ⟨A, B, _, _, hdisj, hlink⟩
  have hleA := hlink.card_le_inter_ncard
    ((completeGraph (Fin 4)).isXYSeparation_univ_right A B) (Set.toFinite _)
  have hleB := hlink.card_le_inter_ncard
    ((completeGraph (Fin 4)).isXYSeparation_univ_left A B) (Set.toFinite _)
  rw [Set.inter_univ] at hleA; rw [Set.univ_inter] at hleB
  have hsum : A.ncard + B.ncard = (A ∪ B).ncard :=
    (Set.ncard_union_eq hdisj (Set.toFinite A) (Set.toFinite B)).symm
  have huniv : (A ∪ B).ncard ≤ 4 := by
    calc (A ∪ B).ncard ≤ (Set.univ : Set (Fin 4)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = 4 := by simp
  omega

end Witnesses

end SimpleGraph
