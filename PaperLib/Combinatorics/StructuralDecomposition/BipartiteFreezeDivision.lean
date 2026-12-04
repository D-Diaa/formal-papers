module

public import PaperLib.Combinatorics.SimpleGraph.BipartiteQuasiChain
public import PaperLib.Combinatorics.StructuralDecomposition.ConvexTwinWidth
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases

/-!
# Top-Down Freeze Divisions of Ordered Bipartite Graphs

This module develops bipartite uncontraction sequences and the top-down `k`-freeze division for
ordered bipartite graphs of bounded convex twin-width: reversing a convex bipartite contraction
sequence of width at most `d` gives a hierarchical refinement tree of convex divisions, and running
a single top-down freeze pass from any threshold step `t₀` where both sides have more than `2 * d`
parts produces a convex division `(DX, DY)` whose part pairs all have quasi-chain number at most
`k - 1`, satisfying the synchronization, polarity dichotomy, and freeze-snapshot properties.

## Main definitions

* `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsZeroPure`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsOnePure`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsPureCol`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsPureBip`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.IsMixedBip`: purity and mixedness predicates for
  bipartite vertex subset pairs.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.BipartiteUncontractionSeq`: top-down refinement
  sequence of convex bipartite divisions obtained by reversing a convex contraction sequence.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.FreezeDivision`: output record of the top-down
  `k`-freeze procedure, carrying the convex division `(DX, DY)` together with birth time, parent
  polarity, and freeze time for every part.

## Main results

* `PaperLib.SimpleGraph.ColoredBipartiteGraph.card_mixedY_le_of_divisionWidth_le`,
  `PaperLib.SimpleGraph.ColoredBipartiteGraph.card_mixedX_le_of_divisionWidth_le`: mixed-neighbor
  degree bounds in a division of width at most `d`.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.BipartiteUncontractionSeq.of_hasConvexTwinWidthLe`:
  reversing a convex twin-width contraction sequence into a `BipartiteUncontractionSeq`.
* `PaperLib.SimpleGraph.ColoredBipartiteGraph.exists_freezeDivision`: existence of a top-down
  `k`-freeze division satisfying pairwise `qch ≤ k - 1`, polarity dichotomy, and freeze bounds.

## References

* J. Gajarský, M. Pilipczuk, and S. Toruńczyk, "Stable Graphs of Bounded Twin-Width",
  in *Proc. 37th Annual ACM/IEEE Symposium on Logic in Computer Science (LICS 2022)*, Article 29,
  `doi:10.1145/3531130.3533345`.
-/

public section

namespace PaperLib.SimpleGraph

open Finset

namespace ColoredBipartiteGraph

/-! ### 1. Purity, Mixedness, and Division Width -/

section Purity

variable {X Y : Type*}

/-- `(A, B)` is `0`-pure (edgeless) in `G` if no `x ∈ A` is adjacent to any `y ∈ B`. -/
@[expose]
def IsZeroPure (G : ColoredBipartiteGraph X Y) (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, ¬G.Adj x y

/-- `(A, B)` is `1`-pure (complete) in `G` if every `x ∈ A` is adjacent to every `y ∈ B`. -/
@[expose]
def IsOnePure (G : ColoredBipartiteGraph X Y) (A : Set X) (B : Set Y) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, G.Adj x y

/-- Polarity-indexed purity: `IsPureCol G true A B` is `1`-purity and `IsPureCol G false A B` is
`0`-purity. -/
@[expose]
def IsPureCol (G : ColoredBipartiteGraph X Y) (c : Bool) (A : Set X) (B : Set Y) : Prop :=
  if c then G.IsOnePure A B else G.IsZeroPure A B

/-- `(A, B)` is pure (homogeneous) in `G` if it is either `0`-pure or `1`-pure. -/
@[expose]
def IsPureBip (G : ColoredBipartiteGraph X Y) (A : Set X) (B : Set Y) : Prop :=
  G.IsZeroPure A B ∨ G.IsOnePure A B

/-- `(A, B)` is mixed in `G` if it contains both an edge and a non-edge. -/
@[expose]
def IsMixedBip (G : ColoredBipartiteGraph X Y) (A : Set X) (B : Set Y) : Prop :=
  (∃ x ∈ A, ∃ y ∈ B, G.Adj x y) ∧ (∃ x ∈ A, ∃ y ∈ B, ¬G.Adj x y)

@[simp]
theorem isPureCol_true (G : ColoredBipartiteGraph X Y) (A : Set X) (B : Set Y) :
    G.IsPureCol true A B ↔ G.IsOnePure A B :=
  Iff.rfl

@[simp]
theorem isPureCol_false (G : ColoredBipartiteGraph X Y) (A : Set X) (B : Set Y) :
    G.IsPureCol false A B ↔ G.IsZeroPure A B :=
  Iff.rfl

@[simp]
theorem isZeroPure_empty_left (G : ColoredBipartiteGraph X Y) (B : Set Y) :
    G.IsZeroPure ∅ B :=
  fun _ h ↦ h.elim

@[simp]
theorem isOnePure_empty_left (G : ColoredBipartiteGraph X Y) (B : Set Y) :
    G.IsOnePure ∅ B :=
  fun _ h ↦ h.elim

@[simp]
theorem not_isMixedBip_empty_left (G : ColoredBipartiteGraph X Y) (B : Set Y) :
    ¬G.IsMixedBip ∅ B :=
  fun ⟨⟨_, hx, _⟩, _⟩ ↦ hx.elim

theorem isMixedBip_iff_not_isPureBip {G : ColoredBipartiteGraph X Y} {A : Set X} {B : Set Y} :
    G.IsMixedBip A B ↔ ¬G.IsPureBip A B := by
  simp only [IsMixedBip, IsPureBip, IsZeroPure, IsOnePure]
  constructor
  · rintro ⟨⟨x₁, hx₁, y₁, hy₁, h1⟩, ⟨x₂, hx₂, y₂, hy₂, h2⟩⟩ (hz | ho)
    · exact hz x₁ hx₁ y₁ hy₁ h1
    · exact h2 (ho x₂ hx₂ y₂ hy₂)
  · intro hnot
    push Not at hnot
    exact hnot

theorem IsPureCol.mono {G : ColoredBipartiteGraph X Y} {c : Bool} {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
    (h : G.IsPureCol c A₂ B₂) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : G.IsPureCol c A₁ B₁ := by
  cases c
  · exact fun x hx y hy ↦ h x (hA hx) y (hB hy)
  · exact fun x hx y hy ↦ h x (hA hx) y (hB hy)

theorem IsMixedBip.mono {G : ColoredBipartiteGraph X Y} {A₁ A₂ : Set X} {B₁ B₂ : Set Y}
    (h : G.IsMixedBip A₁ B₁) (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : G.IsMixedBip A₂ B₂ :=
  ⟨let ⟨x, hx, y, hy, h1⟩ := h.1; ⟨x, hA hx, y, hB hy, h1⟩,
   let ⟨x, hx, y, hy, h2⟩ := h.2; ⟨x, hA hx, y, hB hy, h2⟩⟩

theorem isPureCol_not_not_of_nonempty {G : ColoredBipartiteGraph X Y} {c : Bool}
    {A : Set X} {B : Set Y} (hA : A.Nonempty) (hB : B.Nonempty)
    (h : G.IsPureCol c A B) : ¬G.IsPureCol (!c) A B := by
  obtain ⟨x, hx⟩ := hA
  obtain ⟨y, hy⟩ := hB
  cases c with
  | false => exact fun ho ↦ h x hx y hy (ho x hx y hy)
  | true => exact fun hz ↦ hz x hx y hy (h x hx y hy)

theorem isMixedBip_iff_isMixedPair_image [DecidableEq X] [DecidableEq Y]
    (G : ColoredBipartiteGraph X Y) (A : Finset X) (B : Finset Y) :
    G.IsMixedBip (A : Set X) (B : Set Y) ↔
      G.toSimpleGraph.IsMixedPair
        ((A.image Sum.inl : Finset (X ⊕ Y)) : Set (X ⊕ Y))
        ((B.image Sum.inr : Finset (X ⊕ Y)) : Set (X ⊕ Y)) := by
  constructor
  · rintro ⟨⟨x₁, hx₁, y₁, hy₁, h1⟩, ⟨x₂, hx₂, y₂, hy₂, h2⟩⟩
    exact ⟨⟨Sum.inl x₁, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx₁),
        Sum.inr y₁, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy₁), h1⟩,
      ⟨Sum.inl x₂, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hx₂),
        Sum.inr y₂, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hy₂), h2⟩⟩
  · rintro ⟨⟨u₁, hu₁, v₁, hv₁, h1⟩, ⟨u₂, hu₂, v₂, hv₂, h2⟩⟩
    obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu₁)
    obtain ⟨y₁, hy₁, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv₁)
    obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hu₂)
    obtain ⟨y₂, hy₂, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hv₂)
    exact ⟨⟨x₁, hx₁, y₁, hy₁, h1⟩, ⟨x₂, hx₂, y₂, hy₂, h2⟩⟩

/-- In a division `D` of width at most `d`, every part `A ∈ D.1` has at most `d` mixed neighbors
`B ∈ D.2`. -/
theorem card_mixedY_le_of_divisionWidth_le [DecidableEq X] [DecidableEq Y]
    {G : ColoredBipartiteGraph X Y} {D : Finset (Finset X) × Finset (Finset Y)} {d : ℕ}
    (hw : G.divisionWidth D ≤ d) {A : Finset X} (hA : A ∈ D.1) (hAne : A.Nonempty)
    [DecidablePred fun B : Finset Y ↦ G.IsMixedBip (A : Set X) (B : Set Y)] :
    (D.2.filter fun B : Finset Y ↦ G.IsMixedBip (A : Set X) (B : Set Y)).card ≤ d := by
  have hdeg : G.toSimpleGraph.partitionMixedDegree (liftDivision D) (A.image Sum.inl) ≤ d := by
    rw [divisionWidth_le_iff] at hw
    exact hw (A.image Sum.inl) (mem_liftDivision_iff.mpr (Or.inl ⟨A, hA, rfl⟩))
  have hle : (D.2.filter fun B : Finset Y ↦ G.IsMixedBip (A : Set X) (B : Set Y)).card ≤
      (G.toSimpleGraph.partitionMixedNeighbors (liftDivision D) (A.image Sum.inl)).card := by
    refine Finset.card_le_card_of_injOn (fun B : Finset Y ↦ B.image Sum.inr) ?_ ?_
    · intro B hB
      obtain ⟨hBD, hmix⟩ := Finset.mem_filter.mp hB
      rw [Finset.mem_coe, _root_.SimpleGraph.mem_partitionMixedNeighbors]
      refine ⟨mem_liftDivision_iff.mpr (Or.inr ⟨B, hBD, rfl⟩), ?_,
        (isMixedBip_iff_isMixedPair_image G A B).mp hmix⟩
      intro heq
      obtain ⟨x, hx⟩ := hAne
      obtain ⟨y, _, hxy⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem _ hx)
      cases hxy
    · intro B₁ _ B₂ _ heq
      ext y
      simpa [Sum.inr_injective.eq_iff] using Finset.ext_iff.mp heq (Sum.inr y)
  exact hle.trans hdeg

/-- Symmetric bound: in a division `D` of width at most `d`, every `B ∈ D.2` has at most `d` mixed
neighbors `A ∈ D.1`. -/
theorem card_mixedX_le_of_divisionWidth_le [DecidableEq X] [DecidableEq Y]
    {G : ColoredBipartiteGraph X Y} {D : Finset (Finset X) × Finset (Finset Y)} {d : ℕ}
    (hw : G.divisionWidth D ≤ d) {B : Finset Y} (hB : B ∈ D.2) (hBne : B.Nonempty)
    [DecidablePred fun A : Finset X ↦ G.IsMixedBip (A : Set X) (B : Set Y)] :
    (D.1.filter fun A : Finset X ↦ G.IsMixedBip (A : Set X) (B : Set Y)).card ≤ d := by
  have hdeg : G.toSimpleGraph.partitionMixedDegree (liftDivision D) (B.image Sum.inr) ≤ d := by
    rw [divisionWidth_le_iff] at hw
    exact hw (B.image Sum.inr) (mem_liftDivision_iff.mpr (Or.inr ⟨B, hB, rfl⟩))
  have hle : (D.1.filter fun A : Finset X ↦ G.IsMixedBip (A : Set X) (B : Set Y)).card ≤
      (G.toSimpleGraph.partitionMixedNeighbors (liftDivision D) (B.image Sum.inr)).card := by
    refine Finset.card_le_card_of_injOn (fun A : Finset X ↦ A.image Sum.inl) ?_ ?_
    · intro A hA
      obtain ⟨hAD, hmix⟩ := Finset.mem_filter.mp hA
      rw [Finset.mem_coe, _root_.SimpleGraph.mem_partitionMixedNeighbors]
      refine ⟨mem_liftDivision_iff.mpr (Or.inl ⟨A, hAD, rfl⟩), ?_,
        ((isMixedBip_iff_isMixedPair_image G A B).mp hmix).symm⟩
      intro heq
      obtain ⟨y, hy⟩ := hBne
      obtain ⟨x, _, hxy⟩ := Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem _ hy)
      cases hxy
    · intro A₁ _ A₂ _ heq
      ext x
      simpa [Sum.inl_injective.eq_iff] using Finset.ext_iff.mp heq (Sum.inl x)
  exact hle.trans hdeg

end Purity

/-! ### 3. Bipartite Uncontraction Sequences and Hierarchical Refinement -/

/-- A top-down uncontraction sequence of convex bipartite divisions of `G` of width at most `d`,
starting from a trivial division (`|PX| ≤ 1, |PY| ≤ 1`) and refining by single splits to the
singleton division. -/
structure BipartiteUncontractionSeq {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Preorder X] [Preorder Y]
    (G : ColoredBipartiteGraph X Y) (d : ℕ) where
  /-- Number of uncontraction (split) steps. -/
  len : ℕ
  /-- The convex bipartite division at each step `t : Fin (len + 1)`. -/
  div : Fin (len + 1) → Finset (Finset X) × Finset (Finset Y)
  /-- Every division along the sequence is a convex division. -/
  convex : ∀ t : Fin (len + 1), IsConvexDivision (div t)
  /-- Every division along the sequence has width at most `d`. -/
  width_le : ∀ t : Fin (len + 1), G.divisionWidth (div t) ≤ d
  /-- The initial division has at most one part on each side. -/
  start_le_one : (div 0).1.card ≤ 1 ∧ (div 0).2.card ≤ 1
  /-- The final division is the singleton division. -/
  end_singletons : div (Fin.last len) =
    (Finset.univ.image (fun x : X ↦ ({x} : Finset X)),
      Finset.univ.image (fun y : Y ↦ ({y} : Finset Y)))
  /-- Each forward step reverses a single bipartite contraction step. -/
  step : ∀ t : Fin len, IsBipartiteContractionStep (div t.succ) (div t.castSucc)

namespace BipartiteUncontractionSeq

section Basic

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [Preorder X] [Preorder Y] {G : ColoredBipartiteGraph X Y} {d : ℕ}

omit [Fintype X] [Fintype Y] [Preorder X] [Preorder Y] in
private lemma isBipartiteContractionChain_getElem
    {seq : List (Finset (Finset X) × Finset (Finset Y))}
    (hchain : IsBipartiteContractionChain seq) :
    ∀ (i : ℕ) (hi : i + 1 < seq.length),
      IsBipartiteContractionStep seq[i] seq[i + 1] := by
  induction seq with
  | nil => intro i hi; simp at hi
  | cons D rest ih =>
    cases rest with
    | nil => intro i hi; simp at hi
    | cons D' rest' =>
      intro i hi
      cases i with
      | zero => exact hchain.1
      | succ i => exact ih hchain.2 i (by simpa using hi)

/-- Reverse a convex twin-width contraction sequence into a `BipartiteUncontractionSeq`. -/
theorem of_hasConvexTwinWidthLe (h : G.HasConvexTwinWidthLe d) :
    Nonempty (BipartiteUncontractionSeq G d) := by
  obtain ⟨seq, ⟨h0, hhead, hdiv, hchain, hlast⟩, hw⟩ := h
  rw [convexSeqWidth_le_iff] at hw
  have hpos : 0 < seq.length := List.length_pos_of_ne_nil h0
  let m : ℕ := seq.length - 1
  have hm : m + 1 = seq.length := by omega
  let div (t : Fin (m + 1)) : Finset (Finset X) × Finset (Finset Y) :=
    seq[m - t.1]'(by omega)
  refine ⟨⟨m, div, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t; exact hdiv _ (List.getElem_mem _)
  · intro t; exact hw _ (List.getElem_mem _)
  · have hmem : div 0 ∈ seq.getLast? := by
      dsimp only [div]
      rw [List.getLast?_eq_getElem?, Option.mem_def, List.getElem?_eq_getElem (by omega)]
      congr 2
    exact hlast _ hmem
  · dsimp only [div, Fin.last]
    have h0eq : m - m = 0 := Nat.sub_self m
    have hhead' : seq[0]'hpos = seq.head h0 := (List.head_eq_getElem_zero h0).symm
    simpa [h0eq, hhead'] using hhead
  · intro t
    have hidx : (m - t.succ.1) + 1 = m - t.castSucc.1 := by
      simp only [Fin.val_succ, Fin.val_castSucc]; have := t.2; omega
    have hlt : (m - t.succ.1) + 1 < seq.length := by omega
    have hst := isBipartiteContractionChain_getElem hchain (m - t.succ.1) hlt
    dsimp only [div]
    convert hst using 2
    exact hidx.symm

/-- Swap the left and right sides of a `BipartiteUncontractionSeq`. -/
@[expose]
def swap (S : BipartiteUncontractionSeq G d) : BipartiteUncontractionSeq G.swap d where
  len := S.len
  div t := ((S.div t).2, (S.div t).1)
  convex t := ⟨(S.convex t).2.1, (S.convex t).1, (S.convex t).2.2.2, (S.convex t).2.2.1⟩
  width_le t := by
    let e : (X ⊕ Y) ≃ (Y ⊕ X) := Equiv.sumComm X Y
    let hIso : G.toSimpleGraph ≃g G.swap.toSimpleGraph :=
      { toEquiv := e
        map_rel_iff' := by rintro (x | y) (x' | y') <;> rfl }
    have hlift : liftDivision ((S.div t).2, (S.div t).1) =
        (liftDivision (S.div t)).image (fun Z ↦ Z.image e) := by
      ext W
      simp only [mem_liftDivision_iff, Finset.mem_image]
      constructor
      · rintro (⟨B, hB, rfl⟩ | ⟨A, hA, rfl⟩)
        · refine ⟨B.image Sum.inr, Or.inr ⟨B, hB, rfl⟩, ?_⟩
          ext u; simp [e]
        · refine ⟨A.image Sum.inl, Or.inl ⟨A, hA, rfl⟩, ?_⟩
          ext u; simp [e]
      · rintro ⟨Z, ⟨A, hA, rfl⟩ | ⟨B, hB, rfl⟩, rfl⟩
        · exact Or.inr ⟨A, hA, by ext u; simp [e]⟩
        · exact Or.inl ⟨B, hB, by ext u; simp [e]⟩
    rw [divisionWidth_le_iff]
    intro W hW
    rw [hlift] at hW
    obtain ⟨Z, hZ, rfl⟩ := Finset.mem_image.mp hW
    have hZdeg : G.toSimpleGraph.partitionMixedDegree (liftDivision (S.div t)) Z ≤ d := by
      have hw := S.width_le t
      rw [divisionWidth_le_iff] at hw
      exact hw Z hZ
    have hle : (G.swap.toSimpleGraph.partitionMixedNeighbors
        (liftDivision ((S.div t).2, (S.div t).1)) (Z.image e)).card ≤
        (G.toSimpleGraph.partitionMixedNeighbors (liftDivision (S.div t)) Z).card := by
      refine Finset.card_le_card_of_injOn (fun U ↦ U.image e.symm) ?_ ?_
      · intro U hU
        rw [Finset.mem_coe, _root_.SimpleGraph.mem_partitionMixedNeighbors] at hU ⊢
        rw [hlift] at hU
        obtain ⟨hUimg, hne, hmix⟩ := hU
        obtain ⟨U₀, hU₀, rfl⟩ := Finset.mem_image.mp hUimg
        have himg_symm : (U₀.image e).image e.symm = U₀ := by
          rw [Finset.image_image]
          simp
        dsimp only
        rw [himg_symm]
        refine ⟨hU₀, fun heq ↦ hne (heq ▸ rfl), ?_⟩
        rw [hIso.isMixedPair_iff]
        simpa [Finset.coe_image, hIso] using hmix
      · intro U₁ _ U₂ _ heq
        ext w
        simpa [e.symm.injective.eq_iff] using Finset.ext_iff.mp heq (e.symm w)
    exact hle.trans hZdeg
  start_le_one := ⟨S.start_le_one.2, S.start_le_one.1⟩
  end_singletons := by
    have := S.end_singletons
    exact Prod.ext (congrArg Prod.snd this) (congrArg Prod.fst this)
  step t := by
    rcases S.step t with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr ⟨h2, h1⟩
    · exact Or.inl ⟨h2, h1⟩

/-- Every single-step refinement maps each part of `(div t.succ).1` inside a part of
`(div t.castSucc).1`. -/
lemma step_subset_left (S : BipartiteUncontractionSeq G d) (t : Fin S.len)
    {A : Finset X} (hA : A ∈ (S.div t.succ).1) :
    ∃ A' ∈ (S.div t.castSucc).1, A ⊆ A' := by
  rcases S.step t with ⟨⟨A₁, hA₁, A₂, hA₂, _, hmem⟩, _⟩ | ⟨hXeq, _⟩
  · by_cases h1 : A = A₁
    · subst h1; exact ⟨A ∪ A₂, (hmem _).mpr (Or.inl rfl), Finset.subset_union_left⟩
    · by_cases h2 : A = A₂
      · subst h2; exact ⟨A₁ ∪ A, (hmem _).mpr (Or.inl rfl), Finset.subset_union_right⟩
      · exact ⟨A, (hmem A).mpr (Or.inr ⟨hA, h1, h2⟩), Subset.rfl⟩
  · exact ⟨A, hXeq ▸ hA, Subset.rfl⟩

/-- Symmetric single-step containment on the `Y` side. -/
lemma step_subset_right (S : BipartiteUncontractionSeq G d) (t : Fin S.len)
    {B : Finset Y} (hB : B ∈ (S.div t.succ).2) :
    ∃ B' ∈ (S.div t.castSucc).2, B ⊆ B' :=
  S.swap.step_subset_left t hB

/-- Multi-step refinement containment on the `X` side: for `s ≤ t`, every part of `(div t).1` is a
subset of a unique part of `(div s).1`. -/
theorem exists_unique_superset_left (S : BipartiteUncontractionSeq G d)
    {s t : Fin (S.len + 1)} (hst : s ≤ t) {A : Finset X} (hA : A ∈ (S.div t).1) :
    ∃! A' ∈ (S.div s).1, A ⊆ A' := by
  have hex : ∀ (k : ℕ) (hk : s.1 + k ≤ S.len) (A : Finset X),
      A ∈ (S.div ⟨s.1 + k, by omega⟩).1 → ∃ A' ∈ (S.div s).1, A ⊆ A' := by
    intro k
    induction k with
    | zero => intro _ A hA'; exact ⟨A, hA', Subset.rfl⟩
    | succ k ih =>
      intro hk A hA'
      let stepIdx : Fin S.len := ⟨s.1 + k, by omega⟩
      have hsucc : (⟨s.1 + (k + 1), by omega⟩ : Fin (S.len + 1)) = stepIdx.succ :=
        Fin.ext (by simp only [Fin.val_succ, stepIdx]; omega)
      rw [hsucc] at hA'
      obtain ⟨A₁, hA₁, hsub1⟩ := S.step_subset_left stepIdx hA'
      obtain ⟨A', hA', hsub2⟩ := ih (by omega) A₁ hA₁
      exact ⟨A', hA', hsub1.trans hsub2⟩
  have ht_eq : (⟨s.1 + (t.1 - s.1), by have := t.2; have := Fin.le_def.mp hst; omega⟩ :
      Fin (S.len + 1)) = t :=
    Fin.ext (by simp only; have := Fin.le_def.mp hst; omega)
  obtain ⟨A', hA', hsub⟩ := hex (t.1 - s.1) (by have := t.2; have := Fin.le_def.mp hst; omega) A
    (ht_eq.symm ▸ hA)
  refine ⟨A', ⟨hA', hsub⟩, fun A'' ⟨hA'', hsub''⟩ ↦ ?_⟩
  by_contra hne
  obtain ⟨x, hx⟩ := (S.convex t).1.1 A hA
  exact Finset.disjoint_left.mp ((S.convex s).1.2.1 hA'' hA' hne) (hsub'' hx) (hsub hx)

/-- Symmetric multi-step containment on the `Y` side. -/
theorem exists_unique_superset_right (S : BipartiteUncontractionSeq G d)
    {s t : Fin (S.len + 1)} (hst : s ≤ t) {B : Finset Y} (hB : B ∈ (S.div t).2) :
    ∃! B' ∈ (S.div s).2, B ⊆ B' :=
  S.swap.exists_unique_superset_left hst hB

/-- For `s ≤ t`, every vertex `x ∈ A'` (`A' ∈ (div s).1`) lies in a part `A ∈ (div t).1` with
`A ⊆ A'`. -/
theorem exists_subpart_mem_left (S : BipartiteUncontractionSeq G d)
    {s t : Fin (S.len + 1)} (hst : s ≤ t) {A' : Finset X} (hA' : A' ∈ (S.div s).1)
    {x : X} (hx : x ∈ A') :
    ∃ A ∈ (S.div t).1, A ⊆ A' ∧ x ∈ A := by
  obtain ⟨A, hA, hxA⟩ := Finset.mem_biUnion.mp ((S.convex t).1.2.2 ▸ Finset.mem_univ x)
  obtain ⟨A₁, ⟨hA₁, hsub⟩, _⟩ := S.exists_unique_superset_left hst hA
  have hEq : A₁ = A' := by
    by_contra hne
    exact Finset.disjoint_left.mp ((S.convex s).1.2.1 hA₁ hA' hne) (hsub hxA) hx
  exact ⟨A, hA, hEq ▸ hsub, hxA⟩

/-- Symmetric subpart existence on the `Y` side. -/
theorem exists_subpart_mem_right (S : BipartiteUncontractionSeq G d)
    {s t : Fin (S.len + 1)} (hst : s ≤ t) {B' : Finset Y} (hB' : B' ∈ (S.div s).2)
    {y : Y} (hy : y ∈ B') :
    ∃ B ∈ (S.div t).2, B ⊆ B' ∧ y ∈ B :=
  S.swap.exists_subpart_mem_left hst hB' hy

/-- At each uncontraction step `t`, `(div t.succ).1.card` either equals `(div t.castSucc).1.card`
or increases by `1`. -/
lemma step_card_left (S : BipartiteUncontractionSeq G d) (t : Fin S.len) :
    ((S.div t.succ).1.card = (S.div t.castSucc).1.card + 1 ∧
      (S.div t.succ).2 = (S.div t.castSucc).2) ∨
    ((S.div t.succ).1 = (S.div t.castSucc).1 ∧
      (S.div t.succ).2.card = (S.div t.castSucc).2.card + 1) := by
  rcases S.step t with ⟨hst, hYeq⟩ | ⟨hXeq, hst⟩
  · exact Or.inl ⟨((S.convex t.succ).1.of_isContractionStep hst).2.symm, hYeq.symm⟩
  · exact Or.inr ⟨hXeq.symm, ((S.convex t.succ).2.1.of_isContractionStep hst).2.symm⟩

/-- Monotonicity of left-division cardinality along `S`. -/
theorem card_left_mono (S : BipartiteUncontractionSeq G d) {s t : Fin (S.len + 1)} (hst : s ≤ t) :
    (S.div s).1.card ≤ (S.div t).1.card := by
  have hrec : ∀ (k : ℕ) (hk : s.1 + k ≤ S.len),
      (S.div s).1.card ≤ (S.div ⟨s.1 + k, by omega⟩).1.card := by
    intro k
    induction k with
    | zero => exact fun _ ↦ le_rfl
    | succ k ih =>
      intro hk
      let idx : Fin S.len := ⟨s.1 + k, by omega⟩
      have hsucc : (⟨s.1 + (k + 1), by omega⟩ : Fin (S.len + 1)) = idx.succ :=
        Fin.ext (by simp only [Fin.val_succ, idx]; omega)
      have hcast : (⟨s.1 + k, by omega⟩ : Fin (S.len + 1)) = idx.castSucc := Fin.ext rfl
      rw [hsucc]
      have h1 : (S.div s).1.card ≤ (S.div idx.castSucc).1.card := hcast ▸ ih (by omega)
      rcases S.step_card_left idx with ⟨hc, _⟩ | ⟨heq, _⟩
      · omega
      · rw [heq]; exact h1
  have ht_eq : (⟨s.1 + (t.1 - s.1), by have := t.2; have := Fin.le_def.mp hst; omega⟩ :
      Fin (S.len + 1)) = t :=
    Fin.ext (by simp only; have := Fin.le_def.mp hst; omega)
  exact ht_eq ▸ hrec (t.1 - s.1) (by have := t.2; have := Fin.le_def.mp hst; omega)

/-- Monotonicity of right-division cardinality along `S`. -/
theorem card_right_mono (S : BipartiteUncontractionSeq G d) {s t : Fin (S.len + 1)}
    (hst : s ≤ t) : (S.div s).2.card ≤ (S.div t).2.card :=
  S.swap.card_left_mono hst

/-- When both sides have strictly more than `2 * d` vertices, there exists a first threshold step
`t₀` at which both `(div t₀).1.card > 2 * d` and `(div t₀).2.card > 2 * d`, and at least one side
has cardinality exactly `2 * d + 1`. -/
theorem exists_threshold_step (S : BipartiteUncontractionSeq G d)
    (hX : 2 * d < Fintype.card X) (hY : 2 * d < Fintype.card Y) :
    ∃ t₀ : Fin (S.len + 1),
      2 * d < (S.div t₀).1.card ∧ 2 * d < (S.div t₀).2.card ∧
        ((S.div t₀).1.card = 2 * d + 1 ∨ (S.div t₀).2.card = 2 * d + 1) := by
  classical
  let good : Finset (Fin (S.len + 1)) :=
    Finset.univ.filter fun t ↦ 2 * d < (S.div t).1.card ∧ 2 * d < (S.div t).2.card
  have hlast_mem : Fin.last S.len ∈ good := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · rw [S.end_singletons]
      have hcard : (Finset.univ.image (fun x : X ↦ ({x} : Finset X))).card = Fintype.card X := by
        rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
      simpa [hcard] using hX
    · rw [S.end_singletons]
      have hcard : (Finset.univ.image (fun y : Y ↦ ({y} : Finset Y))).card = Fintype.card Y := by
        rw [Finset.card_image_of_injective _ Finset.singleton_injective, Finset.card_univ]
      simpa [hcard] using hY
  set t₀ := good.min' ⟨Fin.last S.len, hlast_mem⟩
  have ht₀_good : 2 * d < (S.div t₀).1.card ∧ 2 * d < (S.div t₀).2.card :=
    (Finset.mem_filter.mp (Finset.min'_mem good ⟨Fin.last S.len, hlast_mem⟩)).2
  refine ⟨t₀, ht₀_good.1, ht₀_good.2, ?_⟩
  by_cases h0 : t₀.1 = 0
  · have ht₀0 : t₀ = 0 := Fin.ext h0
    rw [ht₀0] at ht₀_good ⊢
    left
    have := S.start_le_one
    omega
  · let prev : Fin S.len := ⟨t₀.1 - 1, by have := t₀.2; omega⟩
    have hsucc : prev.succ = t₀ := Fin.ext (by simp only [Fin.val_succ, prev]; omega)
    have hprev_not : prev.castSucc ∉ good := fun hm ↦ by
      have hle := Finset.min'_le good prev.castSucc hm
      have hlt : prev.castSucc < t₀ := by simp only [Fin.lt_def, Fin.val_castSucc, prev]; omega
      exact not_le_of_gt hlt hle
    have hprev_bad : (S.div prev.castSucc).1.card ≤ 2 * d ∨
        (S.div prev.castSucc).2.card ≤ 2 * d := by
      simp only [good, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or,
        not_lt] at hprev_not
      exact hprev_not
    have hst := S.step_card_left prev
    rw [hsucc] at hst
    rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rcases hprev_bad with hbad | hbad
      · left; omega
      · rw [← h2] at hbad; omega
    · rcases hprev_bad with hbad | hbad
      · rw [← h1] at hbad; omega
      · right; omega

end Basic

end BipartiteUncontractionSeq

/-! ### 4. Top-Down `k`-Freeze Procedure and Invariants -/

section Freeze

variable {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
  [LinearOrder X] [LinearOrder Y]

/-- Output of the top-down `k`-freeze procedure starting at threshold step `t₀` of an
uncontraction sequence `S` of width at most `d`. -/
structure FreezeDivision {G : ColoredBipartiteGraph X Y} {d : ℕ}
    (S : BipartiteUncontractionSeq G d) (t₀ : Fin (S.len + 1)) (k : ℕ) where
  /-- Final left partition of the convex division. -/
  DX : Finset (Finset X)
  /-- Final right partition of the convex division. -/
  DY : Finset (Finset Y)
  /-- `(DX, DY)` is a convex division of `(X, Y)`. -/
  convex : IsConvexDivision (DX, DY)
  /-- Every pair `(A, B) ∈ DX × DY` induces a bipartite subgraph of quasi-chain number `≤ k - 1`. -/
  pair_qch_le : ∀ A ∈ DX, ∀ B ∈ DY,
    (G.induce (A : Set X) (B : Set Y)).quasiChainNumber ≤ k - 1
  /-- Birth time and parent polarity for each left part (`none` for top-level parts from `t₀`). -/
  birthX : Finset X → Option (Fin S.len × Bool)
  /-- Birth time and parent polarity for each right part (`none` for top-level parts from `t₀`). -/
  birthY : Finset Y → Option (Fin S.len × Bool)
  /-- Parent part that split to create a non-top left part. -/
  parentX : Finset X → Finset X
  /-- Parent part that split to create a non-top right part. -/
  parentY : Finset Y → Finset Y
  /-- Freeze snapshot step for each left part. -/
  freezeX : Finset X → Fin (S.len + 1)
  /-- Freeze snapshot step for each right part. -/
  freezeY : Finset Y → Fin (S.len + 1)
  /-- Every top-level left part comes from `(S.div t₀).1`. -/
  topX_mem : ∀ A ∈ DX, birthX A = none → A ∈ (S.div t₀).1
  /-- Every top-level right part comes from `(S.div t₀).2`. -/
  topY_mem : ∀ B ∈ DY, birthY B = none → B ∈ (S.div t₀).2
  /-- Specification of non-top left parts: birth step, parent containment, and polarity
  dichotomy. -/
  bornX_spec : ∀ A ∈ DX, ∀ (t : Fin S.len) (c : Bool), birthX A = some (t, c) →
    t₀.1 ≤ t.1 ∧ A ∈ (S.div t.succ).1 ∧ parentX A ∈ (S.div t.castSucc).1 ∧
    A ⊆ parentX A ∧
    (∀ W ∈ (S.div t.castSucc).2, ¬G.IsPureCol (!c) (parentX A : Set X) (W : Set Y)) ∧
    (S.div t.succ).2 = (S.div t.castSucc).2
  /-- Specification of non-top right parts: birth step, parent containment, and polarity
  dichotomy. -/
  bornY_spec : ∀ B ∈ DY, ∀ (t : Fin S.len) (c : Bool), birthY B = some (t, c) →
    t₀.1 ≤ t.1 ∧ B ∈ (S.div t.succ).2 ∧ parentY B ∈ (S.div t.castSucc).2 ∧
    B ⊆ parentY B ∧
    (∀ U ∈ (S.div t.castSucc).1, ¬G.IsPureCol (!c) (U : Set X) (parentY B : Set Y)) ∧
    (S.div t.succ).1 = (S.div t.castSucc).1
  /-- Birth times of non-top left and right parts are always distinct. -/
  birth_ne : ∀ A ∈ DX, ∀ B ∈ DY, ∀ tA cA tB cB,
    birthX A = some (tA, cA) → birthY B = some (tB, cB) → tA ≠ tB
  /-- The splitting parent of a non-top left part disappears at its birth step. -/
  bornX_parent_not_succ : ∀ A ∈ DX, ∀ (t : Fin S.len) (c : Bool),
    birthX A = some (t, c) → parentX A ∉ (S.div t.succ).1
  /-- The splitting parent of a non-top right part disappears at its birth step. -/
  bornY_parent_not_succ : ∀ B ∈ DY, ∀ (t : Fin S.len) (c : Bool),
    birthY B = some (t, c) → parentY B ∉ (S.div t.succ).2
  /-- Freeze snapshot properties for left parts. -/
  freezeX_spec : ∀ A ∈ DX,
    t₀ ≤ freezeX A ∧ A ∈ (S.div (freezeX A)).1 ∧
    (∀ W ∈ (S.div (freezeX A)).2,
      (G.induce (A : Set X) (W : Set Y)).quasiChainNumber ≤ k - 1) ∧
    (∀ B ∈ DY, ∀ tB cB, birthY B = some (tB, cB) → tB.1 ≠ (freezeX A).1)
  /-- Freeze snapshot properties for right parts. -/
  freezeY_spec : ∀ B ∈ DY,
    t₀ ≤ freezeY B ∧ B ∈ (S.div (freezeY B)).2 ∧
    (∀ U ∈ (S.div (freezeY B)).1,
      (G.induce (U : Set X) (B : Set Y)).quasiChainNumber ≤ k - 1) ∧
    (∀ A ∈ DX, ∀ tA cA, birthX A = some (tA, cA) → tA.1 ≠ (freezeY B).1)

/-- Dichotomy lemma at a division of width `≤ d` with strictly more than `2 * d` parts on each
side: if `(Z, W)` has quasi-chain number at least `k` and `G.quasiChainNumber ≤ k`, then `Z` has
a unique polarity `c : Bool` such that `Z` has no `(!c)`-pure neighbor in `PY`. -/
private lemma exists_unique_polarity_left {G : ColoredBipartiteGraph X Y} {d k : ℕ}
    {D : Finset (Finset X) × Finset (Finset Y)} (hconv : IsConvexDivision D)
    (hw : G.divisionWidth D ≤ d) (hcardX : 2 * d < D.1.card)
    (hqchG : G.quasiChainNumber ≤ k) {Z : Finset X}
    {W : Finset Y} (hW : W ∈ D.2)
    (hZW : k ≤ (G.induce (Z : Set X) (W : Set Y)).quasiChainNumber) :
    ∃ c : Bool, ∀ W' ∈ D.2, ¬G.IsPureCol (!c) (Z : Set X) (W' : Set Y) := by
  classical
  have hZW_k : (G.induce (Z : Set X) (W : Set Y)).HasQuasiChainOfLength k :=
    le_quasiChainNumber_iff.mp hZW
  -- Show `Z` cannot have both a `0`-pure neighbor and a `1`-pure neighbor in `D.2`.
  have hnot_both : ¬((∃ W₀ ∈ D.2, G.IsZeroPure (Z : Set X) (W₀ : Set Y)) ∧
      (∃ W₁ ∈ D.2, G.IsOnePure (Z : Set X) (W₁ : Set Y))) := by
    rintro ⟨⟨W₀, hW₀, h0⟩, ⟨W₁, hW₁, h1⟩⟩
    -- Find a part `Z' ∈ D.1` pure to `W` (since `|D.1| > 2d ≥ d`).
    have hmixW := card_mixedX_le_of_divisionWidth_le hw hW (hconv.2.1.1 W hW)
    have hpure_ex : ∃ Z' ∈ D.1, ¬G.IsMixedBip (Z' : Set X) (W : Set Y) := by
      by_contra hall
      push Not at hall
      have hsub : D.1 ⊆ D.1.filter fun U ↦ G.IsMixedBip (U : Set X) (W : Set Y) :=
        fun U hU ↦ Finset.mem_filter.mpr ⟨hU, hall U hU⟩
      have := Finset.card_le_card hsub
      omega
    obtain ⟨Z', hZ', hZ'pure⟩ := hpure_ex
    rw [isMixedBip_iff_not_isPureBip, not_not] at hZ'pure
    obtain ⟨x', hx'⟩ := hconv.1.1 Z' hZ'
    have hno_k1 : ¬G.HasQuasiChainOfLength (k + 1) := fun h ↦ by
      have := le_quasiChainNumber_iff.mpr h; omega
    rcases hZ'pure with hZ'0 | hZ'1
    · obtain ⟨y₁, hy₁⟩ := hconv.2.1.1 W₁ hW₁
      exact hno_k1 (hasQuasiChainOfLength_succ_of_induce_pure hZW_k x' y₁
        (Or.inr ⟨fun y hy ↦ hZ'0 x' hx' y hy, fun x hx ↦ h1 x hx y₁ hy₁⟩))
    · obtain ⟨y₀, hy₀⟩ := hconv.2.1.1 W₀ hW₀
      exact hno_k1 (hasQuasiChainOfLength_succ_of_induce_pure hZW_k x' y₀
        (Or.inl ⟨fun y hy ↦ hZ'1 x' hx' y hy, fun x hx ↦ h0 x hx y₀ hy₀⟩))
  by_cases h0 : ∃ W₀ ∈ D.2, G.IsZeroPure (Z : Set X) (W₀ : Set Y)
  · refine ⟨false, fun W' hW' h1 ↦ hnot_both ⟨h0, ⟨W', hW', h1⟩⟩⟩
  · push Not at h0
    exact ⟨true, fun W' hW' h0' ↦ h0 W' hW' h0'⟩

/-- Intermediate state of the top-down `k`-freeze pass at step `t` (`t₀ ≤ t`). -/
private structure FreezeStepState {G : ColoredBipartiteGraph X Y} {d : ℕ}
    (S : BipartiteUncontractionSeq G d) (t₀ : Fin (S.len + 1)) (k : ℕ)
    (t : Fin (S.len + 1)) where
  DX : Finset (Finset X)
  DY : Finset (Finset Y)
  birthX : Finset X → Option (Fin S.len × Bool)
  birthY : Finset Y → Option (Fin S.len × Bool)
  parentX : Finset X → Finset X
  parentY : Finset Y → Finset Y
  freezeX : Finset X → Option (Fin S.len)
  freezeY : Finset Y → Option (Fin S.len)
  convex : IsConvexDivision (DX, DY)
  topX_mem : ∀ A ∈ DX, birthX A = none → A ∈ (S.div t₀).1
  topY_mem : ∀ B ∈ DY, birthY B = none → B ∈ (S.div t₀).2
  bornX_spec : ∀ A ∈ DX, ∀ (s : Fin S.len) (c : Bool), birthX A = some (s, c) →
    t₀.1 ≤ s.1 ∧ s.1 < t.1 ∧ A ∈ (S.div s.succ).1 ∧ parentX A ∈ (S.div s.castSucc).1 ∧
    A ⊆ parentX A ∧
    (∀ W ∈ (S.div s.castSucc).2, ¬G.IsPureCol (!c) (parentX A : Set X) (W : Set Y)) ∧
    (S.div s.succ).2 = (S.div s.castSucc).2
  bornY_spec : ∀ B ∈ DY, ∀ (s : Fin S.len) (c : Bool), birthY B = some (s, c) →
    t₀.1 ≤ s.1 ∧ s.1 < t.1 ∧ B ∈ (S.div s.succ).2 ∧ parentY B ∈ (S.div s.castSucc).2 ∧
    B ⊆ parentY B ∧
    (∀ U ∈ (S.div s.castSucc).1, ¬G.IsPureCol (!c) (U : Set X) (parentY B : Set Y)) ∧
    (S.div s.succ).1 = (S.div s.castSucc).1
  bornX_parent_not_succ : ∀ A ∈ DX, ∀ (s : Fin S.len) (c : Bool),
    birthX A = some (s, c) → parentX A ∉ (S.div s.succ).1
  bornY_parent_not_succ : ∀ B ∈ DY, ∀ (s : Fin S.len) (c : Bool),
    birthY B = some (s, c) → parentY B ∉ (S.div s.succ).2
  active_or_frozenX : ∀ A ∈ DX,
    (freezeX A = none ∧ A ∈ (S.div t).1) ∨
    (∃ s : Fin S.len, freezeX A = some s ∧ t₀.1 ≤ s.1 ∧ s.1 < t.1 ∧
      A ∈ (S.div s.castSucc).1 ∧ A ∉ (S.div s.succ).1 ∧
      (∀ W ∈ (S.div s.castSucc).2,
        (G.induce (A : Set X) (W : Set Y)).quasiChainNumber ≤ k - 1))
  active_or_frozenY : ∀ B ∈ DY,
    (freezeY B = none ∧ B ∈ (S.div t).2) ∨
    (∃ s : Fin S.len, freezeY B = some s ∧ t₀.1 ≤ s.1 ∧ s.1 < t.1 ∧
      B ∈ (S.div s.castSucc).2 ∧ B ∉ (S.div s.succ).2 ∧
      (∀ U ∈ (S.div s.castSucc).1,
        (G.induce (U : Set X) (B : Set Y)).quasiChainNumber ≤ k - 1))
  coverX : ∀ U ∈ (S.div t).1, ∃ A ∈ DX, U ⊆ A
  coverY : ∀ W ∈ (S.div t).2, ∃ B ∈ DY, W ⊆ B

/-- Helper: replacing one part `Z ∈ P` by two disjoint nonempty convex subparts `Z₁, Z₂` whose
union is `Z` preserves `IsFinsetPartition` and convexity. -/
private lemma isConvexDivision_split_left {P : Finset (Finset X)} {PY : Finset (Finset Y)}
    (hconv : IsConvexDivision (P, PY)) {Z Z₁ Z₂ : Finset X} (hZP : Z ∈ P)
    (hZ1_ne : Z₁.Nonempty) (hZ2_ne : Z₂.Nonempty) (hdisj12 : Disjoint Z₁ Z₂)
    (hunion : Z₁ ∪ Z₂ = Z)
    (hord1 : Set.OrdConnected (Z₁ : Set X)) (hord2 : Set.OrdConnected (Z₂ : Set X)) :
    IsConvexDivision (insert Z₁ (insert Z₂ (P.erase Z)), PY) := by
  refine ⟨⟨?_, ?_, ?_⟩, hconv.2.1, ?_, hconv.2.2.2⟩
  · intro A hA
    simp only [Finset.mem_insert, Finset.mem_erase] at hA
    rcases hA with rfl | rfl | ⟨_, hAP⟩
    · exact hZ1_ne
    · exact hZ2_ne
    · exact hconv.1.1 A hAP
  · intro A₁ hA₁ A₂ hA₂ hne
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_erase] at hA₁ hA₂
    have hdisj_of_ne : ∀ U ∈ P, U ≠ Z → Disjoint U Z₁ ∧ Disjoint U Z₂ := fun U hUP hUZ ↦ by
      have hd := hconv.1.2.1 hUP hZP hUZ
      exact ⟨hd.mono_right (hunion ▸ Finset.subset_union_left),
        hd.mono_right (hunion ▸ Finset.subset_union_right)⟩
    rcases hA₁ with rfl | rfl | ⟨h1Z, h1P⟩ <;> rcases hA₂ with rfl | rfl | ⟨h2Z, h2P⟩
    · exact absurd rfl hne
    · exact hdisj12
    · exact (hdisj_of_ne A₂ h2P h2Z).1.symm
    · exact hdisj12.symm
    · exact absurd rfl hne
    · exact (hdisj_of_ne A₂ h2P h2Z).2.symm
    · exact (hdisj_of_ne A₁ h1P h1Z).1
    · exact (hdisj_of_ne A₁ h1P h1Z).2
    · exact hconv.1.2.1 h1P h2P hne
  · ext x
    rw [← hconv.1.2.2]
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_insert, Finset.mem_erase]
    constructor
    · rintro ⟨A, rfl | rfl | ⟨_, hAP⟩, hxA⟩
      · exact ⟨Z, hZP, hunion ▸ Finset.mem_union_left _ hxA⟩
      · exact ⟨Z, hZP, hunion ▸ Finset.mem_union_right _ hxA⟩
      · exact ⟨A, hAP, hxA⟩
    · rintro ⟨A, hAP, hxA⟩
      by_cases hAZ : A = Z
      · subst hAZ
        rcases Finset.mem_union.mp (hunion.symm ▸ hxA) with hx1 | hx2
        · exact ⟨Z₁, Or.inl rfl, hx1⟩
        · exact ⟨Z₂, Or.inr (Or.inl rfl), hx2⟩
      · exact ⟨A, Or.inr (Or.inr ⟨hAZ, hAP⟩), hxA⟩
  · intro A hA
    simp only [Finset.mem_insert, Finset.mem_erase] at hA
    rcases hA with rfl | rfl | ⟨_, hAP⟩
    · exact hord1
    · exact hord2
    · exact hconv.2.2.1 A hAP

/-- Existence of a complete `FreezeDivision` from any threshold step `t₀` of `S` when `3 ≤ k` and
`G.quasiChainNumber ≤ k`. -/
theorem exists_freezeDivision {G : ColoredBipartiteGraph X Y} {d k : ℕ}
    (hk : 3 ≤ k) (hqchG : G.quasiChainNumber ≤ k)
    (S : BipartiteUncontractionSeq G d) (t₀ : Fin (S.len + 1))
    (hcardX₀ : 2 * d < (S.div t₀).1.card) (hcardY₀ : 2 * d < (S.div t₀).2.card) :
    Nonempty (FreezeDivision S t₀ k) := by
  classical
  -- Build `FreezeStepState` inductively from `t₀` to `Fin.last S.len`.
  have hbuild : ∀ (n : ℕ) (hn : t₀.1 + n ≤ S.len),
      Nonempty (FreezeStepState S t₀ k ⟨t₀.1 + n, by omega⟩) := by
    intro n
    induction n with
    | zero =>
      intro hn
      have ht0 : (⟨t₀.1 + 0, by omega⟩ : Fin (S.len + 1)) = t₀ := Fin.ext (by simp)
      rw [ht0]
      exact ⟨{
        DX := (S.div t₀).1
        DY := (S.div t₀).2
        birthX := fun _ ↦ none
        birthY := fun _ ↦ none
        parentX := fun A ↦ A
        parentY := fun B ↦ B
        freezeX := fun _ ↦ none
        freezeY := fun _ ↦ none
        convex := S.convex t₀
        topX_mem := fun _ hA _ ↦ hA
        topY_mem := fun _ hB _ ↦ hB
        bornX_spec := fun _ _ _ _ h ↦ by cases h
        bornY_spec := fun _ _ _ _ h ↦ by cases h
        bornX_parent_not_succ := fun _ _ _ _ h ↦ by cases h
        bornY_parent_not_succ := fun _ _ _ _ h ↦ by cases h
        active_or_frozenX := fun _ hA ↦ Or.inl ⟨rfl, hA⟩
        active_or_frozenY := fun _ hB ↦ Or.inl ⟨rfl, hB⟩
        coverX := fun U hU ↦ ⟨U, hU, Subset.rfl⟩
        coverY := fun W hW ↦ ⟨W, hW, Subset.rfl⟩
      }⟩
    | succ n ih =>
      intro hn
      obtain ⟨st⟩ := ih (by omega)
      let t : Fin S.len := ⟨t₀.1 + n, by omega⟩
      have ht_cast : t.castSucc = ⟨t₀.1 + n, by omega⟩ := Fin.ext rfl
      have ht_succ : (⟨t₀.1 + (n + 1), by omega⟩ : Fin (S.len + 1)) = t.succ :=
        Fin.ext (by simp only [Fin.val_succ, t]; omega)
      rw [ht_succ]
      have hcardXt : 2 * d < (S.div t.castSucc).1.card :=
        lt_of_lt_of_le hcardX₀ (S.card_left_mono (by simp [Fin.le_def, t]))
      have hcardYt : 2 * d < (S.div t.castSucc).2.card :=
        lt_of_lt_of_le hcardY₀ (S.card_right_mono (by simp [Fin.le_def, t]))
      -- Case split on whether step `t` splits a left part or a right part.
      rcases S.step t with ⟨⟨Z₁, hZ₁, Z₂, hZ₂, hneZ, hmemX⟩, hYeq⟩ |
          ⟨hXeq, ⟨W₁, hW₁, W₂, hW₂, hneW, hmemY⟩⟩
      · -- Left-side split: `Z := Z₁ ∪ Z₂ ∈ (S.div t.castSucc).1` splits into `Z₁, Z₂`.
        let Z : Finset X := Z₁ ∪ Z₂
        have hZ_cur : Z ∈ (S.div t.castSucc).1 := (hmemX Z).mpr (Or.inl rfl)
        have hdisjZ : Disjoint Z₁ Z₂ := (S.convex t.succ).1.2.1 hZ₁ hZ₂ hneZ
        have hZ1_ne : Z₁.Nonempty := (S.convex t.succ).1.1 Z₁ hZ₁
        have hZ2_ne : Z₂.Nonempty := (S.convex t.succ).1.1 Z₂ hZ₂
        have hZ_not_succ : Z ∉ (S.div t.succ).1 := by
          intro hZs
          have hne1 : Z ≠ Z₁ := fun h ↦ by
            obtain ⟨x, hx⟩ := hZ2_ne
            exact Finset.disjoint_left.mp hdisjZ (h ▸ Finset.mem_union_right _ hx) hx
          obtain ⟨x, hx⟩ := hZ1_ne
          exact Finset.disjoint_left.mp ((S.convex t.succ).1.2.1 hZs hZ₁ hne1)
            (Finset.mem_union_left _ hx) hx
        by_cases hZDX : Z ∈ st.DX
        · by_cases hsplit : ∃ B ∈ st.DY,
              k ≤ (G.induce (Z : Set X) (B : Set Y)).quasiChainNumber
          · -- SPLIT `Z` into `Z₁, Z₂`!
            obtain ⟨B_wit, hB_wit, hqch_wit⟩ := hsplit
            -- Synchronization Lemma: `B_wit ∈ (S.div t.castSucc).2`!
            have hB_in_cur : B_wit ∈ (S.div t.castSucc).2 := by
              rcases st.active_or_frozenY B_wit hB_wit with ⟨_, hBm⟩ |
                  ⟨s, _, _, hslt, _, _, hfrz⟩
              · exact ht_cast ▸ hBm
              · exfalso
                obtain ⟨Zstar, ⟨hZstar, hZsub⟩, _⟩ :=
                  S.exists_unique_superset_left (s := s.castSucc) (t := t.castSucc)
                    (by simp only [Fin.le_def, Fin.val_castSucc]; omega) hZ_cur
                have hle := (quasiChainNumber_induce_mono G
                  (Finset.coe_subset.mpr hZsub) Subset.rfl).trans (hfrz Zstar hZstar)
                omega
            obtain ⟨c, hc⟩ := exists_unique_polarity_left (S.convex t.castSucc)
              (S.width_le t.castSucc) hcardXt hqchG hB_in_cur hqch_wit
            have hZ1_not_DX : Z₁ ∉ st.DX := fun h1 ↦ by
              obtain ⟨x, hx⟩ := hZ1_ne
              have hne1 : Z₁ ≠ Z := fun h ↦ by
                obtain ⟨x₂, hx₂⟩ := hZ2_ne
                exact Finset.disjoint_left.mp hdisjZ (h.symm ▸ Finset.mem_union_right _ hx₂) hx₂
              exact Finset.disjoint_left.mp (st.convex.1.2.1 h1 hZDX hne1)
                hx (Finset.mem_union_left _ hx)
            have hZ2_not_DX : Z₂ ∉ st.DX := fun h2 ↦ by
              obtain ⟨x, hx⟩ := hZ2_ne
              have hne2 : Z₂ ≠ Z := fun h ↦ by
                obtain ⟨x₁, hx₁⟩ := hZ1_ne
                exact Finset.disjoint_left.mp hdisjZ hx₁ (h.symm ▸ Finset.mem_union_left _ hx₁)
              exact Finset.disjoint_left.mp (st.convex.1.2.1 h2 hZDX hne2)
                hx (Finset.mem_union_right _ hx)
            let DX' : Finset (Finset X) := insert Z₁ (insert Z₂ (st.DX.erase Z))
            let birthX' (A : Finset X) :=
              if A = Z₁ ∨ A = Z₂ then some (t, c) else st.birthX A
            let parentX' (A : Finset X) :=
              if A = Z₁ ∨ A = Z₂ then Z else st.parentX A
            let freezeX' (A : Finset X) :=
              if A = Z₁ ∨ A = Z₂ then none else st.freezeX A
            refine ⟨{
              DX := DX'
              DY := st.DY
              birthX := birthX'
              birthY := st.birthY
              parentX := parentX'
              parentY := st.parentY
              freezeX := freezeX'
              freezeY := st.freezeY
              convex := isConvexDivision_split_left st.convex hZDX hZ1_ne hZ2_ne hdisjZ rfl
                ((S.convex t.succ).2.2.1 Z₁ hZ₁) ((S.convex t.succ).2.2.1 Z₂ hZ₂)
              topX_mem := fun A hA hbn ↦ by
                simp only [DX', Finset.mem_insert, Finset.mem_erase] at hA
                rcases hA with rfl | rfl | ⟨_, hADX⟩
                · simp [birthX'] at hbn
                · simp [birthX'] at hbn
                · have hne1 : A ≠ Z₁ := fun h ↦ hZ1_not_DX (h ▸ hADX)
                  have hne2 : A ≠ Z₂ := fun h ↦ hZ2_not_DX (h ▸ hADX)
                  simp only [birthX', hne1, hne2, or_self, ↓reduceIte] at hbn
                  exact st.topX_mem A hADX hbn
              topY_mem := st.topY_mem
              bornX_spec := fun A hA s c' hbs ↦ by
                simp only [DX', Finset.mem_insert, Finset.mem_erase] at hA
                rcases hA with rfl | rfl | ⟨_, hADX⟩
                · simp only [birthX', true_or, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbs
                  rcases hbs with ⟨rfl, rfl⟩
                  refine ⟨by simp [t], by simp [t], hZ₁, by simpa [parentX'] using hZ_cur,
                    ?_, ?_, hYeq.symm⟩
                  · simp [parentX', Z]
                  · simp only [parentX', true_or, ↓reduceIte]; exact hc
                · simp only [birthX', or_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbs
                  rcases hbs with ⟨rfl, rfl⟩
                  refine ⟨by simp [t], by simp [t], hZ₂, by simpa [parentX'] using hZ_cur,
                    ?_, ?_, hYeq.symm⟩
                  · simp [parentX', Z]
                  · simp only [parentX', or_true, ↓reduceIte]; exact hc
                · have hne1 : A ≠ Z₁ := fun h ↦ hZ1_not_DX (h ▸ hADX)
                  have hne2 : A ≠ Z₂ := fun h ↦ hZ2_not_DX (h ▸ hADX)
                  simp only [birthX', parentX', hne1, hne2, or_self, ↓reduceIte] at hbs ⊢
                  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.bornX_spec A hADX s c' hbs
                  exact ⟨h1, by simp only [Fin.val_succ, t] at h2 ⊢; omega, h3, h4, h5, h6, h7⟩
              bornY_spec := fun B hB s c' hbs ↦ by
                obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.bornY_spec B hB s c' hbs
                exact ⟨h1, by simp only [Fin.val_succ, t] at h2 ⊢; omega, h3, h4, h5, h6, h7⟩
              bornX_parent_not_succ := fun A hA s c' hbs ↦ by
                simp only [DX', Finset.mem_insert, Finset.mem_erase] at hA
                rcases hA with rfl | rfl | ⟨_, hADX⟩
                · simp only [birthX', true_or, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbs
                  rcases hbs with ⟨rfl, rfl⟩
                  simpa [parentX'] using hZ_not_succ
                · simp only [birthX', or_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbs
                  rcases hbs with ⟨rfl, rfl⟩
                  simpa [parentX'] using hZ_not_succ
                · have hne1 : A ≠ Z₁ := fun h ↦ hZ1_not_DX (h ▸ hADX)
                  have hne2 : A ≠ Z₂ := fun h ↦ hZ2_not_DX (h ▸ hADX)
                  simp only [birthX', parentX', hne1, hne2, or_self, ↓reduceIte] at hbs ⊢
                  exact st.bornX_parent_not_succ A hADX s c' hbs
              bornY_parent_not_succ := st.bornY_parent_not_succ
              active_or_frozenX := fun A hA ↦ by
                simp only [DX', Finset.mem_insert, Finset.mem_erase] at hA
                rcases hA with rfl | rfl | ⟨hAZ, hADX⟩
                · exact Or.inl ⟨by simp [freezeX'], hZ₁⟩
                · exact Or.inl ⟨by simp [freezeX'], hZ₂⟩
                · have hne1 : A ≠ Z₁ := fun h ↦ hZ1_not_DX (h ▸ hADX)
                  have hne2 : A ≠ Z₂ := fun h ↦ hZ2_not_DX (h ▸ hADX)
                  simp only [freezeX', hne1, hne2, or_self, ↓reduceIte]
                  rcases st.active_or_frozenX A hADX with ⟨hfn, hAm⟩ |
                      ⟨s, hfs, h1, h2, h3, h4, h5⟩
                  · rw [← ht_cast] at hAm
                    rcases (hmemX A).mp hAm with hEq | ⟨hAs, _, _⟩
                    · exact False.elim (hAZ hEq)
                    · exact Or.inl ⟨hfn, hAs⟩
                  · exact Or.inr ⟨s, hfs, h1, by simp [t] at h2 ⊢; omega, h3, h4, h5⟩
              active_or_frozenY := fun B hB ↦ by
                rcases st.active_or_frozenY B hB with ⟨hfn, hBm⟩ |
                    ⟨s, hfs, h1, h2, h3, h4, h5⟩
                · rw [← ht_cast, hYeq] at hBm
                  exact Or.inl ⟨hfn, hBm⟩
                · exact Or.inr ⟨s, hfs, h1, by simp [t] at h2 ⊢; omega, h3, h4, h5⟩
              coverX := fun U hU ↦ by
                by_cases h1 : U = Z₁
                · subst h1; exact ⟨U, Finset.mem_insert_self _ _, Subset.rfl⟩
                · by_cases h2 : U = Z₂
                  · subst h2
                    exact ⟨U, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Subset.rfl⟩
                  · have hUcur : U ∈ (S.div t.castSucc).1 := (hmemX U).mpr (Or.inr ⟨hU, h1, h2⟩)
                    obtain ⟨A, hADX, hUA⟩ := st.coverX U (ht_cast ▸ hUcur)
                    have hAZ : A ≠ Z := fun hEq ↦ by
                      subst hEq
                      obtain ⟨x, hx⟩ := (S.convex t.succ).1.1 U hU
                      rcases Finset.mem_union.mp (hUA hx) with hx1 | hx2
                      · exact Finset.disjoint_left.mp ((S.convex t.succ).1.2.1 hU hZ₁ h1) hx hx1
                      · exact Finset.disjoint_left.mp ((S.convex t.succ).1.2.1 hU hZ₂ h2) hx hx2
                    exact ⟨A, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_erase.mpr ⟨hAZ, hADX⟩)), hUA⟩
              coverY := fun W hW ↦ st.coverY W (ht_cast ▸ (hYeq ▸ hW))
            }⟩
          · -- FREEZE `Z` at step `t`!
            push Not at hsplit
            have hfrz_Z : ∀ W ∈ (S.div t.castSucc).2,
                (G.induce (Z : Set X) (W : Set Y)).quasiChainNumber ≤ k - 1 := by
              intro W hW
              obtain ⟨B, hBDY, hWB⟩ := st.coverY W (ht_cast ▸ hW)
              have hlt := hsplit B hBDY
              have hmono := quasiChainNumber_induce_mono G (A₁ := (Z : Set X)) Subset.rfl
                (Finset.coe_subset.mpr hWB)
              omega
            let freezeX' (A : Finset X) := if A = Z then some t else st.freezeX A
            refine ⟨{
              DX := st.DX
              DY := st.DY
              birthX := st.birthX
              birthY := st.birthY
              parentX := st.parentX
              parentY := st.parentY
              freezeX := freezeX'
              freezeY := st.freezeY
              convex := st.convex
              topX_mem := st.topX_mem
              topY_mem := st.topY_mem
              bornX_spec := fun A hA s c' hbs ↦ by
                obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.bornX_spec A hA s c' hbs
                exact ⟨h1, by simp only [Fin.val_succ, t] at h2 ⊢; omega, h3, h4, h5, h6, h7⟩
              bornY_spec := fun B hB s c' hbs ↦ by
                obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.bornY_spec B hB s c' hbs
                exact ⟨h1, by simp only [Fin.val_succ, t] at h2 ⊢; omega, h3, h4, h5, h6, h7⟩
              bornX_parent_not_succ := st.bornX_parent_not_succ
              bornY_parent_not_succ := st.bornY_parent_not_succ
              active_or_frozenX := fun A hA ↦ by
                by_cases hAZ : A = Z
                · subst hAZ
                  exact Or.inr ⟨t, by simp [freezeX'], by simp [t], by simp [t],
                    hZ_cur, hZ_not_succ, hfrz_Z⟩
                · simp only [freezeX', hAZ, ↓reduceIte]
                  rcases st.active_or_frozenX A hA with ⟨hfn, hAm⟩ |
                      ⟨s, hfs, h1, h2, h3, h4, h5⟩
                  · rw [← ht_cast] at hAm
                    rcases (hmemX A).mp hAm with hEq | ⟨hAs, _, _⟩
                    · exact False.elim (hAZ hEq)
                    · exact Or.inl ⟨hfn, hAs⟩
                  · exact Or.inr ⟨s, hfs, h1, by simp [t] at h2 ⊢; omega, h3, h4, h5⟩
              active_or_frozenY := fun B hB ↦ by
                rcases st.active_or_frozenY B hB with ⟨hfn, hBm⟩ |
                    ⟨s, hfs, h1, h2, h3, h4, h5⟩
                · rw [← ht_cast, hYeq] at hBm
                  exact Or.inl ⟨hfn, hBm⟩
                · exact Or.inr ⟨s, hfs, h1, by simp [t] at h2 ⊢; omega, h3, h4, h5⟩
              coverX := fun U hU ↦ by
                obtain ⟨U', hU', hUU'⟩ := S.step_subset_left t hU
                obtain ⟨A, hADX, hU'A⟩ := st.coverX U' (ht_cast ▸ hU')
                exact ⟨A, hADX, hUU'.trans hU'A⟩
              coverY := fun W hW ↦ st.coverY W (ht_cast ▸ (hYeq ▸ hW))
            }⟩
        · -- `Z ∉ st.DX`: `Z` is already strictly inside a frozen ancestor in `st.DX`!
          refine ⟨{
            DX := st.DX
            DY := st.DY
            birthX := st.birthX
            birthY := st.birthY
            parentX := st.parentX
            parentY := st.parentY
            freezeX := st.freezeX
            freezeY := st.freezeY
            convex := st.convex
            topX_mem := st.topX_mem
            topY_mem := st.topY_mem
            bornX_spec := fun A hA s c' hbs ↦ by
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.bornX_spec A hA s c' hbs
              exact ⟨h1, by simp only [Fin.val_succ, t] at h2 ⊢; omega, h3, h4, h5, h6, h7⟩
            bornY_spec := fun B hB s c' hbs ↦ by
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.bornY_spec B hB s c' hbs
              exact ⟨h1, by simp only [Fin.val_succ, t] at h2 ⊢; omega, h3, h4, h5, h6, h7⟩
            bornX_parent_not_succ := st.bornX_parent_not_succ
            bornY_parent_not_succ := st.bornY_parent_not_succ
            active_or_frozenX := fun A hA ↦ by
              rcases st.active_or_frozenX A hA with ⟨hfn, hAm⟩ |
                  ⟨s, hfs, h1, h2, h3, h4, h5⟩
              · rw [← ht_cast] at hAm
                rcases (hmemX A).mp hAm with hEq | ⟨hAs, _, _⟩
                · exact False.elim (hZDX (by dsimp only [Z]; rwa [← hEq]))
                · exact Or.inl ⟨hfn, hAs⟩
              · exact Or.inr ⟨s, hfs, h1, by simp [t] at h2 ⊢; omega, h3, h4, h5⟩
            active_or_frozenY := fun B hB ↦ by
              rcases st.active_or_frozenY B hB with ⟨hfn, hBm⟩ |
                  ⟨s, hfs, h1, h2, h3, h4, h5⟩
              · rw [← ht_cast, hYeq] at hBm
                exact Or.inl ⟨hfn, hBm⟩
              · exact Or.inr ⟨s, hfs, h1, by simp [t] at h2 ⊢; omega, h3, h4, h5⟩
            coverX := fun U hU ↦ by
              obtain ⟨U', hU', hUU'⟩ := S.step_subset_left t hU
              obtain ⟨A, hADX, hU'A⟩ := st.coverX U' (ht_cast ▸ hU')
              exact ⟨A, hADX, hUU'.trans hU'A⟩
            coverY := fun W hW ↦ st.coverY W (ht_cast ▸ (hYeq ▸ hW))
          }⟩
      · -- Right-side split: `W := W₁ ∪ W₂ ∈ (S.div t.castSucc).2` splits into `W₁, W₂`.
        let W : Finset Y := W₁ ∪ W₂
        have hW_cur : W ∈ (S.div t.castSucc).2 := (hmemY W).mpr (Or.inl rfl)
        have hdisjW : Disjoint W₁ W₂ := (S.convex t.succ).2.1.2.1 hW₁ hW₂ hneW
        have hW1_ne : W₁.Nonempty := (S.convex t.succ).2.1.1 W₁ hW₁
        have hW2_ne : W₂.Nonempty := (S.convex t.succ).2.1.1 W₂ hW₂
        have hW_not_succ : W ∉ (S.div t.succ).2 := by
          intro hWs
          have hne1 : W ≠ W₁ := fun h ↦ by
            obtain ⟨y, hy⟩ := hW2_ne
            exact Finset.disjoint_left.mp hdisjW (h ▸ Finset.mem_union_right _ hy) hy
          obtain ⟨y, hy⟩ := hW1_ne
          exact Finset.disjoint_left.mp ((S.convex t.succ).2.1.2.1 hWs hW₁ hne1)
            (Finset.mem_union_left _ hy) hy
        by_cases hWDY : W ∈ st.DY
        · by_cases hsplit : ∃ A ∈ st.DX,
              k ≤ (G.induce (A : Set X) (W : Set Y)).quasiChainNumber
          · -- SPLIT `W` into `W₁, W₂`!
            obtain ⟨A_wit, hA_wit, hqch_wit⟩ := hsplit
            have hA_in_cur : A_wit ∈ (S.div t.castSucc).1 := by
              rcases st.active_or_frozenX A_wit hA_wit with ⟨_, hAm⟩ |
                  ⟨s, _, _, hslt, _, _, hfrz⟩
              · exact ht_cast ▸ hAm
              · exfalso
                obtain ⟨Wstar, ⟨hWstar, hWsub⟩, _⟩ :=
                  S.exists_unique_superset_right (s := s.castSucc) (t := t.castSucc)
                    (by simp only [Fin.le_def, Fin.val_castSucc]; omega) hW_cur
                have hle := (quasiChainNumber_induce_mono G Subset.rfl
                  (Finset.coe_subset.mpr hWsub)).trans (hfrz Wstar hWstar)
                omega
            -- Apply polarity dichotomy on `G.swap`!
            have hqch_swap : (G.swap.induce (W : Set Y) (A_wit : Set X)).quasiChainNumber ≥ k := by
              have hswap_eq : (G.swap.induce (W : Set Y) (A_wit : Set X)) =
                  (G.induce (A_wit : Set X) (W : Set Y)).swap := rfl
              rw [hswap_eq, quasiChainNumber_swap]
              exact hqch_wit
            obtain ⟨c, hc_swap⟩ := exists_unique_polarity_left (S.swap.convex t.castSucc)
              (S.swap.width_le t.castSucc) hcardYt
              (by simpa [quasiChainNumber_swap] using hqchG) hA_in_cur hqch_swap
            have hc : ∀ U ∈ (S.div t.castSucc).1,
                ¬G.IsPureCol (!c) (U : Set X) (W : Set Y) := by
              intro U hU hpure
              apply hc_swap U hU
              cases c with
              | false => exact fun y hy x hx ↦ hpure x hx y hy
              | true => exact fun y hy x hx ↦ hpure x hx y hy
            have hW1_not_DY : W₁ ∉ st.DY := fun h1 ↦ by
              obtain ⟨y, hy⟩ := hW1_ne
              have hne1 : W₁ ≠ W := fun h ↦ by
                obtain ⟨y₂, hy₂⟩ := hW2_ne
                exact Finset.disjoint_left.mp hdisjW (h.symm ▸ Finset.mem_union_right _ hy₂) hy₂
              exact Finset.disjoint_left.mp (st.convex.2.1.2.1 h1 hWDY hne1)
                hy (Finset.mem_union_left _ hy)
            have hW2_not_DY : W₂ ∉ st.DY := fun h2 ↦ by
              obtain ⟨y, hy⟩ := hW2_ne
              have hne2 : W₂ ≠ W := fun h ↦ by
                obtain ⟨y₁, hy₁⟩ := hW1_ne
                exact Finset.disjoint_left.mp hdisjW hy₁ (h.symm ▸ Finset.mem_union_left _ hy₁)
              exact Finset.disjoint_left.mp (st.convex.2.1.2.1 h2 hWDY hne2)
                hy (Finset.mem_union_right _ hy)
            let DY' : Finset (Finset Y) := insert W₁ (insert W₂ (st.DY.erase W))
            let birthY' (B : Finset Y) :=
              if B = W₁ ∨ B = W₂ then some (t, c) else st.birthY B
            let parentY' (B : Finset Y) :=
              if B = W₁ ∨ B = W₂ then W else st.parentY B
            let freezeY' (B : Finset Y) :=
              if B = W₁ ∨ B = W₂ then none else st.freezeY B
            have hconv_swap : IsConvexDivision (st.DY, st.DX) :=
              ⟨st.convex.2.1, st.convex.1, st.convex.2.2.2, st.convex.2.2.1⟩
            have hconv' := isConvexDivision_split_left hconv_swap hWDY hW1_ne hW2_ne hdisjW rfl
              ((S.convex t.succ).2.2.2 W₁ hW₁) ((S.convex t.succ).2.2.2 W₂ hW₂)
            refine ⟨{
              DX := st.DX
              DY := DY'
              birthX := st.birthX
              birthY := birthY'
              parentX := st.parentX
              parentY := parentY'
              freezeX := st.freezeX
              freezeY := freezeY'
              convex := ⟨hconv'.2.1, hconv'.1, hconv'.2.2.2, hconv'.2.2.1⟩
              topX_mem := st.topX_mem
              topY_mem := fun B hB hbn ↦ by
                simp only [DY', Finset.mem_insert, Finset.mem_erase] at hB
                rcases hB with rfl | rfl | ⟨_, hBDY⟩
                · simp [birthY'] at hbn
                · simp [birthY'] at hbn
                · have hne1 : B ≠ W₁ := fun h ↦ hW1_not_DY (h ▸ hBDY)
                  have hne2 : B ≠ W₂ := fun h ↦ hW2_not_DY (h ▸ hBDY)
                  simp only [birthY', hne1, hne2, or_self, ↓reduceIte] at hbn
                  exact st.topY_mem B hBDY hbn
              bornX_spec := fun A hA s c' hbs ↦ by
                obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.bornX_spec A hA s c' hbs
                exact ⟨h1, by simp only [Fin.val_succ, t] at h2 ⊢; omega, h3, h4, h5, h6, h7⟩
              bornY_spec := fun B hB s c' hbs ↦ by
                simp only [DY', Finset.mem_insert, Finset.mem_erase] at hB
                rcases hB with rfl | rfl | ⟨_, hBDY⟩
                · simp only [birthY', true_or, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbs
                  rcases hbs with ⟨rfl, rfl⟩
                  refine ⟨by simp [t], by simp [t], hW₁, by simpa [parentY'] using hW_cur,
                    ?_, ?_, hXeq.symm⟩
                  · simp [parentY', W]
                  · simp only [parentY', true_or, ↓reduceIte]; exact hc
                · simp only [birthY', or_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbs
                  rcases hbs with ⟨rfl, rfl⟩
                  refine ⟨by simp [t], by simp [t], hW₂, by simpa [parentY'] using hW_cur,
                    ?_, ?_, hXeq.symm⟩
                  · simp [parentY', W]
                  · simp only [parentY', or_true, ↓reduceIte]; exact hc
                · have hne1 : B ≠ W₁ := fun h ↦ hW1_not_DY (h ▸ hBDY)
                  have hne2 : B ≠ W₂ := fun h ↦ hW2_not_DY (h ▸ hBDY)
                  simp only [birthY', parentY', hne1, hne2, or_self, ↓reduceIte] at hbs ⊢
                  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.bornY_spec B hBDY s c' hbs
                  exact ⟨h1, by simp only [Fin.val_succ, t] at h2 ⊢; omega, h3, h4, h5, h6, h7⟩
              bornX_parent_not_succ := st.bornX_parent_not_succ
              bornY_parent_not_succ := fun B hB s c' hbs ↦ by
                simp only [DY', Finset.mem_insert, Finset.mem_erase] at hB
                rcases hB with rfl | rfl | ⟨_, hBDY⟩
                · simp only [birthY', true_or, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbs
                  rcases hbs with ⟨rfl, rfl⟩
                  simpa [parentY'] using hW_not_succ
                · simp only [birthY', or_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hbs
                  rcases hbs with ⟨rfl, rfl⟩
                  simpa [parentY'] using hW_not_succ
                · have hne1 : B ≠ W₁ := fun h ↦ hW1_not_DY (h ▸ hBDY)
                  have hne2 : B ≠ W₂ := fun h ↦ hW2_not_DY (h ▸ hBDY)
                  simp only [birthY', parentY', hne1, hne2, or_self, ↓reduceIte] at hbs ⊢
                  exact st.bornY_parent_not_succ B hBDY s c' hbs
              active_or_frozenX := fun A hA ↦ by
                rcases st.active_or_frozenX A hA with ⟨hfn, hAm⟩ |
                    ⟨s, hfs, h1, h2, h3, h4, h5⟩
                · rw [← ht_cast, hXeq] at hAm
                  exact Or.inl ⟨hfn, hAm⟩
                · exact Or.inr ⟨s, hfs, h1, by simp [t] at h2 ⊢; omega, h3, h4, h5⟩
              active_or_frozenY := fun B hB ↦ by
                simp only [DY', Finset.mem_insert, Finset.mem_erase] at hB
                rcases hB with rfl | rfl | ⟨hBW, hBDY⟩
                · exact Or.inl ⟨by simp [freezeY'], hW₁⟩
                · exact Or.inl ⟨by simp [freezeY'], hW₂⟩
                · have hne1 : B ≠ W₁ := fun h ↦ hW1_not_DY (h ▸ hBDY)
                  have hne2 : B ≠ W₂ := fun h ↦ hW2_not_DY (h ▸ hBDY)
                  simp only [freezeY', hne1, hne2, or_self, ↓reduceIte]
                  rcases st.active_or_frozenY B hBDY with ⟨hfn, hBm⟩ |
                      ⟨s, hfs, h1, h2, h3, h4, h5⟩
                  · rw [← ht_cast] at hBm
                    rcases (hmemY B).mp hBm with hEq | ⟨hBs, _, _⟩
                    · exact False.elim (hBW hEq)
                    · exact Or.inl ⟨hfn, hBs⟩
                  · exact Or.inr ⟨s, hfs, h1, by simp [t] at h2 ⊢; omega, h3, h4, h5⟩
              coverX := fun U hU ↦ st.coverX U (ht_cast ▸ (hXeq ▸ hU))
              coverY := fun U hU ↦ by
                by_cases h1 : U = W₁
                · subst h1; exact ⟨U, Finset.mem_insert_self _ _, Subset.rfl⟩
                · by_cases h2 : U = W₂
                  · subst h2
                    exact ⟨U, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), Subset.rfl⟩
                  · have hUcur : U ∈ (S.div t.castSucc).2 := (hmemY U).mpr (Or.inr ⟨hU, h1, h2⟩)
                    obtain ⟨B, hBDY, hUB⟩ := st.coverY U (ht_cast ▸ hUcur)
                    have hBW : B ≠ W := fun hEq ↦ by
                      subst hEq
                      obtain ⟨y, hy⟩ := (S.convex t.succ).2.1.1 U hU
                      rcases Finset.mem_union.mp (hUB hy) with hy1 | hy2
                      · exact Finset.disjoint_left.mp ((S.convex t.succ).2.1.2.1 hU hW₁ h1) hy hy1
                      · exact Finset.disjoint_left.mp ((S.convex t.succ).2.1.2.1 hU hW₂ h2) hy hy2
                    exact ⟨B, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                      (Finset.mem_erase.mpr ⟨hBW, hBDY⟩)), hUB⟩
            }⟩
          · -- FREEZE `W` at step `t`!
            push Not at hsplit
            have hfrz_W : ∀ U ∈ (S.div t.castSucc).1,
                (G.induce (U : Set X) (W : Set Y)).quasiChainNumber ≤ k - 1 := by
              intro U hU
              obtain ⟨A, hADX, hUA⟩ := st.coverX U (ht_cast ▸ hU)
              have hlt := hsplit A hADX
              have hmono := quasiChainNumber_induce_mono G (B₁ := (W : Set Y))
                (Finset.coe_subset.mpr hUA) Subset.rfl
              omega
            let freezeY' (B : Finset Y) := if B = W then some t else st.freezeY B
            refine ⟨{
              DX := st.DX
              DY := st.DY
              birthX := st.birthX
              birthY := st.birthY
              parentX := st.parentX
              parentY := st.parentY
              freezeX := st.freezeX
              freezeY := freezeY'
              convex := st.convex
              topX_mem := st.topX_mem
              topY_mem := st.topY_mem
              bornX_spec := fun A hA s c' hbs ↦ by
                obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.bornX_spec A hA s c' hbs
                exact ⟨h1, by simp only [Fin.val_succ, t] at h2 ⊢; omega, h3, h4, h5, h6, h7⟩
              bornY_spec := fun B hB s c' hbs ↦ by
                obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.bornY_spec B hB s c' hbs
                exact ⟨h1, by simp only [Fin.val_succ, t] at h2 ⊢; omega, h3, h4, h5, h6, h7⟩
              bornX_parent_not_succ := st.bornX_parent_not_succ
              bornY_parent_not_succ := st.bornY_parent_not_succ
              active_or_frozenX := fun A hA ↦ by
                rcases st.active_or_frozenX A hA with ⟨hfn, hAm⟩ |
                    ⟨s, hfs, h1, h2, h3, h4, h5⟩
                · rw [← ht_cast, hXeq] at hAm
                  exact Or.inl ⟨hfn, hAm⟩
                · exact Or.inr ⟨s, hfs, h1, by simp [t] at h2 ⊢; omega, h3, h4, h5⟩
              active_or_frozenY := fun B hB ↦ by
                by_cases hBW : B = W
                · subst hBW
                  exact Or.inr ⟨t, by simp [freezeY'], by simp [t], by simp [t],
                    hW_cur, hW_not_succ, hfrz_W⟩
                · simp only [freezeY', hBW, ↓reduceIte]
                  rcases st.active_or_frozenY B hB with ⟨hfn, hBm⟩ |
                      ⟨s, hfs, h1, h2, h3, h4, h5⟩
                  · rw [← ht_cast] at hBm
                    rcases (hmemY B).mp hBm with hEq | ⟨hBs, _, _⟩
                    · exact False.elim (hBW hEq)
                    · exact Or.inl ⟨hfn, hBs⟩
                  · exact Or.inr ⟨s, hfs, h1, by simp [t] at h2 ⊢; omega, h3, h4, h5⟩
              coverX := fun U hU ↦ st.coverX U (ht_cast ▸ (hXeq ▸ hU))
              coverY := fun U hU ↦ by
                obtain ⟨U', hU', hUU'⟩ := S.step_subset_right t hU
                obtain ⟨B, hBDY, hU'B⟩ := st.coverY U' (ht_cast ▸ hU')
                exact ⟨B, hBDY, hUU'.trans hU'B⟩
            }⟩
        · -- `W ∉ st.DY`
          refine ⟨{
            DX := st.DX
            DY := st.DY
            birthX := st.birthX
            birthY := st.birthY
            parentX := st.parentX
            parentY := st.parentY
            freezeX := st.freezeX
            freezeY := st.freezeY
            convex := st.convex
            topX_mem := st.topX_mem
            topY_mem := st.topY_mem
            bornX_spec := fun A hA s c' hbs ↦ by
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.bornX_spec A hA s c' hbs
              exact ⟨h1, by simp only [Fin.val_succ, t] at h2 ⊢; omega, h3, h4, h5, h6, h7⟩
            bornY_spec := fun B hB s c' hbs ↦ by
              obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := st.bornY_spec B hB s c' hbs
              exact ⟨h1, by simp only [Fin.val_succ, t] at h2 ⊢; omega, h3, h4, h5, h6, h7⟩
            bornX_parent_not_succ := st.bornX_parent_not_succ
            bornY_parent_not_succ := st.bornY_parent_not_succ
            active_or_frozenX := fun A hA ↦ by
              rcases st.active_or_frozenX A hA with ⟨hfn, hAm⟩ |
                  ⟨s, hfs, h1, h2, h3, h4, h5⟩
              · rw [← ht_cast, hXeq] at hAm
                exact Or.inl ⟨hfn, hAm⟩
              · exact Or.inr ⟨s, hfs, h1, by simp [t] at h2 ⊢; omega, h3, h4, h5⟩
            active_or_frozenY := fun B hB ↦ by
              rcases st.active_or_frozenY B hB with ⟨hfn, hBm⟩ |
                  ⟨s, hfs, h1, h2, h3, h4, h5⟩
              · rw [← ht_cast] at hBm
                rcases (hmemY B).mp hBm with hEq | ⟨hBs, _, _⟩
                · exact False.elim (hWDY (by dsimp only [W]; rwa [← hEq]))
                · exact Or.inl ⟨hfn, hBs⟩
              · exact Or.inr ⟨s, hfs, h1, by simp [t] at h2 ⊢; omega, h3, h4, h5⟩
            coverX := fun U hU ↦ st.coverX U (ht_cast ▸ (hXeq ▸ hU))
            coverY := fun U hU ↦ by
              obtain ⟨U', hU', hUU'⟩ := S.step_subset_right t hU
              obtain ⟨B, hBDY, hU'B⟩ := st.coverY U' (ht_cast ▸ hU')
              exact ⟨B, hBDY, hUU'.trans hU'B⟩
          }⟩
  -- Extract final state at `Fin.last S.len`.
  obtain ⟨stEnd⟩ := hbuild (S.len - t₀.1) (by have := t₀.2; omega)
  have hlast_eq : (⟨t₀.1 + (S.len - t₀.1), by have := t₀.2; omega⟩ : Fin (S.len + 1)) =
      Fin.last S.len := Fin.ext (by simp; have := t₀.2; omega)
  rw [hlast_eq] at stEnd
  let freezeXFinal (A : Finset X) : Fin (S.len + 1) :=
    match stEnd.freezeX A with
    | some s => s.castSucc
    | none => Fin.last S.len
  let freezeYFinal (B : Finset Y) : Fin (S.len + 1) :=
    match stEnd.freezeY B with
    | some s => s.castSucc
    | none => Fin.last S.len
  have hbirth_ne : ∀ A ∈ stEnd.DX, ∀ B ∈ stEnd.DY, ∀ tA cA tB cB,
      stEnd.birthX A = some (tA, cA) → stEnd.birthY B = some (tB, cB) → tA ≠ tB := by
    intro A hA B hB tA cA tB cB hbA hbB heq
    subst heq
    have hYeq := (stEnd.bornX_spec A hA tA cA hbA).2.2.2.2.2.2
    have hXeq := (stEnd.bornY_spec B hB tA cB hbB).2.2.2.2.2.2
    rcases S.step_card_left tA with ⟨hc, _⟩ | ⟨_, hc⟩
    · rw [hXeq] at hc; omega
    · rw [hYeq] at hc; omega
  have hfrzX_spec : ∀ A ∈ stEnd.DX,
      t₀ ≤ freezeXFinal A ∧ A ∈ (S.div (freezeXFinal A)).1 ∧
      (∀ W ∈ (S.div (freezeXFinal A)).2,
        (G.induce (A : Set X) (W : Set Y)).quasiChainNumber ≤ k - 1) ∧
      (∀ B ∈ stEnd.DY, ∀ tB cB, stEnd.birthY B = some (tB, cB) →
        tB.1 ≠ (freezeXFinal A).1) := by
    intro A hA
    rcases stEnd.active_or_frozenX A hA with ⟨hfn, hAm⟩ |
        ⟨s, hfs, h1, _, h3, h4, h5⟩
    · have hfx : freezeXFinal A = Fin.last S.len := by simp [freezeXFinal, hfn]
      rw [hfx]
      refine ⟨Fin.le_last t₀, hAm, fun W hW ↦ ?_, fun B hB tB cB _ hEq ↦ by
        simp only [Fin.val_last] at hEq; exact absurd hEq (ne_of_lt tB.2)⟩
      rw [S.end_singletons] at hAm
      obtain ⟨x₀, _, rfl⟩ := Finset.mem_image.mp hAm
      have htwins : (G.induce ({x₀} : Set X) (W : Set Y)).quasiChainNumber ≤ 2 :=
        quasiChainNumber_le_two_of_left_twins fun x₁ x₂ y ↦ by
          have hx : x₁ = x₂ := Subtype.ext
            ((Set.mem_singleton_iff.mp x₁.2).trans (Set.mem_singleton_iff.mp x₂.2).symm)
          rw [hx]
      have hcoe : (({x₀} : Finset X) : Set X) = ({x₀} : Set X) := Finset.coe_singleton x₀
      rw [hcoe]; omega
    · have hfx : freezeXFinal A = s.castSucc := by simp [freezeXFinal, hfs]
      rw [hfx]
      refine ⟨by simpa [Fin.le_def] using h1, h3, h5, fun B hB tB cB hbB hEq ↦ ?_⟩
      have htBs : tB = s := Fin.ext hEq
      subst htBs
      have hXeq := (stEnd.bornY_spec B hB tB cB hbB).2.2.2.2.2.2
      exact h4 (hXeq.symm ▸ h3)
  have hfrzY_spec : ∀ B ∈ stEnd.DY,
      t₀ ≤ freezeYFinal B ∧ B ∈ (S.div (freezeYFinal B)).2 ∧
      (∀ U ∈ (S.div (freezeYFinal B)).1,
        (G.induce (U : Set X) (B : Set Y)).quasiChainNumber ≤ k - 1) ∧
      (∀ A ∈ stEnd.DX, ∀ tA cA, stEnd.birthX A = some (tA, cA) →
        tA.1 ≠ (freezeYFinal B).1) := by
    intro B hB
    rcases stEnd.active_or_frozenY B hB with ⟨hfn, hBm⟩ |
        ⟨s, hfs, h1, _, h3, h4, h5⟩
    · have hfy : freezeYFinal B = Fin.last S.len := by simp [freezeYFinal, hfn]
      rw [hfy]
      refine ⟨Fin.le_last t₀, hBm, fun U hU ↦ ?_, fun A hA tA cA _ hEq ↦ by
        simp only [Fin.val_last] at hEq; exact absurd hEq (ne_of_lt tA.2)⟩
      rw [S.end_singletons] at hBm
      obtain ⟨y₀, _, rfl⟩ := Finset.mem_image.mp hBm
      have htwins : (G.induce (U : Set X) ({y₀} : Set Y)).quasiChainNumber ≤ 2 :=
        quasiChainNumber_le_two_of_right_twins fun x y₁ y₂ ↦ by
          have hy : y₁ = y₂ := Subtype.ext
            ((Set.mem_singleton_iff.mp y₁.2).trans (Set.mem_singleton_iff.mp y₂.2).symm)
          rw [hy]
      have hcoe : (({y₀} : Finset Y) : Set Y) = ({y₀} : Set Y) := Finset.coe_singleton y₀
      rw [hcoe]; omega
    · have hfy : freezeYFinal B = s.castSucc := by simp [freezeYFinal, hfs]
      rw [hfy]
      refine ⟨by simpa [Fin.le_def] using h1, h3, h5, fun A hA tA cA hbA hEq ↦ ?_⟩
      have htAs : tA = s := Fin.ext hEq
      subst htAs
      have hYeq := (stEnd.bornX_spec A hA tA cA hbA).2.2.2.2.2.2
      exact h4 (hYeq.symm ▸ h3)
  -- Pairwise `qch ≤ k - 1` follows by comparing `freezeXFinal A` and `freezeYFinal B`.
  have hpair_qch : ∀ A ∈ stEnd.DX, ∀ B ∈ stEnd.DY,
      (G.induce (A : Set X) (B : Set Y)).quasiChainNumber ≤ k - 1 := by
    intro A hA B hB
    by_cases hle : freezeXFinal A ≤ freezeYFinal B
    · obtain ⟨_, _, hfrzA, _⟩ := hfrzX_spec A hA
      have hB_in_fy : B ∈ (S.div (freezeYFinal B)).2 := (hfrzY_spec B hB).2.1
      obtain ⟨W, ⟨hW, hBW⟩, _⟩ := S.exists_unique_superset_right hle hB_in_fy
      exact (quasiChainNumber_induce_mono G Subset.rfl (Finset.coe_subset.mpr hBW)).trans
        (hfrzA W hW)
    · have hle' : freezeYFinal B ≤ freezeXFinal A := le_of_not_ge hle
      obtain ⟨_, _, hfrzB, _⟩ := hfrzY_spec B hB
      have hA_in_fx : A ∈ (S.div (freezeXFinal A)).1 := (hfrzX_spec A hA).2.1
      obtain ⟨U, ⟨hU, hAU⟩, _⟩ := S.exists_unique_superset_left hle' hA_in_fx
      exact (quasiChainNumber_induce_mono G (Finset.coe_subset.mpr hAU) Subset.rfl).trans
        (hfrzB U hU)
  exact ⟨{
    DX := stEnd.DX
    DY := stEnd.DY
    convex := stEnd.convex
    pair_qch_le := hpair_qch
    birthX := stEnd.birthX
    birthY := stEnd.birthY
    parentX := stEnd.parentX
    parentY := stEnd.parentY
    freezeX := freezeXFinal
    freezeY := freezeYFinal
    topX_mem := stEnd.topX_mem
    topY_mem := stEnd.topY_mem
    bornX_spec := fun A hA t c hb ↦ by
      obtain ⟨h1, _, h3, h4, h5, h6, h7⟩ := stEnd.bornX_spec A hA t c hb
      exact ⟨h1, h3, h4, h5, h6, h7⟩
    bornY_spec := fun B hB t c hb ↦ by
      obtain ⟨h1, _, h3, h4, h5, h6, h7⟩ := stEnd.bornY_spec B hB t c hb
      exact ⟨h1, h3, h4, h5, h6, h7⟩
    birth_ne := hbirth_ne
    bornX_parent_not_succ := stEnd.bornX_parent_not_succ
    bornY_parent_not_succ := stEnd.bornY_parent_not_succ
    freezeX_spec := hfrzX_spec
    freezeY_spec := hfrzY_spec
  }⟩

end Freeze

end ColoredBipartiteGraph

end PaperLib.SimpleGraph
