module

public import PaperLib.ModelTheory.Interpretation.HodgesGadgetGraph

/-!
# Hodges's Structure-Coding Graph and Bipartite Parity

This module constructs Hodges's degree-calibrated structure-coding simple graph
`structureCodingGraph L M` on `StructureCodingVertex L M` for any `L`-structure `M` over a finite
first-order language `L`, establishes injectivity of the gadget neighbor enumerations and the
exact-degree realization equivalences on non-element vertices, and proves that the subgraph outside
the domain triangle-helper vertices alternates Boolean parity (`vertexParity_ne_of_adj_nonElem`).

## Main declarations

- `FirstOrder.Language.nonElemDeg`, `FirstOrder.Language.nonElemNeighbor`,
  `FirstOrder.Language.structureCodingGraph`: explicit finite degrees, neighbor enumerations, and
  Hodges's structure-coding simple graph on `StructureCodingVertex L M`.
- `FirstOrder.Language.structureCodingGraph_adj_nonElem_left`,
  `FirstOrder.Language.structureCodingGraph_adj_elem_left`,
  `FirstOrder.Language.not_structureCodingGraph_adj_elem_elem`,
  `FirstOrder.Language.injective_nonElemNeighbor`: adjacency characterizations and injectivity of
  the gadget neighbor enumerations.
- `FirstOrder.Language.realize_graphHasAtLeastNeighborsFormula_nonElem_iff`,
  `FirstOrder.Language.realize_graphHasExactNeighborsFormula_nonElem_iff`: first-order degree
  formula realizations at non-element vertices.
- `FirstOrder.Language.coreParity`, `FirstOrder.Language.vertexParity`,
  `FirstOrder.Language.isTriHelper`, `FirstOrder.Language.vertexParity_ne_of_adj_nonElem`:
  bipartite parity invariant outside the domain triangle helpers.
-/

@[expose] public section

section HodgesCodingGraph

/- Explicit universe parameters `u u₁ u₂` allow `StructureCodingVertex L M : Type u` to inhabit the
same universe `u` as `M : Type u` while keeping `L : Language.{u₁, u₂}` universe-polymorphic. -/
universe u u₁ u₂

open FirstOrder

namespace FirstOrder.Language

private lemma injective_fin_cases {α : Type*} {n : ℕ} {a : α} {f : Fin n → α}
    (ha : ∀ i, a ≠ f i) (hf : Function.Injective f) :
    Function.Injective (Fin.cases a f) :=
  Fin.cases (Fin.cases (fun _ ↦ rfl) fun j₀ h ↦ (ha j₀ h).elim) fun i₀ ↦
    Fin.cases (fun h ↦ (ha i₀ h.symm).elim) fun _ h ↦ congrArg Fin.succ (hf h)

/-- An element `x` lies in the range of `Fin.cases a f` if and only if `a = x` or `f i = x` for
some `i : Fin n`. -/
theorem _root_.Fin.exists_cases_eq_iff {α : Type*} {n : ℕ} (a : α) (f : Fin n → α) (x : α) :
    (∃ i : Fin (n + 1), Fin.cases a f i = x) ↔ a = x ∨ ∃ i : Fin n, f i = x := by
  constructor
  · rintro ⟨i, rfl⟩
    exact Fin.cases (Or.inl rfl) (fun j ↦ Or.inr ⟨j, rfl⟩) i
  · rintro (rfl | ⟨i, rfl⟩)
    · exact ⟨0, rfl⟩
    · exact ⟨i.succ, rfl⟩

variable {L : Language.{u₁, u₂}} {M : Type u} [L.Structure M]
variable [Finite (Σ l, L.Functions l)] [Finite (Σ l, L.Relations l)]

/-- Exact finite degree of each non-element vertex `v : NonElemVertex L M` in
`structureCodingGraph L M`. -/
def nonElemDeg : NonElemVertex L M → ℕ
  | .core (.elemTri₁ _) => 2
  | .core (.elemTri₂ _) => 2
  | .core (.funHub t) => t.1.2.1 + 2
  | .core (.funSymTag t) => 4 * t.1.1 + 5
  | .core (.funOutConn _) => 4
  | .core (.funInConn _ i) => 2 * i.1 + 6
  | .core (.relHub t) => t.1.2.1 + 2
  | .core (.relHubPad _) => 2
  | .core (.relSymTag t) => 4 * t.1.1 + 7
  | .core (.relConn _ i) => 2 * i.1 + 6
  | .elemLeaf _ => 1
  | .coreLeaf _ _ => 1
  | .pad _ => 0

/-- Finite degree of `.core (.elemTri₁ a)` in `structureCodingGraph L M` is `2`. -/
@[simp, grind =]
theorem nonElemDeg_core_elemTri₁ (a : M) : nonElemDeg (L := L) (.core (.elemTri₁ a)) = 2 := rfl

/-- Finite degree of `.core (.elemTri₂ a)` in `structureCodingGraph L M` is `2`. -/
@[simp, grind =]
theorem nonElemDeg_core_elemTri₂ (a : M) : nonElemDeg (L := L) (.core (.elemTri₂ a)) = 2 := rfl

/-- Finite degree of `.core (.funHub t)` in `structureCodingGraph L M` is `t.1.2.1 + 2`. -/
@[simp, grind =]
theorem nonElemDeg_core_funHub (t : FunWitness L M) :
    nonElemDeg (.core (.funHub t)) = t.1.2.1 + 2 := rfl

/-- Finite degree of `.core (.funSymTag t)` in `structureCodingGraph L M` is `4 * t.1.1 + 5`. -/
@[simp, grind =]
theorem nonElemDeg_core_funSymTag (t : FunWitness L M) :
    nonElemDeg (.core (.funSymTag t)) = 4 * t.1.1 + 5 := rfl

/-- Finite degree of `.core (.funOutConn t)` in `structureCodingGraph L M` is `4`. -/
@[simp, grind =]
theorem nonElemDeg_core_funOutConn (t : FunWitness L M) :
    nonElemDeg (.core (.funOutConn t)) = 4 := rfl

/-- Finite degree of `.core (.funInConn t i)` in `structureCodingGraph L M` is `2 * i.1 + 6`. -/
@[simp, grind =]
theorem nonElemDeg_core_funInConn (t : FunWitness L M) (i : Fin t.1.2.1) :
    nonElemDeg (.core (.funInConn t i)) = 2 * i.1 + 6 := rfl

/-- Finite degree of `.core (.relHub t)` in `structureCodingGraph L M` is `t.1.2.1 + 2`. -/
@[simp, grind =]
theorem nonElemDeg_core_relHub (t : RelWitness L M) :
    nonElemDeg (.core (.relHub t)) = t.1.2.1 + 2 := rfl

/-- Finite degree of `.core (.relHubPad t)` in `structureCodingGraph L M` is `2`. -/
@[simp, grind =]
theorem nonElemDeg_core_relHubPad (t : RelWitness L M) :
    nonElemDeg (.core (.relHubPad t)) = 2 := rfl

/-- Finite degree of `.core (.relSymTag t)` in `structureCodingGraph L M` is `4 * t.1.1 + 7`. -/
@[simp, grind =]
theorem nonElemDeg_core_relSymTag (t : RelWitness L M) :
    nonElemDeg (.core (.relSymTag t)) = 4 * t.1.1 + 7 := rfl

/-- Finite degree of `.core (.relConn t i)` in `structureCodingGraph L M` is `2 * i.1 + 6`. -/
@[simp, grind =]
theorem nonElemDeg_core_relConn (t : RelWitness L M) (i : Fin t.1.2.1) :
    nonElemDeg (.core (.relConn t i)) = 2 * i.1 + 6 := rfl

/-- Finite degree of `.elemLeaf a` in `structureCodingGraph L M` is `1`. -/
@[simp, grind =] theorem nonElemDeg_elemLeaf (a : M) : nonElemDeg (L := L) (.elemLeaf a) = 1 := rfl

/-- Finite degree of `.coreLeaf v j` in `structureCodingGraph L M` is `1`. -/
@[simp, grind =]
theorem nonElemDeg_coreLeaf (v : CoreVertex L M) (j : Fin (coreLeafCount v)) :
    nonElemDeg (.coreLeaf v j) = 1 := rfl

/-- Finite degree of isolated padding vertex `.pad n` in `structureCodingGraph L M` is `0`. -/
@[simp, grind =] theorem nonElemDeg_pad (n : ℕ) : nonElemDeg (L := L) (M := M) (.pad n) = 0 := rfl

/-- Enumeration of the `nonElemDeg v` neighbors of a non-element vertex `v : NonElemVertex L M` in
`structureCodingGraph L M`. -/
def nonElemNeighbor : (v : NonElemVertex L M) → Fin (nonElemDeg v) → StructureCodingVertex L M
  | .core (.elemTri₁ a) => Fin.cases (.elem a) (fun _ : Fin 1 ↦ .nonElem (.core (.elemTri₂ a)))
  | .core (.elemTri₂ a) => Fin.cases (.elem a) (fun _ : Fin 1 ↦ .nonElem (.core (.elemTri₁ a)))
  | .core (.funHub t) =>
    Fin.cases (.nonElem (.core (.funSymTag t))) (Fin.cases (.nonElem (.core (.funOutConn t)))
      (fun i : Fin t.1.2.1 ↦ .nonElem (.core (.funInConn t i))))
  | .core (.funSymTag t) =>
    Fin.cases (.nonElem (.core (.funHub t)))
      (fun j : Fin (4 * t.1.1 + 4) ↦ .nonElem (.coreLeaf (.funSymTag t) j))
  | .core (.funOutConn t) =>
    Fin.cases (.nonElem (.core (.funHub t)))
      (Fin.cases (.elem t.1.2.2.2) (fun j : Fin 2 ↦ .nonElem (.coreLeaf (.funOutConn t) j)))
  | .core (.funInConn t i) =>
    Fin.cases (.nonElem (.core (.funHub t))) (Fin.cases (.elem (t.1.2.2.1 i))
      (fun j : Fin (2 * i.1 + 4) ↦ .nonElem (.coreLeaf (.funInConn t i) j)))
  | .core (.relHub t) =>
    Fin.cases (.nonElem (.core (.relSymTag t))) (Fin.cases (.nonElem (.core (.relHubPad t)))
      (fun i : Fin t.1.2.1 ↦ .nonElem (.core (.relConn t i))))
  | .core (.relHubPad t) =>
    Fin.cases (.nonElem (.core (.relHub t)))
      (fun j : Fin 1 ↦ .nonElem (.coreLeaf (.relHubPad t) j))
  | .core (.relSymTag t) =>
    Fin.cases (.nonElem (.core (.relHub t)))
      (fun j : Fin (4 * t.1.1 + 6) ↦ .nonElem (.coreLeaf (.relSymTag t) j))
  | .core (.relConn t i) =>
    Fin.cases (.nonElem (.core (.relHub t))) (Fin.cases (.elem (t.1.2.2 i))
      (fun j : Fin (2 * i.1 + 4) ↦ .nonElem (.coreLeaf (.relConn t i) j)))
  | .elemLeaf a => fun _ : Fin 1 ↦ .elem a
  | .coreLeaf v _ => fun _ : Fin 1 ↦ .nonElem (.core v)
  | .pad _ => Fin.elim0

/-- Neighbor enumeration of `.core (.elemTri₁ a)`. -/
theorem nonElemNeighbor_core_elemTri₁ (a : M) :
    nonElemNeighbor (L := L) (.core (.elemTri₁ a)) =
      Fin.cases (.elem a) (fun _ : Fin 1 ↦ .nonElem (.core (.elemTri₂ a))) := rfl

/-- Neighbor enumeration of `.core (.elemTri₂ a)`. -/
theorem nonElemNeighbor_core_elemTri₂ (a : M) :
    nonElemNeighbor (L := L) (.core (.elemTri₂ a)) =
      Fin.cases (.elem a) (fun _ : Fin 1 ↦ .nonElem (.core (.elemTri₁ a))) := rfl

/-- Neighbor enumeration of `.core (.funHub t)`. -/
@[simp]
theorem nonElemNeighbor_core_funHub (t : FunWitness L M) :
    nonElemNeighbor (.core (.funHub t)) =
      Fin.cases (.nonElem (.core (.funSymTag t))) (Fin.cases (.nonElem (.core (.funOutConn t)))
        (fun i : Fin t.1.2.1 ↦ .nonElem (.core (.funInConn t i)))) := rfl

/-- Neighbor enumeration of `.core (.funSymTag t)`. -/
@[simp]
theorem nonElemNeighbor_core_funSymTag (t : FunWitness L M) :
    nonElemNeighbor (.core (.funSymTag t)) =
      Fin.cases (.nonElem (.core (.funHub t)))
        (fun j : Fin (4 * t.1.1 + 4) ↦ .nonElem (.coreLeaf (.funSymTag t) j)) := rfl

/-- Neighbor enumeration of `.core (.funOutConn t)`. -/
@[simp]
theorem nonElemNeighbor_core_funOutConn (t : FunWitness L M) :
    nonElemNeighbor (.core (.funOutConn t)) =
      Fin.cases (.nonElem (.core (.funHub t)))
        (Fin.cases (.elem t.1.2.2.2) (fun j : Fin 2 ↦ .nonElem (.coreLeaf (.funOutConn t) j))) :=
  rfl

/-- Neighbor enumeration of `.core (.funInConn t i)`. -/
@[simp]
theorem nonElemNeighbor_core_funInConn (t : FunWitness L M) (i : Fin t.1.2.1) :
    nonElemNeighbor (.core (.funInConn t i)) =
      Fin.cases (.nonElem (.core (.funHub t))) (Fin.cases (.elem (t.1.2.2.1 i))
        (fun j : Fin (2 * i.1 + 4) ↦ .nonElem (.coreLeaf (.funInConn t i) j))) := rfl

/-- Neighbor enumeration of `.core (.relHub t)`. -/
@[simp]
theorem nonElemNeighbor_core_relHub (t : RelWitness L M) :
    nonElemNeighbor (.core (.relHub t)) =
      Fin.cases (.nonElem (.core (.relSymTag t))) (Fin.cases (.nonElem (.core (.relHubPad t)))
        (fun i : Fin t.1.2.1 ↦ .nonElem (.core (.relConn t i)))) := rfl

/-- Neighbor enumeration of `.core (.relHubPad t)`. -/
@[simp]
theorem nonElemNeighbor_core_relHubPad (t : RelWitness L M) :
    nonElemNeighbor (.core (.relHubPad t)) =
      Fin.cases (.nonElem (.core (.relHub t)))
        (fun j : Fin 1 ↦ .nonElem (.coreLeaf (.relHubPad t) j)) := rfl

/-- Neighbor enumeration of `.core (.relSymTag t)`. -/
@[simp]
theorem nonElemNeighbor_core_relSymTag (t : RelWitness L M) :
    nonElemNeighbor (.core (.relSymTag t)) =
      Fin.cases (.nonElem (.core (.relHub t)))
        (fun j : Fin (4 * t.1.1 + 6) ↦ .nonElem (.coreLeaf (.relSymTag t) j)) := rfl

/-- Neighbor enumeration of `.core (.relConn t i)`. -/
@[simp]
theorem nonElemNeighbor_core_relConn (t : RelWitness L M) (i : Fin t.1.2.1) :
    nonElemNeighbor (.core (.relConn t i)) =
      Fin.cases (.nonElem (.core (.relHub t))) (Fin.cases (.elem (t.1.2.2 i))
        (fun j : Fin (2 * i.1 + 4) ↦ .nonElem (.coreLeaf (.relConn t i) j))) := rfl

/-- Neighbor enumeration of `.elemLeaf a`. -/
@[simp]
theorem nonElemNeighbor_elemLeaf (a : M) :
    nonElemNeighbor (L := L) (.elemLeaf a) = fun _ : Fin 1 ↦ .elem a := rfl

/-- Neighbor enumeration of `.coreLeaf v j`. -/
@[simp]
theorem nonElemNeighbor_coreLeaf (v : CoreVertex L M) (j : Fin (coreLeafCount v)) :
    nonElemNeighbor (.coreLeaf v j) = fun _ : Fin 1 ↦ .nonElem (.core v) := rfl

/-- Neighbor enumeration of `.pad n`. -/
@[simp]
theorem nonElemNeighbor_pad (n : ℕ) :
    nonElemNeighbor (L := L) (M := M) (.pad n) = Fin.elim0 := rfl

private lemma structureCodingGraph_symm :
    Std.Symm (fun x y : StructureCodingVertex L M ↦
      match x with
      | .nonElem v => ∃ i : Fin (nonElemDeg v), nonElemNeighbor v i = y
      | .elem a =>
        match y with
        | .nonElem v => ∃ i : Fin (nonElemDeg v), nonElemNeighbor v i = .elem a
        | .elem _ => False) :=
  ⟨fun x y h ↦ by
    rcases x with a | v <;> rcases y with b | w
    · exact h.elim
    · exact h
    · exact h
    · rcases v with ⟨a | a | t | t | t | ⟨t, i⟩ | t | t | t | ⟨t, i⟩⟩ | a | ⟨v, j⟩ | n <;>
        simp only [nonElemDeg_core_elemTri₁, nonElemDeg_core_elemTri₂, nonElemDeg_core_funHub,
          nonElemDeg_core_funSymTag, nonElemDeg_core_funOutConn, nonElemDeg_core_funInConn,
          nonElemDeg_core_relHub, nonElemDeg_core_relHubPad, nonElemDeg_core_relSymTag,
          nonElemDeg_core_relConn, nonElemDeg_elemLeaf, nonElemDeg_coreLeaf, nonElemDeg_pad,
          nonElemNeighbor_core_elemTri₁, nonElemNeighbor_core_elemTri₂,
          nonElemNeighbor_core_funHub, nonElemNeighbor_core_funSymTag,
          nonElemNeighbor_core_funOutConn, nonElemNeighbor_core_funInConn,
          nonElemNeighbor_core_relHub, nonElemNeighbor_core_relHubPad,
          nonElemNeighbor_core_relSymTag, nonElemNeighbor_core_relConn, nonElemNeighbor_elemLeaf,
          nonElemNeighbor_coreLeaf, nonElemNeighbor_pad, Fin.exists_cases_eq_iff,
          Fin.exists_fin_one, Fin.exists_fin_zero, StructureCodingVertex.nonElem.injEq] at h
      · rcases h with h | rfl; · nomatch h
        exact ⟨(1 : Fin 2), rfl⟩
      · rcases h with h | rfl; · nomatch h
        exact ⟨(1 : Fin 2), rfl⟩
      · rcases h with rfl | rfl | ⟨i, rfl⟩ <;> simp [Fin.exists_cases_eq_iff]
      · rcases h with rfl | ⟨j, rfl⟩ <;> simp [Fin.exists_cases_eq_iff]
      · rcases h with rfl | h | ⟨j, rfl⟩
        · simp [Fin.exists_cases_eq_iff]
        · nomatch h
        · simp
      · rcases h with rfl | h | ⟨j, rfl⟩
        · simp only [nonElemDeg_core_funHub, nonElemNeighbor_core_funHub, Fin.exists_cases_eq_iff]
          exact Or.inr (Or.inr ⟨i, rfl⟩)
        · nomatch h
        · simp
      · rcases h with rfl | rfl | ⟨i, rfl⟩ <;> simp [Fin.exists_cases_eq_iff]
      · rcases h with rfl | ⟨j, rfl⟩ <;> simp [Fin.exists_cases_eq_iff]
      · rcases h with rfl | ⟨j, rfl⟩ <;> simp [Fin.exists_cases_eq_iff]
      · rcases h with rfl | h | ⟨j, rfl⟩
        · simp only [nonElemDeg_core_relHub, nonElemNeighbor_core_relHub, Fin.exists_cases_eq_iff]
          exact Or.inr (Or.inr ⟨i, rfl⟩)
        · nomatch h
        · simp
      · nomatch h
      · subst h
        rcases v with a | a | t | t | t | ⟨t, i⟩ | t | t | t | ⟨t, i⟩
        · exact Fin.elim0 j
        · exact Fin.elim0 j
        · exact Fin.elim0 j
        · simp only [nonElemDeg_core_funSymTag, nonElemNeighbor_core_funSymTag,
            Fin.exists_cases_eq_iff]
          exact Or.inr ⟨j, rfl⟩
        · simp only [nonElemDeg_core_funOutConn, nonElemNeighbor_core_funOutConn,
            Fin.exists_cases_eq_iff]
          exact Or.inr (Or.inr ⟨j, rfl⟩)
        · simp only [nonElemDeg_core_funInConn, nonElemNeighbor_core_funInConn,
            Fin.exists_cases_eq_iff]
          exact Or.inr (Or.inr ⟨j, rfl⟩)
        · exact Fin.elim0 j
        · simp only [nonElemDeg_core_relHubPad, nonElemNeighbor_core_relHubPad,
            Fin.exists_cases_eq_iff]
          exact Or.inr ⟨j, rfl⟩
        · simp only [nonElemDeg_core_relSymTag, nonElemNeighbor_core_relSymTag,
            Fin.exists_cases_eq_iff]
          exact Or.inr ⟨j, rfl⟩
        · simp only [nonElemDeg_core_relConn, nonElemNeighbor_core_relConn,
            Fin.exists_cases_eq_iff]
          exact Or.inr (Or.inr ⟨j, rfl⟩)⟩

private lemma structureCodingGraph_loopless :
    Std.Irrefl (fun x y : StructureCodingVertex L M ↦
      match x with
      | .nonElem v => ∃ i : Fin (nonElemDeg v), nonElemNeighbor v i = y
      | .elem a =>
        match y with
        | .nonElem v => ∃ i : Fin (nonElemDeg v), nonElemNeighbor v i = .elem a
        | .elem _ => False) :=
  ⟨fun x ↦ by
    rcases x with a | ⟨⟨a | a | t | t | t | ⟨t, i⟩ | t | t | t | ⟨t, i⟩⟩ | a | ⟨v, j⟩ | n⟩ <;>
      simp only [nonElemDeg_core_elemTri₁, nonElemDeg_core_elemTri₂, nonElemDeg_core_funHub,
        nonElemDeg_core_funSymTag, nonElemDeg_core_funOutConn, nonElemDeg_core_funInConn,
        nonElemDeg_core_relHub, nonElemDeg_core_relHubPad, nonElemDeg_core_relSymTag,
        nonElemDeg_core_relConn, nonElemDeg_elemLeaf, nonElemDeg_coreLeaf, nonElemDeg_pad,
        nonElemNeighbor_core_elemTri₁, nonElemNeighbor_core_elemTri₂, nonElemNeighbor_core_funHub,
        nonElemNeighbor_core_funSymTag, nonElemNeighbor_core_funOutConn,
        nonElemNeighbor_core_funInConn, nonElemNeighbor_core_relHub,
        nonElemNeighbor_core_relHubPad, nonElemNeighbor_core_relSymTag,
        nonElemNeighbor_core_relConn, nonElemNeighbor_elemLeaf, nonElemNeighbor_coreLeaf,
        nonElemNeighbor_pad, Fin.exists_cases_eq_iff, Fin.exists_fin_one, Fin.exists_fin_zero,
        StructureCodingVertex.nonElem.injEq] <;>
      rintro (h | h) <;> nomatch h⟩

variable (L M) in
/-- Hodges's structure-coding simple graph on `StructureCodingVertex L M` encoding an
`L`-structure `M` in a finite language `L`. -/
def structureCodingGraph : SimpleGraph (StructureCodingVertex L M) where
  Adj x y :=
    match x with
    | .nonElem v => ∃ i : Fin (nonElemDeg v), nonElemNeighbor v i = y
    | .elem a =>
      match y with
      | .nonElem v => ∃ i : Fin (nonElemDeg v), nonElemNeighbor v i = .elem a
      | .elem _ => False
  symm := by exact structureCodingGraph_symm
  loopless := by exact structureCodingGraph_loopless

/-- In `structureCodingGraph L M`, a non-element vertex `.nonElem v` is adjacent to `y` if and
only if `nonElemNeighbor v i = y` for some `i : Fin (nonElemDeg v)`. -/
@[grind =]
theorem structureCodingGraph_adj_nonElem_left (v : NonElemVertex L M)
    (y : StructureCodingVertex L M) :
    (structureCodingGraph L M).Adj (.nonElem v) y ↔
      ∃ i : Fin (nonElemDeg v), nonElemNeighbor v i = y :=
  Iff.rfl

/-- In `structureCodingGraph L M`, an element vertex `.elem a` is adjacent to `.nonElem v` if and
only if `nonElemNeighbor v i = .elem a` for some `i : Fin (nonElemDeg v)`. -/
@[grind =]
theorem structureCodingGraph_adj_elem_left (a : M) (v : NonElemVertex L M) :
    (structureCodingGraph L M).Adj (.elem a) (.nonElem v) ↔
      ∃ i : Fin (nonElemDeg v), nonElemNeighbor v i = .elem a :=
  Iff.rfl

/-- No two element vertices `.elem a` and `.elem b` are adjacent in
`structureCodingGraph L M`. -/
@[simp]
theorem not_structureCodingGraph_adj_elem_elem (a b : M) :
    ¬ (structureCodingGraph L M).Adj (.elem a) (.elem b) :=
  id

/-- For every non-element vertex `v : NonElemVertex L M`, the neighbor enumeration
`nonElemNeighbor v : Fin (nonElemDeg v) → StructureCodingVertex L M` is injective. -/
theorem injective_nonElemNeighbor (v : NonElemVertex L M) :
    Function.Injective (nonElemNeighbor v) := by
  rcases v with ⟨a | a | t | t | t | ⟨t, i⟩ | t | t | t | ⟨t, i⟩⟩ | a | ⟨v, j⟩ | m
  · exact injective_fin_cases (by simp) (fun x y _ ↦ Subsingleton.elim x y)
  · exact injective_fin_cases (by simp) (fun x y _ ↦ Subsingleton.elim x y)
  · refine injective_fin_cases (fun k ↦ by refine Fin.cases (by simp) (by simp) k) ?_
    exact injective_fin_cases (by simp)
      (fun _ _ h ↦ by injection h with h; injection h with h; injection h with _ h)
  · exact injective_fin_cases (by simp) (fun _ _ h ↦ by injection h with h; injection h)
  · refine injective_fin_cases (fun k ↦ by refine Fin.cases (by simp) (by simp) k) ?_
    exact injective_fin_cases (by simp) (fun _ _ h ↦ by injection h with h; injection h)
  · refine injective_fin_cases (fun k ↦ by refine Fin.cases (by simp) (by simp) k) ?_
    exact injective_fin_cases (by simp) (fun _ _ h ↦ by injection h with h; injection h)
  · refine injective_fin_cases (fun k ↦ by refine Fin.cases (by simp) (by simp) k) ?_
    exact injective_fin_cases (by simp)
      (fun _ _ h ↦ by injection h with h; injection h with h; injection h with _ h)
  · exact injective_fin_cases (by simp) (fun _ _ h ↦ by injection h with h; injection h)
  · exact injective_fin_cases (by simp) (fun _ _ h ↦ by injection h with h; injection h)
  · refine injective_fin_cases (fun k ↦ by refine Fin.cases (by simp) (by simp) k) ?_
    exact injective_fin_cases (by simp) (fun _ _ h ↦ by injection h with h; injection h)
  · exact fun (x y : Fin 1) _ ↦ Subsingleton.elim x y
  · exact fun (x y : Fin 1) _ ↦ Subsingleton.elim x y
  · exact fun i ↦ Fin.elim0 i

/-- A non-element vertex `.nonElem v` realizes `graphHasAtLeastNeighborsFormula n` in
`structureCodingGraph L M` if and only if `n ≤ nonElemDeg v`. -/
@[simp]
theorem realize_graphHasAtLeastNeighborsFormula_nonElem_iff (n : ℕ) (v : NonElemVertex L M) :
    @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphHasAtLeastNeighborsFormula n) (fun _ ↦ .nonElem v) ↔ n ≤ nonElemDeg v := by
  have hinj := injective_nonElemNeighbor v
  rw [realize_graphHasAtLeastNeighborsFormula_iff]
  constructor
  · rintro ⟨u, hu⟩
    have hex : ∀ i : Fin n, ∃ j : Fin (nonElemDeg v), nonElemNeighbor v j = (u i).1 :=
      fun i ↦ (u i).2
    choose g hg using hex
    have hginj : Function.Injective g := fun i₁ i₂ h ↦
      hu (Subtype.ext ((hg i₁).symm.trans (by rw [h, hg i₂])))
    simpa using Fintype.card_le_of_injective g hginj
  · intro h
    refine ⟨fun i ↦ ⟨nonElemNeighbor v (Fin.castLE h i), ⟨Fin.castLE h i, rfl⟩⟩,
      fun i₁ i₂ heq ↦ ?_⟩
    exact (Fin.castLE_injective h) (hinj (congrArg Subtype.val heq))

/-- A non-element vertex `.nonElem v` realizes `graphHasExactNeighborsFormula n` in
`structureCodingGraph L M` if and only if `nonElemDeg v = n`. -/
@[simp]
theorem realize_graphHasExactNeighborsFormula_nonElem_iff (n : ℕ) (v : NonElemVertex L M) :
    @Formula.Realize Language.graph _ (structureCodingGraph L M).structure _
      (graphHasExactNeighborsFormula n) (fun _ ↦ .nonElem v) ↔ nonElemDeg v = n := by
  let _ := (structureCodingGraph L M).structure
  rw [graphHasExactNeighborsFormula_def]
  simp only [Formula.realize_inf, Formula.realize_not,
    realize_graphHasAtLeastNeighborsFormula_nonElem_iff]
  omega

/-- Bipartite parity of core gadget vertices outside the domain triangles. -/
def coreParity : CoreVertex L M → Bool
  | .elemTri₁ _ => true
  | .elemTri₂ _ => true
  | .funHub _ => false
  | .funSymTag _ => true
  | .funOutConn _ => true
  | .funInConn _ _ => true
  | .relHub _ => false
  | .relHubPad _ => true
  | .relSymTag _ => true
  | .relConn _ _ => true

/-- Bipartite parity of `.elemTri₁ a` is `true`. -/
@[simp, grind =]
theorem coreParity_elemTri₁ (a : M) : coreParity (L := L) (.elemTri₁ a) = true := rfl

/-- Bipartite parity of `.elemTri₂ a` is `true`. -/
@[simp, grind =]
theorem coreParity_elemTri₂ (a : M) : coreParity (L := L) (.elemTri₂ a) = true := rfl

/-- Bipartite parity of `.funHub t` is `false`. -/
@[simp, grind =]
theorem coreParity_funHub (t : FunWitness L M) : coreParity (.funHub t) = false := rfl

/-- Bipartite parity of `.funSymTag t` is `true`. -/
@[simp, grind =]
theorem coreParity_funSymTag (t : FunWitness L M) : coreParity (.funSymTag t) = true := rfl

/-- Bipartite parity of `.funOutConn t` is `true`. -/
@[simp, grind =]
theorem coreParity_funOutConn (t : FunWitness L M) : coreParity (.funOutConn t) = true := rfl

/-- Bipartite parity of `.funInConn t i` is `true`. -/
@[simp, grind =]
theorem coreParity_funInConn (t : FunWitness L M) (i : Fin t.1.2.1) :
    coreParity (.funInConn t i) = true := rfl

/-- Bipartite parity of `.relHub t` is `false`. -/
@[simp, grind =]
theorem coreParity_relHub (t : RelWitness L M) : coreParity (.relHub t) = false := rfl

/-- Bipartite parity of `.relHubPad t` is `true`. -/
@[simp, grind =]
theorem coreParity_relHubPad (t : RelWitness L M) : coreParity (.relHubPad t) = true := rfl

/-- Bipartite parity of `.relSymTag t` is `true`. -/
@[simp, grind =]
theorem coreParity_relSymTag (t : RelWitness L M) : coreParity (.relSymTag t) = true := rfl

/-- Bipartite parity of `.relConn t i` is `true`. -/
@[simp, grind =]
theorem coreParity_relConn (t : RelWitness L M) (i : Fin t.1.2.1) :
    coreParity (.relConn t i) = true := rfl

/-- Bipartite parity of vertices in `StructureCodingVertex L M` outside the triangle helpers. -/
def vertexParity : StructureCodingVertex L M → Bool
  | .elem _ => false
  | .nonElem (.core v) => coreParity v
  | .nonElem (.elemLeaf _) => true
  | .nonElem (.coreLeaf v _) => !coreParity v
  | .nonElem (.pad _) => false

/-- Bipartite parity of element vertex `.elem a` is `false`. -/
@[simp, grind =] theorem vertexParity_elem (a : M) : vertexParity (L := L) (.elem a) = false := rfl

/-- Bipartite parity of core vertex `.nonElem (.core v)` is `coreParity v`. -/
@[simp, grind =]
theorem vertexParity_nonElem_core (v : CoreVertex L M) :
    vertexParity (.nonElem (.core v)) = coreParity v := rfl

/-- Bipartite parity of `.nonElem (.elemLeaf a)` is `true`. -/
@[simp, grind =]
theorem vertexParity_nonElem_elemLeaf (a : M) :
    vertexParity (L := L) (.nonElem (.elemLeaf a)) = true := rfl

/-- Bipartite parity of `.nonElem (.coreLeaf v j)` is `!coreParity v`. -/
@[simp, grind =]
theorem vertexParity_nonElem_coreLeaf (v : CoreVertex L M) (j : Fin (coreLeafCount v)) :
    vertexParity (.nonElem (.coreLeaf v j)) = !coreParity v := rfl

/-- Bipartite parity of isolated padding vertex `.nonElem (.pad n)` is `false`. -/
@[simp, grind =]
theorem vertexParity_nonElem_pad (n : ℕ) :
    vertexParity (L := L) (M := M) (.nonElem (.pad n)) = false := rfl

/-- Boolean indicator of the triangle helper vertices `.elemTri₁ a` and `.elemTri₂ a`. -/
def isTriHelper : StructureCodingVertex L M → Bool
  | .nonElem (.core (.elemTri₁ _)) => true
  | .nonElem (.core (.elemTri₂ _)) => true
  | _ => false

/-- Domain element `.elem a` is not a triangle helper. -/
@[simp, grind =] theorem isTriHelper_elem (a : M) : isTriHelper (L := L) (.elem a) = false := rfl

/-- Core vertex `.elemTri₁ a` is a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_core_elemTri₁ (a : M) :
    isTriHelper (L := L) (.nonElem (.core (.elemTri₁ a))) = true := rfl

/-- Core vertex `.elemTri₂ a` is a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_core_elemTri₂ (a : M) :
    isTriHelper (L := L) (.nonElem (.core (.elemTri₂ a))) = true := rfl

/-- Function hub `.funHub t` is not a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_core_funHub (t : FunWitness L M) :
    isTriHelper (.nonElem (.core (.funHub t))) = false := rfl

/-- Function symbol tag `.funSymTag t` is not a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_core_funSymTag (t : FunWitness L M) :
    isTriHelper (.nonElem (.core (.funSymTag t))) = false := rfl

/-- Function output connector `.funOutConn t` is not a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_core_funOutConn (t : FunWitness L M) :
    isTriHelper (.nonElem (.core (.funOutConn t))) = false := rfl

/-- Function input connector `.funInConn t i` is not a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_core_funInConn (t : FunWitness L M) (i : Fin t.1.2.1) :
    isTriHelper (.nonElem (.core (.funInConn t i))) = false := rfl

/-- Relation hub `.relHub t` is not a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_core_relHub (t : RelWitness L M) :
    isTriHelper (.nonElem (.core (.relHub t))) = false := rfl

/-- Relation hub pad `.relHubPad t` is not a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_core_relHubPad (t : RelWitness L M) :
    isTriHelper (.nonElem (.core (.relHubPad t))) = false := rfl

/-- Relation symbol tag `.relSymTag t` is not a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_core_relSymTag (t : RelWitness L M) :
    isTriHelper (.nonElem (.core (.relSymTag t))) = false := rfl

/-- Relation argument connector `.relConn t i` is not a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_core_relConn (t : RelWitness L M) (i : Fin t.1.2.1) :
    isTriHelper (.nonElem (.core (.relConn t i))) = false := rfl

/-- Element pendant leaf `.elemLeaf a` is not a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_elemLeaf (a : M) :
    isTriHelper (L := L) (.nonElem (.elemLeaf a)) = false := rfl

/-- Core pendant leaf `.coreLeaf v j` is not a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_coreLeaf (v : CoreVertex L M) (j : Fin (coreLeafCount v)) :
    isTriHelper (.nonElem (.coreLeaf v j)) = false := rfl

/-- Isolated padding vertex `.pad n` is not a triangle helper. -/
@[simp, grind =]
theorem isTriHelper_nonElem_pad (n : ℕ) :
    isTriHelper (L := L) (M := M) (.nonElem (.pad n)) = false := rfl

/-- Every edge of `structureCodingGraph L M` incident to a non-element vertex `.nonElem v` outside
the triangle helpers alternates `vertexParity`. -/
theorem vertexParity_ne_of_adj_nonElem {v : NonElemVertex L M} {y : StructureCodingVertex L M}
    (hv : isTriHelper (.nonElem v) = false) (h : (structureCodingGraph L M).Adj (.nonElem v) y) :
    vertexParity (.nonElem v) ≠ vertexParity y := by
  rcases v with ⟨a | a | t | t | t | ⟨t, i⟩ | t | t | t | ⟨t, i⟩⟩ | a | ⟨v, j⟩ | n
  · nomatch hv
  · nomatch hv
  · simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_funHub,
      nonElemNeighbor_core_funHub, Fin.exists_cases_eq_iff] at h
    rcases h with rfl | rfl | ⟨_, rfl⟩ <;> simp
  · simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_funSymTag,
      nonElemNeighbor_core_funSymTag, Fin.exists_cases_eq_iff] at h
    rcases h with rfl | ⟨_, rfl⟩ <;> simp
  · simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_funOutConn,
      nonElemNeighbor_core_funOutConn, Fin.exists_cases_eq_iff] at h
    rcases h with rfl | rfl | ⟨_, rfl⟩ <;> simp
  · simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_funInConn,
      nonElemNeighbor_core_funInConn, Fin.exists_cases_eq_iff] at h
    rcases h with rfl | rfl | ⟨_, rfl⟩ <;> simp
  · simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_relHub,
      nonElemNeighbor_core_relHub, Fin.exists_cases_eq_iff] at h
    rcases h with rfl | rfl | ⟨_, rfl⟩ <;> simp
  · simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_relHubPad,
      nonElemNeighbor_core_relHubPad, Fin.exists_cases_eq_iff] at h
    rcases h with rfl | ⟨_, rfl⟩ <;> simp
  · simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_relSymTag,
      nonElemNeighbor_core_relSymTag, Fin.exists_cases_eq_iff] at h
    rcases h with rfl | ⟨_, rfl⟩ <;> simp
  · simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_core_relConn,
      nonElemNeighbor_core_relConn, Fin.exists_cases_eq_iff] at h
    rcases h with rfl | rfl | ⟨_, rfl⟩ <;> simp
  · simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_elemLeaf,
      nonElemNeighbor_elemLeaf, Fin.exists_fin_one] at h
    subst h; simp
  · simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_coreLeaf,
      nonElemNeighbor_coreLeaf, Fin.exists_fin_one] at h
    subst h; simp
  · simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_pad,
      nonElemNeighbor_pad, Fin.exists_fin_zero] at h

/-- Non-vacuity and non-tautology witness on any nontrivial `L`-structure `M`: there exist distinct
element vertices `x ≠ y` in `StructureCodingVertex L M` and a vertex `z` such that
`isTriHelper x = false`, `isTriHelper z = true`, `x` and `z` are adjacent in
`structureCodingGraph L M`, and `y` and `z` are not adjacent in `structureCodingGraph L M`. -/
theorem exists_isTriHelper_and_adj_witness_of_nontrivial [Nontrivial M] :
    ∃ x y z : StructureCodingVertex L M,
      x ≠ y ∧ isTriHelper x = false ∧ isTriHelper z = true ∧
        (structureCodingGraph L M).Adj x z ∧ ¬ (structureCodingGraph L M).Adj y z := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  refine ⟨.elem a, .elem b, .nonElem (.core (.elemTri₁ a)),
    fun h ↦ hab (by injection h), rfl, rfl, ⟨(0 : Fin 2), rfl⟩, ?_⟩
  simp only [structureCodingGraph_adj_elem_left, nonElemDeg_core_elemTri₁,
    nonElemNeighbor_core_elemTri₁, Fin.exists_cases_eq_iff, Fin.exists_fin_one]
  rintro (h | h)
  · injection h with hba
    exact hab hba
  · nomatch h

/-- Active hypothesis and non-tautology witness for `vertexParity_ne_of_adj_nonElem` on any
nontrivial `L`-structure `M`: there exist a non-element vertex `v` and distinct vertices `y ≠ y'`
in `StructureCodingVertex L M` such that `isTriHelper (.nonElem v) = false`,
`structureCodingGraph L M` joins `.nonElem v` to `y` (with `vertexParity (.nonElem v) = true` and
`vertexParity y = false`) and does not join `.nonElem v` to `y'`. -/
theorem exists_nonElem_adj_parity_witness_of_nontrivial [Nontrivial M] :
    ∃ (v : NonElemVertex L M) (y y' : StructureCodingVertex L M),
      y ≠ y' ∧ isTriHelper (.nonElem v) = false ∧
        (structureCodingGraph L M).Adj (.nonElem v) y ∧
        ¬ (structureCodingGraph L M).Adj (.nonElem v) y' ∧
        vertexParity (.nonElem v) = true ∧ vertexParity y = false := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne M
  refine ⟨.elemLeaf a, .elem a, .elem b, fun h ↦ hab (by injection h),
    rfl, ⟨(0 : Fin 1), rfl⟩, ?_, rfl, rfl⟩
  simp only [structureCodingGraph_adj_nonElem_left, nonElemDeg_elemLeaf,
    nonElemNeighbor_elemLeaf, Fin.exists_fin_one]
  intro h
  injection h with hab'
  exact hab hab'

end FirstOrder.Language

end HodgesCodingGraph
