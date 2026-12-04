module

public import PaperLib.GroupTheory.Coxeter.ParabolicLattice
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.ENat.Basic
public import Mathlib.GroupTheory.Coxeter.Basic
public import TauCeti.GroupTheory.Coxeter.Graph

import TauCeti.GroupTheory.Coxeter.Geometric.Basic

/-!
# Coxeter Graphs and Automorphism Actions

A **Coxeter graph** (`PaperLib.DiagramGeometry.CoxeterGraph V`) on a vertex type `V` equips `V`
with a symmetric simple graph `toSimpleGraph : SimpleGraph V` and symmetric edge labels
`label : V → V → ℕ∞` satisfying `label u u = 1`, `3 ≤ label u v` along edges, and `label u v = 2`
for distinct nonadjacent vertices. This module develops:

1. **Core structure and label/adjacency API**: `CoxeterGraph`, smart constructor
   `CoxeterGraph.ofLabel`, induced subgraphs `CoxeterGraph.restrict`, and label/adjacency
   characterizations (`adj_iff_label_ne_two`, `adj_iff_three_le_label`, `two_le_label`,
   `not_adj_of_label_eq_two`, `adj_of_three_le_label`).
2. **Equivalence with `CoxeterMatrix`**: `CoxeterGraph.toCoxeterMatrix`,
   `PaperLib.CoxeterMatrix.toCoxeterGraph`, and `CoxeterGraph.coxeterGraphEquivCoxeterMatrix` via
   `ENat.toNat` (sending `⊤` to `0`).
3. **Coxeter group and reflection orders**: `CoxeterGraph.Group`, `CoxeterGraph.toCoxeterSystem`,
   `CoxeterGraph.simple`, `CoxeterGraph.enatOrderOf`, `CoxeterGraph.orderOf_simple_mul_simple`
   (in `ℕ`), `CoxeterGraph.enatOrderOf_simple_mul_simple` (in `ℕ∞`), and
   `CoxeterGraph.parabolicDisjointMulEquiv`.
4. **Isomorphisms and automorphism actions**: `CoxeterGraph.Iso` (`toSimpleGraphIso`,
   `groupMulEquiv`, `refl`, `symm`, `trans`), `CoxeterGraph.Aut` (`Group`, `MulAction`,
   `CoxeterGraph.autGroupHom : G.Aut →* MulAut G.Group`).

## Main declarations

* `PaperLib.DiagramGeometry.CoxeterGraph`, `PaperLib.DiagramGeometry.CoxeterGraph.ofLabel`,
  `PaperLib.DiagramGeometry.CoxeterGraph.restrict`.
* `PaperLib.DiagramGeometry.CoxeterGraph.toCoxeterMatrix`,
  `PaperLib.CoxeterMatrix.toCoxeterGraph`,
  `PaperLib.DiagramGeometry.CoxeterGraph.coxeterGraphEquivCoxeterMatrix`.
* `PaperLib.DiagramGeometry.CoxeterGraph.Group`,
  `PaperLib.DiagramGeometry.CoxeterGraph.toCoxeterSystem`,
  `PaperLib.DiagramGeometry.CoxeterGraph.simple`,
  `PaperLib.DiagramGeometry.CoxeterGraph.enatOrderOf`,
  `PaperLib.DiagramGeometry.CoxeterGraph.orderOf_simple_mul_simple`,
  `PaperLib.DiagramGeometry.CoxeterGraph.enatOrderOf_simple_mul_simple`.
* `PaperLib.DiagramGeometry.CoxeterGraph.Iso`,
  `PaperLib.DiagramGeometry.CoxeterGraph.Iso.toSimpleGraphIso`,
  `PaperLib.DiagramGeometry.CoxeterGraph.Iso.groupMulEquiv`.
* `PaperLib.DiagramGeometry.CoxeterGraph.Aut`,
  `PaperLib.DiagramGeometry.CoxeterGraph.autGroupHom`.
-/

public section

open Function

namespace PaperLib.DiagramGeometry

/-- A **Coxeter graph** on a vertex type `V` is a simple graph equipped with symmetric extended
natural number edge labels `label u v : ℕ∞` such that `label u u = 1`, `3 ≤ label u v` for
adjacent vertices, and `label u v = 2` for distinct nonadjacent vertices. -/
@[ext]
structure CoxeterGraph (V : Type*) where
  /-- The underlying simple graph (joining distinct vertices with label `≠ 2`). -/
  toSimpleGraph : SimpleGraph V
  /-- The symmetric Coxeter label in `ℕ∞` attached to each pair of vertices. -/
  label : V → V → ℕ∞
  /-- Symmetry of vertex-pair labels. -/
  label_symm : ∀ u v, label u v = label v u
  /-- Diagonal entries equal `1`. -/
  label_self : ∀ u, label u u = 1
  /-- Adjacent vertices have label at least `3`. -/
  three_le_of_adj : ∀ {u v}, toSimpleGraph.Adj u v → 3 ≤ label u v
  /-- Distinct nonadjacent vertices have label `2`. -/
  label_eq_two_of_not_adj : ∀ {u v}, u ≠ v → ¬ toSimpleGraph.Adj u v → label u v = 2

attribute [simp] CoxeterGraph.label_self

namespace CoxeterGraph

/-! ### Core label and adjacency API -/

section BasicAPI

variable {V : Type*} (G : CoxeterGraph V)

/-- Adjacent vertices in a Coxeter graph are distinct. -/
theorem ne_of_adj {u v : V} (h : G.toSimpleGraph.Adj u v) : u ≠ v :=
  G.toSimpleGraph.ne_of_adj h

/-- Distinct vertices in a Coxeter graph have label at least `2`. -/
theorem two_le_label {u v : V} (h : u ≠ v) : 2 ≤ G.label u v := by
  by_cases hadj : G.toSimpleGraph.Adj u v
  · exact le_trans (by decide) (G.three_le_of_adj hadj)
  · rw [G.label_eq_two_of_not_adj h hadj]

/-- Vertices with label `2` are not adjacent in the underlying simple graph. -/
theorem not_adj_of_label_eq_two {u v : V} (h : G.label u v = 2) : ¬ G.toSimpleGraph.Adj u v := by
  intro hadj
  have hle : (3 : ℕ∞) ≤ 2 := h ▸ G.three_le_of_adj hadj
  exact absurd hle (by decide)

/-- Vertices with label at least `3` are adjacent in the underlying simple graph. -/
theorem adj_of_three_le_label {u v : V} (h : 3 ≤ G.label u v) : G.toSimpleGraph.Adj u v := by
  have huv : u ≠ v := by
    rintro rfl
    rw [G.label_self] at h
    exact absurd h (by decide)
  by_contra hadj
  have hle : (3 : ℕ∞) ≤ 2 := G.label_eq_two_of_not_adj huv hadj ▸ h
  exact absurd hle (by decide)

/-- Distinct vertices are adjacent in `G.toSimpleGraph` if and only if their label is not `2`. -/
theorem adj_iff_label_ne_two {u v : V} (h : u ≠ v) :
    G.toSimpleGraph.Adj u v ↔ G.label u v ≠ 2 :=
  ⟨fun hadj h2 ↦ G.not_adj_of_label_eq_two h2 hadj,
   fun h2 ↦ by by_contra hadj; exact h2 (G.label_eq_two_of_not_adj h hadj)⟩

/-- Two vertices are adjacent in `G.toSimpleGraph` if and only if their label is at least `3`. -/
theorem adj_iff_three_le_label {u v : V} : G.toSimpleGraph.Adj u v ↔ 3 ≤ G.label u v :=
  ⟨G.three_le_of_adj, G.adj_of_three_le_label⟩

/-- Adjacency in `G.toSimpleGraph` is equivalent to `u ≠ v ∧ G.label u v ≠ 2`. -/
theorem adj_iff {u v : V} : G.toSimpleGraph.Adj u v ↔ u ≠ v ∧ G.label u v ≠ 2 :=
  ⟨fun hadj ↦ ⟨G.ne_of_adj hadj, (G.adj_iff_label_ne_two (G.ne_of_adj hadj)).mp hadj⟩,
   fun ⟨hne, h2⟩ ↦ (G.adj_iff_label_ne_two hne).mpr h2⟩

/-- Two Coxeter graphs on the same vertex type with equal labels are equal. -/
theorem ext_label {G₁ G₂ : CoxeterGraph V} (h : ∀ u v, G₁.label u v = G₂.label u v) :
    G₁ = G₂ := by
  ext u v
  · rw [G₁.adj_iff, G₂.adj_iff, h u v]
  · exact h u v

/-- Construct a `CoxeterGraph` from a symmetric label function `V → V → ℕ∞` equal to `1` on
the diagonal and at least `2` off the diagonal. -/
@[expose]
def ofLabel (label : V → V → ℕ∞) (label_symm : ∀ u v, label u v = label v u)
    (label_self : ∀ u, label u u = 1) (two_le_label : ∀ {u v}, u ≠ v → 2 ≤ label u v) :
    CoxeterGraph V where
  toSimpleGraph :=
    { Adj := fun u v ↦ u ≠ v ∧ label u v ≠ 2
      symm := ⟨fun _ _ ⟨hne, h2⟩ ↦ ⟨hne.symm, label_symm _ _ ▸ h2⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  label := label
  label_symm := label_symm
  label_self := label_self
  three_le_of_adj := by
    rintro u v ⟨hne, h2⟩
    rcases lt_or_eq_of_le (two_le_label hne) with hlt | heq
    · cases hval : label u v with
      | top => exact le_top
      | coe n =>
        rw [hval] at hlt
        have hn : 2 < n := by exact_mod_cast hlt
        exact_mod_cast (by omega : 3 ≤ n)
    · exact absurd heq.symm h2
  label_eq_two_of_not_adj := by
    intro u v hne hadj
    by_contra h2
    exact hadj ⟨hne, h2⟩

@[simp]
theorem ofLabel_label (label : V → V → ℕ∞) (label_symm : ∀ u v, label u v = label v u)
    (label_self : ∀ u, label u u = 1) (two_le_label : ∀ {u v}, u ≠ v → 2 ≤ label u v)
    (u v : V) :
    (ofLabel label label_symm label_self two_le_label).label u v = label u v := rfl

@[simp]
theorem ofLabel_adj (label : V → V → ℕ∞) (label_symm : ∀ u v, label u v = label v u)
    (label_self : ∀ u, label u u = 1) (two_le_label : ∀ {u v}, u ≠ v → 2 ≤ label u v)
    (u v : V) :
    (ofLabel label label_symm label_self two_le_label).toSimpleGraph.Adj u v ↔
      u ≠ v ∧ label u v ≠ 2 := Iff.rfl

/-- Restrict a Coxeter graph `G` to the subtype `{v : V // P v}` as an induced Coxeter graph. -/
@[expose]
def restrict (P : V → Prop) : CoxeterGraph (Subtype P) where
  toSimpleGraph := G.toSimpleGraph.induce {v : V | P v}
  label u v := G.label u.1 v.1
  label_symm u v := G.label_symm u.1 v.1
  label_self u := G.label_self u.1
  three_le_of_adj h := G.three_le_of_adj h
  label_eq_two_of_not_adj h hadj := G.label_eq_two_of_not_adj (Subtype.coe_ne_coe.mpr h) hadj

@[simp]
theorem restrict_label (P : V → Prop) (u v : Subtype P) :
    (G.restrict P).label u v = G.label u.1 v.1 := rfl

@[simp]
theorem restrict_adj (P : V → Prop) (u v : Subtype P) :
    (G.restrict P).toSimpleGraph.Adj u v ↔ G.toSimpleGraph.Adj u.1 v.1 := Iff.rfl

end BasicAPI

/-! ### Correspondence with `CoxeterMatrix` -/

section MatrixEquiv

variable {V : Type*}

private lemma label_ne_zero (G : CoxeterGraph V) (u v : V) : G.label u v ≠ 0 := by
  rcases eq_or_ne u v with rfl | huv
  · simp
  · intro h0
    have h2 := G.two_le_label huv
    rw [h0] at h2
    exact absurd h2 (by decide)

/-- Convert a `CoxeterGraph V` to a `CoxeterMatrix V` using `ENat.toNat` (sending `⊤` to `0`). -/
@[expose]
def toCoxeterMatrix (G : CoxeterGraph V) : _root_.CoxeterMatrix V where
  M := Matrix.of fun u v ↦ (G.label u v).toNat
  isSymm := by
    ext u v
    simp [Matrix.transpose, G.label_symm]
  diagonal u := by simp
  off_diagonal u v huv := by
    intro h1
    have hlabel : G.label u v = 1 := (ENat.toNat_eq_iff (by decide)).mp h1
    have h2 := G.two_le_label huv
    rw [hlabel] at h2
    exact absurd h2 (by decide)

@[simp]
theorem toCoxeterMatrix_apply (G : CoxeterGraph V) (u v : V) :
    G.toCoxeterMatrix u v = (G.label u v).toNat := rfl

@[simp]
theorem toCoxeterMatrix_graph (G : CoxeterGraph V) :
    G.toCoxeterMatrix.graph = G.toSimpleGraph := by
  ext u v
  rw [_root_.CoxeterMatrix.graph_adj, G.adj_iff, toCoxeterMatrix_apply]
  exact and_congr_right fun _ ↦ (ENat.toNat_eq_iff (by decide)).not

end MatrixEquiv

end CoxeterGraph

end PaperLib.DiagramGeometry

namespace PaperLib.CoxeterMatrix

open PaperLib.DiagramGeometry

variable {V : Type*}

/-- Construct a `CoxeterGraph V` from a `CoxeterMatrix V` by mapping `0 : ℕ` to `⊤ : ℕ∞` and
nonzero entries `m` to `(m : ℕ∞)`. -/
@[expose]
def toCoxeterGraph (M : _root_.CoxeterMatrix V) : CoxeterGraph V where
  toSimpleGraph := M.graph
  label u v := if M u v = 0 then (⊤ : ℕ∞) else (M u v : ℕ∞)
  label_symm u v := by simp [M.symmetric u v]
  label_self u := by simp
  three_le_of_adj := by
    intro u v hadj
    rw [_root_.CoxeterMatrix.graph_adj] at hadj
    rcases hadj with ⟨huv, hne2⟩
    have hne1 : M u v ≠ 1 := M.off_diagonal u v huv
    split_ifs with h0
    · exact le_top
    · have h3 : 3 ≤ M u v := by omega
      exact Nat.cast_le.mpr h3
  label_eq_two_of_not_adj := by
    intro u v huv hadj
    rw [_root_.CoxeterMatrix.graph_adj, not_and, not_not] at hadj
    simp [hadj huv]

@[simp]
theorem toCoxeterGraph_toSimpleGraph (M : _root_.CoxeterMatrix V) :
    (toCoxeterGraph M).toSimpleGraph = M.graph := rfl

@[simp]
theorem toCoxeterGraph_label (M : _root_.CoxeterMatrix V) (u v : V) :
    (toCoxeterGraph M).label u v = if M u v = 0 then (⊤ : ℕ∞) else (M u v : ℕ∞) := rfl

@[simp]
theorem toCoxeterGraph_toCoxeterMatrix (M : _root_.CoxeterMatrix V) :
    (toCoxeterGraph M).toCoxeterMatrix = M := by
  ext u v
  simp only [CoxeterGraph.toCoxeterMatrix_apply, toCoxeterGraph_label]
  split_ifs with h0 <;> simp [h0]

end PaperLib.CoxeterMatrix

namespace PaperLib.DiagramGeometry

namespace CoxeterGraph

section MatrixEquiv₂

variable {V : Type*}

@[simp]
theorem toCoxeterGraph_toCoxeterMatrix (G : CoxeterGraph V) :
    PaperLib.CoxeterMatrix.toCoxeterGraph G.toCoxeterMatrix = G := by
  apply ext_label
  intro u v
  simp only [PaperLib.CoxeterMatrix.toCoxeterGraph_label, toCoxeterMatrix_apply,
    ENat.toNat_eq_zero, G.label_ne_zero u v, false_or]
  split_ifs with htop
  · exact htop.symm
  · exact ENat.natCast_toNat htop

/-- Equivalence between `CoxeterGraph V` and `CoxeterMatrix V` via `ENat.toNat` (`⊤.toNat = 0`). -/
@[expose]
def coxeterGraphEquivCoxeterMatrix : CoxeterGraph V ≃ _root_.CoxeterMatrix V where
  toFun := toCoxeterMatrix
  invFun := PaperLib.CoxeterMatrix.toCoxeterGraph
  left_inv := toCoxeterGraph_toCoxeterMatrix
  right_inv := PaperLib.CoxeterMatrix.toCoxeterGraph_toCoxeterMatrix

@[simp]
theorem coxeterGraphEquivCoxeterMatrix_apply (G : CoxeterGraph V) :
    coxeterGraphEquivCoxeterMatrix G = G.toCoxeterMatrix := rfl

@[simp]
theorem coxeterGraphEquivCoxeterMatrix_symm_apply (M : _root_.CoxeterMatrix V) :
    coxeterGraphEquivCoxeterMatrix.symm M = PaperLib.CoxeterMatrix.toCoxeterGraph M := rfl

end MatrixEquiv₂

/-! ### Coxeter group, Coxeter system, and orders of simple-reflection products -/

section CoxeterGroup

variable {V : Type*} (G : CoxeterGraph V)

/-- The Coxeter group associated to a Coxeter graph `G`. -/
abbrev Group := G.toCoxeterMatrix.Group

/-- The canonical Coxeter system on `G.Group`. -/
@[expose]
def toCoxeterSystem : CoxeterSystem G.toCoxeterMatrix G.Group :=
  G.toCoxeterMatrix.toCoxeterSystem

/-- The simple reflection in `G.Group` indexed by `v : V`. -/
abbrev simple (v : V) : G.Group := G.toCoxeterSystem.simple v

/-- Simple reflections in `G.Group` are involutions. -/
theorem simple_mul_simple_self (v : V) : G.simple v * G.simple v = 1 :=
  G.toCoxeterSystem.simple_mul_simple_self v

/-- Simple reflections in `G.Group` equal their own inverses. -/
theorem inv_simple (v : V) : (G.simple v)⁻¹ = G.simple v :=
  G.toCoxeterSystem.inv_simple v

/-- Distinct vertices index distinct simple reflections in `G.Group`. -/
theorem simple_injective : Function.Injective G.simple :=
  G.toCoxeterSystem.simple_injective

/-- Nonadjacent vertices in `G.toSimpleGraph` yield commuting simple reflections in `G.Group`. -/
theorem commute_simple_of_not_adj {u v : V} (h : ¬ G.toSimpleGraph.Adj u v) :
    Commute (G.simple u) (G.simple v) :=
  G.toCoxeterSystem.commute_simple_of_not_adj (by simpa using h)

/-- The extended natural number order of an element `x` in a monoid, equal to `⊤` when `x` has
infinite order (`orderOf x = 0`) and `(orderOf x : ℕ∞)` otherwise. -/
@[expose]
noncomputable def enatOrderOf {M : Type*} [Monoid M] (x : M) : ℕ∞ :=
  if orderOf x = 0 then ⊤ else orderOf x

@[simp]
theorem toNat_enatOrderOf {M : Type*} [Monoid M] (x : M) : (enatOrderOf x).toNat = orderOf x := by
  rw [enatOrderOf]
  split_ifs with h0 <;> simp [h0]

theorem enatOrderOf_eq_top_iff {M : Type*} [Monoid M] (x : M) :
    enatOrderOf x = ⊤ ↔ orderOf x = 0 := by
  rw [enatOrderOf]
  split_ifs with h0 <;> simp [h0]

theorem enatOrderOf_eq_natCast {M : Type*} [Monoid M] {x : M} (hx : orderOf x ≠ 0) :
    enatOrderOf x = orderOf x :=
  ite_eq_right hx

/-- Exact order in `ℕ` of the product `G.simple u * G.simple v` of two simple reflections
(with `0` encoding infinite order when `G.label u v = ⊤`). -/
theorem orderOf_simple_mul_simple (u v : V) :
    orderOf (G.simple u * G.simple v) = (G.label u v).toNat :=
  G.toCoxeterSystem.orderOf_simple_mul_simple u v

/-- The product `G.simple u * G.simple v` has infinite order (`orderOf = 0`) if and only if
`G.label u v = ⊤`. -/
theorem orderOf_simple_mul_simple_eq_zero_iff (u v : V) :
    orderOf (G.simple u * G.simple v) = 0 ↔ G.label u v = ⊤ := by
  rw [G.orderOf_simple_mul_simple, ENat.toNat_eq_zero]
  simp [G.label_ne_zero u v]

/-- Exact order in `ℕ∞` of the product `G.simple u * G.simple v` of two simple reflections. -/
theorem enatOrderOf_simple_mul_simple (u v : V) :
    enatOrderOf (G.simple u * G.simple v) = G.label u v := by
  rw [enatOrderOf]
  split_ifs with h0
  · exact ((G.orderOf_simple_mul_simple_eq_zero_iff u v).mp h0).symm
  · rw [G.orderOf_simple_mul_simple]
    exact ENat.natCast_toNat fun htop ↦ h0 ((G.orderOf_simple_mul_simple_eq_zero_iff u v).mpr htop)

/-- When `G.label u v` is finite, `(orderOf (G.simple u * G.simple v) : ℕ∞) = G.label u v`. -/
theorem natCast_orderOf_simple_mul_simple {u v : V} (h : G.label u v ≠ ⊤) :
    (orderOf (G.simple u * G.simple v) : ℕ∞) = G.label u v := by
  rw [G.orderOf_simple_mul_simple, ENat.natCast_toNat h]

/-- For disjoint vertex subsets `I, J : Set V` with no edges between them in `G.toSimpleGraph`,
the standard parabolic subgroup on `I ∪ J` decomposes as an internal direct product. -/
@[expose]
noncomputable def parabolicDisjointMulEquiv {I J : Set V} (hdisj : Disjoint I J)
    (hadj : ∀ i ∈ I, ∀ j ∈ J, ¬ G.toSimpleGraph.Adj i j) :
    G.toCoxeterSystem.parabolic I × G.toCoxeterSystem.parabolic J ≃*
      G.toCoxeterSystem.parabolic (I ∪ J) :=
  G.toCoxeterSystem.parabolicDisjointMulEquiv hdisj (by simpa using hadj)

end CoxeterGroup

/-! ### Isomorphisms of Coxeter graphs -/

section Iso

/-- An isomorphism between two Coxeter graphs `G₁` and `G₂` is a bijection between their vertex
types preserving all vertex-pair labels. -/
@[ext]
structure Iso {V₁ V₂ : Type*} (G₁ : CoxeterGraph V₁) (G₂ : CoxeterGraph V₂) where
  /-- The underlying bijection of vertex types. -/
  toEquiv : V₁ ≃ V₂
  /-- Preservation of all vertex-pair labels. -/
  map_label : ∀ u v, G₂.label (toEquiv u) (toEquiv v) = G₁.label u v

instance {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂} :
    EquivLike (G₁.Iso G₂) V₁ V₂ where
  coe φ := φ.toEquiv
  inv φ := φ.toEquiv.symm
  left_inv φ := φ.toEquiv.left_inv
  right_inv φ := φ.toEquiv.right_inv
  coe_injective' φ₁ φ₂ h _ := by ext x; exact congrFun h x

@[simp]
theorem Iso.toEquiv_apply {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) (v : V₁) : φ.toEquiv v = φ v := rfl

@[simp]
theorem Iso.map_label_apply {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) (u v : V₁) : G₂.label (φ u) (φ v) = G₁.label u v :=
  φ.map_label u v

/-- Inverse label preservation along a Coxeter graph isomorphism. -/
theorem Iso.map_label_symm {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) (u v : V₂) :
    G₁.label (φ.toEquiv.symm u) (φ.toEquiv.symm v) = G₂.label u v := by
  simpa using (φ.map_label (φ.toEquiv.symm u) (φ.toEquiv.symm v)).symm

/-- The identity isomorphism of a Coxeter graph. -/
@[expose]
def Iso.refl {V : Type*} (G : CoxeterGraph V) : G.Iso G where
  toEquiv := Equiv.refl V
  map_label _ _ := rfl

/-- The inverse of a Coxeter graph isomorphism. -/
@[expose]
def Iso.symm {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) : G₂.Iso G₁ where
  toEquiv := φ.toEquiv.symm
  map_label := φ.map_label_symm

/-- Composition of two Coxeter graph isomorphisms. -/
@[expose]
def Iso.trans {V₁ V₂ V₃ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    {G₃ : CoxeterGraph V₃} (φ : G₁.Iso G₂) (ψ : G₂.Iso G₃) : G₁.Iso G₃ where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_label u v := by simp

@[simp]
theorem Iso.refl_apply {V : Type*} (G : CoxeterGraph V) (v : V) : Iso.refl G v = v := rfl

/-- Evaluation of the inverse isomorphism `φ.symm`. -/
theorem Iso.symm_apply {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) (v : V₂) : φ.symm v = φ.toEquiv.symm v := rfl

@[simp]
theorem Iso.trans_apply {V₁ V₂ V₃ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    {G₃ : CoxeterGraph V₃} (φ : G₁.Iso G₂) (ψ : G₂.Iso G₃) (v : V₁) :
    (φ.trans ψ) v = ψ (φ v) := rfl

@[simp]
theorem Iso.apply_symm_apply {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) (v : V₂) : φ (φ.symm v) = v :=
  φ.toEquiv.apply_symm_apply v

@[simp]
theorem Iso.symm_apply_apply {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) (v : V₁) : φ.symm (φ v) = v :=
  φ.toEquiv.symm_apply_apply v

@[simp]
theorem Iso.symm_symm {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) : φ.symm.symm = φ := rfl

@[simp]
theorem Iso.refl_symm {V : Type*} (G : CoxeterGraph V) : (Iso.refl G).symm = Iso.refl G := rfl

@[simp]
theorem Iso.trans_refl {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) : φ.trans (Iso.refl G₂) = φ := rfl

@[simp]
theorem Iso.refl_trans {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) : (Iso.refl G₁).trans φ = φ := rfl

theorem Iso.trans_assoc {V₁ V₂ V₃ V₄ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    {G₃ : CoxeterGraph V₃} {G₄ : CoxeterGraph V₄}
    (φ : G₁.Iso G₂) (ψ : G₂.Iso G₃) (χ : G₃.Iso G₄) :
    (φ.trans ψ).trans χ = φ.trans (ψ.trans χ) := rfl

@[simp]
theorem Iso.symm_trans_self {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) : φ.symm.trans φ = Iso.refl G₂ := by
  ext v
  exact φ.toEquiv.apply_symm_apply v

@[simp]
theorem Iso.self_trans_symm {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) : φ.trans φ.symm = Iso.refl G₁ := by
  ext v
  exact φ.toEquiv.symm_apply_apply v

/-- The simple-graph isomorphism induced by a Coxeter graph isomorphism. -/
@[expose]
def Iso.toSimpleGraphIso {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) : G₁.toSimpleGraph ≃g G₂.toSimpleGraph where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    intro u v
    by_cases huv : u = v
    · subst v; simp
    · have hφ : φ u ≠ φ v := φ.toEquiv.injective.ne huv
      rw [G₁.adj_iff_label_ne_two huv, Iso.toEquiv_apply, Iso.toEquiv_apply,
        G₂.adj_iff_label_ne_two hφ, φ.map_label_apply u v]

@[simp]
theorem Iso.toSimpleGraphIso_apply {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁}
    {G₂ : CoxeterGraph V₂} (φ : G₁.Iso G₂) (v : V₁) : φ.toSimpleGraphIso v = φ v := rfl

@[simp]
theorem Iso.toSimpleGraphIso_symm {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁}
    {G₂ : CoxeterGraph V₂} (φ : G₁.Iso G₂) :
    φ.toSimpleGraphIso.symm = φ.symm.toSimpleGraphIso := rfl

/-- The group homomorphism between Coxeter groups induced by a Coxeter graph isomorphism. -/
@[expose]
def Iso.toMonoidHom {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) : G₁.Group →* G₂.Group :=
  G₁.toCoxeterSystem.lift
    ⟨fun v ↦ G₂.simple (φ v), fun u v ↦ by
      have hM : G₁.toCoxeterMatrix u v = G₂.toCoxeterMatrix (φ u) (φ v) := by simp
      rw [hM]
      exact G₂.toCoxeterSystem.simple_mul_simple_pow (φ u) (φ v)⟩

@[simp]
theorem Iso.toMonoidHom_simple {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) (v : V₁) : φ.toMonoidHom (G₁.simple v) = G₂.simple (φ v) :=
  G₁.toCoxeterSystem.lift_apply_simple _ v

/-- The group isomorphism between Coxeter groups induced by a Coxeter graph isomorphism, sending
`G₁.simple v` to `G₂.simple (φ v)`. -/
@[expose]
def Iso.groupMulEquiv {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) : G₁.Group ≃* G₂.Group where
  toFun := φ.toMonoidHom
  invFun := φ.symm.toMonoidHom
  left_inv x := by
    have h : φ.symm.toMonoidHom.comp φ.toMonoidHom = MonoidHom.id G₁.Group :=
      G₁.toCoxeterSystem.ext_simple fun v ↦ by
        simp only [MonoidHom.comp_apply, Iso.toMonoidHom_simple, Iso.symm_apply]
        exact congrArg G₁.simple (φ.toEquiv.symm_apply_apply v)
    exact DFunLike.congr_fun h x
  right_inv x := by
    have h : φ.toMonoidHom.comp φ.symm.toMonoidHom = MonoidHom.id G₂.Group :=
      G₂.toCoxeterSystem.ext_simple fun v ↦ by
        simp only [MonoidHom.comp_apply, Iso.toMonoidHom_simple, Iso.symm_apply]
        exact congrArg G₂.simple (φ.toEquiv.apply_symm_apply v)
    exact DFunLike.congr_fun h x
  map_mul' := φ.toMonoidHom.map_mul

@[simp]
theorem Iso.groupMulEquiv_simple {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) (v : V₁) : φ.groupMulEquiv (G₁.simple v) = G₂.simple (φ v) :=
  φ.toMonoidHom_simple v

theorem Iso.groupMulEquiv_symm_simple {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁}
    {G₂ : CoxeterGraph V₂} (φ : G₁.Iso G₂) (v : V₂) :
    φ.groupMulEquiv.symm (G₂.simple v) = G₁.simple (φ.symm v) :=
  φ.symm.toMonoidHom_simple v

@[simp]
theorem Iso.groupMulEquiv_refl {V : Type*} (G : CoxeterGraph V) :
    (Iso.refl G).groupMulEquiv = MulEquiv.refl G.Group :=
  MulEquiv.toMonoidHom_injective <| G.toCoxeterSystem.ext_simple fun v ↦ by simp

@[simp]
theorem Iso.groupMulEquiv_symm {V₁ V₂ : Type*} {G₁ : CoxeterGraph V₁} {G₂ : CoxeterGraph V₂}
    (φ : G₁.Iso G₂) : φ.groupMulEquiv.symm = φ.symm.groupMulEquiv :=
  MulEquiv.toMonoidHom_injective <| G₂.toCoxeterSystem.ext_simple fun v ↦ by
    simpa using φ.groupMulEquiv_symm_simple v

@[simp]
theorem Iso.groupMulEquiv_trans {V₁ V₂ V₃ : Type*} {G₁ : CoxeterGraph V₁}
    {G₂ : CoxeterGraph V₂} {G₃ : CoxeterGraph V₃} (φ : G₁.Iso G₂) (ψ : G₂.Iso G₃) :
    (φ.trans ψ).groupMulEquiv = φ.groupMulEquiv.trans ψ.groupMulEquiv :=
  MulEquiv.toMonoidHom_injective <| G₁.toCoxeterSystem.ext_simple fun v ↦ by simp

end Iso

/-! ### Automorphism group and actions -/

section Aut

/-- An automorphism of a Coxeter graph `G` is a bijection of its vertex type preserving all
vertex-pair labels. -/
@[ext]
structure Aut {V : Type*} (G : CoxeterGraph V) where
  /-- The underlying permutation of vertices. -/
  toEquiv : V ≃ V
  /-- Preservation of all vertex-pair labels. -/
  map_label : ∀ u v, G.label (toEquiv u) (toEquiv v) = G.label u v

instance {V : Type*} {G : CoxeterGraph V} : EquivLike G.Aut V V where
  coe φ := φ.toEquiv
  inv φ := φ.toEquiv.symm
  left_inv φ := φ.toEquiv.left_inv
  right_inv φ := φ.toEquiv.right_inv
  coe_injective' φ₁ φ₂ h _ := by ext x; exact congrFun h x

@[simp]
theorem Aut.toEquiv_apply {V : Type*} {G : CoxeterGraph V} (φ : G.Aut) (v : V) :
    φ.toEquiv v = φ v := rfl

@[simp]
theorem Aut.map_label_apply {V : Type*} {G : CoxeterGraph V} (φ : G.Aut) (u v : V) :
    G.label (φ u) (φ v) = G.label u v :=
  φ.map_label u v

/-- View a Coxeter graph automorphism `φ : G.Aut` as a self-isomorphism `G.Iso G`. -/
@[expose]
def Aut.toIso {V : Type*} {G : CoxeterGraph V} (φ : G.Aut) : G.Iso G where
  toEquiv := φ.toEquiv
  map_label := φ.map_label

@[simp]
theorem Aut.toIso_apply {V : Type*} {G : CoxeterGraph V} (φ : G.Aut) (v : V) :
    φ.toIso v = φ v := rfl

/-- View a self-isomorphism `φ : G.Iso G` as an automorphism `G.Aut`. -/
@[expose]
def Iso.toAut {V : Type*} {G : CoxeterGraph V} (φ : G.Iso G) : G.Aut where
  toEquiv := φ.toEquiv
  map_label := φ.map_label

/-- The underlying simple-graph automorphism of a Coxeter graph automorphism. -/
@[expose]
def Aut.toSimpleGraphIso {V : Type*} {G : CoxeterGraph V} (φ : G.Aut) :
    G.toSimpleGraph ≃g G.toSimpleGraph :=
  φ.toIso.toSimpleGraphIso

instance {V : Type*} (G : CoxeterGraph V) : _root_.Group G.Aut where
  one := ⟨Equiv.refl V, fun _ _ ↦ rfl⟩
  mul φ ψ := ⟨ψ.toEquiv.trans φ.toEquiv, fun u v ↦ by simp⟩
  inv φ := ⟨φ.toEquiv.symm, fun u v ↦ by
    simpa using (φ.map_label (φ.toEquiv.symm u) (φ.toEquiv.symm v)).symm⟩
  mul_assoc _ _ _ := by ext v; rfl
  one_mul _ := by ext v; rfl
  mul_one _ := by ext v; rfl
  inv_mul_cancel φ := by ext v; exact φ.toEquiv.symm_apply_apply v

@[simp]
theorem Aut.one_apply {V : Type*} {G : CoxeterGraph V} (v : V) : (1 : G.Aut) v = v := rfl

@[simp]
theorem Aut.mul_apply {V : Type*} {G : CoxeterGraph V} (φ ψ : G.Aut) (v : V) :
    (φ * ψ) v = φ (ψ v) := rfl

/-- Evaluation of the inverse automorphism `φ⁻¹`. -/
theorem Aut.inv_apply {V : Type*} {G : CoxeterGraph V} (φ : G.Aut) (v : V) :
    φ⁻¹ v = φ.toEquiv.symm v := rfl

@[simp]
theorem Aut.toIso_symm_apply {V : Type*} {G : CoxeterGraph V} (φ : G.Aut) (v : V) :
    φ.toIso.symm v = φ⁻¹ v := rfl

@[simp]
theorem Aut.apply_inv_apply {V : Type*} {G : CoxeterGraph V} (φ : G.Aut) (v : V) :
    φ (φ⁻¹ v) = v :=
  φ.toEquiv.apply_symm_apply v

@[simp]
theorem Aut.inv_apply_apply {V : Type*} {G : CoxeterGraph V} (φ : G.Aut) (v : V) :
    φ⁻¹ (φ v) = v :=
  φ.toEquiv.symm_apply_apply v

/-- Embed `G.Aut` into `Equiv.Perm V`. -/
@[expose]
def Aut.toPerm {V : Type*} (G : CoxeterGraph V) : G.Aut →* Equiv.Perm V where
  toFun φ := φ.toEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

instance {V : Type*} (G : CoxeterGraph V) : MulAction G.Aut V where
  smul φ v := φ v
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem Aut.smul_def {V : Type*} {G : CoxeterGraph V} (φ : G.Aut) (v : V) : φ • v = φ v := rfl

/-- The group homomorphism from `G.Aut` to `MulAut G.Group` sending each automorphism `φ` to the
group automorphism `G.simple v ↦ G.simple (φ v)`. -/
@[expose]
def autGroupHom {V : Type*} (G : CoxeterGraph V) : G.Aut →* MulAut G.Group where
  toFun φ := φ.toIso.groupMulEquiv
  map_one' := MulEquiv.ext fun x ↦ by
    have h : (1 : G.Aut).toIso.groupMulEquiv.toMonoidHom = MonoidHom.id G.Group :=
      G.toCoxeterSystem.ext_simple fun v ↦ by simp
    exact DFunLike.congr_fun h x
  map_mul' φ ψ := MulEquiv.ext fun x ↦ by
    have h : (φ * ψ).toIso.groupMulEquiv.toMonoidHom =
        (φ.toIso.groupMulEquiv * ψ.toIso.groupMulEquiv).toMonoidHom :=
      G.toCoxeterSystem.ext_simple fun v ↦ by
        simp [MulAut.mul_apply]
    exact DFunLike.congr_fun h x

@[simp]
theorem autGroupHom_apply_simple {V : Type*} (G : CoxeterGraph V) (φ : G.Aut) (v : V) :
    G.autGroupHom φ (G.simple v) = G.simple (φ v) := by
  simp [autGroupHom]

@[simp]
theorem autGroupHom_symm_apply_simple {V : Type*} (G : CoxeterGraph V) (φ : G.Aut) (v : V) :
    (G.autGroupHom φ).symm (G.simple v) = G.simple (φ⁻¹ v) := by
  simp [autGroupHom]

/-- The action of `G.Aut` on `G.Group` via `G.autGroupHom` is faithful. -/
theorem autGroupHom_injective {V : Type*} (G : CoxeterGraph V) :
    Function.Injective G.autGroupHom := by
  intro φ₁ φ₂ h
  ext v
  apply G.simple_injective
  have hv := DFunLike.congr_fun h (G.simple v)
  simpa using hv

end Aut

/-! ### Non-vacuity witness on a Coxeter graph -/

section Witness

/-- The `I₂(4)` Coxeter graph has a non-identity graph automorphism acting non-trivially on its
Coxeter group and exact simple-reflection product order `4` in `ℕ` and `ℕ∞`. -/
theorem exists_nontrivial_autGroupHom :
    let D := PaperLib.CoxeterMatrix.toCoxeterGraph (_root_.CoxeterMatrix.I 2)
    ∃ ψ : D.Aut,
      ψ ≠ 1 ∧
      D.autGroupHom ψ ≠ 1 ∧
      orderOf (D.simple 0 * D.simple 1) = 4 ∧
      enatOrderOf (D.simple 0 * D.simple 1) = 4 := by
  let D := PaperLib.CoxeterMatrix.toCoxeterGraph (_root_.CoxeterMatrix.I 2)
  let ψ : D.Aut :=
    { toEquiv := Equiv.swap 0 1
      map_label := by
        intro u v
        fin_cases u <;> fin_cases v <;> simp [D, _root_.CoxeterMatrix.I] }
  have hψ : ψ ≠ 1 := fun h ↦ by
    have h0 : ψ 0 = (1 : D.Aut) 0 := DFunLike.congr_fun h 0
    have hswap : (Equiv.swap (0 : Fin 2) 1) 0 = 0 := h0
    simp at hswap
  have hAutGrp : D.autGroupHom ψ ≠ 1 := fun h ↦
    hψ (D.autGroupHom_injective (by simpa using h))
  have hord4 : orderOf (D.simple 0 * D.simple 1) = 4 := by
    rw [D.orderOf_simple_mul_simple]
    simp [D, _root_.CoxeterMatrix.I]
  have henat4 : enatOrderOf (D.simple 0 * D.simple 1) = 4 := by
    rw [D.enatOrderOf_simple_mul_simple]
    simp [D, _root_.CoxeterMatrix.I]
  exact ⟨ψ, hψ, hAutGrp, hord4, henat4⟩

end Witness

end CoxeterGraph

end PaperLib.DiagramGeometry
