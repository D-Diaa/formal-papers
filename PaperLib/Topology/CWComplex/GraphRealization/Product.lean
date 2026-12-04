module

public import PaperLib.Topology.CWComplex.SubcomplexLattice
public import TauCeti.Topology.CWComplex.Classical.Image

import TauCeti.Topology.CWComplex.Classical.Product
import TauCeti.Topology.CWComplex.Classical.WedgeCircles

/-!
# Finite Indexed Products of CW Complexes and One-Dimensional Specializations

Given a finite classical CW complex `(Set.univ : Set X)` and a natural number `n : ℕ`, this module
constructs the finite classical CW structure on the `n`-fold Cartesian power
`(Set.univ : Set (Fin n → X))`, identifies its `d`-cells with multi-degree cell tuples summing to
`d`, and develops the complete cell and subcomplex theory specialized to one-dimensional CW
complexes (`∀ m, 2 ≤ m → IsEmpty (cell (Set.univ : Set X) m)`):

1. **Closed-embedding finiteness and tuple splitting**: transfer of
   `RelCWComplex.FiniteDimensional`, `RelCWComplex.FiniteType`, and `RelCWComplex.Finite` across
   `IsClosedEmbedding.relCWComplex`, together with `PaperLib.Fin.consHomeomorph` splitting
   `(Fin (n + 1) → X)` as `X × (Fin n → X)`.
2. **Indexed finite product CW complex on `Fin n → X`**: recursive construction `cwComplexPiFin`
   and finiteness theorem `finite_cwComplexPiFin`, the multi-degree cell equivalence
   `cellPiFinEquiv` onto `PiCellIndex X n d`, coordinatewise characterizations of open cells,
   closed cells, and cell frontiers (`openCell_cellPiFinEquiv_symm`,
   `closedCell_cellPiFinEquiv_symm`, `cellFrontier_cellPiFinEquiv_symm`), and the multi-degree
   cell-counting formula `nat_card_cell_piFin`.
3. **One-dimensional CW complex specialization**: when `(Set.univ : Set X)` has no cells in
   dimensions `≥ 2`, every `d`-cell of `(Set.univ : Set (Fin n → X))` corresponds via
   `oneDimCellPiFinEquiv` to a tuple `σ : Fin n → cell _ 0 ⊕ cell _ 1` with exactly `d`
   `1`-cell coordinates, yielding coordinatewise open/closed cell characterizations, vanishing
   above dimension `n` (`isEmpty_cell_piFin_of_gt`), and the closed-form count
   `nat_card_cell_piFin_of_oneDim`.
4. **Upward-closed zero-cell support subcomplexes**: for any `Monotone` predicate `P` on subsets
   of `0`-cells of `X`, selecting all product cells whose `0`-cell support satisfies `P` forms a
   cellularly closed cell family (`isCellularClosed_zeroCellSupportCellFamily`), cutting out a
   finite CW subcomplex `zeroCellSupportSubcomplex` with underlying carrier
   `{x : Fin n → X | P {v | map 0 v ![] ∈ Set.range x}}`, closedness in `Fin n → X`,
   `TauCeti.FiniteCWType`, and explicit cell equivalence `cellZeroCellSupportSubcomplexEquiv`.
5. **Domain-authentic witnesses**: verification on the figure-eight graph (wedge of two circles)
   confirming exact cell counts `(1, 4, 4, 0)` on its square and a nonempty proper vertex-anchored
   subcomplex with `0` `2`-cells.

## Main definitions

- `PaperLib.Fin.consHomeomorph`: product-topology homeomorphism
  `(X 0 × ∀ i : Fin n, X i.succ) ≃ₜ (∀ i : Fin (n + 1), X i)`.
- `PaperLib.Topology.CWComplex.PiCellIndex`, `PaperLib.Topology.CWComplex.cwComplexPiFin`,
  `PaperLib.Topology.CWComplex.cellPiFinEquiv`: multi-degree cell index type, recursive product
  CW structure on `(Set.univ : Set (Fin n → X))`, and canonical cell bijection.
- `PaperLib.Topology.CWComplex.oneDimPiCellIndexEquiv`,
  `PaperLib.Topology.CWComplex.oneDimCellPiFinEquiv`: `0`/`1`-cell tuple indexing equivalences
  for powers of `1`-dimensional CW complexes.
- `PaperLib.Topology.CWComplex.oneDimZeroCellSupport`,
  `PaperLib.Topology.CWComplex.zeroCellRange`,
  `PaperLib.Topology.CWComplex.zeroCellSupportCellFamily`,
  `PaperLib.Topology.CWComplex.zeroCellSupportSubcomplex`,
  `PaperLib.Topology.CWComplex.cellZeroCellSupportSubcomplexEquiv`: upward-closed `0`-cell support
  subcomplex construction and cell equivalence.

## Main results

- `PaperLib.Topology.IsClosedEmbedding.finiteDimensional_relCWComplex`,
  `PaperLib.Topology.IsClosedEmbedding.finiteType_relCWComplex`,
  `PaperLib.Topology.IsClosedEmbedding.finite_relCWComplex`: transfer of CW finiteness properties
  along a closed embedding.
- `PaperLib.Topology.CWComplex.finite_cwComplexPiFin`,
  `PaperLib.Topology.CWComplex.openCell_cellPiFinEquiv_symm`,
  `PaperLib.Topology.CWComplex.closedCell_cellPiFinEquiv_symm`,
  `PaperLib.Topology.CWComplex.cellFrontier_cellPiFinEquiv_symm`,
  `PaperLib.Topology.CWComplex.nat_card_cell_piFin`: finiteness, geometric cell formulas, and
  multi-degree cell-count decomposition on `Fin n → X`.
- `PaperLib.Topology.CWComplex.openCell_oneDimCellPiFinEquiv_symm`,
  `PaperLib.Topology.CWComplex.closedCell_oneDimCellPiFinEquiv_symm`,
  `PaperLib.Topology.CWComplex.isEmpty_cell_piFin_of_gt`,
  `PaperLib.Topology.CWComplex.nat_card_cell_piFin_of_oneDim`: geometric cell formulas and
  binomial cell counts for powers of `1`-dimensional CW complexes.
- `PaperLib.Topology.CWComplex.isCellularClosed_zeroCellSupportCellFamily`,
  `PaperLib.Topology.CWComplex.coe_zeroCellSupportSubcomplex`,
  `PaperLib.Topology.CWComplex.isClosed_setOf_zeroCellRange`,
  `PaperLib.Topology.CWComplex.finite_zeroCellSupportSubcomplex`,
  `PaperLib.Topology.CWComplex.finiteCWType_subtype_of_monotone_zeroCellRange`: upward-closed
  `0`-cell support subcomplex criterion, closedness, and `TauCeti.FiniteCWType`.

## References

- J. H. C. Whitehead, *Combinatorial homotopy. I*, Bull. Amer. Math. Soc. 55 (1949), 213–245,
  `doi:10.1090/s0002-9904-1949-09175-9`.
- A. T. Lundell and S. Weingram, *The Topology of CW Complexes*, Van Nostrand Reinhold, New York,
  1969, `doi:10.1007/978-1-4684-6254-8`.
- R. Fritsch and R. A. Piccinini, *Cellular Structures in Topology*, Cambridge Studies in Advanced
  Mathematics 19, Cambridge University Press, 1990, `doi:10.1017/cbo9780511983948`.
- A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, `ISBN 0-521-79540-0`.
-/

public section

noncomputable section

open Metric Set Topology

universe u

/-! ### 1. Closed-Embedding Finiteness Transfer and Tuple Splitting -/

namespace PaperLib.Topology.IsClosedEmbedding

section Finite

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y}
  (hf : IsClosedEmbedding f) {C D : Set X} [RelCWComplex C D] {C' D' : Set Y}

/-- Transfer `RelCWComplex.FiniteDimensional` along a closed embedding via
`IsClosedEmbedding.relCWComplex`. -/
theorem finiteDimensional_relCWComplex [RelCWComplex.FiniteDimensional C]
    (hC : f '' C = C') (hD : f '' D = D') :
    let _ := hf.relCWComplex hC hD
    RelCWComplex.FiniteDimensional C' := by
  let _ := hf.relCWComplex hC hD
  refine ⟨?_⟩
  filter_upwards [RelCWComplex.FiniteDimensional.eventually_isEmpty_cell (C := C) (D := D)]
    with n _
  exact (hf.relCWComplexCellEquiv hC hD n).isEmpty_congr.2 inferInstance

/-- Transfer `RelCWComplex.FiniteType` along a closed embedding via
`IsClosedEmbedding.relCWComplex`. -/
theorem finiteType_relCWComplex [RelCWComplex.FiniteType C]
    (hC : f '' C = C') (hD : f '' D = D') :
    let _ := hf.relCWComplex hC hD
    RelCWComplex.FiniteType C' := by
  let _ := hf.relCWComplex hC hD
  exact ⟨fun n ↦ (hf.relCWComplexCellEquiv hC hD n).finite_iff.2
    (RelCWComplex.FiniteType.finite_cell (C := C) (D := D) n)⟩

/-- Transfer `RelCWComplex.Finite` along a closed embedding via `IsClosedEmbedding.relCWComplex`. -/
theorem finite_relCWComplex [RelCWComplex.Finite C]
    (hC : f '' C = C') (hD : f '' D = D') :
    let _ := hf.relCWComplex hC hD
    RelCWComplex.Finite C' := by
  let _ := hf.relCWComplex hC hD
  have := finiteDimensional_relCWComplex hf hC hD
  have := finiteType_relCWComplex hf hC hD
  exact RelCWComplex.finite_of_finiteDimensional_finiteType C'

end Finite

end PaperLib.Topology.IsClosedEmbedding

namespace PaperLib.Fin

/-- `Fin.consEquiv` promoted to a homeomorphism for the product topologies: splitting off the
`0`-th coordinate identifies `(X 0 × ∀ i : Fin n, X i.succ)` with `∀ i : Fin (n + 1), X i`. -/
def consHomeomorph {n : ℕ} (X : _root_.Fin (n + 1) → Type*) [∀ i, TopologicalSpace (X i)] :
    (X 0 × ∀ i : _root_.Fin n, X i.succ) ≃ₜ (∀ i : _root_.Fin (n + 1), X i) where
  toEquiv := _root_.Fin.consEquiv X
  continuous_toFun := continuous_pi <| _root_.Fin.cases continuous_fst
    fun i ↦ (continuous_apply i).comp continuous_snd
  continuous_invFun := (continuous_apply 0).prodMk <|
    continuous_pi fun i ↦ continuous_apply i.succ

@[simp, grind =]
lemma consHomeomorph_apply {n : ℕ}
    (X : _root_.Fin (n + 1) → Type*) [∀ i, TopologicalSpace (X i)]
    (p : X 0 × ∀ i : _root_.Fin n, X i.succ) :
    consHomeomorph X p = _root_.Fin.cons p.1 p.2 := by rfl

@[simp, grind =]
lemma consHomeomorph_symm_apply {n : ℕ}
    (X : _root_.Fin (n + 1) → Type*) [∀ i, TopologicalSpace (X i)]
    (f : ∀ i : _root_.Fin (n + 1), X i) :
    (consHomeomorph X).symm f = (f 0, _root_.Fin.tail f) := by rfl

end PaperLib.Fin

/-! ### 2. Indexed Finite Product CW Complex on `Fin n → X` -/

namespace PaperLib.Topology.CWComplex

open _root_.Topology.CWComplex

section PiCellIndex

variable {X : Type u} [TopologicalSpace X] [CWComplex (@univ X)]

variable (X) in
/-- Multi-degree index type for the `d`-cells of the `n`-fold product
`(Set.univ : Set (Fin n → X))`: a degree tuple `deg : Fin n → ℕ` summing to `d`, paired with a
`deg j`-cell of `(Set.univ : Set X)` at each coordinate `j : Fin n`. -/
@[expose]
def PiCellIndex (n d : ℕ) : Type u :=
  Σ (deg : {f : Fin n → ℕ // ∑ j, f j = d}), ∀ j : Fin n, cell (@univ X) (deg.1 j)

/-- Extensionality for `PiCellIndex`: two multi-degree cell tuples with equal degree functions and
coordinatewise heterogeneously equal cell indices are equal. -/
lemma PiCellIndex.ext {n d : ℕ} {c₁ c₂ : PiCellIndex X n d} (hdeg : c₁.1.1 = c₂.1.1)
    (hcell : ∀ j, HEq (c₁.2 j) (c₂.2 j)) : c₁ = c₂ := by
  obtain ⟨⟨f₁, _⟩, g₁⟩ := c₁
  obtain ⟨⟨f₂, _⟩, g₂⟩ := c₂
  dsimp only at hdeg hcell
  subst hdeg
  congr
  exact funext fun j ↦ eq_of_heq (hcell j)

end PiCellIndex

section PiFinAux

private lemma image_consHomeomorph_univ_prod_univ (X : Type u) [TopologicalSpace X] (n : ℕ) :
    PaperLib.Fin.consHomeomorph (fun _ : Fin (n + 1) ↦ X) ''
      ((@univ X) ×ˢ (@univ (Fin n → X))) = (@univ (Fin (n + 1) → X)) := by
  rw [univ_prod_univ, image_univ,
    (PaperLib.Fin.consHomeomorph (fun _ : Fin (n + 1) ↦ X)).surjective.range_eq]

end PiFinAux

section PiFin

variable {X : Type u} [TopologicalSpace X] [CWComplex (@univ X)] [RelCWComplex.Finite (@univ X)]

variable (X) in
/-- Auxiliary recursive pair bundling the product CW structure on `(Set.univ : Set (Fin n → X))`
together with its cellular finiteness. -/
private def cwComplexPiFinAux :
    (n : ℕ) → Σ' (inst : CWComplex (@univ (Fin n → X))),
      @RelCWComplex.Finite _ _ (@univ (Fin n → X)) ∅ inst.instRelCWComplex
  | 0 => ⟨CWComplex.ofDiscreteTopology, TauCeti.finite_univ_of_discreteTopology⟩
  | n + 1 =>
    let prev := cwComplexPiFinAux n
    let _ : CWComplex (@univ (Fin n → X)) := prev.1
    let _ : RelCWComplex.Finite (@univ (Fin n → X)) := prev.2
    let e := PaperLib.Fin.consHomeomorph (fun _ : Fin (n + 1) ↦ X)
    let hC := image_consHomeomorph_univ_prod_univ X n
    let hD : e '' (∅ : Set (X × (Fin n → X))) = (∅ : Set (Fin (n + 1) → X)) := image_empty e
    let _ : RelCWComplex (@univ (Fin (n + 1) → X)) ∅ := e.isClosedEmbedding.relCWComplex hC hD
    ⟨RelCWComplex.toCWComplex (@univ (Fin (n + 1) → X)),
      PaperLib.Topology.IsClosedEmbedding.finite_relCWComplex e.isClosedEmbedding hC hD⟩

variable (X) in
/-- **Finite product CW complex on `Fin n → X`.** Given a finite CW complex `(Set.univ : Set X)`,
`(Set.univ : Set (Fin n → X))` carries a finite classical CW structure built recursively from the
discrete single-point CW structure at `n = 0` and `TauCeti.cwComplexProd` transported along
`PaperLib.Fin.consHomeomorph` at `n + 1`. Kept as an `@[instance_reducible] def` (activatable
via `let _ := cwComplexPiFin X n` or `open scoped PaperLib.Topology.CWComplex.PiFin`) to avoid
diamonds with `CWComplex.ofDiscreteTopology` when `X` is discrete. -/
@[instance_reducible]
def cwComplexPiFin (n : ℕ) : CWComplex (@univ (Fin n → X)) := (cwComplexPiFinAux X n).1

scoped[PaperLib.Topology.CWComplex.PiFin] attribute [instance] cwComplexPiFin
attribute [local instance] cwComplexPiFin

variable (X) in
/-- The product CW complex `cwComplexPiFin X n` on `(Set.univ : Set (Fin n → X))` is cellularly
finite. -/
theorem finite_cwComplexPiFin (n : ℕ) : RelCWComplex.Finite (@univ (Fin n → X)) :=
  (cwComplexPiFinAux X n).2

scoped[PaperLib.Topology.CWComplex.PiFin] attribute [instance] finite_cwComplexPiFin
attribute [local instance] finite_cwComplexPiFin

variable (X) in
/-- At `n = 0`, `cwComplexPiFin X 0` agrees with `CWComplex.ofDiscreteTopology`. -/
lemma cwComplexPiFin_zero : cwComplexPiFin X 0 = CWComplex.ofDiscreteTopology := by rfl

/-- Splitting equivalence between `(p, q)`-decomposed product indices and `(n + 1)`-tuple cell
indices in `PiCellIndex X (n + 1) d`. -/
private def piCellIndexSuccEquiv (n d : ℕ) :
    (Σ pq : Finset.antidiagonal d, cell (@univ X) pq.1.1 × PiCellIndex X n pq.1.2) ≃
      PiCellIndex X (n + 1) d where
  toFun
    | ⟨⟨(p, q), hpq⟩, c₀, ⟨⟨f', hf'⟩, cells'⟩⟩ =>
      ⟨⟨Fin.cons p f', by
          rw [Fin.sum_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, hf', Finset.mem_antidiagonal.1 hpq]⟩,
        Fin.cases c₀ cells'⟩
  invFun
    | ⟨⟨f, hf⟩, cells⟩ =>
      ⟨⟨(f 0, ∑ i : Fin n, f i.succ),
          Finset.mem_antidiagonal.2 ((Fin.sum_univ_succ f).symm.trans hf)⟩,
        cells 0, ⟨⟨fun i ↦ f i.succ, rfl⟩, fun i ↦ cells i.succ⟩⟩
  left_inv := by
    rintro ⟨⟨⟨p, q⟩, hpq⟩, c₀, ⟨⟨f', hf'⟩, cells'⟩⟩
    dsimp only at c₀ hf' cells'
    subst hf'
    rfl
  right_inv := by
    rintro ⟨⟨f, hf⟩, cells⟩
    exact PiCellIndex.ext (Fin.cons_self_tail f) (Fin.cases HEq.rfl (fun _ ↦ HEq.rfl))

variable (X) in
/-- **Multi-degree cell indexing equivalence on `Fin n → X`.** The `d`-cells of
`cwComplexPiFin X n` are in canonical bijection with tuples of cells of `(Set.univ : Set X)` whose
dimensions sum to `d` (`PiCellIndex X n d`). -/
def cellPiFinEquiv : (n d : ℕ) → cell (@univ (Fin n → X)) d ≃ PiCellIndex X n d
  | 0, 0 =>
    { toFun := fun _ ↦ ⟨⟨Fin.elim0, Finset.sum_empty⟩, fun j ↦ Fin.elim0 j⟩
      invFun := fun _ ↦ ⟨Fin.elim0, mem_univ _⟩
      left_inv := fun _ ↦ Subtype.ext (Subsingleton.elim _ _)
      right_inv := fun _ ↦ PiCellIndex.ext (Subsingleton.elim _ _) (fun j ↦ Fin.elim0 j) }
  | 0, _ + 1 =>
    { toFun := fun i ↦ PEmpty.elim i
      invFun := fun c ↦ False.elim (by have h := c.1.2; simp at h)
      left_inv := fun i ↦ PEmpty.elim i
      right_inv := fun c ↦ False.elim (by have h := c.1.2; simp at h) }
  | n + 1, d =>
    let e := PaperLib.Fin.consHomeomorph (fun _ : Fin (n + 1) ↦ X)
    let hC := image_consHomeomorph_univ_prod_univ X n
    let hD : e '' (∅ : Set (X × (Fin n → X))) = (∅ : Set (Fin (n + 1) → X)) := image_empty e
    ((e.isClosedEmbedding.relCWComplexCellEquiv hC hD d).trans
      (TauCeti.cellProdEquiv (C := (@univ X)) (D := (@univ (Fin n → X))) d)).trans
      ((Equiv.sigmaCongrRight fun pq ↦
        Equiv.prodCongrRight fun _ ↦ cellPiFinEquiv n pq.1.2).trans
        (piCellIndexSuccEquiv n d))

private lemma cellPiFinEquiv_symm_succ {n d : ℕ} (f : Fin (n + 1) → ℕ) (hf : ∑ j, f j = d)
    (cells : ∀ j : Fin (n + 1), cell (@univ X) (f j)) :
    let e := PaperLib.Fin.consHomeomorph (fun _ : Fin (n + 1) ↦ X)
    let hC := image_consHomeomorph_univ_prod_univ X n
    let hD : e '' (∅ : Set (X × (Fin n → X))) = (∅ : Set (Fin (n + 1) → X)) := image_empty e
    let cTail : PiCellIndex X n (∑ i : Fin n, f i.succ) :=
      ⟨⟨fun i ↦ f i.succ, rfl⟩, fun i ↦ cells i.succ⟩
    (cellPiFinEquiv X (n + 1) d).symm ⟨⟨f, hf⟩, cells⟩ =
      (e.isClosedEmbedding.relCWComplexCellEquiv hC hD d).symm
        ((TauCeti.cellProdEquiv (C := (@univ X)) (D := (@univ (Fin n → X))) d).symm
          ⟨⟨(f 0, ∑ i : Fin n, f i.succ),
            Finset.mem_antidiagonal.2 ((Fin.sum_univ_succ f).symm.trans hf)⟩,
            cells 0, (cellPiFinEquiv X n (∑ i : Fin n, f i.succ)).symm cTail⟩) := by
  rw [cellPiFinEquiv]
  rfl

/-- **Open product cells on `Fin n → X`.** Under `cellPiFinEquiv`, the open `d`-cell indexed by
`c : PiCellIndex X n d` is the coordinatewise product of the factor open cells
`{x : Fin n → X | ∀ j, x j ∈ openCell (c.1.1 j) (c.2 j)}`. -/
@[simp, grind =]
theorem openCell_cellPiFinEquiv_symm {n d : ℕ} (c : PiCellIndex X n d) :
    openCell (C := (@univ (Fin n → X))) d ((cellPiFinEquiv X n d).symm c) =
      {x : Fin n → X | ∀ j : Fin n, x j ∈ openCell (C := (@univ X)) (c.1.1 j) (c.2 j)} := by
  induction n generalizing d with
  | zero =>
    obtain rfl : d = 0 := c.1.2.symm.trans Finset.sum_empty
    rw [openCell_zero_eq_singleton]
    ext x
    exact ⟨fun _ j ↦ Fin.elim0 j, fun _ ↦ Subsingleton.elim _ _⟩
  | succ n ih =>
    rcases c with ⟨⟨f, hf⟩, cells⟩
    let e := PaperLib.Fin.consHomeomorph (fun _ : Fin (n + 1) ↦ X)
    let hC := image_consHomeomorph_univ_prod_univ X n
    let hD : e '' (∅ : Set (X × (Fin n → X))) = (∅ : Set (Fin (n + 1) → X)) := image_empty e
    let cTail : PiCellIndex X n (∑ i : Fin n, f i.succ) :=
      ⟨⟨fun i ↦ f i.succ, rfl⟩, fun i ↦ cells i.succ⟩
    have hopen : openCell (C := (@univ (Fin (n + 1) → X))) d
        ((cellPiFinEquiv X (n + 1) d).symm ⟨⟨f, hf⟩, cells⟩) =
        e '' (openCell (C := (@univ X)) (f 0) (cells 0) ×ˢ
          openCell (C := (@univ (Fin n → X))) (∑ i : Fin n, f i.succ)
            ((cellPiFinEquiv X n (∑ i : Fin n, f i.succ)).symm cTail)) := by
      rw [cellPiFinEquiv_symm_succ f hf cells]
      exact (e.isClosedEmbedding.openCell_relCWComplex hC hD d _).trans (by
        simp only [Equiv.apply_symm_apply, TauCeti.openCell_cellProdEquiv_symm]; rfl)
    rw [hopen, ih cTail]
    ext x
    constructor
    · rintro ⟨⟨x₀, xTail⟩, ⟨hx₀, hxTail⟩, rfl⟩
      exact Fin.cases hx₀ hxTail
    · exact fun hx ↦ ⟨(x 0, Fin.tail x), ⟨hx 0, fun i ↦ hx i.succ⟩, Fin.cons_self_tail x⟩

/-- `Set.pi` formulation of `openCell_cellPiFinEquiv_symm`. -/
theorem openCell_cellPiFinEquiv_symm_eq_pi {n d : ℕ} (c : PiCellIndex X n d) :
    openCell (C := (@univ (Fin n → X))) d ((cellPiFinEquiv X n d).symm c) =
      univ.pi fun j ↦ openCell (C := (@univ X)) (c.1.1 j) (c.2 j) := by
  ext x; simp

/-- Pointwise membership characterization of `openCell` under `(cellPiFinEquiv X n d).symm`. -/
theorem mem_openCell_cellPiFinEquiv_symm_iff {n d : ℕ} {c : PiCellIndex X n d} {x : Fin n → X} :
    x ∈ openCell (C := (@univ (Fin n → X))) d ((cellPiFinEquiv X n d).symm c) ↔
      ∀ j : Fin n, x j ∈ openCell (C := (@univ X)) (c.1.1 j) (c.2 j) := by simp

/-- Coordinatewise formula for any open cell `openCell d i` of `cwComplexPiFin X n`. -/
theorem openCell_eq_of_piFin {n d : ℕ} (i : cell (@univ (Fin n → X)) d) :
    openCell (C := (@univ (Fin n → X))) d i =
      {x : Fin n → X | ∀ j : Fin n,
        x j ∈ openCell (C := (@univ X))
          ((cellPiFinEquiv X n d i).1.1 j) ((cellPiFinEquiv X n d i).2 j)} := by
  simpa using openCell_cellPiFinEquiv_symm (cellPiFinEquiv X n d i)

/-- **Closed product cells on `Fin n → X`.** Under `cellPiFinEquiv`, the closed `d`-cell indexed
by `c : PiCellIndex X n d` is the coordinatewise product of the factor closed cells
`{x : Fin n → X | ∀ j, x j ∈ closedCell (c.1.1 j) (c.2 j)}`. -/
@[simp, grind =]
theorem closedCell_cellPiFinEquiv_symm {n d : ℕ} (c : PiCellIndex X n d) :
    closedCell (C := (@univ (Fin n → X))) d ((cellPiFinEquiv X n d).symm c) =
      {x : Fin n → X | ∀ j : Fin n, x j ∈ closedCell (C := (@univ X)) (c.1.1 j) (c.2 j)} := by
  induction n generalizing d with
  | zero =>
    obtain rfl : d = 0 := c.1.2.symm.trans Finset.sum_empty
    rw [closedCell_zero_eq_singleton]
    ext x
    exact ⟨fun _ j ↦ Fin.elim0 j, fun _ ↦ Subsingleton.elim _ _⟩
  | succ n ih =>
    rcases c with ⟨⟨f, hf⟩, cells⟩
    let e := PaperLib.Fin.consHomeomorph (fun _ : Fin (n + 1) ↦ X)
    let hC := image_consHomeomorph_univ_prod_univ X n
    let hD : e '' (∅ : Set (X × (Fin n → X))) = (∅ : Set (Fin (n + 1) → X)) := image_empty e
    let cTail : PiCellIndex X n (∑ i : Fin n, f i.succ) :=
      ⟨⟨fun i ↦ f i.succ, rfl⟩, fun i ↦ cells i.succ⟩
    have hclosed : closedCell (C := (@univ (Fin (n + 1) → X))) d
        ((cellPiFinEquiv X (n + 1) d).symm ⟨⟨f, hf⟩, cells⟩) =
        e '' (closedCell (C := (@univ X)) (f 0) (cells 0) ×ˢ
          closedCell (C := (@univ (Fin n → X))) (∑ i : Fin n, f i.succ)
            ((cellPiFinEquiv X n (∑ i : Fin n, f i.succ)).symm cTail)) := by
      rw [cellPiFinEquiv_symm_succ f hf cells]
      exact (e.isClosedEmbedding.closedCell_relCWComplex hC hD d _).trans (by
        simp only [Equiv.apply_symm_apply, TauCeti.closedCell_cellProdEquiv_symm]; rfl)
    rw [hclosed, ih cTail]
    ext x
    constructor
    · rintro ⟨⟨x₀, xTail⟩, ⟨hx₀, hxTail⟩, rfl⟩
      exact Fin.cases hx₀ hxTail
    · exact fun hx ↦ ⟨(x 0, Fin.tail x), ⟨hx 0, fun i ↦ hx i.succ⟩, Fin.cons_self_tail x⟩

/-- `Set.pi` formulation of `closedCell_cellPiFinEquiv_symm`. -/
theorem closedCell_cellPiFinEquiv_symm_eq_pi {n d : ℕ} (c : PiCellIndex X n d) :
    closedCell (C := (@univ (Fin n → X))) d ((cellPiFinEquiv X n d).symm c) =
      univ.pi fun j ↦ closedCell (C := (@univ X)) (c.1.1 j) (c.2 j) := by
  ext x; simp

/-- Pointwise membership characterization of `closedCell` under `(cellPiFinEquiv X n d).symm`. -/
theorem mem_closedCell_cellPiFinEquiv_symm_iff {n d : ℕ} {c : PiCellIndex X n d} {x : Fin n → X} :
    x ∈ closedCell (C := (@univ (Fin n → X))) d ((cellPiFinEquiv X n d).symm c) ↔
      ∀ j : Fin n, x j ∈ closedCell (C := (@univ X)) (c.1.1 j) (c.2 j) := by simp

/-- Coordinatewise formula for any closed cell `closedCell d i` of `cwComplexPiFin X n`. -/
theorem closedCell_eq_of_piFin {n d : ℕ} (i : cell (@univ (Fin n → X)) d) :
    closedCell (C := (@univ (Fin n → X))) d i =
      {x : Fin n → X | ∀ j : Fin n,
        x j ∈ closedCell (C := (@univ X))
          ((cellPiFinEquiv X n d i).1.1 j) ((cellPiFinEquiv X n d i).2 j)} := by
  simpa using closedCell_cellPiFinEquiv_symm (cellPiFinEquiv X n d i)

private lemma disjoint_cellFrontier_openCell_self {Y : Type*} [TopologicalSpace Y] {C D : Set Y}
    [RelCWComplex C D] (m : ℕ) (i : cell C m) :
    Disjoint (cellFrontier m i) (openCell m i) := by
  obtain ⟨I, hI⟩ := RelCWComplex.cellFrontier_subset_finite_openCell (C := C) m i
  refine Disjoint.mono_left hI (disjoint_union_left.2 ⟨(RelCWComplex.disjointBase m i).symm, ?_⟩)
  refine disjoint_iUnion₂_left.2 fun k hk ↦ disjoint_iUnion₂_left.2 fun j _ ↦ ?_
  exact RelCWComplex.disjoint_openCell_of_ne fun h ↦ hk.ne (Sigma.mk.inj_iff.1 h).1

private lemma closedCell_diff_openCell_eq_cellFrontier {Y : Type*} [TopologicalSpace Y]
    {C D : Set Y} [RelCWComplex C D] (m : ℕ) (i : cell C m) :
    closedCell (C := C) m i \ openCell (C := C) m i = cellFrontier (C := C) m i := by
  rw [← RelCWComplex.cellFrontier_union_openCell_eq_closedCell, union_sdiff_cancel_right]
  exact (disjoint_cellFrontier_openCell_self m i).le_bot

/-- **Cell frontier of a product cell on `Fin n → X`.** A tuple `x : Fin n → X` lies in the
boundary `cellFrontier d ((cellPiFinEquiv X n d).symm c)` if and only if every coordinate `x j`
lies in `closedCell (c.1.1 j) (c.2 j)` and at least one coordinate lies in
`cellFrontier (c.1.1 j) (c.2 j)`. -/
@[simp, grind =]
theorem cellFrontier_cellPiFinEquiv_symm {n d : ℕ} (c : PiCellIndex X n d) :
    cellFrontier (C := (@univ (Fin n → X))) d ((cellPiFinEquiv X n d).symm c) =
      {x : Fin n → X |
        (∀ j : Fin n, x j ∈ closedCell (C := (@univ X)) (c.1.1 j) (c.2 j)) ∧
          ∃ j : Fin n, x j ∈ cellFrontier (C := (@univ X)) (c.1.1 j) (c.2 j)} := by
  rw [← closedCell_diff_openCell_eq_cellFrontier, closedCell_cellPiFinEquiv_symm,
    openCell_cellPiFinEquiv_symm]
  ext x
  simp only [mem_sdiff, mem_ofPred_eq, not_forall]
  refine and_congr_right fun hx ↦ exists_congr fun j ↦ ?_
  rw [← closedCell_diff_openCell_eq_cellFrontier]
  exact ⟨fun hno ↦ ⟨hx j, hno⟩, fun h ↦ h.2⟩

/-- **Multi-degree cell count on `Fin n → X`.** The number of `d`-cells of `cwComplexPiFin X n`
equals the sum over all `n`-tuples of natural numbers summing to `d` of the product of the factor
cell counts. -/
theorem nat_card_cell_piFin (n d : ℕ) :
    Nat.card (cell (@univ (Fin n → X)) d) =
      ∑ f ∈ Finset.Nat.antidiagonalTuple n d,
        ∏ j : Fin n, Nat.card (cell (@univ X) (f j)) := by
  have (m : ℕ) : _root_.Finite (cell (@univ X) m) := RelCWComplex.FiniteType.finite_cell m
  let eAntidiag : {f : Fin n → ℕ // ∑ j, f j = d} ≃ ↥(Finset.Nat.antidiagonalTuple n d) :=
    Equiv.subtypeEquivRight fun _ ↦ Finset.Nat.mem_antidiagonalTuple.symm
  have : Fintype {f : Fin n → ℕ // ∑ j, f j = d} := Fintype.ofEquiv _ eAntidiag.symm
  rw [Nat.card_congr (cellPiFinEquiv X n d)]
  dsimp only [PiCellIndex]
  rw [Nat.card_sigma]
  simp only [Nat.card_pi]
  rw [← eAntidiag.symm.sum_comp]
  dsimp only [eAntidiag, Equiv.subtypeEquivRight]
  exact Finset.sum_coe_sort (Finset.Nat.antidiagonalTuple n d)
    fun f ↦ ∏ j : Fin n, Nat.card (cell (@univ X) (f j))

end PiFin

/-! ### 3. One-Dimensional CW Complex Specialization -/

section OneDimEquiv

variable {X : Type u} [TopologicalSpace X] [CWComplex (@univ X)]

private def oneDimDeg : cell (@univ X) 0 ⊕ cell (@univ X) 1 → ℕ
  | .inl _ => 0
  | .inr _ => 1

private def oneDimCell (s : cell (@univ X) 0 ⊕ cell (@univ X) 1) :
    cell (@univ X) (oneDimDeg s) :=
  match s with
  | .inl v => v
  | .inr e => e

private def cellToOneDimSum (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m)) :
    (m : ℕ) → cell (@univ X) m → cell (@univ X) 0 ⊕ cell (@univ X) 1
  | 0, v => .inl v
  | 1, e => .inr e
  | m + 2, c => (hdim (m + 2) (by omega)).elim c

private lemma oneDimDeg_eq_ite (s : cell (@univ X) 0 ⊕ cell (@univ X) 1) :
    oneDimDeg s = if s.isRight then 1 else 0 := by cases s <;> rfl

private lemma oneDimDeg_cellToOneDimSum (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m)) :
    ∀ (m : ℕ) (x : cell (@univ X) m), oneDimDeg (cellToOneDimSum hdim m x) = m
  | 0, _ => rfl
  | 1, _ => rfl
  | m + 2, x => (hdim (m + 2) (by omega)).elim x

private lemma oneDimCell_cellToOneDimSum (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m)) :
    ∀ (m : ℕ) (x : cell (@univ X) m), HEq (oneDimCell (cellToOneDimSum hdim m x)) x
  | 0, _ => HEq.rfl
  | 1, _ => HEq.rfl
  | m + 2, x => (hdim (m + 2) (by omega)).elim x

/-- When `(Set.univ : Set X)` has no cells of dimension `≥ 2`, `PiCellIndex X n d` is canonically
equivalent to tuples `σ : Fin n → cell _ 0 ⊕ cell _ 1` having exactly `d` `1`-cell coordinates. -/
def oneDimPiCellIndexEquiv (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m)) (n d : ℕ) :
    PiCellIndex X n d ≃
      {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
        (Finset.univ.filter fun j ↦ (σ j).isRight).card = d} where
  toFun c :=
    ⟨fun j ↦ cellToOneDimSum hdim (c.1.1 j) (c.2 j), by
      rw [Finset.card_filter]
      have hdeg_eq (j : Fin n) :
          (if (cellToOneDimSum hdim (c.1.1 j) (c.2 j)).isRight then 1 else 0) = c.1.1 j :=
        (oneDimDeg_eq_ite _).symm.trans (oneDimDeg_cellToOneDimSum hdim (c.1.1 j) (c.2 j))
      simpa only [hdeg_eq] using c.1.2⟩
  invFun σ :=
    ⟨⟨fun j ↦ oneDimDeg (σ.1 j), by simp_rw [oneDimDeg_eq_ite, ← Finset.card_filter]; exact σ.2⟩,
      fun j ↦ oneDimCell (σ.1 j)⟩
  left_inv c :=
    PiCellIndex.ext (funext fun j ↦ oneDimDeg_cellToOneDimSum hdim (c.1.1 j) (c.2 j))
      (fun j ↦ oneDimCell_cellToOneDimSum hdim (c.1.1 j) (c.2 j))
  right_inv σ := Subtype.ext (funext fun j ↦ by dsimp only; cases σ.1 j <;> rfl)

end OneDimEquiv

section OneDimPiFin

variable {X : Type u} [TopologicalSpace X] [CWComplex (@univ X)] [RelCWComplex.Finite (@univ X)]

attribute [local instance] cwComplexPiFin finite_cwComplexPiFin

/-- **Cell equivalence for powers of a `1`-dimensional finite CW complex.** When
`(Set.univ : Set X)` has no cells in dimensions `≥ 2`, the `d`-cells of `cwComplexPiFin X n`
correspond bijectively to tuples `σ : Fin n → cell _ 0 ⊕ cell _ 1` with exactly `d` `1`-cell
coordinates. -/
def oneDimCellPiFinEquiv (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m)) (n d : ℕ) :
    cell (@univ (Fin n → X)) d ≃
      {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
        (Finset.univ.filter fun j ↦ (σ j).isRight).card = d} :=
  (cellPiFinEquiv X n d).trans (oneDimPiCellIndexEquiv hdim n d)

/-- `oneDimCellPiFinEquiv` factors through `cellPiFinEquiv` and `oneDimPiCellIndexEquiv`. -/
lemma oneDimCellPiFinEquiv_apply (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {n d : ℕ} (i : cell (@univ (Fin n → X)) d) :
    oneDimCellPiFinEquiv hdim n d i = oneDimPiCellIndexEquiv hdim n d (cellPiFinEquiv X n d i) := by
  rfl

/-- Inverse of `oneDimCellPiFinEquiv` expressed via `cellPiFinEquiv` and
`oneDimPiCellIndexEquiv`. -/
lemma oneDimCellPiFinEquiv_symm_apply (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m)) {n d : ℕ}
    (σ : {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
      (Finset.univ.filter fun j ↦ (σ j).isRight).card = d}) :
    (oneDimCellPiFinEquiv hdim n d).symm σ =
      (cellPiFinEquiv X n d).symm ((oneDimPiCellIndexEquiv hdim n d).symm σ) := by rfl

/-- **Open cells of `Fin n → X` for a `1`-dimensional CW complex.** The open `d`-cell indexed by
`σ` consists of tuples `x : Fin n → X` pinned to `map 0 v ![]` where `σ j = .inl v` and lying in
`openCell 1 e` where `σ j = .inr e`. -/
@[simp, grind =]
theorem openCell_oneDimCellPiFinEquiv_symm (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {n d : ℕ}
    (σ : {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
      (Finset.univ.filter fun j ↦ (σ j).isRight).card = d}) :
    openCell (C := (@univ (Fin n → X))) d ((oneDimCellPiFinEquiv hdim n d).symm σ) =
      {x : Fin n → X | ∀ j : Fin n,
        match σ.1 j with
        | .inl v => x j = map (C := (@univ X)) 0 v ![]
        | .inr e => x j ∈ openCell (C := (@univ X)) 1 e} := by
  rw [oneDimCellPiFinEquiv_symm_apply, openCell_cellPiFinEquiv_symm]
  ext x
  refine forall_congr' fun j ↦ ?_
  change x j ∈ openCell (C := (@univ X)) (oneDimDeg (σ.1 j)) (oneDimCell (σ.1 j)) ↔ _
  cases σ.1 j with
  | inl v =>
    change x j ∈ openCell (C := (@univ X)) 0 v ↔ x j = map (C := (@univ X)) 0 v ![]
    rw [openCell_zero_eq_singleton, mem_singleton_iff]
  | inr e => rfl

/-- Pointwise membership characterization of `openCell` under
`(oneDimCellPiFinEquiv hdim n d).symm`. -/
theorem mem_openCell_oneDimCellPiFinEquiv_symm_iff
    (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m)) {n d : ℕ}
    {σ : {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
      (Finset.univ.filter fun j ↦ (σ j).isRight).card = d}} {x : Fin n → X} :
    x ∈ openCell (C := (@univ (Fin n → X))) d ((oneDimCellPiFinEquiv hdim n d).symm σ) ↔
      ∀ j : Fin n,
        match σ.1 j with
        | .inl v => x j = map (C := (@univ X)) 0 v ![]
        | .inr e => x j ∈ openCell (C := (@univ X)) 1 e := by simp

/-- **Closed cells of `Fin n → X` for a `1`-dimensional CW complex.** The closed `d`-cell indexed
by `σ` consists of tuples `x : Fin n → X` pinned to `map 0 v ![]` where `σ j = .inl v` and lying
in `closedCell 1 e` where `σ j = .inr e`. -/
@[simp, grind =]
theorem closedCell_oneDimCellPiFinEquiv_symm (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {n d : ℕ}
    (σ : {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
      (Finset.univ.filter fun j ↦ (σ j).isRight).card = d}) :
    closedCell (C := (@univ (Fin n → X))) d ((oneDimCellPiFinEquiv hdim n d).symm σ) =
      {x : Fin n → X | ∀ j : Fin n,
        match σ.1 j with
        | .inl v => x j = map (C := (@univ X)) 0 v ![]
        | .inr e => x j ∈ closedCell (C := (@univ X)) 1 e} := by
  rw [oneDimCellPiFinEquiv_symm_apply, closedCell_cellPiFinEquiv_symm]
  ext x
  refine forall_congr' fun j ↦ ?_
  change x j ∈ closedCell (C := (@univ X)) (oneDimDeg (σ.1 j)) (oneDimCell (σ.1 j)) ↔ _
  cases σ.1 j with
  | inl v =>
    change x j ∈ closedCell (C := (@univ X)) 0 v ↔ x j = map (C := (@univ X)) 0 v ![]
    rw [closedCell_zero_eq_singleton, mem_singleton_iff]
  | inr e => rfl

/-- Pointwise membership characterization of `closedCell` under
`(oneDimCellPiFinEquiv hdim n d).symm`. -/
theorem mem_closedCell_oneDimCellPiFinEquiv_symm_iff
    (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m)) {n d : ℕ}
    {σ : {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
      (Finset.univ.filter fun j ↦ (σ j).isRight).card = d}} {x : Fin n → X} :
    x ∈ closedCell (C := (@univ (Fin n → X))) d ((oneDimCellPiFinEquiv hdim n d).symm σ) ↔
      ∀ j : Fin n,
        match σ.1 j with
        | .inl v => x j = map (C := (@univ X)) 0 v ![]
        | .inr e => x j ∈ closedCell (C := (@univ X)) 1 e := by simp

/-- **Dimension bound on `Fin n → X` for a `1`-dimensional CW complex.** There are no `d`-cells on
`(Set.univ : Set (Fin n → X))` in dimensions `d > n`. -/
theorem isEmpty_cell_piFin_of_gt (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {n d : ℕ} (hnd : n < d) : IsEmpty (cell (@univ (Fin n → X)) d) := by
  refine (oneDimCellPiFinEquiv hdim n d).isEmpty_congr.2 ⟨fun σ ↦ ?_⟩
  have hle : (Finset.univ.filter fun j : Fin n ↦ (σ.1 j).isRight).card ≤ n :=
    (Finset.card_filter_le _ _).trans_eq (Finset.card_fin n)
  omega

/-- **Binomial cell-count formula on `Fin n → X` for a `1`-dimensional CW complex.** The number of
`d`-cells of `cwComplexPiFin X n` is `n.choose d * #(0-cells)^(n - d) * #(1-cells)^d` (vanishing
for `d > n`). -/
theorem nat_card_cell_piFin_of_oneDim (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    (n d : ℕ) :
    Nat.card (cell (@univ (Fin n → X)) d) =
      n.choose d * Nat.card (cell (@univ X) 0) ^ (n - d) *
        Nat.card (cell (@univ X) 1) ^ d := by
  induction n generalizing d with
  | zero =>
    cases d with
    | zero =>
      have : Unique (cell (@univ (Fin 0 → X)) 0) :=
        { default := ⟨Fin.elim0, mem_univ _⟩, uniq := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
      simp
    | succ k =>
      have := isEmpty_cell_piFin_of_gt hdim (Nat.zero_lt_succ k)
      simp
  | succ n ih =>
    let e := PaperLib.Fin.consHomeomorph (fun _ : Fin (n + 1) ↦ X)
    let hC := image_consHomeomorph_univ_prod_univ X n
    let hD : e '' (∅ : Set (X × (Fin n → X))) = (∅ : Set (Fin (n + 1) → X)) := image_empty e
    have hstep : Nat.card (cell (@univ (Fin (n + 1) → X)) d) =
        ∑ pq ∈ Finset.antidiagonal d,
          Nat.card (cell (@univ X) pq.1) * Nat.card (cell (@univ (Fin n → X)) pq.2) :=
      (Nat.card_congr (e.isClosedEmbedding.relCWComplexCellEquiv hC hD d)).trans
        (TauCeti.nat_card_cell_prod (C := (@univ X)) (D := (@univ (Fin n → X))) d)
    rw [hstep]
    cases d with
    | zero => simp [ih 0, pow_succ']
    | succ k =>
      have hsub : ({(0, k + 1), (1, k)} : Finset (ℕ × ℕ)) ⊆ Finset.antidiagonal (k + 1) := by
        intro pq hpq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hpq
        rcases hpq with rfl | rfl <;> rw [Finset.mem_antidiagonal] <;> omega
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair (by simp), ih (k + 1), ih k]
        rcases lt_trichotomy k n with hkn | rfl | hnk
        · have hsub_eq : n - k = (n - (k + 1)) + 1 := by omega
          have hsub_succ : n + 1 - (k + 1) = n - k := by omega
          rw [hsub_succ, hsub_eq, pow_succ', Nat.choose_succ_succ]
          ring
        · simp [pow_succ']
        · have h1 : n.choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          have h2 : n.choose k = 0 := Nat.choose_eq_zero_of_lt hnk
          have h3 : (n + 1).choose (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
          simp [h1, h2, h3]
      · rintro ⟨p, q⟩ hpq hnot
        rw [Finset.mem_antidiagonal] at hpq
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, not_or] at hnot
        have hp2 : 2 ≤ p := by
          rcases p with _ | _ | p
          · exact False.elim (hnot.1 ⟨rfl, by omega⟩)
          · exact False.elim (hnot.2 ⟨rfl, by omega⟩)
          · omega
        have := hdim p hp2
        simp

end OneDimPiFin

/-! ### 4. Upward-Closed Zero-Cell Support Subcomplexes -/

section ZeroCellSupport

variable {X : Type u} [TopologicalSpace X] [CWComplex (@univ X)]

/-- The `0`-cell support `{v | ∃ j, σ j = .inl v}` of a `0`/`1`-cell tuple
`σ : Fin n → cell (Set.univ : Set X) 0 ⊕ cell (Set.univ : Set X) 1`. -/
@[expose]
def oneDimZeroCellSupport {n : ℕ} (σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1) :
    Set (cell (@univ X) 0) :=
  {v | ∃ j : Fin n, σ j = .inl v}

lemma oneDimZeroCellSupport_def {n : ℕ} (σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1) :
    oneDimZeroCellSupport σ = {v | ∃ j : Fin n, σ j = .inl v} := rfl

@[grind =]
lemma mem_oneDimZeroCellSupport_iff {n : ℕ}
    {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1} {v : cell (@univ X) 0} :
    v ∈ oneDimZeroCellSupport σ ↔ ∃ j : Fin n, σ j = .inl v := Iff.rfl

/-- The set of `0`-cells of `(Set.univ : Set X)` visited by a tuple `x : Fin n → X`, namely
`{v | map 0 v ![] ∈ Set.range x}`. -/
@[expose]
def zeroCellRange {n : ℕ} (x : Fin n → X) : Set (cell (@univ X) 0) :=
  {v | map (C := (@univ X)) 0 v ![] ∈ range x}

lemma zeroCellRange_def {n : ℕ} (x : Fin n → X) :
    zeroCellRange x = {v | map (C := (@univ X)) 0 v ![] ∈ range x} := rfl

@[simp, grind =]
lemma mem_zeroCellRange_iff {n : ℕ} {x : Fin n → X} {v : cell (@univ X) 0} :
    v ∈ zeroCellRange x ↔ map (C := (@univ X)) 0 v ![] ∈ range x := Iff.rfl

lemma mem_zeroCellRange_iff_exists {n : ℕ} {x : Fin n → X} {v : cell (@univ X) 0} :
    v ∈ zeroCellRange x ↔ ∃ j : Fin n, x j = map (C := (@univ X)) 0 v ![] := by simp

end ZeroCellSupport

section ZeroCellSupportSubcomplex

variable {X : Type u} [TopologicalSpace X] [CWComplex (@univ X)] [RelCWComplex.Finite (@univ X)]

attribute [local instance] cwComplexPiFin finite_cwComplexPiFin

/-- **Exact `0`-cell support on open product cells.** Because every open `1`-cell is disjoint from
every `0`-cell singleton `{map 0 v ![]}`, any point `x` in the open `d`-cell indexed by `σ` visits
precisely the `0`-cells in `oneDimZeroCellSupport σ.1`. -/
theorem zeroCellRange_eq_of_mem_openCell
    (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m)) {n d : ℕ}
    {σ : {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
      (Finset.univ.filter fun j ↦ (σ j).isRight).card = d}} {x : Fin n → X}
    (hx : x ∈ openCell (C := (@univ (Fin n → X))) d
      ((oneDimCellPiFinEquiv hdim n d).symm σ)) :
    zeroCellRange x = oneDimZeroCellSupport σ.1 := by
  rw [mem_openCell_oneDimCellPiFinEquiv_symm_iff] at hx
  ext v
  rw [mem_zeroCellRange_iff_exists, mem_oneDimZeroCellSupport_iff]
  refine ⟨fun ⟨j, hxj⟩ ↦ ⟨j, ?_⟩, fun ⟨j, hσj⟩ ↦ ⟨j, by simpa [hσj] using hx j⟩⟩
  have hxj' := hx j
  cases hσj : σ.1 j with
  | inl w =>
    rw [hσj] at hxj'
    obtain rfl : v = w := injective_map_zero (@univ X) (hxj.symm.trans hxj')
    rfl
  | inr e =>
    rw [hσj, hxj] at hxj'
    have hv0 : map (C := (@univ X)) 0 v ![] ∈ openCell (C := (@univ X)) 0 v := by
      simp [openCell_zero_eq_singleton]
    exact False.elim ((disjoint_openCell_of_ne (by simp)).notMem_of_mem_left hv0 hxj')

/-- **Lower bound on visited `0`-cells across closed product cells.** Every point `y` in the closed
`d`-cell indexed by `σ` visits at least all `0`-cells in `oneDimZeroCellSupport σ.1` (and possibly
additional `0`-cells where `1`-cell coordinates degenerate onto their endpoints). -/
theorem oneDimZeroCellSupport_subset_zeroCellRange_of_mem_closedCell
    (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m)) {n d : ℕ}
    {σ : {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
      (Finset.univ.filter fun j ↦ (σ j).isRight).card = d}} {y : Fin n → X}
    (hy : y ∈ closedCell (C := (@univ (Fin n → X))) d
      ((oneDimCellPiFinEquiv hdim n d).symm σ)) :
    oneDimZeroCellSupport σ.1 ⊆ zeroCellRange y := by
  rw [mem_closedCell_oneDimCellPiFinEquiv_symm_iff] at hy
  rintro v ⟨j, hσj⟩
  exact mem_zeroCellRange_iff_exists.2 ⟨j, by simpa [hσj] using hy j⟩

/-- Graded family of product cells on `(Set.univ : Set (Fin n → X))` whose `0`-cell support
satisfies a predicate `P : Set (cell (Set.univ : Set X) 0) → Prop`. -/
@[expose]
def zeroCellSupportCellFamily (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    (P : Set (cell (@univ X) 0) → Prop) (n : ℕ) :
    ∀ d, Set (cell (@univ (Fin n → X)) d) :=
  fun d ↦ {i | P (oneDimZeroCellSupport (oneDimCellPiFinEquiv hdim n d i).1)}

@[simp, grind =]
lemma mem_zeroCellSupportCellFamily_iff (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} {n d : ℕ} {i : cell (@univ (Fin n → X)) d} :
    i ∈ zeroCellSupportCellFamily hdim P n d ↔
      P (oneDimZeroCellSupport (oneDimCellPiFinEquiv hdim n d i).1) := Iff.rfl

/-- **Cellular closedness of upward-closed `0`-cell support cell families.** Whenever `P` is
upward-closed (`Monotone P`), `zeroCellSupportCellFamily hdim P n` is cellularly closed in
`cwComplexPiFin X n`. -/
theorem isCellularClosed_zeroCellSupportCellFamily
    (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) (n : ℕ) :
    IsCellularClosed (@univ (Fin n → X)) (zeroCellSupportCellFamily hdim P n) := by
  rw [isCellularClosed_iff_closedCell_subset]
  intro d i hi y hy
  have hy_open : y ∈ ⋃ (m : ℕ) (k : cell (@univ (Fin n → X)) m),
      openCell (C := (@univ (Fin n → X))) m k := by
    rw [iUnion_openCell_eq_complex]; exact mem_univ y
  obtain ⟨m, k, hyk⟩ := mem_iUnion₂.1 hy_open
  let σ := oneDimCellPiFinEquiv hdim n d i
  let τ := oneDimCellPiFinEquiv hdim n m k
  have hy_closed : y ∈ closedCell (C := (@univ (Fin n → X))) d
      ((oneDimCellPiFinEquiv hdim n d).symm σ) := by simpa [σ] using hy
  have hy_open' : y ∈ openCell (C := (@univ (Fin n → X))) m
      ((oneDimCellPiFinEquiv hdim n m).symm τ) := by simpa [τ] using hyk
  have hsub : oneDimZeroCellSupport σ.1 ⊆ oneDimZeroCellSupport τ.1 :=
    (oneDimZeroCellSupport_subset_zeroCellRange_of_mem_closedCell hdim hy_closed).trans_eq
      (zeroCellRange_eq_of_mem_openCell hdim hy_open')
  exact mem_iUnion₂.2 ⟨m, ⟨k, hP hsub hi⟩, hyk⟩

end ZeroCellSupportSubcomplex

section ZeroCellSupportSubcomplexT2

variable {X : Type u} [TopologicalSpace X] [T2Space X] [CWComplex (@univ X)]
  [RelCWComplex.Finite (@univ X)]

attribute [local instance] cwComplexPiFin finite_cwComplexPiFin

/-- **Subcomplex of `Fin n → X` cut out by an upward-closed `0`-cell support predicate.** Given a
Hausdorff `1`-dimensional finite CW complex `(Set.univ : Set X)` and an upward-closed predicate `P`
on subsets of `0`-cells, `zeroCellSupportSubcomplex hdim hP n` is the `CWComplex.Subcomplex` of
`cwComplexPiFin X n` consisting of all tuples whose visited `0`-cells satisfy `P`. -/
def zeroCellSupportSubcomplex (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) (n : ℕ) :
    Subcomplex (@univ (Fin n → X)) :=
  Subcomplex.ofIsCellularClosed (isCellularClosed_zeroCellSupportCellFamily hdim hP n)

@[simp, grind =]
lemma zeroCellSupportSubcomplex_I (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) (n d : ℕ) :
    (zeroCellSupportSubcomplex hdim hP n).I d = zeroCellSupportCellFamily hdim P n d := by rfl

/-- **Underlying carrier of `zeroCellSupportSubcomplex`.** As a subset of `Fin n → X`,
`zeroCellSupportSubcomplex hdim hP n` is `{x : Fin n → X | P {v | map 0 v ![] ∈ Set.range x}}`. -/
@[simp, norm_cast, grind =]
theorem coe_zeroCellSupportSubcomplex (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) (n : ℕ) :
    (zeroCellSupportSubcomplex hdim hP n : Set (Fin n → X)) =
      {x : Fin n → X | P {v | map (C := (@univ X)) 0 v ![] ∈ range x}} := by
  rw [zeroCellSupportSubcomplex, Subcomplex.coe_ofIsCellularClosed]
  ext x
  simp only [mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨d, ⟨i, hi⟩, hx⟩
    have hx' : x ∈ openCell (C := (@univ (Fin n → X))) d
        ((oneDimCellPiFinEquiv hdim n d).symm (oneDimCellPiFinEquiv hdim n d i)) := by
      simpa using hx
    rwa [← zeroCellRange_def, zeroCellRange_eq_of_mem_openCell hdim hx']
  · intro hxP
    have hx_open : x ∈ ⋃ (d : ℕ) (i : cell (@univ (Fin n → X)) d),
        openCell (C := (@univ (Fin n → X))) d i := by
      rw [iUnion_openCell_eq_complex]; exact mem_univ x
    obtain ⟨d, i, hxi⟩ := mem_iUnion₂.1 hx_open
    have hxi' : x ∈ openCell (C := (@univ (Fin n → X))) d
        ((oneDimCellPiFinEquiv hdim n d).symm (oneDimCellPiFinEquiv hdim n d i)) := by
      simpa using hxi
    refine ⟨d, ⟨i, ?_⟩, hxi⟩
    rwa [mem_zeroCellSupportCellFamily_iff, ← zeroCellRange_eq_of_mem_openCell hdim hxi',
      zeroCellRange_def]

/-- Pointwise membership in `zeroCellSupportSubcomplex hdim hP n`. -/
@[simp, grind =]
lemma mem_zeroCellSupportSubcomplex_iff (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) {n : ℕ} {x : Fin n → X} :
    x ∈ zeroCellSupportSubcomplex hdim hP n ↔
      P {v | map (C := (@univ X)) 0 v ![] ∈ range x} := by
  rw [← SetLike.mem_coe, coe_zeroCellSupportSubcomplex, mem_ofPred_eq]

/-- Any subset of `Fin n → X` defined by an upward-closed predicate `P` on visited `0`-cells is
closed in `Fin n → X`. -/
theorem isClosed_setOf_zeroCellRange (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) (n : ℕ) :
    IsClosed {x : Fin n → X | P {v | map (C := (@univ X)) 0 v ![] ∈ range x}} :=
  coe_zeroCellSupportSubcomplex hdim hP n ▸ (zeroCellSupportSubcomplex hdim hP n).closed

/-- The subcomplex `zeroCellSupportSubcomplex hdim hP n` is cellularly finite. -/
theorem finite_zeroCellSupportSubcomplex (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) (n : ℕ) :
    RelCWComplex.Finite (zeroCellSupportSubcomplex hdim hP n : Set (Fin n → X)) :=
  inferInstance

/-- **Finite CW type of vertex-anchored configuration spaces.** For any Hausdorff `1`-dimensional
finite CW complex `(Set.univ : Set X)` and upward-closed predicate `P` on subsets of `0`-cells, the
subspace `{x : Fin n → X // P {v | map 0 v ![] ∈ Set.range x}}` has `TauCeti.FiniteCWType`. -/
theorem finiteCWType_subtype_of_monotone_zeroCellRange
    (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) (n : ℕ) :
    TauCeti.FiniteCWType
      {x : Fin n → X // P {v | map (C := (@univ X)) 0 v ![] ∈ range x}} :=
  (Homeomorph.setCongr (coe_zeroCellSupportSubcomplex hdim hP n).symm).finiteCWType

/-- **Cell indexing equivalence for `zeroCellSupportSubcomplex`.** The `d`-cells of
`zeroCellSupportSubcomplex hdim hP n` correspond bijectively to `0`/`1`-cell tuples
`σ : Fin n → cell _ 0 ⊕ cell _ 1` with `d` `1`-cells whose `0`-cell support satisfies `P`. -/
def cellZeroCellSupportSubcomplexEquiv (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) (n d : ℕ) :
    cell (zeroCellSupportSubcomplex hdim hP n : Set (Fin n → X)) d ≃
      {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
        (Finset.univ.filter fun j ↦ (σ j).isRight).card = d ∧ P (oneDimZeroCellSupport σ)} where
  toFun i := ⟨(oneDimCellPiFinEquiv hdim n d i.1).1, (oneDimCellPiFinEquiv hdim n d i.1).2, i.2⟩
  invFun σ :=
    ⟨(oneDimCellPiFinEquiv hdim n d).symm ⟨σ.1, σ.2.1⟩, by
      rw [zeroCellSupportSubcomplex_I, mem_zeroCellSupportCellFamily_iff, Equiv.apply_symm_apply]
      exact σ.2.2⟩
  left_inv i := Subtype.ext (by simp)
  right_inv σ := Subtype.ext (by simp)

@[grind =]
lemma val_cellZeroCellSupportSubcomplexEquiv_symm
    (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) {n d : ℕ}
    (σ : {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
      (Finset.univ.filter fun j ↦ (σ j).isRight).card = d ∧ P (oneDimZeroCellSupport σ)}) :
    ((cellZeroCellSupportSubcomplexEquiv hdim hP n d).symm σ).1 =
      (oneDimCellPiFinEquiv hdim n d).symm ⟨σ.1, σ.2.1⟩ := by rfl

/-- Open cell characterization inside `zeroCellSupportSubcomplex hdim hP n`. -/
@[grind =]
theorem openCell_cellZeroCellSupportSubcomplexEquiv_symm
    (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) {n d : ℕ}
    (σ : {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
      (Finset.univ.filter fun j ↦ (σ j).isRight).card = d ∧ P (oneDimZeroCellSupport σ)}) :
    openCell (C := (zeroCellSupportSubcomplex hdim hP n : Set (Fin n → X))) d
        ((cellZeroCellSupportSubcomplexEquiv hdim hP n d).symm σ) =
      {x : Fin n → X | ∀ j : Fin n,
        match σ.1 j with
        | .inl v => x j = map (C := (@univ X)) 0 v ![]
        | .inr e => x j ∈ openCell (C := (@univ X)) 1 e} := by
  rw [RelCWComplex.Subcomplex.openCell_eq, val_cellZeroCellSupportSubcomplexEquiv_symm,
    openCell_oneDimCellPiFinEquiv_symm]

/-- Closed cell characterization inside `zeroCellSupportSubcomplex hdim hP n`. -/
@[grind =]
theorem closedCell_cellZeroCellSupportSubcomplexEquiv_symm
    (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) {n d : ℕ}
    (σ : {σ : Fin n → cell (@univ X) 0 ⊕ cell (@univ X) 1 //
      (Finset.univ.filter fun j ↦ (σ j).isRight).card = d ∧ P (oneDimZeroCellSupport σ)}) :
    closedCell (C := (zeroCellSupportSubcomplex hdim hP n : Set (Fin n → X))) d
        ((cellZeroCellSupportSubcomplexEquiv hdim hP n d).symm σ) =
      {x : Fin n → X | ∀ j : Fin n,
        match σ.1 j with
        | .inl v => x j = map (C := (@univ X)) 0 v ![]
        | .inr e => x j ∈ closedCell (C := (@univ X)) 1 e} := by
  rw [RelCWComplex.Subcomplex.closedCell_eq, val_cellZeroCellSupportSubcomplexEquiv_symm,
    closedCell_oneDimCellPiFinEquiv_symm]

/-- `zeroCellSupportSubcomplex hdim hP n` has no cells in dimensions `d > n`. -/
theorem isEmpty_cell_zeroCellSupportSubcomplex_of_gt
    (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m))
    {P : Set (cell (@univ X) 0) → Prop} (hP : Monotone P) {n d : ℕ} (hnd : n < d) :
    IsEmpty (cell (zeroCellSupportSubcomplex hdim hP n : Set (Fin n → X)) d) := by
  have := isEmpty_cell_piFin_of_gt hdim hnd
  rw [Subcomplex.cell_def]
  infer_instance

end ZeroCellSupportSubcomplexT2

/-! ### 5. Domain-Authentic Non-Vacuity Witnesses -/

section Witnesses

/-- Domain-authentic non-vacuity benchmark on the figure-eight graph (wedge of two circles): there
exists a non-discrete Hausdorff finite `1`-dimensional CW complex `(Set.univ : Set X)` with `1`
`0`-cell and `2` `1`-cells whose `2`-fold Cartesian power `cwComplexPiFin X 2` has `(1, 4, 4, 0)`
cells in dimensions `(0, 1, 2, 3)`, and whose vertex-anchored subcomplex requiring the `0`-cell to
be visited is a nonempty proper finite CW subcomplex with `0` `2`-cells. -/
theorem exists_nontrivial_piFin_and_zeroCellSupportSubcomplex :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : CWComplex (@univ X))
      (_ : RelCWComplex.Finite (@univ X))
      (hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m)),
      ¬ DiscreteTopology X ∧
      (let _ := cwComplexPiFin X 2
       Nat.card (cell (@univ (Fin 2 → X)) 0) = 1 ∧
       Nat.card (cell (@univ (Fin 2 → X)) 1) = 4 ∧
       Nat.card (cell (@univ (Fin 2 → X)) 2) = 4 ∧
       IsEmpty (cell (@univ (Fin 2 → X)) 3) ∧
       let hP : Monotone (fun S : Set (cell (@univ X) 0) ↦ (univ : Set _) ⊆ S) :=
         fun _ _ h hsub ↦ hsub.trans h
       let E := zeroCellSupportSubcomplex hdim hP 2
       (E : Set (Fin 2 → X)).Nonempty ∧
       (E : Set (Fin 2 → X)) ≠ univ ∧
       Nat.card (cell (E : Set (Fin 2 → X)) 2) = 0) := by
  let X := TauCeti.WedgeSum fun _ : Fin 2 ↦ (1 : Circle)
  let hdim : ∀ m, 2 ≤ m → IsEmpty (cell (@univ X) m) :=
    fun _ hm ↦ TauCeti.WedgeSum.isEmpty_cell_circleCWComplex hm
  have hcard0 : Nat.card (cell (@univ X) 0) = 1 := Nat.card_unique
  have hcard1 : Nat.card (cell (@univ X) 1) = 2 := by
    rw [Nat.card_congr TauCeti.WedgeSum.circleCellOneEquiv]; simp
  have hndisc : ¬ DiscreteTopology X := by
    intro hdisc
    let a : X := TauCeti.WedgeSum.incl (fun _ : Fin 2 ↦ (1 : Circle)) 0 1
    let b : X := TauCeti.WedgeSum.incl (fun _ : Fin 2 ↦ (1 : Circle)) 0 (-1)
    have hab : a ≠ b := fun h ↦ by
      have h' : ((1 : Circle) : ℂ) = ((-1 : Circle) : ℂ) :=
        congrArg Subtype.val
          ((TauCeti.WedgeSum.incl_inj (x := fun _ : Fin 2 ↦ (1 : Circle)) (i := 0)).1 h)
      norm_num at h'
    obtain ⟨z, -, hza, hznot⟩ := isPreconnected_univ (α := X) {a} {a}ᶜ
      (isOpen_discrete _) (isOpen_discrete _) (fun y _ ↦ em (y = a))
      ⟨a, mem_univ a, rfl⟩ ⟨b, mem_univ b, hab.symm⟩
    exact hznot hza
  refine ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, hdim, hndisc, ?_⟩
  let _ := cwComplexPiFin X 2
  let _ := finite_cwComplexPiFin X 2
  have hc0 : Nat.card (cell (@univ (Fin 2 → X)) 0) = 1 := by
    norm_num [nat_card_cell_piFin_of_oneDim hdim 2 0, hcard0, hcard1]
  have hc1 : Nat.card (cell (@univ (Fin 2 → X)) 1) = 4 := by
    norm_num [nat_card_cell_piFin_of_oneDim hdim 2 1, hcard0, hcard1]
  have hc2 : Nat.card (cell (@univ (Fin 2 → X)) 2) = 4 := by
    norm_num [nat_card_cell_piFin_of_oneDim hdim 2 2, hcard0, hcard1]
  have hc3 : IsEmpty (cell (@univ (Fin 2 → X)) 3) := isEmpty_cell_piFin_of_gt hdim (by decide)
  let hP : Monotone (fun S : Set (cell (@univ X) 0) ↦ (univ : Set _) ⊆ S) :=
    fun _ _ h hsub ↦ hsub.trans h
  let E := zeroCellSupportSubcomplex hdim hP 2
  let v₀ : cell (@univ X) 0 := default
  have hne : (E : Set (Fin 2 → X)).Nonempty := by
    refine ⟨fun _ ↦ map (C := (@univ X)) 0 v₀ ![], ?_⟩
    rw [coe_zeroCellSupportSubcomplex]
    intro v _
    exact Subsingleton.elim v v₀ ▸ ⟨0, rfl⟩
  have he2_empty : IsEmpty (cell (E : Set (Fin 2 → X)) 2) := by
    refine (cellZeroCellSupportSubcomplexEquiv hdim hP 2 2).isEmpty_congr.2
      ⟨fun ⟨σ, hcard, hS⟩ ↦ ?_⟩
    obtain ⟨j, hj⟩ := hS (mem_univ v₀)
    have hfilter : Finset.univ.filter (fun k : Fin 2 ↦ (σ k).isRight) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by simp [hcard])
    have hj_mem : j ∈ Finset.univ.filter (fun k : Fin 2 ↦ (σ k).isRight) := by
      rw [hfilter]; exact Finset.mem_univ j
    rw [Finset.mem_filter] at hj_mem
    simp [hj] at hj_mem
  have hproper : (E : Set (Fin 2 → X)) ≠ univ := fun heq ↦ by
    have htop : E = ⊤ := SetLike.coe_injective heq
    obtain ⟨c₂⟩ : Nonempty (cell (@univ (Fin 2 → X)) 2) := (Nat.card_pos_iff.1 (by omega)).1
    exact he2_empty.false ⟨c₂, by simp [htop]⟩
  have hcardE2 : Nat.card (cell (E : Set (Fin 2 → X)) 2) = 0 := by simp
  exact ⟨hc0, hc1, hc2, hc3, hne, hproper, hcardE2⟩

end Witnesses

end PaperLib.Topology.CWComplex
