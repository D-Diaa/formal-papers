module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Finite Cellular Chain Complexes, Induced Subcomplexes, and Duality

This module defines finite graded cellular chain complexes over a field `F`, their chain and
cochain spaces, cell supports, bilinear evaluation pairings, cellular homology and cohomology
spaces, cellular subcomplexes and generated subcomplexes `K(A)`, and dual complexes `(K^*, ∂^*)`.

## Main definitions

* `PaperLib.AlgebraicTopology.CellularComplex`: finite graded cellular chain complex over a field
  `F` with boundary operator `∂_q` (`∂_q ∘ ∂_{q+1} = 0`) and graded face poset `faceOrder`.
* `PaperLib.AlgebraicTopology.CellularComplex.Chain`, `TotalCell`, `TotalChain`, `totalBoundary`,
  `coboundary`, `pairing`, `spanCells`, `projCells`, `inclCells`, `blockBoundaryDeg`,
  `blockBoundary`, `Homology`, `bettiNumber`, `Cohomology`, `coBettiNumber`.
* `PaperLib.AlgebraicTopology.CellularComplex.CellularSubcomplex`, `inducedSubcomplex`, `dual`:
  generated subcomplexes and dual complexes.

## References

* Aldo Gonzalez-Lorenzo, Alexandra Bac, Jean-Luc Mari, and Pedro Real (2017),
  "Allowing cycles in discrete Morse theory", Topology and its Applications 228,
  `doi:10.1016/j.topol.2017.05.008`.
* Robin Forman (1998), "Morse Theory for Cell Complexes", Advances in Mathematics 134(1),
  `doi:10.1006/aima.1997.1650`.
* Rudolf Fritsch and Renzo Piccinini (1990), "Cellular Structures in Topology",
  Cambridge University Press, `doi:10.1017/cbo9780511983948`.
* Allen Hatcher (2002), "Algebraic Topology", Cambridge University Press, `ISBN 0-521-79540-0`.
-/

public section

noncomputable section

namespace PaperLib.AlgebraicTopology

/-- A finite graded cellular chain complex `(K, ∂)` over a field `F`, equipped with finitely many
cells in each degree, vanishing cells above `dimBound`, boundary maps `∂_q` satisfying
`∂_q ∘ ∂_{q+1} = 0`, and a dimension-respecting face poset on cells. -/
@[ext]
structure CellularComplex (F : Type*) [Field F] where
  /-- Upper bound on cell dimensions: all cell types in degrees strictly above `dimBound` are
  empty. -/
  dimBound : ℕ
  /-- Type of `q`-dimensional cells of the complex. -/
  Cell : ℕ → Type*
  /-- Finiteness of the set of `q`-cells in each degree. -/
  instFintypeCell : ∀ q, Fintype (Cell q)
  /-- Decidable equality on `q`-cells in each degree. -/
  instDecidableEqCell : ∀ q, DecidableEq (Cell q)
  /-- Vanishing of cell types strictly above `dimBound`. -/
  isEmpty_cell_of_gt : ∀ {q : ℕ}, dimBound < q → IsEmpty (Cell q)
  /-- Cellular boundary map `∂_q : K_q →ₗ[F] K_{q - 1}` (with `∂_0 = 0`). -/
  boundary : ∀ q : ℕ, (Cell q →₀ F) →ₗ[F] (Cell (q - 1) →₀ F)
  /-- The degree-`0` boundary map vanishes identically. -/
  boundary_zero : boundary 0 = 0
  /-- Consecutive boundary maps compose to zero (`∂_q ∘ ∂_{q+1} = 0`). -/
  boundary_comp_succ : ∀ q : ℕ, (boundary q).comp (boundary (q + 1)) = 0
  /-- Face partial order on graded cells `Σ q, Cell q`. -/
  faceOrder : PartialOrder (Σ q, Cell q)
  /-- Face order is monotone with respect to cell dimension. -/
  dim_le_of_faceLE : ∀ {x y : Σ q, Cell q}, faceOrder.le x y → x.1 ≤ y.1
  /-- Two `faceOrder`-comparable cells in the same dimension are identical. -/
  eq_of_faceLE_of_dim_eq :
    ∀ {q : ℕ} {τ σ : Cell q}, faceOrder.le ⟨q, τ⟩ ⟨q, σ⟩ → τ = σ
  /-- Every `(q - 1)`-cell in the support of `∂_{q+1}(σ)` is a face of `σ`. -/
  faceLE_of_mem_support_boundary :
    ∀ {q : ℕ} (σ : Cell (q + 1)) (τ : Cell q),
      τ ∈ (boundary (q + 1) (Finsupp.single σ 1)).support →
        faceOrder.le ⟨q, τ⟩ ⟨q + 1, σ⟩

attribute [instance] CellularComplex.instFintypeCell CellularComplex.instDecidableEqCell

namespace CellularComplex

section BasicAPI

variable {F : Type*} [Field F] (K : CellularComplex F)

/-- Space of `q`-chains `K_q = (Cell q →₀ F)` of `K` with coefficients in `F`. -/
abbrev Chain (q : ℕ) : Type _ := K.Cell q →₀ F

/-- Graded type of all cells `Σ q, K.Cell q` of `K`. -/
abbrev TotalCell : Type _ := Σ q : ℕ, K.Cell q

/-- Space of total chains `K = ⨁_q K_q` of `K` with coefficients in `F`. -/
abbrev TotalChain : Type _ := K.TotalCell →₀ F

/-- Equivalence between `K.TotalCell` and `Σ q : Fin (K.dimBound + 1), K.Cell q`. -/
def totalCellEquivFinSigma : K.TotalCell ≃ Σ q : Fin (K.dimBound + 1), K.Cell q where
  toFun e :=
    ⟨⟨e.1, Nat.lt_succ_of_le (not_lt.mp fun hgt ↦ (K.isEmpty_cell_of_gt hgt).false e.2)⟩, e.2⟩
  invFun e := ⟨e.1.1, e.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical `Fintype` instance on `K.TotalCell`. -/
instance instFintypeTotalCell : Fintype K.TotalCell :=
  Fintype.ofEquiv _ K.totalCellEquivFinSigma.symm

/-- Canonical `DecidableEq` instance on `K.TotalCell`. -/
instance instDecidableEqTotalCell : DecidableEq K.TotalCell :=
  fun ⟨q₁, c₁⟩ ⟨q₂, c₂⟩ ↦
    if h : q₁ = q₂ then by
      subst h
      exact if hc : c₁ = c₂ then isTrue (by subst hc; rfl) else isFalse (by
        intro heq
        apply hc
        exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2)
    else isFalse (fun heq ↦ h (congrArg Sigma.fst heq))

/-- Canonical cell basis of `K.Chain q`. -/
def cellBasis (q : ℕ) : Module.Basis (K.Cell q) F (K.Chain q) :=
  Finsupp.basisSingleOne

/-- Definitional unfolding of `CellularComplex.cellBasis`. -/
lemma cellBasis_def (q : ℕ) : K.cellBasis q = Finsupp.basisSingleOne := by rfl

/-- Evaluation of `K.cellBasis q` on a cell `τ`. -/
@[simp, grind =]
lemma cellBasis_apply (q : ℕ) (τ : K.Cell q) :
    K.cellBasis q τ = Finsupp.single τ (1 : F) := by rfl

/-- Canonical cell basis of `K.TotalChain`. -/
def totalCellBasis : Module.Basis K.TotalCell F K.TotalChain :=
  Finsupp.basisSingleOne

/-- Definitional unfolding of `CellularComplex.totalCellBasis`. -/
lemma totalCellBasis_def : K.totalCellBasis = Finsupp.basisSingleOne := by rfl

/-- Evaluation of `K.totalCellBasis` on a total cell `e`. -/
@[simp, grind =]
lemma totalCellBasis_apply (e : K.TotalCell) :
    K.totalCellBasis e = Finsupp.single e (1 : F) := by rfl

/-- Standard coordinate inner pairing `⟨x, y⟩ = ∑ τ, x τ * y τ` on `K.Chain q`. -/
def pairing (q : ℕ) : K.Chain q →ₗ[F] K.Chain q →ₗ[F] F where
  toFun x :=
    { toFun := fun y ↦ ∑ τ : K.Cell q, x τ * y τ
      map_add' := fun y₁ y₂ ↦ by
        simp only [Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c y ↦ by
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ ↦ mul_left_comm _ _ _ }
  map_add' x₁ x₂ := by
    apply LinearMap.ext
    intro y
    change (∑ τ, (x₁ + x₂) τ * y τ) = (∑ τ, x₁ τ * y τ) + (∑ τ, x₂ τ * y τ)
    simp only [Finsupp.coe_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change (∑ τ, (c • x) τ * y τ) = c * (∑ τ, x τ * y τ)
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Definitional unfolding of `CellularComplex.pairing`. -/
lemma pairing_def (q : ℕ) (x y : K.Chain q) :
    K.pairing q x y = ∑ τ : K.Cell q, x τ * y τ := by rfl

/-- Symmetry of the coordinate pairing `K.pairing q`. -/
lemma pairing_comm (q : ℕ) (x y : K.Chain q) : K.pairing q x y = K.pairing q y x :=
  Finset.sum_congr rfl fun τ _ ↦ mul_comm (x τ) (y τ)

/-- Pairing with a basis vector `Finsupp.single τ 1` extracts the `τ`-coordinate of a chain. -/
@[simp, grind =]
lemma pairing_single_left (q : ℕ) (τ : K.Cell q) (y : K.Chain q) :
    K.pairing q (Finsupp.single τ 1) y = y τ := by
  rw [pairing_def, Finset.sum_eq_single τ
    (fun σ _ hσ ↦ by rw [Finsupp.single_eq_of_ne hσ, zero_mul])
    (fun h ↦ absurd (Finset.mem_univ τ) h), Finsupp.single_eq_same, one_mul]

/-- Pairing on the right with `Finsupp.single τ 1` extracts the `τ`-coordinate of a chain. -/
@[simp, grind =]
lemma pairing_single_right (q : ℕ) (x : K.Chain q) (τ : K.Cell q) :
    K.pairing q x (Finsupp.single τ 1) = x τ := by
  rw [pairing_comm, pairing_single_left]

/-- Nondegeneracy of `K.pairing q`: if `K.pairing q x y = 0` for all `y`, then `x = 0`. -/
lemma eq_zero_of_forall_pairing_eq_zero {q : ℕ} {x : K.Chain q}
    (h : ∀ y : K.Chain q, K.pairing q x y = 0) : x = 0 := by
  ext τ
  have hτ := h (Finsupp.single τ 1)
  rwa [pairing_single_right] at hτ

/-- Nondegeneracy of `K.pairing q` in the left argument. -/
lemma eq_zero_of_forall_pairing_left_eq_zero {q : ℕ} {y : K.Chain q}
    (h : ∀ x : K.Chain q, K.pairing q x y = 0) : y = 0 := by
  ext τ
  have hτ := h (Finsupp.single τ 1)
  rwa [pairing_single_left] at hτ

/-- Cellular coboundary `∂_{q+1}^* : K_q →ₗ[F] K_{q+1}`, the transpose of `∂_{q+1}` with respect
to the coordinate pairing `K.pairing`. -/
def coboundary (q : ℕ) : K.Chain q →ₗ[F] K.Chain (q + 1) where
  toFun x := ∑ σ : K.Cell (q + 1),
    Finsupp.single σ (K.pairing q x (K.boundary (q + 1) (Finsupp.single σ 1)))
  map_add' x₁ x₂ := by
    simp only [map_add, LinearMap.add_apply, Finsupp.single_add, Finset.sum_add_distrib]
  map_smul' c x := by
    ext σ
    rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply,
      Finsupp.finsetSum_apply, Finset.sum_eq_single σ
        (fun τ _ hτ ↦ Finsupp.single_eq_of_ne hτ.symm)
        (fun h ↦ absurd (Finset.mem_univ σ) h),
      Finset.sum_eq_single σ
        (fun τ _ hτ ↦ Finsupp.single_eq_of_ne hτ.symm)
        (fun h ↦ absurd (Finset.mem_univ σ) h),
      Finsupp.single_eq_same, Finsupp.single_eq_same, LinearMap.map_smul,
      LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- Definitional unfolding of `CellularComplex.coboundary`. -/
lemma coboundary_def (q : ℕ) (x : K.Chain q) :
    K.coboundary q x =
      ∑ σ : K.Cell (q + 1),
        Finsupp.single σ (K.pairing q x (K.boundary (q + 1) (Finsupp.single σ 1))) := by rfl

/-- Pointwise evaluation of `K.coboundary q` on a `(q + 1)`-cell `σ`. -/
@[simp, grind =]
lemma coboundary_apply (q : ℕ) (x : K.Chain q) (σ : K.Cell (q + 1)) :
    K.coboundary q x σ = K.pairing q x (K.boundary (q + 1) (Finsupp.single σ 1)) := by
  rw [coboundary_def, Finsupp.finsetSum_apply, Finset.sum_eq_single σ
    (fun τ _ hτ ↦ Finsupp.single_eq_of_ne hτ.symm)
    (fun h ↦ absurd (Finset.mem_univ σ) h), Finsupp.single_eq_same]

/-- Adjointness of `K.coboundary q` and `K.boundary (q + 1)` under `K.pairing`. -/
lemma pairing_coboundary (q : ℕ) (x : K.Chain q) (y : K.Chain (q + 1)) :
    K.pairing (q + 1) (K.coboundary q x) y = K.pairing q x (K.boundary (q + 1) y) := by
  calc
    K.pairing (q + 1) (K.coboundary q x) y
      = ∑ σ : K.Cell (q + 1), y σ * K.pairing q x (K.boundary (q + 1) (Finsupp.single σ 1)) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [coboundary_apply, mul_comm]
    _ = ∑ σ : K.Cell (q + 1), K.pairing q x (y σ • K.boundary (q + 1) (Finsupp.single σ 1)) := by
          refine Finset.sum_congr rfl fun σ _ ↦ ?_
          rw [map_smul, smul_eq_mul]
    _ = K.pairing q x (K.boundary (q + 1) (∑ σ : K.Cell (q + 1), y σ • Finsupp.single σ 1)) := by
          simp only [map_sum, map_smul]
    _ = K.pairing q x (K.boundary (q + 1) y) := by
          congr 2
          ext σ
          rw [Finsupp.finsetSum_apply, Finset.sum_eq_single σ
            (fun τ _ hτ ↦ by simp [Finsupp.single_eq_of_ne hτ.symm])
            (fun h ↦ absurd (Finset.mem_univ σ) h)]
          simp

/-- Consecutive cellular coboundaries compose to zero (`∂_{q+2}^* ∘ ∂_{q+1}^* = 0`). -/
@[simp]
theorem coboundary_comp_succ (q : ℕ) :
    (K.coboundary (q + 1)).comp (K.coboundary q) = 0 := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  apply K.eq_zero_of_forall_pairing_eq_zero
  intro z
  rw [pairing_coboundary, pairing_coboundary]
  have hcomp := LinearMap.congr_fun (K.boundary_comp_succ (q + 1)) z
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcomp
  rw [hcomp, map_zero]

/-- Applying two consecutive coboundary maps to a `q`-chain yields zero. -/
@[simp]
lemma coboundary_coboundary_apply (q : ℕ) (x : K.Chain q) :
    K.coboundary (q + 1) (K.coboundary q x) = 0 :=
  LinearMap.congr_fun (K.coboundary_comp_succ q) x

/-- Submodule of `q`-chains supported on a finite subset `A : Finset (K.Cell q)`. -/
@[expose]
def spanCells {q : ℕ} (A : Finset (K.Cell q)) : Submodule F (K.Chain q) :=
  Finsupp.supported F F (A : Set (K.Cell q))

/-- Definitional unfolding of `CellularComplex.spanCells`. -/
lemma spanCells_def {q : ℕ} (A : Finset (K.Cell q)) :
    K.spanCells A = Finsupp.supported F F (A : Set (K.Cell q)) := rfl

/-- Membership characterization for `K.spanCells A`: `x ∈ K.spanCells A ↔ x.support ⊆ A`. -/
@[simp, grind =]
lemma mem_spanCells_iff {q : ℕ} (A : Finset (K.Cell q)) (x : K.Chain q) :
    x ∈ K.spanCells A ↔ x.support ⊆ A := by
  change (x.support : Set (K.Cell q)) ⊆ (A : Set (K.Cell q)) ↔ x.support ⊆ A
  exact Finset.coe_subset

/-- A single-cell chain `Finsupp.single τ a` belongs to `K.spanCells A` when `τ ∈ A`. -/
lemma single_mem_spanCells {q : ℕ} {A : Finset (K.Cell q)} {τ : K.Cell q}
    (hτ : τ ∈ A) (a : F) :
    Finsupp.single τ a ∈ K.spanCells A :=
  (K.mem_spanCells_iff A _).mpr
    (Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.mpr hτ))

/-- `K.spanCells ∅ = ⊥`. -/
@[simp]
lemma spanCells_empty (q : ℕ) : K.spanCells (∅ : Finset (K.Cell q)) = ⊥ := by
  ext x
  simp

/-- `K.spanCells Finset.univ = ⊤`. -/
@[simp]
lemma spanCells_univ (q : ℕ) : K.spanCells (Finset.univ : Finset (K.Cell q)) = ⊤ := by
  ext x
  simp

/-- Disjoint cell finsets span disjoint submodules of chains. -/
lemma disjoint_spanCells {q : ℕ} {A B : Finset (K.Cell q)} (hAB : Disjoint A B) :
    Disjoint (K.spanCells A) (K.spanCells B) := by
  rw [Submodule.disjoint_def]
  intro x hxA hxB
  rw [K.mem_spanCells_iff] at hxA hxB
  ext τ
  by_cases hτ : τ ∈ A
  · exact Finsupp.notMem_support_iff.mp fun h ↦ Finset.disjoint_left.mp hAB hτ (hxB h)
  · exact Finsupp.notMem_support_iff.mp fun h ↦ hτ (hxA h)

/-- Orthogonality under `K.pairing`: chains supported on disjoint cell finsets have pairing `0`. -/
lemma pairing_eq_zero_of_disjoint {q : ℕ} {A B : Finset (K.Cell q)} (hAB : Disjoint A B)
    {x y : K.Chain q} (hx : x ∈ K.spanCells A) (hy : y ∈ K.spanCells B) :
    K.pairing q x y = 0 := by
  rw [K.mem_spanCells_iff] at hx hy
  rw [K.pairing_def]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  by_cases hτA : τ ∈ A
  · have hτB : τ ∉ B := Finset.disjoint_left.mp hAB hτA
    have hy0 : y τ = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hτB (hy h)
    rw [hy0, mul_zero]
  · have hx0 : x τ = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hτA (hx h)
    rw [hx0, zero_mul]

/-- The vector-space dimension of `K.spanCells A` equals `A.card`. -/
@[simp]
lemma finrank_spanCells {q : ℕ} (A : Finset (K.Cell q)) :
    Module.finrank F (K.spanCells A) = A.card := by
  rw [spanCells_def, (Finsupp.supportedEquivFinsupp (A : Set (K.Cell q))).finrank_eq,
    Module.finrank_eq_card_basis Finsupp.basisSingleOne]
  exact Fintype.card_coe A

/-- Canonical inclusion `K.spanCells A →ₗ[F] K.Chain q`. -/
@[expose]
def inclCells {q : ℕ} (A : Finset (K.Cell q)) : K.spanCells A →ₗ[F] K.Chain q :=
  (K.spanCells A).subtype

/-- Canonical coordinate projection `K.Chain q →ₗ[F] K.spanCells A`. -/
@[expose]
def projCells {q : ℕ} (A : Finset (K.Cell q)) : K.Chain q →ₗ[F] K.spanCells A :=
  Finsupp.restrictDom F F (A : Set (K.Cell q))

/-- Pointwise evaluation of `K.projCells A`. -/
@[simp, grind =]
lemma coe_projCells_apply {q : ℕ} (A : Finset (K.Cell q)) (x : K.Chain q) (τ : K.Cell q) :
    (K.projCells A x : K.Chain q) τ = if τ ∈ A then x τ else 0 := by
  change Finsupp.filter (· ∈ (A : Set (K.Cell q))) x τ = _
  simp [Finsupp.filter_apply]

/-- Projection onto `A` is a left inverse to inclusion from `A`. -/
@[simp, grind =]
lemma projCells_inclCells {q : ℕ} (A : Finset (K.Cell q)) (x : K.spanCells A) :
    K.projCells A (K.inclCells A x) = x := by
  ext τ
  rw [K.coe_projCells_apply]
  split_ifs with hτ
  · rfl
  · exact (Finsupp.notMem_support_iff.mp fun h ↦ hτ ((K.mem_spanCells_iff A _).mp x.2 h)).symm

/-- Projection onto `A` annihilates any chain supported on a cell set disjoint from `A`. -/
lemma projCells_eq_zero_of_disjoint {q : ℕ} {A B : Finset (K.Cell q)} (hAB : Disjoint A B)
    {x : K.Chain q} (hx : x ∈ K.spanCells B) : K.projCells A x = 0 := by
  ext τ
  rw [K.coe_projCells_apply, Submodule.coe_zero, Finsupp.zero_apply]
  split_ifs with hτ
  · exact Finsupp.notMem_support_iff.mp fun h ↦
      Finset.disjoint_left.mp hAB hτ ((K.mem_spanCells_iff B _).mp hx h)
  · rfl

/-- Decomposition of a chain across a disjoint union `A ∪ B = C`. -/
lemma inclCells_add_of_disjoint_union {q : ℕ} {A B C : Finset (K.Cell q)}
    (hAB : Disjoint A B) (hABC : A ∪ B = C) (x : K.spanCells C) :
    K.inclCells A (K.projCells A (K.inclCells C x)) +
      K.inclCells B (K.projCells B (K.inclCells C x)) = K.inclCells C x := by
  ext τ
  simp only [Finsupp.coe_add, Pi.add_apply, inclCells, Submodule.coe_subtype, K.coe_projCells_apply]
  have hmem := (K.mem_spanCells_iff C _).mp x.2
  by_cases hA : τ ∈ A
  · have hB : τ ∉ B := Finset.disjoint_left.mp hAB hA
    simp [hA, hB]
  · by_cases hB : τ ∈ B
    · simp [hA, hB]
    · have hC : τ ∉ C := fun h ↦ (Finset.mem_union.mp (hABC ▸ h)).elim hA hB
      have hx0 : (x : K.Chain q) τ = 0 := Finsupp.notMem_support_iff.mp fun h ↦ hC (hmem h)
      simp [hA, hB, hx0]

/-- Restricted boundary block `∂_{A, B} : Span A →ₗ[F] Span B` for `A ⊆ Cell (q + 1)` and
`B ⊆ Cell q`. -/
@[expose]
def blockBoundaryDeg (q : ℕ) (A : Finset (K.Cell (q + 1))) (B : Finset (K.Cell q)) :
    K.spanCells A →ₗ[F] K.spanCells B :=
  (K.projCells B).comp ((K.boundary (q + 1)).comp (K.inclCells A))

/-- Definitional unfolding of `CellularComplex.blockBoundaryDeg`. -/
lemma blockBoundaryDeg_def (q : ℕ) (A : Finset (K.Cell (q + 1))) (B : Finset (K.Cell q)) :
    K.blockBoundaryDeg q A B = (K.projCells B).comp ((K.boundary (q + 1)).comp (K.inclCells A)) :=
  rfl

/-- Restricted coboundary block `∂^*_{A, B} : Span A →ₗ[F] Span B` for `A ⊆ Cell q` and
`B ⊆ Cell (q + 1)`. -/
def blockCoboundaryDeg (q : ℕ) (A : Finset (K.Cell q)) (B : Finset (K.Cell (q + 1))) :
    K.spanCells A →ₗ[F] K.spanCells B :=
  (K.projCells B).comp ((K.coboundary q).comp (K.inclCells A))

/-- Definitional unfolding of `CellularComplex.blockCoboundaryDeg`. -/
lemma blockCoboundaryDeg_def (q : ℕ) (A : Finset (K.Cell q)) (B : Finset (K.Cell (q + 1))) :
    K.blockCoboundaryDeg q A B = (K.projCells B).comp ((K.coboundary q).comp (K.inclCells A)) := by
  rfl

/-- Submodule of total chains supported on a finite subset `A : Finset K.TotalCell`. -/
def spanTotalCells (A : Finset K.TotalCell) : Submodule F K.TotalChain :=
  Finsupp.supported F F (A : Set K.TotalCell)

/-- Definitional unfolding of `CellularComplex.spanTotalCells`. -/
lemma spanTotalCells_def (A : Finset K.TotalCell) :
    K.spanTotalCells A = Finsupp.supported F F (A : Set K.TotalCell) := by rfl

/-- Membership characterization for `K.spanTotalCells A`. -/
@[simp, grind =]
lemma mem_spanTotalCells_iff (A : Finset K.TotalCell) (x : K.TotalChain) :
    x ∈ K.spanTotalCells A ↔ x.support ⊆ A := by
  change (x.support : Set K.TotalCell) ⊆ (A : Set K.TotalCell) ↔ x.support ⊆ A
  exact Finset.coe_subset

/-- Dimension of `K.spanTotalCells A` equals `A.card`. -/
@[simp]
lemma finrank_spanTotalCells (A : Finset K.TotalCell) :
    Module.finrank F (K.spanTotalCells A) = A.card := by
  rw [spanTotalCells_def, (Finsupp.supportedEquivFinsupp (A : Set K.TotalCell)).finrank_eq,
    Module.finrank_eq_card_basis Finsupp.basisSingleOne]
  exact Fintype.card_coe A

/-- Canonical inclusion `K.spanTotalCells A →ₗ[F] K.TotalChain`. -/
def inclTotalCells (A : Finset K.TotalCell) : K.spanTotalCells A →ₗ[F] K.TotalChain :=
  (K.spanTotalCells A).subtype

/-- Canonical coordinate projection `K.TotalChain →ₗ[F] K.spanTotalCells A`. -/
def projTotalCells (A : Finset K.TotalCell) : K.TotalChain →ₗ[F] K.spanTotalCells A :=
  Finsupp.restrictDom F F (A : Set K.TotalCell)

/-- Pointwise evaluation of `K.projTotalCells A`. -/
@[simp, grind =]
lemma coe_projTotalCells_apply (A : Finset K.TotalCell) (x : K.TotalChain) (e : K.TotalCell) :
    (K.projTotalCells A x : K.TotalChain) e = if e ∈ A then x e else 0 := by
  change Finsupp.filter (· ∈ (A : Set K.TotalCell)) x e = _
  simp [Finsupp.filter_apply]

/-- Projection onto `A` is a left inverse to inclusion from `A` on total chains. -/
@[simp, grind =]
lemma projTotalCells_inclTotalCells (A : Finset K.TotalCell) (x : K.spanTotalCells A) :
    K.projTotalCells A (K.inclTotalCells A x) = x := by
  ext e
  rw [K.coe_projTotalCells_apply]
  split_ifs with he
  · rfl
  · exact (Finsupp.notMem_support_iff.mp fun h ↦
      he ((K.mem_spanTotalCells_iff A _).mp x.2 h)).symm

/-- Projection onto `A` annihilates total chains supported on a set disjoint from `A`. -/
lemma projTotalCells_eq_zero_of_disjoint {A B : Finset K.TotalCell} (hAB : Disjoint A B)
    {x : K.TotalChain} (hx : x ∈ K.spanTotalCells B) : K.projTotalCells A x = 0 := by
  ext e
  rw [K.coe_projTotalCells_apply, Submodule.coe_zero, Finsupp.zero_apply]
  split_ifs with he
  · exact Finsupp.notMem_support_iff.mp fun h ↦
      Finset.disjoint_left.mp hAB he ((K.mem_spanTotalCells_iff B _).mp hx h)
  · rfl

/-- Degree-`q` slice of a subset `A : Finset K.TotalCell`. -/
def layer (A : Finset K.TotalCell) (q : ℕ) : Finset (K.Cell q) :=
  Finset.univ.filter fun τ ↦ ⟨q, τ⟩ ∈ A

/-- Membership in `K.layer A q`. -/
@[simp, grind =]
lemma mem_layer_iff (A : Finset K.TotalCell) (q : ℕ) (τ : K.Cell q) :
    τ ∈ K.layer A q ↔ ⟨q, τ⟩ ∈ A := by
  simp [layer]

/-- Monotonicity of `K.layer`. -/
lemma layer_subset_layer {A B : Finset K.TotalCell} (hAB : A ⊆ B) (q : ℕ) :
    K.layer A q ⊆ K.layer B q := fun τ hτ ↦
  (K.mem_layer_iff B q τ).mpr (hAB ((K.mem_layer_iff A q τ).mp hτ))

/-- Disjointness of `K.layer`. -/
lemma disjoint_layer {A B : Finset K.TotalCell} (hAB : Disjoint A B) (q : ℕ) :
    Disjoint (K.layer A q) (K.layer B q) :=
  Finset.disjoint_left.mpr fun τ hA hB ↦
    Finset.disjoint_left.mp hAB ((K.mem_layer_iff A q τ).mp hA) ((K.mem_layer_iff B q τ).mp hB)

/-- Union of layers is layer of union. -/
@[simp]
lemma layer_union (A B : Finset K.TotalCell) (q : ℕ) :
    K.layer (A ∪ B) q = K.layer A q ∪ K.layer B q := by
  ext τ
  simp [Finset.mem_union]

/-- Set difference of layers is layer of set difference. -/
@[simp]
lemma layer_sdiff (A B : Finset K.TotalCell) (q : ℕ) :
    K.layer (A \ B) q = K.layer A q \ K.layer B q := by
  ext τ
  simp [Finset.mem_sdiff]

/-- Intersection of layers is layer of intersection. -/
@[simp]
lemma layer_inter (A B : Finset K.TotalCell) (q : ℕ) :
    K.layer (A ∩ B) q = K.layer A q ∩ K.layer B q := by
  ext τ
  simp [Finset.mem_inter]

/-- Layer of `Finset.univ` is `Finset.univ`. -/
@[simp]
lemma layer_univ (q : ℕ) : K.layer (Finset.univ : Finset K.TotalCell) q = Finset.univ := by
  ext τ
  simp

/-- Assemble graded cell subsets `B : ∀ q, Finset (K.Cell q)` into a single `Finset K.TotalCell`. -/
def assembleCells (B : ∀ q, Finset (K.Cell q)) : Finset K.TotalCell :=
  Finset.univ.filter fun e ↦ e.2 ∈ B e.1

/-- Membership in `K.assembleCells B`. -/
@[simp, grind =]
lemma mem_assembleCells_iff (B : ∀ q, Finset (K.Cell q)) (e : K.TotalCell) :
    e ∈ K.assembleCells B ↔ e.2 ∈ B e.1 := by
  simp [assembleCells]

/-- Taking the `q`-th layer of `K.assembleCells B` recovers `B q`. -/
@[simp]
lemma layer_assembleCells (B : ∀ q, Finset (K.Cell q)) (q : ℕ) :
    K.layer (K.assembleCells B) q = B q := by
  ext τ
  simp

/-- Reassembling the layers of `A : Finset K.TotalCell` recovers `A`. -/
@[simp]
lemma assembleCells_layer (A : Finset K.TotalCell) :
    K.assembleCells (K.layer A) = A := by
  ext ⟨q, τ⟩
  simp

/-- Canonical embedding of degree-`q` chains `K.Chain q →ₗ[F] K.TotalChain`. -/
def singleTotal (q : ℕ) : K.Chain q →ₗ[F] K.TotalChain :=
  Finsupp.lmapDomain F F (fun τ : K.Cell q ↦ (⟨q, τ⟩ : K.TotalCell))

/-- Pointwise evaluation of `K.singleTotal q` on a basis vector. -/
@[simp, grind =]
lemma singleTotal_single (q : ℕ) (τ : K.Cell q) (a : F) :
    K.singleTotal q (Finsupp.single τ a) = Finsupp.single ⟨q, τ⟩ a :=
  Finsupp.mapDomain_single

/-- Pointwise coordinate evaluation of `K.singleTotal q x` at `⟨q, τ⟩`. -/
@[simp, grind =]
lemma singleTotal_apply_same (q : ℕ) (x : K.Chain q) (τ : K.Cell q) :
    K.singleTotal q x ⟨q, τ⟩ = x τ :=
  Finsupp.mapDomain_apply_of_injective (f := fun τ : K.Cell q ↦ (⟨q, τ⟩ : K.TotalCell))
    (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj_iff.mp h).2) x τ

/-- Coordinate evaluation of `K.singleTotal q x` at `⟨p, τ⟩` with `p ≠ q` is zero. -/
lemma singleTotal_apply_of_ne {p q : ℕ} (hpq : p ≠ q) (x : K.Chain q) (τ : K.Cell p) :
    K.singleTotal q x ⟨p, τ⟩ = 0 :=
  Finsupp.mapDomain_of_notMem_range x (⟨p, τ⟩ : K.TotalCell)
    (fun ⟨_, h⟩ ↦ hpq (congrArg Sigma.fst h).symm)

/-- Total boundary map `∂ : K.TotalChain →ₗ[F] K.TotalChain` acting by `K.boundary` in each
degree. -/
def totalBoundary : K.TotalChain →ₗ[F] K.TotalChain :=
  Finsupp.linearCombination F fun e : K.TotalCell ↦
    match e with
    | ⟨0, _⟩ => 0
    | ⟨q + 1, σ⟩ => K.singleTotal q (K.boundary (q + 1) (Finsupp.single σ 1))

/-- Action of `K.totalBoundary` on a single cell `⟨0, σ⟩` is zero. -/
@[simp]
lemma totalBoundary_single_zero (σ : K.Cell 0) :
    K.totalBoundary (Finsupp.single ⟨0, σ⟩ (1 : F)) = 0 := by
  simp [totalBoundary]

/-- Action of `K.totalBoundary` on a single cell `⟨q + 1, σ⟩`. -/
@[simp]
lemma totalBoundary_single_succ (q : ℕ) (σ : K.Cell (q + 1)) :
    K.totalBoundary (Finsupp.single ⟨q + 1, σ⟩ (1 : F)) =
      K.singleTotal q (K.boundary (q + 1) (Finsupp.single σ 1)) := by
  simp [totalBoundary]

/-- Action of `K.totalBoundary` on `K.singleTotal (q + 1) x`. -/
@[simp, grind =]
lemma totalBoundary_singleTotal_succ (q : ℕ) (x : K.Chain (q + 1)) :
    K.totalBoundary (K.singleTotal (q + 1) x) = K.singleTotal q (K.boundary (q + 1) x) := by
  conv_lhs => rw [← Finsupp.univ_sum_single x, map_sum, map_sum]
  conv_rhs => rw [← Finsupp.univ_sum_single x, map_sum, map_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have h1 : Finsupp.single τ (x τ) = x τ • Finsupp.single τ (1 : F) := by simp
  rw [h1, map_smul, map_smul, K.singleTotal_single, K.totalBoundary_single_succ, map_smul,
    ← map_smul]

/-- Action of `K.totalBoundary` on `K.singleTotal 0 x` is zero. -/
@[simp]
lemma totalBoundary_singleTotal_zero (x : K.Chain 0) :
    K.totalBoundary (K.singleTotal 0 x) = 0 := by
  conv_lhs => rw [← Finsupp.univ_sum_single x, map_sum, map_sum]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  have h1 : Finsupp.single τ (x τ) = x τ • Finsupp.single τ (1 : F) := by simp
  rw [h1, LinearMap.map_smul, K.singleTotal_single, LinearMap.map_smul,
    K.totalBoundary_single_zero, smul_zero]

/-- The total boundary map squares to zero (`∂ ∘ ∂ = 0`). -/
@[simp]
theorem totalBoundary_comp_totalBoundary :
    K.totalBoundary.comp K.totalBoundary = 0 := by
  ext ⟨q, σ⟩
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, Finsupp.lsingle_apply, Finsupp.zero_apply]
  cases q with
  | zero =>
    simp
  | succ q' =>
    rw [K.totalBoundary_single_succ]
    cases q' with
    | zero =>
      simp
    | succ q'' =>
      rw [K.totalBoundary_singleTotal_succ]
      have hcomp := LinearMap.congr_fun (K.boundary_comp_succ (q'' + 1)) (Finsupp.single σ 1)
      simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcomp
      rw [hcomp, map_zero, Finsupp.zero_apply]

/-- Applying `K.totalBoundary` twice gives zero. -/
@[simp]
lemma totalBoundary_totalBoundary_apply (x : K.TotalChain) :
    K.totalBoundary (K.totalBoundary x) = 0 :=
  LinearMap.congr_fun K.totalBoundary_comp_totalBoundary x

/-- Restricted total boundary block `∂_{A, B} : SpanTotal A →ₗ[F] SpanTotal B`. -/
def blockBoundary (A B : Finset K.TotalCell) :
    K.spanTotalCells A →ₗ[F] K.spanTotalCells B :=
  (K.projTotalCells B).comp (K.totalBoundary.comp (K.inclTotalCells A))

/-- Definitional unfolding of `CellularComplex.blockBoundary`. -/
lemma blockBoundary_def (A B : Finset K.TotalCell) :
    K.blockBoundary A B =
      (K.projTotalCells B).comp (K.totalBoundary.comp (K.inclTotalCells A)) := by
  rfl

/-- Space of `q`-cycles `Z_q(K) = ker ∂_q` of `K`. -/
abbrev Cycles (q : ℕ) : Submodule F (K.Chain q) :=
  LinearMap.ker (K.boundary q)

/-- Space of `q`-boundaries `B_q(K) = im ∂_{q+1}` of `K`. -/
def Boundaries (q : ℕ) : Submodule F (K.Chain q) :=
  LinearMap.range (K.boundary (q + 1))

/-- Definitional unfolding of `CellularComplex.Boundaries`. -/
lemma boundaries_def (q : ℕ) :
    K.Boundaries q = LinearMap.range (K.boundary (q + 1)) := by rfl

/-- Every `q`-boundary is a `q`-cycle (`B_q(K) ≤ Z_q(K)`). -/
lemma boundaries_le_cycles (q : ℕ) : K.Boundaries q ≤ K.Cycles q := by
  rintro x ⟨y, rfl⟩
  have hcomp := LinearMap.congr_fun (K.boundary_comp_succ q) y
  simpa [Cycles] using hcomp

/-- The `q`-th cellular homology space `H_q(K) = Z_q(K) ⧸ B_q(K)` of `K`. -/
@[expose]
def Homology (q : ℕ) : Type _ :=
  K.Cycles q ⧸ (K.Boundaries q).comap (K.Cycles q).subtype

instance instAddCommGroupHomology (q : ℕ) : AddCommGroup (K.Homology q) :=
  Submodule.Quotient.addCommGroup _

instance instModuleHomology (q : ℕ) : Module F (K.Homology q) :=
  Submodule.Quotient.module _

/-- Quotient projection `Z_q(K) →ₗ[F] H_q(K)` mapping a `q`-cycle to its homology class. -/
@[expose]
def homologyMk (q : ℕ) : K.Cycles q →ₗ[F] K.Homology q :=
  Submodule.mkQ _

/-- Homology class `[x]_q^K ∈ H_q(K)` of a `q`-cycle `x`. -/
@[expose]
def homologyClass (q : ℕ) (x : K.Chain q) (hx : K.boundary q x = 0) : K.Homology q :=
  K.homologyMk q ⟨x, hx⟩

/-- Two `q`-cycles represent the same homology class iff their difference is a boundary. -/
@[simp]
lemma homologyClass_eq_iff {q : ℕ} {x y : K.Chain q} (hx : K.boundary q x = 0)
    (hy : K.boundary q y = 0) :
    K.homologyClass q x hx = K.homologyClass q y hy ↔ x - y ∈ K.Boundaries q := by
  change (Submodule.Quotient.mk ⟨x, hx⟩ : K.Homology q) = Submodule.Quotient.mk ⟨y, hy⟩ ↔ _
  rw [Submodule.Quotient.eq]
  rfl

/-- A `q`-cycle represents `0` in `H_q(K)` iff it lies in `K.Boundaries q`. -/
@[simp]
lemma homologyClass_eq_zero_iff {q : ℕ} {x : K.Chain q} (hx : K.boundary q x = 0) :
    K.homologyClass q x hx = 0 ↔ x ∈ K.Boundaries q := by
  have hz := K.homologyClass_eq_iff hx (map_zero (K.boundary q))
  rw [sub_zero] at hz
  exact hz

/-- The `q`-th Betti number `β_q(K) = dim_F H_q(K)`. -/
def bettiNumber (q : ℕ) : ℕ :=
  Module.finrank F (K.Homology q)

/-- Definitional unfolding of `CellularComplex.bettiNumber`. -/
lemma bettiNumber_def (q : ℕ) : K.bettiNumber q = Module.finrank F (K.Homology q) := by rfl

/-- Predicate stating that an indexed family `(g_i)_{i ∈ ι}` of `q`-cycles is a `q`-homology basis
of `K`, meaning `([g_i]_q^K)_{i ∈ ι}` is an `F`-vector-space basis of `H_q(K)`. -/
@[expose]
def IsHomologyBasis {q : ℕ} {ι : Type*} (g : ι → K.Chain q) : Prop :=
  ∃ hg : ∀ i, K.boundary q (g i) = 0,
    LinearIndependent F (fun i ↦ K.homologyClass q (g i) (hg i)) ∧
      Submodule.span F (Set.range fun i ↦ K.homologyClass q (g i) (hg i)) = ⊤

/-- Unfolding characterization of `CellularComplex.IsHomologyBasis`. -/
lemma isHomologyBasis_iff {q : ℕ} {ι : Type*} (g : ι → K.Chain q) :
    K.IsHomologyBasis g ↔
      (∀ i, K.boundary q (g i) = 0) ∧
        ∀ (hg : ∀ i, K.boundary q (g i) = 0),
          LinearIndependent F (fun i ↦ K.homologyClass q (g i) (hg i)) ∧
            Submodule.span F (Set.range fun i ↦ K.homologyClass q (g i) (hg i)) = ⊤ :=
  ⟨fun ⟨hg, hli, hsp⟩ ↦ ⟨hg, fun _ ↦ ⟨hli, hsp⟩⟩, fun ⟨hg, h⟩ ↦ ⟨hg, h hg⟩⟩

/-- Space of `q`-cocycles `Z^q(K) = ker ∂_{q+1}^*` of `K`. -/
abbrev Cocycles (q : ℕ) : Submodule F (K.Chain q) :=
  LinearMap.ker (K.coboundary q)

/-- Space of `q`-coboundaries `B^q(K) = im ∂_q^*` of `K` (with `B^0(K) = ⊥`). -/
def Coboundaries (q : ℕ) : Submodule F (K.Chain q) :=
  match q with
  | 0 => ⊥
  | q' + 1 => LinearMap.range (K.coboundary q')

/-- `B^0(K) = ⊥`. -/
@[simp]
lemma coboundaries_zero : K.Coboundaries 0 = ⊥ := by rfl

/-- `B^{q+1}(K) = im ∂_q^*`. -/
@[simp]
lemma coboundaries_succ (q : ℕ) :
    K.Coboundaries (q + 1) = LinearMap.range (K.coboundary q) := by rfl

/-- Every `q`-coboundary is a `q`-cocycle (`B^q(K) ≤ Z^q(K)`). -/
lemma coboundaries_le_cocycles (q : ℕ) : K.Coboundaries q ≤ K.Cocycles q := by
  cases q with
  | zero => exact bot_le
  | succ q' =>
    rintro x ⟨y, rfl⟩
    exact K.coboundary_coboundary_apply q' y

/-- The `q`-th cellular cohomology space `H^q(K) = Z^q(K) ⧸ B^q(K)` of `K`. -/
@[expose]
def Cohomology (q : ℕ) : Type _ :=
  K.Cocycles q ⧸ (K.Coboundaries q).comap (K.Cocycles q).subtype

instance instAddCommGroupCohomology (q : ℕ) : AddCommGroup (K.Cohomology q) :=
  Submodule.Quotient.addCommGroup _

instance instModuleCohomology (q : ℕ) : Module F (K.Cohomology q) :=
  Submodule.Quotient.module _

/-- Cohomology class `[x]^q_K` of a `q`-cocycle `x`. -/
@[expose]
def cohomologyClass (q : ℕ) (x : K.Chain q) (hx : K.coboundary q x = 0) : K.Cohomology q :=
  Submodule.mkQ _ ⟨x, hx⟩

/-- Two `q`-cocycles represent the same cohomology class iff their difference is a coboundary. -/
@[simp]
lemma cohomologyClass_eq_iff {q : ℕ} {x y : K.Chain q} (hx : K.coboundary q x = 0)
    (hy : K.coboundary q y = 0) :
    K.cohomologyClass q x hx = K.cohomologyClass q y hy ↔ x - y ∈ K.Coboundaries q := by
  change (Submodule.Quotient.mk ⟨x, hx⟩ : K.Cohomology q) = Submodule.Quotient.mk ⟨y, hy⟩ ↔ _
  rw [Submodule.Quotient.eq]
  rfl

/-- A `q`-cocycle represents `0` in `H^q(K)` iff it lies in `K.Coboundaries q`. -/
@[simp]
lemma cohomologyClass_eq_zero_iff {q : ℕ} {x : K.Chain q} (hx : K.coboundary q x = 0) :
    K.cohomologyClass q x hx = 0 ↔ x ∈ K.Coboundaries q := by
  have hz := K.cohomologyClass_eq_iff hx (map_zero (K.coboundary q))
  rw [sub_zero] at hz
  exact hz

/-- The `q`-th coBetti number `dim_F H^q(K)`. -/
def coBettiNumber (q : ℕ) : ℕ :=
  Module.finrank F (K.Cohomology q)

/-- Definitional unfolding of `CellularComplex.coBettiNumber`. -/
lemma coBettiNumber_def (q : ℕ) : K.coBettiNumber q = Module.finrank F (K.Cohomology q) := by rfl

/-- Predicate stating that an indexed family `(f_i)_{i ∈ ι}` of `q`-cocycles is a `q`-cohomology
basis of `K`. -/
@[expose]
def IsCohomologyBasis {q : ℕ} {ι : Type*} (f : ι → K.Chain q) : Prop :=
  ∃ hf : ∀ i, K.coboundary q (f i) = 0,
    LinearIndependent F (fun i ↦ K.cohomologyClass q (f i) (hf i)) ∧
      Submodule.span F (Set.range fun i ↦ K.cohomologyClass q (f i) (hf i)) = ⊤

end BasicAPI

/-! ### 2. Subcomplexes and Induced Subcomplexes -/

section Subcomplexes

variable {F : Type*} [Field F] (K : CellularComplex F)

/-- A cellular subcomplex `L` of `K`, specified by downward-closed finite subsets of cells in each
dimension. -/
@[ext]
structure CellularSubcomplex where
  /-- Finite subset of `q`-cells belonging to the subcomplex. -/
  cellSet : ∀ q : ℕ, Finset (K.Cell q)
  /-- Downward closure under the face poset of `K`. -/
  lower_face : ∀ {q p : ℕ} {τ : K.Cell q} {σ : K.Cell p},
    K.faceOrder.le ⟨q, τ⟩ ⟨p, σ⟩ → σ ∈ cellSet p → τ ∈ cellSet q

variable {K}

/-- Partial order on `CellularSubcomplex K` given by degreewise cell inclusion. -/
instance instPartialOrderCellularSubcomplex : PartialOrder (CellularSubcomplex K) where
  le L₁ L₂ := ∀ q, L₁.cellSet q ⊆ L₂.cellSet q
  le_refl _ _ := Finset.Subset.refl _
  le_trans _ _ _ h₁₂ h₂₃ q := Finset.Subset.trans (h₁₂ q) (h₂₃ q)
  le_antisymm L₁ L₂ h₁₂ h₂₁ := by
    ext q τ
    exact Finset.Subset.antisymm (h₁₂ q) (h₂₁ q) ▸ Iff.rfl

lemma cellularSubcomplex_le_iff (L₁ L₂ : CellularSubcomplex K) :
    L₁ ≤ L₂ ↔ ∀ q, L₁.cellSet q ⊆ L₂.cellSet q := Iff.rfl

/-- The bottom subcomplex `⊥` of `K` with no cells. -/
instance instBotCellularSubcomplex : Bot (CellularSubcomplex K) where
  bot :=
    { cellSet := fun _ ↦ ∅
      lower_face := fun _ h ↦ absurd h (Finset.notMem_empty _) }

/-- The top subcomplex `⊤` of `K` containing all cells of `K`. -/
instance instTopCellularSubcomplex : Top (CellularSubcomplex K) where
  top :=
    { cellSet := fun _ ↦ Finset.univ
      lower_face := fun _ _ ↦ Finset.mem_univ _ }

@[simp]
lemma bot_cellSet (q : ℕ) : (⊥ : CellularSubcomplex K).cellSet q = ∅ := rfl

@[simp]
lemma top_cellSet (q : ℕ) : (⊤ : CellularSubcomplex K).cellSet q = Finset.univ := rfl

/-- In a cellular subcomplex `L`, the boundary map `K.boundary (q + 1)` preserves chains supported
on `L`. -/
lemma boundary_mem_spanCells_of_subcomplex (L : CellularSubcomplex K) (q : ℕ)
    {x : K.Chain (q + 1)} (hx : x ∈ K.spanCells (L.cellSet (q + 1))) :
    K.boundary (q + 1) x ∈ K.spanCells (L.cellSet q) := by
  rw [K.mem_spanCells_iff] at hx ⊢
  intro τ hτ
  rw [← Finsupp.univ_sum_single x, map_sum, Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hτ
  obtain ⟨σ, _, hστ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hτ
  have hσ : σ ∈ x.support := by
    rw [Finsupp.mem_support_iff]
    intro hx0
    apply hστ
    rw [hx0, Finsupp.single_zero, map_zero, Finsupp.zero_apply]
  exact L.lower_face (K.faceLE_of_mem_support_boundary σ τ (by
    rw [Finsupp.mem_support_iff]
    intro hb0
    apply hστ
    have h1 : Finsupp.single σ (x σ) = x σ • Finsupp.single σ 1 := by simp
    rw [h1, map_smul, Finsupp.coe_smul, Pi.smul_apply, hb0, smul_zero])) (hx hσ)

/-- Restrict a chain on a subcomplex `L` to a chain in `K`. -/
def CellularSubcomplex.chainIncl (L : CellularSubcomplex K) (q : ℕ) :
    (L.cellSet q →₀ F) →ₗ[F] K.Chain q :=
  Finsupp.lmapDomain F F Subtype.val

@[simp]
lemma CellularSubcomplex.chainIncl_apply (L : CellularSubcomplex K) (q : ℕ)
    (x : L.cellSet q →₀ F) (τ : K.Cell q) :
    L.chainIncl q x τ = if h : τ ∈ L.cellSet q then x ⟨τ, h⟩ else 0 := by
  split_ifs with h
  · have inj : Function.Injective (Subtype.val : L.cellSet q → K.Cell q) := Subtype.val_injective
    exact Finsupp.mapDomain_apply_of_injective inj x ⟨τ, h⟩
  · exact Finsupp.mapDomain_of_notMem_range x τ (fun ⟨σ, hσ⟩ ↦ h (hσ ▸ σ.2))

/-- Range of `L.chainIncl q` is `K.spanCells (L.cellSet q)`. -/
lemma CellularSubcomplex.range_chainIncl (L : CellularSubcomplex K) (q : ℕ) :
    LinearMap.range (L.chainIncl q) = K.spanCells (L.cellSet q) := by
  ext y
  rw [K.mem_spanCells_iff]
  refine ⟨fun ⟨x, hx⟩ τ hτ ↦ ?_, fun hy ↦ ?_⟩
  · rw [← hx] at hτ
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hτ)
    exact σ.2
  · refine ⟨Finsupp.onFinset (L.cellSet q).attach (fun τ ↦ y τ.1)
      (fun τ _ ↦ Finset.mem_attach _ _), ?_⟩
    ext τ
    rw [L.chainIncl_apply]
    split_ifs with h
    · simp
    · exact (Finsupp.notMem_support_iff.mp fun hs ↦ h (hy hs)).symm

/-- `L.chainIncl q` is injective. -/
lemma CellularSubcomplex.chainIncl_injective (L : CellularSubcomplex K) (q : ℕ) :
    Function.Injective (L.chainIncl q) :=
  Finsupp.mapDomain_injective Subtype.val_injective

/-- Restrict `K.boundary q` to a cellular subcomplex `L`. -/
def CellularSubcomplex.restrictedBoundary (L : CellularSubcomplex K) (q : ℕ) :
    (L.cellSet q →₀ F) →ₗ[F] (L.cellSet (q - 1) →₀ F) where
  toFun x := Finsupp.onFinset (L.cellSet (q - 1)).attach
    (fun τ ↦ K.boundary q (L.chainIncl q x) τ.1) (fun _ _ ↦ Finset.mem_attach _ _)
  map_add' x y := by
    ext ⟨τ, hτ⟩
    simp [map_add]
  map_smul' c x := by
    ext ⟨τ, hτ⟩
    simp [map_smul]

/-- Inclusion commutes with cellular boundaries on a subcomplex `L`. -/
@[simp, grind =]
lemma CellularSubcomplex.chainIncl_comp_restrictedBoundary (L : CellularSubcomplex K) (q : ℕ)
    (x : L.cellSet q →₀ F) :
    L.chainIncl (q - 1) (L.restrictedBoundary q x) = K.boundary q (L.chainIncl q x) := by
  cases q with
  | zero =>
    rw [K.boundary_zero, LinearMap.zero_apply]
    ext τ
    rw [L.chainIncl_apply, Finsupp.zero_apply]
    split_ifs with h
    · simp [restrictedBoundary, K.boundary_zero]
    · rfl
  | succ q' =>
    have hmem : K.boundary (q' + 1) (L.chainIncl (q' + 1) x) ∈ K.spanCells (L.cellSet q') :=
      K.boundary_mem_spanCells_of_subcomplex L q'
        ((L.range_chainIncl (q' + 1)).le (LinearMap.mem_range_self _ x))
    ext τ
    rw [L.chainIncl_apply]
    split_ifs with h
    · simp [restrictedBoundary]
    · exact (Finsupp.notMem_support_iff.mp fun hs ↦
        h ((K.mem_spanCells_iff (L.cellSet q') _).mp hmem hs)).symm

/-- View a cellular subcomplex `L` of `K` as an independent `CellularComplex F`. -/
@[expose]
def CellularSubcomplex.toCellularComplex (L : CellularSubcomplex K) : CellularComplex F where
  dimBound := K.dimBound
  Cell q := L.cellSet q
  instFintypeCell _ := inferInstance
  instDecidableEqCell _ := inferInstance
  isEmpty_cell_of_gt hgt := ⟨fun τ ↦ (K.isEmpty_cell_of_gt hgt).false τ.1⟩
  boundary := L.restrictedBoundary
  boundary_zero := by
    apply LinearMap.ext
    intro x
    ext ⟨τ, hτ⟩
    change K.boundary 0 (L.chainIncl 0 x) τ = 0
    rw [K.boundary_zero, LinearMap.zero_apply, Finsupp.zero_apply]
  boundary_comp_succ q := by
    apply LinearMap.ext
    intro x
    ext ⟨τ, hτ⟩
    have hcomp := LinearMap.congr_fun (K.boundary_comp_succ q) (L.chainIncl (q + 1) x)
    have hτ0 : K.boundary (q + 1 - 1) (K.boundary (q + 1) (L.chainIncl (q + 1) x)) τ = 0 := by
      simpa using congrArg (fun f : K.Chain (q - 1) ↦ f τ) hcomp
    change K.boundary q (L.chainIncl (q + 1 - 1) (L.restrictedBoundary (q + 1) x)) τ = 0
    rw [L.chainIncl_comp_restrictedBoundary]
    simpa using hτ0
  faceOrder := @PartialOrder.lift (Σ q, L.cellSet q) K.TotalCell K.faceOrder
    (fun x ↦ (⟨x.1, x.2.1⟩ : K.TotalCell))
    fun ⟨q₁, τ₁, h₁⟩ ⟨q₂, τ₂, h₂⟩ heq ↦ by
      cases heq
      rfl
  dim_le_of_faceLE h := K.dim_le_of_faceLE h
  eq_of_faceLE_of_dim_eq h := Subtype.ext (K.eq_of_faceLE_of_dim_eq h)
  faceLE_of_mem_support_boundary {q} σ τ hτ := by
    apply K.faceLE_of_mem_support_boundary σ.1 τ.1
    rw [Finsupp.mem_support_iff] at hτ ⊢
    change L.restrictedBoundary (q + 1) (Finsupp.single σ 1) τ ≠ 0 at hτ
    simpa [CellularSubcomplex.restrictedBoundary, CellularSubcomplex.chainIncl] using hτ

@[simp]
lemma CellularSubcomplex.toCellularComplex_cell (L : CellularSubcomplex K) (q : ℕ) :
    L.toCellularComplex.Cell q = L.cellSet q := rfl

@[simp]
lemma CellularSubcomplex.toCellularComplex_boundary (L : CellularSubcomplex K) (q : ℕ) :
    L.toCellularComplex.boundary q = L.restrictedBoundary q := rfl

/-- Homology map `H_q(L) →ₗ[F] H_q(K)` induced by the inclusion of a subcomplex `L ≤ K`. -/
def CellularSubcomplex.homologyMap (L : CellularSubcomplex K) (q : ℕ) :
    L.toCellularComplex.Homology q →ₗ[F] K.Homology q :=
  let incl : L.toCellularComplex.Chain q →ₗ[F] K.Chain q := L.chainIncl q
  Submodule.mapQ _ _
    ((incl.comp (L.toCellularComplex.Cycles q).subtype).codRestrict (K.Cycles q)
      fun x ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        let x' : L.cellSet q →₀ F := x.1
        have hx : L.restrictedBoundary q x' = 0 := x.2
        change K.boundary q (L.chainIncl q x') = 0
        exact (L.chainIncl_comp_restrictedBoundary q x').symm.trans (by rw [hx, map_zero]))
    fun x hx ↦ by
      rw [Submodule.mem_comap] at hx ⊢
      rcases hx with ⟨y, hy⟩
      let y' : L.cellSet (q + 1) →₀ F := y
      refine ⟨L.chainIncl (q + 1) y', ?_⟩
      have hy' : L.restrictedBoundary (q + 1) y' = x.1 := hy
      change K.boundary (q + 1) (L.chainIncl (q + 1) y') = L.chainIncl q x.1
      exact (L.chainIncl_comp_restrictedBoundary (q + 1) y').symm.trans
        (congrArg (L.chainIncl q) hy')

@[simp]
lemma CellularSubcomplex.homologyMap_homologyClass (L : CellularSubcomplex K) (q : ℕ)
    (x : L.toCellularComplex.Chain q) (hx : L.toCellularComplex.boundary q x = 0) :
    L.homologyMap q (L.toCellularComplex.homologyClass q x hx) =
      K.homologyClass q (L.chainIncl q x) (by
        let x' : L.cellSet q →₀ F := x
        have hx' : L.restrictedBoundary q x' = 0 := hx
        change K.boundary q (L.chainIncl q x') = 0
        exact (L.chainIncl_comp_restrictedBoundary q x').symm.trans (by rw [hx', map_zero])) := by
  rfl

/-- Relative chain inclusion between two nested subcomplexes `L₁ ≤ L₂`. -/
def CellularSubcomplex.leChainMap {L₁ L₂ : CellularSubcomplex K} (hle : L₁ ≤ L₂) (q : ℕ) :
    (L₁.cellSet q →₀ F) →ₗ[F] (L₂.cellSet q →₀ F) :=
  Finsupp.lmapDomain F F (fun τ : L₁.cellSet q ↦ ⟨τ.1, hle q τ.2⟩)

@[simp]
lemma CellularSubcomplex.chainIncl_comp_leChainMap {L₁ L₂ : CellularSubcomplex K} (hle : L₁ ≤ L₂)
    (q : ℕ) (x : L₁.cellSet q →₀ F) :
    L₂.chainIncl q (CellularSubcomplex.leChainMap hle q x) = L₁.chainIncl q x := by
  rw [CellularSubcomplex.chainIncl, CellularSubcomplex.chainIncl, CellularSubcomplex.leChainMap]
  change Finsupp.mapDomain Subtype.val
    (Finsupp.mapDomain (fun τ : L₁.cellSet q ↦ ⟨τ.1, hle q τ.2⟩) x) = _
  rw [← Finsupp.mapDomain_comp]
  rfl

/-- `leChainMap` commutes with boundary maps. -/
lemma CellularSubcomplex.leChainMap_comm_boundary {L₁ L₂ : CellularSubcomplex K} (hle : L₁ ≤ L₂)
    (q : ℕ) (x : L₁.cellSet q →₀ F) :
    L₂.restrictedBoundary q (CellularSubcomplex.leChainMap hle q x) =
      CellularSubcomplex.leChainMap hle (q - 1) (L₁.restrictedBoundary q x) := by
  apply L₂.chainIncl_injective (q - 1)
  rw [L₂.chainIncl_comp_restrictedBoundary, CellularSubcomplex.chainIncl_comp_leChainMap,
    CellularSubcomplex.chainIncl_comp_leChainMap]
  exact (L₁.chainIncl_comp_restrictedBoundary q x).symm

/-- Homology map `H_q(L₁) →ₗ[F] H_q(L₂)` induced by a subcomplex inclusion `L₁ ≤ L₂`. -/
def CellularSubcomplex.leHomologyMap {L₁ L₂ : CellularSubcomplex K} (hle : L₁ ≤ L₂) (q : ℕ) :
    L₁.toCellularComplex.Homology q →ₗ[F] L₂.toCellularComplex.Homology q :=
  let incl : L₁.toCellularComplex.Chain q →ₗ[F] L₂.toCellularComplex.Chain q :=
    CellularSubcomplex.leChainMap hle q
  Submodule.mapQ _ _
    ((incl.comp (L₁.toCellularComplex.Cycles q).subtype).codRestrict
      (L₂.toCellularComplex.Cycles q) fun x ↦ by
        rw [LinearMap.mem_ker, LinearMap.comp_apply]
        let x' : L₁.cellSet q →₀ F := x.1
        have hx : L₁.restrictedBoundary q x' = 0 := x.2
        change L₂.restrictedBoundary q (CellularSubcomplex.leChainMap hle q x') = 0
        exact (CellularSubcomplex.leChainMap_comm_boundary hle q x').trans
          (by rw [hx, map_zero]))
    fun x hx ↦ by
      rw [Submodule.mem_comap] at hx ⊢
      rcases hx with ⟨y, hy⟩
      let y' : L₁.cellSet (q + 1) →₀ F := y
      refine ⟨CellularSubcomplex.leChainMap hle (q + 1) y', ?_⟩
      have hy' : L₁.restrictedBoundary (q + 1) y' = x.1 := hy
      change L₂.restrictedBoundary (q + 1) (CellularSubcomplex.leChainMap hle (q + 1) y') =
        CellularSubcomplex.leChainMap hle q x.1
      exact (CellularSubcomplex.leChainMap_comm_boundary hle (q + 1) y').trans
        (congrArg (CellularSubcomplex.leChainMap hle q) hy')

@[simp]
lemma CellularSubcomplex.leHomologyMap_homologyClass {L₁ L₂ : CellularSubcomplex K} (hle : L₁ ≤ L₂)
    (q : ℕ) (x : L₁.toCellularComplex.Chain q) (hx : L₁.toCellularComplex.boundary q x = 0) :
    CellularSubcomplex.leHomologyMap hle q (L₁.toCellularComplex.homologyClass q x hx) =
      L₂.toCellularComplex.homologyClass q (CellularSubcomplex.leChainMap hle q x)
        (by
          let x' : L₁.cellSet q →₀ F := x
          have hx' : L₁.restrictedBoundary q x' = 0 := hx
          change L₂.restrictedBoundary q (CellularSubcomplex.leChainMap hle q x') = 0
          exact (CellularSubcomplex.leChainMap_comm_boundary hle q x').trans
            (by rw [hx', map_zero])) := by
  rfl

/-- Functoriality of `homologyMap` along `L₁ ≤ L₂ ≤ K`. -/
lemma CellularSubcomplex.homologyMap_comp_leHomologyMap {L₁ L₂ : CellularSubcomplex K}
    (hle : L₁ ≤ L₂) (q : ℕ) (z : L₁.toCellularComplex.Homology q) :
    L₂.homologyMap q (CellularSubcomplex.leHomologyMap hle q z) = L₁.homologyMap q z := by
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    refine ⟨0, ?_⟩
    rw [map_zero, map_sub]
    let x' : L₁.cellSet q →₀ F := x.1
    change 0 = L₂.chainIncl q (CellularSubcomplex.leChainMap hle q x') - L₁.chainIncl q x'
    rw [CellularSubcomplex.chainIncl_comp_leChainMap, sub_self]

/-- Transitivity of `leHomologyMap` along `L₁ ≤ L₂ ≤ L₃`. -/
lemma CellularSubcomplex.leHomologyMap_comp {L₁ L₂ L₃ : CellularSubcomplex K}
    (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃) (q : ℕ) (z : L₁.toCellularComplex.Homology q) :
    CellularSubcomplex.leHomologyMap h₂₃ q (CellularSubcomplex.leHomologyMap h₁₂ q z) =
      CellularSubcomplex.leHomologyMap (le_trans h₁₂ h₂₃) q z := by
  induction z using Submodule.Quotient.induction_on with
  | H x =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    rw [Submodule.Quotient.eq, Submodule.mem_comap]
    let x' : L₁.cellSet q →₀ F := x.1
    have heq : CellularSubcomplex.leChainMap h₂₃ q (CellularSubcomplex.leChainMap h₁₂ q x') =
        CellularSubcomplex.leChainMap (le_trans h₁₂ h₂₃) q x' := by
      change Finsupp.mapDomain _ (Finsupp.mapDomain _ x') = _
      rw [← Finsupp.mapDomain_comp]; rfl
    refine ⟨0, ?_⟩
    rw [map_zero, map_sub]
    change 0 = CellularSubcomplex.leChainMap h₂₃ q (CellularSubcomplex.leChainMap h₁₂ q x') -
      CellularSubcomplex.leChainMap (le_trans h₁₂ h₂₃) q x'
    rw [heq, sub_self]

/-- The minimum cellular subcomplex `K(A)` of `K` generated by a subset of cells `A`. -/
def inducedSubcomplex (K : CellularComplex F) (A : Set K.TotalCell) : CellularSubcomplex K where
  cellSet q := by
    classical
    exact Finset.univ.filter fun τ : K.Cell q ↦ ∃ a ∈ A, K.faceOrder.le ⟨q, τ⟩ a
  lower_face hle hσ := by
    classical
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rcases hσ with ⟨a, ha, hσa⟩
    exact ⟨a, ha, K.faceOrder.le_trans _ _ _ hle hσa⟩

/-- Membership of a `q`-cell `τ` in `K.inducedSubcomplex A`. -/
@[grind =]
lemma mem_inducedSubcomplex_iff (K : CellularComplex F) (A : Set K.TotalCell) (q : ℕ)
    (τ : K.Cell q) :
    τ ∈ (K.inducedSubcomplex A).cellSet q ↔ ∃ a ∈ A, K.faceOrder.le ⟨q, τ⟩ a := by
  classical
  simp [inducedSubcomplex]

/-- When every generator cell in `A` has dimension `q`, a `q`-cell `τ` lies in
`K.inducedSubcomplex A` iff `⟨q, τ⟩ ∈ A`. -/
lemma mem_inducedSubcomplex_of_dim_eq (K : CellularComplex F) (A : Set K.TotalCell) (q : ℕ)
    (hdim : ∀ a ∈ A, a.1 = q) (τ : K.Cell q) :
    τ ∈ (K.inducedSubcomplex A).cellSet q ↔ (⟨q, τ⟩ : K.TotalCell) ∈ A := by
  rw [K.mem_inducedSubcomplex_iff]
  refine ⟨fun ⟨a, ha, hle⟩ ↦ ?_, fun h ↦ ⟨⟨q, τ⟩, h, K.faceOrder.le_refl _⟩⟩
  obtain ⟨p, σ⟩ := a
  have hp : p = q := hdim ⟨p, σ⟩ ha
  subst hp
  obtain rfl := K.eq_of_faceLE_of_dim_eq hle
  exact ha

/-- When every generator cell in `A` has dimension `≤ q`, `K.inducedSubcomplex A` has no cells in
dimension `q + 1`. -/
lemma isEmpty_inducedSubcomplex_succ (K : CellularComplex F) (A : Set K.TotalCell) (q : ℕ)
    (hdim : ∀ a ∈ A, a.1 ≤ q) :
    IsEmpty ((K.inducedSubcomplex A).cellSet (q + 1)) := by
  refine ⟨fun τ ↦ ?_⟩
  obtain ⟨a, ha, hle⟩ := (K.mem_inducedSubcomplex_iff A (q + 1) τ.1).mp τ.2
  have h1 : (⟨q + 1, τ.1⟩ : K.TotalCell).1 ≤ a.1 := K.dim_le_of_faceLE hle
  dsimp at h1
  have h2 : a.1 ≤ q := hdim a ha
  omega

/-- Minimality of `K.inducedSubcomplex A`: every cell `a ∈ A` belongs to `K.inducedSubcomplex A`,
and any subcomplex `L` containing every cell of `A` satisfies `K.inducedSubcomplex A ≤ L`. -/
theorem inducedSubcomplex_isMinimum (K : CellularComplex F) (A : Set K.TotalCell) :
    (∀ (q : ℕ) (τ : K.Cell q), (⟨q, τ⟩ : K.TotalCell) ∈ A →
        τ ∈ (K.inducedSubcomplex A).cellSet q) ∧
      ∀ L : CellularSubcomplex K,
        (∀ (q : ℕ) (τ : K.Cell q), (⟨q, τ⟩ : K.TotalCell) ∈ A → τ ∈ L.cellSet q) →
          K.inducedSubcomplex A ≤ L := by
  refine ⟨fun q τ hτ ↦ (K.mem_inducedSubcomplex_iff A q τ).mpr ⟨⟨q, τ⟩, hτ, K.faceOrder.le_refl _⟩,
    fun L hL q τ hτ ↦ ?_⟩
  obtain ⟨⟨p, σ⟩, ha, hle⟩ := (K.mem_inducedSubcomplex_iff A q τ).mp hτ
  exact L.lower_face hle (hL p σ ha)

end Subcomplexes

/-! ### 3. Dual Cellular Complex -/

section DualComplex

variable {F : Type*} [Field F] (K : CellularComplex F)

/-- Cell type of the dual complex `(K^*, ∂^*)` in degree `q`, pairing a proof `p + q = K.dimBound`
with a `(K.dimBound - q)`-cell of `K`. -/
@[expose]
def dualCellType (q : ℕ) : Type _ :=
  {p : ℕ // p + q = K.dimBound} × K.Cell (K.dimBound - q)

instance instFintypeDualCellType (q : ℕ) : Fintype (K.dualCellType q) :=
  let instSub : Fintype {p : ℕ // p + q = K.dimBound} :=
    Fintype.ofEquiv {p : ℕ // p ∈ (Finset.Iic K.dimBound).filter (· + q = K.dimBound)}
      { toFun := fun ⟨p, hp⟩ ↦ ⟨p, (Finset.mem_filter.mp hp).2⟩
        invFun := fun ⟨p, hp⟩ ↦ ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr (by omega), hp⟩⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
  @instFintypeProd _ _ instSub (K.instFintypeCell (K.dimBound - q))

instance instDecidableEqDualCellType (q : ℕ) : DecidableEq (K.dualCellType q) :=
  fun ⟨⟨p₁, hp₁⟩, c₁⟩ ⟨⟨p₂, hp₂⟩, c₂⟩ ↦
    if h : p₁ = p₂ then by
      subst h
      exact if hc : c₁ = c₂ then isTrue (by subst hc; rfl) else isFalse (by
        intro heq
        apply hc
        cases heq
        rfl)
    else isFalse (fun heq ↦ h (congrArg (fun x ↦ x.1.1) heq))

/-- Bijection between `K.dualCellType q` and `K.Cell (K.dimBound - q)` when `q ≤ K.dimBound`. -/
@[expose]
def dualCellEquiv {q : ℕ} (hq : q ≤ K.dimBound) :
    K.dualCellType q ≃ K.Cell (K.dimBound - q) where
  toFun e := e.2
  invFun τ := ⟨⟨K.dimBound - q, Nat.sub_add_cancel hq⟩, τ⟩
  left_inv := by
    rintro ⟨⟨p, hp⟩, τ⟩
    have hp_eq : p = K.dimBound - q := by omega
    subst hp_eq
    rfl
  right_inv _ := rfl

/-- Linear equivalence `(K.dualCellType q →₀ F) ≃ₗ[F] K.Chain (K.dimBound - q)` when
`q ≤ K.dimBound`. -/
@[expose]
def dualChainEquiv {q : ℕ} (hq : q ≤ K.dimBound) :
    (K.dualCellType q →₀ F) ≃ₗ[F] K.Chain (K.dimBound - q) :=
  Finsupp.domLCongr (K.dualCellEquiv hq)

/-- Map a dual cell in degree `q` to its underlying cell in `K.TotalCell` of dimension
`K.dimBound - q`. -/
@[expose]
def dualToTotalCell (x : Σ q, K.dualCellType q) : K.TotalCell :=
  ⟨K.dimBound - x.1, x.2.2⟩

lemma dualToTotalCell_injective : Function.Injective K.dualToTotalCell := by
  rintro ⟨q₁, ⟨⟨p₁, hp₁⟩, c₁⟩⟩ ⟨q₂, ⟨⟨p₂, hp₂⟩, c₂⟩⟩ heq
  have hdim : K.dimBound - q₁ = K.dimBound - q₂ := congrArg Sigma.fst heq
  have hq : q₁ = q₂ := by omega
  subst hq
  obtain rfl : p₁ = p₂ := by omega
  have hc : c₁ = c₂ := eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  subst hc
  rfl

/-- Boundary incidence coefficient `⟨∂_{b+1} σ, τ⟩` when `a = b + 1`, and `0` otherwise. -/
@[expose]
def shiftedBoundaryCoeff (a b : ℕ) (σ : K.Cell a) (τ : K.Cell b) : F :=
  if h : a = b + 1 then K.boundary (b + 1) (Finsupp.single (h ▸ σ) 1) τ else 0

@[simp]
lemma shiftedBoundaryCoeff_eq (m : ℕ) (σ : K.Cell (m + 1)) (τ : K.Cell m) :
    K.shiftedBoundaryCoeff (m + 1) m σ τ = K.boundary (m + 1) (Finsupp.single σ 1) τ := by
  simp [shiftedBoundaryCoeff]

private lemma shiftedBoundaryCoeff_sum_mul (m : ℕ) (α : K.Cell m) (σ : K.Cell (m + 2)) :
    (∑ τ : K.Cell (m + 1),
      K.boundary (m + 1) (Finsupp.single τ 1) α *
        K.boundary (m + 2) (Finsupp.single σ 1) τ) = 0 := by
  have hcomp := LinearMap.congr_fun (K.boundary_comp_succ (m + 1)) (Finsupp.single σ 1)
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hcomp
  set b := K.boundary (m + 2) (Finsupp.single σ 1)
  have hdecomp : b = ∑ τ : K.Cell (m + 1), b τ • Finsupp.single τ (1 : F) := by
    refine (Finsupp.univ_sum_single b).symm.trans (Finset.sum_congr rfl fun τ _ ↦ ?_)
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  have hmap : K.boundary (m + 1) b =
      ∑ τ : K.Cell (m + 1), b τ • K.boundary (m + 1) (Finsupp.single τ 1) := by
    conv_lhs => rw [hdecomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [map_smul]
  rw [hmap] at hcomp
  have hα := congrArg (fun f : K.Chain m ↦ f α) hcomp
  rw [Finsupp.finsetSum_apply, Finsupp.zero_apply] at hα
  rw [← hα]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  rw [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- Degree-`(q + 1)` boundary operator on the dual complex `K^*`. -/
@[expose]
def dualBoundaryStep (q : ℕ) :
    (K.dualCellType (q + 1) →₀ F) →ₗ[F] (K.dualCellType q →₀ F) where
  toFun x :=
    if hq : q < K.dimBound then
      (K.dualChainEquiv (Nat.le_of_lt hq)).symm
        (Finsupp.equivFunOnFinite.symm fun σ : K.Cell (K.dimBound - q) ↦
          ∑ τ : K.dualCellType (q + 1),
            x τ * K.shiftedBoundaryCoeff (K.dimBound - q) (K.dimBound - (q + 1)) σ τ.2)
    else 0
  map_add' x y := by
    split_ifs with hq
    · ext ⟨⟨p, hp⟩, σ⟩
      change (∑ τ : K.dualCellType (q + 1),
        (x + y) τ * K.shiftedBoundaryCoeff (K.dimBound - q) (K.dimBound - (q + 1)) σ τ.2) =
        (∑ τ : K.dualCellType (q + 1),
          x τ * K.shiftedBoundaryCoeff (K.dimBound - q) (K.dimBound - (q + 1)) σ τ.2) +
        (∑ τ : K.dualCellType (q + 1),
          y τ * K.shiftedBoundaryCoeff (K.dimBound - q) (K.dimBound - (q + 1)) σ τ.2)
      simp [add_mul, Finset.sum_add_distrib]
    · simp
  map_smul' c x := by
    split_ifs with hq
    · ext ⟨⟨p, hp⟩, σ⟩
      change (∑ τ : K.dualCellType (q + 1),
        (c • x) τ * K.shiftedBoundaryCoeff (K.dimBound - q) (K.dimBound - (q + 1)) σ τ.2) =
        c * (∑ τ : K.dualCellType (q + 1),
          x τ * K.shiftedBoundaryCoeff (K.dimBound - q) (K.dimBound - (q + 1)) σ τ.2)
      simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
    · simp

@[simp]
lemma dualBoundaryStep_apply {q : ℕ} (hq : q < K.dimBound)
    (x : K.dualCellType (q + 1) →₀ F) (p : ℕ) (hp : p + q = K.dimBound)
    (σ : K.Cell (K.dimBound - q)) :
    K.dualBoundaryStep q x ⟨⟨p, hp⟩, σ⟩ =
      ∑ τ : K.dualCellType (q + 1),
        x τ * K.shiftedBoundaryCoeff (K.dimBound - q) (K.dimBound - (q + 1)) σ τ.2 := by
  change (if h : q < K.dimBound then _ else (0 : K.dualCellType q →₀ F)) ⟨⟨p, hp⟩, σ⟩ = _
  simp only [hq, ↓reduceDIte]
  rfl

lemma shiftedBoundaryCoeff_eq_of_eq {a a' b b' : ℕ} (ha : a = a') (hb : b = b')
    (σ : K.Cell a) (σ' : K.Cell a') (hσ : HEq σ σ')
    (τ : K.Cell b) (τ' : K.Cell b') (hτ : HEq τ τ') :
    K.shiftedBoundaryCoeff a b σ τ = K.shiftedBoundaryCoeff a' b' σ' τ' := by
  subst ha hb
  cases eq_of_heq hσ
  cases eq_of_heq hτ
  rfl

private lemma dualBoundary_inner_sum_eq_zero (K : CellularComplex F) {q m : ℕ}
    (h1 : q < K.dimBound) (hm0 : K.dimBound - (q + 2) = m)
    (hm1 : K.dimBound - (q + 1) = m + 1) (hm2 : K.dimBound - q = m + 2)
    (α : K.Cell (K.dimBound - (q + 2))) (σ : K.Cell (K.dimBound - q)) :
    (∑ τ : K.dualCellType (q + 1),
      K.shiftedBoundaryCoeff (K.dimBound - (q + 1)) (K.dimBound - (q + 2)) τ.2 α *
        K.shiftedBoundaryCoeff (K.dimBound - q) (K.dimBound - (q + 1)) σ τ.2) = 0 := by
  have hsum :
      (∑ τ : K.dualCellType (q + 1),
        K.shiftedBoundaryCoeff (K.dimBound - (q + 1)) (K.dimBound - (q + 2)) τ.2 α *
          K.shiftedBoundaryCoeff (K.dimBound - q) (K.dimBound - (q + 1)) σ τ.2) =
      (∑ τ : K.Cell (m + 1),
        K.boundary (m + 1) (Finsupp.single τ 1) (cast (congrArg K.Cell hm0) α) *
          K.boundary (m + 2) (Finsupp.single (cast (congrArg K.Cell hm2) σ) 1) τ) := by
    refine Fintype.sum_equiv
      ((K.dualCellEquiv (Nat.succ_le_of_lt h1)).trans (Equiv.cast (congrArg K.Cell hm1))) _ _
      fun τ ↦ ?_
    rcases τ with ⟨⟨pτ, hpτ⟩, cτ⟩
    dsimp [dualCellEquiv]
    rw [K.shiftedBoundaryCoeff_eq_of_eq hm1 hm0 cτ _ (cast_heq (congrArg K.Cell hm1) cτ).symm
        α _ (cast_heq (congrArg K.Cell hm0) α).symm,
      K.shiftedBoundaryCoeff_eq_of_eq hm2 hm1 σ _ (cast_heq (congrArg K.Cell hm2) σ).symm
        cτ _ (cast_heq (congrArg K.Cell hm1) cτ).symm,
      K.shiftedBoundaryCoeff_eq, K.shiftedBoundaryCoeff_eq]
    rfl
  exact hsum.trans
    (K.shiftedBoundaryCoeff_sum_mul m
      (cast (congrArg K.Cell hm0) α) (cast (congrArg K.Cell hm2) σ))

private lemma dualBoundaryStep_comp (q : ℕ) (x : K.dualCellType (q + 2) →₀ F) :
    K.dualBoundaryStep q (K.dualBoundaryStep (q + 1) x) = 0 := by
  ext ⟨⟨p, hp⟩, σ⟩
  by_cases h2 : q + 1 < K.dimBound
  · have h1 : q < K.dimBound := Nat.lt_of_succ_lt h2
    rw [K.dualBoundaryStep_apply h1]
    have hstep : ∀ τ : K.dualCellType (q + 1),
        K.dualBoundaryStep (q + 1) x τ =
          ∑ α : K.dualCellType (q + 2),
            x α * K.shiftedBoundaryCoeff (K.dimBound - (q + 1)) (K.dimBound - (q + 2)) τ.2 α.2 :=
      fun ⟨⟨pτ, hpτ⟩, cτ⟩ ↦ K.dualBoundaryStep_apply h2 x pτ hpτ cτ
    simp_rw [hstep, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    simp_rw [mul_assoc, ← Finset.mul_sum]
    have hsum := K.dualBoundary_inner_sum_eq_zero h1
      (m := K.dimBound - (q + 2)) rfl (by omega) (by omega) α.2 σ
    rw [hsum, mul_zero]
  · change (K.dualBoundaryStep q
      (if h : q + 1 < K.dimBound then _ else (0 : K.dualCellType (q + 1) →₀ F)))
      ⟨⟨p, hp⟩, σ⟩ = (0 : K.dualCellType q →₀ F) ⟨⟨p, hp⟩, σ⟩
    simp only [h2, ↓reduceDIte, map_zero]

/-- Graded boundary operator on the dual complex `K^*`. -/
@[expose]
def dualBoundaryFun :
    ∀ q : ℕ, (K.dualCellType q →₀ F) →ₗ[F] (K.dualCellType (q - 1) →₀ F)
  | 0 => 0
  | q + 1 => K.dualBoundaryStep q

@[simp]
lemma dualBoundaryFun_zero : K.dualBoundaryFun 0 = 0 := rfl

@[simp]
lemma dualBoundaryFun_succ (q : ℕ) : K.dualBoundaryFun (q + 1) = K.dualBoundaryStep q := rfl

private lemma shiftedBoundaryCoeff_mem_faceOrder {a b : ℕ} (ha : a = b + 1)
    (σ : K.Cell a) (τ : K.Cell b) (h : K.shiftedBoundaryCoeff a b σ τ ≠ 0) :
    K.faceOrder.le ⟨b, τ⟩ ⟨a, σ⟩ := by
  subst ha
  rw [K.shiftedBoundaryCoeff_eq] at h
  exact K.faceLE_of_mem_support_boundary σ τ (Finsupp.mem_support_iff.mpr h)

/-- The dual cellular complex `(K^*, ∂^*)` of `K`, reversing cell degrees `q ↦ K.dimBound - q`
and replacing `∂` by its transpose coboundary `∂^*`. -/
@[expose]
def dual : CellularComplex F where
  dimBound := K.dimBound
  Cell := K.dualCellType
  instFintypeCell _ := inferInstance
  instDecidableEqCell _ := inferInstance
  isEmpty_cell_of_gt {q} hgt := ⟨fun ⟨⟨p, hp⟩, _⟩ ↦ by omega⟩
  boundary := K.dualBoundaryFun
  boundary_zero := rfl
  boundary_comp_succ q := by
    cases q with
    | zero =>
      simp [dualBoundaryFun]
    | succ q' =>
      apply LinearMap.ext
      intro x
      change K.dualBoundaryStep q' (K.dualBoundaryStep (q' + 1) x) = 0
      exact K.dualBoundaryStep_comp q' x
  faceOrder := @PartialOrder.lift (Σ q, K.dualCellType q) (OrderDual K.TotalCell)
    (@OrderDual.instPartialOrder K.TotalCell K.faceOrder)
    (fun x ↦ OrderDual.toDual (K.dualToTotalCell x))
    (fun a b h ↦ K.dualToTotalCell_injective (OrderDual.ofDual.injective h))
  dim_le_of_faceLE {a b} h := by
    rcases a with ⟨qa, ⟨pa, hpa⟩, ca⟩
    rcases b with ⟨qb, ⟨pb, hpb⟩, cb⟩
    have hle : K.dimBound - qb ≤ K.dimBound - qa :=
      K.dim_le_of_faceLE (x := ⟨K.dimBound - qb, cb⟩) (y := ⟨K.dimBound - qa, ca⟩) h
    have hqa : qa ≤ K.dimBound := by omega
    have hqb : qb ≤ K.dimBound := by omega
    dsimp
    omega
  eq_of_faceLE_of_dim_eq {q} τ σ h := by
    rcases τ with ⟨⟨pτ, hpτ⟩, cτ⟩
    rcases σ with ⟨⟨pσ, hpσ⟩, cσ⟩
    obtain rfl : cσ = cτ :=
      K.eq_of_faceLE_of_dim_eq (q := K.dimBound - q) (τ := cσ) (σ := cτ) h
    obtain rfl : pτ = pσ := by omega
    rfl
  faceLE_of_mem_support_boundary {q} σ τ hτ := by
    rw [Finsupp.mem_support_iff] at hτ
    by_cases hq : q < K.dimBound
    · rcases τ with ⟨⟨p, hp⟩, cτ⟩
      change (K.dualBoundaryStep q (Finsupp.single σ 1))
        (⟨⟨p, hp⟩, cτ⟩ : K.dualCellType q) ≠ 0 at hτ
      rw [K.dualBoundaryStep_apply hq] at hτ
      have hterm :
          K.shiftedBoundaryCoeff (K.dimBound - q) (K.dimBound - (q + 1)) cτ σ.2 ≠ 0 := by
        intro hz
        apply hτ
        refine Finset.sum_eq_zero fun α _ ↦ ?_
        by_cases hασ : α = σ
        · subst hασ
          simp [hz]
        · simp [Finsupp.single_eq_of_ne hασ]
      rcases σ with ⟨⟨pσ, hpσ⟩, cσ⟩
      exact K.shiftedBoundaryCoeff_mem_faceOrder (by omega) cτ cσ hterm
    · have hstep0 : K.dualBoundaryStep q (Finsupp.single σ 1) = 0 := by
        change (if h : q < K.dimBound then _ else 0) = 0
        simp only [hq, ↓reduceDIte]
      change (K.dualBoundaryStep q (Finsupp.single σ 1)) τ ≠ 0 at hτ
      rw [hstep0, Finsupp.zero_apply] at hτ
      exact absurd rfl hτ

@[simp]
lemma dual_dimBound : K.dual.dimBound = K.dimBound := rfl

@[simp]
lemma dual_cell (q : ℕ) : K.dual.Cell q = K.dualCellType q := rfl

@[simp]
lemma dual_boundary (q : ℕ) : K.dual.boundary q = K.dualBoundaryFun q := rfl

end DualComplex

end CellularComplex

end PaperLib.AlgebraicTopology
