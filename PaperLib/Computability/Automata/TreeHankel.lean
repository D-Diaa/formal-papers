module

public import PaperLib.Computability.Automata.TreeAutomata.RankedTree
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Set.Basic

/-!
# Hankel Matrices, Vector Co-linearity, and Tree Observation Tables

This module develops Hankel matrices for formal word and tree series, vector co-linearity and
co-linear equivalence relations over division rings and fields, and finite tree observation tables
with their prefix-closure, basis, closure, and consistency invariants, together with canonical
basis representatives and scalar coefficients.

## Main definitions
* `PaperLib.TreeAutomata.WordHankelMatrix`: Hankel matrix `H_f(u, v) = f(u ++ v)` of a word series.
* `PaperLib.TreeAutomata.TreeHankelMatrix`: Hankel matrix `H_f(t, c) = f(c.plug t)` of a tree
  series, with row accessors `TreeHankelMatrix.row` and `TreeHankelMatrix.rowOn`.
* `PaperLib.TreeAutomata.ColinearWith` and `PaperLib.TreeAutomata.Colinear`: scaled and unscaled
  vector co-linearity.
* `PaperLib.TreeAutomata.TreeColinearWith` and `PaperLib.TreeAutomata.TreeColinear`: tree
  co-linearity induced by a tree-indexed matrix.
* `PaperLib.TreeAutomata.ColinearIndepFrom`: co-linear independence of a vector from a set of
  vectors.
* `PaperLib.TreeAutomata.TreeObservationTable`: finite observation table `(T, C, B)` for a tree
  series `f`, with invariants `IsPrefixClosed`, `IsBasis`, `IsClosed`, `IsZeroConsistent`,
  `IsColinearConsistent`, and `IsConsistent`, and canonical selectors `basisRep` and `basisCoeff`.

## Main results
* `PaperLib.TreeAutomata.colinear_equivalence`: vector co-linearity is an equivalence relation over
  any division ring.
* `PaperLib.TreeAutomata.colinearWith_unique`: the co-linearity scalar is unique for nonzero target
  vectors.
* `PaperLib.TreeAutomata.TreeObservationTable.IsBasis.existsUnique_basis`: every nonzero row in a
  basis observation table has a unique basis representative and unique nonzero scalar factor.
* `PaperLib.TreeAutomata.TreeObservationTable.colinearWith_basisRep`,
  `PaperLib.TreeAutomata.TreeObservationTable.basisRep_of_mem_basis`,
  `PaperLib.TreeAutomata.TreeObservationTable.basisCoeff_of_mem_basis`, and
  `PaperLib.TreeAutomata.TreeObservationTable.basisRep_eq_of_colinear`: characterizing properties of
  the canonical basis representative and scalar coefficient.
* `PaperLib.TreeAutomata.constOneTable`: concrete non-degenerate witness over `BinaryLeafAlphabet`
  that is prefix-closed, basis-valid, closed, and consistent.
-/

public section

namespace PaperLib.TreeAutomata

universe u v w

/-! ### Hankel Matrices for Word Series and Tree Series -/

/-- The Hankel matrix `H_f(u, v) = f (u ++ v)` of a formal word series `f : List α → K`. -/
def WordHankelMatrix {α : Type u} {K : Type v} (f : List α → K) (u v : List α) : K :=
  f (u ++ v)

/-- Unfolding lemma for `WordHankelMatrix`. -/
theorem wordHankelMatrix_def {α : Type u} {K : Type v} (f : List α → K) :
    WordHankelMatrix f = fun u v => f (u ++ v) := by rfl

/-- Evaluation lemma for `WordHankelMatrix`. -/
@[simp] theorem wordHankelMatrix_apply {α : Type u} {K : Type v} (f : List α → K)
    (u v : List α) : WordHankelMatrix f u v = f (u ++ v) := by rfl

/-- The Hankel matrix `H_f(t, c) = f (c.plug t)` of a formal tree series `f : TreeSeries Ω K`. -/
def TreeHankelMatrix {Ω : ℕ → Type u} {K : Type v} (f : TreeSeries Ω K)
    (t : RankedTree Ω) (c : RankedContext Ω) : K :=
  f (c.plug t)

/-- Unfolding lemma for `TreeHankelMatrix`. -/
theorem treeHankelMatrix_def {Ω : ℕ → Type u} {K : Type v} (f : TreeSeries Ω K) :
    TreeHankelMatrix f = fun t c => f (c.plug t) := by rfl

/-- Evaluation lemma for `TreeHankelMatrix`. -/
@[simp] theorem treeHankelMatrix_apply {Ω : ℕ → Type u} {K : Type v} (f : TreeSeries Ω K)
    (t : RankedTree Ω) (c : RankedContext Ω) : TreeHankelMatrix f t c = f (c.plug t) := by rfl

namespace TreeHankelMatrix

/-- The row of `TreeHankelMatrix f` indexed by a ranked tree `t`. -/
def row {Ω : ℕ → Type u} {K : Type v} (f : TreeSeries Ω K) (t : RankedTree Ω) :
    RankedContext Ω → K :=
  fun c => TreeHankelMatrix f t c

/-- Unfolding lemma for `TreeHankelMatrix.row`. -/
theorem row_def {Ω : ℕ → Type u} {K : Type v} (f : TreeSeries Ω K) (t : RankedTree Ω) :
    TreeHankelMatrix.row f t = fun c => f (c.plug t) := by rfl

/-- Evaluation lemma for `TreeHankelMatrix.row`. -/
@[simp] theorem row_apply {Ω : ℕ → Type u} {K : Type v} (f : TreeSeries Ω K)
    (t : RankedTree Ω) (c : RankedContext Ω) : TreeHankelMatrix.row f t c = f (c.plug t) := by rfl

/-- The restriction of the row `TreeHankelMatrix.row f t` to a set `C` of column contexts. -/
def rowOn {Ω : ℕ → Type u} {K : Type v} (f : TreeSeries Ω K) (C : Set (RankedContext Ω))
    (t : RankedTree Ω) : C → K :=
  fun c => TreeHankelMatrix f t c.1

/-- Unfolding lemma for `TreeHankelMatrix.rowOn`. -/
theorem rowOn_def {Ω : ℕ → Type u} {K : Type v} (f : TreeSeries Ω K) (C : Set (RankedContext Ω))
    (t : RankedTree Ω) : TreeHankelMatrix.rowOn f C t = fun c => f (c.1.plug t) := by rfl

/-- Evaluation lemma for `TreeHankelMatrix.rowOn`. -/
@[simp] theorem rowOn_apply {Ω : ℕ → Type u} {K : Type v} (f : TreeSeries Ω K)
    (C : Set (RankedContext Ω)) (t : RankedTree Ω) (c : C) :
    TreeHankelMatrix.rowOn f C t c = f (c.1.plug t) := by rfl

end TreeHankelMatrix

/-! ### Vector Co-linearity and Co-linear Equivalence -/

/-- Two vectors `v₁, v₂ : ι → K` are co-linear with nonzero scalar `α : K` if `α ≠ 0` and
`v₁ = α • v₂`. -/
def ColinearWith {ι : Type u} {K : Type v} [Semiring K] (v₁ v₂ : ι → K) (α : K) : Prop :=
  α ≠ 0 ∧ v₁ = α • v₂

/-- Unfolding lemma for `ColinearWith`. -/
theorem colinearWith_def {ι : Type u} {K : Type v} [Semiring K] (v₁ v₂ : ι → K) (α : K) :
    ColinearWith v₁ v₂ α = (α ≠ 0 ∧ v₁ = α • v₂) := by rfl

/-- Equivalence unfolding for `ColinearWith`. -/
theorem colinearWith_iff {ι : Type u} {K : Type v} [Semiring K] {v₁ v₂ : ι → K} {α : K} :
    ColinearWith v₁ v₂ α ↔ α ≠ 0 ∧ v₁ = α • v₂ := Iff.rfl

/-- Two vectors `v₁, v₂ : ι → K` are co-linear if there exists a nonzero scalar `α : K` such that
`v₁ = α • v₂`. -/
def Colinear {ι : Type u} {K : Type v} [Semiring K] (v₁ v₂ : ι → K) : Prop :=
  ∃ α : K, ColinearWith v₁ v₂ α

/-- Unfolding lemma for `Colinear`. -/
theorem colinear_def {ι : Type u} {K : Type v} [Semiring K] (v₁ v₂ : ι → K) :
    Colinear v₁ v₂ = ∃ α : K, ColinearWith v₁ v₂ α := by rfl

/-- Equivalence unfolding for `Colinear`. -/
theorem colinear_iff {ι : Type u} {K : Type v} [Semiring K] {v₁ v₂ : ι → K} :
    Colinear v₁ v₂ ↔ ∃ α : K, ColinearWith v₁ v₂ α := Iff.rfl

section ColinearAPI

variable {ι : Type u} {K : Type v}

/-- The scalar in `ColinearWith v₁ v₂ α` is nonzero. -/
theorem ColinearWith.ne_zero [Semiring K] {v₁ v₂ : ι → K} {α : K}
    (h : ColinearWith v₁ v₂ α) : α ≠ 0 := h.1

/-- The scaling equation in `ColinearWith v₁ v₂ α`. -/
theorem ColinearWith.eq_smul [Semiring K] {v₁ v₂ : ι → K} {α : K}
    (h : ColinearWith v₁ v₂ α) : v₁ = α • v₂ := h.2

/-- Coordinatewise evaluation of `ColinearWith`. -/
theorem ColinearWith.apply [Semiring K] {v₁ v₂ : ι → K} {α : K}
    (h : ColinearWith v₁ v₂ α) (i : ι) : v₁ i = α * v₂ i := by
  rw [h.2]
  rfl

/-- Reflexivity of `ColinearWith` with scalar `1`. -/
theorem ColinearWith.refl [DivisionRing K] (v : ι → K) : ColinearWith v v 1 :=
  ⟨one_ne_zero, (one_smul K v).symm⟩

/-- Symmetry of `ColinearWith` via scalar inversion. -/
theorem ColinearWith.symm [DivisionRing K] {v₁ v₂ : ι → K} {α : K}
    (h : ColinearWith v₁ v₂ α) : ColinearWith v₂ v₁ α⁻¹ := by
  refine ⟨inv_ne_zero h.1, ?_⟩
  rw [h.2, smul_smul, inv_mul_cancel₀ h.1, one_smul]

/-- Transitivity of `ColinearWith` via scalar multiplication. -/
theorem ColinearWith.trans [DivisionRing K] {v₁ v₂ v₃ : ι → K} {α β : K}
    (h₁ : ColinearWith v₁ v₂ α) (h₂ : ColinearWith v₂ v₃ β) :
    ColinearWith v₁ v₃ (α * β) := by
  refine ⟨mul_ne_zero h₁.1 h₂.1, ?_⟩
  rw [h₁.2, h₂.2, smul_smul]

/-- Reflexivity of `Colinear`. -/
theorem Colinear.refl [DivisionRing K] (v : ι → K) : Colinear v v :=
  ⟨1, ColinearWith.refl v⟩

/-- Symmetry of `Colinear`. -/
theorem Colinear.symm [DivisionRing K] {v₁ v₂ : ι → K} (h : Colinear v₁ v₂) :
    Colinear v₂ v₁ :=
  let ⟨α, hα⟩ := h
  ⟨α⁻¹, hα.symm⟩

/-- Transitivity of `Colinear`. -/
theorem Colinear.trans [DivisionRing K] {v₁ v₂ v₃ : ι → K}
    (h₁ : Colinear v₁ v₂) (h₂ : Colinear v₂ v₃) : Colinear v₁ v₃ :=
  let ⟨α, hα⟩ := h₁
  let ⟨β, hβ⟩ := h₂
  ⟨α * β, hα.trans hβ⟩

/-- Co-linearity is an equivalence relation on `ι → K` over any division ring `K`. -/
theorem colinear_equivalence [DivisionRing K] :
    Equivalence (Colinear (ι := ι) (K := K)) :=
  ⟨Colinear.refl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- For a nonzero target vector `v₂`, the co-linearity scalar relating `v₁` to `v₂` is unique. -/
theorem colinearWith_unique [DivisionRing K] {v₁ v₂ : ι → K} {α β : K}
    (hv₂ : v₂ ≠ 0) (hα : ColinearWith v₁ v₂ α) (hβ : ColinearWith v₁ v₂ β) : α = β := by
  obtain ⟨i, hi⟩ : ∃ i, v₂ i ≠ 0 := by
    by_contra h
    push Not at h
    exact hv₂ (funext h)
  have heq : α * v₂ i = β * v₂ i := by
    rw [← hα.apply i, hβ.apply i]
  exact mul_right_cancel₀ hi heq

/-- A vector is co-linear with `0` on the left if and only if it is `0`. -/
@[simp] theorem colinear_zero_left_iff [DivisionRing K] {v : ι → K} :
    Colinear (0 : ι → K) v ↔ v = 0 := by
  constructor
  · rintro ⟨α, hα, hv⟩
    funext i
    have hi : (0 : K) = α * v i := by
      simpa using congrFun hv i
    exact (mul_eq_zero.mp hi.symm).resolve_left hα
  · rintro rfl
    exact Colinear.refl 0

/-- A vector is co-linear with `0` on the right if and only if it is `0`. -/
@[simp] theorem colinear_zero_right_iff [DivisionRing K] {v : ι → K} :
    Colinear v (0 : ι → K) ↔ v = 0 := by
  constructor
  · rintro ⟨α, _, hv⟩
    rw [hv, smul_zero]
  · rintro rfl
    exact Colinear.refl 0

/-- Co-linear vectors are simultaneously nonzero. -/
theorem ColinearWith.ne_zero_iff [DivisionRing K] {v₁ v₂ : ι → K} {α : K}
    (h : ColinearWith v₁ v₂ α) : v₁ ≠ 0 ↔ v₂ ≠ 0 := by
  constructor
  · intro hv₁ hv₂
    subst hv₂
    exact hv₁ (colinear_zero_right_iff.mp ⟨α, h⟩)
  · intro hv₂ hv₁
    subst hv₁
    exact hv₂ (colinear_zero_left_iff.mp ⟨α, h⟩)

/-- Unscaled co-linear vectors are simultaneously nonzero. -/
theorem Colinear.ne_zero_iff [DivisionRing K] {v₁ v₂ : ι → K}
    (h : Colinear v₁ v₂) : v₁ ≠ 0 ↔ v₂ ≠ 0 :=
  let ⟨_, hα⟩ := h
  hα.ne_zero_iff

end ColinearAPI

/-! ### Tree Co-linearity and Co-linear Independence -/

/-- Two trees `t₁, t₂` are co-linear with scalar `α` relative to a tree-indexed matrix `H` if
their rows `H t₁` and `H t₂` satisfy `ColinearWith (H t₁) (H t₂) α`. -/
def TreeColinearWith {Ω : ℕ → Type u} {C : Type w} {K : Type v} [Semiring K]
    (H : RankedTree Ω → C → K) (α : K) (t₁ t₂ : RankedTree Ω) : Prop :=
  ColinearWith (H t₁) (H t₂) α

/-- Unfolding lemma for `TreeColinearWith`. -/
theorem treeColinearWith_def {Ω : ℕ → Type u} {C : Type w} {K : Type v} [Semiring K]
    (H : RankedTree Ω → C → K) (α : K) (t₁ t₂ : RankedTree Ω) :
    TreeColinearWith H α t₁ t₂ = ColinearWith (H t₁) (H t₂) α := by rfl

/-- Characterization of `TreeColinearWith`. -/
@[simp] theorem treeColinearWith_iff {Ω : ℕ → Type u} {C : Type w} {K : Type v} [Semiring K]
    {H : RankedTree Ω → C → K} {α : K} {t₁ t₂ : RankedTree Ω} :
    TreeColinearWith H α t₁ t₂ ↔ ColinearWith (H t₁) (H t₂) α := Iff.rfl

/-- Two trees `t₁, t₂` are co-linear relative to a tree-indexed matrix `H` if their rows `H t₁`
and `H t₂` are co-linear. -/
def TreeColinear {Ω : ℕ → Type u} {C : Type w} {K : Type v} [Semiring K]
    (H : RankedTree Ω → C → K) (t₁ t₂ : RankedTree Ω) : Prop :=
  Colinear (H t₁) (H t₂)

/-- Unfolding lemma for `TreeColinear`. -/
theorem treeColinear_def {Ω : ℕ → Type u} {C : Type w} {K : Type v} [Semiring K]
    (H : RankedTree Ω → C → K) (t₁ t₂ : RankedTree Ω) :
    TreeColinear H t₁ t₂ = Colinear (H t₁) (H t₂) := by rfl

/-- Characterization of `TreeColinear`. -/
@[simp] theorem treeColinear_iff {Ω : ℕ → Type u} {C : Type w} {K : Type v} [Semiring K]
    {H : RankedTree Ω → C → K} {t₁ t₂ : RankedTree Ω} :
    TreeColinear H t₁ t₂ ↔ Colinear (H t₁) (H t₂) := Iff.rfl

/-- Tree co-linearity with respect to any matrix `H` over a division ring is an equivalence
relation. -/
theorem treeColinear_equivalence {Ω : ℕ → Type u} {C : Type w} {K : Type v} [DivisionRing K]
    (H : RankedTree Ω → C → K) : Equivalence (TreeColinear H) :=
  ⟨fun t => Colinear.refl (H t), fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩

/-- A vector `v : ι → K` is co-linearly independent from a set `B` of vectors if it is not
co-linear with any vector in `B`. -/
def ColinearIndepFrom {ι : Type u} {K : Type v} [Semiring K] (v : ι → K) (B : Set (ι → K)) :
    Prop :=
  ∀ b ∈ B, ¬ Colinear v b

/-- Unfolding lemma for `ColinearIndepFrom`. -/
theorem colinearIndepFrom_def {ι : Type u} {K : Type v} [Semiring K] (v : ι → K)
    (B : Set (ι → K)) : ColinearIndepFrom v B = ∀ b ∈ B, ¬ Colinear v b := by rfl

/-- Characterization of `ColinearIndepFrom`. -/
theorem colinearIndepFrom_iff {ι : Type u} {K : Type v} [Semiring K] {v : ι → K}
    {B : Set (ι → K)} : ColinearIndepFrom v B ↔ ∀ b ∈ B, ¬ Colinear v b := Iff.rfl

/-! ### Tree Observation Tables -/

/-- A finite observation table `(rows, cols, basis)` for a formal tree series `f`, recording
row-title trees `T`, column-title contexts `C` containing the empty context `◇`, and basis
row-title trees `B ⊆ T`. -/
structure TreeObservationTable {Ω : ℕ → Type u} {K : Type v} (f : TreeSeries Ω K) where
  /-- Finite set of row-title trees `T`. -/
  rows : Finset (RankedTree Ω)
  /-- Finite set of column-title contexts `C`. -/
  cols : Finset (RankedContext Ω)
  /-- Finite set of basis row-title trees `B ⊆ T`. -/
  basis : Finset (RankedTree Ω)
  /-- Every basis tree belongs to the row-title set. -/
  basis_subset : basis ⊆ rows
  /-- The empty context `◇` belongs to the column-title set. -/
  hole_mem_cols : RankedContext.hole ∈ cols

namespace TreeObservationTable

variable {Ω : ℕ → Type u} {K : Type v} {f : TreeSeries Ω K}

/-- Table entry at tree `t` and context `c`, equal to `f (c.plug t)`. -/
def entry (_tbl : TreeObservationTable f) (t : RankedTree Ω) (c : RankedContext Ω) : K :=
  f (c.plug t)

/-- Unfolding lemma for `TreeObservationTable.entry`. -/
theorem entry_def (tbl : TreeObservationTable f) :
    tbl.entry = fun t c => f (c.plug t) := by rfl

/-- Evaluation lemma for `TreeObservationTable.entry`. -/
@[simp] theorem entry_apply (tbl : TreeObservationTable f) (t : RankedTree Ω)
    (c : RankedContext Ω) : tbl.entry t c = f (c.plug t) := by rfl

/-- The row vector of `tbl` indexed by tree `t`, restricted to `tbl.cols`. -/
def row (tbl : TreeObservationTable f) (t : RankedTree Ω) : {c // c ∈ tbl.cols} → K :=
  fun c => f (c.1.plug t)

/-- Unfolding lemma for `TreeObservationTable.row`. -/
theorem row_def (tbl : TreeObservationTable f) (t : RankedTree Ω) :
    tbl.row t = fun c => f (c.1.plug t) := by rfl

/-- Evaluation lemma for `TreeObservationTable.row`. -/
@[simp] theorem row_apply (tbl : TreeObservationTable f) (t : RankedTree Ω)
    (c : {c // c ∈ tbl.cols}) : tbl.row t c = f (c.1.plug t) := by rfl

/-- Evaluating a table row at the empty context `◇` recovers `f t`. -/
theorem row_hole (tbl : TreeObservationTable f) (t : RankedTree Ω) :
    tbl.row t ⟨RankedContext.hole, tbl.hole_mem_cols⟩ = f t := by
  simp

/-- The row of `tbl` at `t` coincides with `TreeHankelMatrix.rowOn` restricted to `tbl.cols`. -/
theorem row_eq_rowOn (tbl : TreeObservationTable f) (t : RankedTree Ω) :
    tbl.row t = TreeHankelMatrix.rowOn f (tbl.cols : Set (RankedContext Ω)) t := by rfl

/-! #### Core Table Invariants -/

/-- An observation table is prefix-closed if every subtree of every row-title tree also belongs
to `tbl.rows`. -/
def IsPrefixClosed [∀ k, DecidableEq (Ω k)] (tbl : TreeObservationTable f) : Prop :=
  ∀ t ∈ tbl.rows, t.subtrees ⊆ tbl.rows

/-- Unfolding lemma for `TreeObservationTable.IsPrefixClosed`. -/
theorem isPrefixClosed_def [∀ k, DecidableEq (Ω k)] (tbl : TreeObservationTable f) :
    tbl.IsPrefixClosed = ∀ t ∈ tbl.rows, t.subtrees ⊆ tbl.rows := by rfl

/-- Characterization of `TreeObservationTable.IsPrefixClosed`. -/
theorem isPrefixClosed_iff [∀ k, DecidableEq (Ω k)] {tbl : TreeObservationTable f} :
    tbl.IsPrefixClosed ↔ ∀ t ∈ tbl.rows, t.subtrees ⊆ tbl.rows := Iff.rfl

/-- In a prefix-closed observation table, every direct child of a row-title node belongs to
`tbl.rows`. -/
theorem IsPrefixClosed.child_mem [∀ k, DecidableEq (Ω k)] {tbl : TreeObservationTable f}
    (h : tbl.IsPrefixClosed) {k : ℕ} {σ : Ω k} {children : Fin k → RankedTree Ω}
    (ht : RankedTree.node σ children ∈ tbl.rows) (i : Fin k) :
    children i ∈ tbl.rows :=
  h _ ht (RankedTree.child_mem_subtrees σ children i)

/-- The basis `tbl.basis` is a valid co-linear basis of `tbl.rows` if every basis row is nonzero,
distinct basis rows are pairwise non-co-linear, and every nonzero row in `tbl.rows` is co-linear
with some basis row. -/
def IsBasis [Semiring K] (tbl : TreeObservationTable f) : Prop :=
  (∀ b ∈ tbl.basis, tbl.row b ≠ 0) ∧
    (∀ b₁ ∈ tbl.basis, ∀ b₂ ∈ tbl.basis, b₁ ≠ b₂ → ¬ Colinear (tbl.row b₁) (tbl.row b₂)) ∧
    (∀ t ∈ tbl.rows, tbl.row t ≠ 0 → ∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b))

/-- Unfolding lemma for `TreeObservationTable.IsBasis`. -/
theorem isBasis_def [Semiring K] (tbl : TreeObservationTable f) :
    tbl.IsBasis =
      ((∀ b ∈ tbl.basis, tbl.row b ≠ 0) ∧
        (∀ b₁ ∈ tbl.basis, ∀ b₂ ∈ tbl.basis, b₁ ≠ b₂ → ¬ Colinear (tbl.row b₁) (tbl.row b₂)) ∧
        (∀ t ∈ tbl.rows, tbl.row t ≠ 0 → ∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b))) := by
  rfl

/-- Characterization of `TreeObservationTable.IsBasis`. -/
theorem isBasis_iff [Semiring K] {tbl : TreeObservationTable f} :
    tbl.IsBasis ↔
      (∀ b ∈ tbl.basis, tbl.row b ≠ 0) ∧
        (∀ b₁ ∈ tbl.basis, ∀ b₂ ∈ tbl.basis, b₁ ≠ b₂ → ¬ Colinear (tbl.row b₁) (tbl.row b₂)) ∧
        (∀ t ∈ tbl.rows, tbl.row t ≠ 0 → ∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b)) :=
  Iff.rfl

/-- Every basis tree in a basis table has a nonzero row. -/
theorem IsBasis.row_ne_zero [Semiring K] {tbl : TreeObservationTable f} (hB : tbl.IsBasis)
    {b : RankedTree Ω} (hb : b ∈ tbl.basis) : tbl.row b ≠ 0 :=
  hB.1 b hb

/-- Two basis trees with co-linear rows must be equal. -/
theorem IsBasis.eq_of_colinear [Semiring K] {tbl : TreeObservationTable f} (hB : tbl.IsBasis)
    {b₁ b₂ : RankedTree Ω} (hb₁ : b₁ ∈ tbl.basis) (hb₂ : b₂ ∈ tbl.basis)
    (hcol : Colinear (tbl.row b₁) (tbl.row b₂)) : b₁ = b₂ := by
  by_contra hne
  exact hB.2.1 b₁ hb₁ b₂ hb₂ hne hcol

/-- Any tree whose row is co-linear with some basis row has a unique basis representative and a
unique nonzero co-linearity scalar. -/
theorem IsBasis.existsUnique_basis_of_exists [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t : RankedTree Ω}
    (hex : ∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b)) :
    ∃! b : RankedTree Ω, b ∈ tbl.basis ∧ ∃! α : K, ColinearWith (tbl.row t) (tbl.row b) α := by
  rcases hex with ⟨b, hb, α, hα⟩
  refine ⟨b, ⟨hb, ⟨α, hα, fun β hβ => colinearWith_unique (hB.1 b hb) hβ hα⟩⟩, ?_⟩
  rintro b' ⟨hb', α', hα', _⟩
  exact hB.eq_of_colinear hb' hb ((Colinear.symm ⟨α', hα'⟩).trans ⟨α, hα⟩)

/-- Every row-title tree `t ∈ tbl.rows` with nonzero row has a unique basis representative
`b ∈ tbl.basis` and a unique nonzero scalar `α : K` such that
`ColinearWith (tbl.row t) (tbl.row b) α`. -/
theorem IsBasis.existsUnique_basis [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t : RankedTree Ω} (ht : t ∈ tbl.rows) (hne : tbl.row t ≠ 0) :
    ∃! b : RankedTree Ω, b ∈ tbl.basis ∧ ∃! α : K, ColinearWith (tbl.row t) (tbl.row b) α :=
  hB.existsUnique_basis_of_exists (hB.2.2 t ht hne)

/-- An observation table is closed if every one-step extension of `tbl.basis` lies in `tbl.rows`
and every one-step extension of `tbl.rows` has either a zero row or a row co-linear with some
basis row. -/
def IsClosed [Semiring K] (tbl : TreeObservationTable f) : Prop :=
  (∀ t ∈ extTrees (tbl.basis : Set (RankedTree Ω)), t ∈ tbl.rows) ∧
    ∀ t ∈ extTrees (tbl.rows : Set (RankedTree Ω)),
      tbl.row t = 0 ∨ ∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b)

/-- Unfolding lemma for `TreeObservationTable.IsClosed`. -/
theorem isClosed_def [Semiring K] (tbl : TreeObservationTable f) :
    tbl.IsClosed =
      ((∀ t ∈ extTrees (tbl.basis : Set (RankedTree Ω)), t ∈ tbl.rows) ∧
        ∀ t ∈ extTrees (tbl.rows : Set (RankedTree Ω)),
          tbl.row t = 0 ∨ ∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b)) := by rfl

/-- Characterization of `TreeObservationTable.IsClosed`. -/
theorem isClosed_iff [Semiring K] {tbl : TreeObservationTable f} :
    tbl.IsClosed ↔
      (∀ t ∈ extTrees (tbl.basis : Set (RankedTree Ω)), t ∈ tbl.rows) ∧
        ∀ t ∈ extTrees (tbl.rows : Set (RankedTree Ω)),
          tbl.row t = 0 ∨ ∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b) := Iff.rfl

/-- An observation table is zero-consistent if whenever a row-title tree `t ∈ tbl.rows` has zero
row, every one-step extension of `tbl.rows` containing `t` as a child also has zero row. -/
def IsZeroConsistent [Zero K] (tbl : TreeObservationTable f) : Prop :=
  ∀ t ∈ tbl.rows, tbl.row t = 0 →
    ∀ t' ∈ extTreesWith (tbl.rows : Set (RankedTree Ω)) t, tbl.row t' = 0

/-- Unfolding lemma for `TreeObservationTable.IsZeroConsistent`. -/
theorem isZeroConsistent_def [Zero K] (tbl : TreeObservationTable f) :
    tbl.IsZeroConsistent =
      ∀ t ∈ tbl.rows, tbl.row t = 0 →
        ∀ t' ∈ extTreesWith (tbl.rows : Set (RankedTree Ω)) t, tbl.row t' = 0 := by rfl

/-- Characterization of `TreeObservationTable.IsZeroConsistent`. -/
theorem isZeroConsistent_iff [Zero K] {tbl : TreeObservationTable f} :
    tbl.IsZeroConsistent ↔
      ∀ t ∈ tbl.rows, tbl.row t = 0 →
        ∀ t' ∈ extTreesWith (tbl.rows : Set (RankedTree Ω)) t, tbl.row t' = 0 := Iff.rfl

/-- An observation table is co-linear-consistent if whenever two row-title trees `t₁, t₂ ∈ tbl.rows`
have co-linear rows with scalar `α`, plugging them into any one-step context extension of
`tbl.rows` preserves co-linearity with the same scalar `α`. -/
def IsColinearConsistent [Semiring K] (tbl : TreeObservationTable f) : Prop :=
  ∀ t₁ ∈ tbl.rows, ∀ t₂ ∈ tbl.rows, ∀ α : K,
    ColinearWith (tbl.row t₁) (tbl.row t₂) α →
      ∀ c ∈ extContexts (tbl.rows : Set (RankedTree Ω)),
        ColinearWith (tbl.row (c.plug t₁)) (tbl.row (c.plug t₂)) α

/-- Unfolding lemma for `TreeObservationTable.IsColinearConsistent`. -/
theorem isColinearConsistent_def [Semiring K] (tbl : TreeObservationTable f) :
    tbl.IsColinearConsistent =
      ∀ t₁ ∈ tbl.rows, ∀ t₂ ∈ tbl.rows, ∀ α : K,
        ColinearWith (tbl.row t₁) (tbl.row t₂) α →
          ∀ c ∈ extContexts (tbl.rows : Set (RankedTree Ω)),
            ColinearWith (tbl.row (c.plug t₁)) (tbl.row (c.plug t₂)) α := by rfl

/-- Characterization of `TreeObservationTable.IsColinearConsistent`. -/
theorem isColinearConsistent_iff [Semiring K] {tbl : TreeObservationTable f} :
    tbl.IsColinearConsistent ↔
      ∀ t₁ ∈ tbl.rows, ∀ t₂ ∈ tbl.rows, ∀ α : K,
        ColinearWith (tbl.row t₁) (tbl.row t₂) α →
          ∀ c ∈ extContexts (tbl.rows : Set (RankedTree Ω)),
            ColinearWith (tbl.row (c.plug t₁)) (tbl.row (c.plug t₂)) α := Iff.rfl

/-- An observation table is consistent if it is both zero-consistent and co-linear-consistent. -/
def IsConsistent [Semiring K] (tbl : TreeObservationTable f) : Prop :=
  tbl.IsZeroConsistent ∧ tbl.IsColinearConsistent

/-- Unfolding lemma for `TreeObservationTable.IsConsistent`. -/
theorem isConsistent_def [Semiring K] (tbl : TreeObservationTable f) :
    tbl.IsConsistent = (tbl.IsZeroConsistent ∧ tbl.IsColinearConsistent) := by rfl

/-- Characterization of `TreeObservationTable.IsConsistent`. -/
theorem isConsistent_iff [Semiring K] {tbl : TreeObservationTable f} :
    tbl.IsConsistent ↔ tbl.IsZeroConsistent ∧ tbl.IsColinearConsistent := Iff.rfl

/-! #### Canonical Basis Representative and Scalar Coefficient -/

section BasisSelectors

/-- Canonical basis representative of a tree `t` in a basis observation table `tbl`: when `t` is
co-linear with a basis tree (in particular for any `t ∈ tbl.rows` with `tbl.row t ≠ 0`), returns
that unique `b ∈ tbl.basis`; otherwise returns `t`. -/
noncomputable def basisRep [DivisionRing K] (tbl : TreeObservationTable f) (hB : tbl.IsBasis)
    (t : RankedTree Ω) : RankedTree Ω :=
  @dite _ (∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b)) (Classical.propDecidable _)
    (fun h => Classical.choose (hB.existsUnique_basis_of_exists h))
    (fun _ => t)

/-- Unfolding lemma for `TreeObservationTable.basisRep`. -/
theorem basisRep_def [DivisionRing K] (tbl : TreeObservationTable f) (hB : tbl.IsBasis)
    (t : RankedTree Ω) :
    tbl.basisRep hB t =
      @dite _ (∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b)) (Classical.propDecidable _)
        (fun h => Classical.choose (hB.existsUnique_basis_of_exists h))
        (fun _ => t) := by rfl

/-- Canonical scalar coefficient of a tree `t` relative to its basis representative in a basis
observation table `tbl`: returns the unique nonzero `α : K` such that
`ColinearWith (tbl.row t) (tbl.row (tbl.basisRep hB t)) α` when `t` is co-linear with a basis
tree, and defaults to `0` otherwise (in particular whenever `tbl.row t = 0`). -/
noncomputable def basisCoeff [DivisionRing K] (tbl : TreeObservationTable f) (hB : tbl.IsBasis)
    (t : RankedTree Ω) : K :=
  @dite _ (∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b)) (Classical.propDecidable _)
    (fun h => Classical.choose (Classical.choose_spec (hB.existsUnique_basis_of_exists h)).1.2)
    (fun _ => 0)

/-- Unfolding lemma for `TreeObservationTable.basisCoeff`. -/
theorem basisCoeff_def [DivisionRing K] (tbl : TreeObservationTable f) (hB : tbl.IsBasis)
    (t : RankedTree Ω) :
    tbl.basisCoeff hB t =
      @dite _ (∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b)) (Classical.propDecidable _)
        (fun h => Classical.choose (Classical.choose_spec (hB.existsUnique_basis_of_exists h)).1.2)
        (fun _ => 0) := by rfl

/-- Whenever `t` is co-linear with some basis row, `tbl.basisRep hB t` belongs to `tbl.basis`. -/
theorem basisRep_mem_basis_of_exists [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t : RankedTree Ω}
    (hex : ∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b)) :
    tbl.basisRep hB t ∈ tbl.basis := by
  rw [basisRep_def, dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec (hB.existsUnique_basis_of_exists hex)).1.1

/-- For every `t ∈ tbl.rows` with nonzero row, `tbl.basisRep hB t` belongs to `tbl.basis`. -/
theorem basisRep_mem_basis [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t : RankedTree Ω} (ht : t ∈ tbl.rows) (hne : tbl.row t ≠ 0) :
    tbl.basisRep hB t ∈ tbl.basis :=
  tbl.basisRep_mem_basis_of_exists hB (hB.2.2 t ht hne)

/-- Whenever `t` is co-linear with some basis row, `tbl.row t` is co-linear with
`tbl.row (tbl.basisRep hB t)` with scalar `tbl.basisCoeff hB t`. -/
theorem colinearWith_basisRep_of_exists [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t : RankedTree Ω}
    (hex : ∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b)) :
    ColinearWith (tbl.row t) (tbl.row (tbl.basisRep hB t)) (tbl.basisCoeff hB t) := by
  rw [basisRep_def, basisCoeff_def, dite_eq_left_of_eq_true (eq_true hex),
    dite_eq_left_of_eq_true (eq_true hex)]
  exact (Classical.choose_spec
    (Classical.choose_spec (hB.existsUnique_basis_of_exists hex)).1.2).1

/-- For every `t ∈ tbl.rows` with nonzero row, `tbl.row t` is co-linear with
`tbl.row (tbl.basisRep hB t)` with scalar `tbl.basisCoeff hB t`. -/
theorem colinearWith_basisRep [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t : RankedTree Ω} (ht : t ∈ tbl.rows) (hne : tbl.row t ≠ 0) :
    ColinearWith (tbl.row t) (tbl.row (tbl.basisRep hB t)) (tbl.basisCoeff hB t) :=
  tbl.colinearWith_basisRep_of_exists hB (hB.2.2 t ht hne)

/-- If `b ∈ tbl.basis` and `ColinearWith (tbl.row t) (tbl.row b) α`, then
`tbl.basisRep hB t = b`. -/
theorem basisRep_eq_of_colinearWith [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t b : RankedTree Ω} {α : K} (hb : b ∈ tbl.basis)
    (hcol : ColinearWith (tbl.row t) (tbl.row b) α) :
    tbl.basisRep hB t = b := by
  have hex : ∃ b' ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b') := ⟨b, hb, α, hcol⟩
  have hrep_mem : tbl.basisRep hB t ∈ tbl.basis := tbl.basisRep_mem_basis_of_exists hB hex
  have hrep_col : Colinear (tbl.row t) (tbl.row (tbl.basisRep hB t)) :=
    ⟨tbl.basisCoeff hB t, tbl.colinearWith_basisRep_of_exists hB hex⟩
  exact hB.eq_of_colinear hrep_mem hb (hrep_col.symm.trans ⟨α, hcol⟩)

/-- If `b ∈ tbl.basis` and `ColinearWith (tbl.row t) (tbl.row b) α`, then
`tbl.basisCoeff hB t = α`. -/
theorem basisCoeff_eq_of_colinearWith [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t b : RankedTree Ω} {α : K} (hb : b ∈ tbl.basis)
    (hcol : ColinearWith (tbl.row t) (tbl.row b) α) :
    tbl.basisCoeff hB t = α := by
  have hex : ∃ b' ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b') := ⟨b, hb, α, hcol⟩
  have hcw := tbl.colinearWith_basisRep_of_exists hB hex
  rw [tbl.basisRep_eq_of_colinearWith hB hb hcol] at hcw
  exact colinearWith_unique (hB.1 b hb) hcw hcol

/-- The basis representative of any basis tree `b ∈ tbl.basis` is `b` itself. -/
theorem basisRep_of_mem_basis [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {b : RankedTree Ω} (hb : b ∈ tbl.basis) :
    tbl.basisRep hB b = b :=
  tbl.basisRep_eq_of_colinearWith hB hb (ColinearWith.refl (tbl.row b))

/-- The scalar coefficient of any basis tree `b ∈ tbl.basis` is `1`. -/
theorem basisCoeff_of_mem_basis [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {b : RankedTree Ω} (hb : b ∈ tbl.basis) :
    tbl.basisCoeff hB b = 1 :=
  tbl.basisCoeff_eq_of_colinearWith hB hb (ColinearWith.refl (tbl.row b))

/-- When `tbl.row t = 0`, the canonical scalar coefficient `tbl.basisCoeff hB t` is `0`. -/
theorem basisCoeff_of_row_eq_zero [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t : RankedTree Ω} (h0 : tbl.row t = 0) :
    tbl.basisCoeff hB t = 0 := by
  have hnot : ¬ ∃ b ∈ tbl.basis, Colinear (tbl.row t) (tbl.row b) := by
    rintro ⟨b, hb, hcol⟩
    rw [h0, colinear_zero_left_iff] at hcol
    exact hB.1 b hb hcol
  rw [basisCoeff_def, dite_eq_right_of_eq_false (eq_false hnot)]

/-- For every `t ∈ tbl.rows` with nonzero row, `tbl.basisCoeff hB t ≠ 0`. -/
theorem basisCoeff_ne_zero [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t : RankedTree Ω} (ht : t ∈ tbl.rows) (hne : tbl.row t ≠ 0) :
    tbl.basisCoeff hB t ≠ 0 :=
  (tbl.colinearWith_basisRep hB ht hne).ne_zero

/-- Every row-title tree `t ∈ tbl.rows` (zero or nonzero) satisfies
`tbl.row t = tbl.basisCoeff hB t • tbl.row (tbl.basisRep hB t)`. -/
theorem row_eq_basisCoeff_smul_basisRep [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t : RankedTree Ω} (ht : t ∈ tbl.rows) :
    tbl.row t = tbl.basisCoeff hB t • tbl.row (tbl.basisRep hB t) := by
  by_cases h0 : tbl.row t = 0
  · rw [h0, tbl.basisCoeff_of_row_eq_zero hB h0, zero_smul]
  · exact (tbl.colinearWith_basisRep hB ht h0).eq_smul

/-- Two trees with co-linear nonzero rows share the same canonical basis representative. -/
theorem basisRep_eq_of_colinear [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t₁ t₂ : RankedTree Ω} (ht₁ : t₁ ∈ tbl.rows) (hne₁ : tbl.row t₁ ≠ 0)
    (hcol : Colinear (tbl.row t₁) (tbl.row t₂)) :
    tbl.basisRep hB t₁ = tbl.basisRep hB t₂ := by
  have hb₁ : tbl.basisRep hB t₁ ∈ tbl.basis := tbl.basisRep_mem_basis hB ht₁ hne₁
  have hcw₁ := tbl.colinearWith_basisRep hB ht₁ hne₁
  rcases hcol with ⟨α, hα⟩
  have hcw₂ :
      ColinearWith (tbl.row t₂) (tbl.row (tbl.basisRep hB t₁)) (α⁻¹ * tbl.basisCoeff hB t₁) :=
    hα.symm.trans hcw₁
  exact (tbl.basisRep_eq_of_colinearWith hB hb₁ hcw₂).symm

/-- If `ColinearWith (tbl.row t₁) (tbl.row t₂) α` with `t₁ ∈ tbl.rows` and `tbl.row t₁ ≠ 0`, then
`tbl.basisCoeff hB t₁ = α * tbl.basisCoeff hB t₂`. -/
theorem basisCoeff_eq_mul_of_colinearWith [DivisionRing K] {tbl : TreeObservationTable f}
    (hB : tbl.IsBasis) {t₁ t₂ : RankedTree Ω} {α : K} (ht₁ : t₁ ∈ tbl.rows)
    (hne₁ : tbl.row t₁ ≠ 0) (hcol : ColinearWith (tbl.row t₁) (tbl.row t₂) α) :
    tbl.basisCoeff hB t₁ = α * tbl.basisCoeff hB t₂ := by
  have hb₁ : tbl.basisRep hB t₁ ∈ tbl.basis := tbl.basisRep_mem_basis hB ht₁ hne₁
  have hcw₁ := tbl.colinearWith_basisRep hB ht₁ hne₁
  have hcw₂ :
      ColinearWith (tbl.row t₂) (tbl.row (tbl.basisRep hB t₁)) (α⁻¹ * tbl.basisCoeff hB t₁) :=
    hcol.symm.trans hcw₁
  have hc₂ : tbl.basisCoeff hB t₂ = α⁻¹ * tbl.basisCoeff hB t₁ :=
    tbl.basisCoeff_eq_of_colinearWith hB hb₁ hcw₂
  rw [hc₂, ← mul_assoc, mul_inv_cancel₀ hcol.ne_zero, one_mul]

end BasisSelectors

end TreeObservationTable

/-! ### Concrete Non-Degenerate Witness over `BinaryLeafAlphabet` -/

/-- Decidable equality on each rank slice of `BinaryLeafAlphabet`. -/
scoped instance instDecidableEqBinaryLeafAlphabet :
    ∀ k : ℕ, DecidableEq (BinaryLeafAlphabet k)
  | 0 => inferInstanceAs (DecidableEq PUnit)
  | 1 => inferInstanceAs (DecidableEq PEmpty)
  | 2 => inferInstanceAs (DecidableEq PUnit)
  | _ + 3 => inferInstanceAs (DecidableEq PEmpty)

/-- The constant-one rational tree series over `BinaryLeafAlphabet`. -/
def constOneSeries : TreeSeries BinaryLeafAlphabet ℚ :=
  fun _ => (1 : ℚ)

/-- Unfolding lemma for `constOneSeries`. -/
theorem constOneSeries_def : constOneSeries = fun _ => (1 : ℚ) := by rfl

/-- Evaluation lemma for `constOneSeries`. -/
@[simp] theorem constOneSeries_apply (t : RankedTree BinaryLeafAlphabet) :
    constOneSeries t = 1 := by rfl

/-- A concrete observation table for `constOneSeries` with `rows = {a, b(a, a)}`,
`basis = {a}`, and `cols = {◇}`. -/
@[expose] noncomputable def constOneTable : TreeObservationTable constOneSeries where
  rows := {binaryLeaf, binaryNode binaryLeaf binaryLeaf}
  cols := {RankedContext.hole}
  basis := {binaryLeaf}
  basis_subset := by
    intro t ht
    simp only [Finset.mem_singleton] at ht
    subst ht
    simp
  hole_mem_cols := Finset.mem_singleton_self _

/-- Row-title set of `constOneTable`. -/
@[simp] theorem constOneTable_rows :
    constOneTable.rows = {binaryLeaf, binaryNode binaryLeaf binaryLeaf} := by rfl

/-- Column-context set of `constOneTable`. -/
@[simp] theorem constOneTable_cols :
    constOneTable.cols = {RankedContext.hole} := by rfl

/-- Basis set of `constOneTable`. -/
@[simp] theorem constOneTable_basis :
    constOneTable.basis = {binaryLeaf} := by rfl

/-- Every row of `constOneTable` is the constant-one vector. -/
theorem constOneTable_row_apply (t : RankedTree BinaryLeafAlphabet)
    (c : {c // c ∈ constOneTable.cols}) : constOneTable.row t c = 1 := by
  rfl

/-- Every row of `constOneTable` is nonzero. -/
private theorem constOneTable_row_ne_zero (t : RankedTree BinaryLeafAlphabet) :
    constOneTable.row t ≠ 0 := by
  intro h
  have h1 := congrFun h ⟨RankedContext.hole, constOneTable.hole_mem_cols⟩
  simp at h1

/-- `constOneTable` is prefix-closed. -/
theorem constOneTable_isPrefixClosed : constOneTable.IsPrefixClosed := by
  have hleaf : binaryLeaf.subtrees = {binaryLeaf} :=
    RankedTree.subtrees_leaf (Ω := BinaryLeafAlphabet) (PUnit.unit : BinaryLeafAlphabet 0)
  have hnode : (binaryNode binaryLeaf binaryLeaf).subtrees =
      insert (binaryNode binaryLeaf binaryLeaf)
        (Finset.univ.biUnion (fun i : Fin 2 => (![binaryLeaf, binaryLeaf] i).subtrees)) :=
    RankedTree.subtrees_node (Ω := BinaryLeafAlphabet) (k := 2)
      (PUnit.unit : BinaryLeafAlphabet 2) ![binaryLeaf, binaryLeaf]
  intro t ht s hs
  have hrows : t = binaryLeaf ∨ t = binaryNode binaryLeaf binaryLeaf := by
    simpa [constOneTable] using ht
  rcases hrows with rfl | rfl
  · rw [hleaf, Finset.mem_singleton] at hs
    subst hs
    simp [constOneTable]
  · rw [hnode, Finset.mem_insert, Finset.mem_biUnion] at hs
    rcases hs with rfl | ⟨i, _, hi⟩
    · simp [constOneTable]
    · match i with
      | ⟨0, _⟩ =>
        change s ∈ binaryLeaf.subtrees at hi
        rw [hleaf, Finset.mem_singleton] at hi
        subst hi
        simp [constOneTable]
      | ⟨1, _⟩ =>
        change s ∈ binaryLeaf.subtrees at hi
        rw [hleaf, Finset.mem_singleton] at hi
        subst hi
        simp [constOneTable]

/-- `constOneTable` has a valid co-linear basis. -/
theorem constOneTable_isBasis : constOneTable.IsBasis := by
  refine ⟨?_, ?_, ?_⟩
  · intro b _
    exact constOneTable_row_ne_zero b
  · intro b₁ hb₁ b₂ hb₂ hne
    have h₁ : b₁ = binaryLeaf := by simpa [constOneTable] using hb₁
    have h₂ : b₂ = binaryLeaf := by simpa [constOneTable] using hb₂
    exact absurd (h₁.trans h₂.symm) hne
  · intro t _ _
    refine ⟨binaryLeaf, by simp [constOneTable], 1, one_ne_zero, ?_⟩
    funext c
    simp

/-- `constOneTable` is closed. -/
theorem constOneTable_isClosed : constOneTable.IsClosed := by
  constructor
  · intro t ht
    rcases mem_extTrees_iff.mp ht with ⟨k, σ, children, rfl, hch⟩
    match k with
    | 0 =>
      cases σ
      have hc : children = Fin.elim0 := funext fun i => i.elim0
      subst hc
      change binaryLeaf ∈ constOneTable.rows
      simp [constOneTable]
    | 1 => exact σ.elim
    | 2 =>
      cases σ
      have hc0 : children 0 = binaryLeaf := by
        simpa [constOneTable] using hch 0
      have hc1 : children 1 = binaryLeaf := by
        simpa [constOneTable] using hch 1
      have hc : children = ![binaryLeaf, binaryLeaf] := by
        funext i
        match i with
        | ⟨0, _⟩ => exact hc0
        | ⟨1, _⟩ => exact hc1
      subst hc
      change binaryNode binaryLeaf binaryLeaf ∈ constOneTable.rows
      simp [constOneTable]
    | _ + 3 => exact σ.elim
  · intro t _
    right
    refine ⟨binaryLeaf, by simp [constOneTable], 1, one_ne_zero, ?_⟩
    funext c
    simp

/-- `constOneTable` is consistent (both zero-consistent and co-linear-consistent). -/
theorem constOneTable_isConsistent : constOneTable.IsConsistent := by
  constructor
  · intro t _ h0
    exact absurd h0 (constOneTable_row_ne_zero t)
  · intro t₁ _ t₂ _ α hcol c _
    have hα : α = 1 := by
      have h1 := hcol.apply ⟨RankedContext.hole, constOneTable.hole_mem_cols⟩
      simpa using h1.symm
    subst hα
    refine ⟨one_ne_zero, ?_⟩
    funext d
    simp

end PaperLib.TreeAutomata

end
