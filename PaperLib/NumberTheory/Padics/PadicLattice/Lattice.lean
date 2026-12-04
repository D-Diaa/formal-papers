/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Padics.PadicLattice.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Padics.PadicIntegers

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.Topology.Compactness.Compact

/-!
# $p$-adic Lattices, Orthogonal Bases, LVP, CVP, and Successive Maxima

Theory of finite-rank $p$-adic lattices in ultrametric normed $\mathbb{Q}_p$-vector spaces,
including $\mathbb{Z}_p$-spans, lattice bases, full-rank lattices, orthogonal lattice bases,
compactness and discreteness of nonzero norms, $\mathrm{GL}_m(\mathbb{Z}_p)$ change-of-basis
invariance, unconditional existence of norm-sorted orthogonal lattice bases, the recursive length
sequence $(\lambda_j)_{j \ge 1}$, the Longest Vector Problem (LVP) and Closest Vector Problem
(CVP), and the invariance of successive maxima.

## Main declarations

* `PaperLib.PadicLattice.latticeSpan`: the $\mathbb{Z}_p$-submodule spanned by a family of vectors,
  with `latticeSpan_def`, `subset_latticeSpan`, and `mem_latticeSpan_iff`.
* `PaperLib.PadicLattice.IsLatticeBasis`: a $\mathbb{Q}_p$-linearly independent family whose
  $\mathbb{Z}_p$-span equals `L`, with `isLatticeBasis_def`, `IsLatticeBasis.linearIndependent`,
  `IsLatticeBasis.latticeSpan_eq`, `IsLatticeBasis.span_eq_span`, and
  `IsLatticeBasis.comp_equiv`.
* `PaperLib.PadicLattice.IsPadicLattice`, `PaperLib.PadicLattice.IsFullRank`: $p$-adic lattices of
  positive rank `m` and full-rank lattices, with `isPadicLattice_def`, `IsPadicLattice.pos`,
  `IsPadicLattice.finrank_span`, `IsPadicLattice.nonempty_ne_zero`, and `isFullRank_def`.
* `PaperLib.PadicLattice.IsOrthogonalLatticeBasis`: a lattice basis forming an ultrametric
  orthogonal family over $\mathbb{Q}_p$, with `isOrthogonalLatticeBasis_def`,
  `IsOrthogonalLatticeBasis.isOrthogonalBasis_span`,
  `IsOrthogonalLatticeBasis.norm_sum_eq_sup'`, and `IsOrthogonalLatticeBasis.comp_equiv`.
* `IsLatticeBasis.isCompact`, `IsPadicLattice.isCompact`, `IsPadicLattice.isClosed`,
  `IsPadicLattice.bddAbove_norm`, `IsPadicLattice.finite_norm_inter_Ici`, and
  `IsPadicLattice.exists_max_norm_lt`: topological compactness and norm discreteness of
  $p$-adic lattices.
* `PaperLib.PadicLattice.isLatticeBasis_gl_mulVec`, `IsLatticeBasis.exists_gl_eq`:
  $\mathrm{GL}_m(\mathbb{Z}_p)$ change-of-basis invariance for lattice bases.
* `PaperLib.PadicLattice.exists_isOrthogonalLatticeBasis_antitone`: unconditional existence of a
  norm-antitone orthogonal lattice basis for every $p$-adic lattice.
* `PaperLib.PadicLattice.lambdaSeq`: recursive length sequence $(\lambda_j)$ with
  `lambdaSeq_one_eq_sup'`, `lambdaSeq_succ_eq_max`, `lambdaSeq_pos`, `lambdaSeq_strictAnti`, and
  `tendsto_lambdaSeq_zero`.
* `PaperLib.PadicLattice.IsSecondLongestVector`,
  `PaperLib.PadicLattice.exists_isSecondLongestVector`, `PaperLib.PadicLattice.IsClosestVector`,
  `PaperLib.PadicLattice.exists_isClosestVector`,
  `PaperLib.PadicLattice.isClosestVector_of_isOrthogonalBasis`: LVP and CVP definitions, existence,
  and coordinatewise solution in an orthogonal basis.
* `PaperLib.PadicLattice.norm_eq_of_isOrthogonalLatticeBasis_of_antitone`,
  `PaperLib.PadicLattice.successiveMaximum`: uniqueness of sorted orthogonal basis norms and
  well-defined successive maxima $\tilde{\lambda}_i(\mathcal{L})$.

## References

* Y. Deng, L. Luo, Y. Pan, Z. Wang, and G. Xiao, *Public-key Cryptosystems and Signature Schemes
  from $p$-adic Lattices*, $p$-Adic Numbers, Ultrametric Analysis and Applications **16** (2024),
  23–42.
* Y. Deng, L. Luo, Y. Pan, and G. Xiao, *On Some Computational Problems in Local Fields*,
  Journal of Systems Science and Complexity **35** (2022), 1191–1200.
* A. Weil, *Basic Number Theory*, 3rd edn., Springer, New York, 1974.
* F. Q. Gouvêa, *p-adic Numbers: An Introduction*, 3rd edn., Springer, Cham, 2020.
-/

public section

open Filter Function Metric Module Set Submodule Topology
open scoped Matrix NNReal

namespace PaperLib.PadicLattice

/-! ### 1. Lattice spans and lattice bases -/

section LatticeSpan

/-- The $\mathbb{Z}_p$-submodule spanned by a family `α : ι → V` in a module over $\mathbb{Z}_p$. -/
noncomputable def latticeSpan (p : ℕ) [Fact p.Prime] {ι V : Type*} [AddCommGroup V]
    [Module ℤ_[p] V] (α : ι → V) : Submodule ℤ_[p] V :=
  Submodule.span ℤ_[p] (Set.range α)

/-- Unfolding characterization of `latticeSpan`. -/
theorem latticeSpan_def (p : ℕ) [Fact p.Prime] {ι V : Type*} [AddCommGroup V]
    [Module ℤ_[p] V] (α : ι → V) :
    latticeSpan p α = Submodule.span ℤ_[p] (Set.range α) := by rfl

/-- The range of `α` is contained in `latticeSpan p α`. -/
@[simp]
theorem subset_latticeSpan (p : ℕ) [Fact p.Prime] {ι V : Type*} [AddCommGroup V]
    [Module ℤ_[p] V] (α : ι → V) :
    Set.range α ⊆ (latticeSpan p α : Set V) := Submodule.subset_span

/-- Each basis vector `α i` belongs to `latticeSpan p α`. -/
@[simp]
theorem mem_latticeSpan_self (p : ℕ) [Fact p.Prime] {ι V : Type*} [AddCommGroup V]
    [Module ℤ_[p] V] (α : ι → V) (i : ι) :
    α i ∈ latticeSpan p α := subset_latticeSpan p α ⟨i, rfl⟩

/-- Characterization of membership in `latticeSpan p α` over a finite index type using
$\mathbb{Z}_p$-coefficients coerced into $\mathbb{Q}_p$. -/
theorem mem_latticeSpan_iff (p : ℕ) [Fact p.Prime] {ι V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] [Fintype ι]
    {α : ι → V} {v : V} :
    v ∈ latticeSpan p α ↔ ∃ a : ι → ℤ_[p], ∑ i, (a i : ℚ_[p]) • α i = v := by
  rw [latticeSpan_def, Submodule.mem_span_range_iff_exists_fun]
  refine exists_congr fun a ↦ Eq.congr_left (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [← algebraMap_smul ℚ_[p] (a i) (α i), PadicInt.algebraMap_apply]

private theorem span_rat_eq_span_of_latticeSpan_eq {p : ℕ} [Fact p.Prime] {ι V : Type*}
    [AddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {α : ι → V} (h : latticeSpan p α = L) :
    Submodule.span ℚ_[p] (Set.range α) = Submodule.span ℚ_[p] (L : Set V) := by
  refine le_antisymm (Submodule.span_mono (h ▸ subset_latticeSpan p α))
    (Submodule.span_le.2 fun v hv ↦ ?_)
  rw [← h, latticeSpan_def] at hv
  refine Submodule.span_induction
    (p := fun x _ ↦ x ∈ Submodule.span ℚ_[p] (Set.range α))
    (fun x hx ↦ Submodule.subset_span hx) (Submodule.zero_mem _)
    (fun _ _ _ _ hx hy ↦ Submodule.add_mem _ hx hy) (fun c x _ hx ↦ ?_) hv
  rw [← algebraMap_smul ℚ_[p] c x, PadicInt.algebraMap_apply]
  exact Submodule.smul_mem _ _ hx

/-- A family `α : ι → V` is a **lattice basis** of a $\mathbb{Z}_p$-submodule `L` if `α` is
$\mathbb{Q}_p$-linearly independent and its $\mathbb{Z}_p$-span equals `L`. -/
def IsLatticeBasis (p : ℕ) [Fact p.Prime] {ι V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] (L : Submodule ℤ_[p] V) (α : ι → V) : Prop :=
  LinearIndependent ℚ_[p] α ∧ latticeSpan p α = L

/-- Characterization of `IsLatticeBasis` by $\mathbb{Q}_p$-linear independence and
$\mathbb{Z}_p$-span equality. -/
theorem isLatticeBasis_def {p : ℕ} [Fact p.Prime] {ι V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {α : ι → V} :
    IsLatticeBasis p L α ↔ LinearIndependent ℚ_[p] α ∧ latticeSpan p α = L := Iff.rfl

/-- A lattice basis is $\mathbb{Q}_p$-linearly independent. -/
theorem IsLatticeBasis.linearIndependent {p : ℕ} [Fact p.Prime] {ι V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {α : ι → V}
    (h : IsLatticeBasis p L α) : LinearIndependent ℚ_[p] α := h.1

/-- The $\mathbb{Z}_p$-span of a lattice basis of `L` equals `L`. -/
theorem IsLatticeBasis.latticeSpan_eq {p : ℕ} [Fact p.Prime] {ι V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {α : ι → V}
    (h : IsLatticeBasis p L α) : latticeSpan p α = L := h.2

/-- Every vector of a lattice basis of `L` belongs to `L`. -/
theorem IsLatticeBasis.mem {p : ℕ} [Fact p.Prime] {ι V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {α : ι → V}
    (h : IsLatticeBasis p L α) (i : ι) : α i ∈ L := h.2 ▸ mem_latticeSpan_self p α i

/-- Every vector of a lattice basis is nonzero. -/
theorem IsLatticeBasis.ne_zero {p : ℕ} [Fact p.Prime] {ι V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {α : ι → V}
    (h : IsLatticeBasis p L α) (i : ι) : α i ≠ 0 := h.1.ne_zero i

/-- The $\mathbb{Q}_p$-span of a lattice basis of `L` equals the $\mathbb{Q}_p$-span of `L`. -/
theorem IsLatticeBasis.span_eq_span {p : ℕ} [Fact p.Prime] {ι V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {α : ι → V} (h : IsLatticeBasis p L α) :
    Submodule.span ℚ_[p] (Set.range α) = Submodule.span ℚ_[p] (L : Set V) :=
  span_rat_eq_span_of_latticeSpan_eq h.2

/-- Reindexing a lattice basis along an equivalence yields a lattice basis. -/
theorem IsLatticeBasis.comp_equiv {p : ℕ} [Fact p.Prime] {ι κ V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {α : ι → V}
    (h : IsLatticeBasis p L α) (e : κ ≃ ι) : IsLatticeBasis p L (α ∘ e) :=
  ⟨h.1.comp e e.injective, by rw [latticeSpan_def, e.surjective.range_comp α, ← latticeSpan_def,
    h.2]⟩

/-- Reindexing along an equivalence preserves the lattice-basis property. -/
@[simp]
theorem isLatticeBasis_comp_equiv_iff {p : ℕ} [Fact p.Prime] {ι κ V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {α : ι → V} (e : κ ≃ ι) :
    IsLatticeBasis p L (α ∘ e) ↔ IsLatticeBasis p L α := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_equiv e⟩
  convert h.comp_equiv e.symm
  ext i
  simp

end LatticeSpan

/-! ### 2. $p$-adic lattices, full rank, and orthogonal lattice bases -/

section PadicLatticeDefs

/-- A $\mathbb{Z}_p$-submodule `L` of `V` is a **$p$-adic lattice** of rank `m` if `0 < m` and
`L` admits an `m`-element lattice basis `α : Fin m → V`. -/
def IsPadicLattice (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] (L : Submodule ℤ_[p] V) (m : ℕ) : Prop :=
  0 < m ∧ ∃ α : Fin m → V, IsLatticeBasis p L α

/-- Characterization of `IsPadicLattice` by positive rank and existence of a lattice basis. -/
theorem isPadicLattice_def {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {m : ℕ} :
    IsPadicLattice p L m ↔ 0 < m ∧ ∃ α : Fin m → V, IsLatticeBasis p L α := Iff.rfl

/-- The rank `m` of a $p$-adic lattice is strictly positive. -/
theorem IsPadicLattice.pos {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {m : ℕ}
    (h : IsPadicLattice p L m) : 0 < m := h.1

/-- The $\mathbb{Q}_p$-span of a $p$-adic lattice of rank `m` has dimension `m`. -/
theorem IsPadicLattice.finrank_span {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (h : IsPadicLattice p L m) :
    Module.finrank ℚ_[p] (Submodule.span ℚ_[p] (L : Set V)) = m := by
  obtain ⟨_, α, hα⟩ := h
  rw [← hα.span_eq_span, finrank_span_eq_card hα.linearIndependent, Fintype.card_fin]

/-- The $\mathbb{Q}_p$-span of a $p$-adic lattice is finite-dimensional over $\mathbb{Q}_p$. -/
theorem IsPadicLattice.finiteDimensional_span {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (h : IsPadicLattice p L m) :
    FiniteDimensional ℚ_[p] (Submodule.span ℚ_[p] (L : Set V)) := by
  obtain ⟨_, α, hα⟩ := h
  rw [← hα.span_eq_span]
  exact FiniteDimensional.span_of_finite ℚ_[p] (Set.finite_range α)

/-- Every $p$-adic lattice contains at least one nonzero vector. -/
theorem IsPadicLattice.nonempty_ne_zero {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {m : ℕ}
    (h : IsPadicLattice p L m) : ∃ v ∈ L, v ≠ 0 := by
  obtain ⟨hm, α, hα⟩ := h
  exact ⟨α ⟨0, hm⟩, hα.mem ⟨0, hm⟩, hα.ne_zero ⟨0, hm⟩⟩

/-- A $p$-adic lattice `L` of rank `m` in `V` has **full rank** if `Module.finrank ℚ_[p] V = m`. -/
def IsFullRank (p : ℕ) [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] (L : Submodule ℤ_[p] V) (m : ℕ) : Prop :=
  IsPadicLattice p L m ∧ Module.finrank ℚ_[p] V = m

/-- Characterization of `IsFullRank`. -/
theorem isFullRank_def {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {m : ℕ} :
    IsFullRank p L m ↔ IsPadicLattice p L m ∧ Module.finrank ℚ_[p] V = m := Iff.rfl

/-- A full-rank lattice is a $p$-adic lattice. -/
theorem IsFullRank.isPadicLattice {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {m : ℕ}
    (h : IsFullRank p L m) : IsPadicLattice p L m := h.1

/-- The $\mathbb{Q}_p$-span of a full-rank lattice in a finite-dimensional space is `⊤`. -/
theorem IsFullRank.span_eq_top {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    [FiniteDimensional ℚ_[p] V] {L : Submodule ℤ_[p] V} {m : ℕ}
    (h : IsFullRank p L m) : Submodule.span ℚ_[p] (L : Set V) = ⊤ :=
  Submodule.eq_top_of_finrank_eq (h.1.finrank_span.trans h.2.symm)

/-- A family `α : ι → V` is an **orthogonal lattice basis** of `L` if it is a lattice basis of
`L` and an ultrametric orthogonal family over $\mathbb{Q}_p$. -/
def IsOrthogonalLatticeBasis (p : ℕ) [Fact p.Prime] {ι V : Type*} [SeminormedAddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] (L : Submodule ℤ_[p] V) (α : ι → V) : Prop :=
  IsLatticeBasis p L α ∧ Ultrametric.IsOrthogonalFamily ℚ_[p] α

/-- Characterization of `IsOrthogonalLatticeBasis`. -/
theorem isOrthogonalLatticeBasis_def {p : ℕ} [Fact p.Prime] {ι V : Type*}
    [SeminormedAddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    {L : Submodule ℤ_[p] V} {α : ι → V} :
    IsOrthogonalLatticeBasis p L α ↔
      IsLatticeBasis p L α ∧ Ultrametric.IsOrthogonalFamily ℚ_[p] α := Iff.rfl

/-- An orthogonal lattice basis is a lattice basis. -/
theorem IsOrthogonalLatticeBasis.isLatticeBasis {p : ℕ} [Fact p.Prime] {ι V : Type*}
    [SeminormedAddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    {L : Submodule ℤ_[p] V} {α : ι → V} (h : IsOrthogonalLatticeBasis p L α) :
    IsLatticeBasis p L α := h.1

/-- An orthogonal lattice basis is an ultrametric orthogonal family over $\mathbb{Q}_p$. -/
theorem IsOrthogonalLatticeBasis.isOrthogonalFamily {p : ℕ} [Fact p.Prime] {ι V : Type*}
    [SeminormedAddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    {L : Submodule ℤ_[p] V} {α : ι → V} (h : IsOrthogonalLatticeBasis p L α) :
    Ultrametric.IsOrthogonalFamily ℚ_[p] α := h.2

/-- Viewing an orthogonal lattice basis of `L` inside `Submodule.span ℚ_[p] (L : Set V)` yields
an ultrametric orthogonal basis of that $\mathbb{Q}_p$-subspace. -/
theorem IsOrthogonalLatticeBasis.isOrthogonalBasis_span {p : ℕ} [Fact p.Prime] {ι V : Type*}
    [SeminormedAddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {α : ι → V} (h : IsOrthogonalLatticeBasis p L α) :
    Ultrametric.IsOrthogonalBasis ℚ_[p]
      (fun i ↦ (⟨α i, Submodule.subset_span (h.isLatticeBasis.mem i)⟩ :
        Submodule.span ℚ_[p] (L : Set V))) := by
  let W := Submodule.span ℚ_[p] (L : Set V)
  let β : ι → W := fun i ↦ ⟨α i, Submodule.subset_span (h.isLatticeBasis.mem i)⟩
  rw [Ultrametric.isOrthogonalBasis_def]
  refine ⟨LinearIndependent.of_comp W.subtype h.1.linearIndependent, ?_, ?_⟩
  · apply Submodule.map_injective_of_injective W.subtype_injective
    have hrange : W.subtype '' Set.range β = Set.range α := by
      ext x
      simp [β]
    rw [Submodule.map_span, hrange, Submodule.map_top, Submodule.range_subtype]
    exact h.1.span_eq_span
  · rw [Ultrametric.isOrthogonalFamily_def]
    intro s a
    have hsum : (∑ i ∈ s, a i • β i : W).1 = ∑ i ∈ s, a i • α i := by simp [β]
    have h2 := Ultrametric.isOrthogonalFamily_def.1 h.2 s a
    change (s.sup fun i ↦ ‖a i • α i‖₊) ≤ ‖(∑ i ∈ s, a i • β i : W).1‖₊
    rw [hsum]
    exact h2

/-- In an ultrametric space, the norm of a nonempty finite $\mathbb{Q}_p$-linear combination of
an orthogonal lattice basis equals the maximum of the norms of its terms. -/
theorem IsOrthogonalLatticeBasis.norm_sum_eq_sup' {p : ℕ} [Fact p.Prime] {ι V : Type*}
    [SeminormedAddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V] [IsUltrametricDist V]
    {L : Submodule ℤ_[p] V} {α : ι → V} (h : IsOrthogonalLatticeBasis p L α)
    {s : Finset ι} (hs : s.Nonempty) (a : ι → ℚ_[p]) :
    ‖∑ i ∈ s, a i • α i‖ = s.sup' hs fun i ↦ ‖a i • α i‖ :=
  h.2.norm_sum_eq_sup' hs a

/-- Reindexing an orthogonal lattice basis along an equivalence yields an orthogonal lattice
basis. -/
theorem IsOrthogonalLatticeBasis.comp_equiv {p : ℕ} [Fact p.Prime] {ι κ V : Type*}
    [SeminormedAddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    {L : Submodule ℤ_[p] V} {α : ι → V} (h : IsOrthogonalLatticeBasis p L α) (e : κ ≃ ι) :
    IsOrthogonalLatticeBasis p L (α ∘ e) :=
  ⟨h.1.comp_equiv e, h.2.comp e.injective⟩

/-- Reindexing along an equivalence preserves the orthogonal-lattice-basis property. -/
@[simp]
theorem isOrthogonalLatticeBasis_comp_equiv_iff {p : ℕ} [Fact p.Prime] {ι κ V : Type*}
    [SeminormedAddCommGroup V] [Module ℚ_[p] V] [Module ℤ_[p] V]
    {L : Submodule ℤ_[p] V} {α : ι → V} (e : κ ≃ ι) :
    IsOrthogonalLatticeBasis p L (α ∘ e) ↔ IsOrthogonalLatticeBasis p L α :=
  ⟨fun h ↦ ⟨(isLatticeBasis_comp_equiv_iff e).1 h.1, by
    simpa [Function.comp_def] using h.2.comp e.symm.injective⟩, fun h ↦ h.comp_equiv e⟩

end PadicLatticeDefs

/-! ### 3. Compactness and norm discreteness -/

section CompactnessAndDiscreteness

/-- The $\mathbb{Z}_p$-submodule spanned by a finite lattice basis is compact. -/
theorem IsLatticeBasis.isCompact {p : ℕ} [Fact p.Prime] {ι V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    [Finite ι] {L : Submodule ℤ_[p] V} {α : ι → V} (h : IsLatticeBasis p L α) :
    IsCompact (L : Set V) := by
  classical
  cases nonempty_fintype ι
  let f : (ι → ℤ_[p]) → V := fun a ↦ ∑ i, (a i : ℚ_[p]) • α i
  have hf : Continuous f := by
    suffices ∀ s : Finset ι, Continuous fun a : ι → ℤ_[p] ↦ ∑ i ∈ s, (a i : ℚ_[p]) • α i from
      this Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact ((continuous_subtype_val.comp (continuous_apply i)).smul continuous_const).add ih
  have hrange : Set.range f = (L : Set V) := by
    ext v
    simp only [Set.mem_range, SetLike.mem_coe, f]
    rw [← h.2, mem_latticeSpan_iff]
  rw [← hrange]
  simpa [Set.image_univ] using isCompact_univ.image hf

/-- Every $p$-adic lattice is compact. -/
theorem IsPadicLattice.isCompact {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (h : IsPadicLattice p L m) : IsCompact (L : Set V) := by
  obtain ⟨_, α, hα⟩ := h
  exact hα.isCompact

/-- Every $p$-adic lattice is closed. -/
theorem IsPadicLattice.isClosed {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (h : IsPadicLattice p L m) : IsClosed (L : Set V) :=
  h.isCompact.isClosed

/-- The set of norms of vectors in a $p$-adic lattice is bounded above. -/
theorem IsPadicLattice.bddAbove_norm {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (h : IsPadicLattice p L m) : BddAbove {‖v‖ | v ∈ L} :=
  (h.isCompact.image continuous_norm).bddAbove

/-- For every positive real threshold `a > 0`, the set of lattice-vector norms `≥ a` is finite. -/
theorem IsPadicLattice.finite_norm_inter_Ici {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (h : IsPadicLattice p L m) {a : ℝ} (ha : 0 < a) :
    {r : ℝ | a ≤ r ∧ ∃ v ∈ L, ‖v‖ = r}.Finite := by
  classical
  let W := Submodule.span ℚ_[p] (L : Set V)
  have hultraW : IsUltrametricDist W := IsUltrametricDist.subtype _
  have hfinW : FiniteDimensional ℚ_[p] W := h.finiteDimensional_span
  obtain ⟨e, he⟩ := Ultrametric.exists_isOrthogonalBasis (p := p) (V := W)
  let k := Module.finrank ℚ_[p] W
  have hk : 0 < k := by dsimp [k]; rw [h.finrank_span]; exact h.pos
  let huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  obtain ⟨M, hM⟩ := h.bddAbove_norm
  have hp_one : (1 : ℝ) < p := Nat.one_lt_cast.2 (Fact.out : p.Prime).one_lt
  have he_pos : ∀ i : Fin k, 0 < ‖e i‖ :=
    fun i ↦ norm_pos_iff.2 (he.linearIndependent.ne_zero i)
  choose K hK using fun i : Fin k ↦ PadicInt.exists_pow_neg_lt p (div_pos ha (he_pos i))
  choose N hN using fun i : Fin k ↦ exists_nat_gt (max (M / ‖e i‖) 1)
  let F : Fin k → Set ℝ :=
    fun i ↦ (fun z : ℤ ↦ (p : ℝ) ^ z * ‖e i‖) '' Set.Icc (-(K i : ℤ)) (N i : ℤ)
  have hF_fin : (⋃ i : Fin k, F i).Finite :=
    Set.finite_iUnion fun i ↦ (Set.finite_Icc (-(K i : ℤ)) (N i : ℤ)).image _
  refine hF_fin.subset ?_
  rintro r ⟨har, v, hvL, rfl⟩
  let w : W := ⟨v, Submodule.subset_span hvL⟩
  have hw_span : w ∈ Submodule.span ℚ_[p] (Set.range e) := he.span_eq ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ_[p]).1 hw_span
  have hnorm_w : ‖w‖ = Finset.univ.sup' huniv fun i ↦ ‖c i • e i‖ := by
    rw [← hc]
    exact he.norm_sum_eq_sup' huniv c
  obtain ⟨i, _, hi_eq⟩ := Finset.exists_mem_eq_sup' huniv (fun j ↦ ‖c j • e j‖)
  have hnorm_eq : ‖v‖ = ‖c i‖ * ‖e i‖ := by
    change ‖w‖ = ‖c i‖ * ‖e i‖
    rw [hnorm_w, hi_eq, norm_smul]
  have hci_ne : c i ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_mul] at hnorm_eq
    linarith
  have hci_val : ‖c i‖ = (p : ℝ) ^ (-(c i).valuation) :=
    Padic.norm_eq_zpow_neg_valuation hci_ne
  set z : ℤ := -(c i).valuation
  have hlow : -(K i : ℤ) ≤ z := by
    have hlt : (p : ℝ) ^ (-(K i : ℤ)) < (p : ℝ) ^ z := by
      refine (hK i).trans_le ?_
      rw [div_le_iff₀ (he_pos i), ← hci_val, ← hnorm_eq]
      exact har
    exact (zpow_lt_zpow_iff_right₀ hp_one).1 hlt |>.le
  have hhigh : z ≤ (N i : ℤ) := by
    have hle_M : ‖v‖ ≤ M := hM ⟨v, hvL, rfl⟩
    have hpz_le : (p : ℝ) ^ z ≤ max (M / ‖e i‖) 1 := by
      refine le_max_of_le_left ?_
      rw [le_div_iff₀ (he_pos i), ← hci_val, ← hnorm_eq]
      exact hle_M
    have hN_lt : (N i : ℝ) < (p : ℝ) ^ (N i : ℤ) := by
      rw [zpow_natCast]
      exact_mod_cast Nat.lt_pow_self (Fact.out : p.Prime).one_lt
    exact (zpow_lt_zpow_iff_right₀ hp_one).1 (hpz_le.trans_lt ((hN i).trans hN_lt)) |>.le
  refine Set.mem_iUnion.2 ⟨i, z, ⟨hlow, hhigh⟩, ?_⟩
  dsimp only
  rw [← hci_val, ← hnorm_eq]

/-- For every `r > 0`, a $p$-adic lattice contains a vector whose norm maximizes `‖w‖` among all
lattice vectors with `‖w‖ < r`. -/
theorem IsPadicLattice.exists_max_norm_lt {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (h : IsPadicLattice p L m) {r : ℝ} (hr : 0 < r) :
    ∃ v ∈ L, ‖v‖ < r ∧ ∀ w ∈ L, ‖w‖ < r → ‖w‖ ≤ ‖v‖ := by
  classical
  by_cases hex : ∃ w₀ ∈ L, w₀ ≠ 0 ∧ ‖w₀‖ < r
  · obtain ⟨w₀, hw₀L, hw₀_ne, hw₀_lt⟩ := hex
    have ha : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀_ne
    let S : Set ℝ := {s : ℝ | ‖w₀‖ ≤ s ∧ ∃ v ∈ L, ‖v‖ = s} ∩ Set.Iio r
    have hS_fin : S.Finite := (h.finite_norm_inter_Ici ha).inter_of_left _
    have hS_ne : S.Nonempty := ⟨‖w₀‖, ⟨le_rfl, w₀, hw₀L, rfl⟩, hw₀_lt⟩
    let s_max := hS_fin.toFinset.max' (hS_fin.toFinset_nonempty.2 hS_ne)
    have hs_mem : s_max ∈ S := hS_fin.mem_toFinset.1 (Finset.max'_mem _ _)
    obtain ⟨⟨h_ge, v, hvL, hv_eq⟩, hs_lt⟩ := hs_mem
    refine ⟨v, hvL, hv_eq.symm ▸ hs_lt, fun w hwL hw_lt ↦ ?_⟩
    rw [hv_eq]
    by_cases hwa : ‖w₀‖ ≤ ‖w‖
    · exact Finset.le_max' _ _ (hS_fin.mem_toFinset.2 ⟨⟨hwa, w, hwL, rfl⟩, hw_lt⟩)
    · exact (le_of_not_ge hwa).trans h_ge
  · push Not at hex
    refine ⟨0, L.zero_mem, by simpa using hr, fun w hwL hw_lt ↦ ?_⟩
    have hw0 : w = 0 := by
      by_contra hne
      exact (hex w hwL hne).not_gt hw_lt
    simp [hw0]

/-- Every $p$-adic lattice attains its maximum norm at some nonzero lattice vector. -/
theorem IsPadicLattice.exists_max_norm {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (h : IsPadicLattice p L m) :
    ∃ v ∈ L, v ≠ 0 ∧ ∀ w ∈ L, ‖w‖ ≤ ‖v‖ := by
  obtain ⟨M, hM⟩ := h.bddAbove_norm
  have hr : 0 < max M 0 + 1 := add_pos_of_nonneg_of_pos (le_max_right M 0) zero_lt_one
  obtain ⟨v, hvL, _, hv_max⟩ := h.exists_max_norm_lt hr
  have hmax_all : ∀ w ∈ L, ‖w‖ ≤ ‖v‖ := fun w hwL ↦
    hv_max w hwL ((hM ⟨w, hwL, rfl⟩).trans_lt ((le_max_left M 0).trans_lt (lt_add_one _)))
  obtain ⟨u, huL, hu_ne⟩ := h.nonempty_ne_zero
  have hv_ne : v ≠ 0 := by
    intro hv0
    have hle := hmax_all u huL
    rw [hv0, norm_zero] at hle
    exact hu_ne (norm_le_zero_iff.1 hle)
  exact ⟨v, hvL, hv_ne, hmax_all⟩

end CompactnessAndDiscreteness

/-! ### 4. $\mathrm{GL}_m(\mathbb{Z}_p)$ change-of-basis invariance -/

section GeneralLinearGroupAction

private theorem sum_matrix_smul {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℤ_[p]) (v : Fin m → V)
    (i : Fin m) :
    ∑ j, (A i j : ℚ_[p]) • (∑ k, (B j k : ℚ_[p]) • v k) =
      ∑ k, (((A * B) i k : ℤ_[p]) : ℚ_[p]) • v k := by
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Finset.sum_smul, Matrix.mul_apply]
  simp only [PadicInt.coe_sum, PadicInt.coe_mul]

private theorem sum_matrix_one_smul {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] {m : ℕ} (v : Fin m → V) (i : Fin m) :
    ∑ k, (((1 : Matrix (Fin m) (Fin m) ℤ_[p]) i k : ℤ_[p]) : ℚ_[p]) • v k = v i := by
  refine Eq.trans (Finset.sum_congr rfl fun k _ ↦ ?_) (by simp :
    ∑ k : Fin m, (if i = k then (1 : ℚ_[p]) else 0) • v k = v i)
  rw [Matrix.one_apply]
  split_ifs <;> simp

/-- Multiplying a lattice basis on the left by a matrix in `GL (Fin m) ℤ_[p]` yields another
lattice basis of the same lattice. -/
theorem isLatticeBasis_gl_mulVec {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} {α : Fin m → V} (hα : IsLatticeBasis p L α)
    (A : GL (Fin m) ℤ_[p]) :
    IsLatticeBasis p L (fun i ↦ ∑ j, (A i j : ℚ_[p]) • α j) := by
  let β : Fin m → V := fun i ↦ ∑ j, (A i j : ℚ_[p]) • α j
  let A_mat : Matrix (Fin m) (Fin m) ℤ_[p] := ↑A
  let B_mat : Matrix (Fin m) (Fin m) ℤ_[p] := ↑(A⁻¹ : GL (Fin m) ℤ_[p])
  have hAB : A_mat * B_mat = 1 := Units.mul_inv A
  have hBA : B_mat * A_mat = 1 := Units.inv_mul A
  refine ⟨?_, ?_⟩
  · rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hsum : ∑ j, (∑ k, c k * (A_mat k j : ℚ_[p])) • α j = 0 := by
      simp_rw [Finset.sum_smul, mul_smul]
      rw [Finset.sum_comm]
      simpa [β, Finset.smul_sum] using hc
    have hcoeff := Fintype.linearIndependent_iff.1 hα.linearIndependent _ hsum
    have hAB_Q : ∀ j i, (∑ k, (A_mat j k : ℚ_[p]) * (B_mat k i : ℚ_[p])) =
        if j = i then (1 : ℚ_[p]) else 0 := by
      intro j i
      have h1 : (A_mat * B_mat) j i = (1 : Matrix (Fin m) (Fin m) ℤ_[p]) j i := by rw [hAB]
      rw [Matrix.mul_apply, Matrix.one_apply] at h1
      have h2 := congrArg (fun x : ℤ_[p] ↦ (x : ℚ_[p])) h1
      simp only [PadicInt.coe_sum, PadicInt.coe_mul] at h2
      split_ifs with hji
      · simpa only [hji, ↓reduceIte, PadicInt.coe_one] using h2
      · simpa only [hji, ↓reduceIte, PadicInt.coe_zero] using h2
    calc
      c i = ∑ j, c j * (if j = i then (1 : ℚ_[p]) else 0) := by simp
      _ = ∑ j, c j * (∑ k, (A_mat j k : ℚ_[p]) * (B_mat k i : ℚ_[p])) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [hAB_Q j i]
      _ = ∑ k, (∑ j, c j * (A_mat j k : ℚ_[p])) * (B_mat k i : ℚ_[p]) := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ ↦
              (Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm).trans
                (Finset.sum_mul _ _ _).symm
      _ = 0 := by simp [hcoeff]
  · rw [← hα.latticeSpan_eq]
    refine le_antisymm (latticeSpan_def p β ▸ Submodule.span_le.2 (by
      rintro _ ⟨i, rfl⟩
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      have hsmul : (A_mat i j : ℚ_[p]) • α j = A_mat i j • α j := by
        rw [← algebraMap_smul ℚ_[p] (A_mat i j) (α j), PadicInt.algebraMap_apply]
      change (A_mat i j : ℚ_[p]) • α j ∈ latticeSpan p α
      rw [hsmul]
      exact Submodule.smul_mem _ _ (mem_latticeSpan_self p α j))) ?_
    rw [latticeSpan_def, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hrep : ∑ i, B_mat j i • β i = α j := by
      have h1 : ∑ i, B_mat j i • β i =
          ∑ i, (B_mat j i : ℚ_[p]) • (∑ k, (A_mat i k : ℚ_[p]) • α k) :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← algebraMap_smul ℚ_[p] (B_mat j i) (β i), PadicInt.algebraMap_apply]
      rw [h1, sum_matrix_smul B_mat A_mat α j, hBA, sum_matrix_one_smul]
    rw [← hrep]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (mem_latticeSpan_self p β i)

/-- Any two `m`-element lattice bases of the same $p$-adic lattice are related by an element of
`GL (Fin m) ℤ_[p]`. -/
theorem IsLatticeBasis.exists_gl_eq {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} {α β : Fin m → V}
    (hα : IsLatticeBasis p L α) (hβ : IsLatticeBasis p L β) :
    ∃ A : GL (Fin m) ℤ_[p], β = fun i ↦ ∑ j, (A i j : ℚ_[p]) • α j := by
  classical
  choose a ha using fun i ↦ (mem_latticeSpan_iff p).1 (hα.latticeSpan_eq ▸ hβ.mem i)
  choose b hb using fun j ↦ (mem_latticeSpan_iff p).1 (hβ.latticeSpan_eq ▸ hα.mem j)
  let A_mat : Matrix (Fin m) (Fin m) ℤ_[p] := Matrix.of a
  let B_mat : Matrix (Fin m) (Fin m) ℤ_[p] := Matrix.of b
  have hAB : A_mat * B_mat = 1 := by
    ext i k
    have hsum : ∑ l, (((A_mat * B_mat) i l : ℤ_[p]) : ℚ_[p]) • β l =
        ∑ l, (((1 : Matrix (Fin m) (Fin m) ℤ_[p]) i l : ℤ_[p]) : ℚ_[p]) • β l := by
      rw [← sum_matrix_smul A_mat B_mat β i, sum_matrix_one_smul]
      calc
        ∑ j, (A_mat i j : ℚ_[p]) • (∑ l, (B_mat j l : ℚ_[p]) • β l)
            = ∑ j, (a i j : ℚ_[p]) • α j := Finset.sum_congr rfl fun j _ ↦ by
              change (a i j : ℚ_[p]) • (∑ l, (b j l : ℚ_[p]) • β l) = _
              rw [hb j]
        _ = β i := ha i
    have hdiff : ∑ l, ((((A_mat * B_mat) i l : ℤ_[p]) : ℚ_[p]) -
        (((1 : Matrix (Fin m) (Fin m) ℤ_[p]) i l : ℤ_[p]) : ℚ_[p])) • β l = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hβ.linearIndependent _ hdiff k)
  have hBA : B_mat * A_mat = 1 := by
    ext j l
    have hsum : ∑ k, (((B_mat * A_mat) j k : ℤ_[p]) : ℚ_[p]) • α k =
        ∑ k, (((1 : Matrix (Fin m) (Fin m) ℤ_[p]) j k : ℤ_[p]) : ℚ_[p]) • α k := by
      rw [← sum_matrix_smul B_mat A_mat α j, sum_matrix_one_smul]
      calc
        ∑ i, (B_mat j i : ℚ_[p]) • (∑ k, (A_mat i k : ℚ_[p]) • α k)
            = ∑ i, (b j i : ℚ_[p]) • β i := Finset.sum_congr rfl fun i _ ↦ by
              change (b j i : ℚ_[p]) • (∑ k, (a i k : ℚ_[p]) • α k) = _
              rw [ha i]
        _ = α j := hb j
    have hdiff : ∑ k, ((((B_mat * A_mat) j k : ℤ_[p]) : ℚ_[p]) -
        (((1 : Matrix (Fin m) (Fin m) ℤ_[p]) j k : ℤ_[p]) : ℚ_[p])) • α k = 0 := by
      simp_rw [sub_smul, Finset.sum_sub_distrib, hsum, sub_self]
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hα.linearIndependent _ hdiff l)
  exact ⟨⟨A_mat, B_mat, hAB, hBA⟩, funext fun i ↦ (ha i).symm⟩

end GeneralLinearGroupAction

/-! ### 5. Existence of a norm-sorted orthogonal lattice basis -/

section OrthogonalBasisExistence

private theorem linearIndependent_of_span_eq_of_card_eq_finrank {K V ι : Type*} [Field K]
    [AddCommGroup V] [Module K V] [Fintype ι] {W : Submodule K V}
    {v : ι → V} (hspan : Submodule.span K (Set.range v) = W)
    (hcard : Fintype.card ι = Module.finrank K W) : LinearIndependent K v := by
  let vW : ι → W := fun i ↦ ⟨v i, hspan ▸ Submodule.subset_span (Set.mem_range_self i)⟩
  suffices hli : LinearIndependent K vW from hli.map' W.subtype (Submodule.ker_subtype W)
  have hspanW : Submodule.span K (Set.range vW) = ⊤ := by
    apply Submodule.map_injective_of_injective W.subtype_injective
    have hrange : W.subtype '' Set.range vW = Set.range v := by
      ext x
      simp [vW]
    rw [Submodule.map_span, hrange, Submodule.map_top, Submodule.range_subtype, hspan]
  let φ : (ι → K) →ₗ[K] W := Fintype.linearCombination K vW
  have hrange_φ : LinearMap.range φ = ⊤ := by rw [Fintype.range_linearCombination, hspanW]
  have hker_dim : Module.finrank K W + Module.finrank K (LinearMap.ker φ) = Module.finrank K W := by
    have hdim := φ.finrank_range_add_finrank_ker
    rw [hrange_φ, finrank_top, Module.finrank_fintype_fun_eq_card, hcard] at hdim
    exact hdim
  have hker_bot : LinearMap.ker φ = ⊥ :=
    Submodule.finrank_eq_zero.1 (Nat.add_left_cancel (hker_dim.trans (add_zero _).symm))
  have hinj : Function.Injective φ := LinearMap.ker_eq_bot.1 hker_bot
  exact Fintype.linearIndependent_iff.2 fun c hc ↦
    congrFun (hinj (by rw [Fintype.linearCombination_apply, hc]; exact (map_zero φ).symm))

private theorem exists_norm_one_functional {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m)
    {u₁ : V} (hu₁L : u₁ ∈ L) (hu₁_ne : u₁ ≠ 0) :
    ∃ ψ : Submodule.span ℚ_[p] (L : Set V) →ₗ[ℚ_[p]] ℚ_[p],
      ψ ⟨u₁, Submodule.subset_span hu₁L⟩ = 1 ∧
        ∀ w : Submodule.span ℚ_[p] (L : Set V), ‖ψ w‖ * ‖u₁‖ ≤ ‖w‖ := by
  let W := Submodule.span ℚ_[p] (L : Set V)
  have hultraW : IsUltrametricDist W := IsUltrametricDist.subtype _
  have hfinW : FiniteDimensional ℚ_[p] W := hL.finiteDimensional_span
  obtain ⟨e, he⟩ := Ultrametric.exists_isOrthogonalBasis (p := p) (V := W)
  let k := Module.finrank ℚ_[p] W
  have hk : 0 < k := by dsimp [k]; rw [hL.finrank_span]; exact hL.pos
  let huniv : (Finset.univ : Finset (Fin k)).Nonempty := ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  let u₁W : W := ⟨u₁, Submodule.subset_span hu₁L⟩
  let b := he.toBasis
  let c := b.repr u₁W
  have hc_sum : ∑ i, c i • e i = u₁W := by
    simpa [b, c, he.coe_toBasis] using b.sum_repr u₁W
  have hnorm_u₁ : ‖u₁W‖ = Finset.univ.sup' huniv fun i ↦ ‖c i • e i‖ := by
    rw [← hc_sum]
    exact he.norm_sum_eq_sup' huniv c
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' huniv (fun i ↦ ‖c i • e i‖)
  have hu₁W_pos : 0 < ‖u₁W‖ := norm_pos_iff.2 (by simpa [u₁W] using hu₁_ne)
  have hci₀_ne : c i₀ ≠ 0 := by
    intro h0
    rw [hnorm_u₁, hi₀, h0, zero_smul, norm_zero] at hu₁W_pos
    exact lt_irrefl 0 hu₁W_pos
  refine ⟨(c i₀)⁻¹ • b.coord i₀, ?_, fun w ↦ ?_⟩
  · change (c i₀)⁻¹ * c i₀ = 1
    exact inv_mul_cancel₀ hci₀_ne
  · let d := b.repr w
    have hd_sum : ∑ i, d i • e i = w := by
      simpa [b, d, he.coe_toBasis] using b.sum_repr w
    have hnorm_w : ‖w‖ = Finset.univ.sup' huniv fun i ↦ ‖d i • e i‖ := by
      rw [← hd_sum]
      exact he.norm_sum_eq_sup' huniv d
    have hterm_le : ‖d i₀ • e i₀‖ ≤ ‖w‖ := by
      rw [hnorm_w]
      exact Finset.le_sup' (fun i ↦ ‖d i • e i‖) (Finset.mem_univ i₀)
    have hu₁_norm : ‖u₁‖ = ‖c i₀‖ * ‖e i₀‖ := by
      change ‖u₁W‖ = ‖c i₀‖ * ‖e i₀‖
      rw [hnorm_u₁, hi₀, norm_smul]
    have hprod_eq : ‖((c i₀)⁻¹ • b.coord i₀) w‖ * ‖u₁‖ = ‖d i₀ • e i₀‖ := by
      change ‖(c i₀)⁻¹ * d i₀‖ * ‖u₁‖ = ‖d i₀ • e i₀‖
      rw [norm_mul, norm_inv, hu₁_norm, norm_smul]
      have hci₀_norm : ‖c i₀‖ ≠ 0 := norm_ne_zero_iff.2 hci₀_ne
      field_simp [hci₀_norm]
    exact hprod_eq ▸ hterm_le

private theorem exists_isOrthogonalLatticeBasis_antitone_aux {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V] :
    ∀ (k : ℕ) (L : Submodule ℤ_[p] V), IsPadicLattice p L (k + 1) →
      ∃ α : Fin (k + 1) → V, IsOrthogonalLatticeBasis p L α ∧ Antitone (fun i ↦ ‖α i‖)
  | 0, L, hL => by
    obtain ⟨_, α, hα⟩ := hL
    refine ⟨α, ⟨hα, ?_⟩, fun i j _ ↦ ?_⟩
    · rw [Ultrametric.isOrthogonalFamily_univ_iff]
      intro a
      refine Finset.sup_le fun i _ ↦ ?_
      have hi : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      subst hi
      have huniv1 : (Finset.univ : Finset (Fin 1)) = {0} := by
        ext j
        simp [Fin.ext_iff]
      rw [huniv1, Finset.sum_singleton]
    · have hi : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.isLt)
      have hj : j = 0 := Fin.ext (Nat.lt_one_iff.1 j.isLt)
      rw [hi, hj]
  | k + 1, L, hL => by
    classical
    obtain ⟨u₁, hu₁L, hu₁_ne, hu₁_max⟩ := hL.exists_max_norm
    have hu₁_pos : 0 < ‖u₁‖ := norm_pos_iff.2 hu₁_ne
    let W := Submodule.span ℚ_[p] (L : Set V)
    obtain ⟨ψ, hψ_one, hψ_le⟩ := exists_norm_one_functional hL hu₁L hu₁_ne
    let u₁W : W := ⟨u₁, Submodule.subset_span hu₁L⟩
    let K_sub : Submodule ℚ_[p] V := (LinearMap.ker ψ).map W.subtype
    let L' : Submodule ℤ_[p] V := L ⊓ K_sub.restrictScalars ℤ_[p]
    have ⟨_, α, hα⟩ := hL
    have hψ_le_one : ∀ (v : V) (hvL : v ∈ L), ‖ψ ⟨v, Submodule.subset_span hvL⟩‖ ≤ 1 := by
      intro v hvL
      have hmul := hψ_le ⟨v, Submodule.subset_span hvL⟩
      have hv_le : (‖(⟨v, Submodule.subset_span hvL⟩ : W)‖) ≤ ‖u₁‖ := hu₁_max v hvL
      exact (le_div_iff₀ hu₁_pos).2 (hmul.trans hv_le) |>.trans_eq (div_self hu₁_pos.ne')
    have hproj_mem : ∀ v (hvL : v ∈ L),
        let a : ℤ_[p] := Padic.lift (ψ ⟨v, Submodule.subset_span hvL⟩) (hψ_le_one v hvL)
        v - (a : ℚ_[p]) • u₁ ∈ L' := by
      intro v hvL a
      have hsubL : v - (a : ℚ_[p]) • u₁ ∈ L := by
        refine L.sub_mem hvL ?_
        have hsmul : (a : ℚ_[p]) • u₁ = a • u₁ := by
          rw [← algebraMap_smul ℚ_[p] a u₁, PadicInt.algebraMap_apply]
        rw [hsmul]
        exact L.smul_mem a hu₁L
      refine ⟨hsubL, ⟨v - (a : ℚ_[p]) • u₁, Submodule.subset_span hsubL⟩, ?_, rfl⟩
      have hsubW : (⟨v - (a : ℚ_[p]) • u₁, Submodule.subset_span hsubL⟩ : W) =
          ⟨v, Submodule.subset_span hvL⟩ - (a : ℚ_[p]) • u₁W := Subtype.ext rfl
      change ψ ⟨v - (a : ℚ_[p]) • u₁, Submodule.subset_span hsubL⟩ = 0
      rw [hsubW, map_sub, map_smul, hψ_one, smul_eq_mul, mul_one]
      exact sub_self _
    let c : Fin (k + 2) → ℤ_[p] :=
      fun i ↦ Padic.lift (ψ ⟨α i, Submodule.subset_span (hα.mem i)⟩) (hψ_le_one (α i) (hα.mem i))
    let β : Fin (k + 2) → V := fun i ↦ α i - (c i : ℚ_[p]) • u₁
    have hβ_mem : ∀ i, β i ∈ L' := fun i ↦ hproj_mem (α i) (hα.mem i)
    have hL'_span_β : latticeSpan p β = L' := by
      refine le_antisymm (latticeSpan_def p β ▸ Submodule.span_le.2 (by
        rintro _ ⟨i, rfl⟩; exact hβ_mem i)) ?_
      intro v ⟨hvL, hvK⟩
      obtain ⟨a, ha⟩ := (mem_latticeSpan_iff p).1 (hα.latticeSpan_eq ▸ hvL)
      obtain ⟨w, hw_ker, rfl⟩ := hvK
      have hw_eq : w = ∑ i, (a i : ℚ_[p]) • (⟨α i, Submodule.subset_span (hα.mem i)⟩ : W) :=
        Subtype.ext (by simpa using ha.symm)
      have hac_sum : ∑ i, (a i : ℚ_[p]) * (c i : ℚ_[p]) = 0 := by
        have h0 : ψ w = 0 := hw_ker
        rw [hw_eq, map_sum] at h0
        refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) h0
        change (a i : ℚ_[p]) * ψ ⟨α i, Submodule.subset_span (hα.mem i)⟩ =
          ψ ((a i : ℚ_[p]) • ⟨α i, Submodule.subset_span (hα.mem i)⟩)
        rw [map_smul, smul_eq_mul]
      have hv_eq : ∑ i, (a i : ℚ_[p]) • β i = W.subtype w := by
        calc
          ∑ i, (a i : ℚ_[p]) • β i
              = (∑ i, (a i : ℚ_[p]) • α i) -
                  (∑ i, (a i : ℚ_[p]) * (c i : ℚ_[p])) • u₁ := by
                simp_rw [β, smul_sub, Finset.sum_sub_distrib, smul_smul, Finset.sum_smul]
          _ = W.subtype w - (0 : ℚ_[p]) • u₁ := by rw [ha, hac_sum]
          _ = W.subtype w := by simp
      rw [← hv_eq]
      exact (mem_latticeSpan_iff p).2 ⟨a, rfl⟩
    obtain ⟨d, hd⟩ := (mem_latticeSpan_iff p).1 (hα.latticeSpan_eq ▸ hu₁L)
    have hdu₁W : ∑ i, (d i : ℚ_[p]) • (⟨α i, Submodule.subset_span (hα.mem i)⟩ : W) = u₁W :=
      Subtype.ext (by simpa using hd)
    have hdc_one : ∑ i : Fin (k + 2), d i * c i = 1 := by
      apply PadicInt.coe_inj.1
      have h1 : ψ (∑ i, (d i : ℚ_[p]) • (⟨α i, Submodule.subset_span (hα.mem i)⟩ : W)) = 1 :=
        hdu₁W ▸ hψ_one
      rw [map_sum] at h1
      rw [PadicInt.coe_one, ← h1]
      simp only [PadicInt.coe_sum, PadicInt.coe_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (d i : ℚ_[p]) * ψ ⟨α i, Submodule.subset_span (hα.mem i)⟩ =
        ψ ((d i : ℚ_[p]) • ⟨α i, Submodule.subset_span (hα.mem i)⟩)
      rw [map_smul, smul_eq_mul]
    have hnorm_dc : ‖∑ i : Fin (k + 2), d i * c i‖ = 1 := by rw [hdc_one, norm_one]
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty :
      (Finset.univ : Finset (Fin (k + 2))).Nonempty) (fun i ↦ ‖d i * c i‖)
    have hdi₀_unit : IsUnit (d i₀) := by
      rw [PadicInt.isUnit_iff]
      refine le_antisymm (d i₀).norm_le_one ?_
      have h1 : (1 : ℝ) ≤ ‖d i₀ * c i₀‖ := by
        rw [← hi₀, ← hnorm_dc]
        exact Finset.univ_nonempty.norm_sum_le_sup'_norm _
      rw [norm_mul] at h1
      nlinarith [(c i₀).norm_le_one, norm_nonneg (d i₀)]
    let γ : Fin (k + 1) → V := fun j ↦ β (i₀.succAbove j)
    have hL'_span_γ : latticeSpan p γ = L' := by
      rw [← hL'_span_β]
      refine le_antisymm
        (Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨i₀.succAbove j, rfl⟩)) ?_
      have hsum_dc : ∑ i : Fin (k + 2), (d i : ℚ_[p]) * (c i : ℚ_[p]) = 1 := by
        have h1 := congrArg (fun x : ℤ_[p] ↦ (x : ℚ_[p])) hdc_one
        simpa only [PadicInt.coe_sum, PadicInt.coe_mul, PadicInt.coe_one] using h1
      have hdβ_zero : ∑ i, d i • β i = 0 := by
        have hcast : ∑ i, d i • β i = ∑ i, (d i : ℚ_[p]) • β i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← algebraMap_smul ℚ_[p] (d i) (β i), PadicInt.algebraMap_apply]
        rw [hcast]
        calc
          ∑ i, (d i : ℚ_[p]) • β i
              = (∑ i, (d i : ℚ_[p]) • α i) -
                  (∑ i, (d i : ℚ_[p]) * (c i : ℚ_[p])) • u₁ := by
                simp_rw [β, smul_sub, Finset.sum_sub_distrib, smul_smul, Finset.sum_smul]
          _ = u₁ - (1 : ℚ_[p]) • u₁ := by rw [hd, hsum_dc]
          _ = 0 := by simp
      rw [Fin.sum_univ_succAbove _ i₀] at hdβ_zero
      obtain ⟨u, hu⟩ := hdi₀_unit
      have hβi₀ : β i₀ =
          ∑ j : Fin (k + 1), (-(((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * d (i₀.succAbove j)) • γ j := by
        have h1 : (u : ℤ_[p]) • β i₀ = -∑ j : Fin (k + 1), d (i₀.succAbove j) • γ j := by
          rw [hu]
          exact eq_neg_of_add_eq_zero_left hdβ_zero
        calc
          β i₀ = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • ((u : ℤ_[p]) • β i₀) := by
                rw [smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
          _ = ((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) • (-∑ j : Fin (k + 1), d (i₀.succAbove j) • γ j) := by
                rw [h1]
          _ = ∑ j : Fin (k + 1),
                (-(((u⁻¹ : ℤ_[p]ˣ) : ℤ_[p])) * d (i₀.succAbove j)) • γ j := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ ↦ ?_
                rw [smul_smul, neg_mul, neg_smul]
      rw [latticeSpan_def, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i₀
      · subst hi
        rw [hβi₀]
        exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (mem_latticeSpan_self p γ j)
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        exact mem_latticeSpan_self p γ j
    have hcons_basis : ∀ η : Fin (k + 1) → V, latticeSpan p η = L' →
        IsLatticeBasis p L (Fin.cons (α := fun _ ↦ V) u₁ η) := by
      intro η hη_span
      have hspanL : latticeSpan p (Fin.cons (α := fun _ ↦ V) u₁ η) = L := by
        refine le_antisymm (latticeSpan_def p (Fin.cons (α := fun _ ↦ V) u₁ η) ▸
          Submodule.span_le.2 (by
            rintro _ ⟨i, rfl⟩
            exact Fin.cases hu₁L (fun j ↦ (hη_span ▸ mem_latticeSpan_self p η j).1) i)) ?_
        intro v hvL
        let a₀ : ℤ_[p] := Padic.lift (ψ ⟨v, Submodule.subset_span hvL⟩) (hψ_le_one v hvL)
        let v' : V := v - (a₀ : ℚ_[p]) • u₁
        have hv'L' : v' ∈ L' := hproj_mem v hvL
        have hv'_span : v' ∈ latticeSpan p (Fin.cons (α := fun _ ↦ V) u₁ η) := by
          rw [← hη_span] at hv'L'
          exact Submodule.span_mono (by rintro _ ⟨j, rfl⟩; exact ⟨j.succ, rfl⟩) hv'L'
        have hv_eq : v = a₀ • u₁ + v' := by
          rw [← algebraMap_smul ℚ_[p] a₀ u₁, PadicInt.algebraMap_apply]
          simp [v']
        rw [hv_eq]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _
          (mem_latticeSpan_self p (Fin.cons (α := fun _ ↦ V) u₁ η) 0)) hv'_span
      exact ⟨linearIndependent_of_span_eq_of_card_eq_finrank
        (span_rat_eq_span_of_latticeSpan_eq hspanL)
        (by rw [Fintype.card_fin, hL.finrank_span]), hspanL⟩
    have hγ_li : LinearIndependent ℚ_[p] γ :=
      (hcons_basis γ hL'_span_γ).1.comp Fin.succ (Fin.succ_injective _)
    have hL' : IsPadicLattice p L' (k + 1) := ⟨Nat.succ_pos k, γ, hγ_li, hL'_span_γ⟩
    obtain ⟨δ, hδ, hδ_anti⟩ := exists_isOrthogonalLatticeBasis_antitone_aux k L' hL'
    let α' : Fin (k + 2) → V := Fin.cons u₁ δ
    have hα'_lat : IsLatticeBasis p L α' := hcons_basis δ hδ.1.latticeSpan_eq
    have hα'_orth : Ultrametric.IsOrthogonalFamily ℚ_[p] α' := by
      refine hδ.2.finCons fun z hz ↦ ?_
      have hzK : z ∈ K_sub := Submodule.span_le.2 (by
        rintro _ ⟨j, rfl⟩; exact (hδ.1.mem j).2) hz
      obtain ⟨zW, hzW_ker, rfl⟩ := hzK
      have hmul := hψ_le (u₁W - zW)
      have hψ_diff : ψ (u₁W - zW) = 1 := by
        rw [map_sub, hψ_one, LinearMap.mem_ker.1 hzW_ker, sub_zero]
      rw [hψ_diff, norm_one, one_mul] at hmul
      exact hmul
    have hα'_anti : Antitone (fun i ↦ ‖α' i‖) := by
      intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact le_rfl
        | succ j' => exact hu₁_max (δ j') (hδ.1.mem j').1
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact False.elim (Nat.not_lt_zero _ hij)
        | succ j' => exact hδ_anti (Fin.succ_le_succ_iff.1 hij)
    exact ⟨α', ⟨hα'_lat, hα'_orth⟩, hα'_anti⟩

/-- Every $p$-adic lattice admits an orthogonal lattice basis whose basis-vector norms are
antitone (`‖α 0‖ ≥ ‖α 1‖ ≥ ... ≥ ‖α (m - 1)‖`). -/
theorem exists_isOrthogonalLatticeBasis_antitone {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m) :
    ∃ α : Fin m → V, IsOrthogonalLatticeBasis p L α ∧ Antitone (fun i ↦ ‖α i‖) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.pos.ne'
  exact exists_isOrthogonalLatticeBasis_antitone_aux k L hL

end OrthogonalBasisExistence

/-! ### 6. Recursive length sequence -/

section RecursiveLengthSequence

/-- The recursive length sequence $(\lambda_j)$ of a $p$-adic lattice `L`, where `lambdaSeq p L 1`
is the maximum norm on `L` and `lambdaSeq p L (j + 1) = max {‖v‖ | v ∈ L ∧ ‖v‖ < lambdaSeq p L j}`
for `j ≥ 1` (with `lambdaSeq p L 0 = sSup {‖v‖ | v ∈ L} + 1` as sentinel above `λ_1`). -/
noncomputable def lambdaSeq (p : ℕ) [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [Module ℤ_[p] V] (L : Submodule ℤ_[p] V) : ℕ → ℝ
  | 0 => sSup {‖v‖ | v ∈ L} + 1
  | j + 1 => sSup {s : ℝ | ∃ v ∈ L, ‖v‖ < lambdaSeq p L j ∧ ‖v‖ = s}

private theorem lambdaSeq_pos_and_isGreatest {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m) :
    ∀ j : ℕ, 0 < lambdaSeq p L j ∧
      IsGreatest {s : ℝ | ∃ v ∈ L, ‖v‖ < lambdaSeq p L j ∧ ‖v‖ = s} (lambdaSeq p L (j + 1))
  | 0 => by
    obtain ⟨u₁, hu₁L, hu₁_ne, hu₁_max⟩ := hL.exists_max_norm
    have hsSup : sSup {‖v‖ | v ∈ L} = ‖u₁‖ :=
      IsGreatest.csSup_eq ⟨⟨u₁, hu₁L, rfl⟩, fun _ ⟨w, hwL, hw_eq⟩ ↦ hw_eq ▸ hu₁_max w hwL⟩
    have h0_pos : 0 < lambdaSeq p L 0 := by rw [lambdaSeq, hsSup]; positivity
    have hset_eq : {s : ℝ | ∃ v ∈ L, ‖v‖ < lambdaSeq p L 0 ∧ ‖v‖ = s} = {‖v‖ | v ∈ L} := by
      ext r
      refine ⟨fun ⟨v, hvL, _, hr⟩ ↦ ⟨v, hvL, hr⟩, fun ⟨v, hvL, hr⟩ ↦ ⟨v, hvL, ?_, hr⟩⟩
      rw [lambdaSeq, hsSup]
      exact (hu₁_max v hvL).trans_lt (lt_add_one _)
    have hgreat :
        IsGreatest {s : ℝ | ∃ v ∈ L, ‖v‖ < lambdaSeq p L 0 ∧ ‖v‖ = s} (lambdaSeq p L 1) := by
      change IsGreatest _ (sSup _)
      rw [hset_eq, hsSup]
      exact ⟨⟨u₁, hu₁L, rfl⟩, fun _ ⟨w, hwL, hw_eq⟩ ↦ hw_eq ▸ hu₁_max w hwL⟩
    exact ⟨h0_pos, hgreat⟩
  | j + 1 => by
    have ih := lambdaSeq_pos_and_isGreatest hL j
    obtain ⟨u_j, _, _, hu_j_eq⟩ := ih.2.1
    have hj1_pos : 0 < lambdaSeq p L (j + 1) := by
      by_contra hle
      push Not at hle
      have hj1_eq : lambdaSeq p L (j + 1) = 0 := le_antisymm hle (hu_j_eq ▸ norm_nonneg u_j)
      obtain ⟨u₁, hu₁L, hu₁_ne, _⟩ := hL.exists_max_norm
      obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p (div_pos ih.1 (norm_pos_iff.2 hu₁_ne))
      let w : V := ((p : ℤ_[p]) ^ k) • u₁
      have hwL : w ∈ L := L.smul_mem _ hu₁L
      have hw_norm : ‖w‖ = (p : ℝ) ^ (-(k : ℤ)) * ‖u₁‖ := by
        have hsmul : w = (algebraMap ℤ_[p] ℚ_[p] ((p : ℤ_[p]) ^ k)) • u₁ :=
          (algebraMap_smul ℚ_[p] ((p : ℤ_[p]) ^ k) u₁).symm
        rw [hsmul, PadicInt.algebraMap_apply, norm_smul, PadicInt.coe_pow,
          PadicInt.coe_natCast, Padic.norm_p_pow]
      have hw_lt : ‖w‖ < lambdaSeq p L j := by
        rw [hw_norm, ← lt_div_iff₀ (norm_pos_iff.2 hu₁_ne)]
        exact hk
      have hw_le : ‖w‖ ≤ lambdaSeq p L (j + 1) := ih.2.2 ⟨w, hwL, hw_lt, rfl⟩
      rw [hj1_eq, hw_norm] at hw_le
      have hpos : 0 < (p : ℝ) ^ (-(k : ℤ)) * ‖u₁‖ :=
        mul_pos (zpow_pos (Nat.cast_pos.2 (Fact.out : p.Prime).pos) _) (norm_pos_iff.2 hu₁_ne)
      linarith
    obtain ⟨v, hvL, hv_lt, hv_max⟩ := hL.exists_max_norm_lt hj1_pos
    have hgreat :
        IsGreatest {s : ℝ | ∃ w ∈ L, ‖w‖ < lambdaSeq p L (j + 1) ∧ ‖w‖ = s}
          (lambdaSeq p L (j + 2)) := by
      have hg : IsGreatest {s : ℝ | ∃ w ∈ L, ‖w‖ < lambdaSeq p L (j + 1) ∧ ‖w‖ = s} ‖v‖ :=
        ⟨⟨v, hvL, hv_lt, rfl⟩, fun _ ⟨w, hwL, hw_lt, hw_eq⟩ ↦ hw_eq ▸ hv_max w hwL hw_lt⟩
      change IsGreatest _ (sSup _)
      rw [hg.csSup_eq]
      exact hg
    exact ⟨hj1_pos, hgreat⟩

/-- For every `j`, `lambdaSeq p L (j + 1)` is the maximum norm among lattice vectors strictly
shorter than `lambdaSeq p L j`. -/
theorem lambdaSeq_succ_eq_max {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m) (j : ℕ) :
    IsGreatest {s : ℝ | ∃ v ∈ L, ‖v‖ < lambdaSeq p L j ∧ ‖v‖ = s} (lambdaSeq p L (j + 1)) :=
  (lambdaSeq_pos_and_isGreatest hL j).2

/-- `lambdaSeq p L 1` is the maximum norm of all vectors in `L`. -/
theorem lambdaSeq_one_eq_max {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m) :
    IsGreatest {‖v‖ | v ∈ L} (lambdaSeq p L 1) := by
  have h1 := lambdaSeq_succ_eq_max hL 0
  obtain ⟨u₁, hu₁L, _, hu₁_max⟩ := hL.exists_max_norm
  have hgreat : IsGreatest {‖v‖ | v ∈ L} ‖u₁‖ :=
    ⟨⟨u₁, hu₁L, rfl⟩, fun _ ⟨w, hwL, hw_eq⟩ ↦ hw_eq ▸ hu₁_max w hwL⟩
  have hset : {s : ℝ | ∃ v ∈ L, ‖v‖ < lambdaSeq p L 0 ∧ ‖v‖ = s} = {‖v‖ | v ∈ L} := by
    ext r
    refine ⟨fun ⟨v, hvL, _, hr⟩ ↦ ⟨v, hvL, hr⟩, fun ⟨v, hvL, hr⟩ ↦ ⟨v, hvL, ?_, hr⟩⟩
    rw [lambdaSeq, hgreat.csSup_eq]
    exact (hu₁_max v hvL).trans_lt (lt_add_one _)
  rwa [hset] at h1

/-- `lambdaSeq p L 1` equals the maximum of the norms of any lattice basis of `L`. -/
theorem lambdaSeq_one_eq_sup' {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m)
    {α : Fin m → V} (hα : IsLatticeBasis p L α) :
    lambdaSeq p L 1 =
      Finset.univ.sup' ⟨⟨0, hL.pos⟩, Finset.mem_univ _⟩ fun i ↦ ‖α i‖ := by
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hL.pos⟩, Finset.mem_univ _⟩
  set M := Finset.univ.sup' huniv fun i ↦ ‖α i‖
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' huniv fun i ↦ ‖α i‖
  have hgreat : IsGreatest {‖v‖ | v ∈ L} M := by
    refine ⟨⟨α i₀, hα.mem i₀, hi₀.symm⟩, fun _ ⟨w, hwL, hw_eq⟩ ↦ ?_⟩
    rw [← hw_eq]
    obtain ⟨a, rfl⟩ := (mem_latticeSpan_iff p).1 (hα.latticeSpan_eq ▸ hwL)
    refine (huniv.norm_sum_le_sup'_norm fun i ↦ (a i : ℚ_[p]) • α i).trans ?_
    refine Finset.sup'_le huniv _ fun i _ ↦ ?_
    rw [norm_smul, PadicInt.norm_coe]
    exact (mul_le_of_le_one_left (norm_nonneg _) (a i).norm_le_one).trans
      (Finset.le_sup' (fun j ↦ ‖α j‖) (Finset.mem_univ i))
  exact (lambdaSeq_one_eq_max hL).unique hgreat

/-- Every term of `lambdaSeq p L` is strictly positive. -/
theorem lambdaSeq_pos {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m) (j : ℕ) :
    0 < lambdaSeq p L j := (lambdaSeq_pos_and_isGreatest hL j).1

/-- The recursive length sequence `lambdaSeq p L` is strictly decreasing. -/
theorem lambdaSeq_strictAnti {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m) :
    StrictAnti (lambdaSeq p L) := by
  refine strictAnti_nat_of_succ_lt fun j ↦ ?_
  obtain ⟨v, _, hv_lt, hv_eq⟩ := (lambdaSeq_succ_eq_max hL j).1
  exact hv_eq ▸ hv_lt

/-- The recursive length sequence `lambdaSeq p L` converges to `0` as `j → ∞`. -/
theorem tendsto_lambdaSeq_zero {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m) :
    Tendsto (lambdaSeq p L) atTop (𝓝 0) := by
  classical
  rw [Metric.tendsto_atTop]
  intro ε hε
  let S : Set ℝ := {r : ℝ | ε ≤ r ∧ ∃ v ∈ L, ‖v‖ = r}
  have hS_fin : S.Finite := hL.finite_norm_inter_Ici hε
  set N := hS_fin.toFinset.card + 1
  refine ⟨N + 1, fun j hj ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (lambdaSeq_pos hL j)]
  by_contra hle
  push Not at hle
  have hmem : ∀ i : Fin (N + 1), lambdaSeq p L (i.val + 1) ∈ hS_fin.toFinset := by
    intro i
    rw [hS_fin.mem_toFinset]
    obtain ⟨v, hvL, _, hv_eq⟩ := (lambdaSeq_succ_eq_max hL i.val).1
    have hle_j : i.val + 1 ≤ j := Nat.le_trans i.isLt hj
    have hge : lambdaSeq p L j ≤ lambdaSeq p L (i.val + 1) :=
      (lambdaSeq_strictAnti hL).antitone hle_j
    exact ⟨hle.trans hge, v, hvL, hv_eq⟩
  let f : Fin (N + 1) → hS_fin.toFinset := fun i ↦ ⟨lambdaSeq p L (i.val + 1), hmem i⟩
  have hf_inj : Function.Injective f := by
    intro i₁ i₂ h_eq
    have hval : lambdaSeq p L (i₁.val + 1) = lambdaSeq p L (i₂.val + 1) := Subtype.ext_iff.1 h_eq
    exact Fin.ext (Nat.succ.inj ((lambdaSeq_strictAnti hL).injective hval))
  have hcard := Fintype.card_le_of_injective f hf_inj
  simp only [Fintype.card_fin, Fintype.card_coe, N] at hcard
  omega

end RecursiveLengthSequence

/-! ### 7. Longest Vector Problem (LVP) and Closest Vector Problem (CVP) -/

section LvpAndCvp

/-- A vector `v` solves the **Longest Vector Problem (LVP)** for `L` if `v ∈ L` and
`‖v‖ = lambdaSeq p L 2`. -/
def IsSecondLongestVector (p : ℕ) [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [Module ℤ_[p] V] (L : Submodule ℤ_[p] V) (v : V) : Prop :=
  v ∈ L ∧ ‖v‖ = lambdaSeq p L 2

/-- Characterization of `IsSecondLongestVector`. -/
theorem isSecondLongestVector_def {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {v : V} :
    IsSecondLongestVector p L v ↔ v ∈ L ∧ ‖v‖ = lambdaSeq p L 2 := Iff.rfl

/-- Every $p$-adic lattice contains a solution to the Longest Vector Problem. -/
theorem exists_isSecondLongestVector {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m) :
    ∃ v : V, IsSecondLongestVector p L v := by
  obtain ⟨v, hvL, _, hv_eq⟩ := (lambdaSeq_succ_eq_max hL 1).1
  exact ⟨v, hvL, hv_eq⟩

/-- A vector `v` solves the **Closest Vector Problem (CVP)** for target `t` and lattice `L` if
`v ∈ L` and `‖t - v‖ ≤ ‖t - w‖` for all `w ∈ L`. -/
def IsClosestVector (p : ℕ) [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [Module ℤ_[p] V] (L : Submodule ℤ_[p] V) (t v : V) : Prop :=
  v ∈ L ∧ ∀ w ∈ L, ‖t - v‖ ≤ ‖t - w‖

/-- Characterization of `IsClosestVector`. -/
theorem isClosestVector_def {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [Module ℤ_[p] V] {L : Submodule ℤ_[p] V} {t v : V} :
    IsClosestVector p L t v ↔ v ∈ L ∧ ∀ w ∈ L, ‖t - v‖ ≤ ‖t - w‖ := Iff.rfl

/-- Every target vector `t : V` has a closest lattice vector in any $p$-adic lattice `L`. -/
theorem exists_isClosestVector {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m) (t : V) :
    ∃ v : V, IsClosestVector p L t v := by
  have hcont : Continuous fun w : V ↦ ‖t - w‖ := (continuous_const.sub continuous_id).norm
  obtain ⟨v, hvL, hv_min⟩ := hL.isCompact.exists_isMinOn ⟨0, L.zero_mem⟩ hcont.continuousOn
  exact ⟨v, hvL, fun w hwL ↦ hv_min hwL⟩

/-- Solving CVP coordinatewise in an orthogonal lattice basis when the target `t` lies in the
$\mathbb{Q}_p$-span of `L`: if `t = ∑ i, c i • α i` and each `a i : ℤ_[p]` minimizes
`‖c i - (b : ℚ_[p])‖` over `b : ℤ_[p]`, then `v = ∑ i, (a i : ℚ_[p]) • α i` is a closest
lattice vector to `t`. -/
theorem isClosestVector_of_isOrthogonalBasis {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m)
    {α : Fin m → V} (hα : IsOrthogonalLatticeBasis p L α)
    (c : Fin m → ℚ_[p]) (a : Fin m → ℤ_[p])
    (ha : ∀ i (b : ℤ_[p]), ‖c i - (a i : ℚ_[p])‖ ≤ ‖c i - (b : ℚ_[p])‖) :
    IsClosestVector p L (∑ i, c i • α i) (∑ i, (a i : ℚ_[p]) • α i) := by
  have huniv : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hL.pos⟩, Finset.mem_univ _⟩
  refine ⟨hα.1.latticeSpan_eq ▸ (mem_latticeSpan_iff p).2 ⟨a, rfl⟩, fun w hwL ↦ ?_⟩
  obtain ⟨b, rfl⟩ := (mem_latticeSpan_iff p).1 (hα.1.latticeSpan_eq ▸ hwL)
  have hsub_v : (∑ i, c i • α i) - ∑ i, (a i : ℚ_[p]) • α i =
      ∑ i, (c i - (a i : ℚ_[p])) • α i := by
    simp_rw [← Finset.sum_sub_distrib, sub_smul]
  have hsub_w : (∑ i, c i • α i) - ∑ i, (b i : ℚ_[p]) • α i =
      ∑ i, (c i - (b i : ℚ_[p])) • α i := by
    simp_rw [← Finset.sum_sub_distrib, sub_smul]
  rw [hsub_v, hsub_w, hα.norm_sum_eq_sup' huniv, hα.norm_sum_eq_sup' huniv]
  refine Finset.sup'_le huniv _ fun i _ ↦ ?_
  refine le_trans ?_ (Finset.le_sup' (fun j ↦ ‖(c j - (b j : ℚ_[p])) • α j‖) (Finset.mem_univ i))
  rw [norm_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (ha i (b i)) (norm_nonneg _)

/-- Explicit coordinatewise CVP solution in an orthogonal lattice basis via $p$-adic integer
rounding `if h : ‖c i‖ ≤ 1 then Padic.lift (c i) h else 0`. -/
theorem isClosestVector_of_isOrthogonalBasis_round {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m)
    {α : Fin m → V} (hα : IsOrthogonalLatticeBasis p L α) (c : Fin m → ℚ_[p]) :
    let a : Fin m → ℤ_[p] := fun i ↦ if h : ‖c i‖ ≤ 1 then Padic.lift (c i) h else 0
    IsClosestVector p L (∑ i, c i • α i) (∑ i, (a i : ℚ_[p]) • α i) := by
  intro a
  refine isClosestVector_of_isOrthogonalBasis hL hα c a fun i b ↦ ?_
  by_cases hci : ‖c i‖ ≤ 1
  · simp [a, hci]
  · have hci_gt : 1 < ‖c i‖ := lt_of_not_ge hci
    have hb_lt : ‖-(b : ℚ_[p])‖ < ‖c i‖ := by
      rw [norm_neg, PadicInt.norm_coe]
      exact (b.norm_le_one).trans_lt hci_gt
    have ha_eq : (a i : ℚ_[p]) = 0 := by simp [a, hci]
    rw [ha_eq, sub_zero, sub_eq_add_neg,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hb_lt.ne', max_eq_left hb_lt.le]

/-- General coordinatewise CVP solution for an arbitrary target `t : V` (not necessarily in the
$\mathbb{Q}_p$-span of `L`) given a best approximation `t₀ = ∑ i, c i • α i` of `t` in
`Submodule.span ℚ_[p] (L : Set V)`. -/
theorem isClosestVector_of_isOrthogonalBasis_proj {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m)
    {α : Fin m → V} (hα : IsOrthogonalLatticeBasis p L α)
    (t : V) (c : Fin m → ℚ_[p])
    (ht₀ : ∀ z ∈ Submodule.span ℚ_[p] (L : Set V), ‖t - ∑ i, c i • α i‖ ≤ ‖t - z‖)
    (a : Fin m → ℤ_[p])
    (ha : ∀ i (b : ℤ_[p]), ‖c i - (a i : ℚ_[p])‖ ≤ ‖c i - (b : ℚ_[p])‖) :
    IsClosestVector p L t (∑ i, (a i : ℚ_[p]) • α i) := by
  set t₀ : V := ∑ i, c i • α i
  have hcv := isClosestVector_of_isOrthogonalBasis hL hα c a ha
  refine ⟨hcv.1, fun w hwL ↦ ?_⟩
  have horth : ∀ u ∈ Submodule.span ℚ_[p] (L : Set V),
      ‖(t - t₀) + u‖ = max ‖t - t₀‖ ‖u‖ := by
    intro u hu
    rcases le_or_gt ‖u‖ ‖t - t₀‖ with hle | hlt
    · rw [max_eq_left hle]
      refine le_antisymm ((IsUltrametricDist.norm_add_le_max _ _).trans (max_le le_rfl hle)) ?_
      have hsub_mem : t₀ - u ∈ Submodule.span ℚ_[p] (L : Set V) :=
        Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span (hα.1.mem i))) hu
      have hident : ‖t - (t₀ - u)‖ = ‖(t - t₀) + u‖ := congrArg norm (by abel)
      exact (ht₀ (t₀ - u) hsub_mem).trans_eq hident
    · rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]
  have hv_span : t₀ - ∑ i, (a i : ℚ_[p]) • α i ∈ Submodule.span ℚ_[p] (L : Set V) :=
    Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (hα.1.mem i)))
      (Submodule.subset_span hcv.1)
  have hw_span : t₀ - w ∈ Submodule.span ℚ_[p] (L : Set V) :=
    Submodule.sub_mem _ (Submodule.sum_mem _ fun i _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (hα.1.mem i)))
      (Submodule.subset_span hwL)
  have hv_ident : t - ∑ i, (a i : ℚ_[p]) • α i = (t - t₀) + (t₀ - ∑ i, (a i : ℚ_[p]) • α i) := by
    abel
  have hw_ident : t - w = (t - t₀) + (t₀ - w) := by abel
  rw [hv_ident, hw_ident, horth _ hv_span, horth _ hw_span]
  exact max_le_max_left _ (hcv.2 w hwL)

end LvpAndCvp

/-! ### 8. Successive maxima and invariance of sorted orthogonal basis norms -/

section SuccessiveMaxima

private theorem norm_le_of_isOrthogonalLatticeBasis_of_antitone {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} {α β : Fin m → V}
    (hα : IsOrthogonalLatticeBasis p L α) (hβ : IsOrthogonalLatticeBasis p L β)
    (hα_anti : Antitone (fun i ↦ ‖α i‖)) (hβ_anti : Antitone (fun i ↦ ‖β i‖))
    (i : Fin m) : ‖α i‖ ≤ ‖β i‖ := by
  classical
  by_contra hlt
  push Not at hlt
  choose a ha using fun j : Fin (i.val + 1) ↦
    (mem_latticeSpan_iff p).1 (hβ.1.latticeSpan_eq ▸ hα.1.mem ⟨j.val, by omega⟩)
  let u : Fin (i.val + 1) → V :=
    fun j ↦ ∑ k : Fin m, if k < i then (a j k : ℚ_[p]) • β k else 0
  let r : Fin (i.val + 1) → V :=
    fun j ↦ ∑ k : Fin m, if i ≤ k then (a j k : ℚ_[p]) • β k else 0
  have hur : ∀ j : Fin (i.val + 1), u j + r j = α ⟨j.val, by omega⟩ := by
    intro j
    rw [← Finset.sum_add_distrib, ← ha j]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rcases lt_or_ge k i with hk | hk
    · simp [hk, not_le_of_gt hk]
    · simp [hk, not_lt_of_ge hk]
  let S : Finset V := (Finset.univ.filter (fun k : Fin m ↦ k < i)).image β
  let U : Submodule ℚ_[p] V := Submodule.span ℚ_[p] (S : Set V)
  have huU : ∀ j : Fin (i.val + 1), u j ∈ U := by
    intro j
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    split_ifs with hk
    · exact Submodule.smul_mem _ _
        (Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ _,
          hk⟩)))
    · exact Submodule.zero_mem _
  have hdimU : Module.finrank ℚ_[p] U ≤ i.val := by
    refine (finrank_span_le_card (S : Set V)).trans ?_
    rw [Finset.toFinset_coe]
    refine Finset.card_image_le.trans ?_
    have hsub : Finset.univ.filter (fun k : Fin m ↦ k < i) ⊆
        (Finset.univ : Finset (Fin i.val)).image (fun k ↦ ⟨k.val, by omega⟩) := by
      intro k hk
      rw [Finset.mem_filter] at hk
      exact Finset.mem_image.2 ⟨⟨k.val, hk.2⟩, Finset.mem_univ _, Fin.ext rfl⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
  let uU : Fin (i.val + 1) → U := fun j ↦ ⟨u j, huU j⟩
  have hnot_li : ¬ LinearIndependent ℚ_[p] uU := by
    intro hli
    have hcard := hli.fintype_card_le_finrank
    rw [Fintype.card_fin] at hcard
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨c, hc_sum, j₀, hcj₀⟩ := hnot_li
  have hc_sumV : ∑ j : Fin (i.val + 1), c j • u j = 0 := by
    simpa [uU] using congrArg U.subtype hc_sum
  let huniv_sub : (Finset.univ : Finset (Fin (i.val + 1))).Nonempty := Finset.univ_nonempty
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_mem_eq_sup' huniv_sub (fun j ↦ ‖c j‖)
  have hcj_max_pos : 0 < ‖c j_max‖ :=
    (norm_pos_iff.2 hcj₀).trans_le (hj_max ▸ Finset.le_sup' (fun j ↦ ‖c j‖) (Finset.mem_univ j₀))
  have hcj_max_ne : c j_max ≠ 0 := norm_pos_iff.1 hcj_max_pos
  have hdiv_le : ∀ j : Fin (i.val + 1), ‖c j / c j_max‖ ≤ 1 := fun j ↦ by
    rw [norm_div, div_le_one hcj_max_pos, ← hj_max]
    exact Finset.le_sup' (fun k ↦ ‖c k‖) (Finset.mem_univ j)
  let d : Fin (i.val + 1) → ℤ_[p] := fun j ↦ Padic.lift (c j / c j_max) (hdiv_le j)
  have hd_max : d j_max = 1 := PadicInt.ext (by simp [d, div_self hcj_max_ne])
  have hd_u_zero : ∑ j : Fin (i.val + 1), (d j : ℚ_[p]) • u j = 0 := by
    have h1 : ∑ j : Fin (i.val + 1), (d j : ℚ_[p]) • u j =
        (c j_max)⁻¹ • ∑ j : Fin (i.val + 1), c j • u j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [PadicInt.coe_lift, smul_smul, div_eq_inv_mul]
    rw [h1, hc_sumV, smul_zero]
  let w : V := ∑ j : Fin (i.val + 1), (d j : ℚ_[p]) • α ⟨j.val, by omega⟩
  have hw_lower : ‖α i‖ ≤ ‖w‖ := by
    have hle_jmax : ‖α i‖ ≤ ‖α ⟨j_max.val, by omega⟩‖ :=
      hα_anti (Nat.le_of_lt_succ j_max.isLt)
    let ι_sub : Fin (i.val + 1) → Fin m := fun j ↦ ⟨j.val, by omega⟩
    have hinj : Function.Injective ι_sub := fun j₁ j₂ h ↦ Fin.ext (Fin.mk.inj h)
    have horth_sub := (hα.2.comp hinj).norm_sum_eq_sup' huniv_sub (fun j ↦ (d j : ℚ_[p]))
    have hterm_le : ‖(d j_max : ℚ_[p]) • (α ∘ ι_sub) j_max‖ ≤
        ‖∑ j : Fin (i.val + 1), (d j : ℚ_[p]) • (α ∘ ι_sub) j‖ :=
      horth_sub ▸ Finset.le_sup' (fun j ↦ ‖(d j : ℚ_[p]) • (α ∘ ι_sub) j‖) (Finset.mem_univ j_max)
    have hterm_eq : ‖(d j_max : ℚ_[p]) • (α ∘ ι_sub) j_max‖ = ‖α ⟨j_max.val, by omega⟩‖ := by
      simp [ι_sub, hd_max]
    exact hle_jmax.trans (hterm_eq ▸ hterm_le)
  have hw_upper : ‖w‖ ≤ ‖β i‖ := by
    have hw_eq : w = ∑ j : Fin (i.val + 1),
        ∑ k : Fin m, if i ≤ k then (d j : ℚ_[p]) • (a j k : ℚ_[p]) • β k else 0 := by
      calc
        w = ∑ j : Fin (i.val + 1), (d j : ℚ_[p]) • (u j + r j) :=
              Finset.sum_congr rfl fun j _ ↦ by rw [hur j]
        _ = (∑ j : Fin (i.val + 1), (d j : ℚ_[p]) • u j) +
              ∑ j : Fin (i.val + 1), (d j : ℚ_[p]) • r j := by
            simp_rw [smul_add, Finset.sum_add_distrib]
        _ = ∑ j : Fin (i.val + 1),
              ∑ k : Fin m, if i ≤ k then (d j : ℚ_[p]) • (a j k : ℚ_[p]) • β k else 0 := by
            rw [hd_u_zero, zero_add]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl fun k _ ↦ by split_ifs <;> simp
    rw [hw_eq]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (β i)) fun j _ ↦ ?_
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg (β i)) fun k _ ↦ ?_
    split_ifs with hik
    · rw [norm_smul, norm_smul, PadicInt.norm_coe, PadicInt.norm_coe]
      simpa using mul_le_mul (d j).norm_le_one
        (mul_le_mul (a j k).norm_le_one (hβ_anti hik) (norm_nonneg _) zero_le_one)
        (by positivity) zero_le_one
    · simp
  linarith

/-- **Uniqueness of sorted orthogonal basis norms**: if `α, β : Fin m → V` are two orthogonal
lattice bases of `L` whose norms are antitone (`‖α 0‖ ≥ ... ≥ ‖α (m - 1)‖` and
`‖β 0‖ ≥ ... ≥ ‖β (m - 1)‖`), then `‖α i‖ = ‖β i‖` for every `i : Fin m`. -/
theorem norm_eq_of_isOrthogonalLatticeBasis_of_antitone {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} {α β : Fin m → V}
    (hα : IsOrthogonalLatticeBasis p L α) (hβ : IsOrthogonalLatticeBasis p L β)
    (hα_anti : Antitone (fun i ↦ ‖α i‖)) (hβ_anti : Antitone (fun i ↦ ‖β i‖))
    (i : Fin m) : ‖α i‖ = ‖β i‖ :=
  le_antisymm
    (norm_le_of_isOrthogonalLatticeBasis_of_antitone hα hβ hα_anti hβ_anti i)
    (norm_le_of_isOrthogonalLatticeBasis_of_antitone hβ hα hβ_anti hα_anti i)

/-- The `i`-th **successive maximum** $\tilde{\lambda}_i(\mathcal{L})$ of a rank-`m` $p$-adic
lattice `L`, defined as `‖α i‖` for any norm-antitone orthogonal lattice basis `α : Fin m → V`
of `L`. -/
noncomputable def successiveMaximum (p : ℕ) [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    (L : Submodule ℤ_[p] V) {m : ℕ} (i : Fin m) : ℝ := by
  classical
  exact if h : IsPadicLattice p L m then
    ‖(exists_isOrthogonalLatticeBasis_antitone h).choose i‖
  else 0

/-- For any norm-antitone orthogonal lattice basis `α` of `L`,
`successiveMaximum p L i = ‖α i‖`. -/
theorem successiveMaximum_eq_norm {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} {α : Fin m → V}
    (hα : IsOrthogonalLatticeBasis p L α) (hanti : Antitone (fun j ↦ ‖α j‖)) (i : Fin m) :
    successiveMaximum p L i = ‖α i‖ := by
  classical
  have hL : IsPadicLattice p L m := ⟨Fin.pos i, α, hα.1⟩
  change (if h : IsPadicLattice p L m then
    ‖(exists_isOrthogonalLatticeBasis_antitone h).choose i‖ else 0) = ‖α i‖
  rw [dite_eq_left hL]
  have hspec := (exists_isOrthogonalLatticeBasis_antitone hL).choose_spec
  exact norm_eq_of_isOrthogonalLatticeBasis_of_antitone hspec.1 hα hspec.2 hanti i

/-- The successive maxima of a rank-`m` $p$-adic lattice are antitone (`i ≤ j → λ̃_j ≤ λ̃_i`). -/
theorem successiveMaximum_antitone {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m) :
    Antitone (successiveMaximum p L : Fin m → ℝ) := by
  obtain ⟨α, hα, hanti⟩ := exists_isOrthogonalLatticeBasis_antitone hL
  intro i j hij
  rw [successiveMaximum_eq_norm hα hanti i, successiveMaximum_eq_norm hα hanti j]
  exact hanti hij

/-- Every successive maximum of a $p$-adic lattice is strictly positive. -/
theorem successiveMaximum_pos {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m) (i : Fin m) :
    0 < successiveMaximum p L i := by
  obtain ⟨α, hα, hanti⟩ := exists_isOrthogonalLatticeBasis_antitone hL
  rw [successiveMaximum_eq_norm hα hanti i]
  exact norm_pos_iff.2 (hα.1.ne_zero i)

/-- The first successive maximum $\tilde{\lambda}_0(\mathcal{L})$ equals
$\lambda_1(\mathcal{L})$. -/
theorem successiveMaximum_zero_eq_lambdaSeq_one {p : ℕ} [Fact p.Prime] {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℚ_[p] V] [IsUltrametricDist V]
    [Module ℤ_[p] V] [IsScalarTower ℤ_[p] ℚ_[p] V]
    {L : Submodule ℤ_[p] V} {m : ℕ} (hL : IsPadicLattice p L m) :
    successiveMaximum p L ⟨0, hL.pos⟩ = lambdaSeq p L 1 := by
  obtain ⟨α, hα, hanti⟩ := exists_isOrthogonalLatticeBasis_antitone hL
  rw [successiveMaximum_eq_norm hα hanti ⟨0, hL.pos⟩, lambdaSeq_one_eq_sup' hL hα.1]
  refine le_antisymm (Finset.le_sup' (fun i ↦ ‖α i‖) (Finset.mem_univ ⟨0, hL.pos⟩))
    (Finset.sup'_le ⟨⟨0, hL.pos⟩, Finset.mem_univ _⟩ _
      fun i _ ↦ hanti (Fin.mk_le_of_le_val (Nat.zero_le _)))

end SuccessiveMaxima

/-! ### 9. Non-vacuity and strict-antitone witnesses -/

section Witnesses

/-- **Positive non-vacuity witness**: for every prime `p` and `m > 0`, the standard lattice
$\mathbb{Z}_p^m \subseteq \mathbb{Q}_p^m$ is a full-rank $p$-adic lattice with orthogonal basis
given by the standard unit vectors, all successive maxima equal to `1`, and
`lambdaSeq p L 1 = 1`. -/
private theorem exists_padicLattice_witness (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    let _ : IsUltrametricDist (Fin m → ℚ_[p]) :=
      IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦
        (pi_norm_le_iff_of_nonneg (le_max_of_le_left (norm_nonneg x))).2 fun i ↦
          (IsUltrametricDist.norm_add_le_max (x i) (y i)).trans
            (max_le_max (norm_le_pi_norm x i) (norm_le_pi_norm y i))
    let α : Fin m → Fin m → ℚ_[p] := fun i ↦ Pi.single i (1 : ℚ_[p])
    let L : Submodule ℤ_[p] (Fin m → ℚ_[p]) := latticeSpan p α
    IsFullRank p L m ∧ IsOrthogonalLatticeBasis p L α ∧
      (∀ i : Fin m, successiveMaximum p L i = 1) ∧ lambdaSeq p L 1 = 1 := by
  classical
  intro instUltra α L
  have hli : LinearIndependent ℚ_[p] α := Pi.linearIndependent_single_one (Fin m) ℚ_[p]
  have horth : Ultrametric.IsOrthogonalFamily ℚ_[p] α := by
    rw [Ultrametric.isOrthogonalFamily_univ_iff]
    intro a
    refine Finset.sup_le fun i _ ↦ ?_
    let s : Fin m → ℚ_[p] := ∑ j : Fin m, a j • α j
    have hsingle : s i = a i := by simp [s, α, Finset.sum_apply, Pi.single_apply]
    have hnorm_i : ‖a i • α i‖ = ‖a i‖ := by rw [norm_smul, Pi.norm_single, norm_one, mul_one]
    exact NNReal.coe_le_coe.1 (hnorm_i.le.trans (hsingle ▸ norm_le_pi_norm s i))
  have hlat : IsOrthogonalLatticeBasis p L α := ⟨⟨hli, rfl⟩, horth⟩
  have hL : IsPadicLattice p L m := ⟨hm, α, hlat.1⟩
  have hnorm : ∀ i : Fin m, ‖α i‖ = 1 := fun i ↦ by dsimp [α]; rw [Pi.norm_single, norm_one]
  have hanti : Antitone (fun i ↦ ‖α i‖) := fun i j _ ↦ by dsimp; rw [hnorm i, hnorm j]
  refine ⟨⟨hL, by simp⟩, hlat, fun i ↦ ?_, ?_⟩
  · rw [successiveMaximum_eq_norm hlat hanti i, hnorm i]
  · rw [← successiveMaximum_zero_eq_lambdaSeq_one hL,
      successiveMaximum_eq_norm hlat hanti ⟨0, hm⟩, hnorm ⟨0, hm⟩]

end Witnesses

end PaperLib.PadicLattice
