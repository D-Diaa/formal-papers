/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.SparsityNorm
public import PaperLib.Combinatorics.MatchingEnumeration.Bregman

/-!
# Matrix Node-Level Support, Degree-Separated Identifiability, and Support-Complement Masking

For a square matrix $B \in M_{V \times V}(R)$ on a finite vertex set $V$, a subset $I \subseteq V$
is a *node-level support* (`Matrix.IsNodeSupport`) if every vertex $i \in I$ belongs to at least one
nonzero row entry of $B$ and $B_{ij} = 0$ whenever $i \notin I$ and $j \notin I$
(`Matrix.CoversOffZero`). Unlike row-support (`Matrix.nonzeroRowFinset`), minimal node-level
supports (`Matrix.IsMinNodeSupport`) correspond to minimum vertex covers of the off-zero entry
pattern of $B$ and need not be unique in general. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Existence and characterization of minimal node-level supports**:
   `Matrix.isNodeSupport_nonzeroRowFinset`, `Matrix.exists_isMinNodeSupport`,
   `Matrix.minNodeSupportCard`, equivalence with Euclidean row/column positivity on symmetric real
   matrices (`Matrix.IsSymm.isNodeSupport_iff_rowL2Norm_pos`), and for symmetric matrices equality
   between minimum node-support cardinality and minimum off-zero vertex-cover cardinality
   (`Matrix.IsSymm.isMinNodeSupport_iff_coversOffZero`).
2. **Degree-separated pigeonhole identifiability**:
   `Matrix.eq_of_coversOffZero_of_card_le_of_rowSupportCard_ge` shows that if $|I| = m$ and every
   $i \in I$ has at least $m + 1$ nonzero entries in row $i$ (`m + 1 ≤ B.rowSupportCard i`), then
   every off-zero cover $S$ of cardinality $|S| \le m$ equals $I$. Consequently, under
   `(∃ S, S.card ≤ m ∧ B.CoversOffZero S)`, $I$ is the **unique** minimal node-level support of $B$
   (`Matrix.existsUnique_isMinNodeSupport_of_rowSupportCard_ge`).
3. **Sharpness counterexamples**:
   `Matrix.offDiagSwapFinTwo` witnesses non-uniqueness of minimal node-level supports without the
   row-degree condition, and `Matrix.hollowOnesFinThree` witnesses necessity of the ambient
   node-sparsity bound `∃ S, S.card ≤ m ∧ B.CoversOffZero S`.
4. **Support-complement masking operator**:
   `Matrix.maskOutside I A` zeros out rows and columns in $I$, factors as $D_{I^c} A D_{I^c}$
   (`Matrix.maskOutside_eq_diagonal_mul_diagonal`), satisfies `(A.maskOutside I).rank ≤ A.rank`
   (`Matrix.rank_maskOutside_le`), and annihilates summands supported on subsets $J \subseteq I$
   (`Matrix.maskOutside_eq_zero_of_coversOffZero`,
   `Matrix.maskOutside_add_middle_of_coversOffZero`).

## Main definitions

* `Matrix.CoversOffZero`, `Matrix.IsNodeSupport`, `Matrix.IsMinNodeSupport`,
  `Matrix.minNodeSupportCard`: off-zero vertex covers, active-row node-level supports, and
  minimum node-support cardinality.
* `Matrix.offDiagSwapFinTwo`, `Matrix.hollowOnesFinThree`: canonical `2 × 2` and `3 × 3` symmetric
  hollow separation witnesses.
* `Matrix.maskOutside`: support-complement matrix masking operator restricting entries to
  `Iᶜ × Iᶜ`.

## Main results

* `Matrix.isNodeSupport_nonzeroRowFinset`, `Matrix.exists_isMinNodeSupport`,
  `Matrix.IsSymm.isNodeSupport_iff_rowL2Norm_pos`,
  `Matrix.IsSymm.isMinNodeSupport_iff_coversOffZero`: existence, symmetric Euclidean row/column
  characterization, and vertex-cover equivalence for minimal node-level supports.
* `Matrix.eq_of_coversOffZero_of_card_le_of_rowSupportCard_ge`,
  `Matrix.coversOffZero_iff_exists_card_le_of_rowSupportCard_ge`,
  `Matrix.isMinNodeSupport_unique_of_coversOffZero_of_rowSupportCard_ge`,
  `Matrix.existsUnique_isMinNodeSupport_of_rowSupportCard_ge`: degree-separated pigeonhole
  identifiability and uniqueness of minimal node-level supports.
* `Matrix.offDiagSwapFinTwo_nonunique_minNodeSupport`,
  `Matrix.hollowOnesFinThree_not_coversOffZero_singleton`: sharpness counterexamples.
* `Matrix.maskOutside_eq_diagonal_mul_diagonal`, `Matrix.rank_maskOutside_le`,
  `Matrix.maskOutside_eq_zero_of_coversOffZero`, `Matrix.maskOutside_add_middle_of_coversOffZero`:
  congruence factorization, rank monotonicity, and perturbation cancellation for `maskOutside`.

## References

* V. Chandrasekaran, S. Sanghavi, P. A. Parrilo, and A. S. Willsky, *Rank-Sparsity Incoherence
  for Matrix Decomposition*, SIAM J. Optim. **21** (2011), no. 2, 572–596,
  doi:10.1137/090761793.
* R. Diestel, *Graph Theory*, 5th ed., Graduate Texts in Mathematics **173**, Springer, Berlin,
  2017, doi:10.1007/978-3-662-53622-3, ISBN 978-3-662-53621-6.
* R. A. Horn and C. R. Johnson, *Matrix Analysis*, 2nd ed., Cambridge University Press, 2013,
  doi:10.1017/cbo9781139020411, ISBN 978-0-521-83940-2.

## Tags

matrix support, vertex cover, node-level sparsity, identifiability, masking operator, matrix rank
-/

public section

noncomputable section

open scoped Matrix

namespace Matrix

/-! ### 1. Off-Zero Vertex Covers and Node-Level Support Sets -/

section NodeSupportDefs

variable {V R : Type*}

/-- A subset `I : Finset V` covers all nonzero entries of `B : Matrix V V R` if `B i j = 0`
whenever `i ∉ I` and `j ∉ I` (equivalently, every nonzero entry `(i, j)` has `i ∈ I ∨ j ∈ I`). -/
def CoversOffZero [Zero R] (B : Matrix V V R) (I : Finset V) : Prop :=
  ∀ i ∉ I, ∀ j ∉ I, B i j = 0

/-- Definitional expansion of `Matrix.CoversOffZero`. -/
theorem coversOffZero_def [Zero R] (B : Matrix V V R) (I : Finset V) :
    B.CoversOffZero I ↔ ∀ i ∉ I, ∀ j ∉ I, B i j = 0 := by
  exact Iff.rfl

/-- Contrapositive characterization: `B.CoversOffZero I` holds iff every nonzero entry `(i, j)` of
`B` touches `I` in at least one coordinate. -/
theorem coversOffZero_iff_mem_or_mem [Zero R] (B : Matrix V V R) (I : Finset V) :
    B.CoversOffZero I ↔ ∀ i j : V, B i j ≠ 0 → i ∈ I ∨ j ∈ I := by
  constructor
  · intro h i j hne
    by_contra hnot
    push Not at hnot
    exact hne (h i hnot.1 j hnot.2)
  · intro h i hi j hj
    by_contra hne
    rcases h i j hne with hi' | hj'
    · exact hi hi'
    · exact hj hj'

/-- Monotonicity of `Matrix.CoversOffZero` under superset enlargement. -/
theorem CoversOffZero.mono [Zero R] {B : Matrix V V R} {I J : Finset V}
    (hI : B.CoversOffZero I) (hIJ : I ⊆ J) : B.CoversOffZero J :=
  fun i hi j hj ↦ hI i (fun h ↦ hi (hIJ h)) j (fun h ↦ hj (hIJ h))

/-- A subset `I : Finset V` is a *node-level support* of `B : Matrix V V R` if every vertex in `I`
has at least one nonzero entry in its row and `B` vanishes on `Iᶜ × Iᶜ`. -/
def IsNodeSupport [Zero R] (B : Matrix V V R) (I : Finset V) : Prop :=
  (∀ i ∈ I, ∃ j : V, B i j ≠ 0) ∧ B.CoversOffZero I

/-- Definitional expansion of `Matrix.IsNodeSupport`. -/
theorem isNodeSupport_def [Zero R] (B : Matrix V V R) (I : Finset V) :
    B.IsNodeSupport I ↔ (∀ i ∈ I, ∃ j : V, B i j ≠ 0) ∧ B.CoversOffZero I := by
  exact Iff.rfl

/-- `B.nonzeroRowFinset` is always a valid node-level support of `B`. -/
theorem isNodeSupport_nonzeroRowFinset [Fintype V] [Zero R] (B : Matrix V V R) :
    B.IsNodeSupport B.nonzeroRowFinset := by
  refine ⟨fun i hi ↦ (B.mem_nonzeroRowFinset_iff i).mp hi, fun i hi j _hj ↦ ?_⟩
  by_contra hne
  exact hi ((B.mem_nonzeroRowFinset_iff i).mpr ⟨j, hne⟩)

/-- Every node-level support of `B` is contained in `B.nonzeroRowFinset`. -/
theorem IsNodeSupport.subset_nonzeroRowFinset [Fintype V] [Zero R] {B : Matrix V V R}
    {I : Finset V} (hI : B.IsNodeSupport I) : I ⊆ B.nonzeroRowFinset :=
  fun i hi ↦ (B.mem_nonzeroRowFinset_iff i).mpr (hI.1 i hi)

/-- Over `ℝ`, for a symmetric matrix `B`, `B.IsNodeSupport I` is equivalent to positive row/column
Euclidean norm on `I` (`B.rowL2Norm i = B.colL2Norm i ∧ 0 < B.rowL2Norm i`) together with
vanishing on `Iᶜ × Iᶜ`. -/
theorem IsSymm.isNodeSupport_iff_rowL2Norm_pos [Fintype V] {B : Matrix V V ℝ}
    (hB : B.IsSymm) (I : Finset V) :
    B.IsNodeSupport I ↔
      (∀ i ∈ I, B.rowL2Norm i = B.colL2Norm i ∧ 0 < B.rowL2Norm i) ∧ B.CoversOffZero I := by
  have hcol_eq : ∀ i : V, B.colL2Norm i = B.rowL2Norm i := fun i ↦ by
    rw [colL2Norm_def, hB.eq]
  refine and_congr ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩ Iff.rfl
  · refine ⟨(hcol_eq i).symm, ?_⟩
    obtain ⟨j, hne⟩ := h i hi
    exact lt_of_lt_of_le (abs_pos.mpr hne) (B.abs_entry_le_rowL2Norm i j)
  · have hpos := (h i hi).2
    by_contra hall
    push Not at hall
    rw [(B.rowL2Norm_eq_zero_iff i).mpr (funext hall)] at hpos
    exact lt_irrefl 0 hpos

/-- A subset `I : Finset V` is a *minimal* (minimum-cardinality) node-level support of `B` if it
satisfies `B.IsNodeSupport I` and minimizes `I.card` over all node-level supports of `B`. -/
def IsMinNodeSupport [Zero R] (B : Matrix V V R) (I : Finset V) : Prop :=
  B.IsNodeSupport I ∧ ∀ J : Finset V, B.IsNodeSupport J → I.card ≤ J.card

/-- Definitional expansion of `Matrix.IsMinNodeSupport`. -/
theorem isMinNodeSupport_def [Zero R] (B : Matrix V V R) (I : Finset V) :
    B.IsMinNodeSupport I ↔
      B.IsNodeSupport I ∧ ∀ J : Finset V, B.IsNodeSupport J → I.card ≤ J.card := by
  exact Iff.rfl

/-- Minimum cardinality among all node-level supports of `B : Matrix V V R`. -/
def minNodeSupportCard [Zero R] (B : Matrix V V R) : ℕ :=
  sInf {k : ℕ | ∃ I : Finset V, B.IsNodeSupport I ∧ I.card = k}

/-- Definitional expansion of `Matrix.minNodeSupportCard`. -/
theorem minNodeSupportCard_def [Zero R] (B : Matrix V V R) :
    B.minNodeSupportCard = sInf {k : ℕ | ∃ I : Finset V, B.IsNodeSupport I ∧ I.card = k} := by
  rfl

/-- Every finite square matrix `B` admits at least one minimum-cardinality node-level support
attaining `B.minNodeSupportCard`. -/
theorem exists_isMinNodeSupport [Finite V] [Zero R] (B : Matrix V V R) :
    ∃ I : Finset V, B.IsMinNodeSupport I ∧ I.card = B.minNodeSupportCard := by
  cases nonempty_fintype V
  have hne : ({k : ℕ | ∃ I : Finset V, B.IsNodeSupport I ∧ I.card = k}).Nonempty :=
    ⟨B.nonzeroRowFinset.card, B.nonzeroRowFinset, B.isNodeSupport_nonzeroRowFinset, rfl⟩
  obtain ⟨I, hI, hcard⟩ := Nat.sInf_mem hne
  refine ⟨I, ⟨hI, fun J hJ ↦ ?_⟩, hcard⟩
  rw [hcard]
  exact Nat.sInf_le ⟨J, hJ, rfl⟩

/-- Any minimum-cardinality node-level support of `B` has cardinality `B.minNodeSupportCard`. -/
theorem IsMinNodeSupport.card_eq_minNodeSupportCard [Finite V] [Zero R] {B : Matrix V V R}
    {I : Finset V} (hI : B.IsMinNodeSupport I) : I.card = B.minNodeSupportCard := by
  obtain ⟨J, hJ, hJcard⟩ := B.exists_isMinNodeSupport
  exact le_antisymm (hJcard ▸ hI.2 J hJ.1) (hJcard ▸ hJ.2 I hI.1)

/-- `B.minNodeSupportCard ≤ J.card` for every node-level support `J` of `B`. -/
theorem minNodeSupportCard_le_of_isNodeSupport [Finite V] [Zero R] {B : Matrix V V R}
    {J : Finset V} (hJ : B.IsNodeSupport J) : B.minNodeSupportCard ≤ J.card := by
  obtain ⟨I, hI, hIcard⟩ := B.exists_isMinNodeSupport
  exact hIcard ▸ hI.2 J hJ

/-- For a symmetric matrix `B`, pruning isolated rows from any off-zero cover `S` yields a valid
node-level support of cardinality at most `S.card`. -/
theorem IsSymm.exists_isNodeSupport_subset_of_coversOffZero [Finite V] [Zero R]
    {B : Matrix V V R} (hB : B.IsSymm) {S : Finset V} (hS : B.CoversOffZero S) :
    ∃ I : Finset V, I ⊆ S ∧ B.IsNodeSupport I ∧ I.card ≤ S.card := by
  classical
  cases nonempty_fintype V
  refine ⟨S ∩ B.nonzeroRowFinset, Finset.inter_subset_left, ⟨?_, ?_⟩,
    Finset.card_le_card Finset.inter_subset_left⟩
  · intro i hi
    exact (B.mem_nonzeroRowFinset_iff i).mp (Finset.mem_inter.mp hi).2
  · intro i hi j hj
    by_cases hi_nz : i ∈ B.nonzeroRowFinset
    · by_cases hj_nz : j ∈ B.nonzeroRowFinset
      · have hiS : i ∉ S := fun h ↦ hi (Finset.mem_inter.mpr ⟨h, hi_nz⟩)
        have hjS : j ∉ S := fun h ↦ hj (Finset.mem_inter.mpr ⟨h, hj_nz⟩)
        exact hS i hiS j hjS
      · by_contra hne
        have hji : B j i ≠ 0 := by rwa [hB.apply i j]
        exact hj_nz ((B.mem_nonzeroRowFinset_iff j).mpr ⟨i, hji⟩)
    · by_contra hne
      exact hi_nz ((B.mem_nonzeroRowFinset_iff i).mpr ⟨j, hne⟩)

/-- For a symmetric matrix `B`, `I` is a minimum-cardinality node-level support if and only if `I`
is a minimum-cardinality off-zero cover (`B.CoversOffZero`). -/
theorem IsSymm.isMinNodeSupport_iff_coversOffZero [Finite V] [Zero R] {B : Matrix V V R}
    (hB : B.IsSymm) (I : Finset V) :
    B.IsMinNodeSupport I ↔
      B.CoversOffZero I ∧ ∀ S : Finset V, B.CoversOffZero S → I.card ≤ S.card := by
  classical
  constructor
  · rintro ⟨⟨_hact, hcov⟩, hmin⟩
    refine ⟨hcov, fun S hS ↦ ?_⟩
    obtain ⟨J, _hJS, hJ, hJcard⟩ := hB.exists_isNodeSupport_subset_of_coversOffZero hS
    exact (hmin J hJ).trans hJcard
  · rintro ⟨hcov, hmin⟩
    refine ⟨⟨fun i hi ↦ ?_, hcov⟩, fun J hJ ↦ hmin J hJ.2⟩
    by_contra hall
    push Not at hall
    have hcov_erase : B.CoversOffZero (I.erase i) := by
      intro x hx y hy
      by_cases hxi : x = i
      · subst hxi; exact hall y
      · by_cases hyi : y = i
        · subst hyi; rw [hB.apply y x]; exact hall x
        · exact hcov x (fun h ↦ hx (Finset.mem_erase.mpr ⟨hxi, h⟩))
            y (fun h ↦ hy (Finset.mem_erase.mpr ⟨hyi, h⟩))
    exact not_lt_of_ge (hmin (I.erase i) hcov_erase) (Finset.card_erase_lt_of_mem hi)

end NodeSupportDefs

/-! ### 2. Degree-Separated Pigeonhole Identifiability -/

section Identifiability

variable {V R : Type*} [Fintype V] [Zero R]

/-- **Pigeonhole Cover Inclusion**: If `I` has cardinality `m` and every `i ∈ I` has at least
`m + 1` nonzero entries in row `i` of `B`, then every off-zero cover `S` of `B` with `S.card ≤ m`
must satisfy `S = I`. -/
theorem eq_of_coversOffZero_of_card_le_of_rowSupportCard_ge {B : Matrix V V R} {I S : Finset V}
    {m : ℕ} (hIcard : I.card = m) (hdeg : ∀ i ∈ I, m + 1 ≤ B.rowSupportCard i)
    (hS : B.CoversOffZero S) (hScard : S.card ≤ m) :
    S = I := by
  classical
  have hsub : I ⊆ S := by
    intro i hi
    by_contra hiS
    have hrow_sub : (Finset.univ.filter fun j : V ↦ B i j ≠ 0) ⊆ S := by
      intro j hj
      have hne : B i j ≠ 0 := (Finset.mem_filter.mp hj).2
      rcases (B.coversOffZero_iff_mem_or_mem S).mp hS i j hne with h | h
      · exact absurd h hiS
      · exact h
    have hcard_ge : m + 1 ≤ S.card :=
      calc
        m + 1 ≤ B.rowSupportCard i := hdeg i hi
        _ = (Finset.univ.filter fun j : V ↦ B i j ≠ 0).card := B.rowSupportCard_eq_card_filter i
        _ ≤ S.card := Finset.card_le_card hrow_sub
    omega
  exact (Finset.eq_of_subset_of_card_le hsub (hScard.trans_eq hIcard.symm)).symm

/-- Under the row-degree condition `∀ i ∈ I, m + 1 ≤ B.rowSupportCard i` with `I.card = m`, the
ambient node-sparsity condition `∃ S, S.card ≤ m ∧ B.CoversOffZero S` is equivalent to `I` itself
satisfying `B.CoversOffZero I`. -/
theorem coversOffZero_iff_exists_card_le_of_rowSupportCard_ge {B : Matrix V V R} {I : Finset V}
    {m : ℕ} (hIcard : I.card = m) (hdeg : ∀ i ∈ I, m + 1 ≤ B.rowSupportCard i) :
    B.CoversOffZero I ↔ ∃ S : Finset V, S.card ≤ m ∧ B.CoversOffZero S := by
  constructor
  · exact fun hI ↦ ⟨I, hIcard.le, hI⟩
  · rintro ⟨S, hScard, hS⟩
    exact eq_of_coversOffZero_of_card_le_of_rowSupportCard_ge hIcard hdeg hS hScard ▸ hS

/-- **Unique Minimal Node-Support Theorem (Cover Form)**: If `B.CoversOffZero I`, `I.card = m`, and
every `i ∈ I` has `m + 1 ≤ B.rowSupportCard i`, then `I` is the **unique** minimal node-level
support of `B`, and `B.minNodeSupportCard = m`. -/
theorem isMinNodeSupport_unique_of_coversOffZero_of_rowSupportCard_ge {B : Matrix V V R}
    {I : Finset V} {m : ℕ} (hcov : B.CoversOffZero I) (hIcard : I.card = m)
    (hdeg : ∀ i ∈ I, m + 1 ≤ B.rowSupportCard i) :
    B.IsMinNodeSupport I ∧ B.minNodeSupportCard = m ∧
      ∀ J : Finset V, B.IsMinNodeSupport J ↔ J = I := by
  classical
  have hI_node : B.IsNodeSupport I := by
    refine ⟨fun i hi ↦ ?_, hcov⟩
    have hpos : 0 < (Finset.univ.filter fun j : V ↦ B i j ≠ 0).card := by
      rw [← B.rowSupportCard_eq_card_filter i]
      exact lt_of_lt_of_le (Nat.succ_pos m) (hdeg i hi)
    obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
    exact ⟨j, (Finset.mem_filter.mp hj).2⟩
  have hI_min : B.IsMinNodeSupport I := by
    refine ⟨hI_node, fun J hJ ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hJI := eq_of_coversOffZero_of_card_le_of_rowSupportCard_ge hIcard hdeg hJ.2
      (le_of_lt (lt_of_lt_of_eq hlt hIcard))
    subst hJI
    exact lt_irrefl _ hlt
  refine ⟨hI_min, hI_min.card_eq_minNodeSupportCard.symm.trans hIcard, fun J ↦ ?_⟩
  constructor
  · intro hJ
    exact eq_of_coversOffZero_of_card_le_of_rowSupportCard_ge hIcard hdeg hJ.1.2
      ((hJ.2 I hI_node).trans_eq hIcard)
  · rintro rfl
    exact hI_min

/-- **Unique Minimal Node-Support Theorem (Ambient Sparsity Form)**: If `B` admits some off-zero
cover of cardinality at most `m`, and `I` has cardinality `m` with `m + 1 ≤ B.rowSupportCard i` for
every `i ∈ I`, then `I` is the unique minimal node-level support of `B`. -/
theorem existsUnique_isMinNodeSupport_of_rowSupportCard_ge {B : Matrix V V R} {I : Finset V}
    {m : ℕ} (hsparse : ∃ S : Finset V, S.card ≤ m ∧ B.CoversOffZero S)
    (hIcard : I.card = m) (hdeg : ∀ i ∈ I, m + 1 ≤ B.rowSupportCard i) :
    B.IsMinNodeSupport I ∧ B.minNodeSupportCard = m ∧
      (∀ J : Finset V, B.IsMinNodeSupport J ↔ J = I) := by
  have hcov : B.CoversOffZero I :=
    (coversOffZero_iff_exists_card_le_of_rowSupportCard_ge hIcard hdeg).mpr hsparse
  exact isMinNodeSupport_unique_of_coversOffZero_of_rowSupportCard_ge hcov hIcard hdeg

end Identifiability

/-! ### 3. Sharpness Counterexamples -/

section Counterexamples

/-- The $2 \times 2$ symmetric off-diagonal swap matrix with `0` on the diagonal and `1` off the
diagonal, witnessing non-uniqueness of minimal node-level supports without degree separation. -/
def offDiagSwapFinTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Entrywise evaluation of `Matrix.offDiagSwapFinTwo`. -/
@[simp, grind =] theorem offDiagSwapFinTwo_apply (i j : Fin 2) :
    offDiagSwapFinTwo i j = if i = j then 0 else 1 := by
  rfl

private lemma isMinNodeSupport_singleton_offDiagSwapFinTwo (a b : Fin 2) (hab : a ≠ b) :
    offDiagSwapFinTwo.IsMinNodeSupport {a} := by
  have hnot_empty : ¬ offDiagSwapFinTwo.IsNodeSupport ∅ := by
    rintro ⟨_, hcov⟩
    have h01 := hcov 0 (Finset.notMem_empty 0) 1 (Finset.notMem_empty 1)
    norm_num [offDiagSwapFinTwo_apply] at h01
  have ha_node : offDiagSwapFinTwo.IsNodeSupport {a} := by
    refine ⟨fun i hi ↦ ?_, fun i hi j hj ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hi]
      exact ⟨b, by simp [offDiagSwapFinTwo_apply, hab]⟩
    · fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
        simp_all [offDiagSwapFinTwo_apply]
  refine ⟨ha_node, fun J hJ ↦ ?_⟩
  by_cases hJ0 : J = ∅
  · subst hJ0; exact absurd hJ hnot_empty
  · exact Nat.succ_le_of_lt (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hJ0))

/-- Both `{0}` and `{1}` are distinct minimal node-level supports of `offDiagSwapFinTwo`. -/
theorem offDiagSwapFinTwo_nonunique_minNodeSupport :
    offDiagSwapFinTwo.IsSymm ∧
      offDiagSwapFinTwo.IsMinNodeSupport {0} ∧
      offDiagSwapFinTwo.IsMinNodeSupport {1} ∧
      ({0} : Finset (Fin 2)) ≠ {1} := by
  have hsymm : offDiagSwapFinTwo.IsSymm := by
    ext i j
    simp only [transpose_apply, offDiagSwapFinTwo_apply, eq_comm]
  refine ⟨hsymm, isMinNodeSupport_singleton_offDiagSwapFinTwo 0 1 (by decide),
    isMinNodeSupport_singleton_offDiagSwapFinTwo 1 0 (by decide), by decide⟩

/-- The $3 \times 3$ symmetric hollow all-ones matrix $J_3 - I_3$ (adjacency matrix of $K_3$),
witnessing that `m + 1 ≤ B.rowSupportCard i` on `I = {0}` (`m = 1`) does not force `CoversOffZero`
without the ambient sparsity bound `∃ S, S.card ≤ m ∧ B.CoversOffZero S`. -/
def hollowOnesFinThree : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else 1

/-- Entrywise evaluation of `Matrix.hollowOnesFinThree`. -/
@[simp, grind =] theorem hollowOnesFinThree_apply (i j : Fin 3) :
    hollowOnesFinThree i j = if i = j then 0 else 1 := by
  rfl

/-- On `hollowOnesFinThree` with `m = 1` and `I = {0}`, row `0` has `2 = m + 1` nonzero entries,
yet `{0}` is not an off-zero cover because entry `(1, 2)` is nonzero. -/
theorem hollowOnesFinThree_not_coversOffZero_singleton :
    hollowOnesFinThree.IsSymm ∧
      ({0} : Finset (Fin 3)).card = 1 ∧
      (∀ i ∈ ({0} : Finset (Fin 3)), 1 + 1 ≤ hollowOnesFinThree.rowSupportCard i) ∧
      ¬ hollowOnesFinThree.CoversOffZero {0} := by
  have hsymm : hollowOnesFinThree.IsSymm := by
    ext i j
    simp only [transpose_apply, hollowOnesFinThree_apply, eq_comm]
  refine ⟨hsymm, rfl, ?_, ?_⟩
  · intro i hi
    rw [Finset.mem_singleton.mp hi, hollowOnesFinThree.rowSupportCard_eq_card_filter 0]
    have hfilt :
        (Finset.univ.filter fun j : Fin 3 ↦ hollowOnesFinThree 0 j ≠ 0) = {1, 2} := by
      ext j
      fin_cases j <;> simp [hollowOnesFinThree_apply]
    rw [hfilt]
    decide
  · intro hcov
    have h12 := hcov 1 (by decide) 2 (by decide)
    norm_num [hollowOnesFinThree_apply] at h12

end Counterexamples

/-! ### 4. Support-Complement Masking Operator -/

section MaskOutside

variable {V R : Type*} [DecidableEq V]

/-- Zeroes out all entries touching `I : Finset V`, retaining `A i j` only on `(i, j) ∈ Iᶜ × Iᶜ`. -/
def maskOutside [Zero R] (I : Finset V) (A : Matrix V V R) : Matrix V V R :=
  Matrix.of fun i j ↦ if i ∉ I ∧ j ∉ I then A i j else 0

/-- Definitional expansion of `Matrix.maskOutside`. -/
theorem maskOutside_def [Zero R] (I : Finset V) (A : Matrix V V R) :
    A.maskOutside I = Matrix.of fun i j ↦ if i ∉ I ∧ j ∉ I then A i j else 0 := by
  rfl

/-- Entrywise evaluation of `Matrix.maskOutside`. -/
@[simp, grind =] theorem maskOutside_apply [Zero R] (I : Finset V) (A : Matrix V V R) (i j : V) :
    A.maskOutside I i j = if i ∉ I ∧ j ∉ I then A i j else 0 := by
  rfl

/-- Masking outside the empty set leaves every matrix unchanged. -/
@[simp] theorem maskOutside_empty [Zero R] (A : Matrix V V R) :
    A.maskOutside ∅ = A := by
  ext i j
  simp [maskOutside_apply]

/-- Masking the zero matrix yields the zero matrix. -/
@[simp] theorem maskOutside_zero [Zero R] (I : Finset V) :
    (0 : Matrix V V R).maskOutside I = 0 := by
  ext i j
  simp [maskOutside_apply]

/-- Support-complement masking distributes over matrix addition. -/
theorem maskOutside_add [AddZeroClass R] (I : Finset V) (A B : Matrix V V R) :
    (A + B).maskOutside I = A.maskOutside I + B.maskOutside I := by
  ext i j
  by_cases h : i ∉ I ∧ j ∉ I <;> simp [h]

/-- Support-complement masking commutes with matrix negation. -/
theorem maskOutside_neg [SubtractionMonoid R] (I : Finset V) (A : Matrix V V R) :
    (-A).maskOutside I = -(A.maskOutside I) := by
  ext i j
  by_cases h : i ∉ I ∧ j ∉ I <;> simp [h]

/-- Support-complement masking distributes over matrix subtraction. -/
theorem maskOutside_sub [SubtractionMonoid R] (I : Finset V) (A B : Matrix V V R) :
    (A - B).maskOutside I = A.maskOutside I - B.maskOutside I := by
  ext i j
  by_cases h : i ∉ I ∧ j ∉ I <;> simp [h]

/-- Support-complement masking is scalar-linear. -/
theorem maskOutside_smul {S : Type*} [Monoid S] [AddMonoid R] [DistribMulAction S R]
    (I : Finset V) (c : S) (A : Matrix V V R) :
    (c • A).maskOutside I = c • A.maskOutside I := by
  ext i j
  by_cases h : i ∉ I ∧ j ∉ I <;> simp [h]

/-- Support-complement masking commutes with matrix transposition. -/
@[simp] theorem transpose_maskOutside [Zero R] (I : Finset V) (A : Matrix V V R) :
    (A.maskOutside I)ᵀ = Aᵀ.maskOutside I := by
  ext i j
  simp only [transpose_apply, maskOutside_apply]
  exact if_congr and_comm rfl rfl

/-- Support-complement masking preserves matrix symmetry. -/
theorem IsSymm.maskOutside [Zero R] {A : Matrix V V R} (hA : A.IsSymm) (I : Finset V) :
    (A.maskOutside I).IsSymm := by
  rw [Matrix.IsSymm, transpose_maskOutside, hA.eq]

/-- Algebraic congruence factorization `A.maskOutside I = D_{Iᶜ} * A * D_{Iᶜ}` where `D_{Iᶜ}` is
the `{0, 1}` diagonal projector onto `Iᶜ`. -/
theorem maskOutside_eq_diagonal_mul_diagonal [Fintype V] [Semiring R]
    (I : Finset V) (A : Matrix V V R) :
    A.maskOutside I =
      Matrix.diagonal (fun i : V ↦ if i ∉ I then (1 : R) else 0) * A *
        Matrix.diagonal (fun j : V ↦ if j ∉ I then (1 : R) else 0) := by
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, maskOutside_apply]
  by_cases hi : i ∉ I <;> by_cases hj : j ∉ I <;> simp [hi, hj]

/-- Zeroing out rows and columns in `I` never increases matrix rank over any commutative ring with
`StrongRankCondition`. -/
theorem rank_maskOutside_le [Fintype V] [CommRing R] [StrongRankCondition R]
    (I : Finset V) (A : Matrix V V R) :
    (A.maskOutside I).rank ≤ A.rank := by
  rw [maskOutside_eq_diagonal_mul_diagonal]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- If `B` is supported on `Istar` (`B.CoversOffZero Istar`) and `Istar ⊆ Ihat`, then masking
outside `Ihat` annihilates `B` identically. -/
theorem maskOutside_eq_zero_of_coversOffZero [Zero R] {B : Matrix V V R}
    {Istar Ihat : Finset V} (hB : B.CoversOffZero Istar) (hsub : Istar ⊆ Ihat) :
    B.maskOutside Ihat = 0 := by
  ext i j
  by_cases h : i ∉ Ihat ∧ j ∉ Ihat
  · simp [h, (hB.mono hsub) i h.1 j h.2]
  · simp [h]

/-- If `B.CoversOffZero Istar` and `Istar ⊆ Ihat`, masking outside `Ihat` cancels the middle
summand: `(M + B + W).maskOutside Ihat = M.maskOutside Ihat + W.maskOutside Ihat`. -/
theorem maskOutside_add_middle_of_coversOffZero [AddCommMonoid R] {M B W : Matrix V V R}
    {Istar Ihat : Finset V} (hB : B.CoversOffZero Istar) (hsub : Istar ⊆ Ihat) :
    (M + B + W).maskOutside Ihat = M.maskOutside Ihat + W.maskOutside Ihat := by
  rw [maskOutside_add, maskOutside_add, maskOutside_eq_zero_of_coversOffZero hB hsub, add_zero]

end MaskOutside

end Matrix

end
